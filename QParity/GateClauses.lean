module

public import QParity.Problem

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

@[simp] lemma GateDecl.mem_names (g : GateDecl) (v : Nat) :
    v ∈ g.names ↔ v ∈ g.left.names ∨ v ∈ g.right.names := by
  rcases g with ⟨o,l,r,f⟩
  cases l <;> cases r <;> simp [GateDecl.names,Ref.names]
  split <;> simp_all

lemma GateDecl.names_nodup (g : GateDecl) : g.names.Nodup := by
  rcases g with ⟨o,l,r,f⟩
  cases l <;> cases r <;> simp [GateDecl.names,Ref.names]
  split <;> simp_all

lemma GateDecl.names_length (g : GateDecl) : g.names.length ≤ 2 := by
  rcases g with ⟨o,l,r,f⟩
  cases l <;> cases r <;> simp [GateDecl.names,Ref.names]
  split <;> simp_all


lemma rowOf_mem (ns : List Nat) (a : Nat → Bool) : rowOf ns a ∈ rows ns := by
  induction ns with
  | nil => simp [rows,rowOf]
  | cons i is ih =>
    apply List.mem_flatMap.2
    refine ⟨a i, ?_, List.mem_map.2 ⟨rowOf is a,ih,rfl⟩⟩
    cases a i <;> simp [basisBits]

lemma row_names {ns : List Nat} {r : Clause} (hr : r ∈ rows ns) : r.map Literal.var = ns := by
  induction ns generalizing r with
  | nil => simpa [rows] using hr
  | cons i is ih =>
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.1 hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hb
    simp [ih hs]

lemma row_find {r : Clause} (h : (r.map Literal.var).Nodup) {l : Literal} (hl : l ∈ r) :
    assignmentOf r l.var = l.positive := by
  induction r with
  | nil => simp at hl
  | cons hd r ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 hl with rfl | hl
    · simp [assignmentOf]
    · have hne : hd.var ≠ l.var := fun hh => hn (hh ▸ List.mem_map_of_mem hl)
      simpa [assignmentOf, hne] using ih hnd hl

lemma eval_oppose (l : Literal) (a : Nat → Bool) :
    (oppose l).eval a = !(l.eval a) := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [oppose,Literal.eval,h]

lemma eval_literal_true (l : Literal) (a : Nat → Bool) :
    l.eval a = true ↔ a l.var = l.positive := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Literal.eval,h]

lemma value_agrees (g : GateDecl) (a b : Nat → Bool) (h : ∀ v ∈ g.names, a v = b v) :
    g.value a = g.value b := by
  have href (r : Ref) (hr : ∀ v ∈ r.names, a v = b v) : r.eval a = r.eval b := by
    cases r with
    | const => rfl
    | read v c => simp [Ref.eval,hr v (by simp [Ref.names])]
  exact congrArg₂ g.op
    (href g.left (fun v hv => h v (by simp [hv])))
    (href g.right (fun v hv => h v (by simp [hv])))

lemma rawClause_no_complement (g : GateDecl) (fresh : g.out ∉ g.names)
    (r : Clause) (hr : r ∈ rows g.names) :
    ∀ v, ¬ (hasLiteral (g.rawClause r) v true = true ∧
      hasLiteral (g.rawClause r) v false = true) := by
  have hh : ((g.rawClause r).map Literal.var).Nodup := by
    have hn : g.names.Nodup := g.names_nodup
    have he : (r.map oppose).map Literal.var = g.names := by
      rw [List.map_map]
      exact row_names hr
    simp only [GateDecl.rawClause,List.map_append,he,List.map_cons,List.map_nil]
    apply List.nodup_append.2
    exact ⟨hn,by simp,fun v hv w hw h => fresh (by simpa [List.mem_singleton.mp hw, h] using hv)⟩
  intro v hp
  obtain ⟨hp,hm⟩ := hp
  rw [hasLiteral_iff_mem] at hp hm
  have h1 := row_find hh hp
  have h2 := row_find hh hm
  exact by cases (h1.symm.trans h2)

lemma GateDecl.clauses_canonical (g : GateDecl) {c : Clause} (hc : c ∈ g.clauses) :
    canonical c = true := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.1 hc
  exact canonicalize_canonical _

lemma GateDecl.clauses_eval (g : GateDecl) (fresh : g.out ∉ g.names) (a : Nat → Bool) :
    g.clauses.all (·.eval a) = true ↔ g.holds a := by
  have normal (r) (hr : r ∈ rows g.names) :
      (canonicalize (g.rawClause r)).eval a = (g.rawClause r).eval a :=
    canonicalize_eval _ a (rawClause_no_complement g fresh r hr)
  constructor
  · intro h
    let r := rowOf g.names a
    have hr := rowOf_mem g.names a
    have hm : canonicalize (g.rawClause r) ∈ g.clauses := List.mem_map.2 ⟨r,hr,rfl⟩
    have hval := List.all_eq_true.1 h _ hm
    rw [normal _ hr] at hval
    obtain ⟨l,hl,he⟩ := List.any_eq_true.1 hval
    have hrow (v) (hv : v ∈ g.names) : (Literal.mk v (a v)) ∈ r :=
      List.mem_map_of_mem hv
    have hnd : (r.map Literal.var).Nodup := by
      rw [row_names hr]
      exact g.names_nodup
    have hv := value_agrees g (assignmentOf r) a (fun v h => row_find hnd (hrow v h))
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.1 hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.1 hk
      rw [eval_oppose] at he
      cases hbit : a v <;> simp [Literal.eval,hbit] at he
    · have hh : l = ⟨g.out,g.value (assignmentOf r)⟩ := by simpa using hl
      subst l
      exact ((eval_literal_true _ _).1 he).trans hv
  · intro hg
    apply List.all_eq_true.2
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hc
    change (canonicalize (g.rawClause r)).eval a = true
    rw [normal _ hr]
    by_cases hb : ∃ l ∈ r, a l.var ≠ l.positive
    · obtain ⟨l,hl,he⟩ := hb
      apply List.any_eq_true.2
      refine ⟨oppose l,List.mem_append_left _ (List.mem_map_of_mem hl),?_⟩
      simpa [eval_oppose, Bool.not_eq_true, ← eval_literal_true] using he
    · have hh (v) (hv : v ∈ g.names) : assignmentOf r v = a v := by
        have hm : v ∈ r.map Literal.var := (row_names hr).symm ▸ hv
        obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hm
        have hnd : (r.map Literal.var).Nodup := by
          rw [row_names hr]
          exact g.names_nodup
        exact (row_find hnd hl).trans (not_not.mp (fun hne => hb ⟨l,hl,hne⟩)).symm
      apply List.any_eq_true.2
      refine ⟨⟨g.out,g.value (assignmentOf r)⟩, List.mem_append_right _ (by simp),?_⟩
      exact (eval_literal_true _ _).2 (hg.trans (value_agrees g _ _ hh).symm)

end QParity
