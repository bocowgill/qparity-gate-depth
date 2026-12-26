module

public import QParity.ThresholdLower
public import QParity.GateClauses

@[expose] public noncomputable section

namespace QParity

open ChessPerfectPlay.QResolution
open ChessPerfectPlay.QResolution.Continuation

lemma wireName_lt {n g : Nat} (w : Wire (Fin n) g) : wireName w < n+g := by
  cases w with
  | inl i => exact i.isLt.trans_le (Nat.le_add_right _ _)
  | inr j => exact Nat.add_lt_add_left j.isLt _

def wireAt {n g : Nat} (v : Nat) (h : v < n+g) : Wire (Fin n) g :=
  if hv : v < n then .inl ⟨v,hv⟩ else .inr ⟨v-n,by omega⟩

@[simp] lemma wireAt_wireName {n g : Nat} (w : Wire (Fin n) g) :
    wireAt (wireName w) (wireName_lt w) = w := by
  rcases w with i|j
  · simp [wireAt,wireName,i.isLt]
  · simp [wireAt,wireName, show ¬ n + j.val < n by omega]

@[simp] lemma wireName_wireAt {n g : Nat} (v : Nat) (h : v < n+g) :
    wireName (wireAt v h) = v := by
  by_cases hv : v < n
  · simp [wireAt,wireName,hv]
  · simp [wireAt,wireName,hv]; omega

/-- Expose all early coordinates by contiguous variable names. -/
def Circuit.assign {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) (v : Nat) : Bool :=
  if hv : v < n+g then c.eval x (wireAt v hv) else false

@[simp] lemma Circuit.assign_at {n g : Nat} (c : Circuit (Fin n) g)
    (x : Cube (Fin n)) (w : Wire (Fin n) g) :
    c.assign x (wireName w) = c.eval x w := by
  simp [Circuit.assign,wireName_lt]

theorem Circuit.eval_input {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) (i : Fin n) :
    c.eval x (.inl i) = x i := by induction c <;> simp_all [Circuit.eval,wireSnoc]

lemma Circuit.assign_input {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n))
    (i : Nat) (hi : i < n) : c.assign x i = x ⟨i,hi⟩ := by
  exact (c.assign_at x (.inl ⟨i,hi⟩)).trans (c.eval_input x ⟨i,hi⟩)

lemma Operand.compile_names {n g : Nat} (a : Operand (Fin n) g) {v : Nat}
    (hv : v ∈ a.compile.names) : v < n+g := by
  cases a with
  | const => simp [Operand.compile,Ref.names] at hv
  | wire w sign =>
    simp [Operand.compile,Ref.names] at hv
    rw [hv]
    exact wireName_lt w

lemma Operand.compile_eval {n g : Nat} (a : Operand (Fin n) g)
    (c : Circuit (Fin n) g) (x : Cube (Fin n)) :
    a.compile.eval (c.assign x) = a.eval (c.eval x) := by
  cases a <;> simp [Operand.compile,Operand.eval,Ref.eval]

lemma Circuit.decls_names {n g : Nat} (c : Circuit (Fin n) g)
    (a : GateDecl) (ha : a ∈ c.decls) :
    a.out < n+g ∧ ∀ v ∈ a.names, v < a.out := by
  induction c with
  | nil => simp [Circuit.decls] at ha
  | snoc c e ih =>
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨h,hh⟩ := ih ha
      exact ⟨by omega,hh⟩
    · obtain rfl : a = e.compile := by simpa using ha
      refine ⟨by simp [Gate.compile], fun v hv => ?_⟩
      rcases (GateDecl.mem_names _ _).1 hv with hl | hr
      · exact e.left.compile_names hl
      · exact e.right.compile_names hr

lemma Circuit.assign_snoc {n g : Nat} (c : Circuit (Fin n) g) (e : Gate (Fin n) g)
    (x : Cube (Fin n)) (v : Nat) (hv : v < n+g) :
    (c.snoc e).assign x v = c.assign x v := by
  by_cases hi : v < n
  · rw [Circuit.assign_input _ _ _ hi,Circuit.assign_input _ _ _ hi]
  · have hj : v-n < g := by omega
    simp only [Circuit.assign, dite_eq_left hv, dite_eq_left (show v < n+(g+1) by omega),
      wireAt, dite_eq_right hi, Circuit.eval, wireSnoc]
    exact Fin.lastCases_castSucc (⟨v-n,hj⟩ : Fin g)

lemma Circuit.assign_snoc_out {n g : Nat} (c : Circuit (Fin n) g) (e : Gate (Fin n) g)
    (x : Cube (Fin n)) :
    (c.snoc e).assign x (n+g) = e.op (e.left.eval (c.eval x)) (e.right.eval (c.eval x)) := by
  have he : wireName (.inr (Fin.last g) : Wire (Fin n) (g+1)) = n+g := rfl
  rw [← he, Circuit.assign_at]
  simp [Circuit.eval,wireSnoc]

theorem Circuit.decls_hold {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) :
    ∀ a ∈ c.decls, a.holds (c.assign x) := by
  induction c with
  | nil => simp [Circuit.decls]
  | snoc c e ih =>
    intro a ha
    rcases List.mem_append.1 ha with hp | hp
    · obtain ⟨hout,hvars⟩ := c.decls_names a hp
      have hv := value_agrees a _ _ (fun v hm => c.assign_snoc e x v ((hvars v hm).trans hout))
      change (c.snoc e).assign x a.out = _
      rw [c.assign_snoc e x a.out hout,hv]
      exact ih a hp
    · obtain rfl : a = e.compile := by simpa using hp
      have hv := value_agrees e.compile _ _ (fun v hm => c.assign_snoc e x v (by
        rcases (GateDecl.mem_names _ _).1 hm with hm | hm
        · exact e.left.compile_names hm
        · exact e.right.compile_names hm))
      change (c.snoc e).assign x (n+_) = _
      rw [c.assign_snoc_out,hv]
      simp only [GateDecl.value,Gate.compile,Operand.compile_eval]

def baseValue {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) (v : Nat) : Bool :=
  if v < n+g then c.assign x v
  else if v = n+g then !parity x else prefixParity (extend x) (v-(n+g)+1)

lemma baseValue_bound {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) (v : Nat)
    (hv : v < n+g) : baseValue c x v = c.assign x v := by simp [baseValue,hv]

lemma baseValue_z {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) :
    baseValue c x (n+g) = !parity x := by simp [baseValue]

lemma baseValue_prefix {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n))
    (r : Nat) (hr : 0 < r) (hn : r ≤ n) :
    baseValue c x (inputParityName (n+g) r) = prefixParity (extend x) r := by
  by_cases h : r ≤ 1
  · obtain rfl : r = 1 := by omega
    have hi : 0 < n := by omega
    simp [inputParityName,baseValue,show 0<n+g by omega,c.assign_input x 0 hi,
      prefixParity,extend,hi]
  · simp [inputParityName,baseValue,h,show ¬ n+g+(r-1) < n+g by omega,
      show r-1 ≠ 0 by omega,show r-1+1=r by omega]

lemma baseDecls_hold {n g : Nat} (c : Circuit (Fin n) g) (x : Cube (Fin n)) :
    ∀ a ∈ baseDecls n (n+g), a.holds (baseValue c x) := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.1 ha
  have hj' := List.mem_range.1 hj
  have he := baseValue_prefix c x (j+1) (by omega) (by omega)
  have he' := baseValue_prefix c x (j+2) (by omega) (by omega)
  rw [show inputParityName (n+g) (j+2) = n+g+(j+1) by simp [inputParityName]] at he'
  have hi : j+1 < n := by omega
  simp only [GateDecl.holds,GateDecl.value,baseGate,Ref.eval,Bool.xor_false,he,he',prefixParity]
  rw [baseValue_bound _ _ _ (by omega), c.assign_input _ _ hi]
  simp [extend,hi]

lemma baseDecls_names {n z : Nat} (hz : n ≤ z) (d : GateDecl) (hd : d ∈ baseDecls n z) :
    d.out < z+n ∧ ∀ v ∈ d.names, v < d.out := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hd
  have hc := List.mem_range.1 hj
  refine ⟨by simp [baseGate]; omega,fun v hv => ?_⟩
  simp only [GateDecl.mem_names,baseGate,Ref.names,List.mem_singleton] at hv
  rcases hv with rfl | rfl
  · simp only [inputParityName,baseGate]
    split <;> omega
  · simp [baseGate]
    omega

lemma encode_unique {n g q : Nat} (c : Circuit (Fin n) g) (extra : Circuit (Fin (n+g+n)) q)
    (v : Nat) (h : quantifier? (encode c extra) v = some .all) : v = n+g := by
  by_cases he : v < n+g
  · simp [quantifier?,encode,locate,he] at h
  · by_cases hu : v = n+g
    · exact hu
    · simp [quantifier?,encode,locate,he,hu] at h

lemma encode_early {n g q : Nat} (c : Circuit (Fin n) g) (extra : Circuit (Fin (n+g+n)) q)
    (v : Nat) (h : early (encode c extra) (n+g) v) : v < n+g := by
  by_contra! hn
  obtain ⟨hne,j,k,hj,hk,hjk⟩ := h
  have hh : k=1 := by
    simpa [level?,encode,locate, show ¬ n+g < n+g by omega] using hk.symm
  subst k
  by_cases hr : n+g < v ∧ v < n+g+1+(n-1+q)
  · have hj' : j=2 := by
      simpa [level?,encode,locate,show ¬ v < n+g by omega,hne,hr] using hj.symm
    omega
  · simp [level?,encode,locate,show ¬ v < n+g by omega,hne,hr] at hj

lemma encode_complete {n g q : Nat} (c : Circuit (Fin n) g) (extra : Circuit (Fin (n+g+n)) q)
    (hn : 2 ≤ n) (x : Cube (Fin n)) :
    ∃ a : Nat → Bool, a (n+g) = !parity x ∧ (encode c extra).matrixEval a = true ∧
      ∀ v, early (encode c extra) (n+g) v → a v = c.assign x v := by
  let a := extra.assign (fun i => baseValue c x i.val)
  have ha (v : Nat) (hv : v < n+g+n) : a v = baseValue c x v :=
    extra.assign_input _ _ hv
  refine ⟨a,(ha _ (by omega)).trans (baseValue_z c x),?_,?_⟩
  · simp only [Formula.matrixEval,encode,List.all_append,Bool.and_eq_true]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · apply List.all_eq_true.2
      intro cl hcl
      obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨hout, hvars⟩ := c.decls_names d hd
      have hf : d.out ∉ d.names := fun he => (Nat.lt_irrefl _) (hvars _ he)
      have he (v) (hv : v < n+g) : a v = c.assign x v :=
        (ha v (by omega)).trans (baseValue_bound c x v hv)
      have hhold : d.holds a := by
        change a d.out = _
        rw [he _ hout, value_agrees _ _ _ (fun v hv => he v ((hvars v hv).trans hout))]
        exact c.decls_hold x d hd
      exact List.all_eq_true.1 ((GateDecl.clauses_eval d hf a).2 hhold) cl hcl
    · apply List.all_eq_true.2
      intro cl hcl
      obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨hout,hvars⟩ := baseDecls_names (Nat.le_add_right n g) d hd
      have hhold : d.holds a := by
        change a d.out = _
        rw [ha _ hout, value_agrees _ _ _ (fun v hv => ha v ((hvars v hv).trans hout))]
        exact baseDecls_hold c x d hd
      exact List.all_eq_true.1
        ((GateDecl.clauses_eval d (fun h => (Nat.lt_irrefl _) (hvars _ h)) a).2 hhold) cl hcl
    · have hp : a (inputParityName (n+g) n) = parity x := by
        rw [ha _ (by simp [inputParityName,show ¬ n ≤ 1 by omega]; omega)]
        exact baseValue_prefix c x n (by omega) (le_refl _)
      have hz := (ha (n+g) (by omega)).trans (baseValue_z c x)
      simp only [outputClauses,List.all_cons,List.all_nil,Clause.eval,List.any_cons,List.any_nil,
        Literal.eval,ite_true,Bool.or_false,Bool.and_true,hz,hp]
      cases parity x <;> decide
    · apply List.all_eq_true.2
      intro cl hcl
      obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 hcl
      have hvars := (extra.decls_names d hd).2
      exact List.all_eq_true.1 ((GateDecl.clauses_eval d
        (fun h => (Nat.lt_irrefl _) (hvars _ h)) a).2 (extra.decls_hold _ _ hd)) cl hcl
  · intro v hv
    have he := encode_early c extra v hv
    exact (ha _ (by omega)).trans (baseValue_bound c x v he)

def encodeProjection {n g q : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n) :
    Projection c (encode c extra) (n+g) parity where
  eval := c.assign
  unique := encode_unique c extra
  coordinate := fun v he =>
    let h := encode_early c extra v he
    ⟨wireAt v h, fun x => by simp [Circuit.assign,h]⟩
  complete := encode_complete c extra hn

/-- Exact gate-budget and depth lower bound for the truth-table encoding and
ordinary Q-resolution checker. Extra acyclic late gates are allowed. -/
theorem encoded_lower {n g q k h : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n)
    (hg : g ≤ k) (hd : ∀ w, c.depth w ≤ h) (s : List Step)
    (hv : verify (encode c extra) s = true) :
    2^threshold n k h ≤ (reductionCount s)^3 :=
  (encodeProjection c extra hn).threshold_lower (by omega) hg hd s hv

end QParity
