module

public import QParity.Soundness

@[expose] public section

namespace ChessPerfectPlay.QResolution

/-- A test fires when the clause retained by a reduction is false. -/
structure Test where
  retained : Clause
  answer : Bool
  deriving DecidableEq, Repr

def listAnswer (e : Nat → Bool) : List Test → Option Bool
  | [] => none
  | t :: ts => if t.retained.eval e then listAnswer e ts else some t.answer

/-- Read the sign of the deleted literal from the actual parent.
The fallback is irrelevant for checked traces. -/
def reductionTest (prior : List Clause) (parent universal : Nat) (r : Clause) : Test :=
  ⟨r, !(hasLiteral (prior[parent]?.getD []) universal true)⟩

def extractFrom (prior : List Clause) : List Step → List Test
  | [] => []
  | s :: ss =>
      let tail := extractFrom (prior ++ [s.result]) ss
      match s with
      | .reduce i z r => reductionTest prior i z r :: tail
      | _ => tail

def extract (steps : List Step) : List Test := extractFrom [] steps

theorem extractFrom_length (prior : List Clause) (steps : List Step) :
    (extractFrom prior steps).length = reductionCount steps := by
  induction steps generalizing prior with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [extractFrom, Step.result, reductionCount, Step.isReduction, List.filter_cons, ih]

theorem extract_length (steps : List Step) :
    (extract steps).length = reductionCount steps :=
  extractFrom_length [] steps

/-- Variables retained by a legal reduction of the sole universal. -/
def early (F : Formula) (z v : Nat) : Prop :=
  v ≠ z ∧ ∃ j k, level? F v = some j ∧ level? F z = some k ∧ j ≤ k

lemma reduction_early {F : Formula} {z : Nat} {p c : Clause}
    (h : reductionRule F p z c = true) {l : Literal} (hl : l ∈ c) :
    early F z l.var := by
  simp only [reductionRule, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hc⟩, hlevel⟩ := h
  have he := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1) l hl
  have hd : l ∈ otherLiterals p z := of_decide_eq_true he
  have hne : l.var ≠ z := by simpa using (List.mem_filter.1 hd).2
  refine ⟨hne, ?_⟩
  cases hz : level? F z with
  | none => simp [hz] at hlevel
  | some k =>
    have hh := List.all_eq_true.mp (by simpa [hz] using hlevel) l hl
    cases hj : level? F l.var with
    | none => simp [hj] at hh
    | some j => exact ⟨j,k,rfl,rfl,by simpa [hj] using hh⟩

theorem extractFrom_early (F : Formula) (z : Nat) (steps : List Step)
    (prior final : List Clause)
    (unique : ∀ u, quantifier? F u = some .all → u = z)
    (hv : verifySteps F steps prior = some final)
    (t : Test) (ht : t ∈ extractFrom prior steps) (l : Literal) (hl : l ∈ t.retained) :
    early F z l.var := by
  induction steps generalizing prior with
  | nil => simp [extractFrom] at ht
  | cons s ss ih =>
    cases hs : verifyStep F prior s with
    | none => simp [verifySteps,hs] at hv
    | some c =>
      obtain rfl := verifyStep_result F prior s c hs
      have hnext : verifySteps F ss (prior ++ [s.result]) = some final := by
        simpa [verifySteps,hs] using hv
      cases s with
      | «axiom» _ _ => exact ih _ hnext ht
      | resolve _ _ _ _ => exact ih _ hnext ht
      | reduce i u c =>
        change t ∈ reductionTest prior i u c :: _ at ht
        rcases List.mem_cons.1 ht with rfl | hm
        · cases hp : prior[i]? with
          | none => simp [verifyStep,hp] at hs
          | some par =>
            simp [verifyStep,hp,Step.result] at hs
            have he := hs
            simp only [reductionRule,Bool.and_eq_true,beq_iff_eq] at he
            rw [← unique u he.1.1.1.2]
            exact reduction_early hs hl
        · exact ih _ hnext hm

theorem extract_early (F : Formula) (z : Nat) (steps : List Step)
    (unique : ∀ u, quantifier? F u = some .all → u = z)
    (hv : verify F steps = true)
    (t : Test) (ht : t ∈ extract steps) (l : Literal) (hl : l ∈ t.retained) :
    early F z l.var := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at hv
  cases hs : verifySteps F steps [] with
  | none => simp [hs] at hv
  | some final => exact extractFrom_early F z steps [] final unique hs t ht l hl

lemma clause_agrees (c : Clause) (a e : Nat → Bool)
    (h : ∀ l ∈ c, a l.var = e l.var) : c.eval a = c.eval e := by
  apply Bool.eq_iff_iff.2
  simp only [Clause.eval, List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hs⟩
    exact ⟨l,hl,by simpa only [Literal.eval, h l hl] using hs⟩
  · rintro ⟨l,hl,hs⟩
    exact ⟨l,hl,by simpa only [Literal.eval, h l hl] using hs⟩

lemma reduction_parent_sign {F : Formula} {z : Nat} {p c : Clause}
    (h : reductionRule F p z c = true) (a : Nat → Bool)
    (hp : p.eval a = true) (hc : c.eval a = false) :
    a z = hasLiteral p z true := by
  simp only [reductionRule, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, hs⟩, hsame⟩, _⟩ := h
  obtain ⟨l, hl, heval⟩ := List.any_eq_true.mp hp
  have hz : l.var = z := by
    by_contra hn
    have hmem : l ∈ otherLiterals p z := List.mem_filter.2 ⟨hl, by simp [hn]⟩
    have hlc : l ∈ c := of_decide_eq_true <|
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp hsame).2 l hmem
    exact Bool.false_ne_true (hc.symm.trans (List.any_eq_true.mpr ⟨l,hlc,heval⟩))
  have hhas : hasLiteral p z l.positive = true := by
    apply List.any_eq_true.2
    exact ⟨l,hl,by simp [hz]⟩
  cases hpos : l.positive <;> simp [hpos, Literal.eval, hz] at hhas heval
  · have hno : hasLiteral p z true = false := by simpa [hhas] using hs
    rw [hno]
    simpa using heval
  · exact heval.trans hhas.symm

/-- At a satisfying assignment, extraction cannot answer with the
assignment's universal bit. If no rule fires, every checked line is true. -/
theorem extractFrom_at_model (F : Formula) (z : Nat) (a e : Nat → Bool)
    (unique : ∀ u, quantifier? F u = some .all → u = z)
    (agree : ∀ v, early F z v → a v = e v)
    (hm : F.matrixEval a = true) (steps : List Step) (prior final : List Clause)
    (hprior : ∀ c ∈ prior, c.eval a = true)
    (hp : verifySteps F steps prior = some final) :
    listAnswer e (extractFrom prior steps) ≠ some (a z) ∧
      (listAnswer e (extractFrom prior steps) = none → ∀ c ∈ final, c.eval a = true) := by
  induction steps generalizing prior with
  | nil =>
    have hh : prior = final := by simpa [verifySteps] using hp
    subst final
    exact ⟨by simp [extractFrom,listAnswer], fun _ => hprior⟩
  | cons s ss ih =>
    cases hstep : verifyStep F prior s with
    | none => simp [verifySteps,hstep] at hp
    | some c =>
      have hc := verifyStep_result F prior s c hstep
      subst c
      have ht : verifySteps F ss (prior ++ [s.result]) = some final := by
        simpa [verifySteps,hstep] using hp
      have next (h : s.result.eval a = true) :=
        ih (prior ++ [s.result]) (by
          intro d hd
          rcases List.mem_append.1 hd with hl|hr
          · exact hprior d hl
          · obtain rfl : d = s.result := by simpa using hr
            exact h) ht
      cases s with
      | «axiom» i r =>
        cases hget : F.matrix[i]? with
        | none => simp [verifyStep,hget,Step.result] at hstep
        | some d =>
          simp [verifyStep,hget,Step.result] at hstep
          have hmem : r ∈ F.matrix := by
            rw [← hstep.2]
            exact List.mem_of_getElem? hget
          exact next ((List.all_eq_true.mp hm) r hmem)
      | resolve i j v r =>
        cases hi : prior[i]? with
        | none => simp [verifyStep,hi,Step.result] at hstep
        | some l =>
          cases hj : prior[j]? with
          | none => simp [verifyStep,hi,hj,Step.result] at hstep
          | some q =>
            simp [verifyStep,hi,hj,Step.result] at hstep
            exact next (resolution_sound F l q r v hstep a
              (hprior l (List.mem_of_getElem? hi)) (hprior q (List.mem_of_getElem? hj)))
      | reduce i u r =>
        cases hi : prior[i]? with
        | none => simp [verifyStep,hi,Step.result] at hstep
        | some d =>
          simp [verifyStep,hi,Step.result] at hstep
          have hrule := hstep
          simp only [reductionRule, Bool.and_eq_true, beq_iff_eq] at hrule
          have hu : u = z := unique u hrule.1.1.1.2
          subst u
          have heq := clause_agrees r a e (fun l hl =>
            agree _ (reduction_early hstep hl))
          cases hr : r.eval e with
          | true =>
            simpa [extractFrom, listAnswer, reductionTest, hr, Step.result] using
              next (heq.trans hr)
          | false =>
            have hs := reduction_parent_sign hstep a (hprior d (List.mem_of_getElem? hi))
              (heq.trans hr)
            simp [extractFrom, listAnswer, reductionTest, hr, hi, hs]

/-- A checked refutation extracts the unique prescribed answer at every
input where the opposite universal bit admits a satisfying completion. -/
theorem extract_correct (F : Formula) (z : Nat) (steps : List Step)
    (hv : verify F steps = true)
    (unique : ∀ u, quantifier? F u = some .all → u = z)
    (e : Nat → Bool) (target : Bool)
    (completion : ∃ a : Nat → Bool, a z = !target ∧ F.matrixEval a = true ∧
      ∀ v, early F z v → a v = e v) :
    listAnswer e (extract steps) = some target := by
  obtain ⟨a,ha,hm,agree⟩ := completion
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨_, _⟩, htrace⟩, hlast⟩ := hv
  cases hs : verifySteps F steps [] with
  | none => simp [hs] at htrace
  | some final =>
    have h := extractFrom_at_model F z a e unique agree hm steps [] final
      (by simp) hs
    change listAnswer e (extract steps) ≠ some (a z) ∧
      (listAnswer e (extract steps) = none → ∀ c ∈ final, c.eval a = true) at h
    cases he : listAnswer e (extract steps) with
    | none =>
      have hfinal := verifySteps_results F steps [] final hs
      have hempty : ([] : Clause) ∈ final := by
        cases hh : steps.getLast? with
        | none => simp [hh] at hlast
        | some s =>
          have hsr : s.result = [] := by simpa [hh] using hlast
          rw [hfinal, List.nil_append, ← hsr]
          exact List.mem_map.2 ⟨s, List.mem_of_getLast? hh, rfl⟩
      have hh := h.2 he [] hempty
      simp [Clause.eval] at hh
    | some b =>
      have hb : b ≠ !target := by
        intro hh
        exact h.1 (he.trans (congrArg some (hh.trans ha.symm)))
      cases b <;> cases target <;> simp_all

end ChessPerfectPlay.QResolution
