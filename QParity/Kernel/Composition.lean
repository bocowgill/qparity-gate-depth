module

public import QParity.Kernel.EmptyClause
public import QParity.Soundness

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- Verification of a concatenation first checks the left sequence and then
uses its accumulated clauses to check the right sequence. -/
theorem verifySteps_append (F : Formula) (xs ys : List Step)
    (prior : List Clause) :
    verifySteps F (xs ++ ys) prior =
      (verifySteps F xs prior).bind (verifySteps F ys) := by
  induction xs generalizing prior with
  | nil => simp [verifySteps]
  | cons s ss ih =>
      cases h : verifyStep F prior s with
      | none => simp [verifySteps, h]
      | some c => simp [verifySteps, h, ih]

/-- The chosen last-binder construction appends each new rule to the current
line table; its old line references retain their indices. -/
theorem verifySteps_snoc (F : Formula) (steps : List Step)
    (prior final : List Clause) (s : Step) (c : Clause)
    (hSteps : verifySteps F steps prior = some final)
    (hStep : verifyStep F final s = some c) :
    verifySteps F (steps ++ [s]) prior = some (final ++ [c]) := by
  rw [verifySteps_append, hSteps]
  simp [verifySteps, hStep]

theorem getElem?_append_preserve (prior extra : List Clause)
    (i : Nat) (c : Clause) (h : prior[i]? = some c) :
    (prior ++ extra)[i]? = some c := by
  have hlt : i < prior.length := by
    by_contra hn
    have hnone : prior[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [h] at hnone
  simpa [List.getElem?_append_left hlt] using h

theorem verifyStep_append_prior (F : Formula) (prior extra : List Clause)
    (s : Step) (c : Clause) (h : verifyStep F prior s = some c) :
    verifyStep F (prior ++ extra) s = some c := by
  cases s with
  | «axiom» i r => simpa [verifyStep] using h
  | resolve i j v r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at h
      | some a =>
          cases hj : prior[j]? with
          | none => simp [verifyStep, hi, hj] at h
          | some b =>
              have h' : resolutionRule F a b v r = true ∧ r = c := by
                simpa [verifyStep, hi, hj] using h
              simpa [verifyStep,
                getElem?_append_preserve prior extra i a hi,
                getElem?_append_preserve prior extra j b hj] using h'
  | reduce i v r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at h
      | some a =>
          have h' : reductionRule F a v r = true ∧ r = c := by
            simpa [verifyStep, hi] using h
          simpa [verifyStep,
            getElem?_append_preserve prior extra i a hi] using h'

theorem verifySteps_fixed_base (F : Formula) (base extra : List Clause)
    (steps : List Step)
    (hEach : ∀ s ∈ steps, verifyStep F base s = some s.result) :
    verifySteps F steps (base ++ extra) =
      some ((base ++ extra) ++ steps.map Step.result) := by
  induction steps generalizing extra with
  | nil => simp [verifySteps]
  | cons s ss ih =>
      have hs : verifyStep F base s = some s.result :=
        hEach s (by simp)
      have htail : ∀ t ∈ ss, verifyStep F base t = some t.result := by
        intro t ht
        exact hEach t (by simp [ht])
      have hs' := verifyStep_append_prior F base extra s s.result hs
      simp only [verifySteps, hs']
      change verifySteps F ss ((base ++ extra) ++ [s.result]) =
        some ((base ++ extra) ++ (s :: ss).map Step.result)
      rw [show (base ++ extra) ++ [s.result] =
          base ++ (extra ++ [s.result]) by simp [List.append_assoc]]
      rw [ih (extra ++ [s.result]) htail]
      simp [List.append_assoc]

theorem verified_result_witness (F : Formula) (steps : List Step)
    (prior final : List Clause) (c : Clause)
    (hVerify : verifySteps F steps prior = some final)
    (hMem : c ∈ steps.map Step.result) :
    ∃ i : Nat, final[i]? = some c := by
  have hFinal := verifySteps_results F steps prior final hVerify
  subst final
  apply List.mem_iff_getElem?.mp
  exact List.mem_append_right prior hMem

theorem verified_prior_witness (F : Formula) (steps : List Step)
    (prior final : List Clause) (i : Nat) (c : Clause)
    (hVerify : verifySteps F steps prior = some final)
    (hi : prior[i]? = some c) : final[i]? = some c := by
  have hFinal := verifySteps_results F steps prior final hVerify
  subst final
  exact getElem?_append_preserve prior (steps.map Step.result) i c hi

end ChessPerfectPlay.QResolution.Continuation
