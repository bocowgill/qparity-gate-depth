module

public import QParity.Kernel.DecisionProcedure

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

theorem sameLiterals_refl (c : Clause) : sameLiterals c c = true := by
  simp [sameLiterals]

/-- An explicit legal universal-reduction line, once the retained-level
obligation has been established from the current binder prefix. -/
theorem reductionRule_otherLiterals (F : Formula) (c : Clause)
    (v k : Nat) (hCanonical : canonical c = true)
    (hQuant : quantifier? F v = some .all)
    (hLevel : level? F v = some k)
    (hPivot : hasLiteral c v true = true ∨
      hasLiteral c v false = true)
    (hRetained : ∀ l ∈ otherLiterals c v,
      ∃ j, level? F l.var = some j ∧ j ≤ k) :
    reductionRule F c v (otherLiterals c v) = true := by
  have hxor : (hasLiteral c v true != hasLiteral c v false) = true := by
    have hNoBoth := canonical_no_both c v hCanonical
    cases ht : hasLiteral c v true <;>
      cases hf : hasLiteral c v false <;>
      simp_all
  have hall : (otherLiterals c v).all
      (fun l ↦ (level? F l.var).any (· ≤ k)) = true := by
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨j, hj, hle⟩ := hRetained l hl
    simp [hj, hle]
  simp [reductionRule, canonical_otherLiterals c v hCanonical,
    hQuant, hxor, sameLiterals_refl, hLevel, hall]

theorem extend_reduction (F : Formula) (steps : List Step)
    (prior final : List Clause) (i v k : Nat) (c : Clause)
    (hSteps : verifySteps F steps prior = some final)
    (hi : final[i]? = some c)
    (hCanonical : canonical c = true)
    (hQuant : quantifier? F v = some .all)
    (hLevel : level? F v = some k)
    (hPivot : hasLiteral c v true = true ∨ hasLiteral c v false = true)
    (hRetained : ∀ l ∈ otherLiterals c v,
      ∃ j, level? F l.var = some j ∧ j ≤ k) :
    verifySteps F (steps ++ [.reduce i v (otherLiterals c v)]) prior =
      some (final ++ [otherLiterals c v]) := by
  apply verifySteps_snoc F steps prior final _ _ hSteps
  simp [verifyStep, hi,
    reductionRule_otherLiterals F c v k hCanonical hQuant hLevel
      hPivot hRetained]

/-- A raw resolvent is directly checkable when it happens to be canonical.
The general construction still needs duplicate merging and tautology omission. -/
theorem resolutionRule_raw_if_canonical (F : Formula) (a b : Clause)
    (v : Nat) (hResult : canonical (otherLiterals a v ++
      otherLiterals b v) = true)
    (hQuant : quantifier? F v = some .ex)
    (hPositive : hasLiteral a v true = true)
    (hNegative : hasLiteral b v false = true)
    (hNoNegative : hasLiteral a v false = false)
    (hNoPositive : hasLiteral b v true = false) :
    resolutionRule F a b v
      (otherLiterals a v ++ otherLiterals b v) = true := by
  simp [resolutionRule, hResult, hQuant, hPositive, hNegative,
    hNoNegative, hNoPositive, sameLiterals_refl]

theorem extend_resolution_raw (F : Formula) (steps : List Step)
    (prior final : List Clause) (i j v : Nat) (a b : Clause)
    (hSteps : verifySteps F steps prior = some final)
    (hi : final[i]? = some a) (hj : final[j]? = some b)
    (hResult : canonical (otherLiterals a v ++ otherLiterals b v) = true)
    (hQuant : quantifier? F v = some .ex)
    (hPositive : hasLiteral a v true = true)
    (hNegative : hasLiteral b v false = true)
    (hNoNegative : hasLiteral a v false = false)
    (hNoPositive : hasLiteral b v true = false) :
    verifySteps F (steps ++ [.resolve i j v
      (otherLiterals a v ++ otherLiterals b v)]) prior =
      some (final ++ [otherLiterals a v ++ otherLiterals b v]) := by
  apply verifySteps_snoc F steps prior final _ _ hSteps
  simp [verifyStep, hi, hj,
    resolutionRule_raw_if_canonical F a b v hResult hQuant
      hPositive hNegative hNoNegative hNoPositive]

end ChessPerfectPlay.QResolution.Continuation
