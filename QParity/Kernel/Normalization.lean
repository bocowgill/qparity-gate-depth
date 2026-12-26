module

public import QParity.Kernel.RuleConstruction

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- A proposed canonicalization of a clause: collect its variable names,
remove duplicates, sort, and select its unique sign when no complement occurs. -/
def sortedVars (c : Clause) : List Nat :=
  ((c.map Literal.var).dedup).mergeSort (· ≤ ·)

def canonicalize (c : Clause) : Clause :=
  (sortedVars c).map (fun v ↦ ⟨v, hasLiteral c v true⟩)

theorem sortedVars_pairwise (c : Clause) :
    (sortedVars c).Pairwise (· < ·) := by
  have hle : (sortedVars c).Pairwise (· ≤ ·) := by
    exact List.pairwise_mergeSort' (· ≤ ·) _
  have hnodup : (sortedVars c).Nodup := by
    exact List.nodup_mergeSort.mpr (List.nodup_dedup _)
  exact (hle.and hnodup).imp (fun h ↦ lt_of_le_of_ne h.1 h.2)

theorem canonicalize_canonical (c : Clause) :
    canonical (canonicalize c) = true := by
  apply pairwise_canonical
  exact List.Pairwise.map (fun v : Nat ↦ (⟨v, hasLiteral c v true⟩ : Literal))
    (fun _ _ h ↦ h) (sortedVars_pairwise c)

theorem mem_sortedVars (c : Clause) (v : Nat) :
    v ∈ sortedVars c ↔ ∃ l ∈ c, l.var = v := by
  simp [sortedVars, List.mem_mergeSort, List.mem_dedup, List.mem_map]

theorem hasLiteral_iff_mem (c : Clause) (v : Nat) (s : Bool) :
    hasLiteral c v s = true ↔ (⟨v, s⟩ : Literal) ∈ c := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    cases l with
    | mk w t => simp_all
  · intro h
    apply List.any_eq_true.mpr
    exact ⟨⟨v, s⟩, h, by simp⟩

/-- The selected sign agrees with all literals of a clause lacking a
complementary pair. -/
theorem canonicalize_mem_iff (c : Clause) (v : Nat) (s : Bool)
    (hNoBoth : ∀ x, ¬(hasLiteral c x true = true ∧
      hasLiteral c x false = true)) :
    (⟨v, s⟩ : Literal) ∈ canonicalize c ↔ (⟨v, s⟩ : Literal) ∈ c := by
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp h
    have heqv : w = v := congrArg Literal.var heq
    subst w
    obtain ⟨l, hl, hlv⟩ := (mem_sortedVars c v).mp hw
    cases s with
    | true =>
        have hp : hasLiteral c v true = true := congrArg Literal.positive heq
        exact (hasLiteral_iff_mem c v true).mp hp
    | false =>
        have hp : hasLiteral c v true = false := congrArg Literal.positive heq
        cases l with
        | mk x sign =>
            simp only at hlv
            subst x
            cases sign with
            | false => exact hl
            | true =>
                have hpos := (hasLiteral_iff_mem c v true).mpr hl
                simp [hpos] at hp
  · intro h
    have hw : v ∈ sortedVars c :=
      (mem_sortedVars c v).mpr ⟨⟨v, s⟩, h, rfl⟩
    apply List.mem_map.mpr
    refine ⟨v, hw, ?_⟩
    cases s with
    | true =>
        have hp := (hasLiteral_iff_mem c v true).mpr h
        simp [hp]
    | false =>
        have hn := (hasLiteral_iff_mem c v false).mpr h
        have hp : hasLiteral c v true = false := by
          cases ht : hasLiteral c v true with
          | false => rfl
          | true => exact False.elim (hNoBoth v ⟨ht, hn⟩)
        simp [hp]

theorem canonicalize_sameLiterals (c : Clause)
    (hNoBoth : ∀ x, ¬(hasLiteral c x true = true ∧
      hasLiteral c x false = true)) :
    sameLiterals (canonicalize c) c = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro l hl
    cases l with
    | mk v s =>
        exact decide_eq_true ((canonicalize_mem_iff c v s hNoBoth).mp hl)
  · apply List.all_eq_true.mpr
    intro l hl
    cases l with
    | mk v s =>
        exact decide_eq_true ((canonicalize_mem_iff c v s hNoBoth).mpr hl)

theorem sameLiterals_eval (c d : Clause) (a : Nat → Bool)
    (h : sameLiterals c d = true) : c.eval a = d.eval a := by
  have hcd : ∀ l ∈ c, l ∈ d := by
    intro l hl
    exact of_decide_eq_true
      ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) l hl)
  have hdc : ∀ l ∈ d, l ∈ c := by
    intro l hl
    exact of_decide_eq_true
      ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) l hl)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hc
    obtain ⟨l, hl, he⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨l, hcd l hl, he⟩
  · intro hd
    obtain ⟨l, hl, he⟩ := List.any_eq_true.mp hd
    exact List.any_eq_true.mpr ⟨l, hdc l hl, he⟩

theorem sameLiterals_mem_left (c d : Clause) (l : Literal)
    (h : sameLiterals c d = true) (hl : l ∈ c) : l ∈ d := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) l hl)

theorem canonicalize_eval (c : Clause) (a : Nat → Bool)
    (hNoBoth : ∀ x, ¬(hasLiteral c x true = true ∧
      hasLiteral c x false = true)) :
    (canonicalize c).eval a = c.eval a :=
  sameLiterals_eval (canonicalize c) c a
    (canonicalize_sameLiterals c hNoBoth)

theorem eval_true_of_complement (c : Clause) (v : Nat)
    (hPositive : hasLiteral c v true = true)
    (hNegative : hasLiteral c v false = true)
    (a : Nat → Bool) : c.eval a = true := by
  cases hv : a v with
  | true =>
      apply List.any_eq_true.mpr
      refine ⟨⟨v, true⟩, (hasLiteral_iff_mem c v true).mp hPositive, ?_⟩
      simp [Literal.eval, hv]
  | false =>
      apply List.any_eq_true.mpr
      refine ⟨⟨v, false⟩, (hasLiteral_iff_mem c v false).mp hNegative, ?_⟩
      simp [Literal.eval, hv]

/-- Every raw clause either has a checkable canonical representative with
the same literals, or is a tautology that may be omitted. This is an
existence statement; it is not yet an executable certificate generator. -/
theorem canonical_or_tautology (c : Clause) :
    (∃ r : Clause, canonical r = true ∧ sameLiterals r c = true) ∨
      (∀ a : Nat → Bool, c.eval a = true) := by
  classical
  by_cases h : ∀ x, ¬(hasLiteral c x true = true ∧
      hasLiteral c x false = true)
  · exact Or.inl ⟨canonicalize c, canonicalize_canonical c,
      canonicalize_sameLiterals c h⟩
  · push Not at h
    obtain ⟨v, hp, hn⟩ := h
    exact Or.inr (eval_true_of_complement c v hp hn)

/-- A syntactically valid positive/negative pivot pair yields either a
checker-legal canonical resolvent or a universally true raw resolvent. -/
theorem resolutionRule_or_tautology (F : Formula) (a b : Clause)
    (v : Nat) (hA : canonical a = true) (hB : canonical b = true)
    (hQuant : quantifier? F v = some .ex)
    (hPositive : hasLiteral a v true = true)
    (hNegative : hasLiteral b v false = true) :
    (∃ r : Clause,
      resolutionRule F a b v r = true ∧
      sameLiterals r (otherLiterals a v ++ otherLiterals b v) = true ∧
      ∀ ρ : Nat → Bool,
        r.eval ρ = (otherLiterals a v ++ otherLiterals b v).eval ρ) ∨
      (∀ ρ : Nat → Bool,
        (otherLiterals a v ++ otherLiterals b v).eval ρ = true) := by
  have hNoNegative : hasLiteral a v false = false := by
    have h := canonical_no_both a v hA
    cases hn : hasLiteral a v false <;> simp_all
  have hNoPositive : hasLiteral b v true = false := by
    have h := canonical_no_both b v hB
    cases hp : hasLiteral b v true <;> simp_all
  obtain ⟨r, hcan, hsame⟩ | htaut :=
    canonical_or_tautology (otherLiterals a v ++ otherLiterals b v)
  · left
    refine ⟨r, ?_, hsame, ?_⟩
    · simp [resolutionRule, hcan, hQuant, hPositive, hNegative,
        hNoNegative, hNoPositive, hsame]
    · intro ρ
      exact sameLiterals_eval r _ ρ hsame
  · exact Or.inr htaut

theorem extend_resolution_or_tautology (F : Formula)
    (steps : List Step) (prior final : List Clause)
    (i j v : Nat) (a b : Clause)
    (hSteps : verifySteps F steps prior = some final)
    (hi : final[i]? = some a) (hj : final[j]? = some b)
    (hA : canonical a = true) (hB : canonical b = true)
    (hQuant : quantifier? F v = some .ex)
    (hPositive : hasLiteral a v true = true)
    (hNegative : hasLiteral b v false = true) :
    (∃ r : Clause,
      verifySteps F (steps ++ [.resolve i j v r]) prior =
        some (final ++ [r]) ∧
      ∀ ρ : Nat → Bool,
        r.eval ρ = (otherLiterals a v ++ otherLiterals b v).eval ρ) ∨
      (∀ ρ : Nat → Bool,
        (otherLiterals a v ++ otherLiterals b v).eval ρ = true) := by
  rcases resolutionRule_or_tautology F a b v hA hB hQuant
      hPositive hNegative with ⟨r, hrule, _, heval⟩ | htaut
  · left
    refine ⟨r, ?_, heval⟩
    apply verifySteps_snoc F steps prior final _ _ hSteps
    simp [verifyStep, hi, hj, hrule]
  · exact Or.inr htaut

/-- Every finite raw matrix has a semantically equivalent matrix of
canonical clauses. Tautological raw clauses disappear. This theorem gives
existence only; it does not provide the line witnesses required by the
checker-completeness induction. -/
theorem normalize_matrix_exists (M : List Clause) :
    ∃ N : List Clause,
      (∀ c ∈ N, canonical c = true) ∧
      (∀ a : Nat → Bool,
        N.all (fun c ↦ c.eval a) = M.all (fun c ↦ c.eval a)) := by
  induction M with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons c cs ih =>
      obtain ⟨N, hcan, heval⟩ := ih
      rcases canonical_or_tautology c with ⟨r, hr, hsame⟩ | htaut
      · refine ⟨r :: N, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hmem
          · exact hr
          · exact hcan d hmem
        · intro a
          simp only [List.all_cons]
          rw [sameLiterals_eval r c a hsame, heval]
      · refine ⟨N, hcan, ?_⟩
        intro a
        simp only [List.all_cons]
        rw [heval, htaut a]
        simp

end ChessPerfectPlay.QResolution.Continuation
