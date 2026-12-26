module

public import QParity.Checker

@[expose] public section

namespace ChessPerfectPlay.QResolution

private theorem clause_eval_true_iff (c : Clause) (a : Nat → Bool) :
    c.eval a = true ↔ ∃ l ∈ c, l.eval a = true := by
  exact List.any_eq_true

private theorem same_mem_left {a b : Clause} (h : sameLiterals a b = true)
    {l : Literal} (hl : l ∈ a) : l ∈ b := by
  have hleft : a.all (fun x ↦ x ∈ b) = true := (Bool.and_eq_true_iff.mp h).1
  exact of_decide_eq_true ((List.all_eq_true.mp hleft) l hl)

private theorem same_mem_right {a b : Clause} (h : sameLiterals a b = true)
    {l : Literal} (hl : l ∈ b) : l ∈ a := by
  have hright : b.all (fun x ↦ x ∈ a) = true := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true ((List.all_eq_true.mp hright) l hl)

private theorem hasLiteral_mem {c : Clause} {v : Nat} {s : Bool}
    (h : hasLiteral c v s = true) : (⟨v, s⟩ : Literal) ∈ c := by
  obtain ⟨l, hl, he⟩ := (List.any_eq_true.mp h)
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨hv, hs⟩
  cases l
  simp_all

private theorem eval_pivot_complement (v : Nat) (a : Nat → Bool) :
    (⟨v, true⟩ : Literal).eval a = !(⟨v, false⟩ : Literal).eval a := by
  simp [Literal.eval]

theorem resolution_sound (F : Formula) (a b r : Clause) (v : Nat)
    (h : resolutionRule F a b v r = true) (ρ : Nat → Bool)
    (ha : a.eval ρ = true) (hb : b.eval ρ = true) : r.eval ρ = true := by
  by_contra hr
  have hr0 : r.eval ρ = false := by cases hval : r.eval ρ <;> simp_all
  simp only [resolutionRule, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnoNeg⟩, hnoPos⟩, hside⟩
  obtain ⟨la, hla, hlaTrue⟩ := (clause_eval_true_iff a ρ).mp ha
  obtain ⟨lb, hlb, hlbTrue⟩ := (clause_eval_true_iff b ρ).mp hb
  have hva : la.var = v := by
    by_contra hne
    have hmem : la ∈ r := same_mem_right hside (by
      apply List.mem_append_left
      exact List.mem_filter.mpr ⟨hla, by simp [hne]⟩)
    have hrTrue : r.eval ρ = true := (clause_eval_true_iff r ρ).mpr ⟨la, hmem, hlaTrue⟩
    simp_all
  have hvb : lb.var = v := by
    by_contra hne
    have hmem : lb ∈ r := same_mem_right hside (by
      apply List.mem_append_right
      exact List.mem_filter.mpr ⟨hlb, by simp [hne]⟩)
    have hrTrue : r.eval ρ = true := (clause_eval_true_iff r ρ).mpr ⟨lb, hmem, hlbTrue⟩
    simp_all
  have hlaSign : la.positive = true := by
    cases hs : la.positive with
    | true => rfl
    | false =>
        have hbad : hasLiteral a v false = true := by
          apply List.any_eq_true.mpr
          refine ⟨la, hla, ?_⟩
          simp [hva, hs]
        simp [hbad] at hnoNeg
  have hlbSign : lb.positive = false := by
    cases hs : lb.positive with
    | false => rfl
    | true =>
        have hbad : hasLiteral b v true = true := by
          apply List.any_eq_true.mpr
          refine ⟨lb, hlb, ?_⟩
          simp [hvb, hs]
        simp [hbad] at hnoPos
  cases la with
  | mk va sa =>
      cases lb with
      | mk vb sb =>
          simp only at hva hvb hlaSign hlbSign
          subst va
          subst vb
          subst sa
          subst sb
          simp [Literal.eval] at hlaTrue hlbTrue
          simp_all

private theorem reduction_sound (F : Formula) (a r : Clause) (u : Nat)
    (hWF : wellFormed F = true)
    (h : reductionRule F a u r = true)
    (ha : ∀ α, a.eval (play F.binders F.matrixEval (fun _ ↦ false) α) = true)
    (α : Nat → Bool) :
    r.eval (play F.binders F.matrixEval (fun _ ↦ false) α) = true := by
  simp only [reductionRule, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨_, hquant⟩, hxor⟩, hsame⟩, hlevels⟩
  cases hu : locate F.blocks u with
  | none => simp [quantifier?, hu] at hquant
  | some p =>
      cases p with
      | mk lu q =>
          simp [quantifier?, hu] at hquant
          subst q
          have hrLevels : r.all (fun l ↦ (level? F l.var).any (· ≤ lu)) = true := by
            simpa [level?, hu] using hlevels
          let β : Nat → Bool := Function.update α u (!(hasLiteral a u true))
          obtain ⟨l, hl, hlTrue⟩ :=
            (clause_eval_true_iff a
              (play F.binders F.matrixEval (fun _ ↦ false) β)).mp (ha β)
          by_cases hv : l.var = u
          · have hp : hasLiteral a u l.positive = true := by
              apply List.any_eq_true.mpr
              refine ⟨l, hl, ?_⟩
              simp [hv]
            have huni : play F.binders F.matrixEval (fun _ ↦ false) β u =
                !(hasLiteral a u true) := by
              rw [play_universal F u lu hWF hu β]
              simp [β]
            rw [← hv] at huni
            simp only [Literal.eval] at hlTrue
            cases hs : l.positive <;>
              cases ht : hasLiteral a u true <;>
              cases hf : hasLiteral a u false <;>
              simp_all [β]
          · have hrmem : l ∈ r := same_mem_right hsame (by
              exact List.mem_filter.mpr ⟨hl, by simp [hv]⟩)
            have hle0 := (List.all_eq_true.mp hrLevels) l hrmem
            obtain ⟨le, hlevel, hleBool⟩ :=
              (Option.any_eq_true (fun x ↦ decide (x ≤ lu)) (level? F l.var)).mp hle0
            have hle : le ≤ lu := of_decide_eq_true hleBool
            have hsameVal := play_retained F l.var u le lu hWF hlevel hu hle hv
              α (!(hasLiteral a u true))
            have hlEval : l.eval (play F.binders F.matrixEval (fun _ ↦ false) α) =
                l.eval (play F.binders F.matrixEval (fun _ ↦ false) β) := by
              simp only [Literal.eval, β]
              rw [hsameVal]
            exact (clause_eval_true_iff r _).mpr
              ⟨l, hrmem, hlEval.trans hlTrue⟩

def SoundClause (F : Formula) (c : Clause) : Prop :=
  ∀ α, c.eval (play F.binders F.matrixEval (fun _ ↦ false) α) = true

theorem verifyStep_sound (F : Formula) (prior : List Clause) (s : Step) (c : Clause)
    (hWF : wellFormed F = true) (hTruth : Truth F)
    (hprior : ∀ d ∈ prior, SoundClause F d)
    (hs : verifyStep F prior s = some c) : SoundClause F c := by
  cases s with
  | «axiom» i r =>
      cases hc : F.matrix[i]? with
      | none => simp [verifyStep, hc] at hs
      | some d =>
          simp [verifyStep, hc] at hs
          rcases hs with ⟨⟨_, hdr⟩, hrc⟩
          subst d
          subst c
          intro α
          have hm := play_wins F.binders F.matrixEval
            (fun _ ↦ false) α hTruth
          exact (List.all_eq_true.mp hm) r (List.mem_of_getElem? hc)
  | resolve i j v r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at hs
      | some a =>
          cases hj : prior[j]? with
          | none => simp [verifyStep, hi, hj] at hs
          | some b =>
              simp [verifyStep, hi, hj] at hs
              rcases hs with ⟨hrule, hrc⟩
              subst c
              intro α
              exact resolution_sound F a b r v hrule _
                (hprior a (List.mem_of_getElem? hi) α)
                (hprior b (List.mem_of_getElem? hj) α)
  | reduce i u r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at hs
      | some a =>
          simp [verifyStep, hi] at hs
          rcases hs with ⟨hrule, hrc⟩
          subst c
          intro α
          exact reduction_sound F a r u hWF hrule
            (hprior a (List.mem_of_getElem? hi)) α

theorem verifyStep_result (F : Formula) (prior : List Clause) (s : Step)
    (c : Clause) (h : verifyStep F prior s = some c) : c = s.result := by
  cases s with
  | «axiom» i r =>
      cases hi : F.matrix[i]? with
      | none => simp [verifyStep, hi] at h
      | some d =>
          simp [verifyStep, hi] at h
          exact h.2.symm
  | resolve i j v r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at h
      | some a =>
          cases hj : prior[j]? with
          | none => simp [verifyStep, hi, hj] at h
          | some b =>
              simp [verifyStep, hi, hj] at h
              exact h.2.symm
  | reduce i u r =>
      cases hi : prior[i]? with
      | none => simp [verifyStep, hi] at h
      | some a =>
          simp [verifyStep, hi] at h
          exact h.2.symm

theorem verifySteps_results (F : Formula) (steps : List Step)
    (prior final : List Clause)
    (h : verifySteps F steps prior = some final) :
    final = prior ++ steps.map Step.result := by
  induction steps generalizing prior with
  | nil => simpa [verifySteps] using h.symm
  | cons s ss ih =>
      cases hc : verifyStep F prior s with
      | none => simp [verifySteps, hc] at h
      | some c =>
          have hr : verifySteps F ss (prior ++ [c]) = some final := by
            simpa [verifySteps, hc] using h
          rw [ih (prior ++ [c]) hr]
          rw [verifyStep_result F prior s c hc]
          simp [List.append_assoc]

theorem verifySteps_sound (F : Formula) (steps : List Step)
    (prior final : List Clause)
    (hWF : wellFormed F = true) (hTruth : Truth F)
    (hprior : ∀ d ∈ prior, SoundClause F d)
    (h : verifySteps F steps prior = some final) :
    ∀ d ∈ final, SoundClause F d := by
  induction steps generalizing prior with
  | nil =>
      simp [verifySteps] at h
      subst final
      exact hprior
  | cons s ss ih =>
      cases hc : verifyStep F prior s with
      | none => simp [verifySteps, hc] at h
      | some c =>
          have hnew : ∀ d ∈ prior ++ [c], SoundClause F d := by
            intro d hd
            rcases List.mem_append.mp hd with hp | hs
            · exact hprior d hp
            · have hdc : d = c := by simpa using hs
              subst d
              exact verifyStep_sound F prior s c hWF hTruth hprior hc
          have hr : verifySteps F ss (prior ++ [c]) = some final := by
            simpa [verifySteps, hc] using h
          exact ih (prior ++ [c]) hnew hr

/-- Acceptance enforces formula well-formedness in `verify` and implies
falsity under full recursive quantified semantics. -/
theorem check_sound (F : Formula) (p : ByteArray)
    (h : check F p = true) : ¬ Truth F := by
  intro hTruth
  cases hd : decode p with
  | none => simp [check, hd] at h
  | some steps =>
      have hv : verify F steps = true := by simpa [check, hd] using h
      simp only [verify, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨⟨hWF, _⟩, hsome⟩, hlast⟩
      obtain ⟨final, hfinal⟩ := Option.isSome_iff_exists.mp hsome
      have hcorrect := verifySteps_results F steps [] final hfinal
      have hs : ∀ d ∈ final, SoundClause F d :=
        verifySteps_sound F steps [] final hWF hTruth (by simp) hfinal
      cases hget : steps.getLast? with
      | none => simp [hget] at hlast
      | some s =>
          have hempty : s.result = ([] : Clause) := by simpa [hget] using hlast
          obtain ⟨pre, hsteps⟩ := List.getLast?_eq_some_iff.mp hget
          subst steps
          have hmem : ([] : Clause) ∈ final := by
            rw [hcorrect]
            simp [hempty]
          have hfalse := hs [] hmem (fun _ ↦ false)
          simp [Clause.eval] at hfalse

theorem check_wellFormed (F : Formula) (p : ByteArray)
    (h : check F p = true) : wellFormed F = true := by
  cases hd : decode p with
  | none => simp [check, hd] at h
  | some steps =>
      have hv : verify F steps = true := by simpa [check, hd] using h
      simp only [verify, Bool.and_eq_true] at hv
      exact hv.1.1.1

theorem check_accepted (F : Formula) (p : ByteArray)
    (h : check F p = true) : wellFormed F = true ∧ ¬ Truth F :=
  ⟨check_wellFormed F p h, check_sound F p h⟩

def qResolutionSystem : ChessPerfectPlay.ProofSystems.ProofSystem Formula where
  check := check
  Valid := fun F ↦ ¬ Truth F
  sound := check_sound

end ChessPerfectPlay.QResolution
