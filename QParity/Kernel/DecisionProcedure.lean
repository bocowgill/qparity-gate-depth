module

public import QParity.Kernel.Elimination

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- The finite distributive identity underlying one existential elimination
step. The lists will later be the side-clause truth values for the positive
and negative pivot occurrences. -/
theorem all_pairwise_or (xs ys : List Bool) :
    (xs.all id || ys.all id) =
      xs.all (fun x ↦ ys.all (fun y ↦ x || y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change (x && xs.all id || ys.all id) =
        (ys.all (fun y ↦ x || y) &&
          xs.all (fun x ↦ ys.all (fun y ↦ x || y)))
      rw [← ih]
      cases x with
      | true =>
          have ht : ys.all (fun _ ↦ true) = true := by simp
          simp only [Bool.true_and, Bool.true_or, ht]
      | false =>
          simp only [Bool.false_and, Bool.false_or]
          have hid : (fun y : Bool ↦ y) = id := rfl
          rw [hid]
          cases xs.all id <;> cases ys.all id <;> decide

/-- The common pivot-free clauses are required in both truth branches. -/
theorem all_pairwise_or_with_free (free : Bool) (xs ys : List Bool) :
    ((free && xs.all id) || (free && ys.all id)) =
      (free && xs.all (fun x ↦ ys.all (fun y ↦ x || y))) := by
  rw [← all_pairwise_or]
  cases free <;> simp

/-- Evaluation of a clause at an updated pivot is the disjunction of the
matching pivot literal and all the other literals. -/
theorem clause_eval_update (c : Clause) (v : Nat) (a : Nat → Bool)
    (b : Bool) :
    c.eval (Function.update a v b) =
      (hasLiteral c v b || (otherLiterals c v).eval a) := by
  induction c with
  | nil => simp [Clause.eval, hasLiteral, otherLiterals]
  | cons l ls ih =>
      cases l with
      | mk w positive =>
          by_cases hw : w = v
          · subst w
            cases positive <;> cases b <;>
              grind [Clause.eval, hasLiteral, otherLiterals, Literal.eval,
                Function.update]
          · cases positive <;> cases b <;>
              grind [Clause.eval, hasLiteral, otherLiterals, Literal.eval,
                Function.update]

def pivotFree (M : List Clause) (v : Nat) : List Clause :=
  M.filter (fun c ↦ !hasLiteral c v true && !hasLiteral c v false)

def positiveSides (M : List Clause) (v : Nat) : List Clause :=
  (M.filter (fun c ↦ hasLiteral c v true)).map (fun c ↦ otherLiterals c v)

def negativeSides (M : List Clause) (v : Nat) : List Clause :=
  (M.filter (fun c ↦ hasLiteral c v false)).map (fun c ↦ otherLiterals c v)

/-- Pointwise factorization of the false pivot branch. Each clause has at
most one pivot sign, a property implied by canonicality. -/
theorem matrix_eval_false_factor (M : List Clause) (v : Nat)
    (a : Nat → Bool)
    (hNoBoth : ∀ c ∈ M, ¬(hasLiteral c v true = true ∧
      hasLiteral c v false = true)) :
    M.all (fun c ↦ c.eval (Function.update a v false)) =
      ((pivotFree M v).all (fun c ↦ c.eval a) &&
        (positiveSides M v).all (fun c ↦ c.eval a)) := by
  induction M with
  | nil => simp [pivotFree, positiveSides]
  | cons c cs ih =>
      have hc := hNoBoth c (by simp)
      have hs : ∀ d ∈ cs, ¬(hasLiteral d v true = true ∧
          hasLiteral d v false = true) := by
        intro d hd
        exact hNoBoth d (by simp [hd])
      have ih := ih hs
      simp only [pivotFree, positiveSides, List.filter_cons,
        List.all_cons] at ih ⊢
      rw [clause_eval_update]
      by_cases hp : hasLiteral c v true = true
      · have hn : hasLiteral c v false = false := by
          cases h : hasLiteral c v false <;> simp_all
        simp [hp, hn, ih]
        ac_rfl
      · have hp0 : hasLiteral c v true = false := by
          cases h : hasLiteral c v true <;> simp_all
        by_cases hn : hasLiteral c v false = true
        · simp [hp0, hn, ih]
        · have hn0 : hasLiteral c v false = false := by
            cases h : hasLiteral c v false <;> simp_all
          have hself : Function.update a v (a v) = a := by
            funext x
            by_cases hx : x = v <;> simp [Function.update, hx]
          have heval : c.eval a = (otherLiterals c v).eval a := by
            have hu := clause_eval_update c v a (a v)
            rw [hself] at hu
            cases hb : a v <;> simp [hp0, hn0, hb] at hu <;> exact hu
          have ih' :
              (cs.all fun d ↦ hasLiteral d v false || (otherLiterals d v).eval a) =
                ((cs.all fun d ↦ hasLiteral d v true || hasLiteral d v false || d.eval a) &&
                  (cs.all fun d ↦ !hasLiteral d v true || (otherLiterals d v).eval a)) := by
            simpa [pivotFree, positiveSides, clause_eval_update] using ih
          simp [hp0, hn0, heval, clause_eval_update]
          rw [ih']
          ac_rfl

/-- The true pivot branch is symmetric. -/
theorem matrix_eval_true_factor (M : List Clause) (v : Nat)
    (a : Nat → Bool)
    (hNoBoth : ∀ c ∈ M, ¬(hasLiteral c v true = true ∧
      hasLiteral c v false = true)) :
    M.all (fun c ↦ c.eval (Function.update a v true)) =
      ((pivotFree M v).all (fun c ↦ c.eval a) &&
        (negativeSides M v).all (fun c ↦ c.eval a)) := by
  induction M with
  | nil => simp [pivotFree, negativeSides]
  | cons c cs ih =>
      have hc := hNoBoth c (by simp)
      have hs : ∀ d ∈ cs, ¬(hasLiteral d v true = true ∧
          hasLiteral d v false = true) := by
        intro d hd
        exact hNoBoth d (by simp [hd])
      have ih := ih hs
      simp only [pivotFree, negativeSides, List.filter_cons,
        List.all_cons] at ih ⊢
      rw [clause_eval_update]
      by_cases hn : hasLiteral c v false = true
      · have hp : hasLiteral c v true = false := by
          cases h : hasLiteral c v true <;> simp_all
        simp [hp, hn, ih]
        ac_rfl
      · have hn0 : hasLiteral c v false = false := by
          cases h : hasLiteral c v false <;> simp_all
        by_cases hp : hasLiteral c v true = true
        · simp [hp, hn0, ih]
        · have hp0 : hasLiteral c v true = false := by
            cases h : hasLiteral c v true <;> simp_all
          have hself : Function.update a v (a v) = a := by
            funext x
            by_cases hx : x = v <;> simp [Function.update, hx]
          have heval : c.eval a = (otherLiterals c v).eval a := by
            have hu := clause_eval_update c v a (a v)
            rw [hself] at hu
            cases hb : a v <;> simp [hp0, hn0, hb] at hu <;> exact hu
          have ih' :
              (cs.all fun d ↦ hasLiteral d v true || (otherLiterals d v).eval a) =
                ((cs.all fun d ↦ hasLiteral d v true || hasLiteral d v false || d.eval a) &&
                  (cs.all fun d ↦ !hasLiteral d v false || (otherLiterals d v).eval a)) := by
            simpa [pivotFree, negativeSides, clause_eval_update] using ih
          simp [hp0, hn0, heval, clause_eval_update]
          rw [ih']
          ac_rfl

/-- This is the raw Davis–Putnam clause multiset. Opposite-sign duplicate
literals in a generated resolvent are retained at this semantic stage. -/
def rawEliminate (M : List Clause) (v : Nat) : List Clause :=
  pivotFree M v ++
    (positiveSides M v).flatMap (fun p ↦
      (negativeSides M v).map (fun n ↦ p ++ n))

theorem clause_eval_append (c d : Clause) (a : Nat → Bool) :
    (c ++ d).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => simp only [List.nil_append, Clause.eval, List.any_nil, Bool.false_or]
  | cons l ls ih =>
      change (l.eval a || Clause.eval (ls ++ d) a) =
        ((l.eval a || Clause.eval ls a) || Clause.eval d a)
      rw [ih]
      exact (Bool.or_assoc _ _ _).symm

/-- Semantic one-step existential elimination before canonicalizing or
omitting tautological resolvents. -/
theorem raw_eliminate_eval (M : List Clause) (v : Nat)
    (a : Nat → Bool)
    (hNoBoth : ∀ c ∈ M, ¬(hasLiteral c v true = true ∧
      hasLiteral c v false = true)) :
    ((M.all (fun c ↦ c.eval (Function.update a v false))) ||
      (M.all (fun c ↦ c.eval (Function.update a v true)))) =
        (rawEliminate M v).all (fun c ↦ c.eval a) := by
  rw [matrix_eval_false_factor M v a hNoBoth,
    matrix_eval_true_factor M v a hNoBoth]
  have hb := all_pairwise_or_with_free
    ((pivotFree M v).all (fun c ↦ c.eval a))
    ((positiveSides M v).map (fun c ↦ c.eval a))
    ((negativeSides M v).map (fun c ↦ c.eval a))
  simpa [rawEliminate, List.all_append, List.all_flatMap,
    List.all_map, clause_eval_append, Function.comp_def] using hb

theorem canonical_pairwise (c : Clause) (h : canonical c = true) :
    c.Pairwise (fun a b ↦ a.var < b.var) := by
  let _ : IsTrans Literal (fun a b ↦ a.var < b.var) :=
    ⟨fun _ _ _ hab hbc ↦ lt_trans hab hbc⟩
  induction c with
  | nil => simp
  | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b tail =>
          have hab : a.var < b.var := by
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
          have hrest : canonical (b :: tail) = true :=
            (Bool.and_eq_true_iff.mp h).2
          exact List.Pairwise.cons_cons_of_trans hab (ih hrest)

theorem pairwise_canonical (c : Clause)
    (h : c.Pairwise (fun a b ↦ a.var < b.var)) : canonical c = true := by
  let _ : IsTrans Literal (fun a b ↦ a.var < b.var) :=
    ⟨fun _ _ _ hab hbc ↦ lt_trans hab hbc⟩
  induction c with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          obtain ⟨hab, hrest⟩ :=
            List.pairwise_cons_cons_iff_of_trans.mp h
          simp [canonical, hab, ih hrest]

theorem canonical_otherLiterals (c : Clause) (v : Nat)
    (h : canonical c = true) : canonical (otherLiterals c v) = true := by
  apply pairwise_canonical
  exact (canonical_pairwise c h).filter _

theorem canonical_no_both (c : Clause) (v : Nat)
    (h : canonical c = true) :
    ¬(hasLiteral c v true = true ∧ hasLiteral c v false = true) := by
  have hp := canonical_pairwise c h
  have hv : (c.map Literal.var).Nodup := by
    have hpair : (c.map Literal.var).Pairwise (· < ·) := by
      simpa [List.pairwise_map] using hp
    exact hpair.nodup
  intro hboth
  obtain ⟨lp, hmp, hpos⟩ := List.any_eq_true.mp hboth.1
  obtain ⟨ln, hmn, hneg⟩ := List.any_eq_true.mp hboth.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpos hneg
  have heq : lp = ln := by
    -- In a canonical clause, equal variable names identify the same literal.
    exact (List.inj_on_of_nodup_map hv hmp hmn
      (hpos.1.trans hneg.1.symm))
  subst ln
  simp_all

theorem raw_eliminate_eval_of_canonical (M : List Clause) (v : Nat)
    (a : Nat → Bool) (hCanonical : ∀ c ∈ M, canonical c = true) :
    ((M.all (fun c ↦ c.eval (Function.update a v false))) ||
      (M.all (fun c ↦ c.eval (Function.update a v true)))) =
        (rawEliminate M v).all (fun c ↦ c.eval a) :=
  raw_eliminate_eval M v a (fun c hc ↦
    canonical_no_both c v (hCanonical c hc))

theorem clause_eval_both (c : Clause) (v : Nat) (a : Nat → Bool)
    (hNoBoth : ¬(hasLiteral c v true = true ∧
      hasLiteral c v false = true)) :
    (c.eval (Function.update a v false) &&
      c.eval (Function.update a v true)) =
        (otherLiterals c v).eval a := by
  rw [clause_eval_update, clause_eval_update]
  cases hp : hasLiteral c v true <;>
    cases hn : hasLiteral c v false <;>
    simp_all

theorem universal_raw_eval (M : List Clause) (v : Nat)
    (a : Nat → Bool) (hCanonical : ∀ c ∈ M, canonical c = true) :
    ((M.all (fun c ↦ c.eval (Function.update a v false))) &&
      (M.all (fun c ↦ c.eval (Function.update a v true)))) =
        ((M.map (fun c ↦ otherLiterals c v)).all (fun c ↦ c.eval a)) := by
  induction M with
  | nil => simp
  | cons c cs ih =>
      have hc : canonical c = true := hCanonical c (by simp)
      have hs : ∀ d ∈ cs, canonical d = true := by
        intro d hd
        exact hCanonical d (by simp [hd])
      have ht := ih hs
      simp only [List.all_cons, List.map_cons]
      rw [← clause_eval_both c v a (canonical_no_both c v hc)]
      rw [← ht]
      ac_rfl

end ChessPerfectPlay.QResolution.Continuation
