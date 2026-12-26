module

public import QParity.Kernel.Composition

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- Removing a final universal binder replaces the matrix predicate by its
conjunction over both values, with every earlier binder left in place. -/
theorem quantified_snoc_all (bs : List Binder) (v : Nat)
    (M : (Nat → Bool) → Bool) (a : Nat → Bool) :
    quantified (bs ++ [(.all, v)]) M a ↔
      quantified bs (fun ρ ↦ M (Function.update ρ v false) &&
        M (Function.update ρ v true)) a := by
  induction bs generalizing a with
  | nil => simp [quantified, Bool.and_eq_true]
  | cons b bs ih =>
      cases b with
      | mk q x =>
          cases q <;> simp [quantified, ih]

/-- The analogous final existential binder becomes disjunction. -/
theorem quantified_snoc_ex (bs : List Binder) (v : Nat)
    (M : (Nat → Bool) → Bool) (a : Nat → Bool) :
    quantified (bs ++ [(.ex, v)]) M a ↔
      quantified bs (fun ρ ↦ M (Function.update ρ v false) ||
        M (Function.update ρ v true)) a := by
  induction bs generalizing a with
  | nil => simp [quantified, Bool.or_eq_true]
  | cons b bs ih =>
      cases b with
      | mk q x =>
          cases q <;> simp [quantified, ih]

end ChessPerfectPlay.QResolution.Continuation
