module

public import QParity.Lower

@[expose] public noncomputable section

namespace QParity

/-- Running parity of inputs with names 0 through r-1. -/
def prefixParity (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | r+1 => xor (prefixParity x r) (x r)

def extend {n : Nat} (x : Cube (Fin n)) (i : Nat) : Bool :=
  if h : i < n then x ⟨i,h⟩ else false

def parity {n : Nat} (x : Cube (Fin n)) : Bool := prefixParity (extend x) n

lemma prefixParity_agrees {x y : Nat → Bool} {r : Nat} (h : ∀ i < r, x i = y i) :
    prefixParity x r = prefixParity y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prefixParity,prefixParity, h r (by omega), ih (fun i hi => h i (by omega))]

lemma prefixParity_flipped {x y : Nat → Bool} {r j : Nat} (hj : j < r)
    (hd : y j = !x j) (hh : ∀ i < r, i ≠ j → x i = y i) :
    prefixParity y r = !prefixParity x r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : j = r
    · subst j
      have h := prefixParity_agrees (r := r) (fun i hi => hh i (by omega) (by omega))
      rw [prefixParity,prefixParity,hd,← h]
      cases prefixParity x r <;> cases x r <;> rfl
    · rw [prefixParity,prefixParity,← hh r (by omega) (Ne.symm he),
        ih (by omega) (fun i hi => hh i (by omega))]
      cases prefixParity x r <;> cases x r <;> rfl

theorem parity_sensitive {n : Nat} (x : Cube (Fin n)) (i : Fin n) :
    parity x ≠ parity (flip x i) := by
  have h := prefixParity_flipped (x := extend x) (y := extend (flip x i))
    (r := n) (j := i.val) i.isLt
    (by simp [extend,i.isLt])
    (fun j hj hne => by
      have hn : (⟨j,hj⟩ : Fin n) ≠ i := fun e => hne (congrArg (fun u : Fin n => u.val) e)
      simp [extend,hj,flip_other _ hn])
  change parity (flip x i) = !parity x at h
  rw [h]
  cases parity x <;> decide

end QParity
