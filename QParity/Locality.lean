module

public import QParity.Coding

@[expose] public noncomputable section

namespace QParity

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [LinearOrder α] {m w : Nat}
variable {D : OrderedTests α m}

/-- Each undirected edge contributes one direction with increasing index. -/
theorem oriented_count (different : ∀ (x : Cube α) (i : α),
    D.winner x ≠ D.winner (flip x i)) :
    Fintype.card (Cube α) * Fintype.card α =
      2 * ((univ : Finset (Cube α × α)).filter (fun (p : Cube α × α) => D.oriented p.1 p.2)).card := by
  let S := (univ : Finset (Cube α × α)).filter (fun p => D.oriented p.1 p.2)
  let f : (Cube α × α) → Cube α × α := fun p => (flip p.1 p.2,p.2)
  have invol (p : Cube α × α) : f (f p) = p := by
    rcases p with ⟨x,i⟩
    simp [f]
  have mem_iff (p : Cube α × α) : f p ∈ S ↔ p ∉ S := by
    have hm (v : Cube α × α) : v ∈ S ↔ D.oriented v.1 v.2 := by
      change v ∈ univ.filter (fun p : Cube α × α => D.oriented p.1 p.2) ↔ _
      simp
    rw [hm,hm]
    simp only [OrderedTests.oriented, f, flip_twice]
    exact lt_iff_le_and_ne.trans (and_iff_left_of_imp (fun _ => (different _ _).symm))
      |>.trans not_lt.symm
  let equiv : (Cube α × α) ≃ (S × Bool) := {
    toFun := fun p => if hp : p ∈ S then (⟨p,hp⟩,false)
      else (⟨f p,(mem_iff p).2 hp⟩,true)
    invFun := fun v => if v.2 then f v.1.val else v.1.val
    left_inv := fun p => by
      by_cases hp : p ∈ S <;> simp [hp, invol]
    right_inv := by
      rintro ⟨⟨p,hp⟩,b⟩
      have hf := (mem_iff p).not.2 (not_not_intro hp)
      cases b <;> simp [hp,hf,invol] }
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm S.card 2]
    using Fintype.card_congr equiv

theorem Witnesses.forced_count (W : Witnesses D w)
    (different : ∀ (x : Cube α) (i : α), D.winner x ≠ D.winner (flip x i)) :
    (Fintype.card (Cube α) * Fintype.card (Equiv.Perm α)) * Fintype.card α ≤
     2 * w * ∑ p : Cube α × Equiv.Perm α, (W.forced p.1 p.2).card := by
  classical
  let S := (univ : Finset (Cube α × α)).filter (fun p => D.oriented p.1 p.2)
  let C := (univ : Finset (Cube α × α)).filter (fun p => D.critical p.1 p.2)
  let T (p : Cube α × α) := (lastOrders (W.support p.1 p.2) p.2).card
  have hs : S ⊆ C := fun p hp => mem_filter.2 ⟨mem_univ _,
    D.oriented_critical _ _ (mem_filter.1 hp).2⟩
  have hcard (p) (hp : p ∈ S) : Fintype.card (Equiv.Perm α) ≤ w * T p := by
    have hc := D.oriented_critical _ _ (mem_filter.1 hp).2
    rw [← lastOrders_partition _ (W.mem _ _ hc)]
    exact Nat.mul_le_mul_right _ (W.size _ _ hc)
  have swap :
      ∑ p ∈ C, T p = ∑ p : Cube α × Equiv.Perm α, (W.forced p.1 p.2).card := by
    simp only [C, T, Finset.sum_filter, lastOrders, Witnesses.forced, Finset.card_filter,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hc : D.critical x i <;> simp [hc]
  calc
    _ = 2 * (S.card * Fintype.card (Equiv.Perm α)) := by
      have hh : Fintype.card (Cube α) * Fintype.card α = 2 * S.card :=
        oriented_count different
      calc
        _ = (Fintype.card (Cube α) * Fintype.card α) *
              Fintype.card (Equiv.Perm α) := by ac_rfl
        _ = _ := by rw [hh, mul_assoc]
    _ = 2 * ∑ _ ∈ S, Fintype.card (Equiv.Perm α) := by simp
    _ ≤ 2 * ∑ p ∈ S, w * T p := Nat.mul_le_mul_left _ (sum_le_sum hcard)
    _ = 2 * (w * ∑ p ∈ S, T p) := by rw [← mul_sum]
    _ ≤ 2 * (w * ∑ p ∈ C, T p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hs))
    _ = _ := by rw [swap, mul_assoc]

theorem Witnesses.exp_bound (W : Witnesses D w)
    (different : ∀ (x : Cube α) (i : α), D.winner x ≠ D.winner (flip x i)) :
    2 ^ Fintype.card α ≤ m ^ (2 * w) := by
  classical
  let I := Cube α × Equiv.Perm α
  let N : ℝ := Fintype.card I
  let b (p : I) : ℝ := (W.forced p.1 p.2).card
  let avg : ℝ := ∑ p : I, N⁻¹ * b p
  have hN : 0 < N := by
    let : Nonempty I := ⟨(fun _ => false,Equiv.refl α)⟩
    change (0:ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos (α := I))
  have hn : N ≠ 0 := hN.ne'
  have sumweight : (∑ _ : I, N⁻¹) = 1 := by
    simp [N, nsmul_eq_mul, hn]
  have card' : (Fintype.card α : ℝ) ≤ (2*w) * avg := by
    have HC : N * Fintype.card α ≤ (2*w) * ∑ p : I, b p := by
      simp only [N,b,I,Fintype.card_prod]
      exact_mod_cast W.forced_count different
    apply (mul_le_mul_iff_right₀ hN).1
    dsimp only [avg]
    rw [← mul_sum]
    convert HC using 1
    field_simp
  have jensen : (2:ℝ) ^ avg ≤ ∑ p : I, N⁻¹ * (2:ℝ) ^ b p :=
    (convexOn_rpow_left (by norm_num : (0:ℝ)<2)).map_sum_le
      (fun _ _ => inv_nonneg.mpr hN.le) sumweight (fun _ _ => Set.mem_univ _)
  have mass : ∑ p : I, N⁻¹ * (2:ℝ) ^ b p ≤ m := by
    have hg (π : Equiv.Perm α) : (∑ x : Cube α, (2:ℝ) ^ b (x,π)) ≤
        (m:ℝ) * Fintype.card (Cube α) := by
      simp only [b, Real.rpow_natCast, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      exact_mod_cast W.code_count π
    have hs : (∑ p : I, (2:ℝ) ^ b p) ≤ (m:ℝ) * N := by
      simp only [I,Fintype.sum_prod_type]
      rw [sum_comm]
      calc
        _ ≤ ∑ _ : Equiv.Perm α, (m:ℝ) * Fintype.card (Cube α) :=
          sum_le_sum (fun π _ => hg π)
        _ = _ := by simp [N,I,Fintype.card_prod,nsmul_eq_mul]; ring
    rw [← mul_sum]
    calc
      _ ≤ N⁻¹ * ((m:ℝ) * N) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN.le)
      _ = _ := by field_simp
  have he : (2:ℝ) ^ (Fintype.card α : ℝ) ≤ (m:ℝ) ^ ((2*w : Nat) : ℝ) := by
    calc
      _ ≤ (2:ℝ) ^ ((2*w) * avg) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) card'
      _ = ((2:ℝ) ^ avg) ^ ((2*w : Nat) : ℝ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        push_cast
        rfl
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (jensen.trans mass)
        (Nat.cast_nonneg _)
  rw [Real.rpow_natCast, Real.rpow_natCast] at he
  exact_mod_cast he

/-- A covering first-match list with local failures needs exponentially many
rules for a target changed by every single-coordinate flip. -/
theorem OrderedTests.exp_bound (hlocal : ∀ j, LocalFailure w (D.test j))
    (different : ∀ (x : Cube α) (i : α), D.winner x ≠ D.winner (flip x i)) :
    2 ^ Fintype.card α ≤ m ^ (2 * w) := by
  obtain ⟨W⟩ := witnesses_of_local D hlocal
  exact W.exp_bound different

end QParity
