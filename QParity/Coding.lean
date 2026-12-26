module

public import QParity.Cube

@[expose] public noncomputable section

namespace QParity

open Finset
open scoped BigOperators

open Classical in
def flip {α : Type*} (x : Cube α) (i : α) : Cube α :=
  Function.update x i (!x i)

@[simp] theorem flip_same {α : Type*} (x : Cube α) (i : α) :
    flip x i i = !x i := by simp [flip]

theorem flip_other {α : Type*} (x : Cube α) {i j : α} (h : j ≠ i) :
    flip x i j = x j := by simp [flip,h]

@[simp] theorem flip_twice {α : Type*} (x : Cube α) (i : α) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j=i
  · simp [h]
  · rw [flip_other _ h, flip_other _ h]

/-- A failed test has a small witness to failure, even after every
coordinate outside the witness is changed. -/
def LocalFailure {α : Type*} (w : Nat) (test : Cube α → Bool) : Prop :=
  ∀ x, test x = false → ∃ S : Finset α, S.card ≤ w ∧
    ∀ y, (∀ i ∈ S, y i = x i) → test y = false

section Permutation

variable {α : Type*} [Fintype α] [LinearOrder α]

def IsLast (π : Equiv.Perm α) (S : Finset α) (i : α) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, π j ≤ π i

omit [Fintype α] in
theorem isLast_unique (π : Equiv.Perm α) (S : Finset α) (hs : S.Nonempty) :
    ∃! i, IsLast π S i := by
  classical
  have him := hs.image π
  obtain ⟨i,hi,he⟩ := mem_image.1 (max'_mem _ him)
  refine ⟨i, ⟨hi,?_⟩,?_⟩
  · intro j hj
    rw [he]
    exact le_max' _ _ (mem_image_of_mem π hj)
  · intro j hj
    exact π.injective (le_antisymm
      (by rw [he]; exact le_max' _ _ (mem_image_of_mem π hj.1))
      (hj.2 i hi))

open Classical in
def lastOrders (S : Finset α) (i : α) : Finset (Equiv.Perm α) :=
  univ.filter (fun π => IsLast π S i)

omit [Fintype α] in
lemma last_swap (S : Finset α) {i j : α} (hi : i∈S) (hj : j∈S)
    (π : Equiv.Perm α) :
    IsLast (π.trans (Equiv.refl α)) S i ↔
      IsLast ((Equiv.swap i j).trans π) S j := by
  have swap_mem (k : α) (hk : k ∈ S) : Equiv.swap i j k ∈ S := by
    by_cases hki : k = i
    · subst k
      simpa using hj
    · by_cases hkj : k = j
      · subst k
        simpa using hi
      · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
  constructor
  · intro hl
    refine ⟨hj,?_⟩
    intro k hk
    simpa using hl.2 (Equiv.swap i j k) (swap_mem k hk)
  · intro hl
    refine ⟨hi,?_⟩
    intro k hk
    simpa using hl.2 (Equiv.swap i j k) (swap_mem k hk)

theorem lastOrders_card_eq (S : Finset α) {i j : α} (hi : i∈S) (hj : j∈S) :
    (lastOrders S i).card = (lastOrders S j).card := by
  classical
  let f (π : Equiv.Perm α) := (Equiv.swap i j).trans π
  have invol (π : Equiv.Perm α) : f (f π) = π := by
    ext k
    simp [f]
  apply Finset.card_bij (fun π _ => f π)
  · intro π hp
    have h : IsLast π S i := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,(last_swap S hi hj π).1 h⟩
  · intro π _ ρ _ h
    simpa only [invol] using congrArg f h
  · intro π hp
    have h : IsLast π S j := (mem_filter.mp hp).2
    refine ⟨f π, mem_filter.mpr ⟨mem_univ _,?_⟩,invol π⟩
    apply (last_swap S hi hj (f π)).2
    change IsLast (f (f π)) S j
    simpa only [invol] using h

theorem lastOrders_partition (S : Finset α) {i : α} (hi : i∈S) :
    S.card * (lastOrders S i).card = Fintype.card (Equiv.Perm α) := by
  classical
  calc
    _ = ∑ j ∈ S, (lastOrders S j).card := by
      calc
        _ = ∑ _ ∈ S, (lastOrders S i).card := by simp
        _ = _ := sum_congr rfl fun j hj => lastOrders_card_eq S hi hj
    _ = ∑ π : Equiv.Perm α, ∑ j ∈ S, if IsLast π S j then 1 else 0 := by
      simp only [lastOrders, card_filter]
      rw [sum_comm]
    _ = _ := by
      have h (π : Equiv.Perm α) :
          (∑ j ∈ S, if IsLast π S j then (1:Nat) else 0) = 1 := by
        obtain ⟨j,hj,hu⟩ := isLast_unique π S ⟨i,hi⟩
        rw [sum_eq_single j]
        · simp [hj]
        · intro k _ hne
          exact ite_eq_right (fun hk => hne (hu k hk))
        · exact fun hn => (hn hj.1).elim
      simp [h]

end Permutation

section Coding

variable {α : Type*} [Fintype α] [LinearOrder α] {m w : Nat}

structure OrderedTests (α : Type*) (m : Nat) where
  test : Fin m → Cube α → Bool
  winner : Cube α → Fin m
  fires : ∀ x, test (winner x) x = true
  earliest : ∀ x j, test j x = true → winner x ≤ j

variable (D : OrderedTests α m)

def OrderedTests.critical (x : Cube α) (i : α) : Prop := D.test (D.winner x) (flip x i) = false

def OrderedTests.oriented (x : Cube α) (i : α) : Prop := D.winner x < D.winner (flip x i)

instance (x : Cube α) (i : α) : Decidable (D.oriented x i) := by
  unfold OrderedTests.oriented
  infer_instance

omit [Fintype α] [LinearOrder α] in
lemma OrderedTests.oriented_critical (x : Cube α) (i : α) (h : D.oriented x i) : D.critical x i := by
  unfold critical
  by_contra! hn
  exact (not_le_of_gt h) (D.earliest _ _ (Bool.eq_true_of_not_eq_false hn))

/-- The certificate sets are chosen separately for each critical edge. -/
structure Witnesses (D : OrderedTests α m) (w : Nat) where
  support : Cube α → α → Finset α
  size : ∀ x i, D.critical x i → (support x i).card ≤ w
  mem : ∀ x i, D.critical x i → i ∈ support x i
  fails : ∀ x i, D.critical x i → ∀ y,
    (∀ j ∈ support x i, y j = flip x i j) → D.test (D.winner x) y = false

omit [Fintype α] in
theorem witnesses_of_local (h : ∀ j, LocalFailure w (D.test j)) : Nonempty (Witnesses D w) := by
  classical
  have form (x : Cube α) (i : α) :
      ∃ S : Finset α, D.critical x i →
        S.card ≤ w ∧ i ∈ S ∧
          ∀ y, (∀ j ∈ S, y j = flip x i j) → D.test (D.winner x) y = false := by
    by_cases hc : D.critical x i
    · obtain ⟨S,hs,hfail⟩ := h (D.winner x) (flip x i) hc
      refine ⟨S,fun _ => ⟨hs,?_,hfail⟩⟩
      by_contra hn
      have hx := hfail x (fun j hj => (flip_other x (show j≠i by
        rintro rfl; exact hn hj)).symm)
      rw [D.fires] at hx
      cases hx
    · exact ⟨∅, fun h => (hc h).elim⟩
  choose S hS using form
  exact ⟨⟨S, fun x i h => (hS x i h).1, fun x i h => (hS x i h).2.1,
    fun x i h => (hS x i h).2.2⟩⟩

variable {D} (W : Witnesses D w)

open Classical in
def Witnesses.forced (x : Cube α) (π : Equiv.Perm α) : Finset α :=
  univ.filter (fun i => D.critical x i ∧ IsLast π (W.support x i) i)

def AgreesOutside (F : Finset α) (x r : Cube α) : Prop :=
  ∀ i ∉ F, r i = x i

lemma earlierDifference (π : Equiv.Perm α) (x y : Cube α) (hne : x ≠ y) :
    ∃ i, x i ≠ y i ∧ ∀ j, π j < π i → x j = y j := by
  classical
  let D := univ.filter (fun i => x i ≠ y i)
  have hn : D.Nonempty := by
    by_contra hh
    exact hne (funext fun j => by by_contra h; exact hh ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨i, hi, he⟩ := mem_image.mp (min'_mem _ (hn.image π))
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  intro j hj
  by_contra h
  have hj' : π j ∈ D.image π := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (not_le_of_gt hj) (he ▸ min'_le _ _ hj')

theorem Witnesses.code_unique (π : Equiv.Perm α) {x y r : Cube α}
    (hwin : D.winner x = D.winner y)
    (hx : AgreesOutside (W.forced x π) x r)
    (hy : AgreesOutside (W.forced y π) y r) : x = y := by
  classical
  by_contra! hn
  obtain ⟨i,hxy,hearlier⟩ := earlierDifference π x y hn
  have force_absent {u v : Cube α} (hne : u i ≠ v i)
      (hprev : ∀ j, π j < π i → u j = v j)
      (hw : D.winner u = D.winner v) : i ∉ W.forced u π := by
    intro hi
    obtain ⟨hc,hl⟩ := (mem_filter.mp hi).2
    have hf := W.fails u i hc v (fun j hj => by
      by_cases hji : j=i
      · subst j
        rw [flip_same]
        cases h1 : u i <;> cases h2 : v i <;> simp_all
      · rw [flip_other _ hji]
        exact (hprev j (lt_of_le_of_ne (hl.2 j hj)
          (fun e => hji (π.injective e)))).symm)
    rw [hw, D.fires] at hf
    cases hf
  exact hxy ((hx i (force_absent hxy hearlier hwin)).symm.trans
    (hy i (force_absent (Ne.symm hxy) (fun j h => (hearlier j h).symm) hwin.symm)))

def codeEquiv (F : Finset α) (x : Cube α) :
    {r : Cube α // AgreesOutside F x r} ≃ (F → Bool) where
  toFun r i := r.val i
  invFun v := ⟨fun i => if h : i∈F then v ⟨i,h⟩ else x i, fun i h => by simp [h]⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    by_cases h : i∈F
    · simp [h]
    · simp [h, r.prop i h]
  right_inv v := by
    funext i
    simp [i.prop]

theorem Witnesses.code_count (π : Equiv.Perm α) :
    ∑ x : Cube α, 2^(W.forced x π).card ≤ m * 2^Fintype.card α := by
  classical
  let I := (x : Cube α) × (W.forced x π → Bool)
  let f : I → Fin m × Cube α := fun x => (D.winner x.1, ((codeEquiv (W.forced x.1 π) x.1).symm x.2).val)
  have hinj : Function.Injective f := by
    intro x y h
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    have hwin : D.winner x = D.winner y := congrArg Prod.fst h
    have hcode : ((codeEquiv (W.forced x π) x).symm u).val =
        ((codeEquiv (W.forced y π) y).symm v).val := congrArg Prod.snd h
    have hxy : x = y := W.code_unique π hwin
      (((codeEquiv _ x).symm u).prop)
      (by rw [hcode]; exact ((codeEquiv _ y).symm v).prop)
    subst y
    have hv := (codeEquiv (W.forced x π) x).symm.injective (Subtype.ext hcode)
    subst v
    rfl
  have hc := Fintype.card_le_of_injective f hinj
  simpa [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun] using hc

end Coding

end QParity
