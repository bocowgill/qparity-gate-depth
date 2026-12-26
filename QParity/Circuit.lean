module

public import QParity.CircuitSyntax
public import QParity.Locality

@[expose] public noncomputable section

namespace QParity

open Finset

section Support

variable {α : Type*} [DecidableEq α] {k : Nat}

def Operand.support (s : Wire α k → Finset α) : Operand α k → Finset α
  | .const _ => ∅
  | .wire w _ => s w

def Circuit.support {j : Nat} (c : Circuit α j) : Wire α j → Finset α :=
  match c with
  | .nil => Sum.elim singleton Fin.elim0
  | .snoc p g => wireSnoc p.support
      (g.left.support p.support ∪ g.right.support p.support)

def DependsOn (f : Cube α → Bool) (S : Finset α) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

omit [DecidableEq α] in
lemma operand_depends (D : Wire α k → Cube α → Bool) (supp : Wire α k → Finset α)
    (h : ∀ w, DependsOn (D w) (supp w)) (a : Operand α k) :
    DependsOn (fun x => a.eval (fun w => D w x)) (a.support supp) := by
  intro x y hxy
  cases a with
  | const => rfl
  | wire w b => change xor (D w x) b = xor (D w y) b; rw [h w x y hxy]

theorem Circuit.depends (c : Circuit α k) (w : Wire α k) :
    DependsOn (fun x => c.eval x w) (c.support w) := by
  induction c with
  | nil =>
    rcases w with i|j
    · exact fun x y h => h i (mem_singleton_self _)
    · exact Fin.elim0 j
  | snoc c g ih =>
    rcases w with i|j
    · exact ih (.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Circuit.eval,Circuit.support,wireSnoc,Fin.lastCases_last]
        intro x y h
        have hleft := operand_depends _ _ ih g.left x y
          (fun i hi => h i (mem_union_left _ hi))
        have hright := operand_depends _ _ ih g.right x y
          (fun i hi => h i (mem_union_right _ hi))
        change g.op (g.left.eval (c.eval x)) (g.right.eval (c.eval x)) =
          g.op (g.left.eval (c.eval y)) (g.right.eval (c.eval y))
        exact congrArg₂ g.op hleft hright
      · simpa [Circuit.eval,Circuit.support,wireSnoc] using ih (.inr i)

lemma operand_card (c : Circuit α k)
    (h : ∀ w, (c.support w).card ≤ 2 ^ c.depth w) (a : Operand α k) :
    (a.support c.support).card ≤ 2 ^ a.depth c.depth := by
  cases a with
  | const => simp [Operand.support,Operand.depth]
  | wire w _ => exact h w

theorem Circuit.support_card (c : Circuit α k) (w : Wire α k) :
    (c.support w).card ≤ 2 ^ c.depth w := by
  induction c with
  | nil =>
    rcases w with i|j
    · simp [Circuit.support,Circuit.depth]
    · exact Fin.elim0 j
  | snoc c g ih =>
    rcases w with i|j
    · exact ih (.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Circuit.depth,Circuit.support,wireSnoc,Fin.lastCases_last]
        let d := max (g.left.depth c.depth) (g.right.depth c.depth)
        calc
          _ ≤ (g.left.support c.support).card + (g.right.support c.support).card :=
            card_union_le _ _
          _ ≤ 2^d + 2^d := Nat.add_le_add
            ((operand_card c ih _).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
            ((operand_card c ih _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
          _ = 2^(d+1) := by rw [pow_succ]; omega
      · simpa [Circuit.depth,Circuit.support,wireSnoc] using ih (.inr i)

end Support

section Restriction

variable {α : Type*} [DecidableEq α]

def fill (S : Finset α) (base : Cube α) (x : Cube S) : Cube α :=
  fun i => if hi : i ∈ S then x ⟨i,hi⟩ else base i

def OnFace (S : Finset α) (base x : Cube α) : Prop := ∀ i ∉ S, x i = base i

def SmallOnFace (S : Finset α) (base : Cube α) (f : Cube α → Bool) : Prop :=
  ∃ T : Finset α, T ⊆ S ∧ T.card ≤ 1 ∧
    ∀ x y, OnFace S base x → OnFace S base y → (∀ i ∈ T, x i = y i) → f x = f y

lemma SmallOnFace.erase {S : Finset α} {base : Cube α} {f : Cube α → Bool} (i : α)
    (h : SmallOnFace S base f) :
    SmallOnFace (S.erase i) base f := by
  obtain ⟨T,hT,hc,hd⟩ := h
  refine ⟨T.erase i, erase_subset_erase _ hT, (card_erase_le).trans hc, ?_⟩
  intro x y hx hy h
  refine hd x y (fun j hj => hx j (fun h => hj (mem_of_mem_erase h)))
    (fun j hj => hy j (fun h => hj (mem_of_mem_erase h))) (fun j hj => ?_)
  by_cases hji : j = i
  · subst j
    exact (hx _ (notMem_erase _ _)).trans (hy _ (notMem_erase _ _)).symm
  · exact h j (mem_erase.2 ⟨hji,hj⟩)

lemma small_comp {S : Finset α} {base : Cube α} {f g : Cube α → Bool}
    (hf : SmallOnFace S base f) (hg : SmallOnFace S base g) (op : Bool → Bool → Bool) :
    ∃ U : Finset α, U ⊆ S ∧ S.card ≤ U.card + 1 ∧
      (∀ r, SmallOnFace S base r → SmallOnFace U base r) ∧
      SmallOnFace U base (fun x => op (f x) (g x)) := by
  obtain ⟨T,hT,ht,df⟩ := hf
  obtain ⟨V,hV,hv,dg⟩ := hg
  let A := T ∪ V
  have ha : A ⊆ S := union_subset hT hV
  have hcard : A.card ≤ 2 := (card_union_le _ _).trans (by omega)
  have combine {U : Finset α} (hu : U ⊆ S) (hv : (A ∩ U).card ≤ 1) :
      SmallOnFace U base (fun x => op (f x) (g x)) := by
    refine ⟨A ∩ U, inter_subset_right, hv, ?_⟩
    intro x y hx hy he
    have hx' : OnFace S base x := fun j hj => hx j (fun hh => hj (hu hh))
    have hy' : OnFace S base y := fun j hj => hy j (fun hh => hj (hu hh))
    have h (j) (hj : j ∈ A) : x j = y j := by
      by_cases hi : j ∈ U
      · exact he j (mem_inter.2 ⟨hj,hi⟩)
      · exact (hx j hi).trans (hy j hi).symm
    change op (f x) (g x) = op (f y) (g y)
    rw [df x y hx' hy' (fun j hj => h j (mem_union_left _ hj)),
        dg x y hx' hy' (fun j hj => h j (mem_union_right _ hj))]
  by_cases h : A.card ≤ 1
  · exact ⟨S, Subset.rfl, by omega, (fun _ e => e), combine Subset.rfl
      ((card_le_card inter_subset_left).trans h)⟩
  · obtain ⟨i,hi⟩ := card_pos.1 (by omega : 0 < A.card)
    refine ⟨S.erase i, erase_subset _ _, ?_, (fun _ e => e.erase i),
      combine (erase_subset _ _) ?_⟩
    · rw [card_erase_of_mem (ha hi)]; omega
    · have hsub : A ∩ S.erase i ⊆ A.erase i := by
        intro j hj
        obtain ⟨hj,hjs⟩ := mem_inter.1 hj
        exact mem_erase.2 ⟨(mem_erase.1 hjs).1,hj⟩
      apply (card_le_card hsub).trans
      rw [card_erase_of_mem hi]
      omega

omit [DecidableEq α] in
lemma Operand.small {k : Nat} {D : Wire α k → Cube α → Bool} {S : Finset α} {base : Cube α}
    (h : ∀ w, SmallOnFace S base (D w)) (a : Operand α k) :
    SmallOnFace S base (fun x => a.eval (fun w => D w x)) := by
  cases a with
  | const => exact ⟨∅, empty_subset _, by simp, fun _ _ _ _ _ => rfl⟩
  | wire w b =>
    obtain ⟨T,hT,hc,hd⟩ := h w
    exact ⟨T,hT,hc,fun x y hx hy ha => congrArg (fun c => xor c b) (hd x y hx hy ha)⟩

theorem Circuit.face [Fintype α] {k : Nat} (c : Circuit α k) (base : Cube α) :
    ∃ S : Finset α, Fintype.card α ≤ S.card + k ∧
      ∀ w, SmallOnFace S base (fun x => c.eval x w) := by
  induction c with
  | nil =>
    refine ⟨univ, by simp, ?_⟩
    rintro (i|v)
    · exact ⟨{i},subset_univ _,by simp,fun x y _ _ h => h i (mem_singleton_self _)⟩
    · exact Fin.elim0 v
  | @snoc k c g ih =>
    obtain ⟨S,hS,h⟩ := ih
    obtain ⟨U,_,hu,keep,hh⟩ := small_comp (Operand.small h g.left) (Operand.small h g.right) g.op
    refine ⟨U,by omega,?_⟩
    intro w
    rcases w with i|j
    · exact keep _ (h (.inl i))
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Circuit.eval,wireSnoc,Fin.lastCases_last] using hh
      · simpa only [Circuit.eval,wireSnoc,Fin.lastCases_castSucc] using keep _ (h (.inr i))

end Restriction

end QParity
