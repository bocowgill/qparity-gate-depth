module

public import QParity.ThresholdLower

@[expose] public section

namespace QParity

/-- Leaves of an ordered XOR tree are a contiguous interval of inputs. -/
inductive Tree
  | leaf
  | node (left right : Tree)
  deriving Inhabited

def Tree.leaves : Tree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def Tree.gates : Tree → Nat
  | .leaf => 0
  | .node l r => l.gates + r.gates + 1

def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node l r => max l.depth r.depth + 1

theorem Tree.gates_leaves (t : Tree) : t.gates+1 = t.leaves := by
  induction t <;> simp_all [Tree.gates,Tree.leaves]
  omega

/-- The height bound matters, so an exact half split is unnecessary.
Fill the left subtree up to its capacity, reserving one right leaf. -/
def boundedTree : (h size : Nat) → Tree
  | 0,_ => .leaf
  | h+1,s =>
      if s ≤ 1 then .leaf else
        let l := min (2^h) (s-1)
        .node (boundedTree h l) (boundedTree h (s-l))

theorem boundedTree_spec (h s : Nat) (hpos : 0 < s) (hcap : s ≤ 2^h) :
    (boundedTree h s).leaves = s ∧ (boundedTree h s).depth ≤ h := by
  induction h generalizing s with
  | zero =>
    simp at hcap
    obtain rfl : s = 1 := by omega
    decide
  | succ h ih =>
    rw [boundedTree]
    split
    · simp [Tree.leaves,Tree.depth]; omega
    · rename_i hs
      let l := min (2^h) (s-1)
      have hD : 0 < 2^h := by positivity
      have hl : 0 < l := Nat.lt_min.mpr ⟨hD,by omega⟩
      have hc : l ≤ 2^h := min_le_left _ _
      have hright : 0 < s-l := by have := min_le_right (2^h) (s-1); omega
      have hr : s-l ≤ 2^h := by
        rw [pow_succ] at hcap
        rcases le_total (2^h) (s-1) with hs'| hs'
        · dsimp only [l]; rw [min_eq_left hs']; omega
        · dsimp only [l]; rw [min_eq_right hs']; omega
      obtain ⟨h₁,h₂⟩ := ih l hl hc
      obtain ⟨h₃,h₄⟩ := ih (s-l) hright hr
      change (boundedTree h l).leaves + (boundedTree h (s-l)).leaves = s ∧
        max (boundedTree h l).depth (boundedTree h (s-l)).depth + 1 ≤ h+1
      rw [h₁,h₃]
      exact ⟨by omega, Nat.succ_le_succ (max_le h₂ h₄)⟩

def blocks (h : Nat) : (count size : Nat) → List Tree
  | 0,_ => []
  | m+1,s =>
      let a := min (2^h) (s-m)
      boundedTree h a :: blocks h m (s-a)

theorem blocks_spec (h m n : Nat) (hm : m ≤ n) (hn : n ≤ m*2^h) :
    (blocks h m n).length = m ∧ ((blocks h m n).map Tree.leaves).sum = n ∧
      (∀ t ∈ blocks h m n, t.depth ≤ h) := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [blocks]
  | succ m ih =>
    let D := 2^h
    let a := min D (n-m)
    have hD : 0 < D := by dsimp [D]; positivity
    have hlow : 0 < a := Nat.lt_min.mpr ⟨hD,by omega⟩
    have hhigh : a ≤ D := min_le_left _ _
    have hm' : m ≤ n-a := by
      have := min_le_right D (n-m)
      omega
    have hn' : n-a ≤ m*D := by
      change n ≤ (m+1)*D at hn
      rw [Nat.succ_mul] at hn
      rcases le_total D (n-m) with ha|ha
      · dsimp only [a]; rw [min_eq_left ha]; omega
      · have hmul : m*1 ≤ m*D := Nat.mul_le_mul_left _ hD
        dsimp only [a]; rw [min_eq_right ha]; omega
    obtain ⟨hb,hd⟩ := boundedTree_spec h a hlow hhigh
    obtain ⟨hl,hs,hdep⟩ := ih (n-a) hm' hn'
    change (boundedTree h a :: blocks h m (n-a)).length = m+1 ∧
       ((boundedTree h a :: blocks h m (n-a)).map Tree.leaves).sum = n ∧
       (∀ t ∈ (boundedTree h a :: blocks h m (n-a)), t.depth ≤ h)
    simp only [List.length_cons,List.map_cons,List.sum_cons,hb,hl,hs,true_and,List.mem_cons]
    refine ⟨by have hle := min_le_right D (n-m); omega, fun t ht => ?_⟩
    rcases ht with rfl|hx
    · exact hd
    · exact hdep _ hx

theorem blocks_gates (ts : List Tree) :
    (ts.map Tree.gates).sum + ts.length = (ts.map Tree.leaves).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := t.gates_leaves
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem threshold_fits (n k h : Nat) (hn : 0 < n) :
    threshold n k h ≤ n ∧ n ≤ threshold n k h*2^h ∧ n-threshold n k h ≤ k := by
  let D := 2^h
  let b := (n+D-1)/D
  have dpos : 0 < D := by dsimp [D]; positivity
  change max (max 1 (n-k)) b ≤ n ∧ n ≤ max (max 1 (n-k)) b*D ∧
    n-max (max 1 (n-k)) b ≤ k
  have hb : b ≤ n := by
    apply Nat.le_of_lt_succ
    dsimp only [b]
    apply (Nat.div_lt_iff_lt_mul dpos).2
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left n dpos
    omega
  have hn' : n ≤ b*D := by
    have hd := Nat.mod_add_div (n+D-1) D
    have hm := Nat.mod_lt (n+D-1) dpos
    change (n+D-1)%D+D*b=n+D-1 at hd
    rw [mul_comm]
    omega
  refine ⟨max_le (max_le (by omega) (Nat.sub_le _ _)) hb,
    hn'.trans (Nat.mul_le_mul_right _ (le_max_right _ _)), ?_⟩
  have hh := (le_max_right 1 (n-k)).trans (le_max_left _ b)
  omega

/-- The balanced construction simultaneously meets gates, depth and
full coverage of the n input positions. -/
theorem balanced_budget (n k h : Nat) (hn : 0 < n) :
    let ts := blocks h (threshold n k h) n
    ts.length = threshold n k h ∧ (ts.map Tree.leaves).sum = n ∧
      (ts.map Tree.gates).sum = n - threshold n k h ∧
      (ts.map Tree.gates).sum ≤ k ∧ (∀ t ∈ ts, t.depth ≤ h) := by
  obtain ⟨hm,hn',hg⟩ := threshold_fits n k h hn
  obtain ⟨hl,hs,hd⟩ := blocks_spec h _ n hm hn'
  let ts := blocks h (threshold n k h) n
  have hh := blocks_gates ts
  change ts.length = threshold n k h ∧ (ts.map Tree.leaves).sum = n ∧
    (ts.map Tree.gates).sum = n-threshold n k h ∧ (ts.map Tree.gates).sum ≤ k ∧
    (∀ t ∈ ts, t.depth ≤ h)
  change ts.length = _ at hl
  change (ts.map Tree.leaves).sum = _ at hs
  rw [hl,hs] at hh
  exact ⟨hl,hs,by omega,by omega,hd⟩

end QParity
