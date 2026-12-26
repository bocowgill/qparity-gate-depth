module

public import QParity.Problem

@[expose] public section

/-! The joint gate-budget and fan-in-two depth threshold for ordinary Q-resolution
of QParity. Reduction count excludes all other rules. Charged lines count the
whole matrix and every inference. The upper witness uses zero extra late gates. -/

namespace QParity

open ChessPerfectPlay.QResolution

theorem encoded_lower {n g q k h : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n)
    (hg : g ≤ k) (hd : ∀ w, c.depth w ≤ h) (s : List Step)
    (hv : verify (encode c extra) s = true) :
    2^threshold n k h ≤ (reductionCount s)^3 := by
  sorry

theorem encoded_charged_lower {n g q k h : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n) (hg : g ≤ k) (hd : ∀ w, c.depth w ≤ h)
    (s : List Step) (hv : verify (encode c extra) s = true) :
    4*n-2 ≤ chargedLines (encode c extra) s ∧
      2^threshold n k h ≤ (chargedLines (encode c extra) s)^3 := by
  sorry

theorem balanced_upper (n k h : Nat) (hn : 2 ≤ n) :
    ∃ (c : Circuit (Fin n) (n-threshold n k h)) (s : List Step),
      c.depthBound h ∧ n-threshold n k h ≤ k ∧
      verify (encode c (.nil : Circuit (Fin (n+(n-threshold n k h)+n)) 0)) s = true ∧
      reductionCount s ≤ 2^threshold n k h ∧
      chargedLines (encode c (.nil : Circuit (Fin (n+(n-threshold n k h)+n)) 0)) s
        ≤ 36*n + 5*2^threshold n k h := by
  sorry

end QParity
