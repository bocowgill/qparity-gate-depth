module

public import QParity.Problem
public import QParity.Parity

@[expose] public noncomputable section

namespace QParity

open ChessPerfectPlay.QResolution

theorem two_le_reductions {n g : Nat} {c : Circuit (Fin n) g} {F : Formula} {z : Nat}
    (P : Projection c F z parity) (hn : 0 < n) (steps : List Step) (hv : verify F steps = true) :
    2 ≤ reductionCount steps := by
  let x : Cube (Fin n) := fun _ => false
  let i : Fin n := ⟨0,hn⟩
  let ts := extract steps
  have good (x) : listAnswer (P.eval x) ts = some (parity x) :=
    extract_correct F z steps hv P.unique _ _ (P.complete x)
  have hd := order_different P.eval ts parity good parity_sensitive x i
  have hm := Fintype.one_lt_card_iff_nontrivial.2
    (nontrivial_of_ne _ _ hd : Nontrivial (Fin ts.length))
  simpa [ts,extract_length] using Nat.succ_le_of_lt hm

theorem combine_lower (n k h R : Nat) (hR : 2 ≤ R)
    (hg : 2^(n-k) ≤ R^2) (hd : 2^n ≤ R^(2*2^h)) :
    2^threshold n k h ≤ R^3 := by
  let D := 2^h
  have dpos : 0 < D := by positivity
  change 2^(max (max 1 (n-k)) ((n+D-1)/D)) ≤ R^3
  have grow : R^2 ≤ R^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hh : 2^((n+D-1)/D) ≤ R^3 := by
    have hp : (2^((n+D-1)/D))^D ≤ (R^3)^D := by
      rw [← pow_mul,← pow_mul]
      calc
        _ ≤ 2^(n+D) := Nat.pow_le_pow_right (by decide)
          ((Nat.div_mul_le_self (n+D-1) D).trans (by omega))
        _ = 2^n * 2^D := pow_add _ _ _
        _ ≤ R^(2*D) * R^D := Nat.mul_le_mul hd (Nat.pow_le_pow_left hR _)
        _ = _ := by rw [← pow_add]; congr 1; omega
    exact le_of_pow_le_pow_left₀ dpos.ne' (Nat.zero_le _) hp
  rcases le_total ((n+D-1)/D) (max 1 (n-k)) with hh' | hh'
  · rw [max_eq_left hh']
    rcases le_total (n-k) 1 with hs | hs
    · rw [max_eq_left hs, pow_one]
      exact hR.trans (by simpa using (Nat.pow_le_pow_right (n := R) (by omega) (show 1 ≤ 3 by decide)))
    · rw [max_eq_right hs]
      exact hg.trans grow
  · simpa [max_eq_right hh'] using hh

theorem Projection.threshold_lower {n k h g : Nat} {c : Circuit (Fin n) g} {F : Formula} {z : Nat}
    (P : Projection c F z parity) (hn : 0 < n) (hg : g ≤ k)
    (hh : ∀ w, c.depth w ≤ h) (steps : List Step) (hv : verify F steps = true) :
    2^threshold n k h ≤ (reductionCount steps)^3 := by
  apply combine_lower n k h _ (two_le_reductions P hn steps hv)
  · have hb := P.gate_bound parity_sensitive steps hv
    rw [Fintype.card_fin] at hb
    exact (Nat.pow_le_pow_right (by decide) (show n-k ≤ n-g by omega)).trans hb
  · simpa using P.depth_bound parity_sensitive h hh steps hv

end QParity
