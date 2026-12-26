module

public import Mathlib

@[expose] public section

namespace ChessPerfectPlay.ProofSystems

def bits (p : ByteArray) : Nat := 8 * p.size

structure Syntax (J : Type) where
  encode : J → ByteArray
  decode : ByteArray → Option J
  roundTrip : ∀ j, decode (encode j) = some j
  canonical : ∀ raw j, decode raw = some j → encode j = raw

structure ProofSystem (J : Type) where
  check : J → ByteArray → Bool
  Valid : J → Prop
  sound : ∀ j p, check j p = true → Valid j

def rawCheck {J : Type} (S : Syntax J) (F : ProofSystem J)
    (raw p : ByteArray) : Bool :=
  match S.decode raw with
  | some j => F.check j p
  | none => false

theorem rawCheck_malformed {J : Type} (S : Syntax J) (F : ProofSystem J)
    (raw p : ByteArray) (h : S.decode raw = none) : rawCheck S F raw p = false := by
  simp [rawCheck, h]

theorem rawCheck_sound {J : Type} (S : Syntax J) (F : ProofSystem J)
    (raw p : ByteArray) (h : rawCheck S F raw p = true) :
    ∃ j, S.decode raw = some j ∧ F.Valid j := by
  unfold rawCheck at h
  split at h
  · rename_i j hj
    exact ⟨j, hj, F.sound j p h⟩
  · simp at h

def CompleteOn {J : Type} (F : ProofSystem J) (D : J → Prop) : Prop :=
  ∀ j, D j → F.Valid j → ∃ p, F.check j p = true

def AcceptedSize {J : Type} (F : ProofSystem J) (j : J) (n : Nat) : Prop :=
  ∃ p, F.check j p = true ∧ bits p = n

noncomputable def minimum {J : Type} (F : ProofSystem J) (j : J) : ENat :=
  by
    classical
    exact if h : ∃ n, AcceptedSize F j n then (Nat.find h : ENat) else ⊤

theorem minimum_eq_top_iff {J : Type} (F : ProofSystem J) (j : J) :
    minimum F j = ⊤ ↔ ¬ ∃ p, F.check j p = true := by
  classical
  unfold minimum
  split_ifs with h
  · constructor
    · intro heq
      exact False.elim (ENat.natCast_ne_top _ heq)
    · intro hn
      exact False.elim (hn ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
  · constructor
    · intro _ hp
      exact h ⟨bits hp.choose, hp.choose, hp.choose_spec, rfl⟩
    · intro _
      rfl

theorem minimum_le_iff {J : Type} (F : ProofSystem J) (j : J) (b : Nat) :
    minimum F j ≤ (b : ENat) ↔
      ∃ p, F.check j p = true ∧ bits p ≤ b := by
  classical
  unfold minimum
  split_ifs with h
  · constructor
    · intro hle
      obtain ⟨p, hp, hs⟩ := (Nat.find_spec h)
      exact ⟨p, hp, hs ▸ ENat.natCast_le_natCast.mp hle⟩
    · rintro ⟨p, hp, hle⟩
      exact ENat.natCast_le_natCast.mpr
        (Nat.le_trans (Nat.find_min' h ⟨p, hp, rfl⟩) hle)
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    intro hp
    exact h ⟨bits hp.choose, hp.choose, hp.choose_spec.1, rfl⟩

theorem minimum_le_of_check {J : Type} (F : ProofSystem J) (j : J)
    (p : ByteArray) (hp : F.check j p = true) :
    minimum F j ≤ (bits p : ENat) :=
  (minimum_le_iff F j (bits p)).2 ⟨p, hp, le_rfl⟩

theorem minimum_ne_top_of_complete {J : Type} (F : ProofSystem J) (D : J → Prop)
    (h : CompleteOn F D) (j : J) (hj : D j) (hv : F.Valid j) :
    minimum F j ≠ ⊤ := by
  intro heq
  exact (minimum_eq_top_iff F j).1 heq (h j hj hv)

def NoShortCertificate {J : Type} (F : ProofSystem J) (j : J) (b : Nat) : Prop :=
  ∀ p, F.check j p = true → b < bits p

def PolynomiallyBounded {J : Type} (S : Syntax J) (F : ProofSystem J)
    (D : J → Prop) : Prop :=
  ∃ c k : Nat, 1 ≤ c ∧ ∀ j, D j → F.Valid j →
    ∃ p, F.check j p = true ∧ bits p ≤ c * (bits (S.encode j) + 1)^k

theorem completeOn_of_polynomiallyBounded {J : Type} (S : Syntax J)
    (F : ProofSystem J) (D : J → Prop) (h : PolynomiallyBounded S F D) :
    CompleteOn F D := by
  obtain ⟨c, k, _, h⟩ := h
  intro j hj hv
  obtain ⟨p, hp, _⟩ := h j hj hv
  exact ⟨p, hp⟩

def WithinBudget {J : Type} (S : Syntax J) (F : ProofSystem J)
    (work : ByteArray → ByteArray → Nat) (j : J) (b t : Nat) : Prop :=
  ∃ p, F.check j p = true ∧ bits p ≤ b ∧ work (S.encode j) p ≤ t

theorem withinBudget_mono {J : Type} (S : Syntax J) (F : ProofSystem J)
    (work : ByteArray → ByteArray → Nat) (j : J) {b b' t t' : Nat}
    (hb : b ≤ b') (ht : t ≤ t') :
    WithinBudget S F work j b t → WithinBudget S F work j b' t' := by
  rintro ⟨p, hp, hsize, hwork⟩
  exact ⟨p, hp, hsize.trans hb, hwork.trans ht⟩

theorem valid_of_withinBudget {J : Type} (S : Syntax J) (F : ProofSystem J)
    (work : ByteArray → ByteArray → Nat) (j : J) (b t : Nat)
    (h : WithinBudget S F work j b t) : F.Valid j :=
  F.sound j h.choose h.choose_spec.1

end ChessPerfectPlay.ProofSystems
