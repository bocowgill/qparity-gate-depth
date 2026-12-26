module

public import QParity.Cube

@[expose] public section

namespace QParity

/-- An input or the output of a gate already evaluated. -/
abbrev Wire (α : Type*) (k : Nat) := α ⊕ Fin k

/-- Constants and complements are allowed. Repeated wire references are
allowed, so separate unary gate syntax is unnecessary. -/
inductive Operand (α : Type*) (k : Nat)
  | const (b : Bool)
  | wire (w : Wire α k) (negated : Bool)
  deriving DecidableEq

structure Gate (α : Type*) (k : Nat) where
  left : Operand α k
  right : Operand α k
  op : Bool → Bool → Bool

/-- All intermediate outputs remain available. A type-indexed gate
sequence enforces that operands refer strictly backwards. -/
inductive Circuit (α : Type*) : Nat → Type _
  | nil : Circuit α 0
  | snoc {k : Nat} (c : Circuit α k) (g : Gate α k) : Circuit α (k+1)

def wireSnoc {α : Type*} {β : Type*} {k : Nat} (f : Wire α k → β) (a : β) :
    Wire α (k+1) → β
  | .inl i => f (.inl i)
  | .inr j => Fin.lastCases a (fun i => f (.inr i)) j

def Operand.eval {α : Type*} {k : Nat} (f : Wire α k → Bool) : Operand α k → Bool
  | .const b => b
  | .wire w negated => xor (f w) negated

def Circuit.eval {α : Type*} {k : Nat} (c : Circuit α k) (x : Cube α) : Wire α k → Bool :=
  match c with
  | .nil => Sum.elim x Fin.elim0
  | .snoc p g => wireSnoc (p.eval x) (g.op (g.left.eval (p.eval x)) (g.right.eval (p.eval x)))

def Operand.depth {α : Type*} {k : Nat} (f : Wire α k → Nat) : Operand α k → Nat
  | .const _ => 0
  | .wire w _ => f w

def Circuit.depth {α : Type*} {k : Nat} (c : Circuit α k) : Wire α k → Nat :=
  match c with
  | .nil => Sum.elim (fun _ => 0) Fin.elim0
  | .snoc p g => wireSnoc p.depth (max (g.left.depth p.depth) (g.right.depth p.depth) + 1)

def Circuit.depthBound {n g : Nat} (c : Circuit (Fin n) g) (h : Nat) : Prop :=
  ∀ w, c.depth w ≤ h

end QParity
