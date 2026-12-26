module

public import Mathlib

@[expose] public section

/-! The joint gate-budget and fan-in-two depth threshold for ordinary Q-resolution
of QParity. Reduction count excludes all other rules. Charged lines count the
whole matrix and every inference. The upper witness uses zero extra late gates.

The definitions below reproduce the interface used by the development so this
Challenge can be compiled with only its declared external dependency.
-/

namespace ChessPerfectPlay.QResolution

/-- The two quantifiers of a closed prenex QBF. -/
inductive Quantifier where
  | all | ex
  deriving DecidableEq, Repr, Inhabited

/-- A level is one whole quantifier block, rather than one binder position. -/
structure Block where
  quant : Quantifier
  vars : List Nat
  deriving DecidableEq, Repr, Inhabited

structure Literal where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr, Inhabited

abbrev Clause := List Literal

structure Formula where
  blocks : List Block
  matrix : List Clause
  deriving DecidableEq, Repr, Inhabited

def Block.binders (b : Block) : List (Quantifier × Nat) :=
  b.vars.map (b.quant, ·)

def Formula.binders (F : Formula) : List (Quantifier × Nat) :=
  F.blocks.flatMap Block.binders

def Formula.variables (F : Formula) : List Nat :=
  F.blocks.flatMap Block.vars

/-- A canonical clause has strictly increasing variable names.  In particular it
contains neither duplicate literals nor a complementary pair. -/
def canonical : Clause → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a.var < b.var) && canonical (b :: xs)

def wellFormed (F : Formula) : Bool :=
  F.blocks.all (fun b ↦ !b.vars.isEmpty) &&
  (F.blocks.zip (F.blocks.drop 1)).all (fun (a, b) ↦ decide (a.quant ≠ b.quant)) &&
  decide F.variables.Nodup &&
  F.matrix.all (fun c ↦ canonical c && c.all (fun l ↦ l.var ∈ F.variables))

/-- The fixed level of a binder is its position in the block list. -/
def locate : List Block → Nat → Option (Nat × Quantifier)
  | [], _ => none
  | b :: bs, v =>
      if v ∈ b.vars then some (0, b.quant)
      else (locate bs v).map (fun (k, q) ↦ (k + 1, q))

def level? (F : Formula) (v : Nat) : Option Nat :=
  (locate F.blocks v).map Prod.fst

def quantifier? (F : Formula) (v : Nat) : Option Quantifier :=
  (locate F.blocks v).map Prod.snd

/-- A line cites a matrix clause, resolves earlier lines on an existential
variable, or removes one universal literal from an earlier line. -/
inductive Step where
  | axiom (clauseIndex : Nat) (result : Clause)
  | resolve (left right pivot : Nat) (result : Clause)
  | reduce (parent universal : Nat) (result : Clause)
  deriving DecidableEq, Repr, Inhabited

def Step.result : Step → Clause
  | .axiom _ c | .resolve _ _ _ c | .reduce _ _ c => c

def otherLiterals (c : Clause) (v : Nat) : Clause :=
  c.filter (fun l ↦ l.var != v)

def sameLiterals (a b : Clause) : Bool :=
  a.all (fun l ↦ l ∈ b) && b.all (fun l ↦ l ∈ a)

def hasLiteral (c : Clause) (v : Nat) (positive : Bool) : Bool :=
  (c.any (fun l ↦ l.var == v && l.positive == positive))

def resolutionRule (F : Formula) (a b : Clause) (v : Nat) (r : Clause) : Bool :=
  canonical r && quantifier? F v == some .ex &&
  hasLiteral a v true && hasLiteral b v false &&
  !hasLiteral a v false && !hasLiteral b v true &&
  sameLiterals r (otherLiterals a v ++ otherLiterals b v)

def reductionRule (F : Formula) (a : Clause) (v : Nat) (r : Clause) : Bool :=
  canonical r && quantifier? F v == some .all &&
  (hasLiteral a v true != hasLiteral a v false) &&
  sameLiterals r (otherLiterals a v) &&
  match level? F v with
  | none => false
  | some k => r.all (fun l ↦ (level? F l.var).any (· ≤ k))

def verifyStep (F : Formula) (prior : List Clause) : Step → Option Clause
  | .axiom i r => do
      let c ← F.matrix[i]?
      if canonical r && c == r then some r else none
  | .resolve i j v r => do
      let a ← prior[i]?
      let b ← prior[j]?
      if resolutionRule F a b v r then some r else none
  | .reduce i v r => do
      let a ← prior[i]?
      if reductionRule F a v r then some r else none

def verifySteps (F : Formula) : List Step → List Clause → Option (List Clause)
  | [], prior => some prior
  | s :: ss, prior => do
      let c ← verifyStep F prior s
      verifySteps F ss (prior ++ [c])

def verify (F : Formula) (steps : List Step) : Bool :=
  wellFormed F && !steps.isEmpty &&
  (verifySteps F steps []).isSome &&
  steps.getLast?.map Step.result == some ([] : Clause)

def Step.isReduction : Step → Bool
  | .reduce .. => true
  | _ => false

def reductionCount (steps : List Step) : Nat := (steps.filter Step.isReduction).length

end ChessPerfectPlay.QResolution

namespace ChessPerfectPlay.QResolution.Continuation

/-- A proposed canonicalization of a clause: collect its variable names,
remove duplicates, sort, and select its unique sign when no complement occurs. -/
def sortedVars (c : Clause) : List Nat :=
  ((c.map Literal.var).dedup).mergeSort (· ≤ ·)

def canonicalize (c : Clause) : Clause :=
  (sortedVars c).map (fun v ↦ ⟨v, hasLiteral c v true⟩)

end ChessPerfectPlay.QResolution.Continuation

namespace QParity

abbrev Cube (α : Type*) := α → Bool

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

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

inductive Ref
  | const (bit : Bool)
  | read (var : Nat) (negated : Bool)
  deriving DecidableEq, Repr

def Ref.eval (a : Nat → Bool) : Ref → Bool
  | .const bit => bit
  | .read v negated => xor (a v) negated

def Ref.names : Ref → List Nat
  | .const _ => []
  | .read v _ => [v]

structure GateDecl where
  out : Nat
  left : Ref
  right : Ref
  op : Bool → Bool → Bool

def GateDecl.names (g : GateDecl) : List Nat :=
  match g.left, g.right with
  | .const _, r => r.names
  | l, .const _ => l.names
  | .read u _, .read v _ => if u = v then [u] else [u,v]

def GateDecl.value (g : GateDecl) (a : Nat → Bool) : Bool :=
  g.op (g.left.eval a) (g.right.eval a)

def GateDecl.holds (g : GateDecl) (a : Nat → Bool) : Prop := a g.out = g.value a

def basisBits : List Bool := [false,true]

def rows : List Nat → List Clause
  | [] => [[]]
  | i::is => basisBits.flatMap (fun b => (rows is).map (fun ls => ⟨i,b⟩::ls))

def oppose (l : Literal) : Literal := ⟨l.var,!l.positive⟩

def assignmentOf (r : Clause) (v : Nat) : Bool := (r.find? (·.var == v)).any Literal.positive

def rowOf (ns : List Nat) (a : Nat → Bool) : Clause := ns.map (fun v => ⟨v,a v⟩)

def GateDecl.rawClause (g : GateDecl) (r : Clause) : Clause :=
  r.map oppose ++ [⟨g.out,g.value (assignmentOf r)⟩]

def GateDecl.clauses (g : GateDecl) : List Clause := (rows g.names).map (canonicalize ∘ g.rawClause)

def wireName {n g : Nat} : Wire (Fin n) g → Nat
  | .inl i => i.val
  | .inr j => n + j.val

def Operand.compile {n g : Nat} : Operand (Fin n) g → Ref
  | .const b => .const b
  | .wire w sign => .read (wireName w) sign

def Gate.compile {n g : Nat} (a : Gate (Fin n) g) : GateDecl :=
  ⟨n+g,a.left.compile,a.right.compile,a.op⟩

def Circuit.decls {n : Nat} : {g : Nat} → Circuit (Fin n) g → List GateDecl
  | _, .nil => []
  | _, .snoc c a => c.decls ++ [a.compile]

def inputParityName (z r : Nat) : Nat :=
  if r ≤ 1 then 0 else z+(r-1)

def baseGate (z j : Nat) : GateDecl :=
  ⟨z+(j+1), .read (inputParityName z (j+1)) false, .read (j+1) false, xor⟩

def baseDecls (n z : Nat) : List GateDecl := (List.range (n-1)).map (baseGate z)

def outputClauses (n z : Nat) : List Clause :=
  [[⟨z,true⟩,⟨inputParityName z n,true⟩], [⟨z,false⟩,⟨inputParityName z n,false⟩]]

def encode {n g q : Nat} (c : Circuit (Fin n) g) (extra : Circuit (Fin (n+g+n)) q) :
    Formula :=
  ⟨[⟨.ex,List.range (n+g)⟩, ⟨.all,[n+g]⟩,
      ⟨.ex,List.range' (n+g+1) (n-1+q)⟩],
    c.decls.flatMap GateDecl.clauses ++
      (baseDecls n (n+g)).flatMap GateDecl.clauses ++ outputClauses n (n+g) ++
      extra.decls.flatMap GateDecl.clauses⟩

/-- Maximum of the nontriviality, count, and depth terms. -/
def threshold (n k h : Nat) : Nat := max (max 1 (n-k)) ((n+2^h-1)/2^h)

def Step.isInference : Step → Bool
  | .axiom .. => false
  | _ => true

def chargedLines (F : Formula) (s : List Step) : Nat :=
  F.matrix.length + (s.filter Step.isInference).length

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
