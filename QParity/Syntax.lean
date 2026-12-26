module

public import QParity.ProofSystems

@[expose] public section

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

def Literal.eval (l : Literal) (a : Nat → Bool) : Bool :=
  if l.positive then a l.var else !(a l.var)

def Clause.eval (c : Clause) (a : Nat → Bool) : Bool :=
  c.any (·.eval a)

def Formula.matrixEval (F : Formula) (a : Nat → Bool) : Bool :=
  F.matrix.all (·.eval a)

/-- Ordinary recursive quantified truth, with the outer binder at the head. -/
def quantified (bs : List (Quantifier × Nat)) (M : (Nat → Bool) → Bool)
    (a : Nat → Bool) : Prop :=
  match bs with
  | [] => M a = true
  | (Quantifier.all, v) :: rest =>
      quantified rest M (Function.update a v false) ∧
      quantified rest M (Function.update a v true)
  | (Quantifier.ex, v) :: rest =>
      quantified rest M (Function.update a v false) ∨
      quantified rest M (Function.update a v true)

def Truth (F : Formula) : Prop :=
  quantified F.binders F.matrixEval (fun _ ↦ false)

end ChessPerfectPlay.QResolution
