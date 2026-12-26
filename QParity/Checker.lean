module

public import QParity.Semantics

@[expose] public section

namespace ChessPerfectPlay.QResolution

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

/-- Unary naturals permit arbitrary variable IDs and line references.  The
decoder consumes exactly one value; an unterminated or nonbinary byte fails. -/
def readNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
      if b == 0 then some (0, rest)
      else if b == 1 then do
        let (n, tail) ← readNat rest
        some (n + 1, tail)
      else none

def readBool : List UInt8 → Option (Bool × List UInt8)
  | [] => none
  | b :: rest =>
      if b == 0 then some (false, rest)
      else if b == 1 then some (true, rest)
      else none

def readLiteral (bytes : List UInt8) : Option (Literal × List UInt8) := do
  let (v, rest) ← readNat bytes
  let (sign, tail) ← readBool rest
  some (⟨v, sign⟩, tail)

def readMany {α : Type} (read : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
      let (x, rest) ← read bytes
      let (xs, tail) ← readMany read n rest
      some (x :: xs, tail)

def readClause (bytes : List UInt8) : Option (Clause × List UInt8) := do
  let (n, rest) ← readNat bytes
  readMany readLiteral n rest

def readStep : List UInt8 → Option (Step × List UInt8)
  | [] => none
  | tag :: bytes =>
      if tag == 0 then do
        let (i, rest) ← readNat bytes
        let (c, tail) ← readClause rest
        some (.axiom i c, tail)
      else if tag == 1 then do
        let (i, rest) ← readNat bytes
        let (j, rest) ← readNat rest
        let (v, rest) ← readNat rest
        let (c, tail) ← readClause rest
        some (.resolve i j v c, tail)
      else if tag == 2 then do
        let (i, rest) ← readNat bytes
        let (v, rest) ← readNat rest
        let (c, tail) ← readClause rest
        some (.reduce i v c, tail)
      else none

def decode (p : ByteArray) : Option (List Step) := do
  let (n, rest) ← readNat p.data.toList
  let (steps, tail) ← readMany readStep n rest
  if tail.isEmpty then some steps else none

def unary (n : Nat) : List UInt8 := List.replicate n 1 ++ [0]

def encodeLiteral (l : Literal) : List UInt8 :=
  unary l.var ++ [if l.positive then 1 else 0]

def encodeClause (c : Clause) : List UInt8 :=
  unary c.length ++ c.flatMap encodeLiteral

def encodeStep : Step → List UInt8
  | .axiom i c => [0] ++ unary i ++ encodeClause c
  | .resolve i j v c => [1] ++ unary i ++ unary j ++ unary v ++ encodeClause c
  | .reduce i v c => [2] ++ unary i ++ unary v ++ encodeClause c

def encode (steps : List Step) : ByteArray :=
  ⟨(unary steps.length ++ steps.flatMap encodeStep).toArray⟩

def check (F : Formula) (p : ByteArray) : Bool :=
  match decode p with
  | none => false
  | some steps => verify F steps

def Step.isReduction : Step → Bool
  | .reduce .. => true
  | _ => false

def reductionCount (steps : List Step) : Nat := (steps.filter Step.isReduction).length

end ChessPerfectPlay.QResolution
