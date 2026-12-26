module

public import QParity.CircuitSyntax
public import QParity.Kernel.Normalization

@[expose] public section

namespace QParity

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

end QParity
