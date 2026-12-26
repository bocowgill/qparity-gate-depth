module

public import QParity.Extraction

@[expose] public section

namespace ChessPerfectPlay.QResolution

namespace TwoInputs

def p (v : Nat) : Literal := ⟨v,true⟩
def n (v : Nat) : Literal := ⟨v,false⟩

/-- Input names 0 and 1, universal name 2, and late XOR output name 3. -/
def formula : Formula :=
  ⟨[⟨.ex,[0,1]⟩,⟨.all,[2]⟩,⟨.ex,[3]⟩],
    [[p 0,p 1,n 3], [p 0,n 1,p 3], [n 0,p 1,p 3], [n 0,n 1,n 3],
      [p 2,p 3], [n 2,n 3]]⟩

/-- The four full input guards are derived once and then resolved as a binary tree. -/
def proof : List Step :=
  [.axiom 0 [p 0,p 1,n 3], .axiom 1 [p 0,n 1,p 3],
   .axiom 2 [n 0,p 1,p 3], .axiom 3 [n 0,n 1,n 3],
   .axiom 4 [p 2,p 3], .axiom 5 [n 2,n 3],
   .resolve 4 0 3 [p 0,p 1,p 2], .reduce 6 2 [p 0,p 1],
   .resolve 1 5 3 [p 0,n 1,n 2], .reduce 8 2 [p 0,n 1],
   .resolve 2 5 3 [n 0,p 1,n 2], .reduce 10 2 [n 0,p 1],
   .resolve 4 3 3 [n 0,n 1,p 2], .reduce 12 2 [n 0,n 1],
   .resolve 7 9 1 [p 0], .resolve 11 13 1 [n 0],
   .resolve 14 15 0 []]

theorem verifies : verify formula proof = true := by decide

def assignment (x y z t : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => t
  | _ => false

/-- Evaluating the late gate is a satisfying completion precisely at
the wrong universal answer. The converse covers arbitrary late bits. -/
theorem matrix_exact (x y z t : Bool) :
    formula.matrixEval (assignment x y z t) = true ↔
      t = xor x y ∧ z ≠ xor x y := by
  cases x <;> cases y <;> cases z <;> cases t <;> decide

theorem unique (v : Nat) (h : quantifier? formula v = some .all) : v = 2 := by
  by_cases h0 : v = 0
  · subst v
    contradiction
  by_cases h1 : v = 1
  · subst v
    contradiction
  by_cases h2 : v = 2
  · exact h2
  by_cases h3 : v = 3
  · subst v
    contradiction
  simp [formula, quantifier?, locate, h0,h1,h2,h3] at h

theorem early_iff (v : Nat) : early formula 2 v ↔ v = 0 ∨ v = 1 := by
  by_cases h0 : v = 0
  · subst v
    simp [early, formula, level?, locate]
  by_cases h1 : v = 1
  · subst v
    simp [early, formula, level?, locate]
  by_cases h2 : v = 2
  · subst v
    simp [early]
  by_cases h3 : v = 3
  · subst v
    simp [early, formula, level?, locate]
  simp [early, formula, level?, locate, h0,h1,h2,h3]

theorem answers (x y : Bool) :
    listAnswer (assignment x y false false) (extract proof) = some (xor x y) := by
  apply extract_correct formula 2 proof verifies unique
  refine ⟨assignment x y (!(xor x y)) (xor x y), rfl, ?_, ?_⟩
  · exact (matrix_exact x y _ _).2 ⟨rfl, by cases xor x y <;> decide⟩
  · intro v hv
    rcases (early_iff v).1 hv with rfl|rfl <;> rfl

theorem four_tests : (extract proof).length = 4 := by decide

theorem four_reductions : reductionCount proof = 4 := by decide

-- Executable regression cases. The universal statement above uses extraction.
theorem all_four_rows :
    listAnswer (assignment false false false false) (extract proof) = some false ∧
    listAnswer (assignment false true false false) (extract proof) = some true ∧
    listAnswer (assignment true false false false) (extract proof) = some true ∧
    listAnswer (assignment true true false false) (extract proof) = some false := by decide

end TwoInputs
end ChessPerfectPlay.QResolution
