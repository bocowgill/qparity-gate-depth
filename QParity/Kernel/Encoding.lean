module

public import QParity.Checker

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- A successful parser remains successful when unused bytes are appended. -/
theorem readNat_append (n : Nat) (tail : List UInt8) :
    readNat (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => simp [unary, readNat]
  | succ n ih =>
      have h : readNat (List.replicate n 1 ++ 0 :: tail) = some (n, tail) := by
        simpa [unary] using ih
      simp [unary, List.replicate_succ, readNat, h]

theorem readBool_encode (b : Bool) (tail : List UInt8) :
    readBool ([if b then 1 else 0] ++ tail) = some (b, tail) := by
  cases b <;> simp [readBool]

theorem readLiteral_append (l : Literal) (tail : List UInt8) :
    readLiteral (encodeLiteral l ++ tail) = some (l, tail) := by
  cases l with
  | mk v positive =>
      cases positive <;>
        simp [encodeLiteral, readLiteral, readNat_append, readBool]

theorem readMany_append {α : Type} (read : List UInt8 → Option (α × List UInt8))
    (write : α → List UInt8)
    (h : ∀ x tail, read (write x ++ tail) = some (x, tail))
    (xs : List α) (tail : List UInt8) :
    readMany read xs.length (xs.flatMap write ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => simp [readMany]
  | cons x xs ih =>
      simp [readMany, List.flatMap_cons, List.append_assoc, h, ih]

theorem readClause_append (c : Clause) (tail : List UInt8) :
    readClause (encodeClause c ++ tail) = some (c, tail) := by
  simp [readClause, encodeClause, readNat_append,
    readMany_append readLiteral encodeLiteral readLiteral_append]

theorem readStep_append (s : Step) (tail : List UInt8) :
    readStep (encodeStep s ++ tail) = some (s, tail) := by
  cases s with
  | «axiom» i c =>
      simp [encodeStep, readStep, readNat_append, readClause_append,
        List.append_assoc]
  | resolve i j v c =>
      simp [encodeStep, readStep, readNat_append, readClause_append,
        List.append_assoc]
  | reduce i v c =>
      simp [encodeStep, readStep, readNat_append, readClause_append,
        List.append_assoc]

theorem decode_encode (steps : List Step) :
    decode (encode steps) = some steps := by
  have hm : readMany readStep steps.length (steps.flatMap encodeStep) =
      some (steps, []) := by
    simpa using readMany_append readStep encodeStep readStep_append steps []
  simp [decode, encode, readNat_append, hm]

theorem check_encode (F : Formula) (steps : List Step) :
    check F (encode steps) = verify F steps := by
  simp [check, decode_encode]

end ChessPerfectPlay.QResolution.Continuation
