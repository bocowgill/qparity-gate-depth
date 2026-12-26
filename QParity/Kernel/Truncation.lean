module

public import QParity.Kernel.Composition

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- A verified derivation containing an empty line yields a certificate by
truncating exactly after that line. No checker identity or copy rule is added. -/
theorem check_of_verified_empty_line (F : Formula) (steps : List Step)
    (final : List Clause) (i : Nat)
    (hWF : wellFormed F = true)
    (hVerify : verifySteps F steps [] = some final)
    (hi : final[i]? = some ([] : Clause)) :
    check F (encode (steps.take (i + 1))) = true := by
  have hFinal := verifySteps_results F steps [] final hVerify
  have hmap : (steps.map Step.result)[i]? = some ([] : Clause) := by
    simpa [hFinal] using hi
  rw [List.getElem?_map] at hmap
  cases hs : steps[i]? with
  | none => simp [hs] at hmap
  | some s =>
      have hr : s.result = ([] : Clause) := by
        simpa [hs] using hmap
      have hsplit : steps = steps.take (i + 1) ++ steps.drop (i + 1) := by
        exact (List.take_append_drop (i + 1) steps).symm
      rw [hsplit, verifySteps_append] at hVerify
      cases hTake : verifySteps F (steps.take (i + 1)) [] with
      | none => simp [hTake] at hVerify
      | some table =>
          rw [check_encode]
          have hLast : (steps.take (i + 1)).getLast?.map Step.result =
              some ([] : Clause) := by
            rw [List.take_add_one, hs]
            simp [hr]
          have hNonempty : (steps.take (i + 1)).isEmpty = false := by
            rw [List.take_add_one, hs]
            simp
          simp [verify, hWF, hTake, hLast, hNonempty]

end ChessPerfectPlay.QResolution.Continuation
