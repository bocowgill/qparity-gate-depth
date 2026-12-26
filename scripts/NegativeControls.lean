module

import QParity
meta import QParity

open ChessPerfectPlay.QResolution

-- An inner existential survives, so this universal reduction is illegal.
#guard !reductionRule TwoInputs.formula [TwoInputs.p 2,TwoInputs.p 3] 2 [TwoInputs.p 3]
-- Two applicable rules must return the first answer in proof order.
#guard listAnswer (fun _ => false) [⟨[],true⟩,⟨[],false⟩] == some true
#guard listAnswer (fun _ => false) [⟨[],false⟩,⟨[],true⟩] == some false
-- The kernel rejects both a forward reference and an incomplete proof.
#guard !verify TwoInputs.formula [.reduce 1 2 [], .axiom 4 [TwoInputs.p 2,TwoInputs.p 3]]
#guard !verify TwoInputs.formula (TwoInputs.proof.take 16)
-- The independent input fixture is the definition-level encoding with no early gates.
#guard TwoInputs.formula == QParity.encode (QParity.Circuit.nil : QParity.Circuit (Fin 2) 0)
  (QParity.Circuit.nil : QParity.Circuit (Fin 4) 0)
