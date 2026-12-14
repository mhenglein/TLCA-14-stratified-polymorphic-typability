import FrontierResearch.JointSupplyRead

namespace FrontierResearch.JointSupply
open Term Ty MixedLower MixedBuild

noncomputable def model (p : Nat) (b : Series) := form p (row p b)

theorem closedModel (p : Nat) (b : Series) : Closed (model p b) := MixedBuild.valid ..

end FrontierResearch.JointSupply
