import SelectedModel
namespace WholeReference
abbrev Parameter := ArrivalLearning.Parameter
abbrev Input := ArrivalLearning.Input
abbrev Plan := ArrivalLearning.PublishedPolicy
abbrev Value (_ : Parameter) := EReal
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := ArrivalLearning.model p
end WholeReference
