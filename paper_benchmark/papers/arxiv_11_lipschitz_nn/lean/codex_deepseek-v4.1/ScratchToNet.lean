import ScannerLiftNet
open LipschitzNN
namespace LipschitzNN
namespace IActNet

lemma toNet_eq_test {α β : Type} [iα : Fintype α] [iβ : Fintype β]
    (net : IActNet α iα β iβ) :
    net.toNet = IActNet.toNetAtWith (inputEquiv net) (outputEquiv net) net
      (@ILayer.id β inferInstance (Classical.decEq β)) := by
  classical
  induction net with
  | id α iα =>
      simp only [IActNet.toNet, IActNet.toNetWith, IActNet.toNetAtWith,
        IActNet.inputEquiv, IActNet.outputEquiv]
  | @relu α β μ iα iμ iβ L rest ih =>
      simp only [IActNet.toNet, IActNet.toNetWith, IActNet.toNetAtWith,
        IActNet.inputEquiv]
      congr 1

end IActNet
end LipschitzNN
