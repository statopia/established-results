import ScannerLiftSSNP
import ScannerCertificates

namespace LipschitzNN

set_option maxHeartbeats 4000000
open BigOperators
open scoped Matrix Matrix.Norms.L2Operator

namespace IActNet

lemma toNet_eq_toNetAtWith_inputEquiv {α β : Type} [iα : Fintype α] [iβ : Fintype β]
    [DecidableEq β]
    (net : IActNet α iα β iβ) :
    net.toNet = IActNet.toNetAtWith (inputEquiv net) (outputEquiv net) net
      (ILayer.id β) := by
  classical
  induction net with
  | id α iα =>
      rfl
  | @relu α β μ iα iμ iβ L rest ih =>
      simp only [IActNet.toNet, IActNet.toNetWith, IActNet.toNetAtWith,
        IActNet.inputEquiv]
      congr 1
      exact ih

end IActNet

end LipschitzNN
