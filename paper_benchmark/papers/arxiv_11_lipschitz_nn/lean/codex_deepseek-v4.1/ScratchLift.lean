import ScannerLiftSSNP

open BigOperators

namespace LipschitzNN
namespace Scan

lemma test_tailFamily_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    (iα : Fintype α) (iβ : Fintype β)
    (net : IActNet α iα β iβ) (prev : Finset (Finset α)) :
    @IActNet.tailFamily (P ⊕ α)
        (@instFintypeSum P α inferInstance iα)
        (P ⊕ β)
        (@instFintypeSum P β inferInstance iβ)
        (@IActNet.sumMap P α β inferInstance inferInstance iα iβ net)
        (@liftPrevFamily P inferInstance (Classical.decEq P) α iα
          (Classical.decEq α) prev) =
      @liftPrevFamily P inferInstance (Classical.decEq P) β iβ
        (Classical.decEq β)
        (@IActNet.tailFamily α iα β iβ net prev) := by
  classical
  induction net with
  | id α iα => simp [IActNet.sumMap, IActNet.tailFamily]
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      letI : Fintype β := iβ
      simp only [IActNet.sumMap, IActNet.tailFamily]
      rw [iAdmissibleSets_sumMap]
      exact ih (iAdmissibleSets L)

end Scan
end LipschitzNN
