import IndexedLift

set_option maxHeartbeats 1000000
open BigOperators
open scoped Matrix.Norms.L2Operator

namespace LipschitzNN

namespace IActNet

/-- Lift an indexed network over a second summand while carrying an arbitrary ambient state. -/
noncomputable def sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} :
    IActNet α iα β iβ → IActNet (P ⊕ α) inferInstance (P ⊕ β) inferInstance
  | @IActNet.id _ iα' => .id (P ⊕ α) inferInstance
  | @IActNet.relu α' β' μ iα' iμ iβ' L rest => by
      letI : Fintype μ := iμ
      exact .relu inferInstance inferInstance inferInstance
        (ILayer.sumMap (P := P) L) (sumMap (P := P) rest)

lemma evalVec_sumMap_aux {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ) :
    ∀ (p : P → ℝ) (a : α → ℝ), (∀ i, 0 ≤ p i) →
      evalVec (sumMap (P := P) net) (Sum.elim p a) =
        Sum.elim p (evalVec net a) := by
  induction net with
  | id α iα =>
      intro p a hp
      simp [sumMap, evalVec]
  | @relu α' β' μ iα' iμ iβ' L rest ih =>
      intro p a hp
      letI : Fintype μ := iμ
      simp only [sumMap, evalVec]
      have hsplit : irelu ((ILayer.sumMap (P := P) L).apply (Sum.elim p a)) =
          Sum.elim p (irelu (L.apply a)) := by
        rw [ILayer.sumMap_apply]
        funext i
        cases i with
        | inl x => simp [irelu, hp x]
        | inr x => rfl
      rw [hsplit]
      exact ih p (irelu (L.apply a)) hp

@[simp] lemma evalVec_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ)
    (p : P → ℝ) (a : α → ℝ) (hp : ∀ i, 0 ≤ p i) :
    evalVec (sumMap (P := P) net) (Sum.elim p a) =
      Sum.elim p (evalVec net a) :=
  evalVec_sumMap_aux net p a hp

lemma depth_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ) :
    depth (sumMap (P := P) net) = depth net := by
  induction net with
  | id α iα => simp [sumMap, depth]
  | @relu α' β' μ iα' iμ iβ' L rest ih =>
      letI : Fintype μ := iμ
      simp only [sumMap, depth]
      rw [ih]

lemma width_sumMap_le {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ) :
    width (sumMap (P := P) net) ≤ Fintype.card P + width net := by
  induction net with
  | id α iα =>
      simp [sumMap, width, Fintype.card_sum]
  | @relu α' β' μ iα' iμ iβ' L rest ih =>
      letI : Fintype μ := iμ
      simp only [sumMap, width, Fintype.card_sum]
      refine max_le (by omega) ?_
      exact ih.trans (Nat.add_le_add_left (le_max_right _ _) _)

lemma normProd_sumMap_le {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} (net : IActNet α iα β iβ) :
    normProd (sumMap (P := P) net) ≤ normProd net := by
  induction net with
  | id α iα => simp [sumMap, normProd]
  | @relu α' β' μ iα' iμ iβ' L rest ih =>
      letI : Fintype μ := iμ
      simp only [sumMap, normProd_relu]
      have hL : ILayer.normFactor (ILayer.sumMap (P := P) L) ≤ ILayer.normFactor L := by
        classical
        unfold ILayer.normFactor
        have hblock := Matrix.norm_fromBlocks_diag_le (1 : Matrix P P ℝ) L.W
        have h1 : ‖(1 : Matrix P P ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        have hg : (1 : ℝ) ≤ max 1 ‖L.W‖ := le_max_left _ _
        have hw : ‖L.W‖ ≤ max 1 ‖L.W‖ := le_max_right _ _
        have hnorm : ‖(ILayer.sumMap (P := P) L).W‖ ≤ max 1 ‖L.W‖ :=
          hblock.trans (max_le (h1.trans hg) hw)
        exact max_le hg hnorm
      exact mul_le_mul hL ih (normProd_nonneg (sumMap (P := P) rest))
        (ILayer.normFactor_nonneg L)

end IActNet

end LipschitzNN
