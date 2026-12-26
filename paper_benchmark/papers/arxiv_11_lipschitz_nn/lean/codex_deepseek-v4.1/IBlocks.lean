import IndexedLift
import GadgetsMore
import GadgetsNorm

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ILayer

lemma normFactor_le_of_norm_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (L : ILayer α β) {g : ℝ} (hg1 : 1 ≤ g) (hg : ‖L.W‖ ≤ g) :
    normFactor L ≤ g := by
  classical
  unfold normFactor
  exact max_le hg1 hg

lemma normFactor_le_of_row_orth {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (L : ILayer α β) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : β, i ≠ j → ∑ a : α, L.W i a * L.W j a = 0)
    (hrow : ∀ i : β, ∑ a : α, (L.W i a) ^ 2 ≤ g ^ 2) :
    normFactor L ≤ max 1 g := by
  classical
  have hnorm : ‖L.W‖ ≤ g :=
    Matrix.norm_le_of_row_orth L.W hg horth hrow
  unfold normFactor
  exact max_le_max_left 1 hnorm

lemma normFactor_eq_one_of_perm {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    normFactor (ILayer.perm e) = 1 :=
  perm_normFactor_eq e

lemma normFactor_id (α : Type) [Fintype α] [DecidableEq α] :
    normFactor (ILayer.id α) = 1 := by
  classical
  unfold normFactor
  have h : ‖(ILayer.id α).W‖ ≤ 1 := by
    simpa [ILayer.id] using Matrix.l2_opNorm_one_le (α := α)
  exact max_eq_left h

end ILayer

namespace IActNet

lemma card_input_le_width {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    @Fintype.card α iα ≤ IActNet.width net := by
  induction net with
  | id α iα => simp [IActNet.width]
  | relu iα iμ iβ L rest ih => simp [IActNet.width]

noncomputable def toNetAt {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    {n m : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m) :
    IActNet α iα β iβ → Net n m
  | .id _ _ => by
      classical
      exact Net.affine ((ILayer.id α).toFinLayer eα eβ)
  | @IActNet.relu α β μ iα iμ iβ L rest => by
      classical
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      exact Net.relu (L.toFinLayer eα eμ) (toNetAt eμ eβ rest)

lemma toNetAt_evalVec {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    {n m : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m)
    (net : IActNet α iα β iβ) (x : α → ℝ) :
    Net.evalVec (toNetAt eα eβ net) (reindexVec eα x) =
      reindexVec eβ (IActNet.evalVec net x) := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      simp only [toNetAt, Net.evalVec, ILayer.reindex_apply, IActNet.evalVec,
        unindexVec_reindex, ILayer.id_apply]
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      letI : Fintype β := iβ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      simp only [toNetAt, Net.evalVec, IActNet.evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
      rw [← reindexVec_relu]
      exact ih eμ eβ (irelu (L.apply x))

lemma depth_toNetAt {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    {n m : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m)
    (net : IActNet α iα β iβ) :
    (toNetAt eα eβ net).depth = IActNet.depth net := by
  induction net generalizing n m with
  | id _ _ => rfl
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      change (Net.relu (L.toFinLayer eα eμ) (toNetAt eμ eβ rest)).depth =
        IActNet.depth (.relu iα iμ iβ L rest)
      simp only [Net.depth, IActNet.depth]
      exact congrArg Nat.succ (ih eμ eβ)

lemma width_toNetAt_le {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    {n m : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m)
    (net : IActNet α iα β iβ) :
    (toNetAt eα eβ net).width ≤ max n (max m (IActNet.width net)) := by
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      have hα : Fintype.card α = n := by
        simpa using Fintype.card_congr eα
      simp [toNetAt, Net.width, IActNet.width]
      omega
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      have hrec := ih eμ eβ
      have hcardμ : Fintype.card μ ≤ IActNet.width rest := card_input_le_width rest
      have hrec' : Net.width (toNetAt eμ eβ rest) ≤ max m (IActNet.width rest) := by
        refine le_trans hrec ?_
        have hle : Fintype.card μ ≤ max m (IActNet.width rest) :=
          le_trans hcardμ (le_max_right _ _)
        rw [max_eq_right hle]
      have hcardα : Fintype.card α = n := by
        simpa using Fintype.card_congr eα
      change (Net.relu (L.toFinLayer eα eμ) (toNetAt eμ eβ rest)).width ≤
        max n (max m (IActNet.width (.relu iα iμ iβ L rest)))
      simp only [Net.width, IActNet.width_relu]
      rw [hcardα]
      omega

lemma iHiddenProd_toNetAt {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    {n m : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m)
    (net : IActNet α iα β iβ)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily eα prev).Nonempty) :
    Net.ssnppAux (toNetAt eα eβ net) (mapFinFamily eα prev) hfin ≤
      iHiddenProd net prev hprev := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      have hfac : layerFactor ((ILayer.id α).toFinLayer eα eβ).W
          ((ILayer.id α).toFinLayer eα eβ).b (mapFinFamily eα prev) hfin =
            iLayerFactor (ILayer.id α) prev hprev := by
        simpa using ILayer.iLayerFactor_reindex eα eβ (ILayer.id α) prev hprev hfin
      simp only [toNetAt, Net.ssnppAux]
      rw [hfac]
      simpa [iHiddenProd, ILayer.normFactor_id] using
        ILayer.iLayerFactor_le_normFactor (ILayer.id α) prev hprev
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      have hne : (mapFinFamily eα prev).Nonempty := hfin
      have hAdmSet : admissibleSets
          (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b =
          mapFinFamily eμ (iAdmissibleSets L) := by
        have hAQ : admissibleSets (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b =
            iAdmissibleSets (L.reindex eα eμ) := by
          apply Finset.ext
          intro S
          rw [admissibleSets, iAdmissibleSets]
          simp [Admissible, IAdmissible, OppositeRow, ILayer.reindex, ILayer.toFinLayer,
            not_and, and_comm]
        rw [hAQ, ILayer.iAdmissibleSets_reindex]
      have hfac : layerFactor (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b
          (mapFinFamily eα prev) hne = iLayerFactor L prev hprev := by
        simpa using ILayer.iLayerFactor_reindex eα eμ L prev hprev hne
      have hne' : (mapFinFamily eμ (iAdmissibleSets L)).Nonempty := by
        rw [← hAdmSet]
        exact admissibleSets_nonempty _ _
      have hrest := ih eμ eβ (iAdmissibleSets L)
        (iAdmissibleSets_nonempty L) hne'
      simp only [toNetAt, Net.ssnppAux]
      rw [hfac]
      have hcongr := INet.ssnppAux_eq_of_prev_eq (toNetAt eμ eβ rest)
        (admissibleSets_nonempty _ _) hne' hAdmSet
      rw [hcongr]
      simpa [iHiddenProd] using
        mul_le_mul_of_nonneg_left hrest (iLayerFactor_nonneg L prev hprev)

lemma normProd_toNetAt_le : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → {n m : ℕ} →
    (eα : α ≃ Fin n) → (eβ : β ≃ Fin m) →
    (net : IActNet α iα β iβ) →
    Net.ssnppAux (toNetAt eα eβ net) ({Finset.univ} : Finset (Finset (Fin n)))
      (singleton_univ_nonempty n) ≤ normProd net := by
  intro α iα β iβ n m eα eβ net
  classical
  letI : Fintype α := iα
  letI : Fintype β := iβ
  let eα' := eα
  have hfin : (mapFinFamily eα' {Finset.univ}).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 := iHiddenProd_toNetAt eα eβ net {Finset.univ}
    singleton_family_nonempty hfin
  have h2 := INet.ssnppAux_eq_of_prev_eq (toNetAt eα eβ net) hfin
    (singleton_univ_nonempty n) (mapFinFamily_univ eα)
  rw [h2] at h1
  exact h1.trans (iHiddenProd_le_normProd net {Finset.univ} singleton_family_nonempty)

noncomputable def toScalarNetAt {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d)
    (net : IActNet α inferInstance (Fin 1) inferInstance) : Net d 1 :=
  toNetAt eα (Equiv.refl (Fin 1)) net

lemma toScalarNetAt_eval {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance)
    (x : α → ℝ) :
    Net.evalVec (toScalarNetAt eα net) (reindexVec eα x) =
      fun _ : Fin 1 => IActNet.evalVec net x 0 := by
  unfold toScalarNetAt
  rw [toNetAt_evalVec eα (Equiv.refl (Fin 1)) net x]
  funext i
  fin_cases i
  simp [reindexVec]

lemma ssnpp_toScalarNetAt_le_norm {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance) :
    Net.ssnpp (toScalarNetAt eα net) ≤ normProd net := by
  classical
  have h := normProd_toNetAt_le eα (Equiv.refl (Fin 1)) net
  have heq : Net.ssnpp (toScalarNetAt eα net) =
      Net.ssnppAux (toScalarNetAt eα net) ({Finset.univ} : Finset (Finset (Fin d)))
        (singleton_univ_nonempty d) :=
    Net.ssnpp_eq_ssnppAux _ _ _ rfl
  rw [heq]
  exact h

end IActNet

end LipschitzNN
