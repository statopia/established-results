import Assembly
import FactorChain

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ILayer

lemma admissibleSets_toFinLayer {α β : Type} [Fintype α] [Fintype β]
    {m n : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) :
    admissibleSets (L.toFinLayer eα eβ).W (L.toFinLayer eα eβ).b =
      mapFinFamily eβ (iAdmissibleSets L) := by
  classical
  have hAQ : admissibleSets (L.toFinLayer eα eβ).W (L.toFinLayer eα eβ).b =
      iAdmissibleSets (L.reindex eα eβ) := by
    apply Finset.ext
    intro S
    rw [admissibleSets, iAdmissibleSets]
    simp [Admissible, IAdmissible, OppositeRow, ILayer.reindex, ILayer.toFinLayer,
      not_and, and_comm]
  rw [hAQ, iAdmissibleSets_reindex]

/-- A scalar readout with coefficients `w`. -/
noncomputable def scalarReadout {α : Type} (w : α → ℝ) : ILayer α (Fin 1) where
  W := Matrix.of fun _ a => w a
  b := 0

@[simp] lemma scalarReadout_apply {α : Type} [Fintype α] (w : α → ℝ) (x : α → ℝ) :
    (scalarReadout w).apply x 0 = ∑ a : α, w a * x a := by
  simp [scalarReadout, apply, Matrix.mulVec, dotProduct]

lemma normFactor_scalarReadout_le {α : Type} [Fintype α] (w : α → ℝ) {g : ℝ}
    (hg1 : 1 ≤ g) (hsum : ∑ a : α, (w a) ^ 2 ≤ g ^ 2) :
    ILayer.normFactor (scalarReadout w) ≤ g := by
  classical
  have h := ILayer.normFactor_le_of_row_orth (scalarReadout w) (g := g) (by linarith)
    (by
      intro i j hij
      exact False.elim (hij (Subsingleton.elim i j)))
    (by
      intro i
      simpa [scalarReadout] using hsum)
  simpa [max_eq_right hg1] using h

/-- Readout selecting one coordinate with coefficient one. -/
noncomputable def selectReadout {α : Type} [DecidableEq α] (a0 : α) : ILayer α (Fin 1) :=
  scalarReadout (fun a => if a = a0 then 1 else 0)

lemma normFactor_selectReadout_le {α : Type} [Fintype α] [DecidableEq α] (a0 : α) :
    ILayer.normFactor (selectReadout a0) ≤ 1 := by
  classical
  apply normFactor_scalarReadout_le (fun a => if a = a0 then (1 : ℝ) else 0) (by norm_num)
  simpa using (Finset.sum_ite_eq' (Finset.univ : Finset α) a0 (fun _ => (1 : ℝ)))

end ILayer

namespace IActNet

/-- Lower an indexed activation network with a separate final affine map to an ordinary
network, using explicitly chosen coordinate equivalences. -/
noncomputable def toNetAtWith {α β ρ : Type} [iα : Fintype α] [iβ : Fintype β]
    [iρ : Fintype ρ] {n m : ℕ} (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m) :
    IActNet α iα β iβ → ILayer β ρ → Net n m
  | .id _ _, Lout => Net.affine (Lout.toFinLayer eα eρ)
  | @IActNet.relu α' β' μ iα' iμ iβ' L rest, Lout => by
      classical
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      exact Net.relu (L.toFinLayer eα eμ) (toNetAtWith eμ eρ rest Lout)

lemma toNetAtWith_evalVec {α β ρ : Type} [iα : Fintype α] [iβ : Fintype β]
    [iρ : Fintype ρ] {n m : ℕ} (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m)
    (net : IActNet α iα β iβ) (Lout : ILayer β ρ) (x : α → ℝ) :
    Net.evalVec (toNetAtWith eα eρ net Lout) (reindexVec eα x) =
      reindexVec eρ (Lout.apply (IActNet.evalVec net x)) := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      simp only [toNetAtWith, Net.evalVec, IActNet.evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      simp only [toNetAtWith, Net.evalVec, IActNet.evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
      rw [← reindexVec_relu]
      exact ih eμ eρ Lout (irelu (L.apply x))

lemma depth_toNetAtWith {α β ρ : Type} [iα : Fintype α] [iβ : Fintype β]
    [iρ : Fintype ρ] {n m : ℕ} (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m)
    (net : IActNet α iα β iβ) (Lout : ILayer β ρ) :
    (toNetAtWith eα eρ net Lout).depth = IActNet.depth net := by
  classical
  induction net generalizing n m with
  | id _ _ => simp [toNetAtWith, Net.depth, IActNet.depth]
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      simp only [toNetAtWith, Net.depth, IActNet.depth]
      exact congrArg Nat.succ (ih eμ eρ Lout)

lemma card_eq_of_equiv {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n) :
    Fintype.card α = n := by
  simpa using Fintype.card_congr e

lemma width_toNetAtWith_le {α β ρ : Type} [iα : Fintype α] [iβ : Fintype β]
    [iρ : Fintype ρ] {n m : ℕ} (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m)
    (net : IActNet α iα β iβ) (Lout : ILayer β ρ) :
    (toNetAtWith eα eρ net Lout).width ≤
      max n (max m (IActNet.width net)) := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      have hn : Fintype.card α = n := card_eq_of_equiv eα
      simp only [toNetAtWith, Net.width, IActNet.width, hn]
      omega
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      have hcard : Fintype.card α = n := card_eq_of_equiv eα
      have hrec := ih eμ eρ Lout
      have hcardμ : Fintype.card μ ≤ IActNet.width rest := IActNet.card_input_le_width rest
      have hrec' : (toNetAtWith eμ eρ rest Lout).width ≤
          max m (max n (IActNet.width rest)) := by
        refine hrec.trans ?_
        apply max_le
        · exact (le_trans hcardμ (le_max_right n (IActNet.width rest))).trans
            (le_max_right m (max n (IActNet.width rest)))
        · apply max_le
          · exact le_max_left m (max n (IActNet.width rest))
          · exact (le_max_right n (IActNet.width rest)).trans
              (le_max_right m (max n (IActNet.width rest)))
      simp only [toNetAtWith, Net.width, IActNet.width, hcard]
      apply max_le
      · exact le_max_left n _
      · refine hrec'.trans ?_
        exact le_max_right n _

end IActNet

namespace IActNet

lemma ssnppAux_toNetAtWith_le_split {α β ρ : Type} [iα : Fintype α]
    [iβ : Fintype β] [iρ : Fintype ρ] {n m : ℕ}
    (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m)
    (net : IActNet α iα β iβ) (Lout : ILayer β ρ)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily eα prev).Nonempty) :
    Net.ssnppAux (toNetAtWith eα eρ net Lout) (mapFinFamily eα prev) hfin ≤
      IActNet.iHiddenProd net prev hprev *
        iLayerFactor Lout (IActNet.tailFamily net prev)
          (IActNet.tailFamily_nonempty net prev hprev) := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      have hfac : layerFactor (Lout.toFinLayer eα eρ).W (Lout.toFinLayer eα eρ).b
          (mapFinFamily eα prev) hfin = iLayerFactor Lout prev hprev :=
        ILayer.iLayerFactor_reindex eα eρ Lout prev hprev hfin
      simp only [toNetAtWith, Net.ssnppAux, IActNet.iHiddenProd, IActNet.tailFamily]
      rw [hfac]
      simp
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      have hne : (mapFinFamily eα prev).Nonempty := hfin
      have hAdm : admissibleSets (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b =
          mapFinFamily eμ (iAdmissibleSets L) :=
        ILayer.admissibleSets_toFinLayer eα eμ L
      have hfac : layerFactor (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b
          (mapFinFamily eα prev) hne = iLayerFactor L prev hprev :=
        ILayer.iLayerFactor_reindex eα eμ L prev hprev hne
      have hne' : (mapFinFamily eμ (iAdmissibleSets L)).Nonempty := by
        rw [← hAdm]
        exact admissibleSets_nonempty _ _
      have hrest := ih eμ eρ Lout (iAdmissibleSets L)
        (iAdmissibleSets_nonempty L) hne'
      have hcongr := INet.ssnppAux_eq_of_prev_eq (toNetAtWith eμ eρ rest Lout)
        (admissibleSets_nonempty (ILayer.toFinLayer eα eμ L).W
          (ILayer.toFinLayer eα eμ L).b) hne' hAdm
      simp only [toNetAtWith, Net.ssnppAux, IActNet.iHiddenProd, IActNet.tailFamily]
      rw [hfac]
      rw [hcongr]
      calc
        iLayerFactor L prev hprev *
            Net.ssnppAux (toNetAtWith eμ eρ rest Lout)
              (mapFinFamily eμ (iAdmissibleSets L)) hne'
            ≤ iLayerFactor L prev hprev *
                (IActNet.iHiddenProd rest (iAdmissibleSets L)
                    (iAdmissibleSets_nonempty L) *
                  iLayerFactor Lout
                    (IActNet.tailFamily rest (iAdmissibleSets L))
                    (IActNet.tailFamily_nonempty rest (iAdmissibleSets L)
                      (iAdmissibleSets_nonempty L))) :=
              mul_le_mul_of_nonneg_left hrest
                (iLayerFactor_nonneg L prev hprev)
        _ = iLayerFactor L prev hprev *
              IActNet.iHiddenProd rest (iAdmissibleSets L)
                (iAdmissibleSets_nonempty L) *
            iLayerFactor Lout (IActNet.tailFamily rest (iAdmissibleSets L))
              (IActNet.tailFamily_nonempty rest (iAdmissibleSets L)
                (iAdmissibleSets_nonempty L)) := by ring

noncomputable def toScalarNetAtWith {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d)
    (net : IActNet α inferInstance (Fin 1) inferInstance) : Net d 1 :=
  toNetAtWith eα (Equiv.refl (Fin 1)) net (ILayer.id (Fin 1))

lemma toScalarNetAtWith_eval {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance)
    (x : α → ℝ) :
    Net.evalVec (toScalarNetAtWith eα net) (reindexVec eα x) =
      fun _ : Fin 1 => IActNet.evalVec net x 0 := by
  unfold toScalarNetAtWith
  rw [toNetAtWith_evalVec eα (Equiv.refl (Fin 1)) net (ILayer.id (Fin 1)) x]
  funext i
  fin_cases i
  simp [reindexVec, ILayer.id_apply]

lemma depth_toScalarNetAtWith {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance) :
    (toScalarNetAtWith eα net).depth = IActNet.depth net :=
  depth_toNetAtWith eα (Equiv.refl (Fin 1)) net (ILayer.id (Fin 1))

lemma width_toScalarNetAtWith_le {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance) :
    (toScalarNetAtWith eα net).width ≤ max d (IActNet.width net) := by
  have h := width_toNetAtWith_le eα (Equiv.refl (Fin 1)) net (ILayer.id (Fin 1))
  have hcard : Fintype.card α = d := by simpa using Fintype.card_congr eα
  have hw : 1 ≤ IActNet.width net := by
    simpa using IActNet.card_output_le_width net
  have h1 : max 1 (IActNet.width net) = IActNet.width net := max_eq_right hw
  rw [h1] at h
  simpa [toScalarNetAtWith, hcard] using h

lemma ssnpp_toScalarNetAtWith_le_norm {α : Type} [Fintype α] {d : ℕ}
    (eα : α ≃ Fin d) (net : IActNet α inferInstance (Fin 1) inferInstance) :
    Net.ssnpp (toScalarNetAtWith eα net) ≤ IActNet.normProd net := by
  classical
  have hfin : (mapFinFamily eα ({Finset.univ} : Finset (Finset α))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 := ssnppAux_toNetAtWith_le_split eα (Equiv.refl (Fin 1)) net
    (ILayer.id (Fin 1)) {Finset.univ} singleton_family_nonempty hfin
  have hid : iLayerFactor (ILayer.id (Fin 1))
      (IActNet.tailFamily net {Finset.univ})
      (IActNet.tailFamily_nonempty net {Finset.univ} singleton_family_nonempty) ≤ 1 := by
    have hle := ILayer.iLayerFactor_le_normFactor (ILayer.id (Fin 1))
      (IActNet.tailFamily net {Finset.univ})
      (IActNet.tailFamily_nonempty net {Finset.univ} singleton_family_nonempty)
    simpa [ILayer.normFactor_id] using hle
  have h2 : Net.ssnppAux (toScalarNetAtWith eα net)
      (mapFinFamily eα ({Finset.univ} : Finset (Finset α))) hfin ≤
      IActNet.normProd net := by
    calc
      Net.ssnppAux (toScalarNetAtWith eα net)
          (mapFinFamily eα ({Finset.univ} : Finset (Finset α))) hfin
          ≤ IActNet.iHiddenProd net {Finset.univ} singleton_family_nonempty * 1 := by
            exact h1.trans (mul_le_mul_of_nonneg_left hid
              (IActNet.iHiddenProd_nonneg net {Finset.univ} singleton_family_nonempty))
      _ = IActNet.iHiddenProd net {Finset.univ} singleton_family_nonempty := mul_one _
      _ ≤ IActNet.normProd net :=
        IActNet.iHiddenProd_le_normProd net {Finset.univ} singleton_family_nonempty
  have hass : Net.ssnpp (toScalarNetAtWith eα net) =
      Net.ssnppAux (toScalarNetAtWith eα net)
        (mapFinFamily eα ({Finset.univ} : Finset (Finset α))) hfin := by
    have huniv : mapFinFamily eα ({Finset.univ} : Finset (Finset α)) =
        ({Finset.univ} : Finset (Finset (Fin d))) := mapFinFamily_univ eα
    exact Net.ssnpp_eq_ssnppAux _ _ hfin huniv
  rw [hass]
  exact h2

end IActNet

namespace Scan

namespace SigBlock

noncomputable def toNetAtWith {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : Scan.SigBlock S) : Net n n := by
  classical
  letI : Fintype B.μ := B.iμ
  exact IActNet.toNetAtWith e e B.block.hidden B.block.out

lemma evalVec_toNetAtWith {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : Scan.SigBlock S) (x : S → ℝ) :
    Net.evalVec (B.toNetAtWith e) (reindexVec e x) =
      reindexVec e (B.evalVec x) := by
  classical
  letI : Fintype B.μ := B.iμ
  simpa [toNetAtWith, Scan.SigBlock.evalVec, IActBlock.evalVec] using
    IActNet.toNetAtWith_evalVec e e B.block.hidden B.block.out x

lemma depth_toNetAtWith {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : Scan.SigBlock S) :
    (B.toNetAtWith e).depth = B.depth := by
  classical
  letI : Fintype B.μ := B.iμ
  simpa [toNetAtWith, Scan.SigBlock.depth] using
    IActNet.depth_toNetAtWith e e B.block.hidden B.block.out

lemma width_toNetAtWith_le {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : Scan.SigBlock S) :
    (B.toNetAtWith e).width ≤ max n B.width := by
  classical
  letI : Fintype B.μ := B.iμ
  have hcard : Fintype.card S = n := by simpa using Fintype.card_congr e
  have h := IActNet.width_toNetAtWith_le e e B.block.hidden B.block.out
  simpa [toNetAtWith, Scan.SigBlock.width, hcard, max_assoc] using h

lemma ssnppAux_toNetAtWith_le_split {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : Scan.SigBlock S)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily e prev).Nonempty) :
    Net.ssnppAux (B.toNetAtWith e) (mapFinFamily e prev) hfin ≤
      B.splitFactor prev hprev := by
  classical
  letI : Fintype B.μ := B.iμ
  simpa [toNetAtWith, Scan.SigBlock.splitFactor] using
    IActNet.ssnppAux_toNetAtWith_le_split e e B.block.hidden B.block.out
      prev hprev hfin

end SigBlock

end Scan

end LipschitzNN
