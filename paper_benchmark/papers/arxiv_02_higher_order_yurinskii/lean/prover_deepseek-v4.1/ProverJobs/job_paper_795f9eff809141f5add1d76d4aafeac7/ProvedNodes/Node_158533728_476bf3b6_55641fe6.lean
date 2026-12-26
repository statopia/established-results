import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem standard_pi_affine_gaussian_convolution_476bf3b6 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (σ : ℝ) (hσ : 0 < σ)
    (h : (Fin d → ℝ) → ℝ) (hh_meas : Measurable h)
    (M : ℝ) (hM : 0 ≤ M) (h_bound : ∀ u : Fin d → ℝ, |h u| ≤ M)
    (x : Fin d → ℝ),
    Integrable (fun z : Fin d → ℝ => h (x + σ • z))
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
    Integrable (fun u : Fin d → ℝ =>
      h u * ∏ j : Fin d,
        (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2)))) volume ∧
    (∫ z : Fin d → ℝ, h (x + σ • z)
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      = ∫ u : Fin d → ℝ,
          h u * ∏ j : Fin d,
            (σ * Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2))) ∂volume) := by
  /- @proof-region region.target-node.session.5fefbe7542f3a32b begin -/
  intro d hd σ hσ h hh_meas M hM h_bound x
  have hM' : 0 ≤ M := hM
  haveI : IsFiniteMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    constructor
    rw [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi, Measure.pi_univ]
    simp [Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
  let κ : Fin d → ℝ → ℝ := fun j v =>
    (σ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((x j - v) ^ 2 / (2 * σ ^ 2)))
  have hκ_nonneg : ∀ j v, 0 ≤ κ j v := by
    intro j v
    positivity
  have hκ_int : ∀ j, Integrable (κ j) volume := by
    intro j
    have hκ_eq : κ j = ProbabilityTheory.gaussianPDFReal (x j) (σ ^ 2).toNNReal := by
      funext v
      change (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((x j - v) ^ 2 / (2 * σ ^ 2))) =
        ProbabilityTheory.gaussianPDFReal (x j) (σ ^ 2).toNNReal v
      rw [← one_div]
      simpa only [neg_div] using
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_kernel_eq_gaussianPDFReal
          hσ (x j) v
    rw [hκ_eq]
    exact ProbabilityTheory.integrable_gaussianPDFReal (x j) (σ ^ 2).toNNReal
  have hK_int : Integrable (fun u : Fin d → ℝ => ∏ j, κ j (u j)) volume := by
    have hp : Integrable (fun u : Fin d → ℝ => ∏ j, κ j (u j))
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
      MeasureTheory.Integrable.fintype_prod (fun j => hκ_int j)
    simpa using hp
  refine ⟨?_, ?_, ?_⟩
  · exact Integrable.of_bound
      ((hh_meas.comp (by fun_prop)).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using h_bound (x + σ • z))
  · change Integrable (fun u : Fin d → ℝ => h u * ∏ j, κ j (u j)) volume
    have hprod_meas : Measurable (fun u : Fin d → ℝ => ∏ j, κ j (u j)) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (fun u : Fin d → ℝ => h u * ∏ j, κ j (u j)) volume :=
      (hh_meas.mul hprod_meas).aestronglyMeasurable
    have hbound_int : Integrable (fun u : Fin d → ℝ => M * ∏ j, κ j (u j)) volume :=
      hK_int.const_mul M
    refine Integrable.mono' hbound_int hmeas ?_
    refine Filter.Eventually.of_forall fun u => ?_
    have hprod_nonneg : 0 ≤ ∏ j, κ j (u j) :=
      Finset.prod_nonneg fun j _ => hκ_nonneg j (u j)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nonneg]
    exact mul_le_mul_of_nonneg_right (h_bound u) hprod_nonneg
  · let p : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let P : (Fin d → ℝ) → ℝ := fun z => ∏ j, p (z j)
    have hp_meas : Measurable p := by
      change Measurable (ProbabilityTheory.gaussianPDFReal 0 1)
      exact ProbabilityTheory.measurable_gaussianPDFReal 0 1
    have hp_nonneg : ∀ t, 0 ≤ p t := fun t =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
    have hp_int : Integrable p volume := by
      exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
    have hP_int : Integrable P volume := by
      have hp_pi : Integrable (fun z : Fin d → ℝ => ∏ j, p (z j))
          (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
        MeasureTheory.Integrable.fintype_prod (fun j => hp_int)
      simpa [P] using hp_pi
    have hμ_eq : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
        volume.withDensity (fun z : Fin d → ℝ => ENNReal.ofReal (P z)) := by
      rw [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
      apply Measure.pi_eq
      intro s hs
      let R : Set (Fin d → ℝ) := Set.univ.pi s
      have hR_meas : MeasurableSet R := MeasurableSet.univ_pi hs
      rw [withDensity_apply _ hR_meas]
      have h_ind_int : Integrable (R.indicator P) volume := hP_int.indicator hR_meas
      have h_ind_nonneg : ∀ᵐ z ∂volume, 0 ≤ R.indicator P z :=
        Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ R
          · rw [Set.indicator_of_mem hz]
            exact Finset.prod_nonneg fun j _ => hp_nonneg (z j)
          · rw [Set.indicator_of_notMem hz]
      have hlin := MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_ind_int h_ind_nonneg
      have h_ofReal_indicator :
          (fun z : Fin d → ℝ => ENNReal.ofReal (R.indicator P z)) =
            R.indicator (fun z : Fin d → ℝ => ENNReal.ofReal (P z)) := by
        funext z
        by_cases hz : z ∈ R <;> simp [Set.indicator, hz]
      have hpoint : R.indicator P =
          (fun z : Fin d → ℝ => ∏ j, (s j).indicator p (z j)) := by
        funext z
        by_cases hz : z ∈ R
        · rw [Set.indicator_of_mem hz]
          symm
          exact Finset.prod_congr rfl fun j _ =>
            Set.indicator_of_mem (hz j (Set.mem_univ j)) p
        · have hnot : ∃ j, z j ∉ s j := by
            simpa [R, Set.mem_univ_pi] using hz
          obtain ⟨j, hj⟩ := hnot
          rw [Set.indicator_of_notMem hz]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Set.indicator, hj])
      have h_rect_prod : (∫ z : Fin d → ℝ, R.indicator P z ∂volume) =
          ∏ j, ∫ v : ℝ, (s j).indicator p v ∂volume := by
        rw [hpoint]
        simpa using MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : Fin d => (volume : Measure ℝ))
          (f := fun j (v : ℝ) => (s j).indicator p v)
      have hset : ∀ j, (∫ v : ℝ, (s j).indicator p v ∂volume) =
          ∫ v : ℝ in s j, p v ∂volume :=
        fun j => MeasureTheory.integral_indicator (hs j)
      rw [← MeasureTheory.lintegral_indicator hR_meas (fun z => ENNReal.ofReal (P z))]
      rw [← h_ofReal_indicator]
      rw [← hlin]
      rw [h_rect_prod]
      simp_rw [hset]
      rw [ENNReal.ofReal_prod_of_nonneg]
      swap
      · intro j _
        exact MeasureTheory.integral_nonneg fun v => hp_nonneg v
      apply Finset.prod_congr rfl
      intro j _
      have hgj : Statlib.StatFoundation.RandomVariable.Gaussian.standardReal (s j) =
          ENNReal.ofReal (∫ v : ℝ in s j, p v ∂volume) := by
        simpa [p, Statlib.StatFoundation.RandomVariable.Gaussian.standardReal] using
          ProbabilityTheory.gaussianReal_apply_eq_integral (0 : ℝ) (v := 1)
            (by norm_num) (s j)
      exact hgj.symm
    have hP_meas : Measurable P := by
      change Measurable (fun z : Fin d → ℝ => ∏ j, p (z j))
      fun_prop
    have hP_nonneg : ∀ z, 0 ≤ P z := fun z =>
      Finset.prod_nonneg fun j _ => hp_nonneg (z j)
    have hdens_meas : Measurable (fun z : Fin d → ℝ => ENNReal.ofReal (P z)) := by
      fun_prop
    rw [hμ_eq]
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Filter.Eventually.of_forall fun z => by simp)]
    have hdens_apply :
        (fun z : Fin d → ℝ => (ENNReal.ofReal (P z)).toReal • h (x + σ • z)) =
          (fun z : Fin d → ℝ => h (x + σ • z) * P z) := by
      funext z
      rw [ENNReal.toReal_ofReal (hP_nonneg z), smul_eq_mul, mul_comm]
    rw [hdens_apply]
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := σ • LinearMap.id
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun z => x + σ • z
    have hdet : LinearMap.det L = σ ^ d := by
      simp [L, LinearMap.det_smul]
    have hdet_ne : LinearMap.det L ≠ 0 := by
      rw [hdet]
      exact pow_ne_zero d hσ.ne'
    have hmapL : Measure.map (⇑L) volume =
        ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
    let c : ENNReal := ENNReal.ofReal |((σ ^ d)⁻¹)|
    have hmap_scale : Measure.map (fun z : Fin d → ℝ => σ • z) volume = c • volume := by
      simpa [c, L, hdet] using hmapL
    have hmapT : Measure.map T volume = c • volume := by
      have hTcomp : T = (fun u : Fin d → ℝ => x + u) ∘ (fun z : Fin d → ℝ => σ • z) := by
        funext z
        rfl
      calc
        Measure.map T volume
            = Measure.map (fun u : Fin d → ℝ => x + u)
                (Measure.map (fun z : Fin d → ℝ => σ • z) volume) := by
                rw [hTcomp, ← Measure.map_map]
                · exact (by fun_prop : Measurable fun u : Fin d → ℝ => x + u)
                · exact (by fun_prop : Measurable fun z : Fin d → ℝ => σ • z)
        _ = Measure.map (fun u : Fin d → ℝ => x + u) (c • volume) := by rw [hmap_scale]
        _ = c • Measure.map (fun u : Fin d → ℝ => x + u) volume := by
              rw [Measure.map_smul]
        _ = c • volume := by rw [MeasureTheory.map_add_left_eq_self]
    let shiftInv : (Fin d → ℝ) → (Fin d → ℝ) := fun u j => (u j - x j) / σ
    let G : (Fin d → ℝ) → ℝ := fun u => h u * P (shiftInv u)
    have hS_T : ∀ z : Fin d → ℝ, shiftInv (T z) = z := by
      intro z
      funext j
      simp [shiftInv, T]
      field_simp [hσ.ne']
    have hG_meas : Measurable G := by
      change Measurable (fun u : Fin d → ℝ => h u * P (fun j => (u j - x j) / σ))
      fun_prop
    have hint_map : (∫ u : Fin d → ℝ, G u ∂Measure.map T volume) =
        ∫ z : Fin d → ℝ, G (T z) ∂volume :=
      MeasureTheory.integral_map (μ := volume) (φ := T) (f := G)
        (by fun_prop : Measurable T).aemeasurable hG_meas.aestronglyMeasurable
    have hint_change : c.toReal • (∫ u : Fin d → ℝ, G u ∂volume) =
        ∫ z : Fin d → ℝ, h (T z) * P z ∂volume := by
      rw [hmapT, MeasureTheory.integral_smul_measure] at hint_map
      simpa [G, hS_T, T] using hint_map
    have hc_toReal : c.toReal = (σ ^ d)⁻¹ := by
      simp only [c]
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
      exact abs_of_pos (inv_pos.mpr (pow_pos hσ d))
    have hp_eq : ∀ t : ℝ, p t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
      intro t
      have h := Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_kernel_eq_gaussianPDFReal
        (σ := 1) (by norm_num) 0 t
      simpa [p, one_div, neg_sq, neg_div] using h.symm
    have hfinal_coeff : ∀ u : Fin d → ℝ,
        c.toReal * P (shiftInv u) = ∏ j, κ j (u j) := by
      intro u
      have hcoord : ∀ j, σ⁻¹ * p ((u j - x j) / σ) = κ j (u j) := by
        intro j
        have harg : (((u j - x j) / σ) ^ 2) / 2 =
            (x j - u j) ^ 2 / (2 * σ ^ 2) := by
          field_simp [hσ.ne']
          ring
        have hcoef : σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
            (σ * Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [mul_inv]
        calc
          σ⁻¹ * p ((u j - x j) / σ)
              = σ⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
                  Real.exp (-((((u j - x j) / σ) ^ 2) / 2))) := by rw [hp_eq]
          _ = (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                Real.exp (-((((u j - x j) / σ) ^ 2) / 2)) := by ring
          _ = (σ * Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2))) := by rw [hcoef, harg]
      have hprod_scale : (∏ j, σ⁻¹ * p ((u j - x j) / σ)) =
          (σ ^ d)⁻¹ * P (shiftInv u) := by
        rw [Finset.prod_mul_distrib]
        have hconst : (∏ _ : Fin d, σ⁻¹) = (σ ^ d)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        rw [hconst]
      rw [hc_toReal, ← hprod_scale]
      exact Finset.prod_congr rfl fun j _ => hcoord j
    have hfinal_point : ∀ u : Fin d → ℝ,
        c.toReal • G u = h u * ∏ j, κ j (u j) := by
      intro u
      change c.toReal * (h u * P (shiftInv u)) = h u * ∏ j, κ j (u j)
      rw [show c.toReal * (h u * P (shiftInv u)) =
          h u * (c.toReal * P (shiftInv u)) by ring, hfinal_coeff u]
    rw [← hint_change]
    rw [← MeasureTheory.integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => hfinal_point u
  /- @proof-region region.target-node.session.5fefbe7542f3a32b end -/

end Statlib.Imported

