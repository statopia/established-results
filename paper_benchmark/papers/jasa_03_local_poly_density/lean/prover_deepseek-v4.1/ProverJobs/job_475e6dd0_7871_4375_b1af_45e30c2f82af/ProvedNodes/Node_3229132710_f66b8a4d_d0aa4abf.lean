import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1403235059_35831992_4c71cce4
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3289032088_e21047d6_6173ce77

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem smoothing_bias_expectand_asymptotic_f66b8a4d : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p) (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1) (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1),
    ∀ j : Fin (p + 1),
          Filter.Tendsto
            (fun h : ℝ =>
              ((MeasureTheory.integral ν (fun y : ℝ =>
                  ((y - x) / h) ^ (j : ℕ) *
                    (Statlib.StatFoundation.Convergence.populationCDF ν y -
                      Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                        ((y - x) / h) ^ ℓ *
                          (h ^ ℓ * iteratedDerivWithin ℓ
                            (Statlib.StatFoundation.Convergence.populationCDF ν)
                            (MeasureTheory.Measure.support ν) x /
                            (Nat.factorial ℓ : ℝ)))) *
                    K ((y - x) / h)) -
                h ^ (p + 2) *
                  (densityAt ν x *
                    (cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)) *
                    (∫ u in scaledSupport ν x h, u ^ (p + 1 + (j : ℕ)) * K u))) /
              h ^ (p + 2)))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
  /- @proof-region region.target-node.session.78ce5a43a581aae4 begin -/
  intro ν _ p hp x hx_support hF_cont h_support_smooth hf_pos K hK_cont hK_support j
  obtain ⟨δ, hδpos, C, hCpos, hmass, hTaylor⟩ :=
    local_support_density_and_taylor_35831992 ν p hp x hx_support hF_cont h_support_smooth hf_pos
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hnot_cl : u ∉ closure (Function.support K) := by
      simpa [hK_support] using hu
    by_contra hKu
    exact hnot_cl (subset_closure (by simpa [Function.support] using hKu))
  have hν_compl_support : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
    MeasureTheory.Measure.measure_compl_support
  have h_ae_support : ∀ᵐ y : ℝ ∂ν, y ∈ MeasureTheory.Measure.support ν := by
    rw [MeasureTheory.ae_iff]
    exact hν_compl_support
  have h_support_measurable : MeasurableSet (MeasureTheory.Measure.support ν) :=
    MeasureTheory.Measure.isClosed_support.measurableSet
  have hK_bound : ∃ M : ℝ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |K u| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc).exists_bound_of_continuousOn hK_cont
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs] using hM u hu⟩
  obtain ⟨M, hM⟩ := hK_bound
  obtain ⟨δ2, hδ2pos, g, hprops2⟩ :=
    local_support_density_representation_e21047d6 ν p hp x hx_support hF_cont h_support_smooth hf_pos
  dsimp only at hprops2
  obtain ⟨hxC, hC_ord, hg_cont, hg_nonneg, hg_x_density, hν_density, hg_deriv,
    hderiv_agree, hg_x_iter⟩ := hprops2
  let A : Set ℝ := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ2) (x + δ2)
  have hA_meas : MeasurableSet A :=
    h_support_measurable.inter isOpen_Ioo.measurableSet
  let F0 : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let D : ℕ → ℝ := fun l =>
    iteratedDerivWithin l (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x
  let Acoef : ℝ := cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)
  let G : ℝ → ℝ → ℝ := fun h y =>
    let u : ℝ := (y - x) / h
    u ^ (j : ℕ) *
      (F0 y -
        Finset.sum (Finset.range (p + 1)) (fun l : ℕ =>
          u ^ l * (h ^ l * D l / (Nat.factorial l : ℝ)))) *
      K u
  have hG_restrict : ∀ h : ℝ, 0 < h → h < δ2 →
      (∫ y : ℝ, G h y ∂ν) = ∫ y in A, G h y ∂ν := by
    intro h hh0 hhδ
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [h_ae_support] with y hyS hyA
    have hyNotI : y ∉ Set.Ioo (x - δ2) (x + δ2) := fun hyI => hyA ⟨hyS, hyI⟩
    have hdist : δ2 ≤ |y - x| := by
      by_contra hlt
      have hlt' : |y - x| < δ2 := lt_of_not_ge hlt
      have habs := abs_lt.mp hlt'
      exact hyNotI ⟨by linarith, by linarith⟩
    have hu_out : (y - x) / h ∉ Set.Icc (-1 : ℝ) 1 := by
      intro hu
      have hu_abs : |(y - x) / h| ≤ 1 := abs_le.mpr hu
      have hmul : |y - x| = h * |(y - x) / h| := by
        have hcancel : h * ((y - x) / h) = y - x := by field_simp [ne_of_gt hh0]
        calc
          |y - x| = |h * ((y - x) / h)| := by rw [hcancel]
          _ = |h| * |(y - x) / h| := abs_mul _ _
          _ = h * |(y - x) / h| := by rw [abs_of_pos hh0]
      have hle : |y - x| ≤ h := by
        rw [hmul]
        calc
          h * |(y - x) / h| ≤ h * 1 := mul_le_mul_of_nonneg_left hu_abs (le_of_lt hh0)
          _ = h := mul_one h
      linarith
    simp [G, hK_zero _ hu_out]
  have hG_density : ∀ h : ℝ, 0 < h → h < δ2 →
      (∫ y in A, G h y ∂ν) = ∫ y in A, G h y * g y ∂volume := by
    intro h hh0 hhδ
    let φ : ℝ → ENNReal := fun y => ENNReal.ofReal (g y)
    have hφ_cont : ContinuousOn φ A :=
      ENNReal.continuous_ofReal.comp_continuousOn hg_cont
    have hφ_ae : AEMeasurable φ (volume.restrict A) := hφ_cont.aemeasurable hA_meas
    have hφ_lt : ∀ᵐ y ∂(volume.restrict A), φ y < ⊤ :=
      Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
    calc
      ∫ y in A, G h y ∂ν
          = ∫ y, G h y ∂(ν.restrict A) := rfl
      _ = ∫ y, G h y ∂((volume.withDensity φ).restrict A) := by rw [hν_density]
      _ = ∫ y, G h y ∂((volume.restrict A).withDensity φ) := by
            rw [MeasureTheory.restrict_withDensity hA_meas φ]
      _ = ∫ y, (φ y).toReal • G h y ∂(volume.restrict A) := by
            rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_ae hφ_lt]
      _ = ∫ y in A, G h y * g y ∂volume := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [MeasureTheory.ae_restrict_mem hA_meas] with y hyA
            have hnonneg : 0 ≤ g y := hg_nonneg y hyA
            rw [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
            ring
  have hU_meas : ∀ h : ℝ, h ≠ 0 → MeasurableSet (scaledSupport ν x h) := by
    intro h hh
    have hclosed : IsClosed (scaledSupport ν x h) := by
      change IsClosed ((fun u : ℝ => x + h * u) ⁻¹' (MeasureTheory.Measure.support ν))
      exact MeasureTheory.Measure.isClosed_support.preimage (by fun_prop)
    exact hclosed.measurableSet
  have h_affine_integral : ∀ (h : ℝ), 0 < h → ∀ (f : ℝ → ℝ),
      (∫ y : ℝ, f y ∂volume) = h * ∫ u : ℝ, f (x + h * u) ∂volume := by
    intro h hh0 f
    have htrans : (∫ t : ℝ, f (x + t) ∂volume) = ∫ y : ℝ, f y ∂volume := by
      simpa [add_comm] using
        (MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) f x)
    have hscale :=
      MeasureTheory.Measure.integral_comp_mul_left (g := fun t : ℝ => f (x + t)) (a := h)
    rw [abs_of_pos (inv_pos.mpr hh0), smul_eq_mul, htrans] at hscale
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh0), one_mul]
  let Q : ℝ → ℝ → ℝ := fun h u =>
    ((u ^ (j : ℕ) *
      (F0 (x + h * u) -
        Finset.sum (Finset.range (p + 1)) (fun l : ℕ =>
          u ^ l * (h ^ l * D l / (Nat.factorial l : ℝ))))) *
      K u) * g (x + h * u)
  let W : ℝ → Set ℝ := fun h => scaledSupport ν x h ∩ Set.Icc (-1 : ℝ) 1
  have hW_meas : ∀ h : ℝ, h ≠ 0 → MeasurableSet (W h) := by
    intro h hh
    exact (hU_meas h hh).inter isClosed_Icc.measurableSet
  have hG_change : ∀ h : ℝ, 0 < h → h < δ2 →
      (∫ y in A, G h y * g y ∂volume)
        = h * ∫ u in W h, Q h u ∂volume := by
    intro h hh0 hhδ
    have hWmeas : MeasurableSet (W h) := hW_meas h (ne_of_gt hh0)
    rw [← MeasureTheory.integral_indicator hA_meas]
    rw [h_affine_integral h hh0 (A.indicator (fun y => G h y * g y))]
    congr 1
    rw [← MeasureTheory.integral_indicator hWmeas]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    by_cases huS : x + h * u ∈ MeasureTheory.Measure.support ν
    · by_cases hu1 : |u| ≤ 1
      · have huW : u ∈ W h := ⟨huS, abs_le.mp hu1⟩
        have hxuI : x + h * u ∈ Set.Ioo (x - δ2) (x + δ2) := by
          have habs : |h * u| < δ2 := by
            rw [abs_mul, abs_of_pos hh0]
            have hle_hu : h * |u| ≤ h := by
              simpa using mul_le_mul_of_nonneg_left hu1 (le_of_lt hh0)
            exact lt_of_le_of_lt hle_hu hhδ
          have := abs_lt.mp habs
          constructor <;> linarith
        have hxuA : x + h * u ∈ A := ⟨huS, hxuI⟩
        have hdiv_mul : h * u / h = u := by field_simp [ne_of_gt hh0]
        have hGx : G h (x + h * u) =
            ((u ^ (j : ℕ) *
              (F0 (x + h * u) -
                Finset.sum (Finset.range (p + 1)) (fun l : ℕ =>
                  u ^ l * (h ^ l * D l / (Nat.factorial l : ℝ))))) *
              K u) := by
          simp [G, F0, D, hdiv_mul]
        rw [Set.indicator_of_mem hxuA, Set.indicator_of_mem huW]
        change G h (x + h * u) * g (x + h * u) = Q h u
        rw [hGx]
      · have hu_out : u ∉ Set.Icc (-1 : ℝ) 1 := by
          have hgt : 1 < |u| := lt_of_not_ge hu1
          intro huI
          have hle : |u| ≤ 1 := abs_le.mpr huI
          linarith
        have huW : u ∉ W h := fun hmem => hu_out hmem.2
        have hQzero : Q h u = 0 := by simp [Q, hK_zero u hu_out]
        have hLzero : A.indicator (fun y => G h y * g y) (x + h * u) = 0 := by
          by_cases hxuA : x + h * u ∈ A
          · rw [Set.indicator_of_mem hxuA]
            have hdiv_mul : h * u / h = u := by field_simp [ne_of_gt hh0]
            have hGzero : G h (x + h * u) = 0 := by
              simp [G, hdiv_mul, hK_zero u hu_out]
            rw [hGzero, zero_mul]
          · rw [Set.indicator_of_notMem hxuA]
        rw [Set.indicator_of_notMem huW, hLzero]
    · have huW : u ∉ W h := fun hmem => huS hmem.1
      have hnotA : x + h * u ∉ A := fun hxA => huS hxA.1
      rw [Set.indicator_of_notMem hnotA, Set.indicator_of_notMem huW]
  have hWfin : ∀ h : ℝ, (volume : Measure ℝ) (W h) < ⊤ := by
    intro h
    exact lt_of_le_of_lt (MeasureTheory.measure_mono (fun u hu => hu.2))
      isCompact_Icc.measure_lt_top
  have hW_real_le_two : ∀ h : ℝ, (volume : Measure ℝ).real (W h) ≤ 2 := by
    intro h
    have hsub : W h ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu => hu.2
    have hfin : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc]
      simp
    have hle := MeasureTheory.measureReal_mono hsub hfin
    have hle' : (volume : Measure ℝ).real (W h) ≤ (1 : ℝ) + 1 := by
      simpa [Real.volume_Icc] using hle
    norm_num at hle'
    exact hle'
  have hIntOn : ∀ (s : Set ℝ) (f : ℝ → ℝ) (Bnd : ℝ),
      MeasurableSet s → (volume : Measure ℝ) s < ⊤ →
      ContinuousOn f s → (∀ u ∈ s, |f u| ≤ Bnd) →
      IntegrableOn f s volume := by
    intro s f Bnd hs hfin hcont hbd
    refine MeasureTheory.IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable hs) Bnd ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with u hu
    simpa [Real.norm_eq_abs] using hbd u hu
  have hKint_W : ∀ h : ℝ, h ≠ 0 →
      (∫ u in scaledSupport ν x h, u ^ (p + 1 + (j : ℕ)) * K u ∂volume)
        = ∫ u in W h, u ^ (p + 1 + (j : ℕ)) * K u ∂volume := by
    intro h hh
    have hUmeas := hU_meas h hh
    have hWmeas := hW_meas h hh
    rw [← MeasureTheory.integral_indicator hUmeas,
      ← MeasureTheory.integral_indicator hWmeas]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    by_cases huU : u ∈ scaledSupport ν x h
    · by_cases huI : u ∈ Set.Icc (-1 : ℝ) 1
      · have huW : u ∈ W h := ⟨huU, huI⟩
        rw [Set.indicator_of_mem huU, Set.indicator_of_mem huW]
      · have huW : u ∉ W h := fun hm => huI hm.2
        rw [Set.indicator_of_mem huU, Set.indicator_of_notMem huW]
        simp [hK_zero u huI]
    · have huW : u ∉ W h := fun hm => huU hm.1
      rw [Set.indicator_of_notMem huU, Set.indicator_of_notMem huW]
  let f : ℝ := densityAt ν x
  let M0 : ℝ := |M| + 1
  let B0 : ℝ := |f| + 1
  have hM0_pos : 0 < M0 := by
    have := abs_nonneg M
    dsimp [M0]
    linarith
  have hB0_pos : 0 < B0 := by
    have := abs_nonneg f
    dsimp [B0]
    linarith
  have hK_bound0 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |K u| ≤ M0 := by
    intro u hu
    have hle : M ≤ |M| := le_abs_self M
    have := hM u hu
    simp only [M0]
    linarith
  have hg_close : ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ A, |y - x| < r → |g y - densityAt ν x| < e := by
    intro e he
    have hcw : ContinuousWithinAt g A x := hg_cont x hxC
    have h := (Metric.continuousWithinAt_iff.mp hcw) e he
    obtain ⟨r, hrpos, hr⟩ := h
    refine ⟨r, hrpos, ?_⟩
    intro y hyA hyx
    have hdist := hr hyA (by simpa [Real.dist_eq] using hyx)
    simpa [Real.dist_eq, hg_x_density] using hdist
  let φ : ℝ → ℝ := fun u : ℝ => u ^ (p + 1 + (j : ℕ)) * K u
  have hK_cont_W : ∀ h : ℝ, ContinuousOn K (W h) := by
    intro h
    exact hK_cont.mono (fun u hu => hu.2)
  have hφ_cont_W : ∀ h : ℝ, ContinuousOn φ (W h) := by
    intro h
    exact (continuous_id.pow (p + 1 + (j : ℕ))).continuousOn.mul (hK_cont_W h)
  have hφ_bound : ∀ h u : ℝ, u ∈ W h → |φ u| ≤ M0 := by
    intro h u huW
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := huW.2
    have hu_abs_le : |u| ≤ 1 := abs_le.mpr huIcc
    have hpow_le : |u ^ (p + 1 + (j : ℕ))| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg u) hu_abs_le
    have hKle : |K u| ≤ M0 := hK_bound0 u huIcc
    calc
      |φ u| = |u ^ (p + 1 + (j : ℕ))| * |K u| := by
        simp [φ, abs_mul]
      _ ≤ 1 * M0 := mul_le_mul hpow_le hKle (abs_nonneg _) zero_le_one
      _ = M0 := one_mul M0
  have hφ_int : ∀ h : ℝ, h ≠ 0 → IntegrableOn φ (W h) volume := by
    intro h hh
    exact hIntOn (W h) φ M0 (hW_meas h hh) (hWfin h) (hφ_cont_W h)
      (fun u hu => hφ_bound h u hu)
  let Tay : ℝ → ℝ → ℝ := fun h u =>
    Finset.sum (Finset.range (p + 1)) (fun l : ℕ =>
      u ^ l * (h ^ l * D l / (Nat.factorial l : ℝ)))
  let R : ℝ → ℝ → ℝ := fun h u =>
    F0 (x + h * u) - Tay h u - h ^ (p + 1) * u ^ (p + 1) * Acoef
  let B : ℝ → ℝ → ℝ := fun h u =>
    Acoef * (φ u * (g (x + h * u) - f)) +
      (1 / h ^ (p + 1)) * (u ^ (j : ℕ) * R h u * K u * g (x + h * u))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Sconst : ℝ := |Acoef| * M0 + M0 * B0
  let Kconst : ℝ := Sconst + 1
  have hSconst_nonneg : 0 ≤ Sconst := by
    dsimp [Sconst]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt hM0_pos))
      (mul_nonneg (le_of_lt hM0_pos) (le_of_lt hB0_pos))
  have hKconst_pos : 0 < Kconst := by
    dsimp [Kconst]
    linarith
  let e0 : ℝ := min 1 (ε / (2 * Kconst))
  have h2Kpos : 0 < 2 * Kconst := by linarith
  have he0_pos : 0 < e0 := lt_min zero_lt_one (div_pos hε h2Kpos)
  have he0_le_one : e0 ≤ 1 := min_le_left _ _
  have he0_le_div : e0 ≤ ε / (2 * Kconst) := min_le_right _ _
  have hbound_e0 : 2 * Sconst * e0 < ε := by
    have hS_lt : Sconst < Kconst := by dsimp [Kconst]; linarith
    have hle : (2 * Kconst) * e0 ≤ ε := by
      calc
        (2 * Kconst) * e0 ≤ (2 * Kconst) * (ε / (2 * Kconst)) := by
          exact mul_le_mul_of_nonneg_left he0_le_div (le_of_lt h2Kpos)
        _ = ε := by field_simp [ne_of_gt hKconst_pos]
    have hlt : 2 * Sconst * e0 < 2 * Kconst * e0 := by
      have hpos2 : 0 < 2 * e0 := by positivity
      have := mul_lt_mul_of_pos_left hS_lt hpos2
      nlinarith
    linarith
  obtain ⟨r1, hr1pos, hr1⟩ := hg_close 1 zero_lt_one
  obtain ⟨re, hrepos, hre⟩ := hg_close e0 he0_pos
  obtain ⟨η, hηpos, hηδ, hηbound⟩ := hTaylor e0 he0_pos
  let r : ℝ := min 1 (min δ2 (min r1 (min re η)))
  have hrpos : 0 < r :=
    lt_min zero_lt_one (lt_min hδ2pos (lt_min hr1pos (lt_min hrepos hηpos)))
  have hev : ∀ᶠ h : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h ∧ h < r := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hrpos] with h hlt hpos
    exact ⟨hpos, hlt⟩
  filter_upwards [hev] with h hh
  obtain ⟨hh0, hhr⟩ := hh
  have hh1 : h < 1 := lt_of_lt_of_le hhr (min_le_left _ _)
  have hhr1 : h < min δ2 (min r1 (min re η)) :=
    lt_of_lt_of_le hhr (min_le_right _ _)
  have hhδ2 : h < δ2 := lt_of_lt_of_le hhr1 (min_le_left _ _)
  have hhr2 : h < min r1 (min re η) :=
    lt_of_lt_of_le hhr1 (min_le_right _ _)
  have hhr1' : h < r1 := lt_of_lt_of_le hhr2 (min_le_left _ _)
  have hhr3 : h < min re η := lt_of_lt_of_le hhr2 (min_le_right _ _)
  have hhre : h < re := lt_of_lt_of_le hhr3 (min_le_left _ _)
  have hhη : h < η := lt_of_lt_of_le hhr3 (min_le_right _ _)
  have hAll : ∀ u ∈ W h,
      (x + h * u ∈ A) ∧ |g (x + h * u)| ≤ B0 ∧ |g (x + h * u) - f| < e0 ∧
        |R h u| ≤ e0 * h ^ (p + 1) ∧
        |F0 (x + h * u) - Tay h u| ≤ |Acoef| + 1 := by
    intro u hu
    have huS : x + h * u ∈ MeasureTheory.Measure.support ν := hu.1
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := hu.2
    have hu_abs_le : |u| ≤ 1 := abs_le.mpr huIcc
    have hyx_abs : |(x + h * u) - x| = |h * u| := by
      congr 1
      ring
    have hhu_abs_le : |h * u| ≤ h := by
      rw [abs_mul, abs_of_pos hh0]
      simpa using mul_le_mul_of_nonneg_left hu_abs_le (le_of_lt hh0)
    have hyI : x + h * u ∈ Set.Ioo (x - δ2) (x + δ2) := by
      have hlt : |h * u| < δ2 := lt_of_le_of_lt hhu_abs_le hhδ2
      have habs := abs_lt.mp hlt
      constructor <;> linarith
    have hyA : x + h * u ∈ A := ⟨huS, hyI⟩
    have hdist_re : |(x + h * u) - x| < re := by
      rw [hyx_abs]
      exact lt_of_le_of_lt hhu_abs_le hhre
    have hdist_r1 : |(x + h * u) - x| < r1 := by
      rw [hyx_abs]
      exact lt_of_le_of_lt hhu_abs_le hhr1'
    have hg_e : |g (x + h * u) - f| < e0 := hre (x + h * u) hyA hdist_re
    have hg_1 : |g (x + h * u) - f| < 1 := hr1 (x + h * u) hyA hdist_r1
    have hgy_bound : |g (x + h * u)| ≤ B0 := by
      have htri : |g (x + h * u)| ≤ |g (x + h * u) - f| + |f| := by
        calc
          |g (x + h * u)| = |(g (x + h * u) - f) + f| := by
            congr 1
            ring
          _ ≤ |g (x + h * u) - f| + |f| := abs_add_le _ _
      calc
        |g (x + h * u)| ≤ |g (x + h * u) - f| + |f| := htri
        _ ≤ 1 + |f| := by linarith
        _ = B0 := by dsimp [B0]; ring
    have hTay := hηbound h hh0 hhη u huIcc.1 huIcc.2 huS
    have hSum_eq : Finset.sum (Finset.range (p + 1)) (fun l : ℕ =>
        (h * u) ^ l * D l / (Nat.factorial l : ℝ)) = Tay h u := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_pow]
      ring
    have hmain_eq : (h * u) ^ (p + 1) * cdfHigherDeriv ν p x /
        (Nat.factorial (p + 1) : ℝ) =
        h ^ (p + 1) * u ^ (p + 1) * Acoef := by
      rw [mul_pow]
      dsimp [Acoef]
      ring
    have hR_bound : |R h u| ≤ e0 * h ^ (p + 1) := by
      have hTay' : |F0 (x + h * u) - Tay h u -
          h ^ (p + 1) * u ^ (p + 1) * Acoef| ≤ e0 * h ^ (p + 1) := by
        simpa [F0, D, hSum_eq, hmain_eq] using hTay
      simpa [R] using hTay'
    have hpow_le_one : h ^ (p + 1) ≤ 1 :=
      pow_le_one₀ (le_of_lt hh0) (le_of_lt hh1)
    have hu_pow_le_one : |u| ^ (p + 1) ≤ 1 :=
      pow_le_one₀ (abs_nonneg u) hu_abs_le
    have hmain_abs : |h ^ (p + 1) * u ^ (p + 1) * Acoef| ≤ |Acoef| := by
      have hhpow_abs : |h ^ (p + 1)| = h ^ (p + 1) :=
        abs_of_pos (pow_pos hh0 (p + 1))
      have hupow_abs : |u ^ (p + 1)| = |u| ^ (p + 1) := abs_pow u (p + 1)
      rw [abs_mul, abs_mul, hhpow_abs, hupow_abs]
      have hul : 0 ≤ |u| ^ (p + 1) := pow_nonneg (abs_nonneg u) _
      have hprod1 : h ^ (p + 1) * |u| ^ (p + 1) ≤ 1 := by
        calc
          h ^ (p + 1) * |u| ^ (p + 1) ≤ 1 * 1 :=
            mul_le_mul hpow_le_one hu_pow_le_one hul zero_le_one
          _ = 1 := by ring
      calc
        h ^ (p + 1) * |u| ^ (p + 1) * |Acoef| ≤ 1 * |Acoef| :=
          mul_le_mul_of_nonneg_right hprod1 (abs_nonneg Acoef)
        _ = |Acoef| := one_mul _
    have hFdiff_bound : |F0 (x + h * u) - Tay h u| ≤ |Acoef| + 1 := by
      have hEq : F0 (x + h * u) - Tay h u =
          R h u + h ^ (p + 1) * u ^ (p + 1) * Acoef := by
        simp [R]
      rw [hEq]
      calc
        |R h u + h ^ (p + 1) * u ^ (p + 1) * Acoef| ≤
            |R h u| + |h ^ (p + 1) * u ^ (p + 1) * Acoef| := abs_add_le _ _
        _ ≤ e0 * h ^ (p + 1) + |Acoef| := add_le_add hR_bound hmain_abs
        _ ≤ 1 * 1 + |Acoef| := by
          have hprod_le : e0 * h ^ (p + 1) ≤ 1 * 1 :=
            mul_le_mul he0_le_one hpow_le_one
              (pow_nonneg (le_of_lt hh0) (p + 1)) zero_le_one
          linarith
        _ = |Acoef| + 1 := by ring
    refine And.intro hyA ?_
    refine And.intro hgy_bound ?_
    refine And.intro hg_e ?_
    refine And.intro hR_bound ?_
    exact hFdiff_bound
  have hnz : h ≠ 0 := ne_of_gt hh0
  have hpowpos : 0 < h ^ (p + 1) := pow_pos hh0 (p + 1)
  have hpowne : h ^ (p + 1) ≠ 0 := ne_of_gt hpowpos
  have hmapsWA : Set.MapsTo (fun u : ℝ => x + h * u) (W h) A :=
    fun u hu => (hAll u hu).1
  have hgcomp_cont : ContinuousOn (fun u : ℝ => g (x + h * u)) (W h) := by
    have hmap : ContinuousOn (fun u : ℝ => x + h * u) (W h) := by fun_prop
    simpa [Function.comp_def] using hg_cont.comp hmap hmapsWA
  have hF0_cont : Continuous F0 := hF_cont
  have hFcomp_cont : ContinuousOn (fun u : ℝ => F0 (x + h * u)) (W h) := by
    have hmap : Continuous (fun u : ℝ => x + h * u) := by fun_prop
    exact (hF0_cont.comp hmap).continuousOn
  have hTay_cont : Continuous (fun u : ℝ => Tay h u) := by
    dsimp [Tay]
    fun_prop
  have hpj_cont : ContinuousOn (fun u : ℝ => u ^ (j : ℕ)) (W h) :=
    (continuous_id.pow (j : ℕ)).continuousOn
  have hmainvar_cont : Continuous
      (fun u : ℝ => h ^ (p + 1) * u ^ (p + 1) * Acoef) := by
    fun_prop
  have hR_cont : ContinuousOn (fun u : ℝ => R h u) (W h) := by
    dsimp [R]
    exact (hFcomp_cont.sub hTay_cont.continuousOn).sub hmainvar_cont.continuousOn
  have hQ_cont : ContinuousOn (Q h) (W h) := by
    dsimp [Q, Tay]
    exact ((hpj_cont.mul (hFcomp_cont.sub hTay_cont.continuousOn)).mul
      (hK_cont_W h)).mul hgcomp_cont
  have hB_cont : ContinuousOn (B h) (W h) := by
    dsimp [B]
    have hB1 : ContinuousOn
        (fun u : ℝ => Acoef * (φ u * (g (x + h * u) - f))) (W h) :=
      continuousOn_const.mul
        ((hφ_cont_W h).mul (hgcomp_cont.sub continuousOn_const))
    have hB2 : ContinuousOn
        (fun u : ℝ => (1 / h ^ (p + 1)) *
          (u ^ (j : ℕ) * R h u * K u * g (x + h * u))) (W h) :=
      continuousOn_const.mul
        (((hpj_cont.mul hR_cont).mul (hK_cont_W h)).mul hgcomp_cont)
    exact hB1.add hB2
  let Qbd : ℝ := (|Acoef| + 1) * M0 * B0
  have hQbd_nonneg : 0 ≤ Qbd := by
    dsimp [Qbd]
    have hA1 : 0 ≤ |Acoef| + 1 := by linarith [abs_nonneg Acoef]
    exact mul_nonneg (mul_nonneg hA1 (le_of_lt hM0_pos)) (le_of_lt hB0_pos)
  have hQ_bound : ∀ u ∈ W h, |Q h u| ≤ Qbd := by
    intro u hu
    obtain ⟨_, hgy_bound, _, _, hFdiff_bound⟩ := hAll u hu
    have hu_abs_le : |u| ≤ 1 := abs_le.mpr hu.2
    have huj_abs : |u ^ (j : ℕ)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg u) hu_abs_le
    have hKle : |K u| ≤ M0 := hK_bound0 u hu.2
    have hQexpr : |Q h u| =
        |u ^ (j : ℕ)| * |F0 (x + h * u) - Tay h u| * |K u| *
          |g (x + h * u)| := by
      simp [Q, Tay, abs_mul]
    rw [hQexpr]
    have hstep1 : |u ^ (j : ℕ)| * |F0 (x + h * u) - Tay h u| ≤
        1 * (|Acoef| + 1) :=
      mul_le_mul huj_abs hFdiff_bound (abs_nonneg _) zero_le_one
    have hA1_nonneg : 0 ≤ 1 * (|Acoef| + 1) := by
      have hA1 : 0 ≤ |Acoef| + 1 := by linarith [abs_nonneg Acoef]
      positivity
    have hstep2 : |u ^ (j : ℕ)| * |F0 (x + h * u) - Tay h u| * |K u| ≤
        (1 * (|Acoef| + 1)) * M0 :=
      mul_le_mul hstep1 hKle (abs_nonneg _) hA1_nonneg
    have hA2_nonneg : 0 ≤ (1 * (|Acoef| + 1)) * M0 :=
      mul_nonneg hA1_nonneg (le_of_lt hM0_pos)
    have hstep3 : |u ^ (j : ℕ)| * |F0 (x + h * u) - Tay h u| * |K u| *
          |g (x + h * u)| ≤
        ((1 * (|Acoef| + 1)) * M0) * B0 :=
      mul_le_mul hstep2 hgy_bound (abs_nonneg _) hA2_nonneg
    simpa [Qbd] using hstep3
  have hQ_int : IntegrableOn (Q h) (W h) volume :=
    hIntOn (W h) (Q h) Qbd (hW_meas h hnz) (hWfin h) hQ_cont hQ_bound
  have hB_bound : ∀ u ∈ W h, |B h u| ≤ e0 * Sconst := by
    intro u hu
    obtain ⟨_, hgy_bound, hg_e, hR_bound, _⟩ := hAll u hu
    have hu_abs_le : |u| ≤ 1 := abs_le.mpr hu.2
    have huj_abs : |u ^ (j : ℕ)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg u) hu_abs_le
    have hφle : |φ u| ≤ M0 := hφ_bound h u hu
    have hKle : |K u| ≤ M0 := hK_bound0 u hu.2
    have hterm1 : |Acoef * (φ u * (g (x + h * u) - f))| ≤
        |Acoef| * M0 * e0 := by
      calc
        |Acoef * (φ u * (g (x + h * u) - f))| =
            |Acoef| * (|φ u| * |g (x + h * u) - f|) := by
          simp [abs_mul, mul_assoc]
        _ ≤ |Acoef| * (M0 * e0) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Acoef)
          exact mul_le_mul hφle (le_of_lt hg_e) (abs_nonneg _) (le_of_lt hM0_pos)
        _ = |Acoef| * M0 * e0 := by ring
    have hupperR : |u ^ (j : ℕ) * R h u * K u * g (x + h * u)| ≤
        1 * (e0 * h ^ (p + 1)) * M0 * B0 := by
      have hstep1 : |u ^ (j : ℕ)| * |R h u| ≤ 1 * (e0 * h ^ (p + 1)) :=
        mul_le_mul huj_abs hR_bound (abs_nonneg _) zero_le_one
      have hP_nonneg : 0 ≤ 1 * (e0 * h ^ (p + 1)) :=
        mul_nonneg zero_le_one (mul_nonneg (le_of_lt he0_pos) (le_of_lt hpowpos))
      have hstep2 : |u ^ (j : ℕ)| * |R h u| * |K u| ≤
          (1 * (e0 * h ^ (p + 1))) * M0 :=
        mul_le_mul hstep1 hKle (abs_nonneg _) hP_nonneg
      have hP2_nonneg : 0 ≤ (1 * (e0 * h ^ (p + 1))) * M0 :=
        mul_nonneg hP_nonneg (le_of_lt hM0_pos)
      have hstep3 : |u ^ (j : ℕ)| * |R h u| * |K u| * |g (x + h * u)| ≤
          ((1 * (e0 * h ^ (p + 1))) * M0) * B0 :=
        mul_le_mul hstep2 hgy_bound (abs_nonneg _) hP2_nonneg
      simpa [abs_mul, mul_assoc] using hstep3
    have hterm2 : |(1 / h ^ (p + 1)) *
        (u ^ (j : ℕ) * R h u * K u * g (x + h * u))| ≤ e0 * M0 * B0 := by
      calc
        |(1 / h ^ (p + 1)) *
            (u ^ (j : ℕ) * R h u * K u * g (x + h * u))| =
            |1 / h ^ (p + 1)| *
              |u ^ (j : ℕ) * R h u * K u * g (x + h * u)| := abs_mul _ _
        _ = (1 / h ^ (p + 1)) *
              |u ^ (j : ℕ) * R h u * K u * g (x + h * u)| := by
          rw [abs_of_pos (one_div_pos.mpr hpowpos)]
        _ ≤ (1 / h ^ (p + 1)) * (1 * (e0 * h ^ (p + 1)) * M0 * B0) := by
          exact mul_le_mul_of_nonneg_left hupperR (le_of_lt (one_div_pos.mpr hpowpos))
        _ = e0 * M0 * B0 := by
          field_simp [hpowne]
    have hsum_bound : |B h u| ≤ e0 * Sconst := by
      dsimp [B]
      calc
        |Acoef * (φ u * (g (x + h * u) - f)) +
            (1 / h ^ (p + 1)) *
              (u ^ (j : ℕ) * R h u * K u * g (x + h * u))| ≤
            |Acoef * (φ u * (g (x + h * u) - f))| +
              |(1 / h ^ (p + 1)) *
                (u ^ (j : ℕ) * R h u * K u * g (x + h * u))| := abs_add_le _ _
        _ ≤ |Acoef| * M0 * e0 + e0 * M0 * B0 := add_le_add hterm1 hterm2
        _ = e0 * Sconst := by
          dsimp [Sconst]
          ring
    exact hsum_bound
  have hB_int : IntegrableOn (B h) (W h) volume :=
    hIntOn (W h) (B h) (e0 * Sconst) (hW_meas h hnz) (hWfin h) hB_cont hB_bound
  let coef : ℝ := 1 / h ^ (p + 1)
  let dcoef : ℝ := f * Acoef
  have hcQ_int : IntegrableOn (fun u : ℝ => coef * Q h u) (W h) volume := by
    refine hIntOn (W h) (fun u : ℝ => coef * Q h u) (|coef| * Qbd)
      (hW_meas h hnz) (hWfin h) (continuousOn_const.mul hQ_cont) ?_
    intro u hu
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQ_bound u hu) (abs_nonneg coef)
  have hdφ_int : IntegrableOn (fun u : ℝ => dcoef * φ u) (W h) volume := by
    refine hIntOn (W h) (fun u : ℝ => dcoef * φ u) (|dcoef| * M0)
      (hW_meas h hnz) (hWfin h) (continuousOn_const.mul (hφ_cont_W h)) ?_
    intro u hu
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ_bound h u hu) (abs_nonneg dcoef)
  have hνG : (∫ y : ℝ, G h y ∂ν) = h * ∫ u in W h, Q h u ∂volume := by
    calc
      ∫ y : ℝ, G h y ∂ν = ∫ y in A, G h y ∂ν := hG_restrict h hh0 hhδ2
      _ = ∫ y in A, G h y * g y ∂volume := hG_density h hh0 hhδ2
      _ = h * ∫ u in W h, Q h u ∂volume := hG_change h hh0 hhδ2
  have hKintW :
      (∫ u in scaledSupport ν x h, u ^ (p + 1 + (j : ℕ)) * K u) =
        ∫ u in W h, φ u ∂volume := by
    simpa [φ] using hKint_W h hnz
  have hnormalized :
      ((∫ y : ℝ, G h y ∂ν) -
        h ^ (p + 2) * (f * Acoef *
          (∫ u in scaledSupport ν x h, u ^ (p + 1 + (j : ℕ)) * K u))) /
        h ^ (p + 2)
        = coef * (∫ u in W h, Q h u ∂volume) -
          dcoef * (∫ u in W h, φ u ∂volume) := by
    rw [hνG, hKintW]
    dsimp [coef, dcoef]
    have hp2eq : h ^ (p + 2) = h * h ^ (p + 1) := by
      rw [show p + 2 = 1 + (p + 1) by omega, pow_add, pow_one]
    rw [hp2eq]
    field_simp [hnz, hpowne] <;> ring
  have hpoint : ∀ u : ℝ, coef * Q h u - dcoef * φ u = B h u := by
    intro u
    dsimp [coef, dcoef, Q, B, R, φ, Tay]
    rw [show p + 1 + (j : ℕ) = (j : ℕ) + (p + 1) by omega, pow_add]
    field_simp [hpowne] <;> ring
  have hsplit :
      coef * (∫ u in W h, Q h u ∂volume) -
        dcoef * (∫ u in W h, φ u ∂volume) =
          ∫ u in W h, B h u ∂volume := by
    calc
      coef * (∫ u in W h, Q h u ∂volume) -
          dcoef * (∫ u in W h, φ u ∂volume)
          = (∫ u in W h, coef * Q h u ∂volume) -
              (∫ u in W h, dcoef * φ u ∂volume) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = ∫ u in W h, (coef * Q h u - dcoef * φ u) ∂volume := by
        rw [MeasureTheory.integral_sub hcQ_int hdφ_int]
      _ = ∫ u in W h, B h u ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        exact hpoint u
  have hquot_eq :
      ((∫ y : ℝ, G h y ∂ν) -
        h ^ (p + 2) * (f * Acoef *
          (∫ u in scaledSupport ν x h, u ^ (p + 1 + (j : ℕ)) * K u))) /
        h ^ (p + 2) = ∫ u in W h, B h u ∂volume :=
    hnormalized.trans hsplit
  have hBabs_int : IntegrableOn (fun u : ℝ => |B h u|) (W h) volume := by
    refine hIntOn (W h) (fun u : ℝ => |B h u|) (e0 * Sconst)
      (hW_meas h hnz) (hWfin h) hB_cont.abs ?_
    intro u hu
    simpa [abs_of_nonneg (abs_nonneg (B h u))] using hB_bound u hu
  have he0S_nonneg : 0 ≤ e0 * Sconst :=
    mul_nonneg (le_of_lt he0_pos) hSconst_nonneg
  have hCst_int : IntegrableOn (fun _ : ℝ => e0 * Sconst) (W h) volume := by
    refine hIntOn (W h) (fun _ : ℝ => e0 * Sconst) (e0 * Sconst)
      (hW_meas h hnz) (hWfin h) continuousOn_const ?_
    intro u hu
    rw [abs_of_nonneg he0S_nonneg]
  have hint_bound :
      |∫ u in W h, B h u ∂volume| ≤ 2 * (e0 * Sconst) := by
    calc
      |∫ u in W h, B h u ∂volume| ≤
          ∫ u in W h, |B h u| ∂volume :=
        MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ u in W h, e0 * Sconst ∂volume := by
        apply MeasureTheory.integral_mono_ae
        · exact hBabs_int
        · exact hCst_int
        · filter_upwards [MeasureTheory.ae_restrict_mem (hW_meas h hnz)] with u hu
          exact hB_bound u hu
      _ = (volume : Measure ℝ).real (W h) • (e0 * Sconst) :=
        MeasureTheory.setIntegral_const _
      _ ≤ 2 * (e0 * Sconst) := by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hW_real_le_two h) he0S_nonneg
  have h2e0S_lt : 2 * (e0 * Sconst) < ε := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbound_e0
  change dist
    (((∫ y : ℝ, G h y ∂ν) -
      h ^ (p + 2) * (f * Acoef *
        (∫ u in scaledSupport ν x h,
          u ^ (p + 1 + (j : ℕ)) * K u))) / h ^ (p + 2)) 0 < ε
  rw [hquot_eq, Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hint_bound h2e0S_lt
  /- @proof-region region.target-node.session.78ce5a43a581aae4 end -/

end Statlib.Imported

