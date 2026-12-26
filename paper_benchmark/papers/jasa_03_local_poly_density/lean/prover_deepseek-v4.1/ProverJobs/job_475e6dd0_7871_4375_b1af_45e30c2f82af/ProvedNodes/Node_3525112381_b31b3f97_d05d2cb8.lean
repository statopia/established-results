import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1764754801_8956dbcd_e513db06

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
theorem scaled_second_moment_asymptotic_expansion_b31b3f97 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (G : ℕ → ℝ → ℝ)
    (hG_meas : ∀ n : ℕ, Measurable (G n))
    (hG_bound : ∃ M : ℝ, ∀ (n : ℕ) (u : ℝ), |G n u| ≤ M)
    (hG_support : ∀ (n : ℕ) (u : ℝ), 1 < |u| → G n u = 0)
    (hG_zero_mean : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ) = 0),
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, N ≤ n →
        |(h n) ^ 2 *
            ∫ u in scaledSupport ν x (h n),
              (∫ v in scaledSupport ν x (h n),
                G n u * G n v *
                  (Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
                    Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
                    Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v)) *
                  densityAt ν (x + h n * u) *
                  densityAt ν (x + h n * v) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) -
          (h n) ^ 3 * (densityAt ν x) ^ 3 *
            ∫ u in scaledSupport ν x (h n),
              (∫ v in scaledSupport ν x (h n),
                min u v * G n u * G n v ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)|
          ≤ C * (h n) ^ 4 := by
  /- @proof-region region.target-node.session.32cdf78b3ab7a6b9 begin -/
  intro ν hprob p hp x hx_support h_support_smooth hF_cont hf_pos h hh_pos hh_zero
    G hG_meas hG_bound hG_support hG_zero_mean
  obtain ⟨n0, hn0⟩ := hG_zero_mean
  obtain ⟨M, hM⟩ := hG_bound
  obtain ⟨δ0, hδ0pos, hOrd0, hContDiffOn0⟩ := h_support_smooth
  obtain ⟨δ', hδ'pos, C0, hC0nonneg, hdens, htaylor⟩ :=
    local_support_density_and_taylor_8956dbcd ν p hp x hx_support
      ⟨δ0, hδ0pos, hOrd0, hContDiffOn0⟩ hF_cont hf_pos
  have hev : ∀ᶠ n in Filter.atTop, h n < min δ0 (min δ' 1) := by
    exact hh_zero.eventually (Iio_mem_nhds (lt_min hδ0pos (lt_min hδ'pos zero_lt_one)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N1, hN1⟩ := hev
  let N : ℕ := max n0 N1
  have hh_lt : ∀ n : ℕ, N ≤ n → h n < min δ0 (min δ' 1) := by
    intro n hn
    exact hN1 n (le_trans (le_max_right n0 N1) hn)
  have hhn0 : ∀ n : ℕ, N ≤ n → n0 ≤ n := by
    intro n hn
    exact le_trans (le_max_left n0 N1) hn
  have hh_le_one : ∀ n : ℕ, N ≤ n → h n ≤ 1 := by
    intro n hn
    exact le_of_lt (lt_of_lt_of_le (hh_lt n hn)
      (le_trans (min_le_right δ0 (min δ' 1)) (min_le_right δ' 1)))
  have hh_lt_delta : ∀ n : ℕ, N ≤ n → h n < δ' := by
    intro n hn
    exact lt_of_lt_of_le (hh_lt n hn)
      (le_trans (min_le_right δ0 (min δ' 1)) (min_le_left δ' 1))
  have hh_lt_delta0 : ∀ n : ℕ, N ≤ n → h n < δ0 := by
    intro n hn
    exact lt_of_lt_of_le (hh_lt n hn) (min_le_left δ0 (min δ' 1))
  let Q : ℕ → Set ℝ := fun n => scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1
  have hIcc_finite : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hQ_finite : ∀ n : ℕ, (volume : Measure ℝ) (Q n) < ⊤ := by
    intro n
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hIcc_finite
  have hQ_meas : ∀ n : ℕ, MeasurableSet (Q n) := by
    intro n
    have hcont : Continuous (fun u : ℝ => x + h n * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact MeasurableSet.inter
      ((Measure.isClosed_support (μ := ν)).measurableSet.preimage hcont.measurable)
      measurableSet_Icc
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let K : Set ℝ := S ∩ Set.Ioo (x - δ0) (x + δ0)
  have hQ_mem_K : ∀ n : ℕ, N ≤ n → ∀ u : ℝ, u ∈ Q n → x + h n * u ∈ K := by
    intro n hn u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu.2
    have hprod_abs : |h n * u| < δ0 := by
      have h1 : |h n * u| = h n * |u| := by
        rw [abs_mul, abs_of_pos (hh_pos n)]
      have h2 : h n * |u| ≤ h n := mul_le_of_le_one_right (le_of_lt (hh_pos n)) hu_abs
      exact lt_of_le_of_lt (le_trans (le_of_eq h1) h2) (hh_lt_delta0 n hn)
    have hmem : x + h n * u ∈ Set.Ioo (x - δ0) (x + δ0) := by
      have habs := abs_lt.mp hprod_abs
      exact ⟨by linarith, by linarith⟩
    exact ⟨hu.1, hmem⟩
  have hK_interior_nhds : ∀ y : ℝ, y ∈ K →
      (∃ z1 : ℝ, z1 ∈ K ∧ z1 < y) → (∃ z2 : ℝ, z2 ∈ K ∧ y < z2) →
      S ∈ nhds y := by
    intro y hy hz1 hz2
    obtain ⟨z1, hz1K, hz1y⟩ := hz1
    obtain ⟨z2, hz2K, hyz2⟩ := hz2
    have hIcc_subset : Set.Icc z1 z2 ⊆ K := hOrd0.out hz1K hz2K
    let ε : ℝ := min (y - z1) (z2 - y)
    have hεpos : 0 < ε := lt_min (sub_pos.mpr hz1y) (sub_pos.mpr hyz2)
    have hball : Set.Ioo (y - ε) (y + ε) ⊆ S := by
      intro w hw
      have hw1 : z1 < w := by
        have hε1 : ε ≤ y - z1 := min_le_left _ _
        linarith [hw.1]
      have hw2 : w < z2 := by
        have hε2 : ε ≤ z2 - y := min_le_right _ _
        linarith [hw.2]
      have hwK : w ∈ K := hIcc_subset ⟨le_of_lt hw1, le_of_lt hw2⟩
      exact hwK.1
    have hy_mem : y ∈ Set.Ioo (y - ε) (y + ε) := ⟨by linarith, by linarith⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy_mem) hball
  have hd_eq_deriv_ae : ∀ n : ℕ, N ≤ n →
      (fun u : ℝ => densityAt ν (x + h n * u)) =ᵐ[volume.restrict (Q n)]
        (fun u : ℝ => deriv F (x + h n * u)) := by
    intro n hn
    change ∀ᵐ u ∂(volume.restrict (Q n)),
      densityAt ν (x + h n * u) = deriv F (x + h n * u)
    rw [ae_restrict_iff' (hQ_meas n)]
    let Bmin : Set ℝ := {u | u ∈ Q n ∧ ∀ z ∈ K, x + h n * u ≤ z}
    let Bmax : Set ℝ := {u | u ∈ Q n ∧ ∀ z ∈ K, z ≤ x + h n * u}
    have hBmin_sub : Bmin.Subsingleton := by
      intro u1 hu1 u2 hu2
      have hmem1 : x + h n * u1 ∈ K := hQ_mem_K n hn u1 hu1.1
      have hmem2 : x + h n * u2 ∈ K := hQ_mem_K n hn u2 hu2.1
      have h1 : x + h n * u1 ≤ x + h n * u2 := hu1.2 _ hmem2
      have h2 : x + h n * u2 ≤ x + h n * u1 := hu2.2 _ hmem1
      have heq : x + h n * u1 = x + h n * u2 := le_antisymm h1 h2
      have hHu : h n * u1 = h n * u2 := by linarith
      exact mul_left_cancel₀ (ne_of_gt (hh_pos n)) hHu
    have hBmax_sub : Bmax.Subsingleton := by
      intro u1 hu1 u2 hu2
      have hmem1 : x + h n * u1 ∈ K := hQ_mem_K n hn u1 hu1.1
      have hmem2 : x + h n * u2 ∈ K := hQ_mem_K n hn u2 hu2.1
      have h1 : x + h n * u2 ≤ x + h n * u1 := hu1.2 _ hmem2
      have h2 : x + h n * u1 ≤ x + h n * u2 := hu2.2 _ hmem1
      have heq : x + h n * u1 = x + h n * u2 := le_antisymm h2 h1
      have hHu : h n * u1 = h n * u2 := by linarith
      exact mul_left_cancel₀ (ne_of_gt (hh_pos n)) hHu
    have hBmin_zero : (volume : Measure ℝ) Bmin = 0 := hBmin_sub.measure_zero volume
    have hBmax_zero : (volume : Measure ℝ) Bmax = 0 := hBmax_sub.measure_zero volume
    have hUnion_zero : (volume : Measure ℝ) (Bmin ∪ Bmax) = 0 := by
      apply le_antisymm ?_ (zero_le _)
      calc
        (volume : Measure ℝ) (Bmin ∪ Bmax) ≤ volume Bmin + volume Bmax :=
          measure_union_le _ _
        _ = 0 := by rw [hBmin_zero, hBmax_zero, add_zero]
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null ?_ hUnion_zero
    intro u hu
    have huQ : u ∈ Q n := by
      by_contra hq
      exact hu (fun hq' => (hq hq').elim)
    have hneq : densityAt ν (x + h n * u) ≠ deriv F (x + h n * u) := by
      intro heq
      exact hu (fun _ => heq)
    have hmemK : x + h n * u ∈ K := hQ_mem_K n hn u huQ
    have hnotboth : ¬ ((∃ z1 : ℝ, z1 ∈ K ∧ z1 < x + h n * u) ∧
        (∃ z2 : ℝ, z2 ∈ K ∧ x + h n * u < z2)) := by
      rintro ⟨hz1, hz2⟩
      have hnhds : S ∈ nhds (x + h n * u) := hK_interior_nhds _ hmemK hz1 hz2
      have hdensity : densityAt ν (x + h n * u) = deriv F (x + h n * u) := by
        rw [densityAt, iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
      exact hneq hdensity
    have hmin_or_max : (∀ z ∈ K, x + h n * u ≤ z) ∨
        (∀ z ∈ K, z ≤ x + h n * u) := by
      by_contra h
      push_neg at h
      obtain ⟨hnotmin, hnotmax⟩ := h
      obtain ⟨z1, hz1K, hz1⟩ := hnotmin
      obtain ⟨z2, hz2K, hz2⟩ := hnotmax
      exact hnotboth ⟨⟨z1, hz1K, hz1⟩, ⟨z2, hz2K, hz2⟩⟩
    rcases hmin_or_max with hmin | hmax
    · exact Or.inl ⟨huQ, hmin⟩
    · exact Or.inr ⟨huQ, hmax⟩
  have hd_ae_meas : ∀ n : ℕ, N ≤ n →
      AEStronglyMeasurable (fun u : ℝ => densityAt ν (x + h n * u))
        (volume.restrict (Q n)) := by
    intro n hn
    have hcont_aff : Continuous (fun u : ℝ => x + h n * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hmeas : Measurable (fun u : ℝ => deriv F (x + h n * u)) :=
      (measurable_deriv F).comp hcont_aff.measurable
    exact hmeas.aestronglyMeasurable.congr (hd_eq_deriv_ae n hn).symm

  have hU_meas : ∀ n : ℕ, MeasurableSet (scaledSupport ν x (h n)) := by
    intro n
    have hcont : Continuous (fun u : ℝ => x + h n * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (Measure.isClosed_support (μ := ν)).measurableSet.preimage hcont.measurable
  have restrict_double : ∀ (n : ℕ) (Kfn : ℝ → ℝ → ℝ),
      (∀ u v : ℝ, v ∉ Set.Icc (-1 : ℝ) 1 → Kfn u v = 0) →
      (∀ u v : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → Kfn u v = 0) →
      ∫ u in scaledSupport ν x (h n), (∫ v in scaledSupport ν x (h n), Kfn u v) =
        ∫ u in Q n, (∫ v in Q n, Kfn u v) := by
    intro n Kfn hv0 hu0
    have hinner : ∀ u : ℝ,
        ∫ v in scaledSupport ν x (h n), Kfn u v =
          ∫ v in Q n, Kfn u v := by
      intro u
      have h1 : ∫ v in scaledSupport ν x (h n), Kfn u v =
          ∫ v in scaledSupport ν x (h n),
            Set.indicator (Set.Icc (-1 : ℝ) 1) (fun v => Kfn u v) v := by
        apply setIntegral_congr_fun (hU_meas n)
        intro v hvU
        by_cases hvI : v ∈ Set.Icc (-1 : ℝ) 1
        · simp [Set.indicator, hvI]
        · have hz := hv0 u v hvI
          simp [Set.indicator, hvI, hz]
      rw [h1, setIntegral_indicator measurableSet_Icc]
    calc
      ∫ u in scaledSupport ν x (h n), (∫ v in scaledSupport ν x (h n), Kfn u v)
          = ∫ u in scaledSupport ν x (h n), (∫ v in Q n, Kfn u v) := by
            apply setIntegral_congr_fun (hU_meas n)
            intro u hu
            exact hinner u
      _ = ∫ u in scaledSupport ν x (h n),
            Set.indicator (Set.Icc (-1 : ℝ) 1)
              (fun u => ∫ v in Q n, Kfn u v) u := by
            apply setIntegral_congr_fun (hU_meas n)
            intro u hu
            by_cases huI : u ∈ Set.Icc (-1 : ℝ) 1
            · simp [Set.indicator, huI]
            · have hzero_fun : (fun v : ℝ => Kfn u v) = fun _ => (0 : ℝ) := by
                funext v
                exact hu0 u v huI
              have hz : (∫ v in Q n, Kfn u v) = 0 := by
                rw [hzero_fun]
                simp
              simp [Set.indicator, huI, hz]
      _ = ∫ u in Q n, (∫ v in Q n, Kfn u v) := by
            rw [setIntegral_indicator measurableSet_Icc]
  have hG_int_Q : ∀ n : ℕ, N ≤ n → ∫ u in Q n, G n u = 0 := by
    intro n hn
    have h1 : ∫ u in scaledSupport ν x (h n), G n u =
        ∫ u in scaledSupport ν x (h n),
          Set.indicator (Set.Icc (-1 : ℝ) 1) (G n) u := by
      apply setIntegral_congr_fun (hU_meas n)
      intro u huU
      by_cases huI : u ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.indicator, huI]
      · have hu_abs : ¬ |u| ≤ 1 := by
          intro hle
          exact huI (abs_le.mp hle)
        have hgt : 1 < |u| := lt_of_not_ge hu_abs
        have hz := hG_support n u hgt
        simp [Set.indicator, huI, hz]
    have h2 : ∫ u in Q n, G n u =
        ∫ u in scaledSupport ν x (h n),
          Set.indicator (Set.Icc (-1 : ℝ) 1) (G n) u := by
      simpa [Q] using (setIntegral_indicator (μ := volume)
        (s := scaledSupport ν x (h n)) (t := Set.Icc (-1 : ℝ) 1)
        (f := G n) measurableSet_Icc).symm
    calc
      ∫ u in Q n, G n u =
          ∫ u in scaledSupport ν x (h n),
            Set.indicator (Set.Icc (-1 : ℝ) 1) (G n) u := h2
      _ = ∫ u in scaledSupport ν x (h n), G n u := h1.symm
      _ = 0 := hn0 n (hhn0 n hn)
  have intOn_Q : ∀ (n : ℕ) {φ : ℝ → ℝ}, AEStronglyMeasurable φ (volume.restrict (Q n)) →
      (∃ C : ℝ, ∀ u : ℝ, u ∈ Q n → |φ u| ≤ C) → IntegrableOn φ (Q n) volume := by
    intro n φ hφ hbd
    obtain ⟨C, hC⟩ := hbd
    refine IntegrableOn.of_bound (hQ_finite n) hφ C ?_
    rw [ae_restrict_iff' (hQ_meas n)]
    exact Filter.Eventually.of_forall (fun u hu => hC u hu)
  have intOn_Q_ae : ∀ (n : ℕ) {φ : ℝ → ℝ},
      AEStronglyMeasurable φ (volume.restrict (Q n)) →
      (∃ C : ℝ, ∀ᵐ u ∂(volume.restrict (Q n)), |φ u| ≤ C) →
      IntegrableOn φ (Q n) volume := by
    intro n φ hφ hbd
    obtain ⟨C, hC⟩ := hbd
    refine IntegrableOn.of_bound (hQ_finite n) hφ C ?_
    simpa [Real.norm_eq_abs] using hC
  have hMnonneg : 0 ≤ M := le_trans (abs_nonneg (G 0 0)) (hM 0 0)
  let aConst : ℝ := F x
  let fConst : ℝ := densityAt ν x
  let Bd : ℝ := |fConst| + C0
  let CE : ℝ := 2 * |fConst| * C0 + C0 ^ 2
  let BD : ℝ := Bd ^ 2
  let CR : ℝ := C0 + 2 * |aConst| * C0 + fConst ^ 2 + 2 * |fConst| * C0 + C0 ^ 2
  let Aabs : ℝ := |aConst| * (1 + |aConst|)
  let Cbound : ℝ := 4 * Aabs * M ^ 2 * C0 ^ 2 +
    8 * |fConst| * |aConst| * M ^ 2 * Bd * C0 +
    4 * (CR * BD + |fConst| * CE) * M ^ 2
  have hCbound_nonneg : 0 ≤ Cbound := by
    dsimp [Cbound, Aabs, CR, BD, Bd, CE]
    positivity
  have htaylor_uniform : ∀ n : ℕ, N ≤ n → ∀ u : ℝ, u ∈ Q n →
      |Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) -
          Statlib.StatFoundation.Convergence.populationCDF ν x -
          h n * densityAt ν x * u| ≤ C0 * (h n) ^ 2 ∧
      |densityAt ν (x + h n * u) - densityAt ν x| ≤ C0 * h n := by
    intro n hn u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu.2
    have huS : x + h n * u ∈ MeasureTheory.Measure.support ν := hu.1
    have hprod_abs : |h n * u| < δ' := by
      have h1 : |h n * u| = h n * |u| := by
        rw [abs_mul, abs_of_pos (hh_pos n)]
      have h2 : h n * |u| ≤ h n := mul_le_of_le_one_right (le_of_lt (hh_pos n)) hu_abs
      exact lt_of_le_of_lt (le_trans (le_of_eq h1) h2) (hh_lt_delta n hn)
    have hmem : x + h n * u ∈ Set.Ioo (x - δ') (x + δ') := by
      have habs := abs_lt.mp hprod_abs
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hF_tay, hd_tay⟩ := htaylor (x + h n * u) ⟨huS, hmem⟩
    have hcalc : x + h n * u - x = h n * u := by ring
    constructor
    · have h1 := hF_tay
      rw [hcalc] at h1
      have hu_sq : u ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg u, abs_nonneg u, sq_abs u, hu_abs]
      have h2 : (h n * u) ^ 2 ≤ (h n) ^ 2 := by
        rw [mul_pow]
        simpa using mul_le_mul_of_nonneg_left hu_sq (sq_nonneg (h n))
      have h3 : |Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) -
          Statlib.StatFoundation.Convergence.populationCDF ν x -
          h n * densityAt ν x * u| =
          |Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) -
          Statlib.StatFoundation.Convergence.populationCDF ν x -
          densityAt ν x * (h n * u)| := by
        congr 1
        ring
      rw [h3]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0nonneg)
    · have h1 := hd_tay
      rw [hcalc] at h1
      have h2 : |h n * u| ≤ h n := by
        rw [abs_mul, abs_of_pos (hh_pos n)]
        exact mul_le_of_le_one_right (le_of_lt (hh_pos n)) hu_abs
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0nonneg)
  have hQ_real_le_two : ∀ n : ℕ, (volume : Measure ℝ).real (Q n) ≤ 2 := by
    intro n
    have hle : (volume : Measure ℝ) (Q n) ≤ (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) :=
      measure_mono Set.inter_subset_right
    have hIne : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := ne_top_of_lt hIcc_finite
    have hto := ENNReal.toReal_mono hIne hle
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - (-1))] at hto
    simpa [Measure.real, show (1 : ℝ) + 1 = 2 by norm_num] using hto
  have outer_Q_integrable : ∀ (n : ℕ) (Kfn : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C →
      Measurable (Function.uncurry Kfn) →
      (∀ᵐ u ∂(volume.restrict (Q n)),
        ∀ᵐ v ∂(volume.restrict (Q n)), |Kfn u v| ≤ C) →
      IntegrableOn (fun u : ℝ => ∫ v in Q n, Kfn u v) (Q n) volume := by
    intro n Kfn C hC hmeas hbound
    have hstrong : StronglyMeasurable (Function.uncurry Kfn) := hmeas.stronglyMeasurable
    have houter_strong : StronglyMeasurable (fun u : ℝ => ∫ v in Q n, Kfn u v) :=
      StronglyMeasurable.integral_prod_right (ν := volume.restrict (Q n)) hstrong
    refine IntegrableOn.of_bound (hQ_finite n) houter_strong.aestronglyMeasurable (2 * C) ?_
    refine hbound.mono ?_
    intro u hu
    have hu_norm : ∀ᵐ v ∂(volume.restrict (Q n)), ‖Kfn u v‖ ≤ C :=
      hu.mono (fun v hv => by simpa [Real.norm_eq_abs] using hv)
    have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae
      (μ := (volume : Measure ℝ)) (s := Q n) (f := fun v : ℝ => Kfn u v) (C := C)
      (hQ_finite n) hu_norm
    have hmul : C * (volume : Measure ℝ).real (Q n) ≤ C * 2 :=
      mul_le_mul_of_nonneg_left (hQ_real_le_two n) hC
    rw [Real.norm_eq_abs] at hint
    exact le_trans hint (by linarith [hmul])
  have abs_integral_le_two_Q : ∀ (n : ℕ) (φ : ℝ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ u : ℝ, u ∈ Q n → |φ u| ≤ B) → |∫ u in Q n, φ u| ≤ 2 * B := by
    intro n φ B hB hφ
    have h1 : ‖∫ u in Q n, φ u‖ ≤ B * (volume : Measure ℝ).real (Q n) :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const (hQ_finite n) hφ
    have h2 : B * (volume : Measure ℝ).real (Q n) ≤ B * 2 :=
      mul_le_mul_of_nonneg_left (hQ_real_le_two n) hB
    rw [Real.norm_eq_abs] at h1
    calc
      |∫ u in Q n, φ u| ≤ B * (volume : Measure ℝ).real (Q n) := h1
      _ ≤ B * 2 := h2
      _ = 2 * B := by ring
  have abs_integral_le_two_Q_ae : ∀ (n : ℕ) (φ : ℝ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ᵐ u ∂(volume.restrict (Q n)), |φ u| ≤ B) →
      |∫ u in Q n, φ u| ≤ 2 * B := by
    intro n φ B hB hφ
    have hnorm_ae : ∀ᵐ u ∂(volume.restrict (Q n)), ‖φ u‖ ≤ B :=
      hφ.mono (fun u hu => by simpa [Real.norm_eq_abs] using hu)
    have h1 : ‖∫ u in Q n, φ u‖ ≤ B * (volume : Measure ℝ).real (Q n) :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae (hQ_finite n) hnorm_ae
    have h2 : B * (volume : Measure ℝ).real (Q n) ≤ B * 2 :=
      mul_le_mul_of_nonneg_left (hQ_real_le_two n) hB
    rw [Real.norm_eq_abs] at h1
    calc
      |∫ u in Q n, φ u| ≤ B * (volume : Measure ℝ).real (Q n) := h1
      _ ≤ B * 2 := h2
      _ = 2 * B := by ring
  have hR_bound : ∀ n : ℕ, N ≤ n → ∀ u v : ℝ, u ∈ Q n → v ∈ Q n →
      |Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
          Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
            Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v) -
          (Statlib.StatFoundation.Convergence.populationCDF ν x *
              (1 - Statlib.StatFoundation.Convergence.populationCDF ν x) +
            h n * densityAt ν x *
              (min u v - Statlib.StatFoundation.Convergence.populationCDF ν x * (u + v)))| ≤
        CR * (h n) ^ 2 := by
    intro n hn u v hu hv
    let H : ℝ := h n
    let aa : ℝ := Statlib.StatFoundation.Convergence.populationCDF ν x
    let ff : ℝ := densityAt ν x
    let ru : ℝ := Statlib.StatFoundation.Convergence.populationCDF ν (x + H * u) -
      Statlib.StatFoundation.Convergence.populationCDF ν x - H * ff * u
    let rv : ℝ := Statlib.StatFoundation.Convergence.populationCDF ν (x + H * v) -
      Statlib.StatFoundation.Convergence.populationCDF ν x - H * ff * v
    let rm : ℝ := Statlib.StatFoundation.Convergence.populationCDF ν (x + H * min u v) -
      Statlib.StatFoundation.Convergence.populationCDF ν x - H * ff * min u v
    have hminQ : min u v ∈ Q n := by
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv]
        exact hu
      · rw [min_eq_right hvu]
        exact hv
    have hHu_bound : |ru| ≤ C0 * H ^ 2 := by
      simpa [ru, H, ff] using (htaylor_uniform n hn u hu).1
    have hHv_bound : |rv| ≤ C0 * H ^ 2 := by
      simpa [rv, H, ff] using (htaylor_uniform n hn v hv).1
    have hHm_bound : |rm| ≤ C0 * H ^ 2 := by
      simpa [rm, H, ff] using (htaylor_uniform n hn (min u v) hminQ).1
    have hHpos : 0 < H := hh_pos n
    have hHnonneg : 0 ≤ H := le_of_lt hHpos
    have hHle1 : H ≤ 1 := hh_le_one n hn
    have hH2nonneg : 0 ≤ H ^ 2 := sq_nonneg H
    have hH3le : H ^ 3 ≤ H ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hHle1 (sq_nonneg H)
      simpa [pow_succ] using h
    have hH4le : H ^ 4 ≤ H ^ 2 := by
      have hH2le1 : H ^ 2 ≤ 1 := by
        have h := mul_le_mul hHle1 hHle1 hHnonneg zero_le_one
        simpa [pow_two] using h
      have h := mul_le_mul_of_nonneg_left hH2le1 (sq_nonneg H)
      simpa [show H ^ 4 = H ^ 2 * H ^ 2 by ring] using h
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu.2
    have hv_abs : |v| ≤ 1 := abs_le.mpr hv.2
    have hEq :
        Statlib.StatFoundation.Convergence.populationCDF ν (x + H * min u v) -
            Statlib.StatFoundation.Convergence.populationCDF ν (x + H * u) *
              Statlib.StatFoundation.Convergence.populationCDF ν (x + H * v) -
            (aa * (1 - aa) + H * ff * (min u v - aa * (u + v))) =
          rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v) -
            (H * ff * u) * rv - ru * (H * ff * v) - ru * rv := by
      dsimp [rm, ru, rv, aa, ff]
      ring
    change |Statlib.StatFoundation.Convergence.populationCDF ν (x + H * min u v) -
          Statlib.StatFoundation.Convergence.populationCDF ν (x + H * u) *
            Statlib.StatFoundation.Convergence.populationCDF ν (x + H * v) -
          (aa * (1 - aa) + H * ff * (min u v - aa * (u + v)))| ≤ CR * H ^ 2
    rw [hEq]
    have htri :
        |rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v) -
            (H * ff * u) * rv - ru * (H * ff * v) - ru * rv| ≤
          |rm| + |aa * (ru + rv)| + |(H * ff * u) * (H * ff * v)| +
            |(H * ff * u) * rv| + |ru * (H * ff * v)| + |ru * rv| := by
      have h1 := abs_sub (rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v) -
        (H * ff * u) * rv - ru * (H * ff * v)) (ru * rv)
      have h2 := abs_sub (rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v) -
        (H * ff * u) * rv) (ru * (H * ff * v))
      have h3 := abs_sub (rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v))
        ((H * ff * u) * rv)
      have h4 := abs_sub (rm - aa * (ru + rv)) ((H * ff * u) * (H * ff * v))
      have h5 := abs_sub rm (aa * (ru + rv))
      linarith
    have hA : |aa * (ru + rv)| ≤ (2 * |aa| * C0) * H ^ 2 := by
      have h_sum : |ru + rv| ≤ 2 * C0 * H ^ 2 := by
        have := abs_add_le ru rv
        linarith
      calc
        |aa * (ru + rv)| = |aa| * |ru + rv| := abs_mul _ _
        _ ≤ |aa| * (2 * C0 * H ^ 2) := mul_le_mul_of_nonneg_left h_sum (abs_nonneg aa)
        _ = (2 * |aa| * C0) * H ^ 2 := by ring
    have hHu_le : |H * ff * u| ≤ |ff| * H := by
      have h1 : |H * ff * u| = H * |ff| * |u| := by
        rw [abs_mul, abs_mul, abs_of_pos hHpos]
      rw [h1]
      have hffH : 0 ≤ |ff| * H := mul_nonneg (abs_nonneg ff) hHnonneg
      calc
        H * |ff| * |u| = (|ff| * H) * |u| := by ring
        _ ≤ (|ff| * H) * 1 := mul_le_mul_of_nonneg_left hu_abs hffH
        _ = |ff| * H := by ring
    have hHv_le : |H * ff * v| ≤ |ff| * H := by
      have h1 : |H * ff * v| = H * |ff| * |v| := by
        rw [abs_mul, abs_mul, abs_of_pos hHpos]
      rw [h1]
      have hffH : 0 ≤ |ff| * H := mul_nonneg (abs_nonneg ff) hHnonneg
      calc
        H * |ff| * |v| = (|ff| * H) * |v| := by ring
        _ ≤ (|ff| * H) * 1 := mul_le_mul_of_nonneg_left hv_abs hffH
        _ = |ff| * H := by ring
    have hB : |(H * ff * u) * (H * ff * v)| ≤ ff ^ 2 * H ^ 2 := by
      calc
        |(H * ff * u) * (H * ff * v)| = |H * ff * u| * |H * ff * v| := abs_mul _ _
        _ ≤ (|ff| * H) * (|ff| * H) :=
          mul_le_mul hHu_le hHv_le (abs_nonneg _) (mul_nonneg (abs_nonneg ff) hHnonneg)
        _ = ff ^ 2 * H ^ 2 := by
          calc
            (|ff| * H) * (|ff| * H) = |ff| ^ 2 * H ^ 2 := by ring
            _ = ff ^ 2 * H ^ 2 := by rw [sq_abs]
    have hC : |(H * ff * u) * rv| ≤ (|ff| * C0) * H ^ 2 := by
      calc
        |(H * ff * u) * rv| = |H * ff * u| * |rv| := abs_mul _ _
        _ ≤ (|ff| * H) * (C0 * H ^ 2) :=
          mul_le_mul hHu_le hHv_bound (abs_nonneg _) (mul_nonneg (abs_nonneg ff) hHnonneg)
        _ = |ff| * C0 * H ^ 3 := by ring
        _ ≤ |ff| * C0 * H ^ 2 := by
          have hcoef : 0 ≤ |ff| * C0 := mul_nonneg (abs_nonneg ff) hC0nonneg
          exact mul_le_mul_of_nonneg_left hH3le hcoef
    have hD : |ru * (H * ff * v)| ≤ (|ff| * C0) * H ^ 2 := by
      calc
        |ru * (H * ff * v)| = |ru| * |H * ff * v| := abs_mul _ _
        _ ≤ (C0 * H ^ 2) * (|ff| * H) :=
          mul_le_mul hHu_bound hHv_le (abs_nonneg _) (mul_nonneg hC0nonneg hH2nonneg)
        _ = |ff| * C0 * H ^ 3 := by ring
        _ ≤ |ff| * C0 * H ^ 2 := by
          have hcoef : 0 ≤ |ff| * C0 := mul_nonneg (abs_nonneg ff) hC0nonneg
          exact mul_le_mul_of_nonneg_left hH3le hcoef
    have hE : |ru * rv| ≤ C0 ^ 2 * H ^ 2 := by
      calc
        |ru * rv| = |ru| * |rv| := abs_mul _ _
        _ ≤ (C0 * H ^ 2) * (C0 * H ^ 2) :=
          mul_le_mul hHu_bound hHv_bound (abs_nonneg _) (mul_nonneg hC0nonneg hH2nonneg)
        _ = C0 ^ 2 * H ^ 4 := by ring
        _ ≤ C0 ^ 2 * H ^ 2 := by
          exact mul_le_mul_of_nonneg_left hH4le (sq_nonneg C0)
    have hfinal : |rm - aa * (ru + rv) - (H * ff * u) * (H * ff * v) -
          (H * ff * u) * rv - ru * (H * ff * v) - ru * rv| ≤
        (C0 + 2 * |aa| * C0 + ff ^ 2 + 2 * |ff| * C0 + C0 ^ 2) * H ^ 2 := by
      linarith [hHm_bound, hA, hB, hC, hD, hE]
    dsimp only [CR, aConst, fConst]
    exact hfinal
  have hbound_each : ∀ n : ℕ, N ≤ n →
      |(h n) ^ 2 *
            ∫ u in scaledSupport ν x (h n),
              (∫ v in scaledSupport ν x (h n),
                G n u * G n v *
                  (Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
                    Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
                    Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v)) *
                  densityAt ν (x + h n * u) *
                  densityAt ν (x + h n * v) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) -
          (h n) ^ 3 * (densityAt ν x) ^ 3 *
            ∫ u in scaledSupport ν x (h n),
              (∫ v in scaledSupport ν x (h n),
                min u v * G n u * G n v ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)|
          ≤ Cbound * (h n) ^ 4 := by
    intro n hn
    let H : ℝ := h n
    let g : ℝ → ℝ := G n
    let aa : ℝ := F x
    let ff : ℝ := densityAt ν x
    let phi : ℝ → ℝ := fun t : ℝ => F (x + H * t)
    let dphi : ℝ → ℝ := fun t : ℝ => densityAt ν (x + H * t)
    let dt : ℝ → ℝ := fun t : ℝ => deriv F (x + H * t)
    let U : Set ℝ := scaledSupport ν x H
    let I : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Kactual_d : ℝ → ℝ → ℝ := fun u v =>
      g u * g v * (phi (min u v) - phi u * phi v) * dphi u * dphi v
    let Kactual_t : ℝ → ℝ → ℝ := fun u v =>
      g u * g v * (phi (min u v) - phi u * phi v) * dt u * dt v
    let Ktarget : ℝ → ℝ → ℝ := fun u v => min u v * g u * g v
    have hdphi_dt_ae : (fun u : ℝ => dphi u) =ᵐ[volume.restrict (Q n)]
        (fun u : ℝ => dt u) := by
      simpa [dphi, dt, H, F] using hd_eq_deriv_ae n hn
    have hdphi_eq_global : ∀ᵐ u ∂(volume : Measure ℝ),
        u ∈ Q n → dphi u = dt u :=
      (MeasureTheory.ae_restrict_iff' (hQ_meas n)).mp hdphi_dt_ae
    have hdt_bound_ae : ∀ᵐ u ∂(volume.restrict (Q n)), |dt u - ff| ≤ C0 * H := by
      have hdphi_bound : ∀ᵐ u ∂(volume.restrict (Q n)), |dphi u - ff| ≤ C0 * H := by
        rw [MeasureTheory.ae_restrict_iff' (hQ_meas n)]
        exact Filter.Eventually.of_forall (fun u hu => by
          simpa [dphi, ff, H] using (htaylor_uniform n hn u hu).2)
      have hEq : ∀ᵐ u ∂(volume.restrict (Q n)), dphi u = dt u := hdphi_dt_ae
      exact (hdphi_bound.and hEq).mono (fun u h => by
        rw [← h.2]
        exact h.1)
    have hdt_abs_ae : ∀ᵐ u ∂(volume.restrict (Q n)), |dt u| ≤ Bd := by
      refine hdt_bound_ae.mono ?_
      intro u hu
      have htri := abs_add_le ff (dt u - ff)
      have hdt_eq : dt u = ff + (dt u - ff) := by ring
      rw [hdt_eq]
      have hHle : H ≤ 1 := hh_le_one n hn
      have hCH : C0 * H ≤ C0 := mul_le_of_le_one_right hC0nonneg hHle
      have h1 : |ff| + |dt u - ff| ≤ |ff| + C0 * H := by linarith [hu]
      have h2 : |ff| + C0 * H ≤ |ff| + C0 := by linarith [hCH]
      exact le_trans htri (le_trans h1 h2)
    have hv_zero : ∀ (Kfn : ℝ → ℝ → ℝ), (∀ u v : ℝ, g v = 0 → Kfn u v = 0) →
        ∀ u v : ℝ, v ∉ I → Kfn u v = 0 := by
      intro Kfn hK u v hvI
      have hnabs : ¬ |v| ≤ 1 := fun hle => hvI (abs_le.mp hle)
      have hvgt : 1 < |v| := lt_of_not_ge hnabs
      exact hK u v (hG_support n v hvgt)
    have hu_zero : ∀ (Kfn : ℝ → ℝ → ℝ), (∀ u v : ℝ, g u = 0 → Kfn u v = 0) →
        ∀ u v : ℝ, u ∉ I → Kfn u v = 0 := by
      intro Kfn hK u v huI
      have hnabs : ¬ |u| ≤ 1 := fun hle => huI (abs_le.mp hle)
      have hugt : 1 < |u| := lt_of_not_ge hnabs
      exact hK u v (hG_support n u hugt)
    have hKactual_d_v : ∀ u v : ℝ, v ∉ I → Kactual_d u v = 0 := by
      apply hv_zero Kactual_d
      intro u v hgv
      simp [Kactual_d, g, hgv]
    have hKactual_d_u : ∀ u v : ℝ, u ∉ I → Kactual_d u v = 0 := by
      apply hu_zero Kactual_d
      intro u v hgu
      simp [Kactual_d, g, hgu]
    have hKactual_t_v : ∀ u v : ℝ, v ∉ I → Kactual_t u v = 0 := by
      apply hv_zero Kactual_t
      intro u v hgv
      simp [Kactual_t, g, hgv]
    have hKactual_t_u : ∀ u v : ℝ, u ∉ I → Kactual_t u v = 0 := by
      apply hu_zero Kactual_t
      intro u v hgu
      simp [Kactual_t, g, hgu]
    have hKtarget_v : ∀ u v : ℝ, v ∉ I → Ktarget u v = 0 := by
      apply hv_zero Ktarget
      intro u v hgv
      simp [Ktarget, g, hgv]
    have hKtarget_u : ∀ u v : ℝ, u ∉ I → Ktarget u v = 0 := by
      apply hu_zero Ktarget
      intro u v hgu
      simp [Ktarget, g, hgu]
    have hrestr_d := restrict_double n Kactual_d hKactual_d_v hKactual_d_u
    have hrestr_t := restrict_double n Kactual_t hKactual_t_v hKactual_t_u
    have hrestr_target := restrict_double n Ktarget hKtarget_v hKtarget_u
    have hreplace_actual :
        ∫ u in Q n, (∫ v in Q n, Kactual_d u v) =
          ∫ u in Q n, (∫ v in Q n, Kactual_t u v) := by
      apply MeasureTheory.setIntegral_congr_ae (hQ_meas n)
      refine hdphi_eq_global.mono ?_
      intro u hu_imp huQ
      have hdu : dphi u = dt u := hu_imp huQ
      apply MeasureTheory.setIntegral_congr_ae (hQ_meas n)
      refine hdphi_eq_global.mono ?_
      intro v hv_imp hvQ
      have hdv : dphi v = dt v := hv_imp hvQ
      dsimp [Kactual_d, Kactual_t]
      rw [hdu, hdv]
    have hdouble_actual :
        ∫ u in U, (∫ v in U,
          g u * g v * (phi (min u v) - phi u * phi v) * dphi u * dphi v) =
          ∫ u in Q n, (∫ v in Q n, Kactual_t u v) := by
      calc
        ∫ u in U, (∫ v in U,
            g u * g v * (phi (min u v) - phi u * phi v) * dphi u * dphi v)
            = ∫ u in Q n, (∫ v in Q n, Kactual_d u v) := by
                simpa [Kactual_d, U, H, g, phi, dphi] using hrestr_d
        _ = ∫ u in Q n, (∫ v in Q n, Kactual_t u v) := hreplace_actual
    have hdouble_target :
        ∫ u in U, (∫ v in U, min u v * g u * g v) =
          ∫ u in Q n, (∫ v in Q n, Ktarget u v) := by
      simpa [Ktarget, U, H, g] using hrestr_target
    let A0 : ℝ := aa * (1 - aa)
    let Rfun : ℝ → ℝ → ℝ := fun u v =>
      phi (min u v) - phi u * phi v -
        (A0 + H * ff * (min u v - aa * (u + v)))
    let E1 : ℝ → ℝ → ℝ := fun u v => A0 * g u * g v * dt u * dt v
    let E2 : ℝ → ℝ → ℝ := fun u v =>
      (-(H * ff * aa * (u + v))) * g u * g v * dt u * dt v
    let E3 : ℝ → ℝ → ℝ := fun u v => Rfun u v * g u * g v * dt u * dt v
    let E4 : ℝ → ℝ → ℝ := fun u v =>
      (H * ff * min u v) * (dt u * dt v - ff ^ 2) * g u * g v
    let E34 : ℝ → ℝ → ℝ := fun u v => E3 u v + E4 u v
    have hpoint_identity : ∀ u v : ℝ,
        H ^ 2 * Kactual_t u v - H ^ 3 * ff ^ 3 * Ktarget u v =
          H ^ 2 * (E1 u v + E2 u v + E34 u v) := by
      intro u v
      dsimp [Kactual_t, Ktarget, Rfun, E1, E2, E3, E4, E34, A0, phi, dt, g]
      ring
    have hphi_meas : Measurable phi := by
      have hcont : Continuous (fun t : ℝ => x + H * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact hF_cont.measurable.comp hcont.measurable
    have hdt_meas : Measurable dt := by
      have hcont : Continuous (fun t : ℝ => x + H * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact (measurable_deriv F).comp hcont.measurable
    have hE1_meas : Measurable (Function.uncurry E1) := by
      dsimp [Function.uncurry, E1, g]
      fun_prop
    have hE2_meas : Measurable (Function.uncurry E2) := by
      dsimp [Function.uncurry, E2, g]
      fun_prop
    have hE34_meas : Measurable (Function.uncurry E34) := by
      dsimp [Function.uncurry, E34, E3, E4, Rfun, A0, phi, dt, g]
      fun_prop
    have hQmem_ae : ∀ᵐ u ∂(volume.restrict (Q n)), u ∈ Q n :=
      MeasureTheory.ae_restrict_mem (hQ_meas n)
    have hu_abs_aeQ : ∀ᵐ u ∂(volume.restrict (Q n)), |u| ≤ 1 :=
      hQmem_ae.mono (fun u hu => abs_le.mpr hu.2)
    let CE1_outer : ℝ := |A0| * M ^ 2 * Bd ^ 2
    have hCE1_outer_nonneg : 0 ≤ CE1_outer := by
      dsimp [CE1_outer]
      positivity
    have hE1_ae_bound : ∀ᵐ u ∂(volume.restrict (Q n)),
        ∀ᵐ v ∂(volume.restrict (Q n)), |E1 u v| ≤ CE1_outer := by
      refine hdt_abs_ae.mono ?_
      intro u hdu
      refine hdt_abs_ae.mono ?_
      intro v hdv
      have hprod : |E1 u v| = |A0| * |g u| * |g v| * |dt u| * |dt v| := by
        dsimp [E1]
        simp only [abs_mul]
      rw [hprod]
      dsimp [CE1_outer]
      have hgu := hM n u
      have hgv := hM n v
      have ht1 : |A0| * |g u| ≤ |A0| * M :=
        mul_le_mul_of_nonneg_left hgu (abs_nonneg A0)
      have ht2 : |A0| * |g u| * |g v| ≤ |A0| * M * M :=
        mul_le_mul ht1 hgv (abs_nonneg _) (mul_nonneg (abs_nonneg A0) hMnonneg)
      have ht3 : |A0| * |g u| * |g v| * |dt u| ≤ |A0| * M * M * Bd :=
        mul_le_mul ht2 hdu (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg A0) hMnonneg) hMnonneg)
      calc
        |A0| * |g u| * |g v| * |dt u| * |dt v|
            ≤ |A0| * M * M * Bd * Bd :=
              mul_le_mul ht3 hdv (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg A0) hMnonneg) hMnonneg)
                  (by dsimp [Bd]; positivity))
        _ = |A0| * M ^ 2 * Bd ^ 2 := by ring
    let CE2_outer : ℝ := |H * ff * aa| * 2 * M ^ 2 * Bd ^ 2
    have hCE2_outer_nonneg : 0 ≤ CE2_outer := by
      dsimp [CE2_outer]
      positivity
    have hE2_ae_bound : ∀ᵐ u ∂(volume.restrict (Q n)),
        ∀ᵐ v ∂(volume.restrict (Q n)), |E2 u v| ≤ CE2_outer := by
      refine (hu_abs_aeQ.and hdt_abs_ae).mono ?_
      rintro u ⟨hu_abs, hdu⟩
      refine (hu_abs_aeQ.and hdt_abs_ae).mono ?_
      rintro v ⟨hv_abs, hdv⟩
      have huv_abs : |u + v| ≤ 2 := by
        have := abs_add_le u v
        linarith
      have hprod : |E2 u v| =
          |H * ff * aa| * |u + v| * |g u| * |g v| * |dt u| * |dt v| := by
        dsimp [E2]
        simp only [abs_mul, abs_neg]
      rw [hprod]
      dsimp [CE2_outer]
      have hgu := hM n u
      have hgv := hM n v
      have h0 : 0 ≤ |H * ff * aa| := abs_nonneg _
      have ht1 : |H * ff * aa| * |u + v| ≤ |H * ff * aa| * 2 :=
        mul_le_mul_of_nonneg_left huv_abs h0
      have ht2 : |H * ff * aa| * |u + v| * |g u| ≤ |H * ff * aa| * 2 * M :=
        mul_le_mul ht1 hgu (abs_nonneg _) (mul_nonneg h0 zero_le_two)
      have ht3 : |H * ff * aa| * |u + v| * |g u| * |g v| ≤ |H * ff * aa| * 2 * M * M :=
        mul_le_mul ht2 hgv (abs_nonneg _) (mul_nonneg (mul_nonneg h0 zero_le_two) hMnonneg)
      have ht4 : |H * ff * aa| * |u + v| * |g u| * |g v| * |dt u| ≤
          |H * ff * aa| * 2 * M * M * Bd :=
        mul_le_mul ht3 hdu (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg h0 zero_le_two) hMnonneg) hMnonneg)
      calc
        |H * ff * aa| * |u + v| * |g u| * |g v| * |dt u| * |dt v|
            ≤ |H * ff * aa| * 2 * M * M * Bd * Bd :=
              mul_le_mul ht4 hdv (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 zero_le_two) hMnonneg) hMnonneg)
                  (by dsimp [Bd]; positivity))
        _ = |H * ff * aa| * 2 * M ^ 2 * Bd ^ 2 := by ring
    let CE34_outer : ℝ := (CR * H ^ 2 * M ^ 2 * Bd ^ 2) +
      (|H * ff| * (Bd ^ 2 + ff ^ 2) * M ^ 2)
    have hCE34_outer_nonneg : 0 ≤ CE34_outer := by
      dsimp [CE34_outer, CR, BD, Bd, CE]
      positivity
    have hE34_ae_bound : ∀ᵐ u ∂(volume.restrict (Q n)),
        ∀ᵐ v ∂(volume.restrict (Q n)), |E34 u v| ≤ CE34_outer := by
      refine (hQmem_ae.and hdt_abs_ae).mono ?_
      rintro u ⟨huQ, hdu⟩
      refine (hQmem_ae.and hdt_abs_ae).mono ?_
      rintro v ⟨hvQ, hdv⟩
      have hRuv : |Rfun u v| ≤ CR * H ^ 2 := by
        have h := hR_bound n hn u v huQ hvQ
        simpa [Rfun, A0, aa, ff, phi, H] using h
      have hmin_abs : |min u v| ≤ 1 := by
        have hu_abs : |u| ≤ 1 := abs_le.mpr huQ.2
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv]; exact hu_abs
        · rw [min_eq_right hvu]; exact hv_abs
      have hgu := hM n u
      have hgv := hM n v
      have hE3_bound : |E3 u v| ≤ CR * H ^ 2 * M ^ 2 * Bd ^ 2 := by
        have hprod : |E3 u v| =
            |Rfun u v| * |g u| * |g v| * |dt u| * |dt v| := by
          dsimp [E3]
          simp only [abs_mul]
        rw [hprod]
        have hCRH : 0 ≤ CR * H ^ 2 := by
          dsimp [CR]; positivity
        have ht1 : |Rfun u v| * |g u| ≤ CR * H ^ 2 * M :=
          mul_le_mul hRuv hgu (abs_nonneg _) hCRH
        have ht2 : |Rfun u v| * |g u| * |g v| ≤ CR * H ^ 2 * M * M :=
          mul_le_mul ht1 hgv (abs_nonneg _) (mul_nonneg hCRH hMnonneg)
        have ht3 : |Rfun u v| * |g u| * |g v| * |dt u| ≤ CR * H ^ 2 * M * M * Bd :=
          mul_le_mul ht2 hdu (abs_nonneg _)
            (mul_nonneg (mul_nonneg hCRH hMnonneg) hMnonneg)
        calc
          |Rfun u v| * |g u| * |g v| * |dt u| * |dt v|
              ≤ CR * H ^ 2 * M * M * Bd * Bd :=
                mul_le_mul ht3 hdv (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg hCRH hMnonneg) hMnonneg)
                    (by dsimp [Bd]; positivity))
          _ = CR * H ^ 2 * M ^ 2 * Bd ^ 2 := by ring
      have hE4_bound : |E4 u v| ≤ |H * ff| * (Bd ^ 2 + ff ^ 2) * M ^ 2 := by
        have hprod : |E4 u v| =
            |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v| := by
          dsimp [E4]
          simp only [abs_mul]
        rw [hprod]
        have hDsub : |dt u * dt v - ff ^ 2| ≤ Bd ^ 2 + ff ^ 2 := by
          have htri : |dt u * dt v - ff ^ 2| ≤ |dt u * dt v| + |ff ^ 2| :=
            abs_sub _ _
          have hmul : |dt u * dt v| = |dt u| * |dt v| := abs_mul _ _
          have hffsq : |ff ^ 2| = ff ^ 2 := by rw [abs_sq]
          have hbdsq : |dt u| * |dt v| ≤ Bd ^ 2 := by
            have := mul_le_mul hdu hdv (abs_nonneg _) (by dsimp [Bd]; positivity)
            nlinarith
          rw [hmul, hffsq] at htri
          linarith
        have hDnonneg : 0 ≤ Bd ^ 2 + ff ^ 2 := by positivity
        have ht1 : |H * ff| * |min u v| ≤ |H * ff| * 1 :=
          mul_le_mul_of_nonneg_left hmin_abs (abs_nonneg _)
        have ht2 : |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| ≤
            |H * ff| * 1 * (Bd ^ 2 + ff ^ 2) :=
          mul_le_mul ht1 hDsub (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
        have ht3 : |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| ≤
            |H * ff| * 1 * (Bd ^ 2 + ff ^ 2) * M :=
          mul_le_mul ht2 hgu (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) hDnonneg)
        calc
          |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v|
              ≤ |H * ff| * 1 * (Bd ^ 2 + ff ^ 2) * M * M :=
                mul_le_mul ht3 hgv (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) hDnonneg) hMnonneg)
          _ = |H * ff| * (Bd ^ 2 + ff ^ 2) * M ^ 2 := by ring
      have hsum := abs_add_le (E3 u v) (E4 u v)
      dsimp [E34, CE34_outer]
      have hE3_bound' := hE3_bound
      have hE4_bound' := hE4_bound
      linarith
    have hE1_outer_int : IntegrableOn (fun u : ℝ => ∫ v in Q n, E1 u v) (Q n) volume :=
      outer_Q_integrable n E1 CE1_outer hCE1_outer_nonneg hE1_meas hE1_ae_bound
    have hE2_outer_int : IntegrableOn (fun u : ℝ => ∫ v in Q n, E2 u v) (Q n) volume :=
      outer_Q_integrable n E2 CE2_outer hCE2_outer_nonneg hE2_meas hE2_ae_bound
    have hE34_outer_int : IntegrableOn (fun u : ℝ => ∫ v in Q n, E34 u v) (Q n) volume :=
      outer_Q_integrable n E34 CE34_outer hCE34_outer_nonneg hE34_meas hE34_ae_bound
    have hKtarget_meas : Measurable (Function.uncurry Ktarget) := by
      dsimp [Function.uncurry, Ktarget, g]
      fun_prop
    have hKtarget_ae_bound : ∀ᵐ u ∂(volume.restrict (Q n)),
        ∀ᵐ v ∂(volume.restrict (Q n)), |Ktarget u v| ≤ M ^ 2 := by
      refine hQmem_ae.mono ?_
      intro u huQ
      refine hQmem_ae.mono ?_
      intro v hvQ
      have hu_abs : |u| ≤ 1 := abs_le.mpr huQ.2
      have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
      have hmin_abs : |min u v| ≤ 1 := by
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv]; exact hu_abs
        · rw [min_eq_right hvu]; exact hv_abs
      have hprod : |Ktarget u v| = |min u v| * |g u| * |g v| := by
        dsimp [Ktarget]
        simp only [abs_mul]
      rw [hprod]
      have hgu := hM n u
      have hgv := hM n v
      have ht1 : |min u v| * |g u| ≤ 1 * M :=
        mul_le_mul hmin_abs hgu (abs_nonneg _) zero_le_one
      calc
        |min u v| * |g u| * |g v| ≤ 1 * M * M :=
          mul_le_mul ht1 hgv (abs_nonneg _) (mul_nonneg zero_le_one hMnonneg)
        _ = M ^ 2 := by ring
    have hKtarget_outer_int : IntegrableOn (fun u : ℝ => ∫ v in Q n, Ktarget u v) (Q n) volume :=
      outer_Q_integrable n Ktarget (M ^ 2) (sq_nonneg M) hKtarget_meas hKtarget_ae_bound
    have hKtarget_v_int : ∀ u : ℝ, u ∈ Q n →
        IntegrableOn (fun v : ℝ => Ktarget u v) (Q n) volume := by
      intro u huQ
      apply intOn_Q_ae n
      · dsimp [Ktarget, g]
        fun_prop
      · refine ⟨|g u| * M, ?_⟩
        refine hQmem_ae.mono ?_
        intro v hvQ
        have hu_abs : |u| ≤ 1 := abs_le.mpr huQ.2
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        have hmin_abs : |min u v| ≤ 1 := by
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv]; exact hu_abs
          · rw [min_eq_right hvu]; exact hv_abs
        have hprod : |Ktarget u v| = |min u v| * |g u| * |g v| := by
          dsimp [Ktarget]
          simp only [abs_mul]
        rw [hprod]
        have hgv := hM n v
        calc
          |min u v| * |g u| * |g v| ≤ 1 * |g u| * M :=
            mul_le_mul (mul_le_mul hmin_abs (le_refl |g u|) (abs_nonneg _) zero_le_one)
              hgv (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
          _ = |g u| * M := by ring
    have hE1_v_int : ∀ u : ℝ, u ∈ Q n →
        IntegrableOn (fun v : ℝ => E1 u v) (Q n) volume := by
      intro u hu
      apply intOn_Q_ae n
      · dsimp [E1, g]
        fun_prop
      · refine ⟨|A0| * |g u| * |dt u| * M * Bd, ?_⟩
        refine hdt_abs_ae.mono ?_
        intro v hdv
        have hprod : |E1 u v| = |A0| * |g u| * |g v| * |dt u| * |dt v| := by
          dsimp [E1]
          simp only [abs_mul]
        rw [hprod]
        have hgv := hM n v
        have hGvDv : |g v| * |dt v| ≤ M * Bd :=
          mul_le_mul hgv hdv (abs_nonneg _) hMnonneg
        have hconst_nonneg : 0 ≤ |A0| * |g u| * |dt u| :=
          mul_nonneg (mul_nonneg (abs_nonneg A0) (abs_nonneg _)) (abs_nonneg _)
        calc
          |A0| * |g u| * |g v| * |dt u| * |dt v|
              = (|A0| * |g u| * |dt u|) * (|g v| * |dt v|) := by ring
          _ ≤ (|A0| * |g u| * |dt u|) * (M * Bd) :=
              mul_le_mul_of_nonneg_left hGvDv hconst_nonneg
          _ = |A0| * |g u| * |dt u| * M * Bd := by ring
    have hE2_v_int : ∀ u : ℝ, u ∈ Q n →
        IntegrableOn (fun v : ℝ => E2 u v) (Q n) volume := by
      intro u hu
      apply intOn_Q_ae n
      · dsimp [E2, g]
        fun_prop
      · refine ⟨|H * ff * aa| * (|u| + 1) * |g u| * |dt u| * M * Bd, ?_⟩
        refine (hQmem_ae.and hdt_abs_ae).mono ?_
        rintro v ⟨hvQ, hdv⟩
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        have huv_abs : |u + v| ≤ |u| + 1 := by
          have h1 := abs_add_le u v
          linarith
        have hprod : |E2 u v| =
            |H * ff * aa| * |u + v| * |g u| * |g v| * |dt u| * |dt v| := by
          dsimp [E2]
          simp only [abs_mul, abs_neg]
        rw [hprod]
        have hgv := hM n v
        have hGvDv : |g v| * |dt v| ≤ M * Bd :=
          mul_le_mul hgv hdv (abs_nonneg _) hMnonneg
        have hvpart : |u + v| * (|g v| * |dt v|) ≤ (|u| + 1) * (M * Bd) := by
          have hleft_nonneg : 0 ≤ |u + v| := abs_nonneg _
          have hright_nonneg : 0 ≤ M * Bd := mul_nonneg hMnonneg (by dsimp [Bd]; positivity)
          calc
            |u + v| * (|g v| * |dt v|) ≤ |u + v| * (M * Bd) :=
              mul_le_mul_of_nonneg_left hGvDv hleft_nonneg
            _ ≤ (|u| + 1) * (M * Bd) :=
              mul_le_mul_of_nonneg_right huv_abs hright_nonneg
        have hconst_nonneg : 0 ≤ |H * ff * aa| * |g u| * |dt u| :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        calc
          |H * ff * aa| * |u + v| * |g u| * |g v| * |dt u| * |dt v|
              = (|H * ff * aa| * |g u| * |dt u|) *
                  (|u + v| * (|g v| * |dt v|)) := by ring
          _ ≤ (|H * ff * aa| * |g u| * |dt u|) * ((|u| + 1) * (M * Bd)) :=
              mul_le_mul_of_nonneg_left hvpart hconst_nonneg
          _ = |H * ff * aa| * (|u| + 1) * |g u| * |dt u| * M * Bd := by ring
    have hE34_v_int : ∀ u : ℝ, u ∈ Q n →
        IntegrableOn (fun v : ℝ => E34 u v) (Q n) volume := by
      intro u hu
      apply intOn_Q_ae n
      · have hpair : Measurable (fun v : ℝ => (u, v)) := by fun_prop
        exact (hE34_meas.comp hpair).aestronglyMeasurable
      · refine ⟨|g u| * |dt u| * (CR * H ^ 2) * M * Bd +
            |g u| * |H * ff| * (|dt u| * Bd + ff ^ 2) * M, ?_⟩
        refine (hQmem_ae.and hdt_abs_ae).mono ?_
        rintro v ⟨hvQ, hdv⟩
        have hRuv : |Rfun u v| ≤ CR * H ^ 2 := by
          have h := hR_bound n hn u v hu hvQ
          simpa [Rfun, A0, aa, ff, phi, H] using h
        have hu_abs : |u| ≤ 1 := abs_le.mpr hu.2
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        have hmin_abs : |min u v| ≤ 1 := by
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv]; exact hu_abs
          · rw [min_eq_right hvu]; exact hv_abs
        have hgv := hM n v
        have hBdnonneg : 0 ≤ Bd := by dsimp [Bd]; positivity
        have hCRH : 0 ≤ CR * H ^ 2 := by dsimp [CR]; positivity
        have hE3 : |E3 u v| ≤ |g u| * |dt u| * (CR * H ^ 2) * M * Bd := by
          have hprod : |E3 u v| =
              |Rfun u v| * |g u| * |g v| * |dt u| * |dt v| := by
            dsimp [E3]
            simp only [abs_mul]
          rw [hprod]
          have hGvDv : |g v| * |dt v| ≤ M * Bd :=
            mul_le_mul hgv hdv (abs_nonneg _) hMnonneg
          have hRpart : |Rfun u v| * (|g v| * |dt v|) ≤
              (CR * H ^ 2) * (M * Bd) :=
            mul_le_mul hRuv hGvDv (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCRH
          have hgu_dtu_nonneg : 0 ≤ |g u| * |dt u| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc
            |Rfun u v| * |g u| * |g v| * |dt u| * |dt v|
                = (|g u| * |dt u|) * (|Rfun u v| * (|g v| * |dt v|)) := by ring
            _ ≤ (|g u| * |dt u|) * ((CR * H ^ 2) * (M * Bd)) :=
                mul_le_mul_of_nonneg_left hRpart hgu_dtu_nonneg
            _ = |g u| * |dt u| * (CR * H ^ 2) * M * Bd := by ring
        have hE4 : |E4 u v| ≤ |g u| * |H * ff| * (|dt u| * Bd + ff ^ 2) * M := by
          have hprod : |E4 u v| =
              |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v| := by
            dsimp [E4]
            simp only [abs_mul]
          rw [hprod]
          have hDsub : |dt u * dt v - ff ^ 2| ≤ |dt u| * Bd + ff ^ 2 := by
            have htri : |dt u * dt v - ff ^ 2| ≤ |dt u * dt v| + |ff ^ 2| :=
              abs_sub _ _
            have hmul : |dt u * dt v| = |dt u| * |dt v| := abs_mul _ _
            have hffsq : |ff ^ 2| = ff ^ 2 := by rw [abs_sq]
            have hb : |dt u| * |dt v| ≤ |dt u| * Bd :=
              mul_le_mul_of_nonneg_left hdv (abs_nonneg _)
            rw [hmul, hffsq] at htri
            linarith
          have hmin_part : |H * ff| * |min u v| ≤ |H * ff| * 1 :=
            mul_le_mul_of_nonneg_left hmin_abs (abs_nonneg _)
          have hpart1 : |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| ≤
              |H * ff| * 1 * (|dt u| * Bd + ff ^ 2) :=
            mul_le_mul hmin_part hDsub (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_le_one)
          have hscale_nonneg : 0 ≤ |H * ff| * 1 * (|dt u| * Bd + ff ^ 2) := by
            positivity
          have ht1 : |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| ≤
              |H * ff| * 1 * (|dt u| * Bd + ff ^ 2) * |g u| :=
            mul_le_mul_of_nonneg_right hpart1 (abs_nonneg _)
          calc
            |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v|
                = (|H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u|) * |g v| := by ring
            _ ≤ (|H * ff| * 1 * (|dt u| * Bd + ff ^ 2) * |g u|) * M :=
                mul_le_mul ht1 hgv (abs_nonneg _)
                  (mul_nonneg hscale_nonneg (abs_nonneg _))
            _ = |g u| * |H * ff| * (|dt u| * Bd + ff ^ 2) * M := by ring
        have hsum := abs_add_le (E3 u v) (E4 u v)
        dsimp [E34]
        linarith
    have hinner_split : ∀ u : ℝ, u ∈ Q n →
        ∫ v in Q n, (E1 u v + E2 u v + E34 u v) =
          (∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v) +
            (∫ v in Q n, E34 u v) := by
      intro u hu
      have hE12_int : IntegrableOn (fun v : ℝ => E1 u v + E2 u v) (Q n) volume :=
        (hE1_v_int u hu).add (hE2_v_int u hu)
      rw [integral_add hE12_int (hE34_v_int u hu),
        integral_add (hE1_v_int u hu) (hE2_v_int u hu)]
    have hE12_outer_int :
        IntegrableOn (fun u : ℝ => (∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v))
          (Q n) volume :=
      hE1_outer_int.add hE2_outer_int
    have houter_split :
        ∫ u in Q n,
            ((∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v) + (∫ v in Q n, E34 u v)) =
          (∫ u in Q n, ∫ v in Q n, E1 u v) +
            (∫ u in Q n, ∫ v in Q n, E2 u v) +
              (∫ u in Q n, ∫ v in Q n, E34 u v) := by
      rw [integral_add hE12_outer_int hE34_outer_int,
        integral_add hE1_outer_int hE2_outer_int]
    have hdouble_sum_split :
        ∫ u in Q n, (∫ v in Q n, (E1 u v + E2 u v + E34 u v)) =
          (∫ u in Q n, ∫ v in Q n, E1 u v) +
            (∫ u in Q n, ∫ v in Q n, E2 u v) +
              (∫ u in Q n, ∫ v in Q n, E34 u v) := by
      calc
        ∫ u in Q n, (∫ v in Q n, (E1 u v + E2 u v + E34 u v))
            = ∫ u in Q n,
                ((∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v) +
                  (∫ v in Q n, E34 u v)) := by
              apply setIntegral_congr_fun (hQ_meas n)
              intro u hu
              exact hinner_split u hu
        _ = (∫ u in Q n, ∫ v in Q n, E1 u v) +
              (∫ u in Q n, ∫ v in Q n, E2 u v) +
                (∫ u in Q n, ∫ v in Q n, E34 u v) := houter_split
    have hg_int : IntegrableOn g (Q n) volume := by
      simpa [g] using intOn_Q n (hG_meas n).aestronglyMeasurable
        ⟨M, fun u hu => hM n u⟩
    have hgdt_int : IntegrableOn (fun v : ℝ => g v * dt v) (Q n) volume := by
      apply intOn_Q_ae n
      · dsimp [g]
        fun_prop
      · refine ⟨M * Bd, ?_⟩
        refine hdt_abs_ae.mono ?_
        intro v hdv
        have hgv := hM n v
        rw [abs_mul]
        exact mul_le_mul hgv hdv (abs_nonneg _) hMnonneg
    have hgff_int : IntegrableOn (fun v : ℝ => g v * ff) (Q n) volume := by
      apply intOn_Q n
      · dsimp [g]
        fun_prop
      · refine ⟨M * |ff|, ?_⟩
        intro v hv
        have hgv := hM n v
        rw [abs_mul]
        exact mul_le_mul hgv (le_refl |ff|) (abs_nonneg _) hMnonneg
    have hugdt_int : IntegrableOn (fun v : ℝ => v * g v * dt v) (Q n) volume := by
      apply intOn_Q_ae n
      · dsimp [g]
        fun_prop
      · refine ⟨M * Bd, ?_⟩
        refine (hQmem_ae.and hdt_abs_ae).mono ?_
        rintro v ⟨hvQ, hdv⟩
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        have hgv := hM n v
        have hprod : |v * g v * dt v| = |v| * |g v| * |dt v| := by
          simp only [abs_mul]
        rw [hprod]
        have hGnonneg : 0 ≤ M := hMnonneg
        calc
          |v| * |g v| * |dt v| ≤ 1 * M * Bd := by
            have h1 : |v| * |g v| ≤ 1 * M :=
              mul_le_mul hv_abs hgv (abs_nonneg _) zero_le_one
            exact mul_le_mul h1 hdv (abs_nonneg _) (mul_nonneg zero_le_one hGnonneg)
          _ = M * Bd := by ring
    let I_gdt : ℝ := ∫ v in Q n, g v * dt v
    let I_ugdt : ℝ := ∫ v in Q n, v * g v * dt v
    have hI_gdt_eq : I_gdt = ∫ v in Q n, g v * (dt v - ff) := by
      have hsub := integral_sub hgdt_int hgff_int
      have hcongr : ∫ v in Q n, (g v * dt v - g v * ff) =
          ∫ v in Q n, g v * (dt v - ff) := by
        apply setIntegral_congr_fun (hQ_meas n)
        intro v hv
        ring
      have hgzero : ∫ v in Q n, g v = 0 := by
        simpa [g] using hG_int_Q n hn
      have hgffzero : ∫ v in Q n, g v * ff = 0 := by
        rw [MeasureTheory.integral_mul_const, hgzero, zero_mul]
      rw [hcongr, hgffzero, sub_zero] at hsub
      exact hsub.symm
    have hI_gdt_bound : |I_gdt| ≤ 2 * (M * C0 * H) := by
      rw [hI_gdt_eq]
      have hCnonneg : 0 ≤ M * C0 * H := by
        have hHnonneg : 0 ≤ H := le_of_lt (hh_pos n)
        positivity
      apply abs_integral_le_two_Q_ae n (fun v : ℝ => g v * (dt v - ff)) (M * C0 * H) hCnonneg
      refine hdt_bound_ae.mono ?_
      intro v hdv
      rw [abs_mul]
      have hmul := mul_le_mul (hM n v) hdv (abs_nonneg _) hMnonneg
      calc
        |g v| * |dt v - ff| ≤ M * (C0 * H) := hmul
        _ = M * C0 * H := by ring
    have hI_ugdt_bound : |I_ugdt| ≤ 2 * (M * Bd) := by
      have hCnonneg : 0 ≤ M * Bd := mul_nonneg hMnonneg (by dsimp [Bd]; positivity)
      apply abs_integral_le_two_Q_ae n (fun v : ℝ => v * g v * dt v) (M * Bd) hCnonneg
      refine (hQmem_ae.and hdt_abs_ae).mono ?_
      rintro v ⟨hvQ, hdv⟩
      have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
      have hprod : |v * g v * dt v| = |v| * |g v| * |dt v| := by
        simp only [abs_mul]
      rw [hprod]
      have h1 : |v| * |g v| ≤ 1 * M :=
        mul_le_mul hv_abs (hM n v) (abs_nonneg _) zero_le_one
      have h2 : |v| * |g v| * |dt v| ≤ 1 * M * Bd :=
        mul_le_mul h1 hdv (abs_nonneg _) (mul_nonneg zero_le_one hMnonneg)
      simpa using h2
    have hA0_le_Aabs : |A0| ≤ Aabs := by
      dsimp [A0, Aabs, aa, aConst, F]
      rw [abs_mul]
      have h1 : |1 - Statlib.StatFoundation.Convergence.populationCDF ν x| ≤
          1 + |Statlib.StatFoundation.Convergence.populationCDF ν x| := by
        have h := abs_sub (1 : ℝ) (Statlib.StatFoundation.Convergence.populationCDF ν x)
        simpa using h
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    let J1 : ℝ := ∫ u in Q n, (∫ v in Q n, E1 u v)
    have hJ1_eq : J1 = A0 * I_gdt ^ 2 := by
      have hinner : ∀ u : ℝ, ∫ v in Q n, E1 u v =
          (A0 * g u * dt u) * I_gdt := by
        intro u
        have hcongr : ∫ v in Q n, E1 u v =
            ∫ v in Q n, (A0 * g u * dt u) * (g v * dt v) := by
          apply setIntegral_congr_fun (hQ_meas n)
          intro v hv
          dsimp [E1]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul]
      calc
        J1 = ∫ u in Q n, (A0 * g u * dt u) * I_gdt := by
          apply setIntegral_congr_fun (hQ_meas n)
          intro u hu
          exact hinner u
        _ = ∫ u in Q n, (A0 * I_gdt) * (g u * dt u) := by
          apply setIntegral_congr_fun (hQ_meas n)
          intro u hu
          ring
        _ = (A0 * I_gdt) * (∫ u in Q n, g u * dt u) := by
          rw [MeasureTheory.integral_const_mul]
        _ = A0 * I_gdt ^ 2 := by ring
    have hJ1_bound : |J1| ≤ 4 * Aabs * M ^ 2 * C0 ^ 2 * H ^ 2 := by
      rw [hJ1_eq]
      have hHnonneg : 0 ≤ H := le_of_lt (hh_pos n)
      let X : ℝ := 2 * (M * C0 * H)
      have hIbound : |I_gdt| ≤ X := hI_gdt_bound
      have hXnonneg : 0 ≤ X := by dsimp [X]; positivity
      have hsqmul := mul_le_mul hIbound hIbound (abs_nonneg I_gdt) hXnonneg
      have hsq : |I_gdt| ^ 2 ≤ X ^ 2 := by
        simpa [pow_two] using hsqmul
      have hAabs_nonneg : 0 ≤ Aabs := by dsimp [Aabs]; positivity
      have hprod : |A0 * I_gdt ^ 2| = |A0| * |I_gdt| ^ 2 := by
        rw [abs_mul, abs_pow]
      rw [hprod]
      have hmul := mul_le_mul hA0_le_Aabs hsq (by positivity) hAabs_nonneg
      calc
        |A0| * |I_gdt| ^ 2 ≤ Aabs * X ^ 2 := hmul
        _ = 4 * Aabs * M ^ 2 * C0 ^ 2 * H ^ 2 := by dsimp [X]; ring
    let C2 : ℝ := -(H * ff * aa)
    let J2 : ℝ := ∫ u in Q n, (∫ v in Q n, E2 u v)
    have hJ2_eq : J2 = C2 * (2 * I_gdt * I_ugdt) := by
      have hinner : ∀ u : ℝ, ∫ v in Q n, E2 u v =
          C2 * ((u * g u * dt u) * I_gdt + (g u * dt u) * I_ugdt) := by
        intro u
        have hcongr : ∫ v in Q n, E2 u v =
            ∫ v in Q n, C2 * (((u * g u * dt u) * (g v * dt v)) +
              ((g u * dt u) * (v * g v * dt v))) := by
          apply setIntegral_congr_fun (hQ_meas n)
          intro v hv
          dsimp [E2, C2]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul]
        have hint1 : IntegrableOn (fun v : ℝ => (u * g u * dt u) * (g v * dt v))
            (Q n) volume := hgdt_int.const_mul (u * g u * dt u)
        have hint2 : IntegrableOn (fun v : ℝ => (g u * dt u) * (v * g v * dt v))
            (Q n) volume := hugdt_int.const_mul (g u * dt u)
        rw [integral_add hint1 hint2]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hout1 : IntegrableOn (fun u : ℝ => (u * g u * dt u) * I_gdt)
          (Q n) volume := hugdt_int.mul_const I_gdt
      have hout2 : IntegrableOn (fun u : ℝ => (g u * dt u) * I_ugdt)
          (Q n) volume := hgdt_int.mul_const I_ugdt
      calc
        J2 = ∫ u in Q n,
            C2 * ((u * g u * dt u) * I_gdt + (g u * dt u) * I_ugdt) := by
          apply setIntegral_congr_fun (hQ_meas n)
          intro u hu
          exact hinner u
        _ = C2 * (∫ u in Q n,
            ((u * g u * dt u) * I_gdt + (g u * dt u) * I_ugdt)) := by
          rw [MeasureTheory.integral_const_mul]
        _ = C2 * ((∫ u in Q n, (u * g u * dt u) * I_gdt) +
              (∫ u in Q n, (g u * dt u) * I_ugdt)) := by
          rw [integral_add hout1 hout2]
        _ = C2 * (I_ugdt * I_gdt + I_gdt * I_ugdt) := by
          have h1 : ∫ u in Q n, (u * g u * dt u) * I_gdt = I_ugdt * I_gdt := by
            rw [MeasureTheory.integral_mul_const]
          have h2 : ∫ u in Q n, (g u * dt u) * I_ugdt = I_gdt * I_ugdt := by
            rw [MeasureTheory.integral_mul_const]
          rw [h1, h2]
        _ = C2 * (2 * I_gdt * I_ugdt) := by ring
    have hJ2_bound : |J2| ≤ 8 * |ff| * |aa| * M ^ 2 * Bd * C0 * H ^ 2 := by
      rw [hJ2_eq]
      let X1 : ℝ := 2 * (M * C0 * H)
      let X2 : ℝ := 2 * (M * Bd)
      have hHnonneg : 0 ≤ H := le_of_lt (hh_pos n)
      have hI1 : |I_gdt| ≤ X1 := hI_gdt_bound
      have hI2 : |I_ugdt| ≤ X2 := hI_ugdt_bound
      have hX1nonneg : 0 ≤ X1 := by dsimp [X1]; positivity
      have hX2nonneg : 0 ≤ X2 := by dsimp [X2]; positivity
      have hprodI : |I_gdt| * |I_ugdt| ≤ X1 * X2 :=
        mul_le_mul hI1 hI2 (abs_nonneg _) hX1nonneg
      have hC2abs : |C2| = H * |ff| * |aa| := by
        dsimp [C2]
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hh_pos n)]
      have htwo_abs : |2 * I_gdt * I_ugdt| = 2 * |I_gdt| * |I_ugdt| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hprod : |C2 * (2 * I_gdt * I_ugdt)| =
          |C2| * (2 * |I_gdt| * |I_ugdt|) := by
        rw [abs_mul, htwo_abs]
      rw [hprod, hC2abs]
      have hstep : 2 * |I_gdt| * |I_ugdt| ≤ 2 * (X1 * X2) := by
        have h := mul_le_mul_of_nonneg_left hprodI (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith
      have hHnonneg : 0 ≤ H := le_of_lt (hh_pos n)
      have hpref_nonneg : 0 ≤ H * |ff| * |aa| := by positivity
      have hm := mul_le_mul_of_nonneg_left hstep hpref_nonneg
      calc
        H * |ff| * |aa| * (2 * |I_gdt| * |I_ugdt|)
            ≤ H * |ff| * |aa| * (2 * (X1 * X2)) := hm
        _ = 8 * |ff| * |aa| * M ^ 2 * Bd * C0 * H ^ 2 := by
          dsimp [X1, X2]
          ring
    let C34 : ℝ := (CR * BD + |ff| * CE) * M ^ 2
    have hC34_nonneg : 0 ≤ C34 := by
      dsimp [C34, CR, BD, Bd, CE]
      positivity
    have hJ34_bound :
        |∫ u in Q n, (∫ v in Q n, E34 u v)| ≤ 4 * C34 * H ^ 2 := by
      have hHnonneg : 0 ≤ H := le_of_lt (hh_pos n)
      have hInnerAE : ∀ᵐ u ∂(volume.restrict (Q n)),
          |∫ v in Q n, E34 u v| ≤ 2 * (C34 * H ^ 2) := by
        refine (hQmem_ae.and (hdt_bound_ae.and hdt_abs_ae)).mono ?_
        rintro u ⟨huQ, hdu_diff, hdu_abs⟩
        have hCnonneg : 0 ≤ C34 * H ^ 2 := by positivity
        apply abs_integral_le_two_Q_ae n (fun v : ℝ => E34 u v) (C34 * H ^ 2) hCnonneg
        refine (hQmem_ae.and (hdt_bound_ae.and hdt_abs_ae)).mono ?_
        rintro v ⟨hvQ, hdv_diff, hdv_abs⟩
        have hRuv : |Rfun u v| ≤ CR * H ^ 2 := by
          have h := hR_bound n hn u v huQ hvQ
          simpa [Rfun, A0, aa, ff, phi, H] using h
        have hu_abs : |u| ≤ 1 := abs_le.mpr huQ.2
        have hv_abs : |v| ≤ 1 := abs_le.mpr hvQ.2
        have hmin_abs : |min u v| ≤ 1 := by
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv]; exact hu_abs
          · rw [min_eq_right hvu]; exact hv_abs
        have hgu := hM n u
        have hgv := hM n v
        have hE3 : |E3 u v| ≤ CR * BD * M ^ 2 * H ^ 2 := by
          have hprod : |E3 u v| =
              |Rfun u v| * |g u| * |g v| * |dt u| * |dt v| := by
            dsimp [E3]
            simp only [abs_mul]
          rw [hprod]
          have hGuDu : |g u| * |dt u| ≤ M * Bd :=
            mul_le_mul hgu hdu_abs (abs_nonneg _) hMnonneg
          have hGvDv : |g v| * |dt v| ≤ M * Bd :=
            mul_le_mul hgv hdv_abs (abs_nonneg _) hMnonneg
          have hAB : |Rfun u v| * (|g u| * |dt u|) ≤ (CR * H ^ 2) * (M * Bd) :=
            mul_le_mul hRuv hGuDu (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (by dsimp [CR]; positivity)
          have hright_nonneg : 0 ≤ |g v| * |dt v| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc
            |Rfun u v| * |g u| * |g v| * |dt u| * |dt v|
                = (|Rfun u v| * (|g u| * |dt u|)) * (|g v| * |dt v|) := by ring
            _ ≤ ((CR * H ^ 2) * (M * Bd)) * (M * Bd) :=
                mul_le_mul hAB hGvDv hright_nonneg
                  (mul_nonneg (by dsimp [CR]; positivity) (mul_nonneg hMnonneg (by dsimp [Bd]; positivity)))
            _ = CR * BD * M ^ 2 * H ^ 2 := by dsimp [BD]; ring
        have hDsub : |dt u * dt v - ff ^ 2| ≤ CE * H := by
          have heq : dt u * dt v - ff ^ 2 = (dt u - ff) * dt v + ff * (dt v - ff) := by
            ring
          rw [heq]
          have htri := abs_add_le ((dt u - ff) * dt v) (ff * (dt v - ff))
          have h1 : |(dt u - ff) * dt v| ≤ (C0 * H) * Bd := by
            rw [abs_mul]
            exact mul_le_mul hdu_diff hdv_abs (abs_nonneg _)
              (mul_nonneg hC0nonneg hHnonneg)
          have h2 : |ff * (dt v - ff)| ≤ |ff| * (C0 * H) := by
            rw [abs_mul]
            exact mul_le_mul (le_refl |ff|) hdv_diff (abs_nonneg _) (abs_nonneg _)
          calc
            |(dt u - ff) * dt v + ff * (dt v - ff)|
                ≤ |(dt u - ff) * dt v| + |ff * (dt v - ff)| := htri
            _ ≤ (C0 * H) * Bd + |ff| * (C0 * H) := by linarith
            _ = CE * H := by dsimp [CE, Bd]; ring
        have hE4 : |E4 u v| ≤ |ff| * CE * M ^ 2 * H ^ 2 := by
          have hprod : |E4 u v| =
              |H * ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v| := by
            dsimp [E4]
            simp only [abs_mul]
          rw [hprod]
          have hHff : |H * ff| = H * |ff| := by
            rw [abs_mul, abs_of_pos (hh_pos n)]
          rw [hHff]
          have hmin_part : H * |ff| * |min u v| ≤ H * |ff| * 1 :=
            mul_le_mul_of_nonneg_left hmin_abs (mul_nonneg hHnonneg (abs_nonneg _))
          have hDpart : H * |ff| * |min u v| * |dt u * dt v - ff ^ 2| ≤
              H * |ff| * 1 * (CE * H) :=
            mul_le_mul hmin_part hDsub (abs_nonneg _)
              (mul_nonneg (mul_nonneg hHnonneg (abs_nonneg _)) zero_le_one)
          have hGprod : |g u| * |g v| ≤ M * M :=
            mul_le_mul hgu hgv (abs_nonneg _) hMnonneg
          calc
            H * |ff| * |min u v| * |dt u * dt v - ff ^ 2| * |g u| * |g v|
                = (H * |ff| * |min u v| * |dt u * dt v - ff ^ 2|) * (|g u| * |g v|) := by ring
            _ ≤ (H * |ff| * 1 * (CE * H)) * (M * M) :=
                mul_le_mul hDpart hGprod
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg (mul_nonneg (mul_nonneg hHnonneg (abs_nonneg _)) zero_le_one)
                    (mul_nonneg (by dsimp [CE]; positivity) hHnonneg))
            _ = |ff| * CE * M ^ 2 * H ^ 2 := by ring
        have hsum := abs_add_le (E3 u v) (E4 u v)
        dsimp [E34]
        dsimp [C34]
        have hsum_target :
            (CR * BD + |ff| * CE) * M ^ 2 * H ^ 2 =
              CR * BD * M ^ 2 * H ^ 2 + |ff| * CE * M ^ 2 * H ^ 2 := by ring
        rw [hsum_target]
        linarith
      have hBnonneg : 0 ≤ 2 * (C34 * H ^ 2) := by positivity
      have h := abs_integral_le_two_Q_ae n
        (fun u : ℝ => ∫ v in Q n, E34 u v) (2 * (C34 * H ^ 2)) hBnonneg hInnerAE
      have htarget : 2 * (2 * (C34 * H ^ 2)) = 4 * C34 * H ^ 2 := by ring
      simpa [htarget] using h
    let J34 : ℝ := ∫ u in Q n, (∫ v in Q n, E34 u v)
    have hEsum_outer_int :
        IntegrableOn (fun u : ℝ => ∫ v in Q n, (E1 u v + E2 u v + E34 u v))
          (Q n) volume := by
      have hEq : (fun u : ℝ =>
            (∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v) +
              (∫ v in Q n, E34 u v)) =ᵐ[volume.restrict (Q n)]
          (fun u : ℝ => ∫ v in Q n, (E1 u v + E2 u v + E34 u v)) := by
        change ∀ᵐ u ∂(volume.restrict (Q n)),
          ((∫ v in Q n, E1 u v) + (∫ v in Q n, E2 u v) +
              (∫ v in Q n, E34 u v)) =
            (∫ v in Q n, (E1 u v + E2 u v + E34 u v))
        rw [MeasureTheory.ae_restrict_iff' (hQ_meas n)]
        exact Filter.Eventually.of_forall (fun u hu => (hinner_split u hu).symm)
      exact (hE12_outer_int.add hE34_outer_int).congr hEq
    have hpoint_rearr : ∀ u v : ℝ,
        H ^ 2 * Kactual_t u v =
          H ^ 3 * ff ^ 3 * Ktarget u v + H ^ 2 * (E1 u v + E2 u v + E34 u v) := by
      intro u v
      have h := hpoint_identity u v
      linarith
    have hKa_scaled_pull :
        H ^ 2 * (∫ u in Q n, (∫ v in Q n, Kactual_t u v)) =
          ∫ u in Q n, (∫ v in Q n, H ^ 2 * Kactual_t u v) := by
      rw [← MeasureTheory.integral_const_mul]
      apply setIntegral_congr_fun (hQ_meas n)
      intro u hu
      exact (MeasureTheory.integral_const_mul (H ^ 2)
        (fun v : ℝ => Kactual_t u v)).symm
    have hstep1 :
        (∫ u in Q n, (∫ v in Q n, H ^ 2 * Kactual_t u v)) =
          ∫ u in Q n,
            ((H ^ 3 * ff ^ 3) * (∫ v in Q n, Ktarget u v) +
              H ^ 2 * (∫ v in Q n, (E1 u v + E2 u v + E34 u v))) := by
      apply setIntegral_congr_fun (hQ_meas n)
      intro u hu
      dsimp only
      have hcongr : (∫ v in Q n, H ^ 2 * Kactual_t u v) =
          ∫ v in Q n,
            (H ^ 3 * ff ^ 3 * Ktarget u v +
              H ^ 2 * (E1 u v + E2 u v + E34 u v)) := by
        apply setIntegral_congr_fun (hQ_meas n)
        intro v hv
        exact hpoint_rearr u v
      rw [hcongr]
      have hKt_scaled : IntegrableOn (fun v : ℝ => H ^ 3 * ff ^ 3 * Ktarget u v)
          (Q n) volume := (hKtarget_v_int u hu).const_mul (H ^ 3 * ff ^ 3)
      have hsum_v_int : IntegrableOn
          (fun v : ℝ => E1 u v + E2 u v + E34 u v) (Q n) volume :=
        ((hE1_v_int u hu).add (hE2_v_int u hu)).add (hE34_v_int u hu)
      have hsum_scaled : IntegrableOn
          (fun v : ℝ => H ^ 2 * (E1 u v + E2 u v + E34 u v)) (Q n) volume :=
        hsum_v_int.const_mul (H ^ 2)
      rw [integral_add hKt_scaled hsum_scaled]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hEqPlus :
        H ^ 2 * (∫ u in Q n, (∫ v in Q n, Kactual_t u v)) =
          H ^ 3 * ff ^ 3 * (∫ u in Q n, (∫ v in Q n, Ktarget u v)) +
            H ^ 2 * (J1 + J2 + J34) := by
      have hKt_outer_scaled : IntegrableOn
          (fun u : ℝ => (H ^ 3 * ff ^ 3) * (∫ v in Q n, Ktarget u v))
          (Q n) volume := hKtarget_outer_int.const_mul (H ^ 3 * ff ^ 3)
      have hE_outer_scaled : IntegrableOn
          (fun u : ℝ => H ^ 2 * (∫ v in Q n, (E1 u v + E2 u v + E34 u v)))
          (Q n) volume := hEsum_outer_int.const_mul (H ^ 2)
      calc
        H ^ 2 * (∫ u in Q n, (∫ v in Q n, Kactual_t u v))
            = ∫ u in Q n, (∫ v in Q n, H ^ 2 * Kactual_t u v) := hKa_scaled_pull
        _ = ∫ u in Q n,
              ((H ^ 3 * ff ^ 3) * (∫ v in Q n, Ktarget u v) +
                H ^ 2 * (∫ v in Q n, (E1 u v + E2 u v + E34 u v))) := hstep1
        _ = (∫ u in Q n,
              (H ^ 3 * ff ^ 3) * (∫ v in Q n, Ktarget u v)) +
              (∫ u in Q n,
                H ^ 2 * (∫ v in Q n, (E1 u v + E2 u v + E34 u v))) := by
              rw [integral_add hKt_outer_scaled hE_outer_scaled]
        _ = (H ^ 3 * ff ^ 3) *
              (∫ u in Q n, (∫ v in Q n, Ktarget u v)) +
              H ^ 2 *
                (∫ u in Q n, (∫ v in Q n, (E1 u v + E2 u v + E34 u v))) := by
              rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        _ = (H ^ 3 * ff ^ 3) *
              (∫ u in Q n, (∫ v in Q n, Ktarget u v)) +
              H ^ 2 * (J1 + J2 + J34) := by
              rw [hdouble_sum_split]
    have hdiff_eq :
        H ^ 2 * (∫ u in Q n, (∫ v in Q n, Kactual_t u v)) -
            H ^ 3 * ff ^ 3 * (∫ u in Q n, (∫ v in Q n, Ktarget u v)) =
          H ^ 2 * (J1 + J2 + J34) := by
      linarith
    have hsum_bounds : |J1 + J2 + J34| ≤ Cbound * H ^ 2 := by
      have htri1 := abs_add_le (J1 + J2) J34
      have htri2 := abs_add_le J1 J2
      have hJ34' : |J34| ≤ 4 * C34 * H ^ 2 := hJ34_bound
      have hsum_le : |J1 + J2 + J34| ≤
          |J1| + |J2| + |J34| := by linarith
      have hsum_ub : |J1| + |J2| + |J34| ≤
          (4 * Aabs * M ^ 2 * C0 ^ 2 * H ^ 2) +
            (8 * |ff| * |aa| * M ^ 2 * Bd * C0 * H ^ 2) +
              (4 * C34 * H ^ 2) := by linarith
      have hEqBound :
          (4 * Aabs * M ^ 2 * C0 ^ 2 * H ^ 2) +
              (8 * |ff| * |aa| * M ^ 2 * Bd * C0 * H ^ 2) +
                (4 * C34 * H ^ 2) = Cbound * H ^ 2 := by
        dsimp [Cbound, C34]
        ring
      linarith
    have hActFinal :
        (∫ u in U, (∫ v in U,
          g u * g v * (phi (min u v) - phi u * phi v) * dphi u * dphi v)) =
          ∫ u in Q n, (∫ v in Q n, Kactual_t u v) := hdouble_actual
    have hTargetFinal :
        (∫ u in U, (∫ v in U, min u v * g u * g v)) =
          ∫ u in Q n, (∫ v in Q n, Ktarget u v) := hdouble_target
    change |H ^ 2 *
          (∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n),
              G n u * G n v *
                (Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
                  Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
                  Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v)) *
                densityAt ν (x + h n * u) *
                densityAt ν (x + h n * v))) -
        H ^ 3 * ff ^ 3 *
          (∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n), min u v * G n u * G n v))|
      ≤ Cbound * H ^ 4
    have hOrigAct :
        (∫ u in scaledSupport ν x (h n),
          (∫ v in scaledSupport ν x (h n),
            G n u * G n v *
              (Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
                Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
                Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v)) *
              densityAt ν (x + h n * u) *
              densityAt ν (x + h n * v))) =
          ∫ u in Q n, (∫ v in Q n, Kactual_t u v) := by
      simpa [U, g, phi, dphi, H] using hdouble_actual
    have hOrigTarget :
        (∫ u in scaledSupport ν x (h n),
          (∫ v in scaledSupport ν x (h n), min u v * G n u * G n v)) =
          ∫ u in Q n, (∫ v in Q n, Ktarget u v) := by
      simpa [U, g, H] using hdouble_target
    rw [hOrigAct, hOrigTarget, hdiff_eq]
    have hH2nonneg : 0 ≤ H ^ 2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg hH2nonneg]
    have hmul := mul_le_mul_of_nonneg_left hsum_bounds hH2nonneg
    calc
      H ^ 2 * |J1 + J2 + J34| ≤ H ^ 2 * (Cbound * H ^ 2) := hmul
      _ = Cbound * H ^ 4 := by ring
  refine ⟨N, Cbound, hCbound_nonneg, ?_⟩
  intro n hn
  exact hbound_each n hn
  /- @proof-region region.target-node.session.32cdf78b3ab7a6b9 end -/

end Statlib.Imported

