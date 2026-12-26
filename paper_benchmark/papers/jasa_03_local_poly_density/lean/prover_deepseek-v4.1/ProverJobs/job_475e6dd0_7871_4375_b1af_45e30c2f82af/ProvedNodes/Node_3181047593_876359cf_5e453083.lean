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
theorem cdf_double_integral_scaled_density_change_876359cf : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (G : ℕ → ℝ → ℝ)
    (hG_meas : ∀ n : ℕ, Measurable (G n))
    (hG_bound : ∃ M : ℝ, ∀ (n : ℕ) (u : ℝ), |G n u| ≤ M)
    (hG_support : ∀ (n : ℕ) (u : ℝ), u ∉ Set.Icc (-1 : ℝ) 1 → G n u = 0),
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ y : ℝ, Integrable (fun z : ℝ =>
        G n ((y - x) / h n) * G n ((z - x) / h n) *
          (Statlib.StatFoundation.Convergence.populationCDF ν (min y z) -
            Statlib.StatFoundation.Convergence.populationCDF ν y *
              Statlib.StatFoundation.Convergence.populationCDF ν z)) ν) ∧
      Integrable (fun y : ℝ =>
        ∫ z : ℝ,
          G n ((y - x) / h n) * G n ((z - x) / h n) *
            (Statlib.StatFoundation.Convergence.populationCDF ν (min y z) -
              Statlib.StatFoundation.Convergence.populationCDF ν y *
                Statlib.StatFoundation.Convergence.populationCDF ν z) ∂ν) ν ∧
      (∫ y : ℝ,
          (∫ z : ℝ,
            G n ((y - x) / h n) * G n ((z - x) / h n) *
              (Statlib.StatFoundation.Convergence.populationCDF ν (min y z) -
                Statlib.StatFoundation.Convergence.populationCDF ν y *
                  Statlib.StatFoundation.Convergence.populationCDF ν z) ∂ν) ∂ν
        = (h n) ^ 2 *
          ∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n),
              G n u * G n v *
                (Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * (min u v)) -
                  Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * u) *
                  Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * v)) *
                densityAt ν (x + h n * u) *
                densityAt ν (x + h n * v) ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ)) := by
  /- @proof-region region.target-node.session.b24b4033d20b8bda begin -/
  intro ν _ p hp x hx_support h_support_smooth hF_cont hf_pos h hh_pos hh_zero G hG_meas hG_bound hG_support
  obtain ⟨δ', hδ'pos, C, hCnonneg, h_rep, h_lip⟩ :=
    local_support_density_and_taylor_8956dbcd ν p hp x hx_support h_support_smooth hF_cont hf_pos
  have hδ_ev : ∀ᶠ n : ℕ in Filter.atTop, h n < δ' :=
    hh_zero.eventually (Iio_mem_nhds hδ'pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hδ_ev
  refine ⟨N, ?_⟩
  intro n hn
  have hd_zero : ∀ y : ℝ, y ∉ MeasureTheory.Measure.support ν → densityAt ν y = 0 := by
    intro y hy
    have hSclosed : IsClosed (MeasureTheory.Measure.support ν) :=
      MeasureTheory.Measure.isClosed_support
    have hyc : y ∉ closure (MeasureTheory.Measure.support ν) := by
      simpa [hSclosed.closure_eq] using hy
    rw [densityAt, iteratedDerivWithin_one]
    exact derivWithin_zero_of_notMem_closure hyc
  have hhn_pos : 0 < h n := hh_pos n
  have hhn_lt : h n < δ' := hN n hn
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let J : Set ℝ := Set.Ioo (x - δ') (x + δ')
  have hF_bounds : ∀ t : ℝ, 0 ≤ F t ∧ F t ≤ 1 := by
    intro t
    dsimp [F, Statlib.StatFoundation.Convergence.populationCDF]
    exact ⟨MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩
  have hquot_out : ∀ y : ℝ, y ∉ J → (y - x) / h n ∉ Set.Icc (-1 : ℝ) 1 := by
    intro y hyJ hmem
    have habs_le : |(y - x) / h n| ≤ 1 := abs_le.mpr hmem
    rw [abs_div, abs_of_pos hhn_pos] at habs_le
    have h1 : |y - x| ≤ h n := by
      simpa using (div_le_iff₀ hhn_pos).mp habs_le
    have hlt : |y - x| < δ' := lt_of_le_of_lt h1 hhn_lt
    rw [abs_lt] at hlt
    exact hyJ ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := hG_bound
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  let B : ℝ := M ^ 2
  have hB_nonneg : 0 ≤ B := sq_nonneg M
  have hkernel_bound : ∀ y z : ℝ,
      |G n ((y - x) / h n) * G n ((z - x) / h n) *
        (F (min y z) - F y * F z)| ≤ B := by
    intro y z
    have hF1 := hF_bounds (min y z)
    have hFy := hF_bounds y
    have hFz := hF_bounds z
    have hfac : |F (min y z) - F y * F z| ≤ 1 := by
      have hmul0 : 0 ≤ F y * F z := mul_nonneg hFy.1 hFz.1
      have hmul1 : F y * F z ≤ 1 := by nlinarith [hFy.1, hFy.2, hFz.1, hFz.2]
      apply abs_le.mpr
      constructor <;> linarith [hF1.1, hF1.2]
    calc
      |G n ((y - x) / h n) * G n ((z - x) / h n) *
          (F (min y z) - F y * F z)|
          = |G n ((y - x) / h n)| * |G n ((z - x) / h n)| *
              |F (min y z) - F y * F z| := by rw [abs_mul, abs_mul]
      _ ≤ M * M * 1 := by
        gcongr
        · exact hM n ((y - x) / h n)
        · exact hM n ((z - x) / h n)
      _ = B := by ring
  have hK_meas : Measurable (Function.uncurry fun y z : ℝ =>
      G n ((y - x) / h n) * G n ((z - x) / h n) *
        (F (min y z) - F y * F z)) := by
    unfold Function.uncurry
    measurability
  let K : ℝ → ℝ → ℝ := fun y z =>
    G n ((y - x) / h n) * G n ((z - x) / h n) *
      (F (min y z) - F y * F z)
  have hK_meas' : Measurable (Function.uncurry K) := hK_meas
  have hinner_integrable : ∀ y : ℝ, Integrable (fun z : ℝ => K y z) ν := by
    intro y
    have hmeas_y : Measurable (fun z : ℝ => K y z) := by
      dsimp [K]
      measurability
    exact MeasureTheory.Integrable.of_bound hmeas_y.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs, K] using hkernel_bound y z)
  let ψ : ℝ → ℝ := fun y => ∫ z : ℝ, K y z ∂ν
  have hψ_strong : StronglyMeasurable ψ := by
    dsimp [ψ]
    exact MeasureTheory.StronglyMeasurable.integral_prod_right hK_meas'.stronglyMeasurable
  have hψ_meas : Measurable ψ := hψ_strong.measurable
  have hψ_bound : ∀ y : ℝ, |ψ y| ≤ B := by
    intro y
    have h1 : ‖∫ z : ℝ, K y z ∂ν‖ ≤ ∫ z : ℝ, ‖K y z‖ ∂ν :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h2 : ∫ z : ℝ, ‖K y z‖ ∂ν ≤ ∫ _z : ℝ, B ∂ν := by
      refine MeasureTheory.integral_mono (hinner_integrable y).norm (integrable_const B) ?_
      intro z
      simpa [Real.norm_eq_abs, K] using hkernel_bound y z
    have h3 : ∫ _z : ℝ, B ∂ν = B := by
      simp [MeasureTheory.integral_const]
    have h4 : ‖ψ y‖ ≤ B := by
      dsimp [ψ]
      exact h1.trans (h2.trans (le_of_eq h3))
    simpa [Real.norm_eq_abs] using h4
  have hψ_supp : ∀ y : ℝ, y ∉ J → ψ y = 0 := by
    intro y hyJ
    have hg0 : G n ((y - x) / h n) = 0 := hG_support n _ (hquot_out y hyJ)
    dsimp [ψ, K]
    simp [hg0]
  have hinner_rep : ∀ y : ℝ,
      ψ y = ∫ z : ℝ, K y z * densityAt ν z ∂(volume : Measure ℝ) := by
    intro y
    have hmeas_y : Measurable (fun z : ℝ => K y z) := by
      dsimp [K]
      measurability
    exact h_rep (fun z : ℝ => K y z) hmeas_y ⟨B, fun z => hkernel_bound y z⟩
      (by
        intro z hzJ
        have hg0 : G n ((z - x) / h n) = 0 := hG_support n _ (hquot_out z hzJ)
        dsimp [K]
        simp [hg0])
  have houter_rep : ∫ y : ℝ, ψ y ∂ν =
      ∫ y : ℝ, ψ y * densityAt ν y ∂(volume : Measure ℝ) :=
    h_rep ψ hψ_meas ⟨B, hψ_bound⟩ hψ_supp
  have hψ_integrable : Integrable ψ ν := by
    exact MeasureTheory.Integrable.of_bound hψ_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hψ_bound y)
  have h_integrability :
      (∀ y : ℝ, Integrable (fun z : ℝ => K y z) ν) ∧
        Integrable (fun y : ℝ => ∫ z : ℝ, K y z ∂ν) ν :=
    ⟨hinner_integrable, hψ_integrable⟩
  have hSclosed : IsClosed S := MeasureTheory.Measure.isClosed_support
  have hscaled_meas : MeasurableSet (scaledSupport ν x (h n)) := by
    dsimp [scaledSupport, S]
    exact MeasureTheory.Measure.isClosed_support.measurableSet.preimage
      (continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hquot_out_Icc : ∀ y : ℝ,
      y ∉ Set.Icc (x - h n) (x + h n) → (y - x) / h n ∉ Set.Icc (-1 : ℝ) 1 := by
    intro y hy hmem
    have habs_le : |(y - x) / h n| ≤ 1 := abs_le.mpr hmem
    rw [abs_div, abs_of_pos hhn_pos] at habs_le
    have h1 : |y - x| ≤ h n := by
      simpa using (div_le_iff₀ hhn_pos).mp habs_le
    rw [abs_le] at h1
    exact hy ⟨by linarith, by linarith⟩
  have hscale_support : ∀ (Q : ℝ → ℝ),
      (∀ y : ℝ, y ∉ Set.Icc (x - h n) (x + h n) → Q y = 0) →
      ∫ y : ℝ, Q y ∂(volume : Measure ℝ) =
        h n * ∫ u in (-1 : ℝ)..1, Q (x + h n * u) := by
    intro Q hQ
    have hQind : Q = (Set.Icc (x - h n) (x + h n)).indicator Q := by
      funext y
      by_cases hy : y ∈ Set.Icc (x - h n) (x + h n)
      · simp [Set.indicator, hy]
      · simp [Set.indicator, hy, hQ y hy]
    have h1 : ∫ y : ℝ, Q y ∂(volume : Measure ℝ) =
        ∫ y in (x - h n)..(x + h n), Q y ∂(volume : Measure ℝ) := by
      calc
        ∫ y : ℝ, Q y ∂(volume : Measure ℝ) =
            ∫ y : ℝ, (Set.Icc (x - h n) (x + h n)).indicator Q y ∂(volume : Measure ℝ) :=
          congrArg (fun g : ℝ → ℝ => ∫ y : ℝ, g y ∂(volume : Measure ℝ)) hQind
        _ = ∫ y in Set.Icc (x - h n) (x + h n), Q y ∂(volume : Measure ℝ) :=
          MeasureTheory.integral_indicator measurableSet_Icc
        _ = ∫ y in Set.Ioc (x - h n) (x + h n), Q y ∂(volume : Measure ℝ) :=
          MeasureTheory.integral_Icc_eq_integral_Ioc
        _ = ∫ y in (x - h n)..(x + h n), Q y ∂(volume : Measure ℝ) := by
          rw [intervalIntegral.integral_of_le (μ := (volume : Measure ℝ)) (f := Q)
            (a := x - h n) (b := x + h n) (by linarith : x - h n ≤ x + h n)]
    calc
      ∫ y : ℝ, Q y ∂(volume : Measure ℝ) =
          ∫ y in (x - h n)..(x + h n), Q y ∂(volume : Measure ℝ) := h1
      _ = h n * ∫ u in (-1 : ℝ)..1, Q (h n * u + x) := by
        have hcomp := intervalIntegral.mul_integral_comp_mul_add
          (a := (-1 : ℝ)) (b := 1) (f := Q) (h n) x
        have hcomp' : h n * ∫ u in (-1 : ℝ)..1, Q (h n * u + x) =
            ∫ y in (x - h n)..(x + h n), Q y := by
          have hleft : h n * (-1) + x = x - h n := by ring
          have hright : h n * 1 + x = x + h n := by ring
          rw [← hleft, ← hright]
          exact hcomp
        rw [← hcomp']
      _ = h n * ∫ u in (-1 : ℝ)..1, Q (x + h n * u) := by
        congr 2
        funext u
        ring
  have hinterval_eq_restricted : ∀ (Q : ℝ → ℝ),
      (∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → Q u = 0) →
      (∀ u : ℝ, u ∉ scaledSupport ν x (h n) → Q u = 0) →
      ∫ u in (-1 : ℝ)..1, Q u ∂(volume : Measure ℝ) =
        ∫ u in scaledSupport ν x (h n), Q u ∂(volume : Measure ℝ) := by
    intro Q hQ1 hQS
    have hIcc_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
    have h1 : ∫ u in (-1 : ℝ)..1, Q u ∂(volume : Measure ℝ) =
        ∫ u : ℝ, Q u ∂(volume : Measure ℝ) := by
      calc
        ∫ u in (-1 : ℝ)..1, Q u ∂(volume : Measure ℝ) =
            ∫ u in Set.Ioc (-1 : ℝ) 1, Q u ∂(volume : Measure ℝ) :=
          intervalIntegral.integral_of_le (by norm_num)
        _ = ∫ u in Set.Icc (-1 : ℝ) 1, Q u ∂(volume : Measure ℝ) :=
          (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
        _ = ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator Q u ∂(volume : Measure ℝ) :=
          (MeasureTheory.integral_indicator hIcc_meas).symm
        _ = ∫ u : ℝ, Q u ∂(volume : Measure ℝ) := by
          rw [show (Set.Icc (-1 : ℝ) 1).indicator Q = Q by
            funext u
            by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
            · simp [Set.indicator, hu]
            · simp [Set.indicator, hu, hQ1 u hu]]
    have h2 : ∫ u : ℝ, Q u ∂(volume : Measure ℝ) =
        ∫ u in scaledSupport ν x (h n), Q u ∂(volume : Measure ℝ) := by
      rw [← MeasureTheory.integral_indicator hscaled_meas]
      congr 1
      funext u
      by_cases hu : u ∈ scaledSupport ν x (h n)
      · simp [Set.indicator, hu]
      · simp [Set.indicator, hu, hQS u hu]
    exact h1.trans h2
  have hinner_scale : ∀ y : ℝ,
      ∫ z : ℝ, K y z * densityAt ν z ∂(volume : Measure ℝ) =
        h n * ∫ v in (-1 : ℝ)..1,
          K y (x + h n * v) * densityAt ν (x + h n * v) ∂(volume : Measure ℝ) := by
    intro y
    refine hscale_support (fun z : ℝ => K y z * densityAt ν z) ?_
    intro z hz
    have hg0 : G n ((z - x) / h n) = 0 :=
      hG_support n _ (hquot_out_Icc z hz)
    dsimp [K]
    simp [hg0]
  have houter_scale : ∫ y : ℝ, ψ y * densityAt ν y ∂(volume : Measure ℝ) =
      h n * ∫ u in (-1 : ℝ)..1,
        ψ (x + h n * u) * densityAt ν (x + h n * u) ∂(volume : Measure ℝ) := by
    refine hscale_support (fun y : ℝ => ψ y * densityAt ν y) ?_
    intro y hy
    have hg0 : G n ((y - x) / h n) = 0 :=
      hG_support n _ (hquot_out_Icc y hy)
    have hψ0 : ψ y = 0 := by
      dsimp [ψ, K]
      simp [hg0]
    change ψ y * densityAt ν y = 0
    rw [hψ0, zero_mul]
  have hdiv_shift : ∀ u : ℝ, (x + h n * u - x) / h n = u := by
    intro u
    field_simp [hhn_pos.ne']
    ring
  have hquot_simple : ∀ u : ℝ, h n * u / h n = u := by
    intro u
    field_simp [hhn_pos.ne']
  let Q2 : ℝ → ℝ → ℝ := fun u v =>
    densityAt ν (x + h n * u) *
      (K (x + h n * u) (x + h n * v) * densityAt ν (x + h n * v))
  have hinner_scale_repr : ∀ u : ℝ,
      ψ (x + h n * u) * densityAt ν (x + h n * u) =
        h n * ∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ) := by
    intro u
    have hconst : densityAt ν (x + h n * u) *
        (∫ v in (-1 : ℝ)..1,
          K (x + h n * u) (x + h n * v) * densityAt ν (x + h n * v)
            ∂(volume : Measure ℝ)) =
        ∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ) := by
      dsimp [Q2]
      exact (intervalIntegral.integral_const_mul
        (densityAt ν (x + h n * u))
        (fun v : ℝ => K (x + h n * u) (x + h n * v) *
          densityAt ν (x + h n * v))).symm
    calc
      ψ (x + h n * u) * densityAt ν (x + h n * u) =
          (∫ z : ℝ, K (x + h n * u) z * densityAt ν z ∂(volume : Measure ℝ)) *
            densityAt ν (x + h n * u) := by
        rw [hinner_rep]
      _ = (h n * ∫ v in (-1 : ℝ)..1,
            K (x + h n * u) (x + h n * v) * densityAt ν (x + h n * v)
              ∂(volume : Measure ℝ)) * densityAt ν (x + h n * u) := by
        rw [hinner_scale]
      _ = h n * (densityAt ν (x + h n * u) *
            ∫ v in (-1 : ℝ)..1,
              K (x + h n * u) (x + h n * v) * densityAt ν (x + h n * v)
                ∂(volume : Measure ℝ)) := by ring
      _ = h n * ∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ) := by
        rw [hconst]
  have hinner_restricted : ∀ u : ℝ,
      ∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ) =
        ∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ) := by
    intro u
    refine hinterval_eq_restricted (fun v : ℝ => Q2 u v) ?_ ?_
    · intro v hv
      have hg0 : G n v = 0 := hG_support n v hv
      dsimp [Q2, K]
      simp [hquot_simple u, hquot_simple v, hg0]
    · intro v hv
      have hv' : x + h n * v ∉ MeasureTheory.Measure.support ν := by
        simpa [scaledSupport, S] using hv
      have hd0 : densityAt ν (x + h n * v) = 0 := hd_zero _ hv'
      dsimp [Q2]
      simp [hd0]
  have houter_restricted :
      ∫ u in (-1 : ℝ)..1,
          (∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ) =
        ∫ u in scaledSupport ν x (h n),
          (∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ) := by
    refine hinterval_eq_restricted
      (fun u : ℝ => ∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ)) ?_ ?_
    · intro u hu
      have hg0 : G n u = 0 := hG_support n u hu
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      dsimp [Q2, K]
      simp [hquot_simple u, hquot_simple v, hg0]
    · intro u hu
      have hu' : x + h n * u ∉ MeasureTheory.Measure.support ν := by
        simpa [scaledSupport, S] using hu
      have hd0 : densityAt ν (x + h n * u) = 0 := hd_zero _ hu'
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      dsimp [Q2]
      simp [hd0]
  have hmin_shift : ∀ u v : ℝ,
      min (x + h n * u) (x + h n * v) = x + h n * min u v := by
    intro u v
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv]
      apply min_eq_left
      have hmul : h n * u ≤ h n * v :=
        mul_le_mul_of_nonneg_left huv (le_of_lt hhn_pos)
      linarith
    · rw [min_eq_right huv]
      apply min_eq_right
      have hmul : h n * v ≤ h n * u :=
        mul_le_mul_of_nonneg_left huv (le_of_lt hhn_pos)
      linarith
  have hQ2_eq : ∀ u v : ℝ,
      Q2 u v =
        G n u * G n v *
          (F (x + h n * min u v) - F (x + h n * u) * F (x + h n * v)) *
          densityAt ν (x + h n * u) * densityAt ν (x + h n * v) := by
    intro u v
    dsimp [Q2, K, F]
    rw [hdiv_shift u, hdiv_shift v, hmin_shift u v]
    ring
  refine ⟨h_integrability.1, h_integrability.2, ?_⟩
  change (∫ y : ℝ, ψ y ∂ν) =
    (h n) ^ 2 *
      ∫ u in scaledSupport ν x (h n),
        (∫ v in scaledSupport ν x (h n),
          G n u * G n v *
            (Statlib.StatFoundation.Convergence.populationCDF ν
                (x + h n * (min u v)) -
              Statlib.StatFoundation.Convergence.populationCDF ν
                (x + h n * u) *
              Statlib.StatFoundation.Convergence.populationCDF ν
                (x + h n * v)) *
            densityAt ν (x + h n * u) *
            densityAt ν (x + h n * v) ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ)
  calc
    ∫ y : ℝ, ψ y ∂ν =
        ∫ y : ℝ, ψ y * densityAt ν y ∂(volume : Measure ℝ) := houter_rep
    _ = h n * ∫ u in (-1 : ℝ)..1,
          ψ (x + h n * u) * densityAt ν (x + h n * u)
            ∂(volume : Measure ℝ) := houter_scale
    _ = h n * ∫ u in (-1 : ℝ)..1,
          (h n * ∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ) := by
      congr 1
      refine intervalIntegral.integral_congr ?_
      intro u _hu
      exact hinner_scale_repr u
    _ = h n * (h n * ∫ u in (-1 : ℝ)..1,
          (∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (h n) ^ 2 * ∫ u in (-1 : ℝ)..1,
          (∫ v in (-1 : ℝ)..1, Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ) := by ring
    _ = (h n) ^ 2 * ∫ u in (-1 : ℝ)..1,
          (∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ) := by
      congr 1
      refine intervalIntegral.integral_congr ?_
      intro u _hu
      exact hinner_restricted u
    _ = (h n) ^ 2 *
          ∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n), Q2 u v ∂(volume : Measure ℝ))
              ∂(volume : Measure ℝ) := by
      rw [houter_restricted]
    _ = (h n) ^ 2 *
          ∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n),
              G n u * G n v *
                (Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * (min u v)) -
                  Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * u) *
                  Statlib.StatFoundation.Convergence.populationCDF ν
                    (x + h n * v)) *
                densityAt ν (x + h n * u) *
                densityAt ν (x + h n * v) ∂(volume : Measure ℝ))
              ∂(volume : Measure ℝ) := by
      congr 1
      refine MeasureTheory.setIntegral_congr_fun hscaled_meas ?_
      intro u _hu
      refine MeasureTheory.setIntegral_congr_fun hscaled_meas ?_
      intro v _hv
      exact hQ2_eq u v
  /- @proof-region region.target-node.session.b24b4033d20b8bda end -/

end Statlib.Imported

