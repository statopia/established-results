import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2083945327_84d40f06_8feb10d3
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3295771678_c0c93637_8fd8abf0
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_4141809529_a3d67c4d_111b347f

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hk_score_centering_with_energy_majorant_994d9a4b : ∀ (d : ℕ) (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace d))
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ t) ∧ Integrable euclidNormSq (μ t))
    (ψ ψtilde : ℝ → DataSpace d → ℝ)
    (h_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧
      ψ t =ᵐ[μ t] ψtilde t ∧
      Integrable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t))
    (g : ℝ → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_int : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (h_major : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)
        ≤ ENNReal.ofReal (g t))
    (h_weak : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ x : DataSpace d, f x ∂(μ t)) 0 1 ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, f x ∂(μ s))
            ((1 - lam) * (∫ x : DataSpace d,
                gradInner f (ψtilde t) x ∂(μ t)) +
              lam * (∫ x : DataSpace d, f x * ψ t x ∂(μ t))) t),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫ x : DataSpace d, ψ t x ∂(μ t)) = 0 := by
  /- @proof-region region.target-node.session.a0d464b97b6a20ce begin -/
  intro d lam hlam_pos hlam_le μ hμ ψ ψtilde h_ae g hg_meas hg_int hg_nonneg h_major h_weak
  obtain ⟨C, hCpos, χ, hχ_props, hχ_tendsto⟩ := smooth_radial_cutoff_sequence_c0c93637 d
  have hχ_smooth : ∀ R : ℕ, 1 ≤ R → SmoothCompactSupport (χ R) :=
    fun R hR => (hχ_props R hR).1
  have hχ_range : ∀ R : ℕ, 1 ≤ R → ∀ x : DataSpace d, 0 ≤ χ R x ∧ χ R x ≤ 1 :=
    fun R hR => (hχ_props R hR).2.1
  have hχ_grad : ∀ R : ℕ, 1 ≤ R → ∀ x : DataSpace d, ∀ a : Fin d,
      |pderiv (χ R) x a| ≤ C / (R : ℝ) :=
    fun R hR => (hχ_props R hR).2.2
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let m : ℕ → ℝ → ℝ := fun R t => ∫ x : DataSpace d, χ R x ∂(μ t)
  let q : ℕ → ℝ → ℝ := fun R t =>
    (1 - lam) * (∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t)) +
      lam * (∫ x : DataSpace d, χ R x * ψ t x ∂(μ t))
  have hweak_deriv : ∀ R : ℕ, 1 ≤ R →
      ∀ᵐ t ∂ν, HasDerivAt (m R) (q R t) t := by
    intro R hR
    exact (h_weak (χ R) (hχ_smooth R hR)).2
  have hweak_ac : ∀ R : ℕ, 1 ≤ R → AbsolutelyContinuousOnInterval (m R) 0 1 := by
    intro R hR
    exact (h_weak (χ R) (hχ_smooth R hR)).1
  have h_mem : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [ν] using
      (ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc)
  have h_energy_bound : ∀ᵐ t ∂ν,
      (∫ x : DataSpace d,
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) ≤ g t := by
    filter_upwards [h_ae, h_major, h_mem] with t htE htM htI
    have hgrad_nonneg : ∀ x : DataSpace d, 0 ≤ gradSq (ψtilde t) x := by
      intro x
      unfold gradSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde t) x a))
    have h_nonneg : ∀ x : DataSpace d,
        0 ≤ lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x := by
      intro x
      exact add_nonneg (mul_nonneg hlam_pos.le (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hlam_le) (hgrad_nonneg x))
    have h_eq :=
      Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.integral_eq_lintegral_toReal_of_nonneg
        (μ := μ t) (f := fun x : DataSpace d =>
          lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)
        (Filter.Eventually.of_forall h_nonneg) htE.2.2
    rw [h_eq]
    calc
      (∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)).toReal
          ≤ (ENNReal.ofReal (g t)).toReal := by
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htM
      _ = g t := ENNReal.toReal_ofReal (hg_nonneg t htI)
  have h_psi_bounds : ∀ᵐ t ∂ν,
      Integrable (fun x : DataSpace d => |ψtilde t x|) (μ t) ∧
      (∫ x : DataSpace d, |ψtilde t x| ∂(μ t))
        ≤ 1 + (1 / lam) *
          (∫ x : DataSpace d,
            lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) := by
    filter_upwards [h_ae, h_energy_bound, h_mem] with t htE htG htI
    haveI : IsProbabilityMeasure (μ t) := (hμ t htI).1
    let F : DataSpace d → ℝ := fun x =>
      lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x
    have hintF : Integrable F (μ t) := htE.2.2
    have hgrad_nonneg : ∀ x : DataSpace d, 0 ≤ gradSq (ψtilde t) x := by
      intro x
      unfold gradSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde t) x a))
    have htcont : Continuous (ψtilde t) := LocallyLipschitz.continuous htE.1
    have hψ2_meas : AEStronglyMeasurable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) :=
      (htcont.pow 2).aestronglyMeasurable
    have hψ2_bound : ∀ x : DataSpace d, (ψtilde t x) ^ 2 ≤ (1 / lam) * F x := by
      intro x
      have hsecond : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg (sub_nonneg.mpr hlam_le) (hgrad_nonneg x)
      have hle : lam * (ψtilde t x) ^ 2 ≤ F x := by
        dsimp [F]
        exact le_add_of_nonneg_right hsecond
      have hdiv : (ψtilde t x) ^ 2 ≤ F x / lam :=
        (le_div_iff₀ hlam_pos).2 (by simpa [mul_comm] using hle)
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    have hψ2_int : Integrable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
      refine Integrable.mono' (hintF.const_mul (1 / lam)) hψ2_meas ?_
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hψ2_bound x)
    have hconst_int : Integrable (fun _ : DataSpace d => (1 : ℝ)) (μ t) := integrable_const 1
    have hmaj_int : Integrable (fun x : DataSpace d => 1 + (1 / lam) * F x) (μ t) :=
      hconst_int.add (hintF.const_mul (1 / lam))
    have hψabs_bound0 : ∀ x : DataSpace d,
        |ψtilde t x| ≤ 1 + (1 / lam) * F x := by
      intro x
      have h1 : |ψtilde t x| ≤ 1 + (ψtilde t x) ^ 2 := by
        have hsq : |ψtilde t x| ^ 2 = (ψtilde t x) ^ 2 := sq_abs (ψtilde t x)
        nlinarith [sq_nonneg (|ψtilde t x| - 1), abs_nonneg (ψtilde t x)]
      have h2 := hψ2_bound x
      linarith
    have hψabs_meas : AEStronglyMeasurable (fun x : DataSpace d => |ψtilde t x|) (μ t) :=
      htcont.abs.aestronglyMeasurable
    have hψabs_int : Integrable (fun x : DataSpace d => |ψtilde t x|) (μ t) := by
      refine Integrable.mono' hmaj_int hψabs_meas ?_
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact hψabs_bound0 x)
    have h_int_abs_le :
        ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) ≤
          ∫ x : DataSpace d, (1 + (1 / lam) * F x) ∂(μ t) :=
      integral_mono_ae hψabs_int hmaj_int (Filter.Eventually.of_forall hψabs_bound0)
    have h_rhs_eq :
        ∫ x : DataSpace d, (1 + (1 / lam) * F x) ∂(μ t) =
          1 + (1 / lam) * (∫ x : DataSpace d, F x ∂(μ t)) := by
      rw [integral_add hconst_int (hintF.const_mul (1 / lam))]
      rw [integral_const_mul]
      simp [hconst_int]
    refine ⟨hψabs_int, ?_⟩
    calc
      ∫ x : DataSpace d, |ψtilde t x| ∂(μ t)
          ≤ ∫ x : DataSpace d, (1 + (1 / lam) * F x) ∂(μ t) := h_int_abs_le
      _ = 1 + (1 / lam) * (∫ x : DataSpace d, F x ∂(μ t)) := h_rhs_eq
  have hgrad_controls_of_lt (hlam_lt : lam < 1) : ∀ᵐ t ∂ν,
      Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) ∧
      (1 - lam) * (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤ g t := by
    filter_upwards [h_ae, h_energy_bound, h_mem] with t htE htG htI
    haveI : IsProbabilityMeasure (μ t) := (hμ t htI).1
    let F : DataSpace d → ℝ := fun x =>
      lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x
    have hintF : Integrable F (μ t) := htE.2.2
    have hcpos : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have hpmeas : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv (ψtilde t) x a) := by
      intro a
      exact (measurable_fderiv ℝ (ψtilde t)).apply_continuousLinearMap (Pi.single a 1)
    have hgradSq_meas : AEStronglyMeasurable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      unfold gradSq
      exact Measurable.aestronglyMeasurable (μ := μ t)
        (by
          simpa [pow_two] using
            (Finset.measurable_sum Finset.univ
              (fun a _ => (hpmeas a).mul (hpmeas a))))
    have hgradSq_bound : ∀ x : DataSpace d,
        gradSq (ψtilde t) x ≤ (1 / (1 - lam)) * F x := by
      intro x
      have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
        mul_nonneg hlam_pos.le (sq_nonneg _)
      have hle : (1 - lam) * gradSq (ψtilde t) x ≤ F x := by
        dsimp [F]
        exact le_add_of_nonneg_left h1
      have hdiv : gradSq (ψtilde t) x ≤ F x / (1 - lam) :=
        (le_div_iff₀ hcpos).2 (by simpa [mul_comm] using hle)
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    have hgradSq_int : Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      refine Integrable.mono' (hintF.const_mul (1 / (1 - lam))) hgradSq_meas ?_
      exact Filter.Eventually.of_forall (fun x => by
        have hnn : 0 ≤ gradSq (ψtilde t) x := by
          unfold gradSq
          exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde t) x a))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hgradSq_bound x)
    have hweighted_int : Integrable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      hgradSq_int.const_mul (1 - lam)
    have hle_int :
        ∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t) ≤
          ∫ x : DataSpace d, F x ∂(μ t) := by
      refine integral_mono_ae hweighted_int hintF ?_
      exact Filter.Eventually.of_forall (fun x => by
        have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
          mul_nonneg hlam_pos.le (sq_nonneg _)
        dsimp [F]
        exact le_add_of_nonneg_left h1)
    refine ⟨hgradSq_int, ?_⟩
    calc
      (1 - lam) * (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))
          = ∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t) := by
            rw [integral_const_mul]
      _ ≤ ∫ x : DataSpace d, F x ∂(μ t) := hle_int
      _ ≤ g t := by simpa [F] using htG
  have hχψ_bound : ∀ᵐ t ∂ν, ∀ R : ℕ, 1 ≤ R →
      |∫ x : DataSpace d, χ R x * ψ t x ∂(μ t)|
        ≤ ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := by
    filter_upwards [h_ae, h_psi_bounds, h_mem] with t htE htψ htI
    intro R hR
    have hcongr : (fun x : DataSpace d => χ R x * ψ t x)
        =ᵐ[μ t] (fun x : DataSpace d => χ R x * ψtilde t x) := by
      filter_upwards [htE.2.1] with x hx
      rw [hx]
    rw [integral_congr_ae hcongr]
    have hpoint : ∀ x : DataSpace d,
        |χ R x * ψtilde t x| ≤ |ψtilde t x| := by
      intro x
      have hrange := hχ_range R hR x
      rw [abs_mul, abs_of_nonneg hrange.1]
      have hψnn : 0 ≤ |ψtilde t x| := abs_nonneg _
      nlinarith
    have hmeas : AEStronglyMeasurable
        (fun x : DataSpace d => |χ R x * ψtilde t x|) (μ t) := by
      exact ((((hχ_smooth R hR).1.continuous.mul
        (LocallyLipschitz.continuous htE.1)).abs).aestronglyMeasurable)
    have hprod_int : Integrable (fun x : DataSpace d => |χ R x * ψtilde t x|) (μ t) := by
      refine Integrable.mono' htψ.1 hmeas ?_
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact hpoint x)
    have h_int_le :
        ∫ x : DataSpace d, |χ R x * ψtilde t x| ∂(μ t) ≤
          ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) :=
      integral_mono_ae hprod_int htψ.1 (Filter.Eventually.of_forall hpoint)
    calc
      |∫ x : DataSpace d, χ R x * ψtilde t x ∂(μ t)|
          ≤ ∫ x : DataSpace d, |χ R x * ψtilde t x| ∂(μ t) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := h_int_le
  have hgrad_integral_bound (hlam_lt : lam < 1) : ∀ᵐ t ∂ν, ∀ R : ℕ, 1 ≤ R →
      |∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t)|
        ≤ (C / (R : ℝ)) *
          ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
    filter_upwards [h_ae, hgrad_controls_of_lt hlam_lt, h_mem] with t htE htGC htI
    intro R hR
    haveI : IsProbabilityMeasure (μ t) := (hμ t htI).1
    have hpmeas : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv (ψtilde t) x a) := by
      intro a
      exact (measurable_fderiv ℝ (ψtilde t)).apply_continuousLinearMap (Pi.single a 1)
    have hχpmeas : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv (χ R) x a) := by
      intro a
      exact (measurable_fderiv ℝ (χ R)).apply_continuousLinearMap (Pi.single a 1)
    have hgradInner_meas : AEStronglyMeasurable
        (fun x : DataSpace d => gradInner (χ R) (ψtilde t) x) (μ t) := by
      unfold gradInner
      exact Measurable.aestronglyMeasurable (μ := μ t)
        (Finset.measurable_sum Finset.univ
          (fun a _ => (hχpmeas a).mul (hpmeas a)))
    have hCR_nonneg : 0 ≤ C / (R : ℝ) := by
      exact div_nonneg hCpos.le (Nat.cast_nonneg R)
    have hsum_abs_bound : ∀ x : DataSpace d,
        ∑ a : Fin d, |pderiv (ψtilde t) x a| ≤ (d : ℝ) + gradSq (ψtilde t) x := by
      intro x
      calc
        ∑ a : Fin d, |pderiv (ψtilde t) x a|
            ≤ ∑ a : Fin d, (1 + (pderiv (ψtilde t) x a) ^ 2) := by
              refine Finset.sum_le_sum ?_
              intro a _
              have hsq : |pderiv (ψtilde t) x a| ^ 2 = (pderiv (ψtilde t) x a) ^ 2 :=
                sq_abs (pderiv (ψtilde t) x a)
              nlinarith [sq_nonneg (|pderiv (ψtilde t) x a| - 1),
                abs_nonneg (pderiv (ψtilde t) x a)]
        _ = (d : ℝ) + gradSq (ψtilde t) x := by
              rw [Finset.sum_add_distrib, gradSq]
              simp
    have hgradInner_point : ∀ x : DataSpace d,
        |gradInner (χ R) (ψtilde t) x|
          ≤ (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x) := by
      intro x
      unfold gradInner
      calc
        |∑ a : Fin d, pderiv (χ R) x a * pderiv (ψtilde t) x a|
            ≤ ∑ a : Fin d, |pderiv (χ R) x a * pderiv (ψtilde t) x a| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, (C / (R : ℝ)) * |pderiv (ψtilde t) x a| := by
              refine Finset.sum_le_sum ?_
              intro a _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hχ_grad R hR x a) (abs_nonneg _)
        _ = (C / (R : ℝ)) * ∑ a : Fin d, |pderiv (ψtilde t) x a| := by
              rw [Finset.mul_sum]
        _ ≤ (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x) :=
              mul_le_mul_of_nonneg_left (hsum_abs_bound x) hCR_nonneg
    have hconst_int : Integrable
        (fun _ : DataSpace d => (C / (R : ℝ)) * (d : ℝ)) (μ t) := integrable_const _
    have hscaled_int : Integrable
        (fun x : DataSpace d => (C / (R : ℝ)) * gradSq (ψtilde t) x) (μ t) :=
      htGC.1.const_mul (C / (R : ℝ))
    have hmaj_int : Integrable
        (fun x : DataSpace d => (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x)) (μ t) := by
      simpa [mul_add] using hconst_int.add hscaled_int
    have hgradInner_int : Integrable
        (fun x : DataSpace d => gradInner (χ R) (ψtilde t) x) (μ t) := by
      refine Integrable.mono' hmaj_int hgradInner_meas ?_
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs]
        exact hgradInner_point x)
    have hgradInner_abs_int : Integrable
        (fun x : DataSpace d => |gradInner (χ R) (ψtilde t) x|) (μ t) :=
      hgradInner_int.abs
    have hint_le :
        ∫ x : DataSpace d, |gradInner (χ R) (ψtilde t) x| ∂(μ t) ≤
          ∫ x : DataSpace d,
            (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x) ∂(μ t) :=
      integral_mono_ae hgradInner_abs_int hmaj_int
        (Filter.Eventually.of_forall hgradInner_point)
    have hmaj_eq :
        ∫ x : DataSpace d,
            (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x) ∂(μ t) =
          (C / (R : ℝ)) *
            ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
      have hc : ∫ _ : DataSpace d, (C / (R : ℝ)) * (d : ℝ) ∂(μ t) =
          (C / (R : ℝ)) * (d : ℝ) := by simp
      rw [show (fun x : DataSpace d =>
          (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x)) =
          (fun x => (C / (R : ℝ)) * (d : ℝ) +
            (C / (R : ℝ)) * gradSq (ψtilde t) x) by
        funext x; rw [mul_add]]
      rw [integral_add hconst_int hscaled_int, hc, integral_const_mul]
      rw [mul_add]
    calc
      |∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t)|
          ≤ ∫ x : DataSpace d, |gradInner (χ R) (ψtilde t) x| ∂(μ t) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x : DataSpace d,
            (C / (R : ℝ)) * ((d : ℝ) + gradSq (ψtilde t) x) ∂(μ t) := hint_le
      _ = (C / (R : ℝ)) *
            ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := hmaj_eq
  let D : ℝ := C * (d : ℝ) + C + 2
  have hD_ge_one : 1 ≤ D := by
    dsimp [D]
    have hdnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [hCpos]
  have hq_bound : ∀ᵐ t ∂ν, ∀ R : ℕ, 1 ≤ R → |q R t| ≤ D * (1 + g t) := by
    by_cases hlam_one : lam = 1
    · filter_upwards [hχψ_bound, h_psi_bounds, h_energy_bound, h_mem]
        with t hχψ htψ htG htI
      intro R hR
      have hq_eq : q R t = ∫ x : DataSpace d, χ R x * ψ t x ∂(μ t) := by
        dsimp [q]
        rw [hlam_one]
        ring
      rw [hq_eq]
      have hg0 : 0 ≤ g t := hg_nonneg t htI
      calc
        |∫ x : DataSpace d, χ R x * ψ t x ∂(μ t)|
            ≤ ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := hχψ R hR
        _ ≤ 1 + (1 / lam) *
              (∫ x : DataSpace d,
                lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) := htψ.2
        _ = 1 + (∫ x : DataSpace d,
                lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) := by
              rw [hlam_one]
              norm_num
        _ ≤ 1 + g t := by linarith [htG]
        _ ≤ D * (1 + g t) := by
              have h1 : (1 : ℝ) ≤ D := hD_ge_one
              have h2 : 0 ≤ 1 + g t := by linarith
              nlinarith
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam_le hlam_one
      have h1mlam_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
      have h1mlam_le_one : 1 - lam ≤ 1 := by linarith [hlam_pos]
      filter_upwards [hχψ_bound, h_psi_bounds, h_energy_bound,
        hgrad_integral_bound hlam_lt, hgrad_controls_of_lt hlam_lt, h_mem]
        with t hχψ htψ htG hGint htGC htI
      intro R hR
      haveI : IsProbabilityMeasure (μ t) := (hμ t htI).1
      have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hCdiv_le : C / (R : ℝ) ≤ C := by
        have hRpos : 0 < (R : ℝ) := by linarith
        rw [div_le_iff₀ hRpos]
        nlinarith [hCpos]
      have hGnonneg : 0 ≤ ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t) := by
        have hzero_int : Integrable (fun _ : DataSpace d => (0 : ℝ)) (μ t) :=
          integrable_const 0
        have hmono := integral_mono_ae hzero_int htGC.1
          (Filter.Eventually.of_forall (fun x => by
            unfold gradSq
            exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde t) x a))))
        simpa using hmono
      have hgrad_part :
          |(1 - lam) *
            (∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t))|
            ≤ C * ((d : ℝ) + g t) := by
        rw [abs_mul, abs_of_nonneg h1mlam_nonneg]
        have hGB := hGint R hR
        have hmul1 :
            (1 - lam) * |∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t)|
              ≤ (1 - lam) * ((C / (R : ℝ)) *
                ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))) :=
          mul_le_mul_of_nonneg_left hGB h1mlam_nonneg
        have hdnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hinner_nonneg : 0 ≤ (1 - lam) *
            ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) :=
          mul_nonneg h1mlam_nonneg (add_nonneg hdnon hGnonneg)
        have hstep1 :
            (1 - lam) * ((C / (R : ℝ)) *
              ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)))
              = (C / (R : ℝ)) * ((1 - lam) *
                ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))) := by
          ring
        have hstep2 :
            (C / (R : ℝ)) * ((1 - lam) *
              ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)))
              ≤ C * ((1 - lam) *
                ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))) :=
          mul_le_mul_of_nonneg_right hCdiv_le hinner_nonneg
        have hcoeff_le :
            (1 - lam) *
              ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))
              ≤ (d : ℝ) + g t := by
          have hdg : (1 - lam) * (d : ℝ) ≤ (d : ℝ) := by
            nlinarith [h1mlam_le_one, hdnon]
          have hGweighted := htGC.2
          nlinarith
        have hstep3 :
            C * ((1 - lam) *
              ((d : ℝ) + ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)))
              ≤ C * ((d : ℝ) + g t) :=
          mul_le_mul_of_nonneg_left hcoeff_le hCpos.le
        exact le_trans hmul1 (by rw [hstep1]; exact le_trans hstep2 hstep3)
      have hpsi_part :
          |lam * (∫ x : DataSpace d, χ R x * ψ t x ∂(μ t))| ≤ 1 + g t := by
        rw [abs_mul, abs_of_nonneg hlam_pos.le]
        have hchain := mul_le_mul_of_nonneg_left
          (le_trans (hχψ R hR) htψ.2) hlam_pos.le
        calc
          lam * |∫ x : DataSpace d, χ R x * ψ t x ∂(μ t)|
              ≤ lam * (1 + (1 / lam) *
                (∫ x : DataSpace d,
                  lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t))) := hchain
          _ = lam + (∫ x : DataSpace d,
                  lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) := by
                field_simp [ne_of_gt hlam_pos]
          _ ≤ lam + g t := by linarith [htG]
          _ ≤ 1 + g t := by linarith
      have htri : |q R t| ≤
          |(1 - lam) * (∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t))| +
            |lam * (∫ x : DataSpace d, χ R x * ψ t x ∂(μ t))| := by
        dsimp [q]
        exact abs_add_le _ _
      have hsum := add_le_add hgrad_part hpsi_part
      have htot : |q R t| ≤ C * ((d : ℝ) + g t) + (1 + g t) := le_trans htri hsum
      have hg0 : 0 ≤ g t := hg_nonneg t htI
      have hdnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      calc
        |q R t| ≤ C * ((d : ℝ) + g t) + (1 + g t) := htot
        _ ≤ D * (1 + g t) := by
              have hprod : 0 ≤ (C * (d : ℝ) + C + 1) * g t :=
                mul_nonneg (by nlinarith [mul_nonneg hCpos.le hdnon, hCpos]) hg0
              dsimp [D]
              nlinarith [hprod, hCpos]
  have hψ_integral_tendsto : ∀ᵐ t ∂ν,
      Tendsto (fun R : ℕ => ∫ x : DataSpace d, χ R x * ψ t x ∂(μ t))
        atTop (nhds (∫ x : DataSpace d, ψ t x ∂(μ t))) := by
    filter_upwards [h_ae, h_psi_bounds, h_mem] with t htE htψ htI
    have htcont : Continuous (ψtilde t) := LocallyLipschitz.continuous htE.1
    have hconv_tilde :
        Tendsto (fun R : ℕ => ∫ x : DataSpace d, χ R x * ψtilde t x ∂(μ t))
          atTop (nhds (∫ x : DataSpace d, ψtilde t x ∂(μ t))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := μ t) (l := atTop)
        (F := fun (R : ℕ) (x : DataSpace d) => χ R x * ψtilde t x)
        (f := ψtilde t) (bound := fun x : DataSpace d => |ψtilde t x|) ?_ ?_ htψ.1 ?_
      · filter_upwards [eventually_ge_atTop 1] with R hR
        exact ((hχ_smooth R hR).1.continuous.mul htcont).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 1] with R hR
        filter_upwards with x
        have hrange := hχ_range R hR x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrange.1]
        have hψnn : 0 ≤ |ψtilde t x| := abs_nonneg _
        nlinarith
      · exact Filter.Eventually.of_forall (fun x => by
          simpa using (hχ_tendsto x).mul_const (ψtilde t x))
    have hψ_int_eq : ∫ x : DataSpace d, ψtilde t x ∂(μ t) =
        ∫ x : DataSpace d, ψ t x ∂(μ t) :=
      (integral_congr_ae htE.2.1).symm
    rw [hψ_int_eq] at hconv_tilde
    have hev_eq :
        (fun R : ℕ => ∫ x : DataSpace d, χ R x * ψ t x ∂(μ t))
          =ᶠ[atTop]
        (fun R : ℕ => ∫ x : DataSpace d, χ R x * ψtilde t x ∂(μ t)) := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      refine integral_congr_ae ?_
      filter_upwards [htE.2.1] with x hx
      rw [hx]
    exact hconv_tilde.congr' hev_eq.symm
  have hq_tendsto : ∀ᵐ t ∂ν,
      Tendsto (fun R : ℕ => q R t) atTop
        (nhds (lam * (∫ x : DataSpace d, ψ t x ∂(μ t)))) := by
    by_cases hlam_one : lam = 1
    · filter_upwards [hψ_integral_tendsto] with t htend
      simpa [q, hlam_one] using htend
    · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam_le hlam_one
      filter_upwards [hψ_integral_tendsto, hgrad_integral_bound hlam_lt,
        hgrad_controls_of_lt hlam_lt, h_mem]
        with t hψtend hGbound htGC htI
      let I : ℕ → ℝ := fun R =>
        ∫ x : DataSpace d, gradInner (χ R) (ψtilde t) x ∂(μ t)
      let G : ℝ := ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)
      have hu : Tendsto (fun R : ℕ => (C / (R : ℝ)) * ((d : ℝ) + G))
          atTop (nhds 0) := by
        have hbase := tendsto_const_div_atTop_nhds_zero_nat C
        have hmul := hbase.mul_const ((d : ℝ) + G)
        simpa [G] using hmul
      let I0 : ℕ → ℝ := fun R => if R = 0 then 0 else I R
      have hI0 : Tendsto I0 atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun R : ℕ => (C / (R : ℝ)) * ((d : ℝ) + G)) ?_ hu
        intro R
        by_cases hR0 : R = 0
        · simp [I0, hR0]
        · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR0
          have hb := hGbound R hR1
          simp only [I0, if_neg hR0, I]
          simpa [Real.norm_eq_abs, G] using hb
      have hIeq : I0 =ᶠ[atTop] I := by
        filter_upwards [eventually_ge_atTop 1] with R hR
        have hR0 : R ≠ 0 := by omega
        simp [I0, hR0]
      have hI : Tendsto I atTop (nhds 0) := hI0.congr' hIeq
      have hgrad_scaled :
          Tendsto (fun R : ℕ => (1 - lam) * I R) atTop (nhds 0) := by
        have hm := hI.mul_const (1 - lam)
        simpa [mul_comm] using hm
      have hψ_scaled :
          Tendsto (fun R : ℕ => lam * (∫ x : DataSpace d, χ R x * ψ t x ∂(μ t)))
            atTop (nhds (lam * (∫ x : DataSpace d, ψ t x ∂(μ t)))) := by
        have hm := hψtend.mul_const lam
        simpa [mul_comm] using hm
      have hsum := hgrad_scaled.add hψ_scaled
      simpa [q, I] using hsum
  have hq_ftc : ∀ R : ℕ, 1 ≤ R →
      AEMeasurable (q R) ν ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (∫ t in a..b, q R t) = m R b - m R a := by
    intro R hR
    exact ac_interval_derivative_ftc_a3d67c4d (m R) (q R)
      (hweak_ac R hR) (hweak_deriv R hR)
  have hq_ae_meas : ∀ R : ℕ, 1 ≤ R → AEStronglyMeasurable (q R) ν := by
    intro R hR
    exact (hq_ftc R hR).1.aestronglyMeasurable
  have hm_tendsto : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun R : ℕ => m R t) atTop (nhds 1) := by
    intro t htI
    haveI : IsProbabilityMeasure (μ t) := (hμ t htI).1
    have hconv :
        Tendsto (fun R : ℕ => ∫ x : DataSpace d, χ R x ∂(μ t))
          atTop (nhds (∫ x : DataSpace d, (1 : ℝ) ∂(μ t))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := μ t) (l := atTop)
        (F := fun (R : ℕ) (x : DataSpace d) => χ R x)
        (f := fun _ : DataSpace d => (1 : ℝ))
        (bound := fun _ : DataSpace d => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards [eventually_ge_atTop 1] with R hR
        exact ((hχ_smooth R hR).1.continuous).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 1] with R hR
        filter_upwards with x
        have hrange := hχ_range R hR x
        rw [Real.norm_eq_abs, abs_of_nonneg hrange.1]
        exact hrange.2
      · exact Filter.Eventually.of_forall (fun x => hχ_tendsto x)
    simpa [m] using hconv
  have hgν : Integrable g ν := by simpa [ν] using hg_int
  have hmaj_time_int : Integrable (fun t : ℝ => D * (1 + g t)) ν := by
    have h1 : Integrable (fun _ : ℝ => D) ν := integrable_const D
    have h2 : Integrable (fun t : ℝ => D * g t) ν := hgν.const_mul D
    have hsum := h1.add h2
    have heq : (fun t : ℝ => D * (1 + g t)) = fun t => D + D * g t := by
      ext t
      ring
    rw [heq]
    exact hsum
  let L : ℝ → ℝ := fun t => lam * (∫ x : DataSpace d, ψ t x ∂(μ t))
  have htend_shift : ∀ᵐ t ∂ν,
      Tendsto (fun n : ℕ => q (n + 1) t) atTop (nhds (L t)) := by
    filter_upwards [hq_tendsto] with t ht
    exact ht.comp (tendsto_add_atTop_nat 1)
  have hL_ae_meas : AEStronglyMeasurable L ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop ?_ htend_shift
    intro n
    exact hq_ae_meas (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hL_bound : ∀ᵐ t ∂ν, |L t| ≤ D * (1 + g t) := by
    filter_upwards [hq_bound, hq_tendsto] with t htB htT
    have htabs : Tendsto (fun n : ℕ => |q (n + 1) t|) atTop (nhds |L t|) :=
      (htT.comp (tendsto_add_atTop_nat 1)).abs
    have hle : ∀ᶠ n : ℕ in atTop, |q (n + 1) t| ≤ D * (1 + g t) :=
      Filter.Eventually.of_forall (fun n =>
        htB (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    exact le_of_tendsto htabs hle
  have hL_int : Integrable L ν := by
    refine Integrable.mono' hmaj_time_int hL_ae_meas ?_
    filter_upwards [hL_bound] with t ht
    rw [Real.norm_eq_abs]
    exact ht
  have hinterval_zero : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∫ t in a..b, L t) = 0 := by
    intro a b ha0 hab hb1
    let s : Set ℝ := Set.Ioc a b
    have hs_meas : MeasurableSet s := measurableSet_Ioc
    have hsubs : s ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨le_trans ha0 (le_of_lt ht.1), le_trans ht.2 hb1⟩
    have h_ain : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, le_trans hab hb1⟩
    have h_bin : b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hab, hb1⟩
    have h_restrict : ν.restrict s = volume.restrict s := by
      dsimp [ν]
      rw [Measure.restrict_restrict hs_meas]
      congr 1
      exact Set.inter_eq_left.mpr hsubs
    have h_indicator_interval : ∀ f : ℝ → ℝ,
        (∫ t : ℝ, s.indicator f t ∂ν) = ∫ t in a..b, f t := by
      intro f
      calc
        (∫ t : ℝ, s.indicator f t ∂ν)
            = ∫ t in s, f t ∂ν := by
              exact integral_indicator (μ := ν) (f := f) hs_meas
        _ = ∫ t in s, f t ∂volume := by
              change ∫ t : ℝ, f t ∂(ν.restrict s) =
                ∫ t : ℝ, f t ∂(volume.restrict s)
              rw [h_restrict]
        _ = ∫ t in a..b, f t := by
              exact (intervalIntegral.integral_of_le hab).symm
    have hconv_indicator :
        Tendsto (fun n : ℕ =>
          ∫ t : ℝ, s.indicator (q (n + 1)) t ∂ν) atTop
          (nhds (∫ t : ℝ, s.indicator L t ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := ν) (l := atTop)
        (F := fun (n : ℕ) => s.indicator (q (n + 1)))
        (f := s.indicator L)
        (bound := fun t : ℝ => D * (1 + g t)) ?_ ?_ hmaj_time_int ?_
      · filter_upwards with n
        have hm := hq_ae_meas (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        exact hm.indicator hs_meas
      · filter_upwards with n
        filter_upwards [hq_bound, h_mem] with t htB htI
        by_cases hts : t ∈ s
        · rw [Set.indicator_of_mem hts, Real.norm_eq_abs]
          exact htB (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        · rw [Set.indicator_of_notMem hts, norm_zero]
          have hg0 : 0 ≤ g t := hg_nonneg t htI
          have hD1 : 1 ≤ D := hD_ge_one
          nlinarith
      · filter_upwards [htend_shift] with t ht
        by_cases hts : t ∈ s
        · simpa only [Set.indicator_of_mem hts] using ht
        · simpa only [Set.indicator_of_notMem hts] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    have hseq_tend : Tendsto (fun n : ℕ =>
        ∫ t : ℝ, s.indicator (q (n + 1)) t ∂ν) atTop (nhds 0) := by
      have hbT : Tendsto (fun n : ℕ => m (n + 1) b) atTop (nhds 1) :=
        (hm_tendsto b h_bin).comp (tendsto_add_atTop_nat 1)
      have haT : Tendsto (fun n : ℕ => m (n + 1) a) atTop (nhds 1) :=
        (hm_tendsto a h_ain).comp (tendsto_add_atTop_nat 1)
      have hdiff : Tendsto (fun n : ℕ => m (n + 1) b - m (n + 1) a)
          atTop (nhds 0) := by
        have hsub := hbT.sub haT
        simpa using hsub
      have hev : (fun n : ℕ => ∫ t : ℝ, s.indicator (q (n + 1)) t ∂ν)
            =ᶠ[atTop] (fun n : ℕ => m (n + 1) b - m (n + 1) a) := by
        filter_upwards with n
        rw [h_indicator_interval (q (n + 1)),
          (hq_ftc (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2 a b ha0 hab hb1]
      exact hdiff.congr' hev.symm
    have huniq : (∫ t : ℝ, s.indicator L t ∂ν) = 0 :=
      tendsto_nhds_unique hconv_indicator hseq_tend
    rw [h_indicator_interval L] at huniq
    exact huniq
  have hL_zero_ae : ∀ᵐ t ∂ν, L t = 0 :=
    interval_integrals_zero_implies_ae_zero_84d40f06 L hL_int hinterval_zero
  filter_upwards [hL_zero_ae] with t ht
  dsimp [L] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt hlam_pos)

  /- @proof-region region.target-node.session.a0d464b97b6a20ce end -/

end Statlib.Imported

