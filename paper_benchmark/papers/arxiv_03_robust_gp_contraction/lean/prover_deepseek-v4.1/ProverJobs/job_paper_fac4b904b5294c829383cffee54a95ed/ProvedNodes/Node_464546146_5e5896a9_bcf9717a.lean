import Lean
import ProverJobs.job_paper_fac4b904b5294c829383cffee54a95ed.Vocabulary
import ProverJobs.job_paper_fac4b904b5294c829383cffee54a95ed.Base

namespace PaperProofTasks.job_paper_fac4b904b5294c829383cffee54a95ed

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fac4b904b5294c829383cffee54a95ed.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem standard_gaussian_two_sided_mills_tail_5e5896a9 : ∀ (t : ℝ) (ht : 0 < t),
    (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real {x : ℝ | t < |x|} ≤
      (Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2) := by
  /- @proof-region region.target-node.session.a70f7be1b14b9115 begin -/
  intro t ht
  have hreal :
      (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real {x : ℝ | t < |x|} =
        ∫ x : ℝ in {x : ℝ | t < |x|}, ProbabilityTheory.gaussianPDFReal 0 1 x := by
    rw [MeasureTheory.Measure.real_def,
      ProbabilityTheory.gaussianReal_apply_eq_integral (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
    exact ENNReal.toReal_ofReal
      (MeasureTheory.setIntegral_nonneg (by measurability)
        (fun x _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x))
  rw [hreal]
  have hφ_int :
      MeasureTheory.Integrable (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x) MeasureTheory.volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have heven : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 (-x) = ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only
    congr 1
    ring_nf
  have hsymm_neg :
      ∫ x : ℝ in Set.Iic (-t), ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume =
        ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
    have hcomp := integral_comp_neg_Iic (-t)
      (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
    simpa [heven] using hcomp
  have hpointzero :
      ∫ x : ℝ in ({-t} : Set ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume = 0 := by
    simp
  have hdisj_main : Disjoint (Set.Iic (-t)) (Set.Ioi t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic] at hx1
    simp only [Set.mem_Ioi] at hx2
    linarith
  have hdisj_point : Disjoint {x : ℝ | t < |x|} ({-t} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hxE hxP
    have hx : x = -t := by simpa using hxP
    subst x
    have hgt : t < |(-t : ℝ)| := hxE
    rw [abs_neg, abs_of_pos ht] at hgt
    exact lt_irrefl _ hgt
  have hU : ({x : ℝ | t < |x|} ∪ {-t} : Set ℝ) = Set.Iic (-t) ∪ Set.Ioi t := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · rintro (hx | hx)
      · have hlt := lt_abs.mp hx
        rcases hlt with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl (by linarith)
      · subst x
        exact Or.inl le_rfl
    · rintro (hx | hx)
      · by_cases heq : x = -t
        · exact Or.inr heq
        · have hxlt : x < -t := lt_of_le_of_ne hx heq
          exact Or.inl (by rw [lt_abs]; exact Or.inr (by linarith))
      · exact Or.inl (by rw [lt_abs]; exact Or.inl hx)
  have hU_int := MeasureTheory.setIntegral_union (f := fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
    hdisj_main measurableSet_Ioi (hφ_int.integrableOn (s := Set.Iic (-t)))
      (hφ_int.integrableOn (s := Set.Ioi t))
  have hpoint_int := MeasureTheory.setIntegral_union (f := fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
    hdisj_point (measurableSet_singleton (-t)) (hφ_int.integrableOn (s := {x : ℝ | t < |x|}))
      (hφ_int.integrableOn (s := ({-t} : Set ℝ)))
  rw [hpointzero, add_zero] at hpoint_int
  have hsplit :
      ∫ x : ℝ in {x : ℝ | t < |x|}, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume =
        2 * ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
    calc
      ∫ x : ℝ in {x : ℝ | t < |x|}, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume
          = ∫ x : ℝ in ({x : ℝ | t < |x|} ∪ {-t}), ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume :=
            hpoint_int.symm
      _ = ∫ x : ℝ in (Set.Iic (-t) ∪ Set.Ioi t), ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
            rw [hU]
      _ = ∫ x : ℝ in Set.Iic (-t), ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume +
            ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
            simpa using hU_int
      _ = 2 * ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
            rw [hsymm_neg, two_mul]
  rw [hsplit]
  have h_abs_int :
      MeasureTheory.Integrable
        (fun x : ℝ => |x| * ProbabilityTheory.gaussianPDFReal 0 1 x) MeasureTheory.volume := by
    have h := Statlib.StatFoundation.RandomVariable.Gaussian.integrable_linear_mul_exp_abs_mul_gaussianPDFReal
      (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)
      (by norm_num) (by norm_num)
    simpa using h
  have hxφ_aesm :
      MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal 0 1 x) MeasureTheory.volume :=
    (measurable_id.mul (ProbabilityTheory.measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  have hnorm_int :
      MeasureTheory.Integrable
        (fun x : ℝ => ‖x * ProbabilityTheory.gaussianPDFReal 0 1 x‖) MeasureTheory.volume := by
    convert h_abs_int using 1
    funext x
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  have hxφ_int :
      MeasureTheory.Integrable
        (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal 0 1 x) MeasureTheory.volume :=
    (MeasureTheory.integrable_norm_iff hxφ_aesm).mp hnorm_int
  have hlim :
      Filter.Tendsto (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
        Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (n := 2) (by norm_num)
    have hnegpow : Filter.Tendsto (fun x : ℝ => -(x ^ 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hpow
    have harg : Filter.Tendsto (fun x : ℝ => -(x ^ 2) / 2) Filter.atTop Filter.atBot := by
      convert Filter.Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2) hnegpow using 1
      funext x
      ring
    have hexp :
        Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    have hmul := Filter.Tendsto.const_mul (Real.sqrt (2 * Real.pi))⁻¹ hexp
    simpa [ProbabilityTheory.gaussianPDFReal_def] using hmul
  have hderiv :
      ∀ x ∈ Set.Ioi t,
        HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
          (-(x * ProbabilityTheory.gaussianPDFReal 0 1 x)) x := by
    intro x _
    simpa [neg_mul] using
      (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x)
  have hcont :
      ContinuousWithinAt (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
        (Set.Ici t) t :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t).continuousAt.continuousWithinAt
  have hdxφ_int :
      MeasureTheory.IntegrableOn
        (fun x : ℝ => -(x * ProbabilityTheory.gaussianPDFReal 0 1 x))
        (Set.Ioi t) MeasureTheory.volume :=
    (hxφ_int.neg).integrableOn
  have hxφ_calc :
      ∫ x : ℝ in Set.Ioi t, x * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume =
        ProbabilityTheory.gaussianPDFReal 0 1 t := by
    have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hdxφ_int hlim
    have hneg_set :
        ∫ x : ℝ in Set.Ioi t, -(x * ProbabilityTheory.gaussianPDFReal 0 1 x) ∂MeasureTheory.volume =
          -∫ x : ℝ in Set.Ioi t,
            x * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
      simpa using MeasureTheory.integral_neg
        (μ := MeasureTheory.volume.restrict (Set.Ioi t))
        (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal 0 1 x)
    rw [hneg_set] at hI
    linarith
  have hscale_int :
      MeasureTheory.Integrable
        (fun x : ℝ => (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x)
        MeasureTheory.volume := by
    convert hxφ_int.mul_const (1 / t) using 1
    funext x
    rw [div_eq_mul_inv]
    ring
  have hcomp :
      ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume ≤
        ∫ x : ℝ in Set.Ioi t,
          (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
    apply MeasureTheory.setIntegral_mono_on
      (f := fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x)
      (g := fun x : ℝ => (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x)
      (s := Set.Ioi t)
    · exact hφ_int.integrableOn
    · exact hscale_int.integrableOn
    · exact measurableSet_Ioi
    · intro x hx
      have hratio : 1 ≤ x / t := by
        rw [one_le_div ht]
        exact le_of_lt hx
      calc
        ProbabilityTheory.gaussianPDFReal 0 1 x =
            1 * ProbabilityTheory.gaussianPDFReal 0 1 x := by ring
        _ ≤ (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x :=
            mul_le_mul_of_nonneg_right hratio
              (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
  have hcomp' :
      ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume ≤
        (1 / t) * ∫ x : ℝ in Set.Ioi t,
          x * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
    have hrw :
        ∫ x : ℝ in Set.Ioi t,
            (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume =
          (1 / t) * ∫ x : ℝ in Set.Ioi t,
            x * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := by
      have hfun :
          (fun x : ℝ => (x / t) * ProbabilityTheory.gaussianPDFReal 0 1 x) =
            fun x : ℝ => (1 / t) * (x * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
        funext x
        rw [div_eq_mul_inv]
        ring
      rw [hfun]
      exact MeasureTheory.integral_const_mul
        (μ := MeasureTheory.volume.restrict (Set.Ioi t)) (1 / t)
        (fun x : ℝ => x * ProbabilityTheory.gaussianPDFReal 0 1 x)
    simpa [hrw] using hcomp
  have htail :
      ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume ≤
        ProbabilityTheory.gaussianPDFReal 0 1 t / t := by
    calc
      ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume
          ≤ (1 / t) * ∫ x : ℝ in Set.Ioi t,
              x * ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume := hcomp'
      _ = (1 / t) * ProbabilityTheory.gaussianPDFReal 0 1 t := by rw [hxφ_calc]
      _ = ProbabilityTheory.gaussianPDFReal 0 1 t / t := by
            rw [div_eq_mul_inv]
            ring
  have htwo :
      2 * ∫ x : ℝ in Set.Ioi t, ProbabilityTheory.gaussianPDFReal 0 1 x ∂MeasureTheory.volume ≤
        2 * (ProbabilityTheory.gaussianPDFReal 0 1 t / t) :=
    mul_le_mul_of_nonneg_left htail (by norm_num)
  have hφt :
      ProbabilityTheory.gaussianPDFReal 0 1 t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [ProbabilityTheory.gaussianPDFReal_def]
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hsqrt :
      Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    have hprod : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
      rw [← Real.sqrt_mul (show 0 ≤ 2 / Real.pi by positivity)]
      have harg : (2 / Real.pi) * (2 * Real.pi) = 4 := by
        field_simp [Real.pi_ne_zero]
        ring
      rw [harg]
      norm_num
    rw [eq_div_iff (ne_of_gt hsqrt2pi_pos)]
    simpa [mul_comm] using hprod
  have hcalc :
      2 * (ProbabilityTheory.gaussianPDFReal 0 1 t / t) =
        (Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2) := by
    rw [hφt, hsqrt]
    field_simp [ne_of_gt ht, ne_of_gt hsqrt2pi_pos]
  exact le_trans htwo (le_of_eq hcalc)
  /- @proof-region region.target-node.session.a70f7be1b14b9115 end -/

end Statlib.Imported

