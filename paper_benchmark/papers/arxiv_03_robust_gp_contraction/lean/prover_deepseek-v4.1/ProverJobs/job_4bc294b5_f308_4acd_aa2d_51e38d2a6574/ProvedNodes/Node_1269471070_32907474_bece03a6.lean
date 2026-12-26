import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem adversarial_complement_posterior_bound_32907474 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (f0 : ↥F)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (m : ℕ) (hm_le : m ≤ n)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (tau : ℝ) (htau_pos : 0 < tau)
    (w : ℝ → ℝ) (hw_meas : Measurable w)
    (hw_nonneg : ∀ y : ℝ, 0 ≤ w y)
    (hw_le : ∀ y : ℝ, w y ≤ lam)
    (hw_moment : ∀ y : ℝ, y ^ 2 * w y ≤ lam * tau ^ 2)
    (eps : ℝ) (heps_nonneg : 0 ≤ eps) (heps_le : eps ≤ F0)
    (hFn_meas : MeasurableSet {f : ↥F |
      supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal eps})
    (hFn_pos : 0 < prior {f : ↥F |
      supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal eps})
    (S : Set ↥F) (hS : MeasurableSet S)
    (A : Set (SampleSpace d n)) (hA : MeasurableSet A)
    (ΩU : Type*) [MeasurableSpace ΩU]
    (nu : Measure ΩU) [IsProbabilityMeasure nu]
    (T : Adversary d n m ΩU),
    let dens : SampleSpace d n → ↥F → ENNReal := fun dd f =>
      ENNReal.ofReal (Real.exp (- (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i : Fin n, w ((dd i).2) *
          (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2))))
    let post : SampleSpace d n → Measure ↥F := fun dd =>
      prior.withDensity (fun f =>
        (∫⁻ g : ↥F, dens dd g ∂prior)⁻¹ * dens dd f)
    let Fn : Set ↥F := {f : ↥F |
      supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal eps}
    let I : Finset (Fin n) → SampleSpace d n → Set ↥F → ENNReal := fun J dd B =>
      ∫⁻ f in B, ENNReal.ofReal (Real.exp (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i ∈ J, w ((dd i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2)))) ∂prior
    let Jset : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m)
    (∫⁻ dd : SampleSpace d n, post dd S ∂
        contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
      ≤ ENNReal.ofReal (Real.exp ((m : ℝ) * lam / sigma ^ 2 *
            (tau ^ 2 + 4 * F0 ^ 2))) *
          (∫⁻ dd : SampleSpace d n,
            ((⨆ J ∈ Jset, I (Finset.univ \ J) dd S) /
              (⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn)) *
              A.indicator (fun _ => (1 : ENNReal)) dd ∂
            cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
        + cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n Aᶜ := by
  /- @proof-region region.target-node.session.738cc42258084d7e begin -/
  intro d n hn P_X _ sigma hsigma F hF prior _ f0 F0 hF0_pos hF0 m hm_le
    lam hlam_pos hlam_lt tau htau_pos w hw_meas hw_nonneg hw_le hw_moment
    eps heps_nonneg heps_le hFn_meas hFn_pos S hS A hA ΩU _ nu _ T
  dsimp only
  set μ : Measure (SampleSpace d n) :=
    cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n with hμ
  set dens : SampleSpace d n → ↥F → ENNReal := fun dd f =>
      ENNReal.ofReal (Real.exp (- (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i : Fin n, w ((dd i).2) *
          (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2)))) with hdens
  set post : SampleSpace d n → Measure ↥F := fun dd =>
      prior.withDensity (fun f =>
        (∫⁻ g : ↥F, dens dd g ∂prior)⁻¹ * dens dd f) with hpost
  set Fn : Set ↥F := {f : ↥F |
      supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal eps}
    with hFn
  set I : Finset (Fin n) → SampleSpace d n → Set ↥F → ENNReal := fun J dd B =>
      ∫⁻ f in B, ENNReal.ofReal (Real.exp (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i ∈ J, w ((dd i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2)))) ∂prior
    with hI
  set Jset : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m) with hJset
  set L : Finset (Fin n) → SampleSpace d n → ↥F → ℝ := fun J dd f =>
      ((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i ∈ J, w ((dd i).2) *
          (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) with hL
  have hFn_meas' : MeasurableSet Fn := by simpa [hFn] using hFn_meas
  have hFn_pos' : 0 < prior Fn := by simpa [hFn] using hFn_pos
  have hcoeff_nonneg : 0 ≤ (1 : ℝ) / (2 * sigma ^ 2) := by positivity
  have hL_nonneg : ∀ J dd f, 0 ≤ L J dd f := by
    intro J dd f
    simp only [hL]
    refine mul_nonneg hcoeff_nonneg ?_
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nonneg _) (sq_nonneg _))
  have hweight_point : ∀ (y x : ℝ),
      0 ≤ w y * (x - y) ^ 2 ∧
        w y * (x - y) ^ 2 ≤ 2 * lam * (tau ^ 2 + x ^ 2) := by
    intro y x
    constructor
    · exact mul_nonneg (hw_nonneg y) (sq_nonneg _)
    · have hsq : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        nlinarith [sq_nonneg (x + y)]
      calc
        w y * (x - y) ^ 2 ≤ w y * (2 * x ^ 2 + 2 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hw_nonneg y)
        _ = 2 * (w y * x ^ 2) + 2 * (y ^ 2 * w y) := by ring
        _ ≤ 2 * (lam * x ^ 2) + 2 * (lam * tau ^ 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg x)) (by norm_num)
          · exact mul_le_mul_of_nonneg_left (hw_moment y) (by norm_num)
        _ = 2 * lam * (tau ^ 2 + x ^ 2) := by ring
  have hpoint_sup : ∀ (g : (Fin d → ℝ) → ℝ) (B : ℝ), 0 ≤ B →
      supNorm g ≤ ENNReal.ofReal B → ∀ x, |g x| ≤ B := by
    intro g B hB hsup x
    have hmem : ENNReal.ofReal |g x| ≤ supNorm g := by
      simp only [supNorm]
      exact le_iSup (fun y : Fin d → ℝ => ENNReal.ofReal |g y|) x
    have hle : ENNReal.ofReal |g x| ≤ ENNReal.ofReal B := hmem.trans hsup
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle
  have hf0_point : ∀ x : Fin d → ℝ,
      |(f0 : (Fin d → ℝ) → ℝ) x| ≤ F0 :=
    hpoint_sup (f0 : (Fin d → ℝ) → ℝ) F0 (le_of_lt hF0_pos) hF0
  have hfn_point : ∀ f ∈ Fn, ∀ x : Fin d → ℝ,
      |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ eps := by
    intro f hf x
    have hf' : supNorm (fun x : Fin d → ℝ =>
        (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤
          ENNReal.ofReal eps := by simpa [hFn] using hf
    exact hpoint_sup _ eps heps_nonneg hf' x
  have hFn_bound : ∀ f ∈ Fn, ∀ x : Fin d → ℝ,
      ((f : (Fin d → ℝ) → ℝ) x) ^ 2 ≤ 4 * F0 ^ 2 := by
    intro f hf x
    have hdiff := hfn_point f hf x
    have h0 := hf0_point x
    have hfx : |(f : (Fin d → ℝ) → ℝ) x| ≤ 2 * F0 := by
      have htri := abs_add_le
        ((f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x)
        ((f0 : (Fin d → ℝ) → ℝ) x)
      have htri' : |(f : (Fin d → ℝ) → ℝ) x| ≤
          |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| +
            |(f0 : (Fin d → ℝ) → ℝ) x| := by simpa using htri
      linarith
    have hsq : |(f : (Fin d → ℝ) → ℝ) x| ^ 2 ≤ (2 * F0) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hfx 2
    calc
      ((f : (Fin d → ℝ) → ℝ) x) ^ 2 =
          |(f : (Fin d → ℝ) → ℝ) x| ^ 2 := by rw [sq_abs]
      _ ≤ (2 * F0) ^ 2 := hsq
      _ = 4 * F0 ^ 2 := by ring
  have hL_sub : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n) (f : ↥F),
      L J dd f0 - L J dd f =
        ((1 : ℝ) / (2 * sigma ^ 2)) *
          ∑ i ∈ J, w ((dd i).2) *
            ((((f0 : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) -
             (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2)) := by
    intro J dd f
    simp only [hL]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    ring
  have hI_exp : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n) (B : Set ↥F),
      I J dd B = ∫⁻ f in B,
        ENNReal.ofReal (Real.exp (L J dd f0 - L J dd f)) ∂prior := by
    intro J dd B
    rw [hI]
    apply lintegral_congr
    intro f
    rw [hL_sub]
  have hI_factor : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n) (B : Set ↥F),
      I J dd B = ENNReal.ofReal (Real.exp (L J dd f0)) *
        ∫⁻ f in B, ENNReal.ofReal (Real.exp (-L J dd f)) ∂prior := by
    intro J dd B
    rw [hI_exp]
    have hcongr :
        (∫⁻ f in B, ENNReal.ofReal (Real.exp (L J dd f0 - L J dd f)) ∂prior) =
          ∫⁻ f in B, ENNReal.ofReal (Real.exp (L J dd f0)) *
            ENNReal.ofReal (Real.exp (-L J dd f)) ∂prior := by
      apply lintegral_congr
      intro f
      rw [show L J dd f0 - L J dd f = L J dd f0 + (-L J dd f) by ring]
      rw [Real.exp_add]
      exact ENNReal.ofReal_mul (Real.exp_pos _).le
    rw [hcongr]
    rw [lintegral_const_mul']
    exact ENNReal.ofReal_ne_top
  have hmeas_eval : ∀ x : Fin d → ℝ,
      Measurable (fun f : ↥F => (f : (Fin d → ℝ) → ℝ) x) := by
    intro x
    exact (measurable_pi_apply x).comp measurable_subtype_coe
  have hmeas_L : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      Measurable (L J dd) := by
    intro J dd
    simp only [hL]
    refine measurable_const.mul ?_
    refine Finset.measurable_sum J ?_
    intro i hi
    have ha : Measurable (fun f : ↥F =>
        (f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) :=
      (hmeas_eval (dd i).1).sub measurable_const
    have hsq : Measurable (fun f : ↥F =>
        ((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) := by
      simpa only [pow_two] using ha.mul ha
    exact measurable_const.mul hsq
  have hdens_eq : ∀ dd f,
      dens dd f = ENNReal.ofReal (Real.exp (-L Finset.univ dd f)) := by
    intro dd f
    simp only [hdens, hL]
  have hdens_pos : ∀ dd f, 0 < dens dd f := by
    intro dd f
    rw [hdens_eq]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hdens_le_one : ∀ dd f, dens dd f ≤ 1 := by
    intro dd f
    rw [hdens_eq, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
    exact Real.exp_le_one_iff.mpr (by linarith [hL_nonneg Finset.univ dd f])
  have hmeas_expNegL : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      Measurable (fun f : ↥F =>
        ENNReal.ofReal (Real.exp (-L J dd f))) := by
    intro J dd
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (hmeas_L J dd).neg)
  have hmeas_dens : ∀ dd : SampleSpace d n, Measurable (dens dd) := by
    intro dd
    have hm := hmeas_expNegL Finset.univ dd
    simpa only [hdens_eq] using hm
  have hZ_pos : ∀ dd : SampleSpace d n,
      0 < ∫⁻ g : ↥F, dens dd g ∂prior := by
    intro dd
    rw [lintegral_pos_iff_support (hmeas_dens dd)]
    have hsupp : Function.support (dens dd) = Set.univ := by
      ext f
      simp [Function.support, (hdens_pos dd f).ne']
    rw [hsupp]
    simpa using (measure_univ (μ := prior) ▸ (show (0 : ENNReal) < 1 by norm_num))
  have hZ_le_one : ∀ dd : SampleSpace d n,
      (∫⁻ g : ↥F, dens dd g ∂prior) ≤ 1 := by
    intro dd
    calc
      (∫⁻ g : ↥F, dens dd g ∂prior) ≤ ∫⁻ _ : ↥F, (1 : ENNReal) ∂prior := by
        apply lintegral_mono
        intro g
        exact hdens_le_one dd g
      _ = 1 := by simp
  have hrestrict_pos : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      0 < ∫⁻ f in Fn, ENNReal.ofReal (Real.exp (-L J dd f)) ∂prior := by
    intro J dd
    rw [lintegral_pos_iff_support (hmeas_expNegL J dd)]
    have hsupp : Function.support (fun f : ↥F =>
        ENNReal.ofReal (Real.exp (-L J dd f))) = Set.univ := by
      ext f
      simp only [Function.support, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hsupp]
    simpa using hFn_pos'
  have hI_Fn_pos : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      0 < I J dd Fn := by
    intro J dd
    rw [hI_factor]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (hrestrict_pos J dd).ne'
  set Oset : SampleSpace d n → ΩU → Finset (Fin n) :=
      fun dd u => Finset.univ.filter (fun i : Fin n => dd i ≠ T.1 dd u i)
    with hOset
  have hO_card : ∀ dd u, (Oset dd u).card ≤ m := by
    intro dd u
    simpa [coordinateDifferenceCount, hOset] using T.2.2 dd u
  have hO_mem : ∀ dd u, Oset dd u ∈ Jset := by
    intro dd u
    rw [hJset]
    simp [hO_card dd u]
  have hK_eq : ∀ dd u, ∀ i ∈ Finset.univ \ Oset dd u,
      T.1 dd u i = dd i := by
    intro dd u i hi
    have hi' := Finset.mem_sdiff.mp hi
    have hnot : ¬ dd i ≠ T.1 dd u i := by
      intro hne
      exact hi'.2 (by simp [hOset, hne])
    exact (not_not.mp hnot).symm
  have hLK_eq : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F),
      L (Finset.univ \ Oset dd u) dd f =
        L (Finset.univ \ Oset dd u) (T.1 dd u) f := by
    intro dd u f
    simp only [hL]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := hK_eq dd u i hi
    simp only [h]
  have hc_lam : (1 / (2 * sigma ^ 2)) * (2 * lam) = lam / sigma ^ 2 := by
    field_simp [hsigma.ne']
  have hLO_bound : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F),
      L (Oset dd u) (T.1 dd u) f ≤
        lam / sigma ^ 2 * ∑ i ∈ Oset dd u,
          (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) ((T.1 dd u i).1)) ^ 2) := by
    intro dd u f
    simp only [hL]
    calc
      (1 / (2 * sigma ^ 2)) *
          ∑ i ∈ Oset dd u, w ((T.1 dd u i).2) *
            (((f : (Fin d → ℝ) → ℝ) (T.1 dd u i).1 - (T.1 dd u i).2) ^ 2) ≤
          (1 / (2 * sigma ^ 2)) *
            ∑ i ∈ Oset dd u, 2 * lam *
              (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) (T.1 dd u i).1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
        refine Finset.sum_le_sum ?_
        intro i hi
        exact (hweight_point _ _).2
      _ = (1 / (2 * sigma ^ 2) * (2 * lam)) *
            ∑ i ∈ Oset dd u,
              (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) (T.1 dd u i).1) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = lam / sigma ^ 2 * ∑ i ∈ Oset dd u,
            (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) (T.1 dd u i).1) ^ 2) := by
        rw [hc_lam]
  set P : ℝ := (m : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2) with hP
  have hLO_penalty : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F), f ∈ Fn →
      L (Oset dd u) (T.1 dd u) f ≤ P := by
    intro dd u f hf
    have hsumle : (∑ i ∈ Oset dd u,
          (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) ((T.1 dd u i).1)) ^ 2)) ≤
        ∑ _i ∈ Oset dd u, (tau ^ 2 + 4 * F0 ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hb := hFn_bound f hf (T.1 dd u i).1
      linarith
    have hsumconst : (∑ _i ∈ Oset dd u, (tau ^ 2 + 4 * F0 ^ 2)) =
        ((Oset dd u).card : ℝ) * (tau ^ 2 + 4 * F0 ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Oset dd u).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hO_card dd u
    have hbase_nonneg : 0 ≤ tau ^ 2 + 4 * F0 ^ 2 := by positivity
    have hcoeff2_nonneg : 0 ≤ lam / sigma ^ 2 := by positivity
    calc
      L (Oset dd u) (T.1 dd u) f ≤
          lam / sigma ^ 2 * (∑ i ∈ Oset dd u,
            (tau ^ 2 + ((f : (Fin d → ℝ) → ℝ) ((T.1 dd u i).1)) ^ 2)) :=
        hLO_bound dd u f
      _ ≤ lam / sigma ^ 2 * (((Oset dd u).card : ℝ) * (tau ^ 2 + 4 * F0 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff2_nonneg
        rwa [hsumconst] at hsumle
      _ ≤ lam / sigma ^ 2 * ((m : ℝ) * (tau ^ 2 + 4 * F0 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff2_nonneg
        exact mul_le_mul_of_nonneg_right hcard hbase_nonneg
      _ = P := by rw [hP]; ring
  have hL_split : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F),
      L Finset.univ (T.1 dd u) f =
        L (Finset.univ \ Oset dd u) (T.1 dd u) f + L (Oset dd u) (T.1 dd u) f := by
    intro dd u f
    have hcover : Oset dd u ∪ (Finset.univ \ Oset dd u) = Finset.univ := by
      ext i
      simp
    have hdisj : Disjoint (Oset dd u) (Finset.univ \ Oset dd u) := by
      rw [Finset.disjoint_left]
      intro i hi hk
      exact (Finset.mem_sdiff.mp hk).2 hi
    simp only [hL]
    conv_lhs => rw [← hcover]
    rw [Finset.sum_union hdisj]
    ring
  have hL_K_le : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F),
      L (Finset.univ \ Oset dd u) dd f ≤ L Finset.univ (T.1 dd u) f := by
    intro dd u f
    rw [hL_split, ← hLK_eq dd u f]
    exact le_add_of_nonneg_right (hL_nonneg _ _ _)
  have hL_full_le : ∀ (dd : SampleSpace d n) (u : ΩU) (f : ↥F), f ∈ Fn →
      L Finset.univ (T.1 dd u) f ≤
        L (Finset.univ \ Oset dd u) dd f + P := by
    intro dd u f hf
    rw [hL_split, ← hLK_eq dd u f]
    exact add_le_add_right (hLO_penalty dd u f hf) _
  set C : ENNReal := ENNReal.ofReal (Real.exp P) with hC
  set q : ENNReal := ENNReal.ofReal (Real.exp (-P)) with hq
  have hdens_upper_all : ∀ dd u f,
      dens (T.1 dd u) f ≤
        ENNReal.ofReal (Real.exp (-L (Finset.univ \ Oset dd u) dd f)) := by
    intro dd u f
    have hle := hL_K_le dd u f
    rw [hdens_eq]
    refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mpr ?_
    exact Real.exp_le_exp.mpr (by linarith)
  have hdens_lower_Fn : ∀ dd u f, f ∈ Fn →
      q * ENNReal.ofReal (Real.exp (-L (Finset.univ \ Oset dd u) dd f)) ≤
        dens (T.1 dd u) f := by
    intro dd u f hf
    have hle := hL_full_le dd u f hf
    rw [hdens_eq]
    rw [hq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpost_apply : ∀ (dd : SampleSpace d n) (B : Set ↥F), MeasurableSet B →
      post dd B = (∫⁻ g : ↥F, dens dd g ∂prior)⁻¹ *
        ∫⁻ f in B, dens dd f ∂prior := by
    intro dd B hB
    rw [hpost]
    rw [withDensity_apply _ hB]
    rw [lintegral_const_mul _ (hmeas_dens dd)]
  have hCq : C * q = 1 := by
    rw [hC, hq, ← ENNReal.ofReal_mul (Real.exp_pos P).le]
    rw [← Real.exp_add]
    simp
  have hpost_le_IK : ∀ (dd : SampleSpace d n) (u : ΩU),
      post (T.1 dd u) S ≤
        C * (I (Finset.univ \ Oset dd u) dd S /
             I (Finset.univ \ Oset dd u) dd Fn) := by
    intro dd u
    set K : Finset (Fin n) := Finset.univ \ Oset dd u with hKdef
    set E0 : ENNReal := ENNReal.ofReal (Real.exp (L K dd f0)) with hE0def
    set densK : ↥F → ENNReal := fun f =>
      ENNReal.ofReal (Real.exp (-L K dd f)) with hdensKdef
    set N' : ENNReal := ∫⁻ f in S, dens (T.1 dd u) f ∂prior with hN'def
    set Z' : ENNReal := ∫⁻ g : ↥F, dens (T.1 dd u) g ∂prior with hZ'def
    set NK : ENNReal := ∫⁻ f in S, densK f ∂prior with hNKdef
    set MK : ENNReal := ∫⁻ f in Fn, densK f ∂prior with hMKdef
    have hZ'_pos : 0 < Z' := by
      rw [hZ'def]
      exact hZ_pos (T.1 dd u)
    have hZ'_le_one : Z' ≤ 1 := by
      rw [hZ'def]
      exact hZ_le_one (T.1 dd u)
    have hZ'_ne0 : Z' ≠ 0 := hZ'_pos.ne'
    have hZ'_ne_top : Z' ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hZ'_le_one ENNReal.one_lt_top)
    have hN'_le_NK : N' ≤ NK := by
      rw [hN'def, hNKdef, hdensKdef]
      apply lintegral_mono
      intro f
      exact hdens_upper_all dd u f
    have hdensK_le_one : ∀ f, densK f ≤ 1 := by
      intro f
      rw [hdensKdef, ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
      exact Real.exp_le_one_iff.mpr (by linarith [hL_nonneg K dd f])
    have hNK_le_one : NK ≤ 1 := by
      rw [hNKdef]
      calc
        (∫⁻ f in S, densK f ∂prior) ≤ ∫⁻ _f in S, (1 : ENNReal) ∂prior := by
          apply lintegral_mono
          intro f
          exact hdensK_le_one f
        _ ≤ ∫⁻ _f in (Set.univ : Set ↥F), (1 : ENNReal) ∂prior :=
          lintegral_mono_set (Set.subset_univ S)
        _ = 1 := by simp
    have hMK_le_one : MK ≤ 1 := by
      rw [hMKdef]
      calc
        (∫⁻ f in Fn, densK f ∂prior) ≤ ∫⁻ _f in Fn, (1 : ENNReal) ∂prior := by
          apply lintegral_mono
          intro f
          exact hdensK_le_one f
        _ ≤ ∫⁻ _f in (Set.univ : Set ↥F), (1 : ENNReal) ∂prior :=
          lintegral_mono_set (Set.subset_univ Fn)
        _ = 1 := by simp
    have hMK_pos : 0 < MK := by
      rw [hMKdef, hdensKdef]
      exact hrestrict_pos K dd
    have hMK_ne0 : MK ≠ 0 := hMK_pos.ne'
    have hMK_ne_top : MK ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hMK_le_one ENNReal.one_lt_top)
    have hZ'_ge : q * MK ≤ Z' := by
      have hleft :
          (∫⁻ f in Fn, q * densK f ∂prior) ≤
            (∫⁻ f in Fn, dens (T.1 dd u) f ∂prior) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hFn_meas'] with f hf
        exact hdens_lower_Fn dd u f hf
      have hconst : (∫⁻ f in Fn, q * densK f ∂prior) = q * MK := by
        rw [hMKdef]
        rw [lintegral_const_mul q (by simpa [hdensKdef] using hmeas_expNegL K dd)]
      have hright :
          (∫⁻ f in Fn, dens (T.1 dd u) f ∂prior) ≤ Z' := by
        rw [hZ'def]
        simpa using (lintegral_mono_set (μ := prior)
          (f := dens (T.1 dd u)) (s := Fn) (t := Set.univ) (Set.subset_univ Fn))
      calc
        q * MK = (∫⁻ f in Fn, q * densK f ∂prior) := hconst.symm
        _ ≤ (∫⁻ f in Fn, dens (T.1 dd u) f ∂prior) := hleft
        _ ≤ Z' := hright
    have hE0_pos : 0 < E0 := by
      rw [hE0def]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hE0_ne0 : E0 ≠ 0 := hE0_pos.ne'
    have hE0_ne_top : E0 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hIK_S_eq : I K dd S = E0 * NK := by
      simpa [hE0def, hNKdef, hdensKdef] using hI_factor K dd S
    have hIK_Fn_eq : I K dd Fn = E0 * MK := by
      simpa [hE0def, hMKdef, hdensKdef] using hI_factor K dd Fn
    have hratio : I K dd S / I K dd Fn = NK / MK := by
      rw [hIK_S_eq, hIK_Fn_eq]
      exact ENNReal.mul_div_mul_left NK MK hE0_ne0 hE0_ne_top
    have hB_eq : C * (I K dd S / I K dd Fn) * (q * MK) = NK := by
      calc
        C * (I K dd S / I K dd Fn) * (q * MK) =
            C * (NK / MK) * (q * MK) := by rw [hratio]
        _ = (C * q) * ((NK / MK) * MK) := by ring
        _ = 1 * NK := by
          rw [hCq, ENNReal.div_mul_cancel hMK_ne0 hMK_ne_top]
        _ = NK := by simp
    have hN'_le_BZ : N' ≤ C * (I K dd S / I K dd Fn) * Z' := by
      calc
        N' ≤ NK := hN'_le_NK
        _ = C * (I K dd S / I K dd Fn) * (q * MK) := hB_eq.symm
        _ ≤ C * (I K dd S / I K dd Fn) * Z' :=
          mul_le_mul_of_nonneg_left hZ'_ge (zero_le _)
    have hpost_eq : post (T.1 dd u) S = N' / Z' := by
      rw [hpost_apply (T.1 dd u) S hS]
      rw [← hN'def, ← hZ'def]
      rw [← ENNReal.div_eq_inv_mul]
    rw [hpost_eq]
    rw [ENNReal.div_le_iff hZ'_ne0 hZ'_ne_top]
    exact hN'_le_BZ
  set B0 : ℝ := (n : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + F0 ^ 2) with hB0
  set B1 : ℝ := (n : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2) with hB1
  have hcard_le_n : ∀ J : Finset (Fin n), (J.card : ℝ) ≤ (n : ℝ) := by
    intro J
    have hc : J.card ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ J)
      simpa using this
    exact_mod_cast hc
  have hf0_sq : ∀ x : Fin d → ℝ,
      ((f0 : (Fin d → ℝ) → ℝ) x) ^ 2 ≤ F0 ^ 2 := by
    intro x
    have hsq : |(f0 : (Fin d → ℝ) → ℝ) x| ^ 2 ≤ F0 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hf0_point x) 2
    simpa [sq_abs] using hsq
  have hcoeff2_nonneg : 0 ≤ lam / sigma ^ 2 := by positivity
  have hL_f0_le : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      L J dd f0 ≤ B0 := by
    intro J dd
    simp only [hL]
    calc
      (1 / (2 * sigma ^ 2)) *
          ∑ i ∈ J, w ((dd i).2) *
            (((f0 : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) ≤
          (1 / (2 * sigma ^ 2)) *
            ∑ _i ∈ J, 2 * lam * (tau ^ 2 + F0 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
        refine Finset.sum_le_sum ?_
        intro i hi
        have hp := (hweight_point (dd i).2 ((f0 : (Fin d → ℝ) → ℝ) (dd i).1)).2
        have hs := hf0_sq (dd i).1
        have hle : 2 * lam * (tau ^ 2 +
            ((f0 : (Fin d → ℝ) → ℝ) (dd i).1) ^ 2) ≤
              2 * lam * (tau ^ 2 + F0 ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact hp.trans hle
      _ = (1 / (2 * sigma ^ 2) * (2 * lam)) *
            ∑ _i ∈ J, (tau ^ 2 + F0 ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = lam / sigma ^ 2 * (((J.card : ℕ) : ℝ) * (tau ^ 2 + F0 ^ 2)) := by
        rw [hc_lam, Finset.sum_const, nsmul_eq_mul]
      _ ≤ lam / sigma ^ 2 * ((n : ℝ) * (tau ^ 2 + F0 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff2_nonneg
        exact mul_le_mul_of_nonneg_right (hcard_le_n J) (by positivity)
      _ = B0 := by rw [hB0]; ring
  have hL_f_le : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n) (f : ↥F),
      f ∈ Fn → L J dd f ≤ B1 := by
    intro J dd f hf
    simp only [hL]
    calc
      (1 / (2 * sigma ^ 2)) *
          ∑ i ∈ J, w ((dd i).2) *
            (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) ≤
          (1 / (2 * sigma ^ 2)) *
            ∑ _i ∈ J, 2 * lam * (tau ^ 2 + 4 * F0 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
        refine Finset.sum_le_sum ?_
        intro i hi
        have hp := (hweight_point (dd i).2 ((f : (Fin d → ℝ) → ℝ) (dd i).1)).2
        have hs := hFn_bound f hf (dd i).1
        have hle : 2 * lam * (tau ^ 2 +
            ((f : (Fin d → ℝ) → ℝ) (dd i).1) ^ 2) ≤
              2 * lam * (tau ^ 2 + 4 * F0 ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact hp.trans hle
      _ = (1 / (2 * sigma ^ 2) * (2 * lam)) *
            ∑ _i ∈ J, (tau ^ 2 + 4 * F0 ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = lam / sigma ^ 2 *
            (((J.card : ℕ) : ℝ) * (tau ^ 2 + 4 * F0 ^ 2)) := by
        rw [hc_lam, Finset.sum_const, nsmul_eq_mul]
      _ ≤ lam / sigma ^ 2 * ((n : ℝ) * (tau ^ 2 + 4 * F0 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoeff2_nonneg
        exact mul_le_mul_of_nonneg_right (hcard_le_n J) (by positivity)
      _ = B1 := by rw [hB1]; ring
  have hconst_Fn : ∀ c : ENNReal,
      (∫⁻ _f in Fn, c ∂prior) = c * prior Fn := by
    intro c
    calc
      (∫⁻ _f in Fn, c ∂prior) = ∫⁻ _f in Fn, c * (1 : ENNReal) ∂prior := by simp
      _ = c * ∫⁻ _f in Fn, (1 : ENNReal) ∂prior :=
        lintegral_const_mul c measurable_const
      _ = c * prior Fn := by simp
  have hI_Fn_lower : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      ENNReal.ofReal (Real.exp (-B1)) * prior Fn ≤ I J dd Fn := by
    intro J dd
    have hmono :
        (∫⁻ _f in Fn, ENNReal.ofReal (Real.exp (-B1)) ∂prior) ≤ I J dd Fn := by
      rw [hI_exp]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hFn_meas'] with f hf
      have hLf := hL_f_le J dd f hf
      have hL0 := hL_nonneg J dd f0
      have hdiff : -B1 ≤ L J dd f0 - L J dd f := by linarith
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mpr
        (Real.exp_le_exp.mpr hdiff)
    calc
      ENNReal.ofReal (Real.exp (-B1)) * prior Fn =
          ∫⁻ _f in Fn, ENNReal.ofReal (Real.exp (-B1)) ∂prior :=
        (hconst_Fn _).symm
      _ ≤ I J dd Fn := hmono
  have hI_Fn_upper : ∀ (J : Finset (Fin n)) (dd : SampleSpace d n),
      I J dd Fn ≤ ENNReal.ofReal (Real.exp B0) * prior Fn := by
    intro J dd
    have hmono : I J dd Fn ≤
        (∫⁻ _f in Fn, ENNReal.ofReal (Real.exp B0) ∂prior) := by
      rw [hI_exp]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hFn_meas'] with f hf
      have hL0 := hL_f0_le J dd
      have hLf := hL_nonneg J dd f
      have hdiff : L J dd f0 - L J dd f ≤ B0 := by linarith
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mpr
        (Real.exp_le_exp.mpr hdiff)
    calc
      I J dd Fn ≤ ∫⁻ _f in Fn, ENNReal.ofReal (Real.exp B0) ∂prior := hmono
      _ = ENNReal.ofReal (Real.exp B0) * prior Fn := hconst_Fn _
  have hupper_finite : ENNReal.ofReal (Real.exp B0) * prior Fn < ⊤ := by
    have hprior_le_one : prior Fn ≤ 1 := by
      simpa using measure_mono (μ := prior) (Set.subset_univ (s := Fn))
    have hc_le : ENNReal.ofReal (Real.exp B0) * prior Fn ≤
        ENNReal.ofReal (Real.exp B0) := by
      simpa using mul_le_mul_of_nonneg_left hprior_le_one (zero_le _)
    have hc_lt : ENNReal.ofReal (Real.exp B0) < ⊤ :=
      lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hc_le hc_lt
  have hcInf_pos : 0 < ENNReal.ofReal (Real.exp (-B1)) * prior Fn := by
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      hFn_pos'.ne'
  have hratio_le_sup_inf : ∀ (dd : SampleSpace d n) (u : ΩU),
      I (Finset.univ \ Oset dd u) dd S /
          I (Finset.univ \ Oset dd u) dd Fn ≤
        (⨆ J ∈ Jset, I (Finset.univ \ J) dd S) /
          (⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn) := by
    intro dd u
    set K : Finset (Fin n) := Finset.univ \ Oset dd u with hKdef
    set MaxS : ENNReal := ⨆ J ∈ Jset, I (Finset.univ \ J) dd S with hMaxS
    set MinFn : ENNReal := ⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn with hMinFn
    have hMin_ge : ENNReal.ofReal (Real.exp (-B1)) * prior Fn ≤ MinFn := by
      rw [hMinFn]
      apply le_iInf
      intro J
      apply le_iInf
      intro hJ
      exact hI_Fn_lower (Finset.univ \ J) dd
    have hMin_pos : 0 < MinFn := lt_of_lt_of_le hcInf_pos hMin_ge
    have hMin_le : MinFn ≤ I K dd Fn := by
      rw [hMinFn, hKdef]
      have h1 : (⨅ J, ⨅ (_ : J ∈ Jset), I (Finset.univ \ J) dd Fn) ≤
          ⨅ (_ : Oset dd u ∈ Jset),
            I (Finset.univ \ Oset dd u) dd Fn :=
        iInf_le (fun J => ⨅ (_ : J ∈ Jset), I (Finset.univ \ J) dd Fn)
          (Oset dd u)
      have h2 : (⨅ (_ : Oset dd u ∈ Jset),
            I (Finset.univ \ Oset dd u) dd Fn) ≤
          I (Finset.univ \ Oset dd u) dd Fn :=
        iInf_le (fun _ : Oset dd u ∈ Jset =>
          I (Finset.univ \ Oset dd u) dd Fn) (hO_mem dd u)
      exact h1.trans h2
    have hSup_ge : I K dd S ≤ MaxS := by
      rw [hMaxS, hKdef]
      have h1 : I (Finset.univ \ Oset dd u) dd S ≤
          ⨆ (_ : Oset dd u ∈ Jset),
            I (Finset.univ \ Oset dd u) dd S :=
        le_iSup (fun _ : Oset dd u ∈ Jset =>
          I (Finset.univ \ Oset dd u) dd S) (hO_mem dd u)
      have h2 : (⨆ (_ : Oset dd u ∈ Jset),
            I (Finset.univ \ Oset dd u) dd S) ≤
          ⨆ J, ⨆ (_ : J ∈ Jset), I (Finset.univ \ J) dd S :=
        le_iSup (fun J => ⨆ (_ : J ∈ Jset), I (Finset.univ \ J) dd S)
          (Oset dd u)
      exact h1.trans h2
    have hIKFn_pos : 0 < I K dd Fn := hI_Fn_pos K dd
    have hIKFn_ne0 : I K dd Fn ≠ 0 := hIKFn_pos.ne'
    have hIKFn_lt_top : I K dd Fn < ⊤ :=
      lt_of_le_of_lt (hI_Fn_upper K dd) hupper_finite
    have hIKFn_ne_top : I K dd Fn ≠ ⊤ := ne_of_lt hIKFn_lt_top
    have hMin_ne0 : MinFn ≠ 0 := hMin_pos.ne'
    have hMin_ne_top : MinFn ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hMin_le hIKFn_lt_top)
    rw [ENNReal.div_le_iff hIKFn_ne0 hIKFn_ne_top]
    calc
      I K dd S ≤ MaxS := hSup_ge
      _ = (MaxS / MinFn) * MinFn :=
        (ENNReal.div_mul_cancel hMin_ne0 hMin_ne_top).symm
      _ ≤ (MaxS / MinFn) * (I K dd Fn) :=
        mul_le_mul_of_nonneg_left hMin_le (zero_le _)
  have hpost_le_ratio : ∀ (dd : SampleSpace d n) (u : ΩU),
      post (T.1 dd u) S ≤
        C * ((⨆ J ∈ Jset, I (Finset.univ \ J) dd S) /
          (⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn)) := by
    intro dd u
    exact (hpost_le_IK dd u).trans
      (mul_le_mul_of_nonneg_left (hratio_le_sup_inf dd u) (zero_le C))
  have hpost_le_one : ∀ dd : SampleSpace d n, post dd S ≤ 1 := by
    intro dd
    set Z : ENNReal := ∫⁻ g : ↥F, dens dd g ∂prior with hZdef
    set N : ENNReal := ∫⁻ f in S, dens dd f ∂prior with hNdef
    have hZpos : 0 < Z := by
      rw [hZdef]
      exact hZ_pos dd
    have hZne0 : Z ≠ 0 := hZpos.ne'
    have hZle1 : Z ≤ 1 := by
      rw [hZdef]
      exact hZ_le_one dd
    have hZnetop : Z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hZle1 ENNReal.one_lt_top)
    have hNle : N ≤ Z := by
      rw [hNdef, hZdef]
      simpa using (lintegral_mono_set (μ := prior)
        (f := dens dd) (s := S) (t := Set.univ) (Set.subset_univ S))
    have hposteq : post dd S = N / Z := by
      rw [hpost_apply dd S hS, ← hNdef, ← hZdef, ← ENNReal.div_eq_inv_mul]
    rw [hposteq, ENNReal.div_le_iff hZne0 hZnetop]
    simpa using hNle
  set Ratio : SampleSpace d n → ENNReal := fun dd =>
      (⨆ J ∈ Jset, I (Finset.univ \ J) dd S) /
        (⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn) with hRatio
  let grid : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun n x j =>
    (Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) / ((2 : ℝ) ^ n)
  have hgrid_meas : ∀ n : ℕ,
      Measurable (fun p : ↥F × (Fin d → ℝ) =>
        (p.1 : (Fin d → ℝ) → ℝ) (grid n p.2)) := by
    intro n
    intro s hs
    let floorVec : (Fin d → ℝ) → (Fin d → ℤ) :=
      fun x j => Int.floor (((2 : ℝ) ^ n) * x j)
    let z : (Fin d → ℤ) → (Fin d → ℝ) :=
      fun k j => (k j : ℝ) / ((2 : ℝ) ^ n)
    have hpre :
        (fun p : ↥F × (Fin d → ℝ) =>
          (p.1 : (Fin d → ℝ) → ℝ) (grid n p.2)) ⁻¹' s =
          ⋃ k : Fin d → ℤ,
            ({p : ↥F × (Fin d → ℝ) | floorVec p.2 = k} ∩
              {p : ↥F × (Fin d → ℝ) |
                (p.1 : (Fin d → ℝ) → ℝ) (z k) ∈ s}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_setOf_eq]
      constructor
      · intro hp
        refine ⟨floorVec p.2, rfl, ?_⟩
        simpa [grid, floorVec, z] using hp
      · rintro ⟨k, hk, hpk⟩
        subst hk
        simpa [grid, floorVec, z] using hpk
    have hfloor_meas : Measurable (fun x : Fin d → ℝ => floorVec x) := by
      rw [measurable_pi_iff]
      intro j
      exact Int.measurable_floor.comp
        (measurable_const.mul (measurable_pi_apply j))
    have hfloor_p : Measurable
        (fun p : ↥F × (Fin d → ℝ) => floorVec p.2) :=
      hfloor_meas.comp measurable_snd
    have hE : ∀ k : Fin d → ℤ,
        MeasurableSet {p : ↥F × (Fin d → ℝ) | floorVec p.2 = k} := by
      intro k
      have hsing : MeasurableSet ({k} : Set (Fin d → ℤ)) :=
        (isClosed_singleton : IsClosed ({k} : Set (Fin d → ℤ))).measurableSet
      simpa [Set.preimage, Set.mem_singleton_iff] using hfloor_p hsing
    have hG : ∀ k : Fin d → ℤ,
        MeasurableSet {p : ↥F × (Fin d → ℝ) |
          (p.1 : (Fin d → ℝ) → ℝ) (z k) ∈ s} := by
      intro k
      have hm : Measurable (fun p : ↥F × (Fin d → ℝ) =>
          (p.1 : (Fin d → ℝ) → ℝ) (z k)) :=
        (hmeas_eval (z k)).comp measurable_fst
      exact hm hs
    rw [hpre]
    exact MeasurableSet.iUnion (fun k => (hE k).inter (hG k))
  have hgrid_tendsto : ∀ x : Fin d → ℝ,
      Tendsto (fun n : ℕ => grid n x) atTop (𝓝 x) := by
    intro x
    rw [tendsto_pi_nhds]
    intro j
    have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hbound : ∀ n : ℕ,
        |grid n x j - x j| ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have ha : 0 < (2 : ℝ) ^ n := by positivity
      have h1 : (Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) ≤
          ((2 : ℝ) ^ n) * x j := Int.floor_le _
      have h2 : ((2 : ℝ) ^ n) * x j <
          (Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hdiff : |(Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) -
          ((2 : ℝ) ^ n) * x j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have heq : grid n x j - x j =
          ((Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) -
            ((2 : ℝ) ^ n) * x j) / ((2 : ℝ) ^ n) := by
        simp only [grid]
        field_simp [ha.ne']
      rw [heq, abs_div, abs_of_pos ha]
      calc
        |(Int.floor (((2 : ℝ) ^ n) * x j) : ℝ) -
              ((2 : ℝ) ^ n) * x j| / ((2 : ℝ) ^ n) ≤
            1 / ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hdiff ha.le
        _ = (1 / 2 : ℝ) ^ n := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    have hbounds : ∀ n : ℕ,
        x j - (1 / 2 : ℝ) ^ n ≤ grid n x j ∧
          grid n x j ≤ x j + (1 / 2 : ℝ) ^ n := by
      intro n
      have h := abs_le.mp (hbound n)
      constructor <;> linarith
    have hlow : Tendsto (fun n : ℕ => x j - (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (x j)) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x j) atTop (𝓝 (x j))).sub hpow)
    have hup : Tendsto (fun n : ℕ => x j + (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (x j)) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x j) atTop (𝓝 (x j))).add hpow)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
      (fun n => (hbounds n).1) (fun n => (hbounds n).2)
  have hjoint_eval : Measurable (fun p : ↥F × (Fin d → ℝ) =>
      (p.1 : (Fin d → ℝ) → ℝ) p.2) := by
    apply measurable_of_tendsto_metrizable hgrid_meas
    rw [tendsto_pi_nhds]
    intro p
    exact ((hF (p.1 : (Fin d → ℝ) → ℝ) p.1.2).1.tendsto p.2).comp
      (hgrid_tendsto p.2)
  have hx_coord : ∀ i : Fin n, Measurable
      (fun p : SampleSpace d n × ↥F => (p.1 i).1) := by
    intro i
    exact measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hy_coord : ∀ i : Fin n, Measurable
      (fun p : SampleSpace d n × ↥F => (p.1 i).2) := by
    intro i
    exact measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  have hxgrid_comp : ∀ (i : Fin n) (n0 : ℕ), Measurable
      (fun p : SampleSpace d n × ↥F =>
        (p.2 : (Fin d → ℝ) → ℝ) (grid n0 ((p.1 i).1))) := by
    intro i n0
    intro s hs
    let floorVec : (Fin d → ℝ) → (Fin d → ℤ) :=
      fun x j => Int.floor (((2 : ℝ) ^ n0) * x j)
    let z : (Fin d → ℤ) → (Fin d → ℝ) :=
      fun k j => (k j : ℝ) / ((2 : ℝ) ^ n0)
    have hpre :
        (fun p : SampleSpace d n × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) (grid n0 ((p.1 i).1))) ⁻¹' s =
          ⋃ k : Fin d → ℤ,
            ({p : SampleSpace d n × ↥F |
                floorVec ((p.1 i).1) = k} ∩
              {p : SampleSpace d n × ↥F |
                (p.2 : (Fin d → ℝ) → ℝ) (z k) ∈ s}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_setOf_eq]
      constructor
      · intro hp
        refine ⟨floorVec ((p.1 i).1), rfl, ?_⟩
        simpa [grid, floorVec, z] using hp
      · rintro ⟨k, hk, hpk⟩
        subst hk
        simpa [grid, floorVec, z] using hpk
    have hfloor_meas : Measurable (fun x : Fin d → ℝ => floorVec x) := by
      rw [measurable_pi_iff]
      intro j
      exact Int.measurable_floor.comp
        (measurable_const.mul (measurable_pi_apply j))
    have hfloor_p : Measurable (fun p : SampleSpace d n × ↥F =>
        floorVec ((p.1 i).1)) :=
      hfloor_meas.comp (hx_coord i)
    have hE : ∀ k : Fin d → ℤ,
        MeasurableSet {p : SampleSpace d n × ↥F |
          floorVec ((p.1 i).1) = k} := by
      intro k
      have hsing : MeasurableSet ({k} : Set (Fin d → ℤ)) :=
        (isClosed_singleton : IsClosed ({k} : Set (Fin d → ℤ))).measurableSet
      simpa [Set.preimage, Set.mem_singleton_iff] using hfloor_p hsing
    have hG : ∀ k : Fin d → ℤ,
        MeasurableSet {p : SampleSpace d n × ↥F |
          (p.2 : (Fin d → ℝ) → ℝ) (z k) ∈ s} := by
      intro k
      have hm : Measurable (fun p : SampleSpace d n × ↥F =>
          (p.2 : (Fin d → ℝ) → ℝ) (z k)) :=
        (hmeas_eval (z k)).comp measurable_snd
      exact hm hs
    rw [hpre]
    exact MeasurableSet.iUnion (fun k => (hE k).inter (hG k))
  have heval_coord : ∀ i : Fin n, Measurable
      (fun p : SampleSpace d n × ↥F =>
        (p.2 : (Fin d → ℝ) → ℝ) ((p.1 i).1)) := by
    intro i
    apply measurable_of_tendsto_metrizable (fun n0 => hxgrid_comp i n0)
    rw [tendsto_pi_nhds]
    intro p
    exact ((hF (p.2 : (Fin d → ℝ) → ℝ) p.2.2).1.tendsto ((p.1 i).1)).comp
      (hgrid_tendsto ((p.1 i).1))
  have hDensJoint : Measurable
      (fun p : SampleSpace d n × ↥F => dens p.1 p.2) := by
    have hterm : ∀ i : Fin n, Measurable
        (fun p : SampleSpace d n × ↥F =>
          w ((p.1 i).2) *
            (((p.2 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)) := by
      intro i
      have hdiff := (heval_coord i).sub (hy_coord i)
      have hsq : Measurable (fun p : SampleSpace d n × ↥F =>
          (((p.2 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)) := by
        simpa only [pow_two] using hdiff.mul hdiff
      exact (hw_meas.comp (hy_coord i)).mul hsq
    have hsum : Measurable (fun p : SampleSpace d n × ↥F =>
        ∑ i : Fin n, w ((p.1 i).2) *
          (((p.2 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)) :=
      Finset.measurable_sum Finset.univ (fun i _ => hterm i)
    have harg : Measurable (fun p : SampleSpace d n × ↥F =>
        -(((1 : ℝ) / (2 * sigma ^ 2)) *
          ∑ i : Fin n, w ((p.1 i).2) *
            (((p.2 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2))) :=
      (measurable_const.mul hsum).neg
    have hexp := Real.continuous_exp.measurable.comp harg
    have hm := ENNReal.measurable_ofReal.comp hexp
    simpa [hdens] using hm
  have hIinterJoint : ∀ (J : Finset (Fin n)), Measurable
      (fun p : SampleSpace d n × ↥F =>
        ENNReal.ofReal (Real.exp (((1 : ℝ) / (2 * sigma ^ 2)) *
          ∑ i ∈ J, w ((p.1 i).2) *
            ((((f0 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2) -
             (((p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2))))) := by
    intro J
    have hterm : ∀ i : Fin n, Measurable
        (fun p : SampleSpace d n × ↥F =>
          w ((p.1 i).2) *
            ((((f0 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2) -
             (((p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2))) := by
      intro i
      have hf0eval : Measurable (fun p : SampleSpace d n × ↥F =>
          (f0 : (Fin d → ℝ) → ℝ) (p.1 i).1) :=
        (hF (f0 : (Fin d → ℝ) → ℝ) f0.2).1.measurable.comp (hx_coord i)
      have hdiff0 := hf0eval.sub (hy_coord i)
      have hsq0 : Measurable (fun p : SampleSpace d n × ↥F =>
          (((f0 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2)) := by
        simpa only [pow_two] using hdiff0.mul hdiff0
      have hdiff := (heval_coord i).sub (hy_coord i)
      have hsq : Measurable (fun p : SampleSpace d n × ↥F =>
          (((p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2)) := by
        simpa only [pow_two] using hdiff.mul hdiff
      exact (hw_meas.comp (hy_coord i)).mul (hsq0.sub hsq)
    have hsum : Measurable (fun p : SampleSpace d n × ↥F =>
        ∑ i ∈ J, w ((p.1 i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2) -
           (((p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2))) :=
      Finset.measurable_sum J (fun i _ => hterm i)
    have harg : Measurable (fun p : SampleSpace d n × ↥F =>
        ((1 : ℝ) / (2 * sigma ^ 2)) *
          ∑ i ∈ J, w ((p.1 i).2) *
            ((((f0 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2) -
             (((p.2 : (Fin d → ℝ) → ℝ) (p.1 i).1 - (p.1 i).2) ^ 2))) :=
      measurable_const.mul hsum
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp harg)
  have hmeas_dens_param : ∀ (B : Set ↥F), MeasurableSet B →
      Measurable (fun dd : SampleSpace d n =>
        ∫⁻ f in B, dens dd f ∂prior) := by
    intro B hB
    let Fd : SampleSpace d n → ↥F → ENNReal := fun dd f => dens dd f
    have hFd : Measurable (Function.uncurry Fd) := by
      simpa [Function.uncurry, Fd] using hDensJoint
    have hm := Measurable.lintegral_prod_right (ν := prior.restrict B) hFd
    simpa [Fd] using hm
  have hmeas_I_field : ∀ (J : Finset (Fin n)) (B : Set ↥F), MeasurableSet B →
      Measurable (fun dd : SampleSpace d n => I J dd B) := by
    intro J B hB
    let Fi : SampleSpace d n → ↥F → ENNReal := fun dd f =>
      ENNReal.ofReal (Real.exp (((1 : ℝ) / (2 * sigma ^ 2)) *
        ∑ i ∈ J, w ((dd i).2) *
          ((((f0 : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2) -
           (((f : (Fin d → ℝ) → ℝ) (dd i).1 - (dd i).2) ^ 2))))
    have hFi : Measurable (Function.uncurry Fi) := by
      simpa [Function.uncurry, Fi] using hIinterJoint J
    have hm := Measurable.lintegral_prod_right (ν := prior.restrict B) hFi
    simpa [Fi, hI] using hm
  have hmeas_post : Measurable (fun dd : SampleSpace d n => post dd S) := by
    have hZ : Measurable (fun dd : SampleSpace d n =>
        ∫⁻ g : ↥F, dens dd g ∂prior) := by
      have hZu := hmeas_dens_param Set.univ MeasurableSet.univ
      simpa using hZu
    have hN : Measurable (fun dd : SampleSpace d n =>
        ∫⁻ f in S, dens dd f ∂prior) := hmeas_dens_param S hS
    have hm := hZ.inv.mul hN
    convert hm using 1
    funext dd
    exact hpost_apply dd S hS
  have hmeas_sup : Measurable (fun dd : SampleSpace d n =>
      ⨆ J ∈ Jset, I (Finset.univ \ J) dd S) := by
    refine Measurable.biSup (s := (Jset : Set (Finset (Fin n)))) ?_ ?_
    · exact (Finset.finite_toSet Jset).countable
    · intro J hJ
      exact hmeas_I_field (Finset.univ \ J) S hS
  have hmeas_inf : Measurable (fun dd : SampleSpace d n =>
      ⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn) := by
    refine Measurable.biInf (s := (Jset : Set (Finset (Fin n)))) ?_ ?_
    · exact (Finset.finite_toSet Jset).countable
    · intro J hJ
      exact hmeas_I_field (Finset.univ \ J) Fn hFn_meas'
  have hmeas_ratio : Measurable Ratio := by
    have hm : Measurable (fun dd : SampleSpace d n =>
        (⨆ J ∈ Jset, I (Finset.univ \ J) dd S) /
          (⨅ J ∈ Jset, I (Finset.univ \ J) dd Fn)) :=
      hmeas_sup.div hmeas_inf
    simpa [hRatio] using hm
  have hpoint_all : ∀ (dd : SampleSpace d n) (u : ΩU),
      post (T.1 dd u) S ≤
        C * (Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd) +
          Aᶜ.indicator (fun _ => (1 : ENNReal)) dd := by
    intro dd u
    by_cases hd : dd ∈ A
    · have hAind : A.indicator (fun _ => (1 : ENNReal)) dd = 1 := by simp [hd]
      have hAcind : Aᶜ.indicator (fun _ => (1 : ENNReal)) dd = 0 := by simp [hd]
      rw [hAind, hAcind]
      simpa [hRatio] using hpost_le_ratio dd u
    · have hd' : dd ∈ Aᶜ := by simpa using hd
      have hAind : A.indicator (fun _ => (1 : ENNReal)) dd = 0 := by simp [hd]
      have hAcind : Aᶜ.indicator (fun _ => (1 : ENNReal)) dd = 1 := by simp [hd']
      rw [hAind, hAcind]
      simpa using hpost_le_one (T.1 dd u)
  have hcontam_eq :
      (∫⁻ dd : SampleSpace d n, post dd S ∂ contaminatedLaw μ nu T.1) =
        (∫⁻ p : SampleSpace d n × ΩU, post (T.1 p.1 p.2) S ∂ μ.prod nu) := by
    rw [show contaminatedLaw μ nu T.1 =
        (μ.prod nu).map (fun p : SampleSpace d n × ΩU => T.1 p.1 p.2) from rfl]
    exact lintegral_map hmeas_post T.2.1
  have hmeas_Aind : Measurable
      (A.indicator (fun _ : SampleSpace d n => (1 : ENNReal))) :=
    measurable_const.indicator hA
  have hmeas_Acind : Measurable
      (Aᶜ.indicator (fun _ : SampleSpace d n => (1 : ENNReal))) :=
    measurable_const.indicator hA.compl
  have hmeas_F : Measurable (fun p : SampleSpace d n × ΩU =>
      C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1)) :=
    measurable_const.mul ((hmeas_ratio.mul hmeas_Aind).comp measurable_fst)
  have hmeas_G : Measurable (fun p : SampleSpace d n × ΩU =>
      Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1) :=
    hmeas_Acind.comp measurable_fst
  have hprod_ineq :
      (∫⁻ p : SampleSpace d n × ΩU, post (T.1 p.1 p.2) S ∂ μ.prod nu) ≤
        C * (∫⁻ dd : SampleSpace d n,
          Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd ∂ μ) + μ Aᶜ := by
    have hmono :
        (∫⁻ p : SampleSpace d n × ΩU, post (T.1 p.1 p.2) S ∂ μ.prod nu) ≤
          (∫⁻ p : SampleSpace d n × ΩU,
            (C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) +
              Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) := by
      apply lintegral_mono
      intro p
      exact hpoint_all p.1 p.2
    have hadd :
        (∫⁻ p : SampleSpace d n × ΩU,
            (C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) +
              Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) =
          (∫⁻ p : SampleSpace d n × ΩU,
            C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) +
          (∫⁻ p : SampleSpace d n × ΩU,
            Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1 ∂ μ.prod nu) :=
      lintegral_add_left hmeas_F _
    have hFprod :
        (∫⁻ p : SampleSpace d n × ΩU,
          C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) =
        ∫⁻ dd : SampleSpace d n,
          C * (Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd) ∂ μ := by
      rw [MeasureTheory.lintegral_prod _ hmeas_F.aemeasurable]
      simp
    have hGprod :
        (∫⁻ p : SampleSpace d n × ΩU,
          Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1 ∂ μ.prod nu) =
        ∫⁻ dd : SampleSpace d n,
          Aᶜ.indicator (fun _ => (1 : ENNReal)) dd ∂ μ := by
      rw [MeasureTheory.lintegral_prod _ hmeas_G.aemeasurable]
      simp
    have hCpull :
        (∫⁻ dd : SampleSpace d n,
          C * (Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd) ∂ μ) =
        C * (∫⁻ dd : SampleSpace d n,
          Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd ∂ μ) :=
      lintegral_const_mul C (hmeas_ratio.mul hmeas_Aind)
    have hAcint :
        (∫⁻ dd : SampleSpace d n,
          Aᶜ.indicator (fun _ => (1 : ENNReal)) dd ∂ μ) = μ Aᶜ := by
      rw [lintegral_indicator hA.compl]
      simp
    calc
      (∫⁻ p : SampleSpace d n × ΩU, post (T.1 p.1 p.2) S ∂ μ.prod nu) ≤
          (∫⁻ p : SampleSpace d n × ΩU,
            (C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) +
              Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) := hmono
      _ = (∫⁻ p : SampleSpace d n × ΩU,
            C * (Ratio p.1 * A.indicator (fun _ => (1 : ENNReal)) p.1) ∂ μ.prod nu) +
          (∫⁻ p : SampleSpace d n × ΩU,
            Aᶜ.indicator (fun _ => (1 : ENNReal)) p.1 ∂ μ.prod nu) := hadd
      _ = C * (∫⁻ dd : SampleSpace d n,
            Ratio dd * A.indicator (fun _ => (1 : ENNReal)) dd ∂ μ) + μ Aᶜ := by
        rw [hFprod, hGprod, hCpull, hAcint]
  rw [hcontam_eq]
  exact hprod_ineq
  /- @proof-region region.target-node.session.738cc42258084d7e end -/

end

end Statlib.Imported

