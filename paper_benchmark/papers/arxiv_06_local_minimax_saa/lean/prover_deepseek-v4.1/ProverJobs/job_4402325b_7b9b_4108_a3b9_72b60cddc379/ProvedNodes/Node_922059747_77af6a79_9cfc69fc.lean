import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3930899435_55faaf7c_0cb8c68e

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sample_mean_gaussian_pushforward_integral_77af6a79 : ∀ (d : ℕ) (n : ℕ) (hn : 1 ≤ n)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (w : Vec d → Vec d)
    (hw_meas : Measurable w)
    (hw_mem : ∀ z : Vec d, w z ∈ Omega)
    (mu t : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Matrix.PosDef Sigma),
    Integrable
      (fun x : Fin n → Vec d =>
        supportFunction Omega (localMean n mu t) -
          eucDot (w (sampleMean n x)) (localMean n mu t))
      (sampleMeasure n (localMean n mu t) Sigma) ∧
    Integrable
      (fun z : Vec d =>
        supportFunction Omega (localMean n mu t) -
          eucDot (w (localMean n mu (t + z))) (localMean n mu t))
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) ∧
    (∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu t) -
          eucDot (w (sampleMean n x)) (localMean n mu t))
        ∂(sampleMeasure n (localMean n mu t) Sigma)
      = ∫ z : Vec d,
        (supportFunction Omega (localMean n mu t) -
          eucDot (w (localMean n mu (t + z))) (localMean n mu t))
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma)) := by
  /- @proof-region region.target-node.session.5f12b3ab7add8412 begin -/
  intro d n hn Omega hOmega_compact hOmega_zero w hw_meas hw_mem mu t Sigma hSigma_symm hSigma_pos
  let m : Vec d := localMean n mu t
  have hnpos_nat : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hdot_cont : Continuous (fun p : Vec d => eucDot p m) := by
    unfold eucDot
    continuity
  let K : Set ℝ := (fun p : Vec d => eucDot p m) '' Omega
  have hK_compact : IsCompact K := hOmega_compact.image hdot_cont
  obtain ⟨U, hU⟩ := hK_compact.bddAbove
  obtain ⟨L, hL⟩ := hK_compact.bddBelow
  have hmemK : ∀ p ∈ Omega, eucDot p m ∈ K := by
    intro p hp
    exact ⟨p, hp, rfl⟩
  have hUbound : ∀ p ∈ Omega, eucDot p m ≤ U := by
    intro p hp
    exact hU (hmemK p hp)
  have hLbound : ∀ p ∈ Omega, L ≤ eucDot p m := by
    intro p hp
    exact hL (hmemK p hp)
  let C : ℝ := max |U| |L|
  have hdot_bound : ∀ p ∈ Omega, |eucDot p m| ≤ C := by
    intro p hp
    have hup := hUbound p hp
    have hlo := hLbound p hp
    have hUC : |U| ≤ C := le_max_left _ _
    have hLC : |L| ≤ C := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [le_abs_self U]⟩
  have hsup_ge0 : 0 ≤ supportFunction Omega m := by
    have hBddRange : BddAbove (Set.range fun p : Omega => eucDot (p : Vec d) m) :=
      ⟨U, by rintro y ⟨p, rfl⟩; exact hUbound p.1 p.2⟩
    have hmem : (0 : ℝ) ∈ Set.range fun p : Omega => eucDot (p : Vec d) m :=
      ⟨⟨(0 : Vec d), hOmega_zero⟩, by simp [eucDot]⟩
    rw [supportFunction]
    exact le_csSup hBddRange hmem
  let A : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (Sigma + Sigma.transpose)
  have hA : A = Sigma := by
    dsimp [A]
    rw [hSigma_symm]
    ext i j
    simp
    ring
  have hPSD_avg : A.PosSemidef := by
    rw [hA]
    exact hSigma_pos.posSemidef
  have hprob_gauss_shift : ∀ c : Vec d, IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure c Sigma) := by
    intro c
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hPSD_avg]
    have hmap_meas : Measurable (fun y : Fin d → ℝ => c + hPSD_avg.sqrt *ᵥ y) := by
      measurability
    exact MeasureTheory.Measure.isProbabilityMeasure_map hmap_meas.aemeasurable
  have hprob_gauss_m : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
    hprob_gauss_shift m
  have hprob_sample : IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := hprob_gauss_m
    unfold sampleMeasure
    infer_instance
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let Z : (Fin n → Vec d) → Vec d :=
    fun x => a • ∑ i : Fin n, (x i - m)
  have ha_sq : a ^ 2 = (n : ℝ)⁻¹ := by
    rw [pow_two]
    dsimp [a]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  have ha_smul_Z : ∀ x : Fin n → Vec d,
      a • Z x = (n : ℝ)⁻¹ • ∑ i : Fin n, (x i - m) := by
    intro x
    dsimp [Z]
    rw [smul_smul]
    have hmul : a * a = (n : ℝ)⁻¹ := by
      rw [← pow_two, ha_sq]
    rw [hmul]
  have hmZ : ∀ x : Fin n → Vec d,
      m + (Real.sqrt (n : ℝ))⁻¹ • Z x = sampleMean n x := by
    intro x
    change m + a • Z x = sampleMean n x
    rw [ha_smul_Z]
    simp only [sampleMean, one_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [smul_sub]
    have hcoeff : (n : ℝ)⁻¹ • ((n : ℕ) • m) = m := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hnm : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hnpos.ne'
      rw [hnm, one_smul]
    rw [hcoeff]
    abel
  let D : ℝ := supportFunction Omega m + C
  have hfun_bound : ∀ z : Vec d,
      |supportFunction Omega m - eucDot (w z) m| ≤ D := by
    intro z
    have hwc := hdot_bound (w z) (hw_mem z)
    have hdlo := (abs_le.mp hwc).1
    have hdhi := (abs_le.mp hwc).2
    dsimp [D]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · haveI : IsProbabilityMeasure (sampleMeasure n m Sigma) := hprob_sample
    have hmeas : Measurable (fun x : Fin n → Vec d =>
        supportFunction Omega m - eucDot (w (sampleMean n x)) m) := by
      unfold sampleMean eucDot
      measurability
    refine Integrable.of_bound hmeas.aestronglyMeasurable D ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hfun_bound (sampleMean n x)
  · have hprob_gauss_zero : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) :=
      hprob_gauss_shift (0 : Vec d)
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) :=
      hprob_gauss_zero
    have hmeas : Measurable (fun z : Vec d =>
        supportFunction Omega m - eucDot (w (localMean n mu (t + z))) m) := by
      unfold localMean eucDot
      measurability
    refine Integrable.of_bound hmeas.aestronglyMeasurable D ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hfun_bound (localMean n mu (t + z))
  · have hZpush : Measure.map Z (sampleMeasure n m Sigma) =
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma := by
      simpa [Z, a, m] using
        standardized_sample_sum_pushforward_gaussian_55faaf7c d n hn mu t Sigma
          hSigma_symm hSigma_pos
    have hlocal_eq : ∀ z : Vec d,
        localMean n mu (t + z) = m + (Real.sqrt (n : ℝ))⁻¹ • z := by
      intro z
      simp [localMean, m, smul_add, add_assoc]
    let H : Vec d → ℝ := fun z =>
      supportFunction Omega m - eucDot (w (m + (Real.sqrt (n : ℝ))⁻¹ • z)) m
    have hZ_meas : Measurable Z := by
      dsimp [Z]
      measurability
    have hH_meas : Measurable H := by
      dsimp [H]
      unfold eucDot
      measurability
    change (∫ x : Fin n → Vec d,
        (supportFunction Omega m - eucDot (w (sampleMean n x)) m)
          ∂(sampleMeasure n m Sigma))
      = ∫ z : Vec d,
        (supportFunction Omega m - eucDot (w (localMean n mu (t + z))) m)
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma)
    have hFZ : (fun x : Fin n → Vec d =>
        supportFunction Omega m - eucDot (w (sampleMean n x)) m) =
        fun x => H (Z x) := by
      funext x
      dsimp [H]
      rw [hmZ x]
    have hG : (fun z : Vec d =>
        supportFunction Omega m - eucDot (w (localMean n mu (t + z))) m) = H := by
      funext z
      dsimp [H]
      rw [hlocal_eq z]
    rw [hFZ, hG, ← hZpush]
    exact (MeasureTheory.integral_map hZ_meas.aemeasurable hH_meas.aestronglyMeasurable).symm
  /- @proof-region region.target-node.session.5f12b3ab7add8412 end -/

end Statlib.Imported

