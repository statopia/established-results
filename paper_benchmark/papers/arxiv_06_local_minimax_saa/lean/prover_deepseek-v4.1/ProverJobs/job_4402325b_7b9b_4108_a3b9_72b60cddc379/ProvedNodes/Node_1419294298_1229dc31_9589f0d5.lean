import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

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
theorem sample_mean_pushforward_eq_gaussian_translate_1229dc31 : ∀ (d n : ℕ) (hn : 0 < n) (mu t : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma : Sigma.transpose = Sigma),
    Measure.map (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • (sampleMean n x - mu))
        (sampleMeasure n (localMean n mu t) Sigma)
      = Measure.map (fun z : Vec d => t + z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) := by
  /- @proof-region region.target-node.session.24fdefc2f2889596 begin -/
  intro d n hn mu t Sigma hSigma
  have hSymHalf : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma]
    ext i j
    simp
    ring
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h_algebra : ∀ x : Fin n → Vec d,
      Real.sqrt (n : ℝ) • (sampleMean n x - mu)
        = t + (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - localMean n mu t) := by
    intro x
    ext j
    simp [sampleMean, localMean, Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsqrt_cube : Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) * (n : ℝ) := by
      calc
        Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = Real.sqrt (n : ℝ) * (n : ℝ) := by rw [pow_two, hsqrt_sq]
    field_simp [hnR, hsqrt_ne]
    ring_nf
    rw [hsqrt_cube]
    have hsqrt_sq' : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := by
      rw [pow_two, hsqrt_sq]
    rw [hsqrt_sq']
    ring
  have hPSD_iff :
      ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef ↔ Sigma.PosSemidef := by
    rw [hSymHalf]
  let theta : Vec d := localMean n mu t
  let V : (Fin n → Vec d) → Vec d :=
    fun x => (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - theta)
  have hYV : ∀ x, Real.sqrt (n : ℝ) • (sampleMean n x - mu) = t + V x := by
    intro x
    exact h_algebra x
  by_cases hPSD : Sigma.PosSemidef
  · have hHalfPos :
        ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := hPSD_iff.mpr hPSD
    let A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Sigma
    have hG_form : ∀ m : Vec d,
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma =
          Measure.map (fun z : Vec d => m + A.mulVec z)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      intro m
      have hsqrt_eq : hPSD.sqrt = CFC.sqrt Sigma := by
        have hfun : (fun x : ℝ => ((NNReal.sqrt x.toNNReal : NNReal) : ℝ)) = Real.sqrt := by
          funext x
          by_cases hx : 0 ≤ x
          · rw [Real.toNNReal_of_nonneg hx, Real.coe_sqrt]
            rfl
          · rw [Real.toNNReal_eq_zero.mpr (le_of_not_ge hx)]
            simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
        rw [Matrix.PosSemidef.sqrt, CFC.sqrt]
        rw [cfcₙ_nnreal_eq_real (a := Sigma) (f := ⇑NNReal.sqrt)
          (Matrix.nonneg_iff_posSemidef.mpr hPSD)]
        rw [hfun]
        rw [cfcₙ_eq_cfc]
        rw [Matrix.IsHermitian.cfc_eq (A := Sigma) hPSD.isHermitian]
        rfl
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [hSymHalf]
      rw [dif_pos hPSD]
      rw [hsqrt_eq]
      change Measure.map (fun y : Vec d => m + CFC.sqrt Sigma *ᵥ y)
          (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
        Measure.map (fun z : Vec d => m + A.mulVec z)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      simp [A, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi,
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
    let N : Measure (Vec d) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
    have hCanon :
        Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
          N
          (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma)
          Sigma := by
      by_cases hd : 0 < d
      · simpa [N] using
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
            hd Sigma hPSD
      · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
        subst d
        have hzero : ∀ (u z : Vec 0),
            ∑ j, u j *
              Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                Sigma z j = 0 := by
          intro u z
          simp
        haveI : IsProbabilityMeasure (N : Measure (Vec 0)) := by
          simpa [N] using
            Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability 0
        refine ⟨?_, ?_, ?_⟩
        · have hconst :
              Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                Sigma = fun _ : Vec 0 => 0 := by
            funext z j
            exact Fin.elim0 j
          rw [hconst]
          exact measurable_const
        · intro u
          simp_rw [hzero]
          simpa using (integrable_const (μ := (N : Measure (Vec 0))) (c := (1 : ℝ)))
        · intro u
          simp_rw [hzero]
          simp
    let q : Vec d → ℝ := fun w => ∑ i : Fin d, ∑ j : Fin d, w i * Sigma i j * w j
    let Gtheta : Measure (Vec d) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma
    have hGtheta_eq :
        Gtheta = Measure.map (fun z : Vec d => theta + A.mulVec z) N := hG_form theta
    have hcontA : Continuous (fun z : Vec d => A.mulVec z) := by
      have h := (continuous_const : Continuous fun _ : Vec d => A).matrix_mulVec
        (continuous_id : Continuous fun z : Vec d => z)
      simpa using h
    have hmeasShift : Measurable (fun z : Vec d => theta + A.mulVec z) :=
      (continuous_const.add hcontA).measurable
    have hFacIntegral : ∀ v : Vec d,
        ∫ y : Vec d, Real.exp (∑ j : Fin d, v j * (y j - theta j)) ∂Gtheta
          = Real.exp (q v / 2) := by
      intro v
      have hmeas_f : Measurable (fun y : Vec d =>
          Real.exp (∑ j : Fin d, v j * (y j - theta j))) := by
        fun_prop
      rw [hGtheta_eq]
      rw [MeasureTheory.integral_map (μ := N)
        (φ := fun z : Vec d => theta + A.mulVec z)
        hmeasShift.aemeasurable hmeas_f.aestronglyMeasurable]
      have hcomp : (fun z : Vec d =>
            Real.exp (∑ j : Fin d, v j * ((theta + A.mulVec z) j - theta j)))
          = fun z : Vec d =>
            Real.exp (∑ j : Fin d, v j *
              Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                Sigma z j) := by
        funext z
        simp [A,
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector]
      rw [hcomp]
      simpa [q] using hCanon.mgf_eq v
    have hFacIntegrable : ∀ v : Vec d,
        Integrable (fun y : Vec d =>
          Real.exp (∑ j : Fin d, v j * (y j - theta j))) Gtheta := by
      intro v
      have hmeas_f : Measurable (fun y : Vec d =>
          Real.exp (∑ j : Fin d, v j * (y j - theta j))) := by
        fun_prop
      rw [hGtheta_eq]
      rw [MeasureTheory.integrable_map_measure hmeas_f.aestronglyMeasurable
        hmeasShift.aemeasurable]
      have hcomp : (fun z : Vec d =>
            Real.exp (∑ j : Fin d, v j * ((theta + A.mulVec z) j - theta j)))
          = fun z : Vec d =>
            Real.exp (∑ j : Fin d, v j *
              Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                Sigma z j) := by
        funext z
        simp [A,
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector]
      change Integrable (fun z : Vec d =>
        Real.exp (∑ j : Fin d, v j * ((theta + A.mulVec z) j - theta j))) N
      rw [hcomp]
      exact hCanon.integrable_exp v
    let rinv : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have hrinv_sq : rinv * rinv = (n : ℝ)⁻¹ := by
      simp only [rinv]
      rw [← mul_inv, hsqrt_sq]
    let P : Measure (Fin n → Vec d) := sampleMeasure n theta Sigma
    haveI : IsProbabilityMeasure N := by
      simpa [N] using
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d
    haveI : IsProbabilityMeasure Gtheta := by
      rw [hGtheta_eq]
      constructor
      rw [Measure.map_apply hmeasShift MeasurableSet.univ]
      simp
    have h_exp_eq : ∀ (u : Vec d) (x : Fin n → Vec d),
        ∑ j : Fin d, u j * V x j =
          ∑ i : Fin n, ∑ j : Fin d,
            (rinv * u j) * (x i j - theta j) := by
      intro u x
      have hVapp : ∀ j : Fin d, V x j =
          rinv * ∑ i : Fin n, (x i j - theta j) := by
        intro j
        simp [V, rinv, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
      calc
        ∑ j : Fin d, u j * V x j
          = ∑ j : Fin d, u j * (rinv * ∑ i : Fin n, (x i j - theta j)) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hVapp j]
        _ = ∑ j : Fin d, ∑ i : Fin n, (rinv * u j) * (x i j - theta j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← mul_assoc, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = ∑ i : Fin n, ∑ j : Fin d, (rinv * u j) * (x i j - theta j) := by
              rw [Finset.sum_comm]
    have hVIntegrable : ∀ u : Vec d,
        Integrable (fun x : Fin n → Vec d =>
          Real.exp (∑ j : Fin d, u j * V x j)) P := by
      intro u
      let v : Vec d := rinv • u
      have hv : ∀ j : Fin d, v j = rinv * u j := by
        intro j
        simp [v, Pi.smul_apply, smul_eq_mul]
      have hfun : (fun x : Fin n → Vec d =>
            Real.exp (∑ j : Fin d, u j * V x j)) =
          fun x : Fin n → Vec d =>
            ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * (x i j - theta j)) := by
        funext x
        rw [h_exp_eq u x]
        simp_rw [hv]
        rw [Real.exp_sum]
      have hprod : Integrable (fun x : Fin n → Vec d =>
          ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * (x i j - theta j))) P := by
        have h := MeasureTheory.Integrable.fintype_prod
          (f := fun _ : Fin n => fun y : Vec d =>
            Real.exp (∑ j : Fin d, v j * (y j - theta j)))
          (μ := fun _ : Fin n => Gtheta)
          (fun _ => hFacIntegrable v)
        simpa [P, sampleMeasure, Gtheta] using h
      rw [hfun]
      exact hprod
    have hVIntegral : ∀ u : Vec d,
        ∫ x : Fin n → Vec d,
            Real.exp (∑ j : Fin d, u j * V x j) ∂P =
          Real.exp (q u / 2) := by
      intro u
      let v : Vec d := rinv • u
      have hv : ∀ j : Fin d, v j = rinv * u j := by
        intro j
        simp [v, Pi.smul_apply, smul_eq_mul]
      have hfun : (fun x : Fin n → Vec d =>
            Real.exp (∑ j : Fin d, u j * V x j)) =
          fun x : Fin n → Vec d =>
            ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * (x i j - theta j)) := by
        funext x
        rw [h_exp_eq u x]
        simp_rw [hv]
        rw [Real.exp_sum]
      rw [hfun]
      have hint : ∫ x : Fin n → Vec d,
            (∏ i : Fin n, Real.exp (∑ j : Fin d, v j * (x i j - theta j))) ∂P =
          ∏ _i : Fin n,
            ∫ y : Vec d, Real.exp (∑ j : Fin d, v j * (y j - theta j)) ∂Gtheta := by
        simpa [P, sampleMeasure, Gtheta] using
          (MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun _ : Fin n => fun y : Vec d =>
              Real.exp (∑ j : Fin d, v j * (y j - theta j)))
            (μ := fun _ : Fin n => Gtheta))
      rw [hint]
      simp_rw [hFacIntegral v]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      have hq_v : q v = rinv * rinv * q u := by
        simp only [q, v, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hexp_arg : (n : ℝ) * (q v / 2) = q u / 2 := by
        rw [hq_v, hrinv_sq]
        field_simp [hnR]
      rw [hexp_arg]
    have hVmeas : Measurable V := by
      rw [measurable_pi_iff]
      intro j
      have hj : (fun x : Fin n → Vec d => V x j) =
          fun x : Fin n → Vec d => rinv * ∑ i : Fin n, (x i j - theta j) := by
        funext x
        simp [V, rinv, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
      rw [hj]
      fun_prop
    have hVpred :
        Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
          P V Sigma := by
      refine ⟨hVmeas, ?_, ?_⟩
      · exact hVIntegrable
      · intro u
        simpa [q] using hVIntegral u
    haveI : IsProbabilityMeasure P := by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin n => Gtheta)
      infer_instance
    have hMapV : Measure.map V P =
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma := by
      have hCanonMap :=
        Statlib.StatFoundation.RandomVariable.Gaussian.map_eq_map_of_centeredGaussianVector
          P N V
          (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma)
          Sigma hVpred hCanon hPSD
      have hG0_eq :
          Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma =
            Measure.map
              (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                Sigma) N := by
        simpa [A,
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector]
          using hG_form (0 : Vec d)
      rw [hCanonMap, ← hG0_eq]
    have hYeq : (fun x : Fin n → Vec d =>
        Real.sqrt (n : ℝ) • (sampleMean n x - mu)) =
        (fun z : Vec d => t + z) ∘ V := by
      funext x
      exact hYV x
    have hmeasT : Measurable (fun z : Vec d => t + z) := by
      fun_prop
    change Measure.map (fun x : Fin n → Vec d =>
        Real.sqrt (n : ℝ) • (sampleMean n x - mu)) P =
      Measure.map (fun z : Vec d => t + z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
    rw [hYeq, ← Measure.map_map hmeasT hVmeas, hMapV]
  · have hHalfNeg : ¬ ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef :=
      fun h => hPSD (hPSD_iff.mp h)
    have hhalf_eq :
        ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) =
          ((2 : ℝ)⁻¹ • Sigma + (2 : ℝ)⁻¹ • Sigma.transpose) := by
      rw [smul_add]
      norm_num
    have hHalfNeg' :
        ¬ ((2 : ℝ)⁻¹ • Sigma + (2 : ℝ)⁻¹ • Sigma.transpose).PosSemidef := by
      intro h
      apply hHalfNeg
      rwa [hhalf_eq]
    have hG0 :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma = 0 := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      simp [hHalfNeg']
    have hGtheta :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          theta Sigma = 0 := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      simp [hHalfNeg']
    have hpi0 :
        (Measure.pi fun _ : Fin n => (0 : Measure (Vec d))) = 0 := by
      have huniv :
          (Measure.pi fun _ : Fin n => (0 : Measure (Vec d))) Set.univ = 0 := by
        have hpi := Measure.pi_pi (fun _ : Fin n => (0 : Measure (Vec d)))
          (fun _ : Fin n => (Set.univ : Set (Vec d)))
        simpa [Finset.prod_const, Nat.ne_of_gt hn] using hpi
      ext s _hs
      have hle := measure_mono (μ := Measure.pi fun _ : Fin n => (0 : Measure (Vec d)))
        (Set.subset_univ s)
      rw [huniv] at hle
      exact le_antisymm hle (zero_le _)
    have hPzero : sampleMeasure n theta Sigma = 0 := by
      simpa [sampleMeasure, hGtheta] using hpi0
    have hPzero' : sampleMeasure n (localMean n mu t) Sigma = 0 := by
      simpa [theta] using hPzero
    rw [hPzero', hG0]
    simp
  /- @proof-region region.target-node.session.24fdefc2f2889596 end -/

end Statlib.Imported

