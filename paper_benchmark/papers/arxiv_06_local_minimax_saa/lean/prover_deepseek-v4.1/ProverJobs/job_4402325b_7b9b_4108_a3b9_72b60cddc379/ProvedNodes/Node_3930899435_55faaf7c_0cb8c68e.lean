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
theorem standardized_sample_sum_pushforward_gaussian_55faaf7c : ∀ (d : ℕ) (n : ℕ) (hn : 1 ≤ n)
    (mu t : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Sigma.PosDef),
    Measure.map
      (fun x : Fin n → Vec d =>
        (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - localMean n mu t))
      (sampleMeasure n (localMean n mu t) Sigma)
      = Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma := by
  /- @proof-region region.target-node.session.0d8a5f453a72272d begin -/
  intro d n hn mu t Sigma hSigma_symm hSigma_pos
  classical
  have hAeq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma_symm]
    simp [← two_smul ℝ Sigma, smul_smul]
  have hSemi : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    rw [hAeq]
    exact hSigma_pos.posSemidef
  by_cases hd : d = 0
  · subst d
    have hprob_zero : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec 0) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hSemi]
      apply Measure.isProbabilityMeasure_map
      measurability
    haveI := hprob_zero
    have hprob_m : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (localMean n mu t) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hSemi]
      apply Measure.isProbabilityMeasure_map
      measurability
    haveI := hprob_m
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu t) Sigma) := by
      unfold sampleMeasure
      infer_instance
    have hZmeas : Measurable (fun x : Fin n → Vec 0 =>
        (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - localMean n mu t)) := by
      have hconst : (fun x : Fin n → Vec 0 =>
          (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - localMean n mu t)) =
          fun _ => (0 : Vec 0) := by
        funext x i
        exact Fin.elim0 i
      rw [hconst]
      exact measurable_const
    apply Measure.ext
    intro s hs
    by_cases hne : s.Nonempty
    · have hs_univ : s = Set.univ := by
        apply Set.Subset.antisymm (Set.subset_univ s)
        intro x _
        rcases hne with ⟨y, hy⟩
        have hxy : x = y := Subsingleton.elim x y
        simpa [hxy] using hy
      rw [hs_univ]
      rw [Measure.map_apply hZmeas MeasurableSet.univ]
      simp only [Set.preimage_univ]
      rw [measure_univ, measure_univ]
    · have hs_empty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hs_empty]
      simp
  · have hsqrtA : hSemi.sqrt =
        CFC.sqrt ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := by
      unfold Matrix.PosSemidef.sqrt
      rw [CFC.sqrt_eq_real_sqrt (a := (1 / 2 : ℝ) • (Sigma + Sigma.transpose)) hSemi.nonneg]
      rw [cfcₙ_eq_cfc]
      rw [Matrix.IsHermitian.cfc_eq hSemi.isHermitian]
      unfold Matrix.IsHermitian.cfc
      rw [Unitary.conjStarAlgAut_apply]
    have hsqrtSigma : hSemi.sqrt = CFC.sqrt Sigma := by
      have hsplit : (2⁻¹ : ℝ) • Sigma + (2⁻¹ : ℝ) • Sigma.transpose = Sigma := by
        rw [hSigma_symm, ← add_smul]
        norm_num
      simpa [hsplit] using hsqrtA
    have hmap_gamma :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma
          = Measure.map
              (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
                ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)))
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hSemi]
      simp only [zero_add]
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
      simp [Statlib.StatFoundation.RandomVariable.Gaussian.standardReal, hsqrtA]
    have hSP :
        Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
          Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
      simp [Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
    have hcanon : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma)
        Sigma :=
      Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
        (Nat.pos_of_ne_zero hd) Sigma hSigma_pos.posSemidef
    have hcoord (v : Vec d) :
        Integrable (fun x : Vec d =>
          Real.exp (∑ j, v j * (x - localMean n mu t) j))
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (localMean n mu t) Sigma) ∧
        ∫ x : Vec d,
            Real.exp (∑ j, v j * (x - localMean n mu t) j)
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (localMean n mu t) Sigma) =
          Real.exp ((∑ i, ∑ j, v i * Sigma i j * v j) / 2) := by
      constructor
      · unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        rw [dif_pos hSemi]
        rw [← hSP]
        rw [MeasureTheory.integrable_map_measure
          (by
            apply Measurable.aestronglyMeasurable
            measurability)
          (by measurability)]
        change Integrable (fun y : Vec d =>
          Real.exp (∑ j, v j *
            (((localMean n mu t + hSemi.sqrt *ᵥ y) - localMean n mu t) j)))
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        have hEq : (fun y : Vec d =>
            Real.exp (∑ j, v j *
              (((localMean n mu t + hSemi.sqrt *ᵥ y) - localMean n mu t) j))) =
            fun y : Vec d =>
              Real.exp (∑ j, v j * (CFC.sqrt Sigma *ᵥ y) j) := by
          funext y
          simp [hsqrtSigma]
        rw [hEq]
        exact hcanon.integrable_exp v
      · unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        rw [dif_pos hSemi]
        rw [← hSP]
        rw [MeasureTheory.integral_map
          (by measurability)
          (by
            apply Measurable.aestronglyMeasurable
            measurability)]
        change (∫ y : Vec d,
            Real.exp (∑ j, v j *
              (((localMean n mu t + hSemi.sqrt *ᵥ y) - localMean n mu t) j))
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) =
          Real.exp ((∑ i, ∑ j, v i * Sigma i j * v j) / 2)
        have hEq : (fun y : Vec d =>
            Real.exp (∑ j, v j *
              (((localMean n mu t + hSemi.sqrt *ᵥ y) - localMean n mu t) j))) =
            fun y : Vec d =>
              Real.exp (∑ j, v j * (CFC.sqrt Sigma *ᵥ y) j) := by
          funext y
          simp [hsqrtSigma]
        rw [hEq]
        simpa [Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector]
          using hcanon.mgf_eq v
    haveI hprob_m : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (localMean n mu t) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hSemi]
      apply Measure.isProbabilityMeasure_map
      measurability
    have htest : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (sampleMeasure n (localMean n mu t) Sigma)
        (fun x : Fin n → Vec d =>
          (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (x i - localMean n mu t))
        Sigma := by
      have hexp_eq (u : Vec d) (ω : Fin n → Vec d) :
          (∑ j, u j *
              ((Real.sqrt (n : ℝ))⁻¹ •
                ∑ i : Fin n, (ω i - localMean n mu t)) j) =
            ∑ i : Fin n, ∑ j : Fin d,
              ((Real.sqrt (n : ℝ))⁻¹ * u j) *
                ((ω i - localMean n mu t) j) := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply]
        calc
          ∑ j : Fin d, u j * ((Real.sqrt (n : ℝ))⁻¹ *
              ∑ i : Fin n, (ω i - localMean n mu t) j)
              = ∑ j : Fin d, ∑ i : Fin n,
                  u j * ((Real.sqrt (n : ℝ))⁻¹ *
                    (ω i - localMean n mu t) j) := by
                apply Finset.sum_congr rfl
                intro j _hj
                rw [← mul_assoc, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _hi
                ring
          _ = ∑ i : Fin n, ∑ j : Fin d,
                  u j * ((Real.sqrt (n : ℝ))⁻¹ *
                    (ω i - localMean n mu t) j) := by
                rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ j : Fin d,
                ((Real.sqrt (n : ℝ))⁻¹ * u j) *
                  ((ω i - localMean n mu t) j) := by
                apply Finset.sum_congr rfl
                intro i _hi
                apply Finset.sum_congr rfl
                intro j _hj
                ring
      constructor
      · measurability
      · intro u
        let F : Fin n → Vec d → ℝ := fun _ x =>
          Real.exp (∑ j : Fin d,
            ((Real.sqrt (n : ℝ))⁻¹ * u j) *
              ((x - localMean n mu t) j))
        have hF : ∀ i : Fin n, Integrable (F i)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (localMean n mu t) Sigma) := by
          intro i
          have hc := (hcoord ((Real.sqrt (n : ℝ))⁻¹ • u)).1
          simpa [F, Pi.smul_apply, smul_eq_mul] using hc
        have hprod : Integrable
            (fun x : Fin n → Vec d => ∏ i : Fin n, F i (x i))
            (Measure.pi fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (localMean n mu t) Sigma) :=
          MeasureTheory.Integrable.fintype_prod
            (μ := fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (localMean n mu t) Sigma) (f := F) hF
        have hfun_eq : (fun ω : Fin n → Vec d =>
            Real.exp (∑ j, u j *
              ((Real.sqrt (n : ℝ))⁻¹ •
                ∑ i : Fin n, (ω i - localMean n mu t)) j)) =
            fun ω : Fin n → Vec d => ∏ i : Fin n, F i (ω i) := by
          funext ω
          rw [hexp_eq u ω]
          simp only [F]
          rw [Real.exp_sum]
        rw [hfun_eq]
        simpa [sampleMeasure] using hprod
      · intro u
        let F : Fin n → Vec d → ℝ := fun _ x =>
          Real.exp (∑ j : Fin d,
            ((Real.sqrt (n : ℝ))⁻¹ * u j) *
              ((x - localMean n mu t) j))
        have hfun_eq : (fun ω : Fin n → Vec d =>
            Real.exp (∑ j, u j *
              ((Real.sqrt (n : ℝ))⁻¹ •
                ∑ i : Fin n, (ω i - localMean n mu t)) j)) =
            fun ω : Fin n → Vec d => ∏ i : Fin n, F i (ω i) := by
          funext ω
          rw [hexp_eq u ω]
          simp only [F]
          rw [Real.exp_sum]
        rw [hfun_eq]
        change (∫ x : Fin n → Vec d, ∏ i : Fin n, F i (x i)
            ∂(Measure.pi fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (localMean n mu t) Sigma)) =
          Real.exp ((∑ i : Fin d, ∑ j : Fin d, u i * Sigma i j * u j) / 2)
        rw [MeasureTheory.integral_fintype_prod_eq_prod]
        have hint : ∀ i : Fin n,
            ∫ x : Vec d, F i x
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (localMean n mu t) Sigma) =
            Real.exp ((∑ i : Fin d, ∑ j : Fin d,
              ((Real.sqrt (n : ℝ))⁻¹ * u i) * Sigma i j *
                ((Real.sqrt (n : ℝ))⁻¹ * u j)) / 2) := by
          intro _i
          have hc := (hcoord ((Real.sqrt (n : ℝ))⁻¹ • u)).2
          simpa [F, Pi.smul_apply, smul_eq_mul] using hc
        simp_rw [hint]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (show 0 < n by omega)
        have hn_a2 : (n : ℝ) *
            ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = 1 := by
          rw [inv_pow, Real.sq_sqrt (le_of_lt hnpos)]
          exact mul_inv_cancel₀ (ne_of_gt hnpos)
        have hqa : (n : ℝ) *
            (∑ i : Fin d, ∑ j : Fin d,
              ((Real.sqrt (n : ℝ))⁻¹ * u i) * Sigma i j *
                ((Real.sqrt (n : ℝ))⁻¹ * u j)) =
            ∑ i : Fin d, ∑ j : Fin d, u i * Sigma i j * u j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _hj
          calc
            (n : ℝ) * (((Real.sqrt (n : ℝ))⁻¹ * u i) * Sigma i j *
                ((Real.sqrt (n : ℝ))⁻¹ * u j))
                = ((n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹) ^ 2) *
                    (u i * Sigma i j * u j) := by ring
            _ = u i * Sigma i j * u j := by rw [hn_a2, one_mul]
        calc
          (n : ℝ) *
              ((∑ i : Fin d, ∑ j : Fin d,
                ((Real.sqrt (n : ℝ))⁻¹ * u i) * Sigma i j *
                  ((Real.sqrt (n : ℝ))⁻¹ * u j)) / 2)
              = ((n : ℝ) *
                  (∑ i : Fin d, ∑ j : Fin d,
                    ((Real.sqrt (n : ℝ))⁻¹ * u i) * Sigma i j *
                      ((Real.sqrt (n : ℝ))⁻¹ * u j))) / 2 := by ring
          _ = (∑ i : Fin d, ∑ j : Fin d, u i * Sigma i j * u j) / 2 := by
                rw [hqa]
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu t) Sigma) := by
      unfold sampleMeasure
      infer_instance
    have hdpos : 1 ≤ d := by omega
    have hmapZ :=
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.map_eq_canonicalGaussianVector
        htest hdpos
    have hmapZ' :
        Measure.map
            (fun x : Fin n → Vec d =>
              (Real.sqrt (n : ℝ))⁻¹ •
                ∑ i : Fin n, (x i - localMean n mu t))
            (sampleMeasure n (localMean n mu t) Sigma) =
          Measure.map
            (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
              ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)))
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      simpa [one_div] using hmapZ
    exact hmapZ'.trans hmap_gamma.symm
  /- @proof-region region.target-node.session.0d8a5f453a72272d end -/

end Statlib.Imported

