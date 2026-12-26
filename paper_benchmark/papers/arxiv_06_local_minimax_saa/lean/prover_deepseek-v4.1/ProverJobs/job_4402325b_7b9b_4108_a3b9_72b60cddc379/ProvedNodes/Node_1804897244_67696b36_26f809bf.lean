import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3899608073_10b0b6f4_6482080e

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
theorem unbounded_test_transfer_for_y_law_67696b36 : ∀ (d : ℕ) (n : ℕ) (hn : 0 < n) (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hSigma : Sigma.transpose = Sigma)
    (M : ℝ) (hM : 0 < M) (tau : Measure (Vec d)) (htau : Prior M tau)
    (htest : ∀ h : Vec d → ℝ, Measurable h →
      (∃ C : ℝ, ∀ y : Vec d, |h y| ≤ C) →
      (∫ t : Vec d,
        ∫ x : Fin n → Vec d,
          h (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
      (∫ p : Vec d × Vec d,
        h (p.1 + p.2) ∂(jointMeasure Sigma tau)))
    (H : Vec d → ℝ) (hH_meas : Measurable H) (hH_nonneg : ∀ y : Vec d, 0 ≤ H y)
    (hfin : (∫⁻ t : Vec d,
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) < ⊤),
    (∫⁻ t : Vec d,
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
      (∫⁻ p : Vec d × Vec d,
        ENNReal.ofReal (H (p.1 + p.2)) ∂(jointMeasure Sigma tau)) ∧
    (∫⁻ p : Vec d × Vec d,
        ENNReal.ofReal (H (p.1 + p.2)) ∂(jointMeasure Sigma tau)) < ⊤ ∧
    Integrable (fun p : Vec d × Vec d => H (p.1 + p.2)) (jointMeasure Sigma tau) ∧
    (∀ᵐ t : Vec d ∂tau,
      Integrable (fun x : Fin n → Vec d =>
        H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
        (sampleMeasure n (localMean n mu t) Sigma)) ∧
    Integrable (fun t : Vec d =>
      ∫ x : Fin n → Vec d,
        H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
        ∂(sampleMeasure n (localMean n mu t) Sigma)) tau ∧
    (∫ t : Vec d,
        ∫ x : Fin n → Vec d,
          H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
      (∫ p : Vec d × Vec d,
        H (p.1 + p.2) ∂(jointMeasure Sigma tau)) := by
  /- @proof-region region.target-node.session.3da52edd064e5b6e begin -/
  intro d n hn mu Sigma hSigma M hM tau htau htest H hH_meas hH_nonneg hfin
  have hY_meas : Measurable (fun x : Fin n → Vec d =>
      Real.sqrt (n : ℝ) • (sampleMean n x - mu)) := by
    apply measurable_pi_iff.mpr
    intro j
    have hsum : Measurable (fun x : Fin n → Vec d => ∑ i : Fin n, x i j) := by
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hmean : Measurable (fun x : Fin n → Vec d =>
        (1 / (n : ℝ)) * (∑ i : Fin n, x i j) - mu j) := by
      exact (measurable_const.mul hsum).sub measurable_const
    simpa [sampleMean, Pi.smul_apply, smul_eq_mul] using
      (measurable_const.mul hmean)
  have hpair_meas : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hHY_meas : Measurable (fun x : Fin n → Vec d =>
      H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))) :=
    hH_meas.comp hY_meas
  have hHpair_meas : Measurable (fun p : Vec d × Vec d => H (p.1 + p.2)) :=
    hH_meas.comp hpair_meas
  haveI htau_prob : IsProbabilityMeasure tau := htau.1
  have hgauss_finite (m : Vec d) :
      IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    split_ifs with hS
    · infer_instance
    · infer_instance
  have hmulVec_meas (A : Matrix (Fin d) (Fin d) ℝ) :
      Measurable (fun y : Vec d => A *ᵥ y) := by
    apply measurable_pi_iff.mpr
    intro j
    have hsum : Measurable (fun y : Vec d => ∑ i : Fin d, A j i * y i) := by
      exact Finset.measurable_sum Finset.univ fun i _ =>
        measurable_const.mul (measurable_pi_apply i)
    simpa [Matrix.mulVec, dotProduct] using hsum
  have htrans_meas (m : Vec d) : Measurable (fun z : Vec d => m + z) :=
    measurable_const.add measurable_id
  have hgauss_translate (m : Vec d) :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma =
        Measure.map (fun z : Vec d => m + z)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    split_ifs with hS
    · rw [Measure.map_map]
      · congr 1
        funext y
        simp
      · exact htrans_meas m
      · exact measurable_const.add (hmulVec_meas hS.sqrt)
    · rw [Measure.map_zero]
  have hsample_finite (m : Vec d) :
      IsFiniteMeasure (sampleMeasure n m Sigma) := by
    unfold sampleMeasure
    haveI : ∀ _ : Fin n, IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
      fun _ => hgauss_finite m
    infer_instance
  have hsample_translate (m : Vec d) :
      sampleMeasure n m Sigma =
        Measure.map (fun z : Fin n → Vec d => fun i => m + z i)
          (sampleMeasure n 0 Sigma) := by
    haveI : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 Sigma) :=
      hgauss_finite 0
    unfold sampleMeasure
    symm
    rw [Measure.pi_map_pi]
    · congr 1
      funext i
      exact (hgauss_translate m).symm
    · intro i
      exact (htrans_meas m).aemeasurable
  have hsampleMean_translate (m : Vec d) (z : Fin n → Vec d) :
      sampleMean n (fun i => m + z i) = m + sampleMean n z := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, sampleMean,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hQ_finite : IsFiniteMeasure (jointMeasure Sigma tau) := by
    unfold jointMeasure
    haveI := hgauss_finite 0
    infer_instance
  have hbase_meas : Measurable (fun z : Fin n → Vec d =>
      Real.sqrt (n : ℝ) • sampleMean n z) := by
    apply measurable_pi_iff.mpr
    intro j
    have hsum : Measurable (fun z : Fin n → Vec d => ∑ i : Fin n, z i j) := by
      exact Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hmean : Measurable (fun z : Fin n → Vec d =>
        (1 / (n : ℝ)) * (∑ i : Fin n, z i j)) :=
      measurable_const.mul hsum
    simpa [sampleMean, Pi.smul_apply, smul_eq_mul] using measurable_const.mul hmean
  have hlocal_translate (t : Vec d) (z : Fin n → Vec d) :
      Real.sqrt (n : ℝ) •
          (sampleMean n (fun i => localMean n mu t + z i) - mu) =
        t + Real.sqrt (n : ℝ) • sampleMean n z := by
    rw [hsampleMean_translate (localMean n mu t) z]
    have hsub : (localMean n mu t + sampleMean n z) - mu =
        (Real.sqrt (n : ℝ))⁻¹ • t + sampleMean n z := by
      simp only [localMean]
      abel
    rw [hsub, smul_add, smul_smul]
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
    rw [mul_inv_cancel₀ hsqrt_ne, one_smul]
  have hpi_trans_meas (m : Vec d) :
      Measurable (fun z : Fin n → Vec d => fun i => m + z i) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.add (measurable_pi_apply i)
  have hlin_transfer (F : Vec d → ℝ) (hF : Measurable F) (t : Vec d) :
      (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (F (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        ∫⁻ z : Fin n → Vec d,
          ENNReal.ofReal (F (t + Real.sqrt (n : ℝ) • sampleMean n z))
          ∂sampleMeasure n 0 Sigma := by
    rw [hsample_translate (localMean n mu t)]
    rw [lintegral_map]
    · apply lintegral_congr
      intro z
      rw [hlocal_translate]
    · exact ENNReal.measurable_ofReal.comp (hF.comp hY_meas)
    · exact hpi_trans_meas (localMean n mu t)
  have hint_transfer (F : Vec d → ℝ) (hF : Measurable F) (t : Vec d) :
      (∫ x : Fin n → Vec d,
          F (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        ∫ z : Fin n → Vec d,
          F (t + Real.sqrt (n : ℝ) • sampleMean n z)
          ∂sampleMeasure n 0 Sigma := by
    rw [hsample_translate (localMean n mu t)]
    rw [integral_map]
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      exact congrArg F (hlocal_translate t z)
    · exact (hpi_trans_meas (localMean n mu t)).aemeasurable
    · exact (hF.comp hY_meas).aestronglyMeasurable
  have hint_meas_fun (F : Vec d → ℝ) (hF : Measurable F) :
      Measurable (fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          F (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma) := by
    let φ : Vec d → (Fin n → Vec d) → ℝ :=
      fun t z => F (t + Real.sqrt (n : ℝ) • sampleMean n z)
    have hφ_meas : Measurable (Function.uncurry φ) := by
      exact hF.comp (measurable_fst.add (hbase_meas.comp measurable_snd))
    have hstrong : StronglyMeasurable
        (fun t : Vec d => ∫ z : Fin n → Vec d, φ t z ∂sampleMeasure n 0 Sigma) :=
      StronglyMeasurable.integral_prod_right
        (ν := sampleMeasure n 0 Sigma) hφ_meas.stronglyMeasurable
    have heq : (fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          F (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        (fun t : Vec d => ∫ z : Fin n → Vec d, φ t z ∂sampleMeasure n 0 Sigma) := by
      funext t
      exact hint_transfer F hF t
    rw [heq]
    exact hstrong.measurable
  let T : ℕ → Vec d → ℝ := fun k y => min (H y) (k : ℝ)
  have hT_meas (k : ℕ) : Measurable (T k) := by
    dsimp [T]
    exact hH_meas.min measurable_const
  have hT_nonneg (k : ℕ) (y : Vec d) : 0 ≤ T k y := by
    dsimp [T]
    exact le_min (hH_nonneg y) (Nat.cast_nonneg k)
  have hT_le_H (k : ℕ) (y : Vec d) : T k y ≤ H y := by
    dsimp [T]
    exact min_le_left _ _
  have hT_le_nat (k : ℕ) (y : Vec d) : T k y ≤ (k : ℝ) := by
    dsimp [T]
    exact min_le_right _ _
  have hT_abs_le (k : ℕ) (y : Vec d) : |T k y| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (hT_nonneg k y)]
    exact hT_le_nat k y
  have hT_mono (k : ℕ) (y : Vec d) : T k y ≤ T (k + 1) y := by
    dsimp [T]
    refine le_min (min_le_left _ _) ?_
    exact le_trans (min_le_right _ _) (by exact_mod_cast Nat.le_succ k)
  have hT_bdd (k : ℕ) : ∃ C : ℝ, ∀ y : Vec d, |T k y| ≤ C :=
    ⟨(k : ℝ), hT_abs_le k⟩
  have hT_iSup (y : Vec d) :
      (⨆ k : ℕ, ENNReal.ofReal (T k y)) = ENNReal.ofReal (H y) := by
    apply le_antisymm
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (hT_le_H k y)
    · obtain ⟨k, hk⟩ := exists_nat_ge (H y)
      have hmin : T k y = H y := by
        dsimp [T]
        exact min_eq_left hk
      calc
        ENNReal.ofReal (H y) = ENNReal.ofReal (T k y) := by rw [hmin]
        _ ≤ ⨆ k : ℕ, ENNReal.ofReal (T k y) :=
          le_iSup (fun k : ℕ => ENNReal.ofReal (T k y)) k
  have hinner_integrable (k : ℕ) (t : Vec d) :
      Integrable (fun x : Fin n → Vec d =>
        T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
        (sampleMeasure n (localMean n mu t) Sigma) := by
    refine Integrable.of_bound
      ((hT_meas k).comp hY_meas).aestronglyMeasurable (k : ℝ) ?_
    exact Filter.Eventually.of_forall fun x => hT_abs_le k _
  have hinner_lint_eq (k : ℕ) (t : Vec d) :
      (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        ENNReal.ofReal
          (∫ x : Fin n → Vec d,
            T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
            ∂sampleMeasure n (localMean n mu t) Sigma) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal (hinner_integrable k t)
      (Filter.Eventually.of_forall fun x => hT_nonneg k _)
  have houter_bound (k : ℕ) (t : Vec d) :
      |∫ x : Fin n → Vec d,
          T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma| ≤
        (k : ℝ) * (sampleMeasure n 0 Sigma).real Set.univ := by
    rw [hint_transfer (T k) (hT_meas k) t]
    haveI : IsFiniteMeasure (sampleMeasure n 0 Sigma) := hsample_finite 0
    have hfun_meas : Measurable (fun z : Fin n → Vec d =>
        T k (t + Real.sqrt (n : ℝ) • sampleMean n z)) :=
      (hT_meas k).comp (measurable_const.add hbase_meas)
    have hfun_int : Integrable (fun z : Fin n → Vec d =>
        T k (t + Real.sqrt (n : ℝ) • sampleMean n z))
        (sampleMeasure n 0 Sigma) := by
      refine Integrable.of_bound hfun_meas.aestronglyMeasurable (k : ℝ) ?_
      exact Filter.Eventually.of_forall fun z => hT_abs_le k _
    have hconst_int : Integrable (fun _ : Fin n → Vec d => (k : ℝ))
        (sampleMeasure n 0 Sigma) :=
      integrable_const (k : ℝ)
    calc
      |∫ z : Fin n → Vec d,
          T k (t + Real.sqrt (n : ℝ) • sampleMean n z)
          ∂sampleMeasure n 0 Sigma|
          = ‖∫ z : Fin n → Vec d,
              T k (t + Real.sqrt (n : ℝ) • sampleMean n z)
              ∂sampleMeasure n 0 Sigma‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ∫ z : Fin n → Vec d,
            ‖T k (t + Real.sqrt (n : ℝ) • sampleMean n z)‖
            ∂sampleMeasure n 0 Sigma := norm_integral_le_integral_norm _
      _ = ∫ z : Fin n → Vec d,
            T k (t + Real.sqrt (n : ℝ) • sampleMean n z)
            ∂sampleMeasure n 0 Sigma := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun z => by
              change ‖T k (t + Real.sqrt (n : ℝ) • sampleMean n z)‖ =
                T k (t + Real.sqrt (n : ℝ) • sampleMean n z)
              rw [Real.norm_eq_abs, abs_of_nonneg (hT_nonneg k _)]
      _ ≤ ∫ z : Fin n → Vec d, (k : ℝ) ∂sampleMeasure n 0 Sigma :=
            integral_mono hfun_int hconst_int fun z => hT_le_nat k _
      _ = (k : ℝ) * (sampleMeasure n 0 Sigma).real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
  have houter_integrable (k : ℕ) :
      Integrable (fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
    refine Integrable.of_bound
      (hint_meas_fun (T k) (hT_meas k)).aestronglyMeasurable
      ((k : ℝ) * (sampleMeasure n 0 Sigma).real Set.univ) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact houter_bound k t
  have hinnerLint_meas (k : ℕ) :
      Measurable (fun t : Vec d =>
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) := by
    have heq : (fun t : Vec d =>
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        (fun t : Vec d =>
          ENNReal.ofReal
            (∫ x : Fin n → Vec d,
              T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
              ∂sampleMeasure n (localMean n mu t) Sigma)) := by
      funext t
      exact hinner_lint_eq k t
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (hint_meas_fun (T k) (hT_meas k))
  have hLk_eq_Rk (k : ℕ) :
      (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        (∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (T k (p.1 + p.2)) ∂jointMeasure Sigma tau) := by
    have hL : (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        ENNReal.ofReal
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
      calc
        (∫⁻ t : Vec d,
            ∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
          ∫⁻ t : Vec d,
            ENNReal.ofReal
              (∫ x : Fin n → Vec d,
                T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
                ∂sampleMeasure n (localMean n mu t) Sigma) ∂tau := by
            apply lintegral_congr
            intro t
            exact hinner_lint_eq k t
        _ = ENNReal.ofReal
              (∫ t : Vec d,
                ∫ x : Fin n → Vec d,
                  T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
                  ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
            exact (ofReal_integral_eq_lintegral_ofReal (houter_integrable k)
              (Filter.Eventually.of_forall fun t =>
                integral_nonneg fun x => hT_nonneg k _)).symm
    have hjoint_int :
        Integrable (fun p : Vec d × Vec d => T k (p.1 + p.2))
          (jointMeasure Sigma tau) := by
      refine Integrable.of_bound
        ((hT_meas k).comp hpair_meas).aestronglyMeasurable (k : ℝ) ?_
      exact Filter.Eventually.of_forall fun p => hT_abs_le k _
    have hR : (∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (T k (p.1 + p.2)) ∂jointMeasure Sigma tau) =
        ENNReal.ofReal
          (∫ p : Vec d × Vec d, T k (p.1 + p.2) ∂jointMeasure Sigma tau) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hjoint_int
        (Filter.Eventually.of_forall fun p => hT_nonneg k _)
    have hreal := htest (T k) (hT_meas k) (hT_bdd k)
    rw [hL, hR, hreal]
  have hT_monotone : Monotone T := monotone_nat_of_le_succ hT_mono
  have hinner_supi (t : Vec d) :
      (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        ⨆ k : ℕ,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma := by
    have hsup := lintegral_iSup
      (μ := sampleMeasure n (localMean n mu t) Sigma)
      (f := fun (k : ℕ) (x : Fin n → Vec d) =>
        ENNReal.ofReal (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu))))
      (fun k => ENNReal.measurable_ofReal.comp ((hT_meas k).comp hY_meas))
      (fun k l hkl x => ENNReal.ofReal_le_ofReal (hT_monotone hkl _))
    rw [← hsup]
    apply lintegral_congr
    intro x
    exact (hT_iSup (Real.sqrt (n : ℝ) • (sampleMean n x - mu))).symm
  have hLH_supi :
      (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        ⨆ k : ℕ,
          ∫⁻ t : Vec d,
            ∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal
                (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
    calc
      (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        ∫⁻ t : Vec d,
          ⨆ k : ℕ,
            ∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal
                (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
          apply lintegral_congr
          intro t
          exact hinner_supi t
      _ = ⨆ k : ℕ,
            ∫⁻ t : Vec d,
              ∫⁻ x : Fin n → Vec d,
                ENNReal.ofReal
                  (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
                ∂sampleMeasure n (localMean n mu t) Sigma ∂tau := by
          exact lintegral_iSup hinnerLint_meas fun k l hkl t =>
            lintegral_mono fun x =>
              ENNReal.ofReal_le_ofReal (hT_monotone hkl _)
  have hRH_supi :
      (∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (H (p.1 + p.2)) ∂jointMeasure Sigma tau) =
        ⨆ k : ℕ,
          ∫⁻ p : Vec d × Vec d,
            ENNReal.ofReal (T k (p.1 + p.2)) ∂jointMeasure Sigma tau := by
    have hsup := lintegral_iSup
      (μ := jointMeasure Sigma tau)
      (f := fun (k : ℕ) (p : Vec d × Vec d) =>
        ENNReal.ofReal (T k (p.1 + p.2)))
      (fun k => ENNReal.measurable_ofReal.comp ((hT_meas k).comp hpair_meas))
      (fun k l hkl p => ENNReal.ofReal_le_ofReal (hT_monotone hkl _))
    rw [← hsup]
    apply lintegral_congr
    intro p
    exact (hT_iSup (p.1 + p.2)).symm
  have hlint_eq :
      (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        (∫⁻ p : Vec d × Vec d,
          ENNReal.ofReal (H (p.1 + p.2)) ∂jointMeasure Sigma tau) := by
    rw [hLH_supi, hRH_supi]
    exact iSup_congr fun k => hLk_eq_Rk k
  have hinnerH_meas :
      Measurable (fun t : Vec d =>
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) := by
    have heq : (fun t : Vec d =>
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) =
        (fun t : Vec d =>
          ⨆ k : ℕ,
            ∫⁻ x : Fin n → Vec d,
              ENNReal.ofReal
                (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
              ∂sampleMeasure n (localMean n mu t) Sigma) := by
      funext t
      exact hinner_supi t
    rw [heq]
    exact Measurable.iSup
      (f := fun (k : ℕ) (t : Vec d) =>
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            (T k (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma)
      hinnerLint_meas
  have hae_inner_lt :
      ∀ᵐ t : Vec d ∂tau,
        (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          ∂sampleMeasure n (localMean n mu t) Sigma) < ⊤ :=
    ae_lt_top hinnerH_meas (ne_of_lt hfin)
  have hae_integrable :
      ∀ᵐ t : Vec d ∂tau,
        Integrable (fun x : Fin n → Vec d =>
          H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
          (sampleMeasure n (localMean n mu t) Sigma) := by
    filter_upwards [hae_inner_lt] with t ht
    exact (lintegral_ofReal_ne_top_iff_integrable hHY_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hH_nonneg _)).mp (ne_of_lt ht)
  have hgH_lint_eq :
      (∫⁻ t : Vec d,
          ENNReal.ofReal
            (∫ x : Fin n → Vec d,
              H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
              ∂sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
        (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              (H (Real.sqrt (n : ℝ) • (sampleMean n x - mu)))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) := by
    apply lintegral_congr_ae
    filter_upwards [hae_integrable] with t ht
    exact ofReal_integral_eq_lintegral_ofReal ht
      (Filter.Eventually.of_forall fun x => hH_nonneg _)
  have hout_integrable :
      Integrable (fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma) tau := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hint_meas_fun H hH_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t =>
        integral_nonneg fun x => hH_nonneg _)).mp ?_
    rw [hgH_lint_eq]
    exact ne_of_lt hfin
  have hjoint_integrable :
      Integrable (fun p : Vec d × Vec d => H (p.1 + p.2))
        (jointMeasure Sigma tau) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hHpair_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hH_nonneg _)).mp ?_
    rw [← hlint_eq]
    exact ne_of_lt hfin
  have hjoint_lint_lt :
      (∫⁻ p : Vec d × Vec d,
        ENNReal.ofReal (H (p.1 + p.2)) ∂jointMeasure Sigma tau) < ⊤ := by
    rw [← hlint_eq]
    exact hfin
  have hEqENN :
      ENNReal.ofReal
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
      ENNReal.ofReal
        (∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau) := by
    have hOfI :
        ENNReal.ofReal
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
              ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
          (∫⁻ t : Vec d,
            ENNReal.ofReal
              (∫ x : Fin n → Vec d,
                H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
                ∂sampleMeasure n (localMean n mu t) Sigma) ∂tau) :=
      ofReal_integral_eq_lintegral_ofReal hout_integrable
        (Filter.Eventually.of_forall fun t =>
          integral_nonneg fun x => hH_nonneg _)
    have hOfJ :
        ENNReal.ofReal
          (∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau) =
          (∫⁻ p : Vec d × Vec d,
            ENNReal.ofReal (H (p.1 + p.2)) ∂jointMeasure Sigma tau) :=
      ofReal_integral_eq_lintegral_ofReal hjoint_integrable
        (Filter.Eventually.of_forall fun p => hH_nonneg _)
    rw [hOfI, hgH_lint_eq, hlint_eq, ← hOfJ]
  have hintegral_eq :
      (∫ t : Vec d,
        ∫ x : Fin n → Vec d,
          H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
          ∂sampleMeasure n (localMean n mu t) Sigma ∂tau) =
        (∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau) := by
    have hI_nonneg :
        0 ≤ ∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            H (Real.sqrt (n : ℝ) • (sampleMean n x - mu))
            ∂sampleMeasure n (localMean n mu t) Sigma ∂tau :=
      integral_nonneg fun t => integral_nonneg fun x => hH_nonneg _
    have hJ_nonneg :
        0 ≤ ∫ p : Vec d × Vec d, H (p.1 + p.2) ∂jointMeasure Sigma tau :=
      integral_nonneg fun p => hH_nonneg _
    exact (ENNReal.ofReal_eq_ofReal_iff hI_nonneg hJ_nonneg).mp hEqENN
  exact ⟨hlint_eq, hjoint_lint_lt, hjoint_integrable, hae_integrable,
    hout_integrable, hintegral_eq⟩
  /- @proof-region region.target-node.session.3da52edd064e5b6e end -/

end Statlib.Imported

