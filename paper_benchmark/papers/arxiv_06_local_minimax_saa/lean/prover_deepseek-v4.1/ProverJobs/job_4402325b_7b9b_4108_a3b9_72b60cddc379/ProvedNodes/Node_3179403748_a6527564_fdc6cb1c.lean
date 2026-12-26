import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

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
theorem uniform_tv_modulus_on_kernel_fiber_a6527564 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (mu : Vec d) (t : Vec d) (M : ℝ) (hM : 0 < M) (ht : t ∈ localBall M)
    (eta : ℝ) (heta : 0 < eta),
    ∃ delta : ℝ, 0 < delta ∧
      ∀ s s' : Vec d,
        s ∈ localBall M →
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) →
        s' ∈ localBall M →
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) →
        eucNorm (s - s') < delta →
        sSup { r : ℝ |
          ∃ A : Set (Fin n → Vec d),
            MeasurableSet A ∧
            r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                  ((sampleMeasure n (localMean n mu s') Sigma) A).toReal| } < eta := by
  /- @proof-region region.target-node.session.7ca6acc633bacfca begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd mu t M hM ht eta heta
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hcpos : 0 < c := by
    dsimp [c]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))
  let TV : Measure (Fin n → Vec d) → Measure (Fin n → Vec d) → ℝ :=
    fun m1 m2 => sSup { r : ℝ |
      ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(m1 A).toReal - (m2 A).toReal| }
  let Aroot : Matrix (Fin d) (Fin d) ℝ := hSigma_psd.sqrt
  let gamma : Measure (Vec d) :=
    Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)
  have hSigma_avg : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma_symm]
    ext i j
    simp
    ring
  have hgauss : ∀ theta : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma =
        Measure.map (fun y : Vec d => theta + Aroot.mulVec y) gamma := by
    intro theta
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [hSigma_avg]
    exact dif_pos hSigma_psd
  have hA_meas : Measurable (fun y : Vec d => Aroot.mulVec y) := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [Matrix.mulVec]
    measurability
  have hgauss_translate : ∀ theta h : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (theta + h) Sigma =
        Measure.map (fun z : Vec d => theta + z)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure h Sigma) := by
    intro theta h
    rw [hgauss (theta + h), hgauss h, Measure.map_map]
    · congr 1
      funext y
      simp [Function.comp, add_assoc]
    · measurability
    · exact measurable_const.add hA_meas
  have hsample_translate : ∀ theta h : Vec d,
      sampleMeasure n (theta + h) Sigma =
        Measure.map (fun x : Fin n → Vec d => fun i : Fin n => theta + x i)
          (sampleMeasure n h Sigma) := by
    intro theta h
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure h Sigma) := by
      rw [hgauss h]
      constructor
      rw [Measure.map_apply (measurable_const.add hA_meas) MeasurableSet.univ]
      simp
    unfold sampleMeasure
    simp only [hgauss_translate theta h]
    rw [← Measure.pi_map_pi]
    · intro i
      measurability
  have hTV_translate : ∀ theta h : Vec d,
      TV (sampleMeasure n (theta + h) Sigma) (sampleMeasure n theta Sigma)
        = TV (sampleMeasure n h Sigma) (sampleMeasure n 0 Sigma) := by
    intro theta h
    let T : (Fin n → Vec d) → (Fin n → Vec d) := fun x i => theta + x i
    let Tinv : (Fin n → Vec d) → (Fin n → Vec d) := fun x i => -theta + x i
    have hT_meas : Measurable T := by
      dsimp [T]
      apply measurable_pi_iff.mpr
      intro i
      measurability
    have hTinv_meas : Measurable Tinv := by
      dsimp [Tinv]
      apply measurable_pi_iff.mpr
      intro i
      measurability
    have hmap_theta : sampleMeasure n theta Sigma =
        Measure.map T (sampleMeasure n 0 Sigma) := by
      dsimp [T]
      simpa using hsample_translate theta (0 : Vec d)
    have hmap_theta_h : sampleMeasure n (theta + h) Sigma =
        Measure.map T (sampleMeasure n h Sigma) := by
      dsimp [T]
      exact hsample_translate theta h
    have hpre_Tinv : ∀ B : Set (Fin n → Vec d), T ⁻¹' (Tinv ⁻¹' B) = B := by
      intro B
      ext x
      simp [T, Tinv]
    have hsets :
        { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
          r = |((sampleMeasure n (theta + h) Sigma) A).toReal -
               ((sampleMeasure n theta Sigma) A).toReal| } =
        { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
          r = |((sampleMeasure n h Sigma) B).toReal -
               ((sampleMeasure n 0 Sigma) B).toReal| } := by
      ext r
      constructor
      · rintro ⟨A, hA, rfl⟩
        let B := T ⁻¹' A
        have hB : MeasurableSet B := hT_meas hA
        have h1 : (sampleMeasure n (theta + h) Sigma) A =
            (sampleMeasure n h Sigma) B := by
          rw [hmap_theta_h, Measure.map_apply hT_meas hA]
        have h2 : (sampleMeasure n theta Sigma) A =
            (sampleMeasure n 0 Sigma) B := by
          rw [hmap_theta, Measure.map_apply hT_meas hA]
        exact ⟨B, hB, by rw [h1, h2]⟩
      · rintro ⟨B, hB, rfl⟩
        let A := Tinv ⁻¹' B
        have hA : MeasurableSet A := hTinv_meas hB
        have hpre : T ⁻¹' A = B := hpre_Tinv B
        have h1 : (sampleMeasure n (theta + h) Sigma) A =
            (sampleMeasure n h Sigma) B := by
          rw [hmap_theta_h, Measure.map_apply hT_meas hA, hpre]
        have h2 : (sampleMeasure n theta Sigma) A =
            (sampleMeasure n 0 Sigma) B := by
          rw [hmap_theta, Measure.map_apply hT_meas hA, hpre]
        exact ⟨A, hA, by rw [h1, h2]⟩
    dsimp [TV]
    rw [hsets]
  have hgauss_prob : ∀ theta : Vec d,
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma) := by
    intro theta
    rw [hgauss theta]
    constructor
    rw [Measure.map_apply (measurable_const.add hA_meas) MeasurableSet.univ]
    simp
  have hsample_prob : ∀ theta : Vec d,
      IsProbabilityMeasure (sampleMeasure n theta Sigma) := by
    intro theta
    haveI := hgauss_prob theta
    unfold sampleMeasure
    infer_instance
  have tv_bddAbove : ∀ (m1 m2 : Measure (Fin n → Vec d)),
      IsProbabilityMeasure m1 → IsProbabilityMeasure m2 →
      BddAbove { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(m1 A).toReal - (m2 A).toReal| } := by
    intro m1 m2 hm1 hm2
    letI : IsProbabilityMeasure m1 := hm1
    letI : IsProbabilityMeasure m2 := hm2
    refine ⟨1, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    have h10 : 0 ≤ (m1 A).toReal := ENNReal.toReal_nonneg
    have h11 : (m1 A).toReal ≤ 1 := by
      simpa [Measure.real] using measureReal_le_one (μ := m1) (s := A)
    have h20 : 0 ≤ (m2 A).toReal := ENNReal.toReal_nonneg
    have h21 : (m2 A).toReal ≤ 1 := by
      simpa [Measure.real] using measureReal_le_one (μ := m2) (s := A)
    rw [abs_le]
    constructor <;> linarith
  have tv_le_of_set : ∀ (m1 m2 : Measure (Fin n → Vec d)),
      IsProbabilityMeasure m1 → IsProbabilityMeasure m2 →
      ∀ A : Set (Fin n → Vec d), MeasurableSet A →
      |(m1 A).toReal - (m2 A).toReal| ≤ TV m1 m2 := by
    intro m1 m2 hm1 hm2 A hA
    exact le_csSup (tv_bddAbove m1 m2 hm1 hm2) ⟨A, hA, rfl⟩
  have tv_nonneg : ∀ (m1 m2 : Measure (Fin n → Vec d)),
      IsProbabilityMeasure m1 → IsProbabilityMeasure m2 → 0 ≤ TV m1 m2 := by
    intro m1 m2 hm1 hm2
    have h := tv_le_of_set m1 m2 hm1 hm2 ∅ MeasurableSet.empty
    simpa using h
  have tv_symm : ∀ m1 m2 : Measure (Fin n → Vec d), TV m1 m2 = TV m2 m1 := by
    intro m1 m2
    dsimp [TV]
    congr 1
    ext r
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, hA, by rw [abs_sub_comm]⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, hA, by rw [abs_sub_comm]⟩
  have tv_self : ∀ m : Measure (Fin n → Vec d), TV m m = 0 := by
    intro m
    dsimp [TV]
    have hsets : { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(m A).toReal - (m A).toReal| } = {0} := by
      ext r
      constructor
      · rintro ⟨A, hA, rfl⟩
        simp
      · intro hr
        subst r
        exact ⟨∅, MeasurableSet.empty, by simp⟩
    rw [hsets]
    simp
  have tv_triangle : ∀ (m1 m2 m3 : Measure (Fin n → Vec d)),
      IsProbabilityMeasure m1 → IsProbabilityMeasure m2 → IsProbabilityMeasure m3 →
      TV m1 m3 ≤ TV m1 m2 + TV m2 m3 := by
    intro m1 m2 m3 hm1 hm2 hm3
    refine csSup_le ?_ ?_
    · exact ⟨0, ∅, MeasurableSet.empty, by simp⟩
    · rintro r ⟨A, hA, rfl⟩
      have h12 := tv_le_of_set m1 m2 hm1 hm2 A hA
      have h23 := tv_le_of_set m2 m3 hm2 hm3 A hA
      calc
        |(m1 A).toReal - (m3 A).toReal|
            = |((m1 A).toReal - (m2 A).toReal) +
                ((m2 A).toReal - (m3 A).toReal)| := by ring_nf
        _ ≤ |(m1 A).toReal - (m2 A).toReal| +
              |(m2 A).toReal - (m3 A).toReal| := abs_add_le _ _
        _ ≤ TV m1 m2 + TV m2 m3 := add_le_add h12 h23
  have hdot_add : ∀ (w x y : Vec d), eucDot w (x + y) = eucDot w x + eucDot w y := by
    intro w x y
    simp [eucDot, Finset.sum_add_distrib, mul_add]
  have hdot_sub : ∀ (w x y : Vec d), eucDot w (x - y) = eucDot w x - eucDot w y := by
    intro w x y
    simp [eucDot, Finset.sum_sub_distrib, mul_sub]
  have hdot_smul : ∀ (w : Vec d) (a : ℝ) (x : Vec d),
      eucDot w (a • x) = a * eucDot w x := by
    intro w a x
    unfold eucDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [smul_eq_mul]
    ring
  have hlocal_diff : ∀ s s' : Vec d,
      localMean n mu s - localMean n mu s' = c • (s - s') := by
    intro s s'
    dsimp [localMean]
    rw [add_sub_add_left_eq_sub, smul_sub]
  have horth_of_fiber : ∀ s s' : Vec d,
      (∀ w : Vec d, Sigma.mulVec w = 0 →
        eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) →
      (∀ w : Vec d, Sigma.mulVec w = 0 →
        eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) →
      ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w (s - s') = 0 := by
    intro s s' hs hs' w hw
    have h1 := hs w hw
    have h2 := hs' w hw
    have hzero : c * eucDot w (s - s') = 0 := by
      have hsub : eucDot w (localMean n mu s - localMean n mu s') = 0 := by
        rw [hdot_sub, ← h1, h2, sub_self]
      rw [hlocal_diff s s', hdot_smul] at hsub
      exact hsub
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hcpos)
  let E := EuclideanSpace ℝ (Fin d)
  let toE : Vec d →ₗ[ℝ] E := (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap
  let fromE : E →ₗ[ℝ] Vec d := (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
  have hfrom_to : ∀ x : Vec d, fromE (toE x) = x := by
    intro x
    simpa [toE, fromE] using (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply x
  have hto_from : ∀ y : E, toE (fromE y) = y := by
    intro y
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply y
  have hto_apply : ∀ (x : Vec d) (i : Fin d), (toE x).ofLp i = x i := by
    intro x i
    have h := congrFun (hfrom_to x) i
    simpa [fromE] using h
  have hinner_eq : ∀ x y : Vec d, inner ℝ (toE x) (toE y) = eucDot x y := by
    intro x y
    rw [PiLp.inner_apply]
    rw [eucDot]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hto_apply x i, hto_apply y i, RCLike.inner_apply]
    simp
    ring
  have hnorm_eq : ∀ x : Vec d, eucNorm x = ‖toE x‖ := by
    intro x
    rw [eucNorm, ← Real.sqrt_sq (norm_nonneg (toE x))]
    congr 1
    rw [eucDot, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hto_apply x i]
    simp [sq]
  let mulLin : Vec d →ₗ[ℝ] Vec d := Sigma.mulVecLin
  let K : Submodule ℝ E := LinearMap.ker (mulLin.comp fromE)
  let k : ℕ := Module.finrank ℝ (Kᗮ)
  let b : OrthonormalBasis (Fin k) ℝ (Kᗮ) := stdOrthonormalBasis ℝ (Kᗮ)
  have hmemK : ∀ w : Vec d, Sigma.mulVec w = 0 → toE w ∈ K := by
    intro w hw
    change mulLin (fromE (toE w)) = 0
    rw [hfrom_to]
    simpa [mulLin] using hw
  have hmemOrth : ∀ v : Vec d,
      (∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0) → toE v ∈ Kᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hzero : Sigma.mulVec (fromE u) = 0 := by
      have htmp : mulLin (fromE u) = 0 := hu
      simpa [mulLin] using htmp
    have hdot := hv (fromE u) hzero
    have hinner := hinner_eq (fromE u) v
    rw [hto_from u] at hinner
    rw [hinner, hdot]
  have hsum_basis : ∀ x : Kᗮ,
      (x : E) = ∑ i : Fin k, (b.repr x).ofLp i • ((b i : Kᗮ) : E) := by
    intro x
    have h := OrthonormalBasis.sum_repr b x
    have h' := congrArg (fun y : Kᗮ => (y : E)) h
    simpa using h'.symm
  have hcoeff_bound : ∀ (x : Kᗮ) (i : Fin k),
      |(b.repr x).ofLp i| ≤ ‖(x : E)‖ := by
    intro x i
    rw [OrthonormalBasis.repr_apply_apply]
    have hcs := abs_real_inner_le_norm (b i) x
    have hbi : ‖b i‖ = 1 := OrthonormalBasis.norm_eq_one b i
    calc
      |inner ℝ (b i) x| ≤ ‖b i‖ * ‖x‖ := hcs
      _ = ‖x‖ := by rw [hbi, one_mul]
      _ = ‖(x : E)‖ := rfl
  let vi : Fin k → Vec d := fun i => fromE ((b i : Kᗮ) : E)
  have hvi_orth : ∀ i : Fin k, ∀ w : Vec d,
      Sigma.mulVec w = 0 → eucDot w (vi i) = 0 := by
    intro i w hw
    have hwK := hmemK w hw
    have hbi_mem : ((b i : Kᗮ) : E) ∈ Kᗮ := (b i).2
    have hinner0 := Submodule.inner_right_of_mem_orthogonal (K := K) hwK hbi_mem
    have hinner := hinner_eq w (vi i)
    have htovi : toE (vi i) = ((b i : Kᗮ) : E) := by
      dsimp [vi]
      exact hto_from _
    rw [htovi] at hinner
    rw [← hinner]
    exact hinner0
  have hdep := singular_gaussian_kernel_fiber_measurability_edbdfa3c
    d n hn Sigma hSigma_symm hSigma_psd (0 : Vec d)
  let eps : ℝ := eta / (2 * ((k : ℝ) + 1))
  have hepspos : 0 < eps := by
    dsimp [eps]
    apply div_pos heta
    positivity
  have h_exists_rho : ∀ i : Fin k, ∃ rho : ℝ, 0 < rho ∧
      ∀ a : ℝ, |a| < rho →
        TV (sampleMeasure n (a • vi i) Sigma) (sampleMeasure n 0 Sigma) < eps := by
    intro i
    have htend : Tendsto
        (fun a : ℝ => TV (sampleMeasure n (a • vi i) Sigma)
          (sampleMeasure n 0 Sigma)) (𝓝 0) (𝓝 0) := by
      have hraw := hdep.2 (vi i) (hvi_orth i)
      simpa [TV, zero_add] using hraw
    have hev := htend.eventually (Iio_mem_nhds hepspos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨rho, hrho_pos, hrho⟩ := hev
    refine ⟨rho, hrho_pos, ?_⟩
    intro a ha
    have hdist : dist a (0 : ℝ) < rho := by
      simpa [Real.dist_eq] using ha
    exact hrho hdist
  let rhoF : Fin k → ℝ := fun i => Classical.choose (h_exists_rho i)
  have hrhoF_pos : ∀ i : Fin k, 0 < rhoF i := by
    intro i
    exact (Classical.choose_spec (h_exists_rho i)).1
  have hsmall : ∀ (i : Fin k) (a : ℝ), |a| < rhoF i →
      TV (sampleMeasure n (a • vi i) Sigma) (sampleMeasure n 0 Sigma) < eps := by
    intro i a ha
    exact (Classical.choose_spec (h_exists_rho i)).2 a ha
  let rsmall : Fin k → ℝ := fun i => min (rhoF i) 1
  have hrsmall_pos : ∀ i : Fin k, 0 < rsmall i := by
    intro i
    exact lt_min (hrhoF_pos i) zero_lt_one
  have hrsmall_le_one : ∀ i : Fin k, rsmall i ≤ 1 := by
    intro i
    exact min_le_right _ _
  let P : ℝ := ∏ i : Fin k, rsmall i
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (fun i hi => hrsmall_pos i)
  have hP_le_rho : ∀ i : Fin k, P ≤ rhoF i := by
    intro i
    have hsplit : P = rsmall i * ∏ j ∈ Finset.univ.erase i, rsmall j := by
      dsimp [P]
      rw [← Finset.mul_prod_erase Finset.univ rsmall (Finset.mem_univ i)]
    have hrest_le_one : ∏ j ∈ Finset.univ.erase i, rsmall j ≤ 1 := by
      apply Finset.prod_le_one
      · intro j hj
        exact le_of_lt (hrsmall_pos j)
      · intro j hj
        exact hrsmall_le_one j
    calc
      P = rsmall i * ∏ j ∈ Finset.univ.erase i, rsmall j := hsplit
      _ ≤ rsmall i * 1 :=
          mul_le_mul_of_nonneg_left hrest_le_one (le_of_lt (hrsmall_pos i))
      _ = rsmall i := mul_one _
      _ ≤ rhoF i := min_le_left _ _
  let delta : ℝ := P / (2 * (c + 1))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact div_pos hPpos (mul_pos (by norm_num) (by linarith [hcpos]))
  have hc_delta_le : c * delta < P / 2 := by
    dsimp [delta]
    have hc1 : 0 < c + 1 := by linarith
    have hfrac : c / (c + 1) < 1 := by
      rw [div_lt_one hc1]
      linarith
    have hhalfpos : 0 < P / 2 := half_pos hPpos
    calc
      c * (P / (2 * (c + 1)))
          = (c / (c + 1)) * (P / 2) := by
            field_simp [ne_of_gt hc1]
      _ < 1 * (P / 2) := mul_lt_mul_of_pos_right hfrac hhalfpos
      _ = P / 2 := one_mul _
  have hc_delta_lt_rho : ∀ i : Fin k, c * delta < rhoF i := by
    intro i
    calc
      c * delta < P / 2 := hc_delta_le
      _ ≤ rhoF i / 2 := by linarith [hP_le_rho i]
      _ < rhoF i := by linarith [hrhoF_pos i]
  have tv_finset_bound : ∀ (S : Finset (Fin k)) (theta0 : Vec d)
      (coef : Fin k → ℝ),
      TV (sampleMeasure n (theta0 + S.sum (fun i => coef i • vi i)) Sigma)
         (sampleMeasure n theta0 Sigma)
      ≤ S.sum (fun i => TV (sampleMeasure n (coef i • vi i) Sigma)
                             (sampleMeasure n 0 Sigma)) := by
    intro S theta0 coef
    classical
    induction S using Finset.induction_on with
    | empty =>
        simp [tv_self]
    | insert i S hi ih =>
        have harg : theta0 + ((insert i S).sum (fun j => coef j • vi j))
            = (theta0 + S.sum (fun j => coef j • vi j)) + (coef i • vi i) := by
          rw [Finset.sum_insert hi]
          abel
        rw [harg, Finset.sum_insert hi]
        have htri := tv_triangle
          (sampleMeasure n ((theta0 + S.sum (fun j => coef j • vi j)) +
            (coef i • vi i)) Sigma)
          (sampleMeasure n (theta0 + S.sum (fun j => coef j • vi j)) Sigma)
          (sampleMeasure n theta0 Sigma)
          (hsample_prob _) (hsample_prob _) (hsample_prob _)
        have htrans := hTV_translate
          (theta0 + S.sum (fun j => coef j • vi j)) (coef i • vi i)
        calc
          TV (sampleMeasure n ((theta0 + S.sum (fun j => coef j • vi j)) +
                (coef i • vi i)) Sigma) (sampleMeasure n theta0 Sigma)
              ≤ TV (sampleMeasure n ((theta0 + S.sum (fun j => coef j • vi j)) +
                    (coef i • vi i)) Sigma)
                  (sampleMeasure n (theta0 + S.sum (fun j => coef j • vi j)) Sigma) +
                TV (sampleMeasure n (theta0 + S.sum (fun j => coef j • vi j)) Sigma)
                  (sampleMeasure n theta0 Sigma) := htri
          _ = TV (sampleMeasure n (coef i • vi i) Sigma)
                  (sampleMeasure n 0 Sigma) +
                TV (sampleMeasure n (theta0 + S.sum (fun j => coef j • vi j)) Sigma)
                  (sampleMeasure n theta0 Sigma) := by rw [htrans]
          _ ≤ TV (sampleMeasure n (coef i • vi i) Sigma)
                  (sampleMeasure n 0 Sigma) +
                S.sum (fun j => TV (sampleMeasure n (coef j • vi j) Sigma)
                                    (sampleMeasure n 0 Sigma)) :=
              add_le_add (le_refl _) ih
  refine ⟨delta, hdelta_pos, ?_⟩
  intro s s' hsball hsfiber hs'ball hs'fiber hdist
  show TV (sampleMeasure n (localMean n mu s) Sigma)
      (sampleMeasure n (localMean n mu s') Sigma) < eta
  let v : Vec d := s - s'
  have hv_orth : ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0 := by
    simpa [v] using horth_of_fiber s s' hsfiber hs'fiber
  let x : Kᗮ := ⟨toE v, hmemOrth v hv_orth⟩
  let acoef : Fin k → ℝ := fun i => (b.repr x).ofLp i
  let tcoef : Fin k → ℝ := fun i => c * acoef i
  have htoE_sum : toE v = ∑ i : Fin k, acoef i • ((b i : Kᗮ) : E) := by
    simpa [acoef, x] using hsum_basis x
  have hv_sum : v = ∑ i : Fin k, acoef i • vi i := by
    have h := congrArg fromE htoE_sum
    simpa [vi, hfrom_to] using h
  have hmean_sum : localMean n mu s - localMean n mu s' =
      ∑ i : Fin k, tcoef i • vi i := by
    rw [hlocal_diff s s']
    change c • v = ∑ i : Fin k, tcoef i • vi i
    rw [hv_sum]
    dsimp [tcoef]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul]
  have htheta_eq : localMean n mu s =
      localMean n mu s' + ∑ i : Fin k, tcoef i • vi i := by
    rw [← hmean_sum]
    abel
  have htv_bound := tv_finset_bound Finset.univ (localMean n mu s') tcoef
  rw [← htheta_eq] at htv_bound
  have hcoeff_abs : ∀ i : Fin k, |acoef i| ≤ eucNorm v := by
    intro i
    have h : |acoef i| ≤ ‖toE v‖ := by
      simpa [acoef, x] using hcoeff_bound x i
    rw [← hnorm_eq v] at h
    exact h
  have ht_abs_lt : ∀ i : Fin k, |tcoef i| < rhoF i := by
    intro i
    have h1 : |tcoef i| = c * |acoef i| := by
      dsimp [tcoef]
      rw [abs_mul, abs_of_pos hcpos]
    have h2 : |acoef i| ≤ eucNorm v := hcoeff_abs i
    have h3 : eucNorm v < delta := by
      simpa [v] using hdist
    have h4 : c * |acoef i| < c * delta :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h3) hcpos
    calc
      |tcoef i| = c * |acoef i| := h1
      _ < c * delta := h4
      _ < rhoF i := hc_delta_lt_rho i
  have hsum_le_eps : Finset.univ.sum (fun i : Fin k =>
      TV (sampleMeasure n (tcoef i • vi i) Sigma)
        (sampleMeasure n 0 Sigma)) ≤ (k : ℝ) * eps := by
    calc
      Finset.univ.sum (fun i : Fin k =>
          TV (sampleMeasure n (tcoef i • vi i) Sigma)
            (sampleMeasure n 0 Sigma))
          ≤ Finset.univ.sum (fun _ : Fin k => eps) := by
            apply Finset.sum_le_sum
            intro i hi
            exact le_of_lt (hsmall i (tcoef i) (ht_abs_lt i))
      _ = (k : ℝ) * eps := by simp
  have hkeps_lt : (k : ℝ) * eps < eta := by
    dsimp [eps]
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hkratio : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one hk1]
      linarith
    calc
      (k : ℝ) * (eta / (2 * ((k : ℝ) + 1)))
          = (eta / 2) * ((k : ℝ) / ((k : ℝ) + 1)) := by
            field_simp [ne_of_gt hk1]
      _ < (eta / 2) * 1 :=
            mul_lt_mul_of_pos_left hkratio (half_pos heta)
      _ = eta / 2 := by ring
      _ < eta := by linarith [heta]
  have hsum_lt_eta : Finset.univ.sum (fun i : Fin k =>
      TV (sampleMeasure n (tcoef i • vi i) Sigma)
        (sampleMeasure n 0 Sigma)) < eta :=
    lt_of_le_of_lt hsum_le_eps hkeps_lt
  exact lt_of_le_of_lt htv_bound hsum_lt_eta
  /- @proof-region region.target-node.session.7ca6acc633bacfca end -/

end Statlib.Imported

