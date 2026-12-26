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
theorem local_policy_risk_lipschitz_from_tv_a43cfaab : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (rho : ℝ) (hrho : 0 < rho),
    ∃ eta : ℝ, 0 < eta ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ s : Vec d, s ∈ localBall M →
        ∀ s' : Vec d, s' ∈ localBall M →
          eucNorm (s - s') < delta0 →
          (sSup { r : ℝ |
            ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
              r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                   ((sampleMeasure n (localMean n mu s') Sigma) A).toReal| }) < eta →
          ∀ pi : Policy d n Omega,
            |(∫ x : Fin n → Vec d,
                (supportFunction Omega (localMean n mu s) -
                  eucDot (pi.1 x).1 (localMean n mu s))
                ∂(sampleMeasure n (localMean n mu s) Sigma)) -
              (∫ x : Fin n → Vec d,
                (supportFunction Omega (localMean n mu s') -
                  eucDot (pi.1 x).1 (localMean n mu s'))
                ∂(sampleMeasure n (localMean n mu s') Sigma))| ≤ rho := by
  /- @proof-region region.target-node.session.53ef2e45e8892505 begin -/
  intro d n hn Omega hOmega_compact hOmega_zero mu M hM Sigma hSigma_symm hSigma_psd rho hrho
  have hcont_eucNorm : Continuous (fun w : Vec d => eucNorm w) := by
    unfold eucNorm eucDot
    fun_prop
  obtain ⟨R0, hR0⟩ := (hOmega_compact.image hcont_eucNorm).bddAbove
  have hR0_zero : eucNorm (0 : Vec d) ∈ (fun w : Vec d => eucNorm w) '' Omega :=
    ⟨0, hOmega_zero, rfl⟩
  have hR0_nonneg : 0 ≤ R0 := by
    have h0 : eucNorm (0 : Vec d) = 0 := by simp [eucNorm, eucDot]
    rw [← h0]
    exact hR0 hR0_zero
  let R : ℝ := max R0 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hR_bound : ∀ w : Vec d, w ∈ Omega → eucNorm w ≤ R := by
    intro w hw
    have hmem : eucNorm w ∈ (fun w : Vec d => eucNorm w) '' Omega := ⟨w, hw, rfl⟩
    exact le_trans (hR0 hmem) (le_max_left _ _)
  let B : ℝ := eucNorm mu + M
  have hB_pos : 0 < B := by
    dsimp [B]
    exact add_pos_of_nonneg_of_pos (by simp [eucNorm]) hM
  have hdot_nonneg : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    unfold eucDot
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have hCS : ∀ x y : Vec d, eucDot x y ≤ eucNorm x * eucNorm y := by
    intro x y
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d)) x y
    simpa [eucNorm, eucDot, sq] using h
  have heucDot_neg_right : ∀ x y : Vec d, eucDot x (-y) = -eucDot x y := by
    intro x y
    unfold eucDot
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.neg_apply]
    ring
  have heucNorm_neg : ∀ y : Vec d, eucNorm (-y) = eucNorm y := by
    intro y
    unfold eucNorm eucDot
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.neg_apply]
    ring
  have hCSabs : ∀ x y : Vec d, |eucDot x y| ≤ eucNorm x * eucNorm y := by
    intro x y
    rw [abs_le]
    constructor
    · have h := hCS x (-y)
      rw [heucDot_neg_right, heucNorm_neg] at h
      linarith
    · exact hCS x y
  have heucNorm_smul : ∀ (c : ℝ) (x : Vec d),
      eucNorm (c • x) = |c| * eucNorm x := by
    intro c x
    unfold eucNorm eucDot
    have hsum : (∑ i : Fin d, (c • x) i * (c • x) i) =
        c ^ 2 * ∑ i : Fin d, x i * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs c]
  have heucNorm_sq : ∀ x : Vec d, eucNorm x ^ 2 = eucDot x x := by
    intro x
    simpa [eucNorm] using Real.sq_sqrt (hdot_nonneg x)
  have heucDot_add_self : ∀ x y : Vec d,
      eucDot (x + y) (x + y) = eucDot x x + 2 * eucDot x y + eucDot y y := by
    intro x y
    unfold eucDot
    calc
      ∑ i : Fin d, (x + y) i * (x + y) i
          = ∑ i : Fin d, (x i * x i + 2 * (x i * y i) + y i * y i) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Pi.add_apply]
              ring
      _ = (∑ i : Fin d, x i * x i) + 2 * (∑ i : Fin d, x i * y i) +
            ∑ i : Fin d, y i * y i := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
              rw [Finset.mul_sum]
  have heucNorm_triangle : ∀ x y : Vec d,
      eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
    intro x y
    have hsq : eucNorm (x + y) ^ 2 ≤ (eucNorm x + eucNorm y) ^ 2 := by
      rw [heucNorm_sq (x + y), heucDot_add_self]
      nlinarith [hCS x y, heucNorm_sq x, heucNorm_sq y]
    have hA0 : 0 ≤ eucNorm (x + y) := Real.sqrt_nonneg _
    have hB0 : 0 ≤ eucNorm x + eucNorm y :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg hA0,
      Real.sqrt_sq_eq_abs, abs_of_nonneg hB0] at hsqrt
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn_real
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_sqrt_ge_one
  have hc_nonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hn_sqrt_pos)
  have hc_abs : |(Real.sqrt (n : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg hc_nonneg]
    by_contra h
    have h1 : 1 < (Real.sqrt (n : ℝ))⁻¹ := lt_of_not_ge h
    have h2 := mul_lt_mul_of_pos_right h1 hn_sqrt_pos
    rw [one_mul, inv_mul_cancel₀ (ne_of_gt hn_sqrt_pos)] at h2
    linarith
  have hlocalMean_bound : ∀ s : Vec d, s ∈ localBall M →
      eucNorm (localMean n mu s) ≤ B := by
    intro s hs
    have hs_le : eucNorm s ≤ M := hs
    calc
      eucNorm (localMean n mu s)
          = eucNorm (mu + (Real.sqrt (n : ℝ))⁻¹ • s) := rfl
      _ ≤ eucNorm mu + eucNorm ((Real.sqrt (n : ℝ))⁻¹ • s) := heucNorm_triangle _ _
      _ = eucNorm mu + |(Real.sqrt (n : ℝ))⁻¹| * eucNorm s := by
            rw [heucNorm_smul]
      _ ≤ eucNorm mu + 1 * eucNorm s := by
            have htmp : |(Real.sqrt (n : ℝ))⁻¹| * eucNorm s ≤ 1 * eucNorm s :=
              mul_le_mul_of_nonneg_right hc_abs (show 0 ≤ eucNorm s from Real.sqrt_nonneg _)
            linarith
      _ = eucNorm mu + eucNorm s := by ring
      _ ≤ eucNorm mu + M := by linarith
      _ = B := rfl
  have hdot_bddAbove : ∀ z : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
    intro z
    refine ⟨R * eucNorm z, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact le_trans (hCS (w : Vec d) z)
      (mul_le_mul_of_nonneg_right (hR_bound w w.2) (Real.sqrt_nonneg _))
  have hsupp_le_add : ∀ z z' : Vec d,
      supportFunction Omega z ≤ supportFunction Omega z' + R * eucNorm (z - z') := by
    intro z z'
    change sSup (Set.range (fun w : Omega => eucDot (w : Vec d) z)) ≤
      sSup (Set.range (fun w : Omega => eucDot (w : Vec d) z')) + R * eucNorm (z - z')
    apply csSup_le
    · exact ⟨eucDot ((⟨(0 : Vec d), hOmega_zero⟩ : Omega) : Vec d) z,
        ⟨⟨(0 : Vec d), hOmega_zero⟩, rfl⟩⟩
    · rintro _ ⟨w, rfl⟩
      have hsplit : eucDot (w : Vec d) z =
          eucDot (w : Vec d) z' + eucDot (w : Vec d) (z - z') := by
        unfold eucDot
        simp only [Pi.sub_apply, mul_sub]
        rw [Finset.sum_sub_distrib]
        ring
      change eucDot (w : Vec d) z ≤ _
      rw [hsplit]
      have h1 : eucDot (w : Vec d) z' ≤
          sSup (Set.range (fun w : Omega => eucDot (w : Vec d) z')) := by
        exact le_csSup (hdot_bddAbove z') ⟨w, rfl⟩
      have h2 : eucDot (w : Vec d) (z - z') ≤ R * eucNorm (z - z') := by
        calc
          eucDot (w : Vec d) (z - z') ≤ eucNorm (w : Vec d) * eucNorm (z - z') := hCS _ _
          _ ≤ R * eucNorm (z - z') :=
                mul_le_mul_of_nonneg_right (hR_bound w w.2) (Real.sqrt_nonneg _)
      linarith
  have heucNorm_sub_symm : ∀ z z' : Vec d, eucNorm (z' - z) = eucNorm (z - z') := by
    intro z z'
    have hneg : z' - z = -(z - z') := by abel
    rw [hneg, heucNorm_neg]
  have hsupp_lipschitz : ∀ z z' : Vec d,
      |supportFunction Omega z - supportFunction Omega z'| ≤ R * eucNorm (z - z') := by
    intro z z'
    have h1 := hsupp_le_add z z'
    have h2 := hsupp_le_add z' z
    rw [heucNorm_sub_symm z z'] at h2
    rw [abs_le]
    constructor <;> linarith
  have hlocalMean_diff : ∀ s s' : Vec d,
      localMean n mu s - localMean n mu s' =
        (Real.sqrt (n : ℝ))⁻¹ • (s - s') := by
    intro s s'
    ext i
    unfold localMean
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmean_move : ∀ s s' : Vec d,
      eucNorm (localMean n mu s - localMean n mu s') ≤ eucNorm (s - s') := by
    intro s s'
    rw [hlocalMean_diff, heucNorm_smul]
    calc
      |(Real.sqrt (n : ℝ))⁻¹| * eucNorm (s - s')
          ≤ 1 * eucNorm (s - s') :=
            mul_le_mul_of_nonneg_right hc_abs (Real.sqrt_nonneg _)
      _ = eucNorm (s - s') := one_mul _
  have hR1_pos : 0 < R + 1 := by linarith
  have hRB_nonneg : 0 ≤ R * B := mul_nonneg hR_nonneg (le_of_lt hB_pos)
  have hRB1_pos : 0 < R * B + 1 := by linarith
  have hdelta_den_pos : 0 < 4 * (R + 1) :=
    mul_pos (by norm_num) hR1_pos
  have heta_den_pos : 0 < 4 * (R * B + 1) :=
    mul_pos (by norm_num) hRB1_pos
  let delta0 : ℝ := rho / (4 * (R + 1))
  let eta : ℝ := rho / (4 * (R * B + 1))
  have hdelta0_pos : 0 < delta0 := div_pos hrho hdelta_den_pos
  have heta_pos : 0 < eta := div_pos hrho heta_den_pos
  refine ⟨eta, heta_pos, delta0, hdelta0_pos, ?_⟩
  intro s hs s' hs' hdist hD pi
  have hSigma_half : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
      rw [hSigma_symm]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hmat]
    exact hSigma_psd
  have hsample_prob : ∀ m : Vec d,
      IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    intro m
    unfold sampleMeasure
    simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
      dif_pos hSigma_half]
    let f : Vec d → Vec d := fun y => m + hSigma_half.sqrt *ᵥ y
    have hf_meas : Measurable f := by
      dsimp [f]
      fun_prop
    have hfactor : ∀ _ : Fin n, IsProbabilityMeasure
        (Measure.map f (Measure.pi fun _ : Fin d => gaussianReal 0 1)) := by
      intro _
      refine ⟨?_⟩
      rw [MeasureTheory.Measure.map_apply hf_meas MeasurableSet.univ]
      simp
    haveI : ∀ _ : Fin n, IsProbabilityMeasure
        (Measure.map f (Measure.pi fun _ : Fin d => gaussianReal 0 1)) := hfactor
    infer_instance
  let X := Fin n → Vec d
  let θ : Vec d := localMean n mu s
  let θ' : Vec d := localMean n mu s'
  let ν : Measure X := sampleMeasure n θ Sigma
  let ν' : Measure X := sampleMeasure n θ' Sigma
  haveI : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact hsample_prob θ
  haveI : IsProbabilityMeasure ν' := by
    dsimp [ν']
    exact hsample_prob θ'
  let D : ℝ := sSup { r : ℝ |
    ∃ A : Set X, MeasurableSet A ∧
      r = |(ν A).toReal - (ν' A).toReal| }
  have hDlt : D < eta := by
    simpa [D, ν, ν', θ, θ', X] using hD
  have htheta_bound : eucNorm θ ≤ B := by
    simpa [θ] using hlocalMean_bound s hs
  have htheta'_bound : eucNorm θ' ≤ B := by
    simpa [θ'] using hlocalMean_bound s' hs'
  have htheta_move : eucNorm (θ - θ') ≤ eucNorm (s - s') := by
    simpa [θ, θ'] using hmean_move s s'
  have hpi_meas : Measurable (fun x : X => (pi.1 x).1) :=
    measurable_subtype_coe.comp pi.2
  have hdot_meas : ∀ z : Vec d,
      Measurable (fun x : X => eucDot ((pi.1 x).1) z) := by
    intro z
    have hcont : Continuous (fun v : Vec d => eucDot v z) := by
      unfold eucDot
      fun_prop
    exact hcont.measurable.comp hpi_meas
  have hdot_point_bound : ∀ (x : X) (z : Vec d),
      |eucDot ((pi.1 x).1) z| ≤ R * eucNorm z := by
    intro x z
    calc
      |eucDot ((pi.1 x).1) z| ≤ eucNorm ((pi.1 x).1) * eucNorm z := hCSabs _ _
      _ ≤ R * eucNorm z :=
            mul_le_mul_of_nonneg_right (hR_bound ((pi.1 x).1) (pi.1 x).2)
              (Real.sqrt_nonneg _)
  have hdot_integrable : ∀ (z : Vec d) (κ : Measure X),
      IsProbabilityMeasure κ →
        Integrable (fun x : X => eucDot ((pi.1 x).1) z) κ := by
    intro z κ hκ
    haveI : IsProbabilityMeasure κ := hκ
    refine MeasureTheory.Integrable.of_bound (hdot_meas z).aestronglyMeasurable
      (R * eucNorm z) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hdot_point_bound x z
  have hconst_integrable : ∀ (c : ℝ) (κ : Measure X),
      IsProbabilityMeasure κ → Integrable (fun _ : X => c) κ := by
    intro c κ hκ
    haveI : IsProbabilityMeasure κ := hκ
    refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable |c| ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]
  have hconst_integral : ∀ (c : ℝ) (κ : Measure X),
      IsProbabilityMeasure κ → ∫ _ : X, c ∂κ = c := by
    intro c κ hκ
    haveI : IsProbabilityMeasure κ := hκ
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  let a_s : ℝ := supportFunction Omega θ
  let a_s' : ℝ := supportFunction Omega θ'
  let hfun : X → ℝ := fun x => eucDot ((pi.1 x).1) (θ - θ')
  let kfun : X → ℝ := fun x => eucDot ((pi.1 x).1) θ'
  let C : ℝ := R * B
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hR_nonneg (le_of_lt hB_pos)
  have hk_bound : ∀ x : X, |kfun x| ≤ C := by
    intro x
    calc
      |kfun x| ≤ eucNorm ((pi.1 x).1) * eucNorm θ' := hCSabs _ _
      _ ≤ R * eucNorm θ' :=
            mul_le_mul_of_nonneg_right (hR_bound ((pi.1 x).1) (pi.1 x).2)
              (Real.sqrt_nonneg _)
      _ ≤ R * B := mul_le_mul_of_nonneg_left htheta'_bound hR_nonneg
  have hhν_int : Integrable hfun ν := hdot_integrable (θ - θ') ν inferInstance
  have hkν_int : Integrable kfun ν := hdot_integrable θ' ν inferInstance
  have hkν'_int : Integrable kfun ν' := hdot_integrable θ' ν' inferInstance
  have hq_int_eq : ∫ x : X,
        (a_s - eucDot ((pi.1 x).1) θ) ∂ν =
      a_s - (∫ x : X, kfun x ∂ν) - (∫ x : X, hfun x ∂ν) := by
    have hpoint : (fun x : X => a_s - eucDot ((pi.1 x).1) θ) =
        fun x : X => (a_s - kfun x) - hfun x := by
      funext x
      have hlin : eucDot ((pi.1 x).1) θ =
          eucDot ((pi.1 x).1) θ' + eucDot ((pi.1 x).1) (θ - θ') := by
        unfold eucDot
        simp only [Pi.sub_apply, mul_sub]
        rw [Finset.sum_sub_distrib]
        ring
      dsimp [kfun, hfun]
      rw [hlin]
      ring
    rw [hpoint]
    have hcs_int : Integrable (fun x : X => a_s - kfun x) ν :=
      (hconst_integrable a_s ν inferInstance).sub hkν_int
    rw [MeasureTheory.integral_sub hcs_int hhν_int]
    rw [MeasureTheory.integral_sub (hconst_integrable a_s ν inferInstance) hkν_int]
    rw [hconst_integral a_s ν inferInstance]
  have hq'_int_eq : ∫ x : X,
        (a_s' - eucDot ((pi.1 x).1) θ') ∂ν' =
      a_s' - (∫ x : X, kfun x ∂ν') := by
    have hpoint : (fun x : X => a_s' - eucDot ((pi.1 x).1) θ') =
        fun x : X => a_s' - kfun x := by
      funext x
      rfl
    rw [hpoint]
    rw [MeasureTheory.integral_sub (hconst_integrable a_s' ν' inferInstance) hkν'_int]
    rw [hconst_integral a_s' ν' inferInstance]
  have hH_int_abs : |∫ x : X, hfun x ∂ν| ≤ R * eucNorm (θ - θ') := by
    have hae : ∀ᵐ x ∂ν, ‖hfun x‖ ≤ R * eucNorm (θ - θ') := by
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hdot_point_bound x (θ - θ')
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := ν) hae
    rw [MeasureTheory.probReal_univ, mul_one] at h
    simpa [Real.norm_eq_abs] using h
  have hH_bound : |∫ x : X, hfun x ∂ν| ≤ R * eucNorm (s - s') := by
    exact le_trans hH_int_abs
      (mul_le_mul_of_nonneg_left htheta_move hR_nonneg)
  have hA_bound : |a_s - a_s'| ≤ R * eucNorm (s - s') := by
    have h := hsupp_lipschitz θ θ'
    exact le_trans h (mul_le_mul_of_nonneg_left htheta_move hR_nonneg)
  have hTV_bound :
      |(∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν')| ≤ 2 * C * D := by
    obtain ⟨U, hU_meas, hU_left, hU_right⟩ :=
      MeasureTheory.hahn_decomposition ν ν'
    have hU_left_res : ν'.restrict U ≤ ν.restrict U := by
      rw [MeasureTheory.Measure.le_iff]
      intro t ht
      rw [MeasureTheory.Measure.restrict_apply (μ := ν') (s := U) (t := t) ht,
        MeasureTheory.Measure.restrict_apply (μ := ν) (s := U) (t := t) ht]
      exact hU_left (t ∩ U) (ht.inter hU_meas) (by intro x hx; exact hx.2)
    have hU_right_res : ν.restrict Uᶜ ≤ ν'.restrict Uᶜ := by
      rw [MeasureTheory.Measure.le_iff]
      intro t ht
      rw [MeasureTheory.Measure.restrict_apply (μ := ν) (s := Uᶜ) (t := t) ht,
        MeasureTheory.Measure.restrict_apply (μ := ν') (s := Uᶜ) (t := t) ht]
      exact hU_right (t ∩ Uᶜ) (ht.inter hU_meas.compl) (by intro x hx; exact hx.2)
    have hrestrict_real_univ : ∀ (κ : Measure X) (s : Set X),
        (κ.restrict s).real Set.univ = κ.real s := by
      intro κ s
      unfold MeasureTheory.Measure.real
      rw [MeasureTheory.Measure.restrict_apply (μ := κ) (s := s)
        (t := Set.univ) MeasurableSet.univ]
      simp
    have hk_int_fin : ∀ (κ : Measure X), IsFiniteMeasure κ → Integrable kfun κ := by
      intro κ hκ
      haveI : IsFiniteMeasure κ := hκ
      refine MeasureTheory.Integrable.of_bound (hdot_meas θ').aestronglyMeasurable C ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hk_bound x
    have hconst_int_fin : ∀ (c : ℝ) (κ : Measure X), IsFiniteMeasure κ →
        Integrable (fun _ : X => c) κ := by
      intro c κ hκ
      haveI : IsFiniteMeasure κ := hκ
      refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable |c| ?_
      filter_upwards with x
      simp [Real.norm_eq_abs]
    have hg_int : ∀ (κ : Measure X), IsFiniteMeasure κ →
        ∫ x : X, (kfun x + C) ∂κ =
          (∫ x : X, kfun x ∂κ) + κ.real Set.univ * C := by
      intro κ hκ
      haveI : IsFiniteMeasure κ := hκ
      rw [MeasureTheory.integral_add (hk_int_fin κ hκ) (hconst_int_fin C κ hκ)]
      rw [MeasureTheory.integral_const]
      simp [smul_eq_mul]
    have hsub_int : ∀ (κ : Measure X), IsFiniteMeasure κ →
        ∫ x : X, (C - kfun x) ∂κ =
          κ.real Set.univ * C - ∫ x : X, kfun x ∂κ := by
      intro κ hκ
      haveI : IsFiniteMeasure κ := hκ
      rw [MeasureTheory.integral_sub (hconst_int_fin C κ hκ) (hk_int_fin κ hκ)]
      rw [MeasureTheory.integral_const]
      simp [smul_eq_mul]
    have hdom_bound : ∀ (κ1 κ2 : Measure X),
        IsFiniteMeasure κ1 → IsFiniteMeasure κ2 → κ1 ≤ κ2 →
        |(∫ x : X, kfun x ∂κ1) - (∫ x : X, kfun x ∂κ2)| ≤
          C * (κ2.real Set.univ - κ1.real Set.univ) := by
      intro κ1 κ2 hκ1 hκ2 hle
      haveI : IsFiniteMeasure κ1 := hκ1
      haveI : IsFiniteMeasure κ2 := hκ2
      have hg_nonneg : ∀ᵐ x ∂κ2, 0 ≤ kfun x + C := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hlow : -C ≤ kfun x := (abs_le.mp (hk_bound x)).1
        linarith
      have hg_int_κ2 : Integrable (fun x : X => kfun x + C) κ2 :=
        (hk_int_fin κ2 hκ2).add (hconst_int_fin C κ2 hκ2)
      have hg_cmp := MeasureTheory.integral_mono_measure
        (μ := κ1) (ν := κ2) hle hg_nonneg hg_int_κ2
      have hg_cmp' : (∫ x : X, kfun x ∂κ1) + κ1.real Set.univ * C ≤
          (∫ x : X, kfun x ∂κ2) + κ2.real Set.univ * C := by
        simpa [hg_int κ1 hκ1, hg_int κ2 hκ2] using hg_cmp
      have hh_nonneg : ∀ᵐ x ∂κ2, 0 ≤ C - kfun x := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hhigh : kfun x ≤ C := (abs_le.mp (hk_bound x)).2
        linarith
      have hh_int_κ2 : Integrable (fun x : X => C - kfun x) κ2 :=
        (hconst_int_fin C κ2 hκ2).sub (hk_int_fin κ2 hκ2)
      have hh_cmp := MeasureTheory.integral_mono_measure
        (μ := κ1) (ν := κ2) hle hh_nonneg hh_int_κ2
      have hh_cmp' : κ1.real Set.univ * C - (∫ x : X, kfun x ∂κ1) ≤
          κ2.real Set.univ * C - (∫ x : X, kfun x ∂κ2) := by
        simpa [hsub_int κ1 hκ1, hsub_int κ2 hκ2] using hh_cmp
      rw [abs_le]
      constructor <;> linarith
    have hrestrict_left_bound := hdom_bound (ν'.restrict U) (ν.restrict U)
      (by infer_instance) (by infer_instance) hU_left_res
    have hrestrict_right_bound := hdom_bound (ν.restrict Uᶜ) (ν'.restrict Uᶜ)
      (by infer_instance) (by infer_instance) hU_right_res
    have hval_le_one : ∀ A : Set X, MeasurableSet A →
        |(ν A).toReal - (ν' A).toReal| ≤ 1 := by
      intro A hA
      have hν0 : 0 ≤ ν.real A := MeasureTheory.measureReal_nonneg
      have hν1 : ν.real A ≤ 1 := by
        have h := MeasureTheory.measureReal_mono (μ := ν) (s₁ := A)
          (s₂ := Set.univ) (Set.subset_univ A)
        simpa [MeasureTheory.probReal_univ] using h
      have hν'0 : 0 ≤ ν'.real A := MeasureTheory.measureReal_nonneg
      have hν'1 : ν'.real A ≤ 1 := by
        have h := MeasureTheory.measureReal_mono (μ := ν') (s₁ := A)
          (s₂ := Set.univ) (Set.subset_univ A)
        simpa [MeasureTheory.probReal_univ] using h
      change |ν.real A - ν'.real A| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    have hD_bdd : BddAbove { r : ℝ |
        ∃ A : Set X, MeasurableSet A ∧
          r = |(ν A).toReal - (ν' A).toReal| } := by
      refine ⟨1, ?_⟩
      rintro r ⟨A, hA, rfl⟩
      exact hval_le_one A hA
    have hU_enn_le : ν' U ≤ ν U :=
      hU_left U hU_meas (by intro x hx; exact hx)
    have hνU_ne_top : ν U ≠ ⊤ := by
      have hmono : ν U ≤ ν (Set.univ : Set X) := measure_mono (Set.subset_univ U)
      have hle : ν U ≤ (1 : ENNReal) := by simpa using hmono
      exact ne_of_lt (lt_of_le_of_lt hle (by simp))
    have hU_real_le : (ν' U).toReal ≤ (ν U).toReal :=
      ENNReal.toReal_mono hνU_ne_top hU_enn_le
    have hδ_nonneg : 0 ≤ (ν U).toReal - (ν' U).toReal := by linarith
    have hδ_le_D : (ν U).toReal - (ν' U).toReal ≤ D := by
      have hmem : |(ν U).toReal - (ν' U).toReal| ∈ { r : ℝ |
          ∃ A : Set X, MeasurableSet A ∧
            r = |(ν A).toReal - (ν' A).toReal| } :=
        ⟨U, hU_meas, rfl⟩
      have hle := le_csSup hD_bdd hmem
      rw [abs_of_nonneg hδ_nonneg] at hle
      exact hle
    have hleft_bound :
        |(∫ x : X, kfun x ∂(ν.restrict U)) -
          (∫ x : X, kfun x ∂(ν'.restrict U))| ≤
          C * ((ν U).toReal - (ν' U).toReal) := by
      rw [abs_sub_comm]
      simpa [hrestrict_real_univ] using hrestrict_left_bound
    have hcompl_nu : ν.real U + ν.real Uᶜ = 1 :=
      MeasureTheory.probReal_add_probReal_compl hU_meas
    have hcompl_nu' : ν'.real U + ν'.real Uᶜ = 1 :=
      MeasureTheory.probReal_add_probReal_compl hU_meas
    have hright_mass_eq : ν'.real Uᶜ - ν.real Uᶜ =
        ν.real U - ν'.real U := by linarith
    have hright_bound :
        |(∫ x : X, kfun x ∂(ν.restrict Uᶜ)) -
          (∫ x : X, kfun x ∂(ν'.restrict Uᶜ))| ≤
          C * ((ν U).toReal - (ν' U).toReal) := by
      have hbound' := hrestrict_right_bound
      rw [hrestrict_real_univ, hrestrict_real_univ, hright_mass_eq] at hbound'
      exact hbound'
    have hwhole_eq :
        (∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν') =
          ((∫ x : X, kfun x ∂(ν.restrict U)) -
            (∫ x : X, kfun x ∂(ν'.restrict U))) +
          ((∫ x : X, kfun x ∂(ν.restrict Uᶜ)) -
            (∫ x : X, kfun x ∂(ν'.restrict Uᶜ))) := by
      have hνsplit := MeasureTheory.integral_add_compl (μ := ν)
        (f := kfun) hU_meas hkν_int
      have hν'split := MeasureTheory.integral_add_compl (μ := ν')
        (f := kfun) hU_meas hkν'_int
      rw [← hνsplit, ← hν'split]
      ring
    rw [hwhole_eq]
    have hsum_abs :
        |((∫ x : X, kfun x ∂(ν.restrict U)) -
            (∫ x : X, kfun x ∂(ν'.restrict U))) +
          ((∫ x : X, kfun x ∂(ν.restrict Uᶜ)) -
            (∫ x : X, kfun x ∂(ν'.restrict Uᶜ)))| ≤
          C * ((ν U).toReal - (ν' U).toReal) +
            C * ((ν U).toReal - (ν' U).toReal) := by
      exact le_trans (abs_add_le _ _) (add_le_add hleft_bound hright_bound)
    calc
      |((∫ x : X, kfun x ∂(ν.restrict U)) -
          (∫ x : X, kfun x ∂(ν'.restrict U))) +
        ((∫ x : X, kfun x ∂(ν.restrict Uᶜ)) -
          (∫ x : X, kfun x ∂(ν'.restrict Uᶜ)))| ≤
        C * ((ν U).toReal - (ν' U).toReal) +
          C * ((ν U).toReal - (ν' U).toReal) := hsum_abs
      _ = 2 * C * ((ν U).toReal - (ν' U).toReal) := by ring
      _ ≤ 2 * C * D := mul_le_mul_of_nonneg_left hδ_le_D (by positivity)
  have hqdiff_eq :
      (∫ x : X, (a_s - eucDot ((pi.1 x).1) θ) ∂ν) -
        (∫ x : X, (a_s' - eucDot ((pi.1 x).1) θ') ∂ν') =
      (a_s - a_s') - (∫ x : X, hfun x ∂ν) -
        ((∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν')) := by
    rw [hq_int_eq, hq'_int_eq]
    ring
  have hmain_abs :
      |(∫ x : X, (a_s - eucDot ((pi.1 x).1) θ) ∂ν) -
        (∫ x : X, (a_s' - eucDot ((pi.1 x).1) θ') ∂ν')| ≤
      2 * R * eucNorm (s - s') + 2 * C * D := by
    rw [hqdiff_eq]
    have htri1 : |(a_s - a_s') - (∫ x : X, hfun x ∂ν) -
        ((∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν'))| ≤
        |(a_s - a_s') - (∫ x : X, hfun x ∂ν)| +
          |(∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν')| := by
      exact abs_sub _ _
    have htri2 : |(a_s - a_s') - (∫ x : X, hfun x ∂ν)| ≤
        |a_s - a_s'| + |∫ x : X, hfun x ∂ν| := abs_sub _ _
    have hsum : |a_s - a_s'| + |∫ x : X, hfun x ∂ν| +
        |(∫ x : X, kfun x ∂ν) - (∫ x : X, kfun x ∂ν')| ≤
        2 * R * eucNorm (s - s') + 2 * C * D := by
      linarith [hA_bound, hH_bound, hTV_bound]
    linarith
  have hstep_dist : 2 * R * eucNorm (s - s') ≤ 2 * R * delta0 := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hdist) (mul_nonneg (by norm_num) hR_nonneg)
  have hstep_D : 2 * C * D ≤ 2 * C * eta := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hDlt) (mul_nonneg (by norm_num) hC_nonneg)
  have h2Rdelta : 2 * R * delta0 ≤ rho / 2 := by
    have hfrac : R / (R + 1) ≤ 1 := by
      rw [div_le_one hR1_pos]
      linarith
    calc
      2 * R * delta0 = (rho / 2) * (R / (R + 1)) := by
        dsimp [delta0]
        field_simp [ne_of_gt hR1_pos]
        ring
      _ ≤ (rho / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by linarith)
      _ = rho / 2 := by ring
  have hC1_pos : 0 < C + 1 := by linarith
  have h2Ceta : 2 * C * eta ≤ rho / 2 := by
    have hfrac : C / (C + 1) ≤ 1 := by
      rw [div_le_one hC1_pos]
      linarith
    calc
      2 * C * eta = (rho / 2) * (C / (C + 1)) := by
        dsimp [eta, C]
        field_simp [ne_of_gt hC1_pos]
        ring
      _ ≤ (rho / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by linarith)
      _ = rho / 2 := by ring
  have hbound_final :
      |(∫ x : X, (a_s - eucDot ((pi.1 x).1) θ) ∂ν) -
        (∫ x : X, (a_s' - eucDot ((pi.1 x).1) θ') ∂ν')| ≤ rho := by
    exact le_trans hmain_abs (by linarith [hstep_dist, hstep_D, h2Rdelta, h2Ceta])
  simpa [X, ν, ν', θ, θ', a_s, a_s', hfun, kfun] using hbound_final
  /- @proof-region region.target-node.session.53ef2e45e8892505 end -/

end Statlib.Imported

