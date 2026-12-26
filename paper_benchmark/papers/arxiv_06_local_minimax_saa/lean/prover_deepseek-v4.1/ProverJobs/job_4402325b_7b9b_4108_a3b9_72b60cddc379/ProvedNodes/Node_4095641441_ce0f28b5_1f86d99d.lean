import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1099202781_28d0eeac_8acf5941
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2199592628_2cf2236f_05748449
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2277642910_4c3d08c1_9f7db6e3
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_266669689_1f54ef7e_79f8a692
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3523334333_f95d0dcf_0b823cb9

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
theorem uniform_sample_regret_limit_ce0f28b5 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (r : ℝ) (hr : 0 < r)
    (C_r : ℝ) (hC_r_nonneg : 0 ≤ C_r)
    (hC2 : ∃ U : Set (Vec d), IsOpen U ∧
      (∀ z : Vec d, eucNorm (z - mu) ≤ r → z ∈ U) ∧
      (∀ z : Vec d, z ∈ U →
        ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) z))
    (hHess_bound : ∀ z : Vec d, eucNorm (z - mu) ≤ r →
      ∀ v : Vec d, eucNorm ((hessian Omega z).mulVec v) ≤ C_r * eucNorm v)
    (lamUnder lamOver : ℝ)
    (hlam_pos : 0 < lamUnder)
    (hlam_le : lamUnder ≤ lamOver),
    ∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ =>
        sSup { y : ℝ | ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, ∃ t : Vec d,
          CovClass lamUnder lamOver Sigma ∧
            t ∈ localBall M ∧
            y = |(∫ z : Vec d,
                    (n : ℝ) * (supportFunction Omega (localMean n mu t) -
                      eucDot (wstar (localMean n mu (t + z)))
                        (localMean n mu t))
                  ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                      (0 : Vec d) Sigma)) -
                (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)| })
        atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.c787b70038f45374 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
    hwstar_argmax mu r hr C_r hC_r_nonneg hC2 hHess_bound lamUnder lamOver
    hlam_pos hlam_le M hM
  rcases hC2 with ⟨U0, hU0_open, hU0_ball, hU0_c2⟩
  have hmu_mem_U0 : mu ∈ U0 := by
    apply hU0_ball
    have hzero : eucNorm (mu - mu) = 0 := by simp [eucNorm, eucDot]
    rw [hzero]
    exact le_of_lt hr
  have hC2_mu : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu :=
    hU0_c2 mu hmu_mem_U0
  have hreg := support_hessian_regularity_f95d0dcf d Omega hOmega_compact
    hOmega_convex hOmega_zero wstar hwstar_argmax
  have hH_props := hreg.2.1 mu hC2_mu
  have hH_symm : (hessian Omega mu).transpose = hessian Omega mu := hH_props.1
  have hH_psd : (hessian Omega mu).PosSemidef := hH_props.2
  have hlamOver_pos : 0 < lamOver := lt_of_lt_of_le hlam_pos hlam_le
  have hSigma_psd_all : ∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
      CovClass lamUnder lamOver Sigma → Sigma.PosSemidef := by
    intro Sigma hSigma
    have hlam_mat : (lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one).smul hlam_pos.le
    have hsum := hSigma.2.1.add hlam_mat
    have hsub_add : Sigma - lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ) +
        lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ) = Sigma := by
      abel
    simpa [hsub_add] using hsum
  have hCovClass_base :
      CovClass lamUnder lamOver (lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j <;>
        simp [Matrix.transpose_apply, Matrix.one_apply, hij, eq_comm]
    · have hzero : lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ) -
          lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := sub_self _
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · have hsub : lamOver • (1 : Matrix (Fin d) (Fin d) ℝ) -
          lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ) =
          (lamOver - lamUnder) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [sub_smul]
      rw [hsub]
      exact (Matrix.PosSemidef.one).smul (sub_nonneg.mpr hlam_le)
  have heucDot_self_nonneg : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    simp only [eucDot, sq]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have heucNorm_sq : ∀ x : Vec d, eucNorm x ^ 2 = eucDot x x := by
    intro x
    exact Real.sq_sqrt (heucDot_self_nonneg x)
  have heucNorm_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := by
    intro x
    exact Real.sqrt_nonneg _
  have heucDot_comm : ∀ x y : Vec d, eucDot x y = eucDot y x := by
    intro x y
    exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))
  have heucNorm_sq_sum : ∀ x : Vec d, eucNorm x ^ 2 = ∑ i, x i ^ 2 := by
    intro x
    rw [heucNorm_sq]
    simp [eucDot, sq]
  have hcoord_le_eucNorm : ∀ (x : Vec d) (i : Fin d), |x i| ≤ eucNorm x := by
    intro x i
    have hsum : x i ^ 2 ≤ ∑ j, x j ^ 2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsqrt := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    simpa [eucNorm, eucDot, sq] using hsqrt
  have heucDot_abs_le : ∀ x y : Vec d,
      |eucDot x y| ≤ eucNorm x * eucNorm y := by
    intro x y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => x i) (fun i => y i)
    have hx := heucNorm_sq_sum x
    have hy := heucNorm_sq_sum y
    have hsq : (eucDot x y) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
      rw [mul_pow, hx, hy]
      simpa [eucDot] using hcs
    exact abs_le_of_sq_le_sq hsq
      (mul_nonneg (heucNorm_nonneg x) (heucNorm_nonneg y))
  have heucDot_add_left : ∀ x y z : Vec d,
      eucDot (x + y) z = eucDot x z + eucDot y z := by
    intro x y z
    simp [eucDot, add_mul, Finset.sum_add_distrib]
  have heucDot_add_right : ∀ x y z : Vec d,
      eucDot x (y + z) = eucDot x y + eucDot x z := by
    intro x y z
    simp [eucDot, mul_add, Finset.sum_add_distrib]
  have heucNorm_triangle : ∀ x y : Vec d,
      eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
    intro x y
    have hlin : eucDot (x + y) (x + y) =
        eucDot x x + eucDot x y + eucDot y x + eucDot y y := by
      calc
        eucDot (x + y) (x + y)
            = eucDot x (x + y) + eucDot y (x + y) :=
              heucDot_add_left x y (x + y)
        _ = eucDot x x + eucDot x y + eucDot y x + eucDot y y := by
              rw [heucDot_add_right, heucDot_add_right]
              ring
    have hself : eucNorm (x + y) ^ 2 =
        eucNorm x ^ 2 + 2 * eucDot x y + eucNorm y ^ 2 := by
      rw [heucNorm_sq, heucNorm_sq, heucNorm_sq, hlin, heucDot_comm y x]
      ring
    have hxy_le : eucDot x y ≤ eucNorm x * eucNorm y :=
      le_trans (le_abs_self _) (heucDot_abs_le x y)
    have hsq : eucNorm (x + y) ^ 2 ≤ (eucNorm x + eucNorm y) ^ 2 := by
      rw [hself]
      nlinarith
    have hle := abs_le_of_sq_le_sq hsq
      (add_nonneg (heucNorm_nonneg x) (heucNorm_nonneg y))
    simpa [abs_of_nonneg (heucNorm_nonneg (x + y))] using hle
  have heucNorm_smul : ∀ (c : ℝ) (x : Vec d),
      eucNorm (c • x) = |c| * eucNorm x := by
    intro c x
    have hdot : eucDot (c • x) (c • x) = c ^ 2 * eucDot x x := by
      simp [eucDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      ring_nf
    calc
      eucNorm (c • x) = Real.sqrt (c ^ 2 * eucDot x x) := by
        simp [eucNorm, hdot]
      _ = Real.sqrt (c ^ 2) * Real.sqrt (eucDot x x) := by
        rw [Real.sqrt_mul (sq_nonneg c)]
      _ = |c| * eucNorm x := by
        rw [Real.sqrt_sq_eq_abs]
        rfl
  have hcont_eucNorm : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm eucDot
    continuity
  rcases (hOmega_compact.image hcont_eucNorm).bddAbove with ⟨R0, hR0⟩
  let RΩ : ℝ := max R0 0
  have hRΩ_nonneg : 0 ≤ RΩ := le_max_right _ _
  have hΩ_bound : ∀ w ∈ Omega, eucNorm w ≤ RΩ := by
    intro w hw
    have hmem : eucNorm w ∈ (fun x : Vec d => eucNorm x) '' Omega := ⟨w, hw, rfl⟩
    exact le_trans (hR0 hmem) (le_max_left _ _)
  haveI : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  have hsupport_eq_wstar : ∀ z : Vec d,
      supportFunction Omega z = eucDot (wstar z) z := by
    intro z
    unfold supportFunction
    apply le_antisymm
    · exact ciSup_le (fun w : Omega => (hwstar_argmax z).2 w.1 w.2)
    · have hbdd : BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
        refine ⟨eucDot (wstar z) z, ?_⟩
        rintro y ⟨w, rfl⟩
        exact (hwstar_argmax z).2 w.1 w.2
      exact le_ciSup hbdd ⟨wstar z, (hwstar_argmax z).1⟩
  have hsupport_abs_le : ∀ z : Vec d,
      |supportFunction Omega z| ≤ RΩ * eucNorm z := by
    intro z
    rw [hsupport_eq_wstar]
    refine le_trans (heucDot_abs_le (wstar z) z) ?_
    exact mul_le_mul_of_nonneg_right
      (hΩ_bound (wstar z) (hwstar_argmax z).1) (heucNorm_nonneg z)
  have hwstar_dot_abs_le : ∀ x y : Vec d,
      |eucDot (wstar x) y| ≤ RΩ * eucNorm y := by
    intro x y
    refine le_trans (heucDot_abs_le (wstar x) y) ?_
    exact mul_le_mul_of_nonneg_right
      (hΩ_bound (wstar x) (hwstar_argmax x).1) (heucNorm_nonneg y)
  have hnorm_le_eucNorm : ∀ x : Vec d, ‖x‖ ≤ eucNorm x := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (heucNorm_nonneg x)]
    intro i
    simpa [Real.norm_eq_abs] using hcoord_le_eucNorm x i
  have hC1_fderiv :
      ContDiffAt ℝ (1 : WithTop ℕ∞)
        (fderiv ℝ (supportFunction Omega)) mu := by
    exact hC2_mu.fderiv_right (by norm_num)
  have hC0_second :
      ContinuousAt
        (fderiv ℝ (fderiv ℝ (supportFunction Omega))) mu := by
    exact hC1_fderiv.continuousAt_fderiv (by norm_num)
  have hHentry_cont : ∀ i j : Fin d,
      ContinuousAt (fun v : Vec d => hessian Omega v i j) mu := by
    intro i j
    have hi : ContinuousAt
        (fun v : Vec d =>
          (fderiv ℝ (fderiv ℝ (supportFunction Omega)) v)
            (standardBasis i)) mu := by
      exact hC0_second.clm_apply continuousAt_const
    have hij : ContinuousAt
        (fun v : Vec d =>
          ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) v)
            (standardBasis i)) (standardBasis j)) mu := by
      exact hi.clm_apply continuousAt_const
    simpa [hessian] using hij
  let hessMatFn : Vec d → (Fin d → Fin d → ℝ) :=
    fun v i j => hessian Omega v i j
  have hHmatFn_cont : ContinuousAt hessMatFn mu := by
    change ContinuousAt
      (fun v : Vec d => fun i : Fin d => fun j : Fin d => hessian Omega v i j) mu
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact hHentry_cont i j
  have hHentry_diff_eventually : ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : Vec d, ‖v - mu‖ < ρ →
        ∀ i j : Fin d,
          |hessian Omega v i j - hessian Omega mu i j| < η := by
    intro η hη
    rw [Metric.continuousAt_iff] at hHmatFn_cont
    rcases hHmatFn_cont η hη with ⟨ρ, hρ, hclose⟩
    refine ⟨ρ, hρ, ?_⟩
    intro v hv i j
    have hdist : ‖hessMatFn v - hessMatFn mu‖ < η := by
      simpa [dist_eq_norm] using hclose hv
    have h1 : ‖(hessMatFn v - hessMatFn mu) i‖ ≤
        ‖hessMatFn v - hessMatFn mu‖ :=
      norm_le_pi_norm (hessMatFn v - hessMatFn mu) i
    have h2 : |(hessMatFn v - hessMatFn mu) i j| ≤
        ‖(hessMatFn v - hessMatFn mu) i‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm ((hessMatFn v - hessMatFn mu) i) j
    have h3 : hessian Omega v i j - hessian Omega mu i j =
        (hessMatFn v - hessMatFn mu) i j := by
      simp [hessMatFn]
    rw [h3]
    exact lt_of_le_of_lt (le_trans h2 h1) hdist
  have hquad_diff_le : ∀ (v z : Vec d) (δ : ℝ), 0 ≤ δ →
      (∀ i j : Fin d,
        |hessian Omega v i j - hessian Omega mu i j| ≤ δ) →
      |eucDot z ((hessian Omega v).mulVec z) -
          eucDot z ((hessian Omega mu).mulVec z)|
        ≤ (d : ℝ) ^ 2 * δ * eucNorm z ^ 2 := by
    intro v z δ hδ0 hδ
    have hdiff : eucDot z ((hessian Omega v).mulVec z) -
          eucDot z ((hessian Omega mu).mulVec z) =
        ∑ i : Fin d, ∑ j : Fin d,
          z i * ((hessian Omega v i j - hessian Omega mu i j) * z j) := by
      simp only [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      |eucDot z ((hessian Omega v).mulVec z) -
          eucDot z ((hessian Omega mu).mulVec z)|
          = |∑ i : Fin d, ∑ j : Fin d,
              z i * ((hessian Omega v i j - hessian Omega mu i j) * z j)| := by
            rw [hdiff]
      _ ≤ ∑ i : Fin d, |∑ j : Fin d,
              z i * ((hessian Omega v i j - hessian Omega mu i j) * z j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              |z i * ((hessian Omega v i j - hessian Omega mu i j) * z j)| := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, δ * eucNorm z ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul, abs_mul]
            have hi := hcoord_le_eucNorm z i
            have hj := hcoord_le_eucNorm z j
            have hδij := hδ i j
            have hn := heucNorm_nonneg z
            have h1 : |z i| * |hessian Omega v i j - hessian Omega mu i j| ≤
                eucNorm z * δ :=
              mul_le_mul hi hδij (abs_nonneg _) hn
            have h2 : (|z i| * |hessian Omega v i j - hessian Omega mu i j|) *
                  |z j| ≤ (eucNorm z * δ) * eucNorm z :=
              mul_le_mul h1 hj (abs_nonneg _) (mul_nonneg hn hδ0)
            calc
              |z i| * (|hessian Omega v i j - hessian Omega mu i j| * |z j|)
                  = (|z i| * |hessian Omega v i j - hessian Omega mu i j|) *
                      |z j| := by ring
              _ ≤ (eucNorm z * δ) * eucNorm z := h2
              _ = δ * eucNorm z ^ 2 := by ring
      _ = (d : ℝ) ^ 2 * δ * eucNorm z ^ 2 := by
            simp
            ring
  have hHentry_cont_at_U0 : ∀ v ∈ U0, ∀ i j : Fin d,
      ContinuousAt (fun w : Vec d => hessian Omega w i j) v := by
    intro v hv i j
    have hv2 := hU0_c2 v hv
    have hv1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
        (fderiv ℝ (supportFunction Omega)) v := hv2.fderiv_right (by norm_num)
    have hv0 : ContinuousAt
        (fderiv ℝ (fderiv ℝ (supportFunction Omega))) v :=
      hv1.continuousAt_fderiv (by norm_num)
    have hi : ContinuousAt
        (fun w : Vec d =>
          (fderiv ℝ (fderiv ℝ (supportFunction Omega)) w)
            (standardBasis i)) v := by
      exact hv0.clm_apply continuousAt_const
    have hij : ContinuousAt
        (fun w : Vec d =>
          ((fderiv ℝ (fderiv ℝ (supportFunction Omega)) w)
            (standardBasis i)) (standardBasis j)) v := by
      exact hi.clm_apply continuousAt_const
    simpa [hessian] using hij
  have hHmatFn_cont_at_U0 : ∀ v ∈ U0,
      ContinuousAt
        (fun w : Vec d => fun i : Fin d => fun j : Fin d =>
          hessian Omega w i j) v := by
    intro v hv
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact hHentry_cont_at_U0 v hv i j
  have hqseg_contOn : ∀ (n : ℕ) (t z : Vec d),
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        localMean n mu (t + (1 - s) • z) ∈ U0) →
      ContinuousOn
        (fun s : ℝ =>
          eucDot z
            ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z))
        (Set.uIcc 0 1) := by
    intro n t z hmem
    have hline : Continuous (fun s : ℝ => t + (1 - s) • z) := by
      exact continuous_const.add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hvcont : Continuous (fun s : ℝ =>
        localMean n mu (t + (1 - s) • z)) := by
      unfold localMean
      exact continuous_const.add (continuous_const.smul hline)
    have hPhi_cont : Continuous
        (fun M : Fin d → Fin d → ℝ =>
          ∑ i : Fin d, ∑ j : Fin d, z i * M i j * z j) := by
      continuity
    intro s hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    have hvU : localMean n mu (t + (1 - s) • z) ∈ U0 :=
      hmem s hs01.1 hs01.2
    have hmat_point : ContinuousAt
        (fun w : Vec d => fun i : Fin d => fun j : Fin d =>
          hessian Omega w i j)
        (localMean n mu (t + (1 - s) • z)) :=
      hHmatFn_cont_at_U0 (localMean n mu (t + (1 - s) • z)) hvU
    have hmatcont : ContinuousAt
        (fun r : ℝ => fun i : Fin d => fun j : Fin d =>
          hessian Omega (localMean n mu (t + (1 - r) • z)) i j) s :=
      hmat_point.comp
        (f := fun r : ℝ => localMean n mu (t + (1 - r) • z))
        (x := s) hvcont.continuousAt
    have hscalar : ContinuousAt
        (fun r : ℝ =>
          ∑ i : Fin d, ∑ j : Fin d,
            z i * hessian Omega (localMean n mu (t + (1 - r) • z)) i j * z j) s :=
      hPhi_cont.continuousAt.comp
        (f := fun r : ℝ => fun i : Fin d => fun j : Fin d =>
          hessian Omega (localMean n mu (t + (1 - r) • z)) i j)
        (x := s) hmatcont
    have hEq : (fun r : ℝ =>
          ∑ i : Fin d, ∑ j : Fin d,
            z i * hessian Omega (localMean n mu (t + (1 - r) • z)) i j * z j) =
        (fun r : ℝ =>
          eucDot z
            ((hessian Omega (localMean n mu (t + (1 - r) • z))).mulVec z)) := by
      funext r
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [← hEq]
    exact hscalar.continuousWithinAt
  have hquad_hess_abs_le : ∀ (v z : Vec d),
      eucNorm (v - mu) ≤ r →
      |eucDot z ((hessian Omega v).mulVec z)| ≤ C_r * eucNorm z ^ 2 := by
    intro v z hv
    refine le_trans (heucDot_abs_le z ((hessian Omega v).mulVec z)) ?_
    have hb := hHess_bound v hv z
    calc
      eucNorm z * eucNorm ((hessian Omega v).mulVec z)
          ≤ eucNorm z * (C_r * eucNorm z) :=
            mul_le_mul_of_nonneg_left hb (heucNorm_nonneg z)
      _ = C_r * eucNorm z ^ 2 := by ring
  have hIntWeight : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s : ℝ => s) volume (0 : ℝ) 1 :=
      continuous_id.intervalIntegrable _ _
    have hsub := intervalIntegral.integral_sub h1 h2
    rw [hsub, integral_one, integral_id]
    norm_num
  have hTaylor_abs_le : ∀ (n : ℕ) (hn : 1 ≤ n) (t z : Vec d),
      t ∈ localBall M →
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r) →
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t))|
        ≤ C_r * eucNorm z ^ 2 := by
    intro n hn t z ht hseg_ball
    have hsegU0 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (1 - s) • localMean n mu (t + z) + s • localMean n mu t ∈ U0 := by
      intro s hs0 hs1
      have hconv : (1 - s) • localMean n mu (t + z) +
            s • localMean n mu t =
          localMean n mu (t + (1 - s) • z) := by
        ext i
        simp [localMean]
        ring
      rw [hconv]
      exact hU0_ball _ (hseg_ball s hs0 hs1)
    have hC2seg : ∃ U : Set (Vec d), IsOpen U ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          (1 - s) • localMean n mu (t + z) +
            s • localMean n mu t ∈ U) ∧
        (∀ v : Vec d, v ∈ U →
          ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) v) :=
      ⟨U0, hU0_open, hsegU0, hU0_c2⟩
    have hTaylor := sample_integral_taylor_28d0eeac d Omega hOmega_compact
      hOmega_convex hOmega_zero wstar hwstar_argmax mu n hn M hM r hr t ht z hC2seg
    rw [hTaylor, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ => C_r * eucNorm z ^ 2) (a := (0 : ℝ)) (b := 1)
      (by norm_num)
      (by
        filter_upwards with s hs
        have hs0 : 0 ≤ s := le_of_lt hs.1
        have hs1 : s ≤ 1 := hs.2
        have hvs : eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r :=
          hseg_ball s hs0 hs1
        have hq := hquad_hess_abs_le _ z hvs
        have hweight : |1 - s| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        rw [Real.norm_eq_abs, abs_mul]
        have hmul := mul_le_mul hweight hq (abs_nonneg _)
          (show (0 : ℝ) ≤ 1 by norm_num)
        simpa using hmul)
      (show IntervalIntegrable (fun _ : ℝ => C_r * eucNorm z ^ 2) volume (0 : ℝ) 1 from
        continuous_const.intervalIntegrable _ _)
    simpa [intervalIntegral.integral_const] using hbound
  have hTaylor_shift_le : ∀ (n : ℕ) (hn : 1 ≤ n) (t z : Vec d) (η : ℝ),
      t ∈ localBall M → 0 ≤ η →
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r) →
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i j : Fin d,
        |hessian Omega (localMean n mu (t + (1 - s) • z)) i j -
          hessian Omega mu i j| ≤ η) →
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * eucNorm z ^ 2 := by
    intro n hn t z η ht hη0 hseg_ball hentry
    have hmemU : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        localMean n mu (t + (1 - s) • z) ∈ U0 := by
      intro s hs0 hs1
      exact hU0_ball _ (hseg_ball s hs0 hs1)
    have hsegConv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (1 - s) • localMean n mu (t + z) + s • localMean n mu t ∈ U0 := by
      intro s hs0 hs1
      have hconv : (1 - s) • localMean n mu (t + z) +
            s • localMean n mu t =
          localMean n mu (t + (1 - s) • z) := by
        ext i
        simp [localMean]
        ring
      rw [hconv]
      exact hmemU s hs0 hs1
    have hC2seg : ∃ U : Set (Vec d), IsOpen U ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          (1 - s) • localMean n mu (t + z) +
            s • localMean n mu t ∈ U) ∧
        (∀ v : Vec d, v ∈ U →
          ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) v) :=
      ⟨U0, hU0_open, hsegConv, hU0_c2⟩
    have hTaylor := sample_integral_taylor_28d0eeac d Omega hOmega_compact
      hOmega_convex hOmega_zero wstar hwstar_argmax mu n hn M hM r hr t ht z hC2seg
    let qfun : ℝ → ℝ := fun s =>
      eucDot z
        ((hessian Omega (localMean n mu (t + (1 - s) • z))).mulVec z)
    let qH : ℝ := eucDot z ((hessian Omega mu).mulVec z)
    have hq_contOn : ContinuousOn qfun (Set.uIcc 0 1) :=
      hqseg_contOn n t z hmemU
    have hq_int : IntervalIntegrable qfun volume (0 : ℝ) 1 :=
      hq_contOn.intervalIntegrable
    have hw_cont : Continuous (fun s : ℝ => 1 - s) := by continuity
    have hf_contOn : ContinuousOn (fun s : ℝ => (1 - s) * qfun s) (Set.uIcc 0 1) :=
      hw_cont.continuousOn.mul hq_contOn
    have hf_int : IntervalIntegrable (fun s : ℝ => (1 - s) * qfun s)
        volume (0 : ℝ) 1 := hf_contOn.intervalIntegrable
    have hqH_cont : Continuous (fun s : ℝ => (1 - s) * qH) := by
      exact (continuous_const.sub continuous_id).mul continuous_const
    have hqH_int : IntervalIntegrable (fun s : ℝ => (1 - s) * qH)
        volume (0 : ℝ) 1 := hqH_cont.intervalIntegrable _ _
    have hqH_integral : ∫ s in (0 : ℝ)..1, (1 - s) * qH = (1 / 2 : ℝ) * qH := by
      rw [intervalIntegral.integral_mul_const qH (fun s : ℝ => 1 - s), hIntWeight]
    have hEq : (n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z))) (localMean n mu t)) -
        (1 / 2 : ℝ) * qH =
        ∫ s in (0 : ℝ)..1, ((1 - s) * qfun s - (1 - s) * qH) := by
      calc
        (n : ℝ) * (supportFunction Omega (localMean n mu t) -
              eucDot (wstar (localMean n mu (t + z))) (localMean n mu t)) -
            (1 / 2 : ℝ) * qH
            = (∫ s in (0 : ℝ)..1, (1 - s) * qfun s) -
                (1 / 2 : ℝ) * qH := by rw [hTaylor]
        _ = (∫ s in (0 : ℝ)..1, (1 - s) * qfun s) -
              (∫ s in (0 : ℝ)..1, (1 - s) * qH) := by rw [hqH_integral]
        _ = ∫ s in (0 : ℝ)..1, ((1 - s) * qfun s - (1 - s) * qH) :=
              (intervalIntegral.integral_sub hf_int hqH_int).symm
    rw [hEq, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s : ℝ => (1 - s) * qfun s - (1 - s) * qH)
      (g := fun s : ℝ => (1 - s) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2))
      (a := (0 : ℝ)) (b := 1) (by norm_num)
      (by
        filter_upwards with s hs
        have hs0 : 0 ≤ s := le_of_lt hs.1
        have hs1 : s ≤ 1 := hs.2
        have hqdiff := hquad_diff_le _ z η hη0 (hentry s hs0 hs1)
        have hdiff_eq :
            (1 - s) * qfun s - (1 - s) * qH =
              (1 - s) * (qfun s - qH) := by ring
        change |(1 - s) * qfun s - (1 - s) * qH| ≤
          (1 - s) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2)
        rw [hdiff_eq, abs_mul]
        have hws : |1 - s| = 1 - s := abs_of_nonneg (by linarith)
        rw [hws]
        exact mul_le_mul_of_nonneg_left hqdiff (by linarith))
      (show IntervalIntegrable
          (fun s : ℝ => (1 - s) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2))
          volume (0 : ℝ) 1 from
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
    have hgInt :
        ∫ s in (0 : ℝ)..1, (1 - s) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2) =
          (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2) := by
      rw [intervalIntegral.integral_mul_const
        (((d : ℝ) ^ 2) * η * eucNorm z ^ 2) (fun s : ℝ => 1 - s), hIntWeight]
    calc
      ‖∫ s in (0 : ℝ)..1, ((1 - s) * qfun s - (1 - s) * qH)‖
          ≤ ∫ s in (0 : ℝ)..1, (1 - s) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2) :=
            hbound
      _ = (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * η * eucNorm z ^ 2) := hgInt
      _ = (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * eucNorm z ^ 2 := by ring
  have hlocalMean_sub_eq : ∀ (n : ℕ) (v : Vec d),
      localMean n mu v - mu = (Real.sqrt (n : ℝ))⁻¹ • v := by
    intro n v
    simp [localMean]
  have hsqrt_inv_nonneg : ∀ n : ℕ, 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    intro n
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hseg_ball_A : ∀ (n : ℕ) (L : ℝ) (t z : Vec d) (s : ℝ),
      t ∈ localBall M → eucNorm z ≤ L → 0 ≤ s → s ≤ 1 →
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) ≤ r →
      eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r := by
    intro n L t z s ht hz hs0 hs1 hcond
    let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have ha0 : 0 ≤ a := hsqrt_inv_nonneg n
    have hdiff : localMean n mu (t + (1 - s) • z) - mu =
        a • (t + (1 - s) • z) := hlocalMean_sub_eq n _
    rw [hdiff, heucNorm_smul, abs_of_nonneg ha0]
    have ht_le : eucNorm t ≤ M := ht
    have htri := heucNorm_triangle t ((1 - s) • z)
    have hsm := heucNorm_smul (1 - s) z
    have h1s0 : 0 ≤ 1 - s := by linarith
    have h1s1 : 1 - s ≤ 1 := by linarith
    have hnorm_sz : eucNorm ((1 - s) • z) = (1 - s) * eucNorm z := by
      rw [hsm, abs_of_nonneg h1s0]
    have hnorm_inner : eucNorm (t + (1 - s) • z) ≤ M + eucNorm z := by
      calc
        eucNorm (t + (1 - s) • z)
            ≤ eucNorm t + eucNorm ((1 - s) • z) := htri
        _ = eucNorm t + (1 - s) * eucNorm z := by rw [hnorm_sz]
        _ ≤ M + eucNorm z := by
              have hprod : (1 - s) * eucNorm z ≤ eucNorm z := by
                simpa using mul_le_mul_of_nonneg_right h1s1 (heucNorm_nonneg z)
              linarith
    have hstep1 : a * eucNorm (t + (1 - s) • z) ≤
        a * (M + eucNorm z) := mul_le_mul_of_nonneg_left hnorm_inner ha0
    have hstep2 : a * (M + eucNorm z) ≤ a * (M + L) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    exact le_trans (le_trans hstep1 hstep2) hcond
  have hseg_ball_B : ∀ (n : ℕ), 1 ≤ n → ∀ (t z : Vec d) (s : ℝ),
      t ∈ localBall M → 0 ≤ s → s ≤ 1 →
      eucNorm (t + z) ≤ r * Real.sqrt (n : ℝ) →
      (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 →
      eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r := by
    intro n hn t z s ht hs0 hs1 htz hMcond
    let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
    have ha0 : 0 ≤ a := hsqrt_inv_nonneg n
    have hdiff : localMean n mu (t + (1 - s) • z) - mu =
        a • (t + (1 - s) • z) := hlocalMean_sub_eq n _
    rw [hdiff, heucNorm_smul, abs_of_nonneg ha0]
    have hvec : t + (1 - s) • z = s • t + (1 - s) • (t + z) := by
      ext i
      simp
      ring
    have hnorm_inner : eucNorm (t + (1 - s) • z) ≤
        s * eucNorm t + (1 - s) * eucNorm (t + z) := by
      rw [hvec]
      refine le_trans (heucNorm_triangle (s • t) ((1 - s) • (t + z))) ?_
      rw [heucNorm_smul, heucNorm_smul, abs_of_nonneg hs0,
        abs_of_nonneg (by linarith)]
    have h1s0 : 0 ≤ 1 - s := by linarith
    have hta : a * eucNorm t ≤ r / 2 := by
      have h1 : a * eucNorm t ≤ a * M :=
        mul_le_mul_of_nonneg_left ht ha0
      exact le_trans h1 hMcond
    have htza : a * eucNorm (t + z) ≤ r := by
      have h1 : a * eucNorm (t + z) ≤ a * (r * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left htz ha0
      have hcancel : a * (r * Real.sqrt (n : ℝ)) = r := by
        have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := by
          have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
          exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))
        simp only [a]
        field_simp [hsqrt_ne]
      exact le_trans h1 (le_of_eq hcancel)
    have hstep : a * eucNorm (t + (1 - s) • z) ≤
        a * (s * eucNorm t + (1 - s) * eucNorm (t + z)) :=
      mul_le_mul_of_nonneg_left hnorm_inner ha0
    have hstep2 : a * (s * eucNorm t + (1 - s) * eucNorm (t + z)) =
        s * (a * eucNorm t) + (1 - s) * (a * eucNorm (t + z)) := by ring
    rw [hstep2] at hstep
    have hfin : s * (a * eucNorm t) + (1 - s) * (a * eucNorm (t + z)) ≤ r := by
      have hs' := mul_le_mul_of_nonneg_left hta hs0
      have hs2 := mul_le_mul_of_nonneg_left htza h1s0
      nlinarith
    exact le_trans hstep hfin
  have hC_norm_tail : ∀ (n : ℕ) (hn : 1 ≤ n) (t z : Vec d),
      t ∈ localBall M →
      (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 →
      r * Real.sqrt (n : ℝ) < eucNorm (t + z) →
      r * Real.sqrt (n : ℝ) / 2 < eucNorm z := by
    intro n hn t z ht hMcond hC
    have ht_le : eucNorm t ≤ M := ht
    have htri : eucNorm (t + z) ≤ M + eucNorm z := by
      calc
        eucNorm (t + z) ≤ eucNorm t + eucNorm z := heucNorm_triangle t z
        _ ≤ M + eucNorm z := by linarith
    have hnpos_real : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos_real
    have hM_le : M ≤ r * Real.sqrt (n : ℝ) / 2 := by
      have h := mul_le_mul_of_nonneg_right hMcond (le_of_lt hsqrt_pos)
      have hcancel : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) = 1 :=
        inv_mul_cancel₀ (ne_of_gt hsqrt_pos)
      have h' : ((Real.sqrt (n : ℝ))⁻¹ * M) * Real.sqrt (n : ℝ) ≤
          (r / 2) * Real.sqrt (n : ℝ) := h
      have hleft : ((Real.sqrt (n : ℝ))⁻¹ * M) * Real.sqrt (n : ℝ) = M := by
        calc
          ((Real.sqrt (n : ℝ))⁻¹ * M) * Real.sqrt (n : ℝ)
              = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * M := by ring
          _ = 1 * M := by rw [hcancel]
          _ = M := by ring
      rw [hleft] at h'
      linarith
    linarith
  have hcont_localMean_t : ∀ (n : ℕ) (t : Vec d),
      Continuous (fun z : Vec d => localMean n mu (t + z)) := by
    intro n t
    have hshift : Continuous (fun z : Vec d => t + z) :=
      continuous_const.add continuous_id
    have hsmul : Continuous
        (fun z : Vec d => (Real.sqrt (n : ℝ))⁻¹ • (t + z)) :=
      continuous_const.smul hshift
    simpa [localMean] using continuous_const.add hsmul
  have hcont_eucDot_left : ∀ c : Vec d,
      Continuous (fun w : Vec d => eucDot w c) := by
    intro c
    unfold eucDot
    continuity
  have hF_meas : ∀ (n : ℕ) (t : Vec d),
      Measurable (fun z : Vec d =>
        (n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t))) := by
    intro n t
    have hwmeas : Measurable
        (fun z : Vec d => wstar (localMean n mu (t + z))) :=
      hwstar_meas.comp (hcont_localMean_t n t).measurable
    have hdotmeas : Measurable
        (fun z : Vec d =>
          eucDot (wstar (localMean n mu (t + z))) (localMean n mu t)) :=
      (hcont_eucDot_left (localMean n mu t)).measurable.comp hwmeas
    exact measurable_const.mul (measurable_const.sub hdotmeas)
  let K0 : ℝ := 2 * RΩ * (eucNorm mu + M)
  have hK0_nonneg : 0 ≤ K0 := by
    dsimp [K0]
    exact mul_nonneg
      (mul_nonneg (by norm_num) hRΩ_nonneg)
      (add_nonneg (heucNorm_nonneg mu) hM.le)
  have hF_abs_bound : ∀ (n : ℕ) (hn : 1 ≤ n) (t : Vec d),
      t ∈ localBall M → ∀ z : Vec d,
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t))| ≤ (n : ℝ) * K0 := by
    intro n hn t ht z
    have hnpos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr hnpos
    have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      have := Real.sqrt_le_sqrt hnge1
      simpa using this
    have hainv_le1 : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ hsqrt_ge1
    have ht_le : eucNorm t ≤ M := ht
    have hmu_nt_bound : eucNorm (localMean n mu t) ≤ eucNorm mu + M := by
      calc
        eucNorm (localMean n mu t)
            = eucNorm (mu + (Real.sqrt (n : ℝ))⁻¹ • t) := rfl
        _ ≤ eucNorm mu + eucNorm ((Real.sqrt (n : ℝ))⁻¹ • t) :=
              heucNorm_triangle _ _
        _ = eucNorm mu +
              (Real.sqrt (n : ℝ))⁻¹ * eucNorm t := by
              rw [heucNorm_smul, abs_of_nonneg (hsqrt_inv_nonneg n)]
        _ ≤ eucNorm mu + (Real.sqrt (n : ℝ))⁻¹ * M := by
              have h := mul_le_mul_of_nonneg_left ht_le (hsqrt_inv_nonneg n)
              linarith
        _ ≤ eucNorm mu + M := by
              have h : (Real.sqrt (n : ℝ))⁻¹ * M ≤ 1 * M :=
                mul_le_mul_of_nonneg_right hainv_le1 hM.le
              linarith
    have hdiff_abs :
        |supportFunction Omega (localMean n mu t) -
            eucDot (wstar (localMean n mu (t + z)))
              (localMean n mu t)|
          ≤ |supportFunction Omega (localMean n mu t)| +
              |eucDot (wstar (localMean n mu (t + z)))
                (localMean n mu t)| := by
      have h := abs_add_le (supportFunction Omega (localMean n mu t))
        (-(eucDot (wstar (localMean n mu (t + z)))
          (localMean n mu t)))
      simpa [sub_eq_add_neg, abs_neg] using h
    have hsup := hsupport_abs_le (localMean n mu t)
    have hdot := hwstar_dot_abs_le (localMean n mu (t + z))
      (localMean n mu t)
    have hsum : |supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)|
        ≤ K0 := by
      calc
        |supportFunction Omega (localMean n mu t) -
            eucDot (wstar (localMean n mu (t + z)))
              (localMean n mu t)|
            ≤ |supportFunction Omega (localMean n mu t)| +
                |eucDot (wstar (localMean n mu (t + z)))
                  (localMean n mu t)| := hdiff_abs
        _ ≤ RΩ * eucNorm (localMean n mu t) +
              RΩ * eucNorm (localMean n mu t) := by linarith
        _ = 2 * RΩ * eucNorm (localMean n mu t) := by ring
        _ ≤ 2 * RΩ * (eucNorm mu + M) := by
              exact mul_le_mul_of_nonneg_left hmu_nt_bound (by positivity)
        _ = K0 := rfl
    rw [abs_mul, abs_of_nonneg (le_of_lt hnpos)]
    exact mul_le_mul_of_nonneg_left hsum (le_of_lt hnpos)
  have hQ_abs_le : ∀ z : Vec d,
      |eucDot z ((hessian Omega mu).mulVec z)| ≤ C_r * eucNorm z ^ 2 := by
    intro z
    apply hquad_hess_abs_le mu z
    have hzero : eucNorm (mu - mu) = 0 := by simp [eucNorm, eucDot]
    rw [hzero]
    exact le_of_lt hr
  have hErr_A_bound : ∀ (n : ℕ) (hn : 1 ≤ n) (L η ρ : ℝ)
      (t z : Vec d),
      0 ≤ L → 0 ≤ η → 0 < ρ →
      (∀ v : Vec d, ‖v - mu‖ < ρ → ∀ i j : Fin d,
        |hessian Omega v i j - hessian Omega mu i j| ≤ η) →
      t ∈ localBall M →
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) < ρ →
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) ≤ r →
      eucNorm z ≤ L →
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 := by
    intro n hn L η ρ t z hL0 hη0 hρ0 hρ ht hcondρ hcondr hz
    have hsegA : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r := by
      intro s hs0 hs1
      exact hseg_ball_A n L t z s ht hz hs0 hs1 hcondr
    have hρ_prop : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i j : Fin d,
        |hessian Omega (localMean n mu (t + (1 - s) • z)) i j -
          hessian Omega mu i j| ≤ η := by
      intro s hs0 hs1 i j
      let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
      have ha0 : 0 ≤ a := hsqrt_inv_nonneg n
      have hw_norm : eucNorm (t + (1 - s) • z) ≤ M + eucNorm z := by
        have ht_le : eucNorm t ≤ M := ht
        have hsm := heucNorm_smul (1 - s) z
        have h1s0 : 0 ≤ 1 - s := by linarith
        have h1s1 : 1 - s ≤ 1 := by linarith
        have htri := heucNorm_triangle t ((1 - s) • z)
        calc
          eucNorm (t + (1 - s) • z)
              ≤ eucNorm t + eucNorm ((1 - s) • z) := htri
          _ = eucNorm t + (1 - s) * eucNorm z := by
                rw [hsm, abs_of_nonneg h1s0]
          _ ≤ M + eucNorm z := by
                have hprod : (1 - s) * eucNorm z ≤ eucNorm z := by
                  simpa using mul_le_mul_of_nonneg_right h1s1 (heucNorm_nonneg z)
                linarith
      have hv_lt : ‖localMean n mu (t + (1 - s) • z) - mu‖ < ρ := by
        rw [hlocalMean_sub_eq]
        have hns : ‖a • (t + (1 - s) • z)‖ =
            a * ‖t + (1 - s) • z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
        rw [hns]
        calc
          a * ‖t + (1 - s) • z‖
              ≤ a * eucNorm (t + (1 - s) • z) :=
                mul_le_mul_of_nonneg_left (hnorm_le_eucNorm _) ha0
          _ ≤ a * (M + eucNorm z) :=
                mul_le_mul_of_nonneg_left hw_norm ha0
          _ ≤ a * (M + L) :=
                mul_le_mul_of_nonneg_left (by linarith) ha0
          _ < ρ := hcondρ
      exact hρ _ hv_lt i j
    have hshift := hTaylor_shift_le n hn t z η ht hη0 hsegA hρ_prop
    have hz_sq : eucNorm z ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (heucNorm_nonneg z) hz 2
    have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η := by
      positivity
    exact le_trans hshift (by
      exact mul_le_mul_of_nonneg_left hz_sq hcoef_nonneg)
  have hErr_B_bound : ∀ (n : ℕ) (hn : 1 ≤ n) (t z : Vec d),
      t ∈ localBall M →
      eucNorm (t + z) ≤ r * Real.sqrt (n : ℝ) →
      (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 →
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ 2 * C_r * eucNorm z ^ 2 := by
    intro n hn t z ht htz hMcond
    have hsegB : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        eucNorm (localMean n mu (t + (1 - s) • z) - mu) ≤ r := by
      intro s hs0 hs1
      exact hseg_ball_B n hn t z s ht hs0 hs1 htz hMcond
    have hFb := hTaylor_abs_le n hn t z ht hsegB
    have hQb := hQ_abs_le z
    have hQhalf : |(1 / 2 : ℝ) *
        eucDot z ((hessian Omega mu).mulVec z)| ≤
        (C_r / 2) * eucNorm z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h := mul_le_mul_of_nonneg_left hQb
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc
        (1 / 2 : ℝ) * |eucDot z ((hessian Omega mu).mulVec z)|
            ≤ (1 / 2 : ℝ) * (C_r * eucNorm z ^ 2) := h
        _ = (C_r / 2) * eucNorm z ^ 2 := by ring
    have htri : |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t))| +
          |(1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)| := by
      have h := abs_add_le
        ((n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)))
        (-( (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)))
      simpa [sub_eq_add_neg, abs_neg] using h
    calc
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
            eucDot (wstar (localMean n mu (t + z)))
              (localMean n mu t)) -
          (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
          ≤ |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
              eucDot (wstar (localMean n mu (t + z)))
                (localMean n mu t))| +
              |(1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)| := htri
      _ ≤ C_r * eucNorm z ^ 2 + (C_r / 2) * eucNorm z ^ 2 := by
            linarith
      _ = (3 / 2 : ℝ) * C_r * eucNorm z ^ 2 := by ring
      _ ≤ 2 * C_r * eucNorm z ^ 2 := by
            have hnonneg : 0 ≤ C_r * eucNorm z ^ 2 :=
              mul_nonneg hC_r_nonneg (sq_nonneg _)
            nlinarith
  have hErr_C_bound : ∀ (n : ℕ) (hn : 1 ≤ n) (t z : Vec d),
      t ∈ localBall M →
      (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 →
      r * Real.sqrt (n : ℝ) < eucNorm (t + z) →
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2 := by
    intro n hn t z ht hMcond hC
    let u : ℝ := r * Real.sqrt (n : ℝ) / 2
    have htail : u < eucNorm z := hC_norm_tail n hn t z ht hMcond hC
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hu_pos : 0 < u := by
      dsimp [u]
      exact div_pos (mul_pos hr hsqrt_pos) (by norm_num)
    have hnz_nonneg : 0 ≤ eucNorm z := heucNorm_nonneg z
    have hdiffpos : 0 < eucNorm z - u := sub_pos.mpr htail
    have hsumpos : 0 < eucNorm z + u := by linarith
    have hsquare : u ^ 2 < eucNorm z ^ 2 := by
      have hp := mul_pos hdiffpos hsumpos
      nlinarith
    have hu_sq_eq : u ^ 2 = r ^ 2 * (n : ℝ) / 4 := by
      dsimp [u]
      calc
        (r * Real.sqrt (n : ℝ) / 2) ^ 2 =
            (r * Real.sqrt (n : ℝ)) ^ 2 / 4 := by ring
        _ = r ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 / 4 := by ring
        _ = r ^ 2 * (n : ℝ) / 4 := by
              rw [Real.sq_sqrt (by positivity)]
    have htmp0 : r ^ 2 * (n : ℝ) < 4 * eucNorm z ^ 2 := by
      nlinarith
    have htmp : (n : ℝ) ≤ 4 * eucNorm z ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith
    have hnK : (n : ℝ) * K0 ≤ (4 * K0 / r ^ 2) * eucNorm z ^ 2 := by
      calc
        (n : ℝ) * K0 ≤ (4 * eucNorm z ^ 2 / r ^ 2) * K0 :=
            mul_le_mul_of_nonneg_right htmp hK0_nonneg
        _ = (4 * K0 / r ^ 2) * eucNorm z ^ 2 := by ring
    have hFb := hF_abs_bound n hn t ht z
    have hQb := hQ_abs_le z
    have hQhalf : |(1 / 2 : ℝ) *
        eucDot z ((hessian Omega mu).mulVec z)| ≤
        (C_r / 2) * eucNorm z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h := mul_le_mul_of_nonneg_left hQb
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc
        (1 / 2 : ℝ) * |eucDot z ((hessian Omega mu).mulVec z)|
            ≤ (1 / 2 : ℝ) * (C_r * eucNorm z ^ 2) := h
        _ = (C_r / 2) * eucNorm z ^ 2 := by ring
    have htri : |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)) -
        (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
        ≤ |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t))| +
          |(1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)| := by
      have h := abs_add_le
        ((n : ℝ) * (supportFunction Omega (localMean n mu t) -
          eucDot (wstar (localMean n mu (t + z)))
            (localMean n mu t)))
        (-((1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)))
      simpa [sub_eq_add_neg, abs_neg] using h
    calc
      |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
            eucDot (wstar (localMean n mu (t + z)))
              (localMean n mu t)) -
          (1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)|
          ≤ |(n : ℝ) * (supportFunction Omega (localMean n mu t) -
              eucDot (wstar (localMean n mu (t + z)))
                (localMean n mu t))| +
              |(1 / 2 : ℝ) * eucDot z ((hessian Omega mu).mulVec z)| := htri
      _ ≤ (n : ℝ) * K0 + (C_r / 2) * eucNorm z ^ 2 := by linarith
      _ ≤ (4 * K0 / r ^ 2) * eucNorm z ^ 2 +
            (C_r / 2) * eucNorm z ^ 2 := by linarith
      _ = (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2 := by ring
  have hIntegral_est : ∀ (n : ℕ) (hn : 1 ≤ n) (L η ρ : ℝ),
      0 ≤ L → 0 ≤ η → 0 < ρ →
      (∀ v : Vec d, ‖v - mu‖ < ρ → ∀ i j : Fin d,
        |hessian Omega v i j - hessian Omega mu i j| ≤ η) →
      ∀ (t : Vec d), t ∈ localBall M →
      (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 →
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) < ρ →
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) ≤ r →
      ∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
        CovClass lamUnder lamOver Sigma →
        |(∫ z : Vec d,
            (n : ℝ) * (supportFunction Omega (localMean n mu t) -
              eucDot (wstar (localMean n mu (t + z)))
                (localMean n mu t))
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) -
          (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)|
        ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 +
            2 * C_r *
              ∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma) +
            (C_r / 2 + 4 * K0 / r ^ 2) *
              ∫ z in {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z},
                eucNorm z ^ 2
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma) := by
    intro n hn L η ρ hL0 hη0 hρ0 hρprop t ht hMcond hcondρ hcondr Sigma hSigma
    let γ : Measure (Vec d) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma
    have hchild := gaussian_quadratic_mean_and_truncated_second_1f54ef7e
      d lamOver hlamOver_pos Sigma hSigma.1 (hSigma_psd_all Sigma hSigma) hSigma.2.2
    rcases hchild with ⟨hProb, hQuad, hTrunc, hStdLim⟩
    haveI : IsProbabilityMeasure γ := hProb
    let Qfun : Vec d → ℝ :=
      fun z => eucDot z ((hessian Omega mu).mulVec z)
    let Ffun : Vec d → ℝ :=
      fun z => (n : ℝ) * (supportFunction Omega (localMean n mu t) -
        eucDot (wstar (localMean n mu (t + z))) (localMean n mu t))
    let errfun : Vec d → ℝ :=
      fun z => Ffun z - (1 / 2 : ℝ) * Qfun z
    have hFint : Integrable Ffun γ := by
      exact Integrable.of_bound (μ := γ) (f := Ffun)
        (hF_meas n t).aestronglyMeasurable ((n : ℝ) * K0)
        (Filter.Eventually.of_forall fun z => by
          simpa [Ffun, Real.norm_eq_abs] using hF_abs_bound n hn t ht z)
    have hQint : Integrable Qfun γ := by
      simpa [Qfun] using (hQuad (hessian Omega mu)).1
    have hQhalf_int : Integrable (fun z : Vec d => (1 / 2 : ℝ) * Qfun z) γ :=
      hQint.const_mul (1 / 2)
    have hErr_int : Integrable errfun γ := hFint.sub hQhalf_int
    have hErrAbs_int : Integrable (fun z : Vec d => |errfun z|) γ :=
      hErr_int.abs
    have hNormSq_int : Integrable (fun z : Vec d => eucNorm z ^ 2) γ := by
      have h1 := (hQuad (1 : Matrix (Fin d) (Fin d) ℝ)).1
      have hfun : (fun z : Vec d =>
          eucDot z ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec z)) =
          (fun z : Vec d => eucNorm z ^ 2) := by
        funext z
        have h1mul : (1 : Matrix (Fin d) (Fin d) ℝ).mulVec z = z := by
          funext i
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        rw [h1mul, heucNorm_sq]
      rwa [hfun] at h1
    have hIntEq : (∫ z : Vec d, Ffun z ∂γ) -
          (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu) =
        ∫ z : Vec d, errfun z ∂γ := by
      calc
        (∫ z : Vec d, Ffun z ∂γ) -
            (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)
            = (∫ z : Vec d, Ffun z ∂γ) -
                (1 / 2 : ℝ) * (∫ z : Vec d, Qfun z ∂γ) := by
              rw [show (∫ z : Vec d, Qfun z ∂γ) =
                  Matrix.trace (Sigma * hessian Omega mu) by
                simpa [Qfun] using (hQuad (hessian Omega mu)).2]
        _ = (∫ z : Vec d, Ffun z ∂γ) -
              ∫ z : Vec d, (1 / 2 : ℝ) * Qfun z ∂γ := by
              have hcm := MeasureTheory.integral_const_mul (μ := γ)
                (1 / 2 : ℝ) Qfun
              exact congrArg
                (fun t : ℝ => (∫ z : Vec d, Ffun z ∂γ) - t) hcm.symm
        _ = ∫ z : Vec d, errfun z ∂γ := by
              exact (MeasureTheory.integral_sub hFint hQhalf_int).symm
    have hAbsInt : |∫ z : Vec d, Ffun z ∂γ -
          (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)|
        ≤ ∫ z : Vec d, |errfun z| ∂γ := by
      rw [hIntEq, ← Real.norm_eq_abs]
      have h := MeasureTheory.norm_integral_le_integral_norm (μ := γ) errfun
      simpa [Real.norm_eq_abs] using h
    let SA : Set (Vec d) := {z : Vec d | eucNorm z ≤ L}
    let SB : Set (Vec d) :=
      {z : Vec d | L < eucNorm z ∧
        eucNorm (t + z) ≤ r * Real.sqrt (n : ℝ)}
    let SC : Set (Vec d) :=
      {z : Vec d | L < eucNorm z ∧
        r * Real.sqrt (n : ℝ) < eucNorm (t + z)}
    let TailL : Set (Vec d) := {z : Vec d | L < eucNorm z}
    let TailN : Set (Vec d) :=
      {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z}
    have hcont_tz : Continuous (fun z : Vec d => eucNorm (t + z)) :=
      hcont_eucNorm.comp (continuous_const.add continuous_id)
    have hSA_meas : MeasurableSet SA := by
      dsimp [SA]
      exact hcont_eucNorm.measurable measurableSet_Iic
    have hSB_meas : MeasurableSet SB := by
      dsimp [SB]
      exact (hcont_eucNorm.measurable measurableSet_Ioi).inter
        (hcont_tz.measurable measurableSet_Iic)
    have hSC_meas : MeasurableSet SC := by
      dsimp [SC]
      exact (hcont_eucNorm.measurable measurableSet_Ioi).inter
        (hcont_tz.measurable measurableSet_Ioi)
    have hUnion : SB ∪ SC = SAᶜ := by
      ext z
      dsimp [SA, SB, SC]
      constructor
      · intro hz hzA
        rcases hz with ⟨hL, _⟩ | ⟨hL, _⟩
        · exact not_lt_of_ge hzA hL
        · exact not_lt_of_ge hzA hL
      · intro hzA
        have hL : L < eucNorm z := lt_of_not_ge hzA
        by_cases hb : eucNorm (t + z) ≤ r * Real.sqrt (n : ℝ)
        · exact Or.inl ⟨hL, hb⟩
        · exact Or.inr ⟨hL, lt_of_not_ge hb⟩
    have hDisj : Disjoint SB SC := by
      rw [Set.disjoint_left]
      intro z hzB hzC
      exact not_lt_of_ge hzB.2 hzC.2
    have hsplitA := MeasureTheory.integral_add_compl
      (f := fun z : Vec d => |errfun z|) (s := SA) hSA_meas hErrAbs_int
    have hsplitBC := MeasureTheory.setIntegral_union
      (f := fun z : Vec d => |errfun z|) (s := SB) (t := SC)
      hDisj hSC_meas hErrAbs_int.integrableOn hErrAbs_int.integrableOn
    have hTotalSplit : ∫ z : Vec d, |errfun z| ∂γ =
        (∫ z in SA, |errfun z| ∂γ) +
          (∫ z in SB, |errfun z| ∂γ) +
          (∫ z in SC, |errfun z| ∂γ) := by
      rw [← hsplitA]
      rw [show (∫ z in SAᶜ, |errfun z| ∂γ) =
          ∫ z in SB ∪ SC, |errfun z| ∂γ by rw [hUnion]]
      rw [hsplitBC]
      ring
    have hboundA_nonneg :
        0 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 := by
      have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg _
      positivity
    have hcoefC_nonneg :
        0 ≤ C_r / 2 + 4 * K0 / r ^ 2 := by
      have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr
      exact add_nonneg
        (div_nonneg hC_r_nonneg (by norm_num))
        (div_nonneg (mul_nonneg (by norm_num) hK0_nonneg) (le_of_lt hr2pos))
    have hSA_le : (∫ z in SA, |errfun z| ∂γ) ≤
        (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 := by
      have hconst_int : Integrable (fun _ : Vec d =>
          (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2) γ :=
        integrable_const _
      have hmono := MeasureTheory.setIntegral_mono_on
        (f := fun z : Vec d => |errfun z|)
        (g := fun _ : Vec d => (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2)
        (s := SA)
        hErrAbs_int.integrableOn hconst_int.integrableOn hSA_meas
        (by
          intro z hz
          dsimp [SA] at hz
          dsimp [errfun, Ffun, Qfun]
          exact hErr_A_bound n hn L η ρ t z hL0 hη0 hρ0 hρprop ht hcondρ hcondr hz)
      have hleConst : (∫ z in SA, (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 ∂γ)
          ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 := by
        have h := MeasureTheory.setIntegral_mono_set
          (μ := γ)
          (f := fun _ : Vec d => (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2)
          (s := SA) (t := Set.univ)
          hconst_int.integrableOn
          (Filter.Eventually.of_forall fun _ => hboundA_nonneg)
          (Filter.Eventually.of_forall fun _ _ => trivial)
        simpa using h
      exact le_trans hmono hleConst
    have hSB_le : (∫ z in SB, |errfun z| ∂γ) ≤
        2 * C_r * ∫ z in TailL, eucNorm z ^ 2 ∂γ := by
      have htwo_int : Integrable (fun z : Vec d =>
          (2 * C_r) * eucNorm z ^ 2) γ :=
        hNormSq_int.const_mul (2 * C_r)
      have hmono := MeasureTheory.setIntegral_mono_on
        (f := fun z : Vec d => |errfun z|)
        (g := fun z : Vec d => (2 * C_r) * eucNorm z ^ 2)
        (s := SB)
        hErrAbs_int.integrableOn htwo_int.integrableOn hSB_meas
        (by
          intro z hz
          dsimp [SB] at hz
          dsimp [errfun, Ffun, Qfun]
          exact hErr_B_bound n hn t z ht hz.2 hMcond)
      have hmonoSet := MeasureTheory.setIntegral_mono_set
        (μ := γ)
        (f := fun z : Vec d => (2 * C_r) * eucNorm z ^ 2)
        (s := SB) (t := TailL)
        htwo_int.integrableOn
        (Filter.Eventually.of_forall fun z =>
          mul_nonneg (mul_nonneg (by norm_num) hC_r_nonneg) (sq_nonneg _))
        (Filter.Eventually.of_forall fun z hz => by
          dsimp [SB, TailL] at hz ⊢
          exact hz.1)
      have hscale : (∫ z in TailL, (2 * C_r) * eucNorm z ^ 2 ∂γ) =
          (2 * C_r) * ∫ z in TailL, eucNorm z ^ 2 ∂γ := by
        rw [MeasureTheory.integral_const_mul]
      exact le_trans (le_trans hmono hmonoSet) (le_of_eq hscale)
    have hSC_le : (∫ z in SC, |errfun z| ∂γ) ≤
        (C_r / 2 + 4 * K0 / r ^ 2) *
          ∫ z in TailN, eucNorm z ^ 2 ∂γ := by
      have hcoef_int : Integrable (fun z : Vec d =>
          (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2) γ :=
        hNormSq_int.const_mul (C_r / 2 + 4 * K0 / r ^ 2)
      have hmono := MeasureTheory.setIntegral_mono_on
        (f := fun z : Vec d => |errfun z|)
        (g := fun z : Vec d =>
          (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2)
        (s := SC)
        hErrAbs_int.integrableOn hcoef_int.integrableOn hSC_meas
        (by
          intro z hz
          dsimp [SC] at hz
          dsimp [errfun, Ffun, Qfun]
          exact hErr_C_bound n hn t z ht hMcond hz.2)
      have hmonoSet := MeasureTheory.setIntegral_mono_set
        (μ := γ)
        (f := fun z : Vec d =>
          (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2)
        (s := SC) (t := TailN)
        hcoef_int.integrableOn
        (Filter.Eventually.of_forall fun z =>
          mul_nonneg hcoefC_nonneg (sq_nonneg _))
        (Filter.Eventually.of_forall fun z hz => by
          dsimp [TailN]
          exact hC_norm_tail n hn t z ht hMcond
            (by dsimp [SC] at hz; exact hz.2))
      have hscale : (∫ z in TailN,
            (C_r / 2 + 4 * K0 / r ^ 2) * eucNorm z ^ 2 ∂γ) =
          (C_r / 2 + 4 * K0 / r ^ 2) *
            ∫ z in TailN, eucNorm z ^ 2 ∂γ := by
        rw [MeasureTheory.integral_const_mul]
      exact le_trans (le_trans hmono hmonoSet) (le_of_eq hscale)
    have hIntegralBound :
        ∫ z : Vec d, |errfun z| ∂γ ≤
          (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 +
            2 * C_r *
              ∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2 ∂γ +
            (C_r / 2 + 4 * K0 / r ^ 2) *
              ∫ z in {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z},
                eucNorm z ^ 2 ∂γ := by
      rw [hTotalSplit]
      linarith [hSA_le, hSB_le, hSC_le]
    exact le_trans hAbsInt hIntegralBound
  let γI : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)
  let Tfun : ℝ → ℝ := fun a : ℝ =>
    ∫ g in {g : Vec d | a < eucNorm g}, eucNorm g ^ 2 ∂γI
  have hStdTruncLim : Tendsto Tfun atTop (𝓝 (0 : ℝ)) := by
    rcases gaussian_quadratic_mean_and_truncated_second_1f54ef7e
        d lamOver hlamOver_pos
        (lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)) hCovClass_base.1
        (hSigma_psd_all _ hCovClass_base) hCovClass_base.2.2 with
      ⟨_, _, _, hlim⟩
    simpa [Tfun, γI] using hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let DB : ℝ := 2 * C_r * lamOver
  have hDB_nonneg : 0 ≤ DB := by
    dsimp [DB]
    exact mul_nonneg (mul_nonneg (by norm_num) hC_r_nonneg)
      (le_of_lt hlamOver_pos)
  have hdenB_pos : 0 < 4 * (DB + 1) := by positivity
  let δB : ℝ := ε / (4 * (DB + 1))
  have hδB_pos : 0 < δB := div_pos hε hdenB_pos
  have hevB : ∀ᶠ a in atTop, (1 : ℝ) ≤ a ∧ Tfun a < δB := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hStdTruncLim.eventually (Iio_mem_nhds hδB_pos)] with a ha hT
    exact ⟨ha, hT⟩
  rcases Filter.eventually_atTop.mp hevB with ⟨aB, haB⟩
  have haB_ge1 : (1 : ℝ) ≤ aB := (haB aB le_rfl).1
  have haB_T : Tfun aB < δB := (haB aB le_rfl).2
  let L : ℝ := aB * Real.sqrt lamOver
  have hsqrt_lam_pos : 0 < Real.sqrt lamOver :=
    Real.sqrt_pos.mpr hlamOver_pos
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (by linarith) (le_of_lt hsqrt_lam_pos)
  have hL_div : L / Real.sqrt lamOver = aB := by
    dsimp [L]
    field_simp [ne_of_gt hsqrt_lam_pos]
  let Mcoef : ℝ := (1 / 2 : ℝ) * (d : ℝ) ^ 2 * L ^ 2
  have hMcoef_nonneg : 0 ≤ Mcoef := by
    dsimp [Mcoef]
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg _
    positivity
  have hMcoef_den_pos : 0 < Mcoef + 1 := by linarith
  let η : ℝ := ε / (4 * (Mcoef + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_nonneg : 0 ≤ η := le_of_lt hη_pos
  have hBoundA_le :
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 ≤ ε / 4 := by
    have hratio : Mcoef / (Mcoef + 1) ≤ 1 := by
      rw [div_le_iff₀ hMcoef_den_pos]
      linarith
    calc
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 = Mcoef * η := by
        dsimp [Mcoef]
        ring
      _ = (ε / 4) * (Mcoef / (Mcoef + 1)) := by
        dsimp [η]
        field_simp [ne_of_gt hMcoef_den_pos]
      _ ≤ (ε / 4) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by linarith)
      _ = ε / 4 := by ring
  rcases hHentry_diff_eventually η hη_pos with ⟨ρ0, hρ0_pos, hρ0⟩
  let ρ : ℝ := min ρ0 r
  have hρ_pos : 0 < ρ := lt_min hρ0_pos hr
  have hρ_le_rho0 : ρ ≤ ρ0 := min_le_left _ _
  have hρ_le_r : ρ ≤ r := min_le_right _ _
  have hρprop : ∀ v : Vec d, ‖v - mu‖ < ρ → ∀ i j : Fin d,
      |hessian Omega v i j - hessian Omega mu i j| ≤ η := by
    intro v hv i j
    exact le_of_lt (hρ0 v (lt_of_lt_of_le hv hρ_le_rho0) i j)
  let coeffC : ℝ := C_r / 2 + 4 * K0 / r ^ 2
  have hcoeffC_nonneg : 0 ≤ coeffC := by
    dsimp [coeffC]
    have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr
    exact add_nonneg
      (div_nonneg hC_r_nonneg (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) hK0_nonneg) (le_of_lt hr2pos))
  let DC : ℝ := lamOver * coeffC
  have hDC_nonneg : 0 ≤ DC := mul_nonneg (le_of_lt hlamOver_pos) hcoeffC_nonneg
  have hdenC_pos : 0 < 4 * (DC + 1) := by positivity
  let δC : ℝ := ε / (4 * (DC + 1))
  have hδC_pos : 0 < δC := div_pos hε hdenC_pos
  have hsqrt_n_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv_sqrt_tendsto : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    hsqrt_n_atTop.inv_tendsto_atTop
  have hmulM_tendsto : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ))⁻¹ * M) atTop (𝓝 (0 : ℝ)) := by
    simpa using hinv_sqrt_tendsto.mul_const M
  have hmulML_tendsto : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ))⁻¹ * (M + L)) atTop (𝓝 (0 : ℝ)) := by
    simpa using hinv_sqrt_tendsto.mul_const (M + L)
  let cN : ℝ := r / (2 * Real.sqrt lamOver)
  have hcN_pos : 0 < cN := by
    dsimp [cN]
    exact div_pos hr (mul_pos (by norm_num) hsqrt_lam_pos)
  have hthresh_tendsto : Tendsto (fun n : ℕ =>
      cN * Real.sqrt (n : ℝ)) atTop atTop :=
    hsqrt_n_atTop.const_mul_atTop hcN_pos
  have hC_tendsto : Tendsto (fun n : ℕ =>
      Tfun (cN * Real.sqrt (n : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    hStdTruncLim.comp hthresh_tendsto
  have hevM : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n : ℝ))⁻¹ * M < r / 2 :=
    hmulM_tendsto.eventually (Iio_mem_nhds (half_pos hr))
  have hevρ : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) < ρ :=
    hmulML_tendsto.eventually (Iio_mem_nhds hρ_pos)
  have hevC : ∀ᶠ n : ℕ in atTop,
      Tfun (cN * Real.sqrt (n : ℝ)) < δC :=
    hC_tendsto.eventually (Iio_mem_nhds hδC_pos)
  have hev_nat : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
    Filter.eventually_ge_atTop 1
  have hAll : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      (Real.sqrt (n : ℝ))⁻¹ * M < r / 2 ∧
      (Real.sqrt (n : ℝ))⁻¹ * (M + L) < ρ ∧
      Tfun (cN * Real.sqrt (n : ℝ)) < δC := by
    filter_upwards [hev_nat, hevM, hevρ, hevC] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Filter.eventually_atTop.mp hAll with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hnN
  rcases hN n hnN with ⟨hn, hMlt, hρlt, hTC⟩
  have hMcond : (Real.sqrt (n : ℝ))⁻¹ * M ≤ r / 2 := le_of_lt hMlt
  have hcondρ : (Real.sqrt (n : ℝ))⁻¹ * (M + L) < ρ := hρlt
  have hcondr : (Real.sqrt (n : ℝ))⁻¹ * (M + L) ≤ r :=
    le_trans (le_of_lt hρlt) hρ_le_r
  have hBterm_le : DB * Tfun aB ≤ ε / 4 := by
    have h1 : DB * Tfun aB ≤ DB * δB :=
      mul_le_mul_of_nonneg_left (le_of_lt haB_T) hDB_nonneg
    have hratio : DB / (DB + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < DB + 1)]
      linarith
    have h2 : DB * δB ≤ ε / 4 := by
      calc
        DB * δB = (ε / 4) * (DB / (DB + 1)) := by
          dsimp [δB]
          field_simp [ne_of_gt hdenB_pos]
        _ ≤ (ε / 4) * 1 :=
              mul_le_mul_of_nonneg_left hratio (by linarith)
        _ = ε / 4 := by ring
    exact le_trans h1 h2
  have hCterm_le : (coeffC * lamOver) * Tfun (cN * Real.sqrt (n : ℝ)) ≤ ε / 4 := by
    have hcomm : coeffC * lamOver = DC := by
      dsimp [DC]
      ring
    rw [hcomm]
    have h1 : DC * Tfun (cN * Real.sqrt (n : ℝ)) ≤ DC * δC :=
      mul_le_mul_of_nonneg_left (le_of_lt hTC) hDC_nonneg
    have hratio : DC / (DC + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < DC + 1)]
      linarith
    have h2 : DC * δC ≤ ε / 4 := by
      calc
        DC * δC = (ε / 4) * (DC / (DC + 1)) := by
          dsimp [δC]
          field_simp [ne_of_gt hdenC_pos]
        _ ≤ (ε / 4) * 1 :=
              mul_le_mul_of_nonneg_left hratio (by linarith)
        _ = ε / 4 := by ring
    exact le_trans h1 h2
  let Sn : Set ℝ :=
    { y : ℝ | ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, ∃ t : Vec d,
        CovClass lamUnder lamOver Sigma ∧
          t ∈ localBall M ∧
          y = |(∫ z : Vec d,
                  (n : ℝ) * (supportFunction Omega (localMean n mu t) -
                    eucDot (wstar (localMean n mu (t + z)))
                      (localMean n mu t))
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma)) -
              (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)| }
  change dist (sSup Sn) 0 < ε
  have hEach : ∀ y ∈ Sn, y ≤ 3 * ε / 4 := by
    intro y hy
    rcases hy with ⟨Sigma, t, hSigma, ht, hy_eq⟩
    rw [hy_eq]
    have hchildSig := gaussian_quadratic_mean_and_truncated_second_1f54ef7e
      d lamOver hlamOver_pos Sigma hSigma.1 (hSigma_psd_all Sigma hSigma) hSigma.2.2
    have hTruncSig := hchildSig.2.2.1
    have hhalf_nonneg : 0 ≤ r * Real.sqrt (n : ℝ) / 2 := by
      exact div_nonneg (mul_nonneg (le_of_lt hr) (Real.sqrt_nonneg _))
        (by norm_num)
    have hthresh_eq : (r * Real.sqrt (n : ℝ) / 2) / Real.sqrt lamOver =
        cN * Real.sqrt (n : ℝ) := by
      dsimp [cN]
      field_simp [ne_of_gt hsqrt_lam_pos]
    have hTL : (∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) ≤ lamOver * Tfun aB := by
      have h := hTruncSig L hL_nonneg
      have h' : (∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma)) ≤
          lamOver * Tfun (L / Real.sqrt lamOver) := by
        simpa [Tfun, γI] using h
      rwa [hL_div] at h'
    have hTN : (∫ z in {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z},
          eucNorm z ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) ≤
        lamOver * Tfun (cN * Real.sqrt (n : ℝ)) := by
      have h := hTruncSig (r * Real.sqrt (n : ℝ) / 2) hhalf_nonneg
      have h' : (∫ z in
            {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z}, eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma)) ≤
          lamOver * Tfun ((r * Real.sqrt (n : ℝ) / 2) / Real.sqrt lamOver) := by
        simpa [Tfun, γI] using h
      rwa [hthresh_eq] at h'
    have hmain := hIntegral_est n hn L η ρ hL_nonneg hη_nonneg hρ_pos
      hρprop t ht hMcond hcondρ hcondr Sigma hSigma
    have htermB : 2 * C_r *
          (∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma)) ≤
        (2 * C_r * lamOver) * Tfun aB := by
      calc
        2 * C_r * (∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma))
            ≤ 2 * C_r * (lamOver * Tfun aB) :=
              mul_le_mul_of_nonneg_left hTL
                (mul_nonneg (by norm_num) hC_r_nonneg)
        _ = (2 * C_r * lamOver) * Tfun aB := by ring
    have htermC : coeffC *
          (∫ z in {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z},
            eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma)) ≤
        (coeffC * lamOver) * Tfun (cN * Real.sqrt (n : ℝ)) := by
      calc
        coeffC * (∫ z in {z : Vec d | r * Real.sqrt (n : ℝ) / 2 < eucNorm z},
              eucNorm z ^ 2
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma))
            ≤ coeffC * (lamOver * Tfun (cN * Real.sqrt (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hTN hcoeffC_nonneg
        _ = (coeffC * lamOver) * Tfun (cN * Real.sqrt (n : ℝ)) := by ring
    have hsum_bound :
        |(∫ z : Vec d,
            (n : ℝ) * (supportFunction Omega (localMean n mu t) -
              eucDot (wstar (localMean n mu (t + z)))
                (localMean n mu t))
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) -
          (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)|
        ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 +
            (2 * C_r * lamOver) * Tfun aB +
            (coeffC * lamOver) * Tfun (cN * Real.sqrt (n : ℝ)) := by
      refine le_trans hmain ?_
      dsimp [coeffC] at htermC ⊢
      linarith [htermB, htermC]
    have hB_eq : (2 * C_r * lamOver) * Tfun aB = DB * Tfun aB := by rfl
    have hsum_le :
        (1 / 2 : ℝ) * (d : ℝ) ^ 2 * η * L ^ 2 +
            (2 * C_r * lamOver) * Tfun aB +
            (coeffC * lamOver) * Tfun (cN * Real.sqrt (n : ℝ)) ≤
          3 * ε / 4 := by
      rw [hB_eq]
      linarith [hBoundA_le, hBterm_le, hCterm_le]
    exact le_trans hsum_bound hsum_le
  let Sigma0 : Matrix (Fin d) (Fin d) ℝ :=
    lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)
  let t0 : Vec d := 0
  have ht0 : t0 ∈ localBall M := by
    dsimp [t0, localBall]
    have hzero : eucNorm (0 : Vec d) = 0 := by simp [eucNorm, eucDot]
    rw [hzero]
    exact le_of_lt hM
  let y0 : ℝ :=
    |(∫ z : Vec d,
        (n : ℝ) * (supportFunction Omega (localMean n mu t0) -
          eucDot (wstar (localMean n mu (t0 + z)))
            (localMean n mu t0))
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma0)) -
      (1 / 2 : ℝ) * Matrix.trace (Sigma0 * hessian Omega mu)|
  have hy0_mem : y0 ∈ Sn := ⟨Sigma0, t0, hCovClass_base, ht0, rfl⟩
  have hnonempty : Sn.Nonempty := ⟨y0, hy0_mem⟩
  have hBdd : BddAbove Sn := ⟨3 * ε / 4, fun y hy => hEach y hy⟩
  have hsup_le : sSup Sn ≤ 3 * ε / 4 := csSup_le hnonempty hEach
  have hsup_nonneg : 0 ≤ sSup Sn := by
    exact le_trans (abs_nonneg _) (le_csSup hBdd hy0_mem)
  have hsup_lt : sSup Sn < ε := lt_of_le_of_lt hsup_le (by linarith)
  rw [Real.dist_eq]
  simpa [abs_of_nonneg hsup_nonneg, sub_zero] using hsup_lt
  /- @proof-region region.target-node.session.c787b70038f45374 end -/

end Statlib.Imported

