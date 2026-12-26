import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1660874157_65b31d87_57a95a57
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3523334333_f95d0dcf_0b823cb9
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3650083715_879c4961_8f492f8c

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
theorem quadratic_risk_sandwich_db240054 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (n : ℕ) (hn : 1 ≤ n),
    |(n : ℝ) * R n M Sigma mu Omega -
        (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)| ≤
      (2 : ℝ) *
        sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
          y = |(n : ℝ) *
                (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                  supportFunction Omega mu -
                  eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
              (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } := by
  /- @proof-region region.target-node.session.87826ce317cfb1af begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax
    mu hf M hM Sigma hSigma_symm n hn
  have hH_symm : (hessian Omega mu).transpose = hessian Omega mu := by
    simpa using ((support_hessian_regularity_f95d0dcf d Omega hOmega_compact hOmega_convex
      hOmega_zero wstar hwstar_argmax).2.1 mu hf).1
  have hDual := local_minimax_duality_879c4961 d Omega hOmega_compact hOmega_convex
    hOmega_zero wstar hwstar_meas hwstar_argmax mu n hn M hM Sigma hSigma_symm
  have hRemTend := uniform_local_remainder_65b31d87 d Omega hOmega_compact hOmega_convex
    hOmega_zero wstar hwstar_argmax mu hf M hM
  let H : Matrix (Fin d) (Fin d) ℝ := hessian Omega mu
  let epsSet : Set ℝ := { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
    y = |(n : ℝ) *
          (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
        (1 / 2 : ℝ) * eucDot t (H.mulVec t)| }
  let eps : ℝ := sSup epsSet
  have hcoord_le : ∀ {x : Vec d} {r : ℝ}, 0 ≤ r → eucNorm x ≤ r →
      ∀ i : Fin d, |x i| ≤ r := by
    intro x r hr hxr i
    have hsingle : x i * x i ≤ ∑ j : Fin d, x j * x j := by
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j))
        (Finset.mem_univ i)
    have hsq : (x i) ^ 2 ≤ eucDot x x := by
      simpa [pow_two, eucDot] using hsingle
    calc
      |x i| = Real.sqrt ((x i) ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
      _ ≤ Real.sqrt (eucDot x x) := Real.sqrt_le_sqrt hsq
      _ = eucNorm x := rfl
      _ ≤ r := hxr
  have hΩ_coord : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Omega, ∀ i : Fin d, |w i| ≤ C := by
    have hImg : IsCompact ((fun w : Vec d => ‖w‖) '' Omega) :=
      hOmega_compact.image continuous_norm
    rcases hImg.bddAbove with ⟨C, hC⟩
    refine ⟨C, ?_, ?_⟩
    · exact hC ⟨(0 : Vec d), hOmega_zero, by simp⟩
    · intro w hw i
      have hnorm : ‖w‖ ≤ C := hC ⟨w, hw, rfl⟩
      have hcoordnorm : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
      simpa [Real.norm_eq_abs] using le_trans hcoordnorm hnorm
  rcases hΩ_coord with ⟨CΩ, hCΩ_nonneg, hCΩ⟩
  have hsupport_abs_le : ∀ (z : Vec d) {R : ℝ}, 0 ≤ R → (∀ i : Fin d, |z i| ≤ R) →
      |supportFunction Omega z| ≤ (d : ℝ) * CΩ * R := by
    intro z R hR hz
    haveI : Nonempty Omega := ⟨⟨(0 : Vec d), hOmega_zero⟩⟩
    have hterm_all : ∀ w : Omega, eucDot (w : Vec d) z ≤ (d : ℝ) * CΩ * R := by
      intro w
      have hterm : ∀ i : Fin d, w.1 i * z i ≤ CΩ * R := by
        intro i
        calc
          w.1 i * z i ≤ |w.1 i * z i| := le_abs_self _
          _ = |w.1 i| * |z i| := abs_mul _ _
          _ ≤ CΩ * R := mul_le_mul (hCΩ w.1 w.2 i) (hz i) (abs_nonneg _) hCΩ_nonneg
      calc
        eucDot (w : Vec d) z = ∑ i : Fin d, w.1 i * z i := rfl
        _ ≤ ∑ _i : Fin d, CΩ * R := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (d : ℝ) * CΩ * R := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    have hBdd : BddAbove (Set.range fun w : Omega => eucDot (w : Vec d) z) := by
      refine ⟨(d : ℝ) * CΩ * R, ?_⟩
      rintro y ⟨w, rfl⟩
      exact hterm_all w
    have hf_nonneg : 0 ≤ supportFunction Omega z := by
      have hle := le_ciSup (f := fun w : Omega => eucDot (w : Vec d) z) hBdd
        ⟨(0 : Vec d), hOmega_zero⟩
      simpa [supportFunction, eucDot] using hle
    have hf_le : supportFunction Omega z ≤ (d : ℝ) * CΩ * R := by
      exact ciSup_le hterm_all
    rw [abs_of_nonneg hf_nonneg]
    exact hf_le
  have heucDot_abs_le : ∀ (x y : Vec d) {R : ℝ}, 0 ≤ R →
      (∀ i : Fin d, |x i| ≤ CΩ) → (∀ i : Fin d, |y i| ≤ R) →
      |eucDot x y| ≤ (d : ℝ) * CΩ * R := by
    intro x y R hR hx hy
    calc
      |eucDot x y| = |∑ i : Fin d, x i * y i| := rfl
      _ ≤ ∑ i : Fin d, |x i * y i| :=
        Finset.abs_sum_le_sum_abs (fun i : Fin d => x i * y i) Finset.univ
      _ = ∑ i : Fin d, |x i| * |y i| := by
        simp only [abs_mul]
      _ ≤ ∑ _i : Fin d, CΩ * R := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hCΩ_nonneg
      _ = (d : ℝ) * CΩ * R := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hnR
  have hc_nonneg : 0 ≤ c := by
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc_le_one : c ≤ 1 := by
    exact inv_le_one_of_one_le₀ hsqrt_ge_one
  let CMu : ℝ := ∑ i : Fin d, |mu i|
  have hCMu_nonneg : 0 ≤ CMu := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hmu_coord : ∀ i : Fin d, |mu i| ≤ CMu := by
    intro i
    exact Finset.single_le_sum (fun j _ => abs_nonneg (mu j)) (Finset.mem_univ i)
  let Rz : ℝ := CMu + M
  have hRz_nonneg : 0 ≤ Rz := by linarith
  let CH : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hCH_nonneg : 0 ≤ CH := by
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => abs_nonneg (H i j)))
  let Cr : ℝ := (d : ℝ) * CΩ * (Rz + CMu + M)
  have hCr_nonneg : 0 ≤ Cr := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCΩ_nonneg) (by linarith)
  have hquad_bound : ∀ t : Vec d, eucNorm t ≤ M →
      |eucDot t (H.mulVec t)| ≤ CH * M ^ 2 := by
    intro t ht
    have htcoord : ∀ i : Fin d, |t i| ≤ M := hcoord_le hM.le ht
    have hrew : eucDot t (H.mulVec t) =
        ∑ i : Fin d, ∑ j : Fin d, t i * (H i j * t j) := by
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc
      |eucDot t (H.mulVec t)| = |∑ i : Fin d, ∑ j : Fin d, t i * (H i j * t j)| := by
        rw [hrew]
      _ ≤ ∑ i : Fin d, |∑ j : Fin d, t i * (H i j * t j)| :=
        Finset.abs_sum_le_sum_abs (fun i : Fin d => ∑ j : Fin d, t i * (H i j * t j))
          Finset.univ
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |t i * (H i j * t j)| := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact Finset.abs_sum_le_sum_abs (fun j : Fin d => t i * (H i j * t j)) Finset.univ
      _ = ∑ i : Fin d, ∑ j : Fin d, |H i j| * (|t i| * |t j|) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [abs_mul, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * (M * M) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro j _
        have hprod : |t i| * |t j| ≤ M * M :=
          mul_le_mul (htcoord i) (htcoord j) (abs_nonneg _) hM.le
        exact mul_le_mul_of_nonneg_left hprod (abs_nonneg (H i j))
      _ = CH * M ^ 2 := by
        simp [CH, Finset.sum_mul, sq]
  have hquad_cross_bound : ∀ x y : Vec d, (∀ i : Fin d, |x i| ≤ M) →
      (∀ i : Fin d, |y i| ≤ M) →
      |eucDot x (H.mulVec y)| ≤ CH * M ^ 2 := by
    intro x y hx hy
    have hrew : eucDot x (H.mulVec y) =
        ∑ i : Fin d, ∑ j : Fin d, x i * (H i j * y j) := by
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc
      |eucDot x (H.mulVec y)| = |∑ i : Fin d, ∑ j : Fin d, x i * (H i j * y j)| := by
        rw [hrew]
      _ ≤ ∑ i : Fin d, |∑ j : Fin d, x i * (H i j * y j)| :=
        Finset.abs_sum_le_sum_abs (fun i : Fin d => ∑ j : Fin d, x i * (H i j * y j))
          Finset.univ
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |x i * (H i j * y j)| := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact Finset.abs_sum_le_sum_abs (fun j : Fin d => x i * (H i j * y j)) Finset.univ
      _ = ∑ i : Fin d, ∑ j : Fin d, |H i j| * (|x i| * |y j|) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [abs_mul, mul_assoc, mul_comm]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * (M * M) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro j _
        have hprod : |x i| * |y j| ≤ M * M :=
          mul_le_mul (hx i) (hy j) (abs_nonneg _) hM.le
        exact mul_le_mul_of_nonneg_left hprod (abs_nonneg (H i j))
      _ = CH * M ^ 2 := by
        simp [CH, Finset.sum_mul, sq]
  have hr_bound : ∀ t : Vec d, eucNorm t ≤ M →
      |supportFunction Omega (mu + c • t) - supportFunction Omega mu -
          eucDot (wstar mu) (c • t)| ≤ Cr := by
    intro t ht
    have htcoord : ∀ i : Fin d, |t i| ≤ M := hcoord_le hM.le ht
    have hctcoord : ∀ i : Fin d, |(c • t) i| ≤ M := by
      intro i
      calc
        |(c • t) i| = |c * t i| := by simp [Pi.smul_apply, smul_eq_mul]
        _ = |c| * |t i| := abs_mul _ _
        _ ≤ 1 * M := by
          exact mul_le_mul (by simpa [abs_of_nonneg hc_nonneg] using hc_le_one)
            (htcoord i) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hzcoord : ∀ i : Fin d, |(mu + c • t) i| ≤ Rz := by
      intro i
      calc
        |(mu + c • t) i| = |mu i + (c • t) i| := by simp [Pi.add_apply]
        _ ≤ |mu i| + |(c • t) i| := abs_add_le _ _
        _ ≤ CMu + M := add_le_add (hmu_coord i) (hctcoord i)
        _ = Rz := rfl
    have hsupp_z := hsupport_abs_le (mu + c • t) hRz_nonneg hzcoord
    have hsupp_mu := hsupport_abs_le mu hCMu_nonneg hmu_coord
    have hwmem : wstar mu ∈ Omega := (hwstar_argmax mu).1
    have hdot := heucDot_abs_le (wstar mu) (c • t) hM.le
      (fun i => hCΩ (wstar mu) hwmem i) hctcoord
    calc
      |supportFunction Omega (mu + c • t) - supportFunction Omega mu -
          eucDot (wstar mu) (c • t)| ≤
          |supportFunction Omega (mu + c • t)| + |supportFunction Omega mu| +
            |eucDot (wstar mu) (c • t)| := by
        have h1 := abs_sub
          (supportFunction Omega (mu + c • t) - supportFunction Omega mu)
          (eucDot (wstar mu) (c • t))
        have h2 := abs_sub (supportFunction Omega (mu + c • t))
          (supportFunction Omega mu)
        linarith
      _ ≤ (d : ℝ) * CΩ * Rz + (d : ℝ) * CΩ * CMu + (d : ℝ) * CΩ * M := by
        linarith
      _ = Cr := by
        simp [Cr]
        ring
  let Cε : ℝ := (n : ℝ) * Cr + (1 / 2 : ℝ) * CH * M ^ 2
  have hzero_ball : eucNorm (0 : Vec d) ≤ M := by
    have h0 : eucNorm (0 : Vec d) = 0 := by simp [eucNorm, eucDot]
    linarith
  have hEps_nonempty : epsSet.Nonempty := by
    refine ⟨0, ⟨(0 : Vec d), hzero_ball, ?_⟩⟩
    simp [eucDot, Matrix.mulVec]
  have hEps_bddAbove : BddAbove epsSet := by
    refine ⟨Cε, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hr := hr_bound t ht
    have hq := hquad_bound t ht
    have htri : |(n : ℝ) *
          (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
        (1 / 2 : ℝ) * eucDot t (H.mulVec t)| ≤
        (n : ℝ) *
          |supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)| +
        (1 / 2 : ℝ) * |eucDot t (H.mulVec t)| := by
      have h1 := abs_sub
        ((n : ℝ) * (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
          supportFunction Omega mu -
          eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)))
        ((1 / 2 : ℝ) * eucDot t (H.mulVec t))
      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
      calc
        |(n : ℝ) * _ - (1 / 2 : ℝ) * eucDot t (H.mulVec t)| ≤
            |(n : ℝ) * _| + |(1 / 2 : ℝ) * eucDot t (H.mulVec t)| := h1
        _ = (n : ℝ) * |_| + (1 / 2 : ℝ) * |eucDot t (H.mulVec t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn_nonneg, abs_of_nonneg hhalf_nonneg]
    calc
      |(n : ℝ) *
          (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
        (1 / 2 : ℝ) * eucDot t (H.mulVec t)|
          ≤ (n : ℝ) * Cr + (1 / 2 : ℝ) * (CH * M ^ 2) := by
        refine le_trans htri ?_
        have h1 : (n : ℝ) *
            |supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
              supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)| ≤ (n : ℝ) * Cr :=
          mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)
        have h2 : (1 / 2 : ℝ) * |eucDot t (H.mulVec t)| ≤
            (1 / 2 : ℝ) * (CH * M ^ 2) :=
          mul_le_mul_of_nonneg_left hq (by norm_num)
        linarith
      _ = Cε := by
        simp [Cε]
        ring
  have hpoint_eps : ∀ t : Vec d, eucNorm t ≤ M →
      |(n : ℝ) *
          (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
        (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| ≤ eps := by
    intro t ht
    have hmem : |(n : ℝ) *
          (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
            supportFunction Omega mu -
            eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
        (1 / 2 : ℝ) * eucDot t (H.mulVec t)| ∈ epsSet := by
      exact ⟨t, ht, rfl⟩
    simpa [eps] using le_csSup hEps_bddAbove hmem
  have hBall_meas : MeasurableSet (localBall (d := d) M) := by
    have hcont : Continuous (eucNorm : Vec d → ℝ) := by
      unfold eucNorm eucDot
      continuity
    exact (isClosed_le hcont continuous_const).measurableSet
  let eucDotCLM : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => ∑ i : Fin d,
          x i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
        map_add' := by
          intro x y
          simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro a x
          simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have heucDotCLM_apply : ∀ x y : Vec d, eucDotCLM x y = eucDot x y := by
    intro x y
    simp [eucDotCLM, eucDot, ContinuousLinearMap.proj]
  have hsupport_bdd : ∀ z : Vec d,
      BddAbove (Set.range fun w : Omega => eucDot (w : Vec d) z) := by
    intro z
    let Rz0 : ℝ := ∑ i : Fin d, |z i|
    have hRz0_nonneg : 0 ≤ Rz0 := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hz0 : ∀ i : Fin d, |z i| ≤ Rz0 := by
      intro i
      exact Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
    refine ⟨(d : ℝ) * CΩ * Rz0, ?_⟩
    rintro y ⟨w, rfl⟩
    exact le_trans (le_abs_self _)
      (heucDot_abs_le (w : Vec d) z hRz0_nonneg (fun i => hCΩ w.1 w.2 i) hz0)
  have hsupport_add_sub : ∀ (w : Vec d) (z z' : Vec d),
      eucDot w z = eucDot w z' + eucDot w (z - z') := by
    intro w z z'
    calc
      eucDot w z = ∑ i : Fin d, w i * z i := rfl
      _ = ∑ i : Fin d, (w i * z' i + w i * (z i - z' i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      _ = ∑ i : Fin d, w i * z' i + ∑ i : Fin d, w i * (z i - z' i) :=
        Finset.sum_add_distrib
      _ = eucDot w z' + eucDot w (z - z') := by
        simp [eucDot, Pi.sub_apply]
  have hsupport_diff : ∀ z z' : Vec d,
      |supportFunction Omega z - supportFunction Omega z'| ≤
        (d : ℝ) * CΩ * ‖z - z'‖ := by
    intro z z'
    have hK_nonneg : 0 ≤ (d : ℝ) * CΩ :=
      mul_nonneg (Nat.cast_nonneg d) hCΩ_nonneg
    have hdiffcoord : ∀ i : Fin d, |(z - z') i| ≤ ‖z - z'‖ := by
      intro i
      have := norm_le_pi_norm (z - z') i
      simpa [Real.norm_eq_abs] using this
    have hone : ∀ a b : Vec d,
        supportFunction Omega a ≤
          supportFunction Omega b + (d : ℝ) * CΩ * ‖a - b‖ := by
      intro a b
      have habcoord : ∀ i : Fin d, |(a - b) i| ≤ ‖a - b‖ := by
        intro i
        have := norm_le_pi_norm (a - b) i
        simpa [Real.norm_eq_abs] using this
      haveI : Nonempty Omega := ⟨⟨(0 : Vec d), hOmega_zero⟩⟩
      apply ciSup_le
      intro w
      have hwsub : eucDot (w : Vec d) (a - b) ≤
          (d : ℝ) * CΩ * ‖a - b‖ :=
        le_trans (le_abs_self _)
          (heucDot_abs_le (w : Vec d) (a - b) (norm_nonneg _)
            (fun i => hCΩ w.1 w.2 i) habcoord)
      have hwb : eucDot (w : Vec d) b ≤ supportFunction Omega b :=
        le_ciSup (hsupport_bdd b) w
      have hsplit := hsupport_add_sub (w : Vec d) a b
      linarith
    have hle1 := hone z z'
    have hle2 : supportFunction Omega z' ≤
        supportFunction Omega z + (d : ℝ) * CΩ * ‖z - z'‖ := by
      calc
        supportFunction Omega z' ≤
            supportFunction Omega z + (d : ℝ) * CΩ * ‖z' - z‖ := hone z' z
        _ = supportFunction Omega z + (d : ℝ) * CΩ * ‖z - z'‖ := by
          rw [norm_sub_rev]
    rw [abs_le]
    constructor <;> linarith
  let KLip : NNReal := ⟨(d : ℝ) * CΩ, mul_nonneg (Nat.cast_nonneg d) hCΩ_nonneg⟩
  have hsupport_cont : Continuous (supportFunction Omega) := by
    have hLip : LipschitzWith KLip (supportFunction Omega) := by
      apply LipschitzWith.of_dist_le_mul
      intro z z'
      have h := hsupport_diff z z'
      simpa [KLip, Real.dist_eq, dist_eq_norm] using h
    exact hLip.continuous
  have hmulVec_cont : Continuous (fun x : Vec d => H.mulVec x) := by
    rw [continuous_pi_iff]
    intro i
    have hrew : (fun x : Vec d => (H.mulVec x) i) =
        fun x => ∑ j : Fin d, H i j * x j := by
      funext x
      simp [Matrix.mulVec, dotProduct]
    rw [hrew]
    exact continuous_finset_sum Finset.univ (fun j _ =>
      continuous_const.mul (continuous_apply j))
  have heucDot_comm : ∀ x y : Vec d, eucDot x y = eucDot y x := by
    intro x y
    unfold eucDot
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hH_dot_comm : ∀ x y : Vec d, eucDot x (H.mulVec y) = eucDot y (H.mulVec x) := by
    intro x y
    have hH : H.transpose = H := by simpa [H] using hH_symm
    have hsym : ∀ i j : Fin d, H j i = H i j := by
      intro i j
      have := congr_fun (congr_fun hH i) j
      simpa [Matrix.transpose] using this
    have hx : eucDot x (H.mulVec y) =
        ∑ i : Fin d, ∑ j : Fin d, x i * (H i j * y j) := by
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hy : eucDot y (H.mulVec x) =
        ∑ i : Fin d, ∑ j : Fin d, y i * (H i j * x j) := by
      simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hx, hy]
    calc
      ∑ i : Fin d, ∑ j : Fin d, x i * (H i j * y j)
          = ∑ i : Fin d, ∑ j : Fin d, y j * (H j i * x i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← hsym i j]
        ring
      _ = ∑ j : Fin d, ∑ i : Fin d, y j * (H j i * x i) := Finset.sum_comm
  let rfun : Vec d → ℝ := fun t =>
    supportFunction Omega (mu + c • t) - supportFunction Omega mu -
      eucDot (wstar mu) (c • t)
  have hPrior_bound : ∀ (τ : Measure (Vec d)), Prior M τ →
      (|(n : ℝ) *
          (∫ p : Vec d × Vec d,
            ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
                eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • p.1)) -
              (supportFunction Omega
                  (localMean n mu
                    ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                      (fun q : Vec d × Vec d => q.1)) p)) -
                supportFunction Omega mu -
                eucDot (wstar mu)
                  ((Real.sqrt (n : ℝ))⁻¹ •
                    (condExp (posteriorSigma d) (jointMeasure Sigma τ)
                      (fun q : Vec d × Vec d => q.1)) p))) ∂(jointMeasure Sigma τ)) -
        (1 / 2 : ℝ) * posteriorRisk Sigma (hessian Omega mu) τ| ≤ 2 * eps) ∧
      |(∫ p : Vec d × Vec d,
        (rfun p.1 - rfun
          ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
            (fun q : Vec d × Vec d => q.1)) p)) ∂(jointMeasure Sigma τ))| ≤
        2 * Cr := by
    intro τ hτ
    let μjoint := jointMeasure Sigma τ
    let hatT : Vec d × Vec d → Vec d :=
      condExp (posteriorSigma d) μjoint (fun p : Vec d × Vec d => p.1)
    haveI hτprob : IsProbabilityMeasure τ := hτ.1
    have hGauss_le_one :
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) Set.univ ≤ 1 := by
      simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
      split_ifs with h
      · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
        simp
      · simp
    have hGauss_lt_top :
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) Set.univ < (⊤ : ENNReal) :=
      lt_of_le_of_lt hGauss_le_one (by simp)
    haveI hGaussFinite : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := ⟨hGauss_lt_top⟩
    haveI hjointFinite : IsFiniteMeasure μjoint := by
      dsimp [μjoint, jointMeasure]
      infer_instance
    have hjoint_mass_le_one : μjoint Set.univ ≤ 1 := by
      dsimp [μjoint, jointMeasure]
      have huniv : (Set.univ : Set (Vec d × Vec d)) =
          (Set.univ : Set (Vec d)) ×ˢ (Set.univ : Set (Vec d)) := by
        ext x
        simp
      rw [huniv, Measure.prod_prod]
      simpa using hGauss_le_one
    have hY_meas : Measurable (fun p : Vec d × Vec d => p.1 + p.2) := by
      fun_prop
    have hpost_le : posteriorSigma d ≤
        (inferInstance : MeasurableSpace (Vec d × Vec d)) := by
      dsimp [posteriorSigma]
      exact (measurable_iff_comap_le).mp hY_meas
    have hτ_compl : τ (localBall (d := d) M)ᶜ = 0 := by
      rw [measure_compl hBall_meas (measure_ne_top τ _)]
      simp [hτ.2]
    have hT_ball_ae : ∀ᵐ p ∂μjoint, p.1 ∈ localBall (d := d) M := by
      rw [MeasureTheory.ae_iff]
      have hset : {p : Vec d × Vec d | ¬ p.1 ∈ localBall (d := d) M} =
          (localBall (d := d) M)ᶜ ×ˢ (Set.univ : Set (Vec d)) := by
        ext p
        simp
      rw [hset]
      dsimp [μjoint, jointMeasure]
      rw [Measure.prod_prod]
      simp [hτ_compl]
    have hT_aemeas : AEStronglyMeasurable (fun p : Vec d × Vec d => p.1) μjoint :=
      measurable_fst.aestronglyMeasurable
    have hT_norm_le_M_ae : ∀ᵐ p ∂μjoint, ‖p.1‖ ≤ M := by
      filter_upwards [hT_ball_ae] with p hp
      have hcoord : ∀ i : Fin d, ‖p.1 i‖ ≤ M := by
        intro i
        have := hcoord_le hM.le hp i
        simpa [Real.norm_eq_abs] using this
      exact (pi_norm_le_iff_of_nonneg (x := p.1) (r := M) hM.le).mpr hcoord
    have hT_integrable : Integrable (fun p : Vec d × Vec d => p.1) μjoint :=
      Integrable.of_bound hT_aemeas M hT_norm_le_M_ae
    have hhat_integrable : Integrable hatT μjoint := by
      dsimp [hatT]
      exact integrable_condExp
    have hhat_strong : StronglyMeasurable[posteriorSigma d] hatT := by
      dsimp [hatT]
      exact stronglyMeasurable_condExp
    have hfixed_ineq : ∀ v : Vec d,
        (fun p : Vec d × Vec d => eucDot v (hatT p)) ≤ᵐ[μjoint]
          fun _ => (M ^ 2 + eucDot v v) / 2 := by
      intro v
      have hle_point : (fun p : Vec d × Vec d => eucDot v p.1) ≤ᵐ[μjoint]
          fun _ => (M ^ 2 + eucDot v v) / 2 := by
        filter_upwards [hT_ball_ae] with p hp
        have hterm : ∀ i : Fin d,
            v i * p.1 i ≤ (v i * v i + p.1 i * p.1 i) / 2 := by
          intro i
          have hsq : 0 ≤ (v i - p.1 i) ^ 2 := sq_nonneg _
          nlinarith
        have hsum : eucDot v p.1 ≤
            (eucDot v v + eucDot p.1 p.1) / 2 := by
          calc
            eucDot v p.1 = ∑ i : Fin d, v i * p.1 i := rfl
            _ ≤ ∑ i : Fin d, (v i * v i + p.1 i * p.1 i) / 2 :=
              Finset.sum_le_sum (fun i _ => hterm i)
            _ = (eucDot v v + eucDot p.1 p.1) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
              simp [eucDot]
        have hTT_nonneg : 0 ≤ eucDot p.1 p.1 :=
          Finset.sum_nonneg (fun i _ => mul_self_nonneg (p.1 i))
        have hnorm_sq : (eucNorm p.1) ^ 2 = eucDot p.1 p.1 := by
          dsimp [eucNorm]
          exact Real.sq_sqrt hTT_nonneg
        have hpow : (eucNorm p.1) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
        have hTT_le : eucDot p.1 p.1 ≤ M ^ 2 := by
          simpa [hnorm_sq] using hpow
        calc
          eucDot v p.1 ≤ (eucDot v v + eucDot p.1 p.1) / 2 := hsum
          _ ≤ (eucDot v v + M ^ 2) / 2 := by linarith
          _ = (M ^ 2 + eucDot v v) / 2 := by ring
      have hg_aemeas : AEStronglyMeasurable
          (fun p : Vec d × Vec d => eucDot v p.1) μjoint := by
        have hm : Measurable (fun p : Vec d × Vec d => (eucDotCLM v) p.1) :=
          (eucDotCLM v).continuous.measurable.comp measurable_fst
        have heq : (fun p : Vec d × Vec d => eucDot v p.1) =
            fun p => (eucDotCLM v) p.1 := by
          funext p
          exact (heucDotCLM_apply v p.1).symm
        rw [heq]
        exact hm.aestronglyMeasurable
      have hg_bound : ∀ᵐ p ∂μjoint,
          ‖eucDot v p.1‖ ≤ ‖eucDotCLM v‖ * M := by
        filter_upwards [hT_norm_le_M_ae] with p hp
        calc
          ‖eucDot v p.1‖ = ‖(eucDotCLM v) p.1‖ := by
            rw [heucDotCLM_apply]
          _ ≤ ‖eucDotCLM v‖ * ‖p.1‖ :=
            ContinuousLinearMap.le_opNorm (eucDotCLM v) (p.1)
          _ ≤ ‖eucDotCLM v‖ * M :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      have hg_int : Integrable (fun p : Vec d × Vec d => eucDot v p.1) μjoint :=
        Integrable.of_bound hg_aemeas (‖eucDotCLM v‖ * M) hg_bound
      have hconst_int : Integrable
          (fun _ : Vec d × Vec d => (M ^ 2 + eucDot v v) / 2) μjoint :=
        integrable_const _
      have hcond : condExp (posteriorSigma d) μjoint
            (fun p : Vec d × Vec d => eucDot v p.1) ≤ᵐ[μjoint]
          condExp (posteriorSigma d) μjoint
            (fun _ : Vec d × Vec d => (M ^ 2 + eucDot v v) / 2) :=
        condExp_mono (m := posteriorSigma d) hg_int hconst_int hle_point
      have hcomm : (fun p : Vec d × Vec d => (eucDotCLM v) (hatT p)) =ᵐ[μjoint]
          condExp (posteriorSigma d) μjoint
            (fun q : Vec d × Vec d => (eucDotCLM v) q.1) :=
        ContinuousLinearMap.comp_condExp_comm (m := posteriorSigma d)
          hT_integrable (eucDotCLM v)
      filter_upwards [hcomm, hcond] with p hpc hle
      have hpc' : eucDot v (hatT p) =
          condExp (posteriorSigma d) μjoint
            (fun q : Vec d × Vec d => eucDot v q.1) p := by
        simpa [heucDotCLM_apply] using hpc
      have hconst_eq : condExp (posteriorSigma d) μjoint
            (fun _ : Vec d × Vec d => (M ^ 2 + eucDot v v) / 2) p =
          (M ^ 2 + eucDot v v) / 2 := by
        have hc := congrFun (condExp_const (μ := μjoint) hpost_le
          ((M ^ 2 + eucDot v v) / 2)) p
        simpa using hc
      have hle' : condExp (posteriorSigma d) μjoint
            (fun q : Vec d × Vec d => eucDot v q.1) p ≤
          (M ^ 2 + eucDot v v) / 2 := by
        simpa [hconst_eq] using hle
      rw [hpc']
      exact hle'
    obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq (Vec d)
    have hall_seq_ae : ∀ᵐ p ∂μjoint, ∀ k : ℕ,
        eucDot (u k) (hatT p) ≤ (M ^ 2 + eucDot (u k) (u k)) / 2 := by
      rw [MeasureTheory.ae_all_iff]
      intro k
      simpa using hfixed_ineq (u k)
    have hall_ae : ∀ᵐ p ∂μjoint, ∀ v : Vec d,
        eucDot v (hatT p) ≤ (M ^ 2 + eucDot v v) / 2 := by
      filter_upwards [hall_seq_ae] with p hp
      intro v
      let S : Set (Vec d) := {z : Vec d | eucDot z (hatT p) ≤ (M ^ 2 + eucDot z z) / 2}
      have hcont1 : Continuous (fun z : Vec d => eucDot z (hatT p)) := by
        unfold eucDot
        exact continuous_finset_sum Finset.univ (fun i _ =>
          (continuous_apply i).mul continuous_const)
      have hcontq : Continuous (fun z : Vec d => eucDot z z) := by
        unfold eucDot
        exact continuous_finset_sum Finset.univ (fun i _ =>
          (continuous_apply i).mul (continuous_apply i))
      have hcont2 : Continuous (fun z : Vec d => (M ^ 2 + eucDot z z) / 2) := by
        exact (continuous_const.add hcontq).div_const 2
      have hS_closed : IsClosed S := isClosed_le hcont1 hcont2
      have hrange_sub : Set.range u ⊆ S := by
        rintro z ⟨k, rfl⟩
        exact hp k
      have hclosure_sub : closure (Set.range u) ⊆ S :=
        hS_closed.closure_subset_iff.mpr hrange_sub
      have hrange_closure : closure (Set.range u) = Set.univ := by
        change Dense (Set.range u) at hu_dense
        exact hu_dense.closure_eq
      have hv_mem_closure : v ∈ closure (Set.range u) := by
        rw [hrange_closure]
        trivial
      exact hclosure_sub hv_mem_closure
    have hhat_ball_ae : ∀ᵐ p ∂μjoint, hatT p ∈ localBall (d := d) M := by
      filter_upwards [hall_ae] with p hp
      have hquad := hp (hatT p)
      have hsq_le : eucDot (hatT p) (hatT p) ≤ M ^ 2 := by
        nlinarith
      have hhatTT_nonneg : 0 ≤ eucDot (hatT p) (hatT p) :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (hatT p i))
      have hnorm_sq : (eucNorm (hatT p)) ^ 2 = eucDot (hatT p) (hatT p) := by
        dsimp [eucNorm]
        exact Real.sq_sqrt hhatTT_nonneg
      have hsq : (eucNorm (hatT p)) ^ 2 ≤ M ^ 2 := by
        simpa [hnorm_sq] using hsq_le
      have habs : |eucNorm (hatT p)| ≤ |M| := (sq_le_sq).mp hsq
      have hnonneg : 0 ≤ eucNorm (hatT p) := Real.sqrt_nonneg _
      simpa [localBall, abs_of_nonneg hnonneg, abs_of_pos hM] using habs
    have hT_coord_ae : ∀ᵐ p ∂μjoint, ∀ i : Fin d, |p.1 i| ≤ M := by
      filter_upwards [hT_ball_ae] with p hp
      exact hcoord_le hM.le hp
    have hhat_coord_ae : ∀ᵐ p ∂μjoint, ∀ i : Fin d, |hatT p i| ≤ M := by
      filter_upwards [hhat_ball_ae] with p hp
      exact hcoord_le hM.le hp
    have hhat_aemeas : AEStronglyMeasurable hatT μjoint :=
      (hhat_strong.mono hpost_le).aestronglyMeasurable
    let rr : Vec d → ℝ := fun t =>
      supportFunction Omega (mu + c • t) - supportFunction Omega mu -
        eucDot (wstar mu) (c • t)
    have hrr_cont : Continuous rr := by
      have hscale : Continuous (fun t : Vec d => c • t) :=
        (continuous_const (y := c)).smul continuous_id
      have harg : Continuous (fun t : Vec d => mu + c • t) :=
        continuous_const.add hscale
      have hdot_cont : Continuous (fun t : Vec d => eucDot (wstar mu) (c • t)) := by
        have hcl := (eucDotCLM (wstar mu)).continuous.comp hscale
        have hseq : (fun t : Vec d => eucDot (wstar mu) (c • t)) =
            fun t : Vec d => (eucDotCLM (wstar mu)) (c • t) := by
          funext t
          exact (heucDotCLM_apply (wstar mu) (c • t)).symm
        rw [hseq]
        simpa only [Function.comp_apply] using hcl
      exact ((hsupport_cont.comp harg).sub continuous_const).sub hdot_cont
    have hrr_T_int : Integrable (fun p : Vec d × Vec d => rr p.1) μjoint := by
      apply Integrable.of_bound
        (hrr_cont.comp_aestronglyMeasurable measurable_fst.aestronglyMeasurable) Cr
      filter_upwards [hT_ball_ae] with p hp
      have hb := hr_bound p.1 hp
      simpa [rr, Real.norm_eq_abs] using hb
    have hrr_hat_int : Integrable (fun p : Vec d × Vec d => rr (hatT p)) μjoint := by
      apply Integrable.of_bound
        (hrr_cont.comp_aestronglyMeasurable hhat_aemeas) Cr
      filter_upwards [hhat_ball_ae] with p hp
      have hb := hr_bound (hatT p) hp
      simpa [rr, Real.norm_eq_abs] using hb
    let quadFun : Vec d → ℝ := fun t => eucDot t (H.mulVec t)
    have hquad_fun_cont : Continuous quadFun := by
      have hmul_i : ∀ i : Fin d,
          Continuous (fun t : Vec d => (H.mulVec t) i) := by
        intro i
        have hrew : (fun t : Vec d => (H.mulVec t) i) =
            fun t => ∑ j : Fin d, H i j * t j := by
          funext t
          simp [Matrix.mulVec, dotProduct]
        rw [hrew]
        exact continuous_finset_sum Finset.univ (fun j _ =>
          continuous_const.mul (continuous_apply j))
      have hrew2 : quadFun =
          fun t : Vec d => ∑ i : Fin d, t i * (H.mulVec t) i := by
        funext t
        rfl
      rw [hrew2]
      exact continuous_finset_sum Finset.univ (fun i _ =>
        (continuous_apply i).mul (hmul_i i))
    have hquad_T_int : Integrable (fun p : Vec d × Vec d => quadFun p.1) μjoint := by
      apply Integrable.of_bound
        (hquad_fun_cont.comp_aestronglyMeasurable measurable_fst.aestronglyMeasurable)
        (CH * M ^ 2)
      filter_upwards [hT_ball_ae] with p hp
      have hb := hquad_bound p.1 hp
      simpa [quadFun, Real.norm_eq_abs] using hb
    have hquad_hat_int : Integrable
        (fun p : Vec d × Vec d => quadFun (hatT p)) μjoint := by
      apply Integrable.of_bound
        (hquad_fun_cont.comp_aestronglyMeasurable hhat_aemeas) (CH * M ^ 2)
      filter_upwards [hhat_ball_ae] with p hp
      have hb := hquad_bound (hatT p) hp
      simpa [quadFun, Real.norm_eq_abs] using hb
    have hpairFun_cont : Continuous
        (fun q : Vec d × Vec d => eucDot (H.mulVec q.2) q.1) := by
      unfold eucDot
      exact continuous_finset_sum Finset.univ (fun i _ =>
        ((continuous_apply i).comp (hmulVec_cont.comp continuous_snd)).mul
          ((continuous_apply i).comp continuous_fst))
    have hpair_aemeas : AEStronglyMeasurable
        (fun p : Vec d × Vec d => (p.1, hatT p)) μjoint :=
      AEStronglyMeasurable.prodMk hT_aemeas hhat_aemeas
    have hcross_aemeas : AEStronglyMeasurable
        (fun p : Vec d × Vec d => eucDot (H.mulVec (hatT p)) p.1) μjoint :=
      Continuous.comp_aestronglyMeasurable
        (μ := μjoint)
        (g := fun q : Vec d × Vec d => eucDot (H.mulVec q.2) q.1)
        (f := fun p : Vec d × Vec d => (p.1, hatT p))
        hpairFun_cont hpair_aemeas
    have hcross_int : Integrable
        (fun p : Vec d × Vec d => eucDot (H.mulVec (hatT p)) p.1) μjoint := by
      apply Integrable.of_bound hcross_aemeas (CH * M ^ 2)
      filter_upwards [hT_coord_ae, hhat_coord_ae] with p hTc hHc
      have hb := hquad_cross_bound p.1 (hatT p) hTc hHc
      have hcomm := heucDot_comm (H.mulVec (hatT p)) p.1
      simpa [Real.norm_eq_abs, hcomm] using hb
    have hHhat_strong : StronglyMeasurable[posteriorSigma d]
        (fun p : Vec d × Vec d => H.mulVec (hatT p)) :=
      hmulVec_cont.comp_stronglyMeasurable hhat_strong
    have hcrossCLM_int : Integrable
        (fun p : Vec d × Vec d => (eucDotCLM (H.mulVec (hatT p))) p.1) μjoint := by
      simpa [heucDotCLM_apply] using hcross_int
    have hpull := condExp_bilin_of_stronglyMeasurable_left (m := posteriorSigma d)
      eucDotCLM hHhat_strong hcrossCLM_int hT_integrable
    have hcross_eq_quad : (∫ p : Vec d × Vec d,
          eucDot (H.mulVec (hatT p)) p.1 ∂μjoint) =
        ∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint := by
      calc
        (∫ p : Vec d × Vec d, eucDot (H.mulVec (hatT p)) p.1 ∂μjoint) =
            ∫ p : Vec d × Vec d,
              condExp (posteriorSigma d) μjoint
                (fun q : Vec d × Vec d => eucDot (H.mulVec (hatT q)) q.1) p ∂μjoint := by
          rw [integral_condExp (μ := μjoint) hpost_le]
        _ = ∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint := by
          apply integral_congr_ae
          filter_upwards [hpull] with p hp
          have hp' : eucDot (H.mulVec (hatT p)) (hatT p) =
              (eucDotCLM (H.mulVec (hatT p))) (hatT p) :=
            (heucDotCLM_apply (H.mulVec (hatT p)) (hatT p)).symm
          have hq : quadFun (hatT p) =
              eucDot (H.mulVec (hatT p)) (hatT p) := by
            simp [quadFun, heucDot_comm]
          have hfun : (fun q : Vec d × Vec d =>
                (eucDotCLM (H.mulVec (hatT q))) q.1) =
              fun q : Vec d × Vec d => eucDot (H.mulVec (hatT q)) q.1 := by
            funext q
            exact heucDotCLM_apply _ _
          rw [hq, hp']
          simpa [hfun] using hp
    have hH_resid_expand : ∀ u x : Vec d,
        quadFun (u - x) = quadFun u - 2 * eucDot u (H.mulVec x) + quadFun x := by
      intro u x
      have hmul_sub : H.mulVec (u - x) = H.mulVec u - H.mulVec x := by
        funext i
        simp [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hdotL : ∀ a b c : Vec d,
          eucDot (a - b) c = eucDot a c - eucDot b c := by
        intro a b c
        simp [eucDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hdotR : ∀ a b c : Vec d,
          eucDot a (b - c) = eucDot a b - eucDot a c := by
        intro a b c
        simp [eucDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      calc
        quadFun (u - x) = eucDot (u - x) (H.mulVec u - H.mulVec x) := by
          simp [quadFun, hmul_sub]
        _ = eucDot (u - x) (H.mulVec u) - eucDot (u - x) (H.mulVec x) :=
          hdotR _ _ _
        _ = (eucDot u (H.mulVec u) - eucDot x (H.mulVec u)) -
              (eucDot u (H.mulVec x) - eucDot x (H.mulVec x)) := by
          rw [hdotL u x (H.mulVec u), hdotL u x (H.mulVec x)]
        _ = quadFun u - 2 * eucDot u (H.mulVec x) + quadFun x := by
          have hsym := hH_dot_comm x u
          simp [quadFun, hsym]
          ring
    have hres_int_eq : (∫ p : Vec d × Vec d, quadFun (p.1 - hatT p) ∂μjoint) =
        (∫ p : Vec d × Vec d, quadFun p.1 ∂μjoint) -
          ∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint := by
      have hpoint : (fun p : Vec d × Vec d => quadFun (p.1 - hatT p)) =ᵐ[μjoint]
          fun p => quadFun p.1 - (2 : ℝ) *
            eucDot (H.mulVec (hatT p)) p.1 + quadFun (hatT p) := by
        filter_upwards with p
        rw [hH_resid_expand p.1 (hatT p), heucDot_comm p.1 (H.mulVec (hatT p))]
      have h2cross_int : Integrable
          (fun p : Vec d × Vec d =>
            (2 : ℝ) * eucDot (H.mulVec (hatT p)) p.1) μjoint :=
        hcross_int.const_mul 2
      have hsub_int : Integrable
          (fun p : Vec d × Vec d =>
            quadFun p.1 - (2 : ℝ) * eucDot (H.mulVec (hatT p)) p.1) μjoint :=
        hquad_T_int.sub h2cross_int
      calc
        (∫ p : Vec d × Vec d, quadFun (p.1 - hatT p) ∂μjoint) =
            ∫ p : Vec d × Vec d,
              (quadFun p.1 - (2 : ℝ) *
                eucDot (H.mulVec (hatT p)) p.1 + quadFun (hatT p)) ∂μjoint :=
          integral_congr_ae hpoint
        _ = (∫ p : Vec d × Vec d,
              (quadFun p.1 - (2 : ℝ) *
                eucDot (H.mulVec (hatT p)) p.1) ∂μjoint) +
              (∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint) :=
          integral_add hsub_int hquad_hat_int
        _ = ((∫ p : Vec d × Vec d, quadFun p.1 ∂μjoint) -
              (∫ p : Vec d × Vec d,
                (2 : ℝ) * eucDot (H.mulVec (hatT p)) p.1 ∂μjoint)) +
              (∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint) := by
          rw [integral_sub hquad_T_int h2cross_int]
        _ = ((∫ p : Vec d × Vec d, quadFun p.1 ∂μjoint) -
              2 * (∫ p : Vec d × Vec d,
                eucDot (H.mulVec (hatT p)) p.1 ∂μjoint)) +
              (∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint) := by
          rw [integral_const_mul]
        _ = (∫ p : Vec d × Vec d, quadFun p.1 ∂μjoint) -
              ∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint := by
          rw [hcross_eq_quad]
          ring
    have hpost_eq : posteriorRisk Sigma H τ =
        (∫ p : Vec d × Vec d, quadFun p.1 ∂μjoint) -
          ∫ p : Vec d × Vec d, quadFun (hatT p) ∂μjoint := by
      simpa [posteriorRisk, H, μjoint, hatT, quadFun] using hres_int_eq
    have heps_nonneg : 0 ≤ eps := by
      have h0 := hpoint_eps (0 : Vec d) hzero_ball
      simpa [eucDot, Matrix.mulVec] using h0
    let errFun : Vec d × Vec d → ℝ := fun p =>
      (n : ℝ) * (rr p.1 - rr (hatT p)) -
        (1 / 2 : ℝ) * (quadFun p.1 - quadFun (hatT p))
    have hrr_diff_int : Integrable
        (fun p : Vec d × Vec d => rr p.1 - rr (hatT p)) μjoint :=
      hrr_T_int.sub hrr_hat_int
    have hquad_diff_int : Integrable
        (fun p : Vec d × Vec d => quadFun p.1 - quadFun (hatT p)) μjoint :=
      hquad_T_int.sub hquad_hat_int
    have herr_int : Integrable errFun μjoint := by
      have h1 := hrr_diff_int.const_mul (n : ℝ)
      have h2 := hquad_diff_int.const_mul (1 / 2 : ℝ)
      simpa [errFun] using h1.sub h2
    have herr_bound : ∀ᵐ p ∂μjoint, |errFun p| ≤ 2 * eps := by
      filter_upwards [hT_ball_ae, hhat_ball_ae] with p hpT hpX
      have hT0 := hpoint_eps p.1 hpT
      have hX0 := hpoint_eps (hatT p) hpX
      have hT1 : |(n : ℝ) * rr p.1 - (1 / 2 : ℝ) * quadFun p.1| ≤ eps := by
        simpa [rr, quadFun, H] using hT0
      have hX1 : |(n : ℝ) * rr (hatT p) -
          (1 / 2 : ℝ) * quadFun (hatT p)| ≤ eps := by
        simpa [rr, quadFun, H] using hX0
      have hrewrite : errFun p =
          ((n : ℝ) * rr p.1 - (1 / 2 : ℝ) * quadFun p.1) -
            ((n : ℝ) * rr (hatT p) - (1 / 2 : ℝ) * quadFun (hatT p)) := by
        simp [errFun]
        ring
      rw [hrewrite]
      calc
        |((n : ℝ) * rr p.1 - (1 / 2 : ℝ) * quadFun p.1) -
            ((n : ℝ) * rr (hatT p) - (1 / 2 : ℝ) * quadFun (hatT p))| ≤
            |(n : ℝ) * rr p.1 - (1 / 2 : ℝ) * quadFun p.1| +
              |(n : ℝ) * rr (hatT p) - (1 / 2 : ℝ) * quadFun (hatT p)| :=
          abs_sub _ _
        _ ≤ eps + eps := add_le_add hT1 hX1
        _ = 2 * eps := by ring
    have herr_abs_int : Integrable (fun p => |errFun p|) μjoint := herr_int.abs
    have hconst2_int : Integrable
        (fun _ : Vec d × Vec d => (2 : ℝ) * eps) μjoint :=
      integrable_const _
    have hint_abs_le : (∫ p : Vec d × Vec d, |errFun p| ∂μjoint) ≤
        ∫ _ : Vec d × Vec d, (2 : ℝ) * eps ∂μjoint :=
      integral_mono_ae herr_abs_int hconst2_int herr_bound
    have hreal_mass_le_one : μjoint.real Set.univ ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hjoint_mass_le_one
      simpa [Measure.real] using h
    have hIntConst_le :
        (∫ _ : Vec d × Vec d, (2 : ℝ) * eps ∂μjoint) ≤ 2 * eps := by
      rw [integral_const]
      rw [smul_eq_mul]
      calc
        μjoint.real Set.univ * (2 * eps) ≤ 1 * (2 * eps) :=
          mul_le_mul_of_nonneg_right hreal_mass_le_one (by linarith)
        _ = 2 * eps := one_mul _
    have habs_int_le : |∫ p : Vec d × Vec d, errFun p ∂μjoint| ≤ 2 * eps := by
      calc
        |∫ p : Vec d × Vec d, errFun p ∂μjoint| ≤
            ∫ p : Vec d × Vec d, |errFun p| ∂μjoint :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _ : Vec d × Vec d, (2 : ℝ) * eps ∂μjoint := hint_abs_le
        _ ≤ 2 * eps := hIntConst_le
    have h1int : Integrable
        (fun p : Vec d × Vec d =>
          (n : ℝ) * (rr p.1 - rr (hatT p))) μjoint :=
      hrr_diff_int.const_mul (n : ℝ)
    have h2int : Integrable
        (fun p : Vec d × Vec d =>
          (1 / 2 : ℝ) * (quadFun p.1 - quadFun (hatT p))) μjoint :=
      hquad_diff_int.const_mul (1 / 2 : ℝ)
    have herr_integral_eq : (∫ p : Vec d × Vec d, errFun p ∂μjoint) =
        (n : ℝ) * (∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint) -
          (1 / 2 : ℝ) * posteriorRisk Sigma H τ := by
      have hqdiff : (∫ p : Vec d × Vec d,
            quadFun p.1 - quadFun (hatT p) ∂μjoint) =
          posteriorRisk Sigma H τ := by
        rw [integral_sub hquad_T_int hquad_hat_int]
        exact hpost_eq.symm
      calc
        (∫ p : Vec d × Vec d, errFun p ∂μjoint) =
            ∫ p : Vec d × Vec d,
              ((n : ℝ) * (rr p.1 - rr (hatT p)) -
                (1 / 2 : ℝ) * (quadFun p.1 - quadFun (hatT p))) ∂μjoint := rfl
        _ = (∫ p : Vec d × Vec d,
              (n : ℝ) * (rr p.1 - rr (hatT p)) ∂μjoint) -
            (∫ p : Vec d × Vec d,
              (1 / 2 : ℝ) * (quadFun p.1 - quadFun (hatT p)) ∂μjoint) :=
          integral_sub h1int h2int
        _ = (n : ℝ) * (∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint) -
            (1 / 2 : ℝ) * (∫ p : Vec d × Vec d,
              quadFun p.1 - quadFun (hatT p) ∂μjoint) := by
          rw [integral_const_mul, integral_const_mul]
        _ = (n : ℝ) * (∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint) -
            (1 / 2 : ℝ) * posteriorRisk Sigma H τ := by
          rw [hqdiff]
    have hAdef : (∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint) =
        ∫ p : Vec d × Vec d,
          ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • p.1)) -
            (supportFunction Omega
                (localMean n mu
                  ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                    (fun q : Vec d × Vec d => q.1)) p)) -
              supportFunction Omega mu -
              eucDot (wstar mu)
                ((Real.sqrt (n : ℝ))⁻¹ •
                  (condExp (posteriorSigma d) (jointMeasure Sigma τ)
                    (fun q : Vec d × Vec d => q.1)) p))) ∂(jointMeasure Sigma τ) := by
      rfl
    have hbound_rr : |(n : ℝ) *
          (∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint) -
        (1 / 2 : ℝ) * posteriorRisk Sigma (hessian Omega mu) τ| ≤ 2 * eps := by
      rw [← herr_integral_eq]
      simpa [H] using habs_int_le
    have hdiffR_bound_ae : ∀ᵐ p ∂μjoint,
        |rr p.1 - rr (hatT p)| ≤ 2 * Cr := by
      filter_upwards [hT_ball_ae, hhat_ball_ae] with p hpT hpX
      have hbT : |rr p.1| ≤ Cr := by simpa [rr] using hr_bound p.1 hpT
      have hbX : |rr (hatT p)| ≤ Cr := by simpa [rr] using hr_bound (hatT p) hpX
      calc
        |rr p.1 - rr (hatT p)| ≤ |rr p.1| + |rr (hatT p)| := abs_sub _ _
        _ ≤ Cr + Cr := add_le_add hbT hbX
        _ = 2 * Cr := by ring
    have hAbsIntR : Integrable
        (fun p : Vec d × Vec d => |rr p.1 - rr (hatT p)|) μjoint := hrr_diff_int.abs
    have hintR_le : (∫ p : Vec d × Vec d,
          |rr p.1 - rr (hatT p)| ∂μjoint) ≤
        ∫ _ : Vec d × Vec d, (2 : ℝ) * Cr ∂μjoint :=
      integral_mono_ae hAbsIntR (integrable_const _) hdiffR_bound_ae
    have hconstCr_le :
        (∫ _ : Vec d × Vec d, (2 : ℝ) * Cr ∂μjoint) ≤ 2 * Cr := by
      rw [integral_const, smul_eq_mul]
      calc
        μjoint.real Set.univ * (2 * Cr) ≤ 1 * (2 * Cr) :=
          mul_le_mul_of_nonneg_right hreal_mass_le_one (by linarith)
        _ = 2 * Cr := one_mul _
    have hA_bound_rr :
        |∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint| ≤ 2 * Cr := by
      calc
        |∫ p : Vec d × Vec d, (rr p.1 - rr (hatT p)) ∂μjoint| ≤
            ∫ p : Vec d × Vec d, |rr p.1 - rr (hatT p)| ∂μjoint :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _ : Vec d × Vec d, (2 : ℝ) * Cr ∂μjoint := hintR_le
        _ ≤ 2 * Cr := hconstCr_le
    refine ⟨?_, ?_⟩
    · simpa [μjoint, hatT, hAdef] using hbound_rr
    · simpa [rr, rfun, μjoint, hatT] using hA_bound_rr
  let A : Measure (Vec d) → ℝ := fun τ =>
    ∫ p : Vec d × Vec d,
      (rfun p.1 - rfun
        ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
          (fun q : Vec d × Vec d => q.1)) p)) ∂(jointMeasure Sigma τ)
  let B : Measure (Vec d) → ℝ := fun τ =>
    posteriorRisk Sigma (hessian Omega mu) τ
  let SA : Set ℝ := {r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧ r = A τ}
  let SB : Set ℝ := {r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧ r = B τ}
  have hR : R n M Sigma mu Omega = sSup SA := by
    simpa [SA, A, rfun, c, localMean] using hDual
  have hBayes : BayesRisk M Sigma (hessian Omega mu) = sSup SB := by
    simp [BayesRisk, SB, B]
  have hprior0 : Prior M (Measure.dirac (0 : Vec d)) := by
    refine ⟨inferInstance, ?_⟩
    exact Measure.dirac_apply_of_mem hzero_ball
  have hSA_nonempty : SA.Nonempty :=
    ⟨A (Measure.dirac (0 : Vec d)), ⟨_, hprior0, rfl⟩⟩
  have hSB_nonempty : SB.Nonempty :=
    ⟨B (Measure.dirac (0 : Vec d)), ⟨_, hprior0, rfl⟩⟩
  have hSA_bdd : BddAbove SA := by
    refine ⟨2 * Cr, ?_⟩
    rintro r ⟨τ, hτ, rfl⟩
    have hAb : |A τ| ≤ 2 * Cr := by
      simpa [A] using (hPrior_bound τ hτ).2
    exact (le_abs_self _).trans hAb
  have hSB_bdd : BddAbove SB := by
    refine ⟨2 * ((n : ℝ) * (2 * Cr) + 2 * eps), ?_⟩
    rintro r ⟨τ, hτ, rfl⟩
    have hAb : |A τ| ≤ 2 * Cr := by
      simpa [A] using (hPrior_bound τ hτ).2
    have hA_le : A τ ≤ 2 * Cr := (le_abs_self _).trans hAb
    have hlow : -(2 * eps) ≤ (n : ℝ) * A τ - (1 / 2 : ℝ) * B τ := by
      simpa [A, B, rfun, c, localMean] using
        (abs_le.mp (hPrior_bound τ hτ).1).1
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod : (n : ℝ) * A τ ≤ (n : ℝ) * (2 * Cr) :=
      mul_le_mul_of_nonneg_left hA_le hn_nonneg
    have hhalf : (1 / 2 : ℝ) * B τ ≤ (n : ℝ) * (2 * Cr) + 2 * eps := by
      linarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hmain1 : (n : ℝ) * R n M Sigma mu Omega -
      (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu) ≤ 2 * eps := by
    have hR_le : R n M Sigma mu Omega ≤
        ((1 / 2 : ℝ) * sSup SB + 2 * eps) / (n : ℝ) := by
      rw [hR]
      apply csSup_le hSA_nonempty
      rintro r ⟨τ, hτ, rfl⟩
      have hB_le_sup : B τ ≤ sSup SB :=
        le_csSup hSB_bdd ⟨τ, hτ, rfl⟩
      have hup : (n : ℝ) * A τ - (1 / 2 : ℝ) * B τ ≤ 2 * eps := by
        simpa [A, B, rfun, c, localMean] using
          (abs_le.mp (hPrior_bound τ hτ).1).2
      have hBterm : (1 / 2 : ℝ) * B τ ≤ (1 / 2 : ℝ) * sSup SB :=
        mul_le_mul_of_nonneg_left hB_le_sup (by norm_num)
      have hineq : (n : ℝ) * A τ ≤ (1 / 2 : ℝ) * sSup SB + 2 * eps := by
        linarith
      rw [le_div_iff₀ hn_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hR_le (le_of_lt hn_pos)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hcancel : (n : ℝ) *
        (((1 / 2 : ℝ) * sSup SB + 2 * eps) / (n : ℝ)) =
        (1 / 2 : ℝ) * sSup SB + 2 * eps := by
      field_simp [hn_ne]
    have hmul' := hmul
    rw [hcancel] at hmul'
    have h1 : (n : ℝ) * R n M Sigma mu Omega ≤
        (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu) + 2 * eps := by
      rw [hBayes]
      exact hmul'
    linarith
  have hmain2 : (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu) -
      (n : ℝ) * R n M Sigma mu Omega ≤ 2 * eps := by
    have hSB_le : sSup SB ≤
        2 * ((n : ℝ) * R n M Sigma mu Omega + 2 * eps) := by
      apply csSup_le hSB_nonempty
      rintro r ⟨τ, hτ, rfl⟩
      have hA_le_sup : A τ ≤ R n M Sigma mu Omega := by
        rw [hR]
        exact le_csSup hSA_bdd ⟨τ, hτ, rfl⟩
      have hlow : -(2 * eps) ≤ (n : ℝ) * A τ - (1 / 2 : ℝ) * B τ := by
        simpa [A, B, rfun, c, localMean] using
          (abs_le.mp (hPrior_bound τ hτ).1).1
      have hAineq : (1 / 2 : ℝ) * B τ ≤
          (n : ℝ) * A τ + 2 * eps := by
        linarith
      have hprod : (n : ℝ) * A τ ≤
          (n : ℝ) * R n M Sigma mu Omega :=
        mul_le_mul_of_nonneg_left hA_le_sup (le_of_lt hn_pos)
      have : (1 / 2 : ℝ) * B τ ≤
          (n : ℝ) * R n M Sigma mu Omega + 2 * eps := by
        linarith
      linarith
    rw [hBayes]
    linarith
  have hfinal_abs : |(n : ℝ) * R n M Sigma mu Omega -
        (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)| ≤ 2 * eps := by
    rw [abs_le]
    constructor <;> linarith
  simpa [eps, epsSet, H] using hfinal_abs
  /- @proof-region region.target-node.session.87826ce317cfb1af end -/

end Statlib.Imported

