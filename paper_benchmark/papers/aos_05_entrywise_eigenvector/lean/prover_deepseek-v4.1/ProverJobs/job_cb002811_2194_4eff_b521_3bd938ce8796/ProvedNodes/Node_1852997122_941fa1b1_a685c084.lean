import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3661880900_af8481c2_ef563546
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3662781379_c68136fd_ebe182bf
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_a8c7da3af12346af9990
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_88335ef1f5214b9f876d
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796



open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem pointwise_conjunction_on_event_941fa1b1 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_cont : ContinuousOn phi (Set.Ici (0 : ℝ)))
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (hphi_zero : phi 0 = 0)
    (hphi_ratio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
    (Uleave : Fin n → Matrix (Fin n) (Fin r) ℝ)
    (hUleave_eigen : ∀ m : Fin n,
      let M : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun i j => if i = m ∨ j = m then (0 : ℝ) else A i j)
      ∃ hM : M.IsHermitian,
        (Uleave m).transpose * Uleave m = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        M * Uleave m =
          Uleave m * eigenBlockDiag (sortedEigenvalues M hM) hsr),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (32 * kappa * max gamma (phi gamma) ≤ 1) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (twoToInfNorm ((A - Astar) * Ustar) ≤
      dStar * phi 1 * twoToInfNorm Ustar) →
    (∀ m : Fin n,
      let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
      let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
      let V : Matrix (Fin n) (Fin r) ℝ :=
        Uleave m * ((Uleave m).transpose * Ustar) - Ustar
      l2VecNorm (fun k : Fin r => ∑ i : Fin n, A i m * V i k) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma *
            (4 * kappa * twoToInfNorm (U * H) + 6 * twoToInfNorm Ustar)) →
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let sgnH : Matrix (Fin r) (Fin r) ℝ := matrixSign H
    let firstOrder : Matrix (Fin n) (Fin r) ℝ := A * Ustar * LamStar⁻¹
    (twoToInfNorm U ≤
      128 * ((kappa + phi 1) * twoToInfNorm Ustar +
        gamma * twoToInfNorm Astar / dStar)) ∧
    (twoToInfNorm (U * sgnH - firstOrder) ≤
      1024 * (kappa * (kappa + phi 1) * (gamma + phi gamma) *
        twoToInfNorm Ustar + gamma * twoToInfNorm Astar / dStar)) ∧
    (twoToInfNorm (U * sgnH - Ustar) ≤
      twoToInfNorm (U * sgnH - firstOrder) + phi 1 * twoToInfNorm Ustar) := by
  /- @proof-region region.target-node.session.3d0ecddabe1d8feb begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma phi hphi_nonneg hphi_cont
    hphi_mono hphi_zero hphi_ratio Uleave hUleave_eigen
  dsimp only
  intro hd hAstar_le hsmall hE_le hEU_le hrow
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  let dStar : ℝ := deltaStar lamStar hr hsr
  let kappa : ℝ := kappaOf lamStar hr hsr
  let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
  let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  let sgnH : Matrix (Fin r) (Fin r) ℝ := matrixSign H
  let firstOrder : Matrix (Fin n) (Fin r) ℝ := A * Ustar * LamStar⁻¹
  let B : ℝ := twoToInfNorm Astar
  let S : ℝ := twoToInfNorm Ustar
  let p : ℝ := phi 1
  let q : ℝ := phi gamma
  let K : ℝ := kappa + p
  let barGamma : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm E / dStar
  let M : ℝ := twoToInfNorm (U * H)
  have hδ_le_min : dStar ≤ absEigMin lamStar hsr := by
    dsimp [dStar, deltaStar]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (min_le_left _ _)
  let k0 : Fin r := ⟨0, by omega⟩
  let absVal : Fin r → ℝ := fun k =>
    |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
  have hmin_le_val : absEigMin lamStar hsr ≤ absVal k0 :=
    ciInf_le (Set.finite_range absVal).bddBelow k0
  have hval_le_max : absVal k0 ≤ absEigMax lamStar hsr := by
    dsimp [absEigMax]
    exact le_ciSup (Set.finite_range absVal).bddAbove k0
  have hmin_le_max : absEigMin lamStar hsr ≤ absEigMax lamStar hsr :=
    hmin_le_val.trans hval_le_max
  have hd_le_max : dStar ≤ absEigMax lamStar hsr :=
    hδ_le_min.trans hmin_le_max
  have hdpos : 0 < dStar := hd
  have hκ1 : 1 ≤ kappa := by
    dsimp [kappa, kappaOf]
    rw [one_le_div hdpos]
    exact hd_le_max
  have hmax_nonneg : 0 ≤ max gamma (phi gamma) :=
    hgamma.trans (le_max_left _ _)
  have hgamma_le_32 : gamma ≤ 1 / 32 := by
    nlinarith [hsmall, hκ1, hgamma, le_max_left gamma (phi gamma)]
  have hgamma_le_one : gamma ≤ 1 := by linarith
  have hκgamma_le : kappa * gamma ≤ 1 / 32 := by
    nlinarith [hsmall, hκ1, hgamma, le_max_left gamma (phi gamma)]
  have hκq_le : kappa * phi gamma ≤ 1 / 32 := by
    nlinarith [hsmall, hκ1, hgamma, le_max_right gamma (phi gamma)]
  have hq_le_p : phi gamma ≤ phi 1 := by
    exact hphi_mono hgamma (by norm_num) hgamma_le_one
  have hp_nonneg : 0 ≤ phi 1 := hphi_nonneg 1 (by norm_num)
  have hq_nonneg : 0 ≤ phi gamma := hphi_nonneg gamma hgamma
  have hbar_le_gamma : barGamma ≤ gamma := by
    change Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar ≤ gamma
    rw [div_le_iff₀ hdpos]
    nlinarith [hE_le]
  have hbar_le_tenth : barGamma ≤ 1 / 10 := by
    linarith
  have hbase :=
    PaperProofTasks.job_paper_225a90fc335844d5a48ce223131863dc.Statlib.Imported.paper_225a90fc335844d5a48ce223131863dc
      n r s hr hsr A Astar hA hAstar
  have hA89 := hbase hd hbar_le_tenth
  have hUleave_eigen' : ∀ m : Fin n,
      (Uleave m).transpose * Uleave m = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        let Am : Matrix (Fin n) (Fin n) ℝ :=
          Matrix.of (fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j)
        ∃ hAm : Am.IsHermitian,
          Am * Uleave m =
            Uleave m * eigenBlockDiag (sortedEigenvalues Am hAm) hsr := by
    intro m
    have hm := hUleave_eigen m
    dsimp only at hm
    obtain ⟨hM, horth, heig⟩ := hm
    refine ⟨horth, ?_⟩
    dsimp only
    exact ⟨hM, heig⟩
  have hrow' : ∀ m : Fin n,
      l2VecNorm (fun k : Fin r =>
        ∑ i : Fin n,
          A i m * (((Uleave m * (Uleave m).transpose * Ustar) - Ustar) i k)) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm (U * H) + 6 * twoToInfNorm Ustar) := by
    intro m
    simpa only [Matrix.mul_assoc] using hrow m
  have hUbound : twoToInfNorm U ≤
      128 * ((kappa + phi 1) * S + gamma * B / dStar) := by
    exact two_to_inf_norm_eigenblock_bound_c68136fd n r s hr hsr A Astar hA hAstar
      gamma hgamma phi hphi_nonneg hphi_mono Uleave hd hAstar_le hsmall hE_le hEU_le
      hUleave_eigen' hrow'
  have hUleave_combined : ∀ m : Fin n,
      let Am : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j)
      ∃ (Um : Matrix (Fin n) (Fin r) ℝ) (hm : Am.IsHermitian),
        Um.transpose * Um = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        Am * Um = Um * eigenBlockDiag (sortedEigenvalues Am hm) hsr ∧
        l2VecNorm (fun k : Fin r =>
            ∑ i : Fin n, A i m * (Um * (Um.transpose * Ustar) - Ustar) i k) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma *
              (4 * kappa * twoToInfNorm (U * H) + 6 * twoToInfNorm Ustar) := by
    intro m
    dsimp only
    have hm := hUleave_eigen m
    dsimp only at hm
    obtain ⟨hM, horth, heig⟩ := hm
    exact ⟨Uleave m, hM, horth, heig, hrow m⟩
  have hsecond : twoToInfNorm (U * sgnH - firstOrder) ≤
      1024 * (kappa * (kappa + phi 1) * (gamma + phi gamma) * S +
        gamma * B / dStar) := by
    exact two_to_inf_norm_sign_comparison_bound_af8481c2 n r s hr hsr A Astar hA hAstar
      gamma hgamma phi hphi_nonneg hphi_mono hd hAstar_le hsmall hE_le hEU_le hUbound
      hUleave_combined
  have hl2_normSq (v : Fin r → ℝ) :
      Statlib.HighDim.Vocabulary.l2NormSq v = ∑ k : Fin r, v k ^ 2 := by
    rfl
  have hl2_nonneg (v : Fin r → ℝ) : 0 ≤ l2VecNorm v :=
    Real.sqrt_nonneg _
  let toE : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) :=
    fun v => WithLp.toLp 2 v
  have hl2_eq_norm (v : Fin r → ℝ) : l2VecNorm v = ‖toE v‖ := by
    rw [l2VecNorm, hl2_normSq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp [toE, Real.norm_eq_abs]
  have hl2_add_le (u v : Fin r → ℝ) :
      l2VecNorm (fun k => u k + v k) ≤ l2VecNorm u + l2VecNorm v := by
    have hsum : toE (fun k => u k + v k) = toE u + toE v := by
      ext k
      rfl
    calc
      l2VecNorm (fun k => u k + v k) = ‖toE (fun k => u k + v k)‖ :=
        hl2_eq_norm _
      _ = ‖toE u + toE v‖ := by rw [hsum]
      _ ≤ ‖toE u‖ + ‖toE v‖ := norm_add_le _ _
      _ = l2VecNorm u + l2VecNorm v := by rw [hl2_eq_norm, hl2_eq_norm]
  have hl2_coord_le {c : ℝ} (hc : 0 ≤ c) (v d : Fin r → ℝ)
      (hd : ∀ k : Fin r, |d k| ≤ c) :
      l2VecNorm (fun k => v k * d k) ≤ c * l2VecNorm v := by
    have hsum_le : ∑ k : Fin r, (v k * d k) ^ 2 ≤ c ^ 2 * ∑ k : Fin r, v k ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hdk_abs : |d k| ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg (d k)) (hd k) 2
      have hdk2 : d k ^ 2 ≤ c ^ 2 := by simpa [sq_abs] using hdk_abs
      nlinarith [sq_nonneg (v k)]
    rw [l2VecNorm, l2VecNorm, hl2_normSq, hl2_normSq]
    calc
      Real.sqrt (∑ k : Fin r, (v k * d k) ^ 2)
          ≤ Real.sqrt (c ^ 2 * ∑ k : Fin r, v k ^ 2) :=
        Real.sqrt_le_sqrt hsum_le
      _ = c * Real.sqrt (∑ k : Fin r, v k ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  let i0 : Fin n := ⟨0, by omega⟩
  have row_le_twoInf (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
      l2VecNorm (fun k : Fin r => M i k) ≤ twoToInfNorm M := by
    let f : Fin n → ℝ := fun i => l2VecNorm (fun k : Fin r => M i k)
    change f i ≤ ⨆ j, f j
    exact le_ciSup (Set.finite_range f).bddAbove i
  have twoInf_nonneg (M : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ twoToInfNorm M :=
    (hl2_nonneg (fun k : Fin r => M i0 k)).trans (row_le_twoInf M i0)
  have twoInf_add_le (M N : Matrix (Fin n) (Fin r) ℝ) :
      twoToInfNorm (M + N) ≤ twoToInfNorm M + twoToInfNorm N := by
    apply Real.iSup_le
    · intro i
      have hrow : l2VecNorm (fun k : Fin r => (M + N) i k) =
          l2VecNorm (fun k : Fin r => M i k + N i k) := rfl
      calc
        l2VecNorm (fun k : Fin r => (M + N) i k)
            = l2VecNorm (fun k : Fin r => M i k + N i k) := hrow
        _ ≤ l2VecNorm (fun k : Fin r => M i k) +
              l2VecNorm (fun k : Fin r => N i k) :=
          hl2_add_le _ _
        _ ≤ twoToInfNorm M + twoToInfNorm N :=
          add_le_add (row_le_twoInf M i) (row_le_twoInf N i)
    · exact add_nonneg (twoInf_nonneg M) (twoInf_nonneg N)
  have twoInf_diag_le (M : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
      {c : ℝ} (hc : 0 ≤ c) (hd : ∀ k : Fin r, |d k| ≤ c) :
      twoToInfNorm (M * Matrix.diagonal d) ≤ c * twoToInfNorm M := by
    apply Real.iSup_le
    · intro i
      have hrow : l2VecNorm (fun k : Fin r => (M * Matrix.diagonal d) i k) =
          l2VecNorm (fun k : Fin r => M i k * d k) := by
        congr 1
        ext k
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      calc
        l2VecNorm (fun k : Fin r => (M * Matrix.diagonal d) i k)
            = l2VecNorm (fun k : Fin r => M i k * d k) := hrow
        _ ≤ c * l2VecNorm (fun k : Fin r => M i k) :=
          hl2_coord_le hc (fun k => M i k) d hd
        _ ≤ c * twoToInfNorm M := by
          exact mul_le_mul_of_nonneg_left (row_le_twoInf M i) hc
    · exact mul_nonneg hc (twoInf_nonneg M)
  have hAstar_mul : Astar * Ustar = Ustar * LamStar := by
    ext i k
    let j : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have hmv := hAstar.mulVec_eigenvectorBasis (eigenOrderPerm Astar hAstar j)
    have hmv_i := congr_fun hmv i
    simpa [j, lamStar, Ustar, LamStar, eigenBlock, eigenBlockDiag, sortedEigenvectorBasis,
      sortedEigenvalues, Matrix.mul_apply, Matrix.mulVec, Matrix.diagonal_apply,
      dotProduct, mul_comm] using hmv_i
  let dFun : Fin r → ℝ := fun k =>
    lamStar ⟨s + k.1, by have hk := k.2; omega⟩
  have hδ_le_dFun (k : Fin r) : dStar ≤ |dFun k| := by
    dsimp [dFun, absVal] at *
    exact hδ_le_min.trans (ciInf_le (Set.finite_range absVal).bddBelow k)
  have hdFun_ne (k : Fin r) : dFun k ≠ 0 := by
    have hpos : 0 < |dFun k| := lt_of_lt_of_le hdpos (hδ_le_dFun k)
    exact abs_ne_zero.mp (ne_of_gt hpos)
  have hLam_mul_diag : LamStar * Matrix.diagonal (fun k : Fin r => (dFun k)⁻¹) = 1 := by
    dsimp [LamStar, eigenBlockDiag]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : lamStar ⟨s + i.1, by have hk := i.2; omega⟩ ≠ 0 := hdFun_ne i
      simp [dFun, hne]
    · simp [Matrix.diagonal_apply, hij]
  have hLam_inv_eq : LamStar⁻¹ =
      Matrix.diagonal (fun k : Fin r => (dFun k)⁻¹) :=
    Matrix.inv_eq_right_inv hLam_mul_diag
  have hLam_mul_inv : LamStar * LamStar⁻¹ = 1 := by
    rw [hLam_inv_eq]
    exact hLam_mul_diag
  have hAstar_mul_inv : Astar * Ustar * LamStar⁻¹ = Ustar := by
    calc
      Astar * Ustar * LamStar⁻¹ = (Ustar * LamStar) * LamStar⁻¹ := by
        rw [hAstar_mul]
      _ = Ustar * (LamStar * LamStar⁻¹) := by rw [Matrix.mul_assoc]
      _ = Ustar * (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [hLam_mul_inv]
      _ = Ustar := by rw [Matrix.mul_one]
  have hfirst_sub : firstOrder - Ustar =
      ((A - Astar) * Ustar) * LamStar⁻¹ := by
    calc
      firstOrder - Ustar
          = A * Ustar * LamStar⁻¹ - Astar * Ustar * LamStar⁻¹ := by
              dsimp [firstOrder]
              rw [hAstar_mul_inv]
      _ = ((A - Astar) * Ustar) * LamStar⁻¹ := by
              rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  have hinv_abs_le (k : Fin r) : |(dFun k)⁻¹| ≤ dStar⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hdpos (hδ_le_dFun k)
  have htwo_first_sub :
      twoToInfNorm (((A - Astar) * Ustar) * LamStar⁻¹) ≤
        twoToInfNorm ((A - Astar) * Ustar) * dStar⁻¹ := by
    rw [hLam_inv_eq]
    have h := twoInf_diag_le ((A - Astar) * Ustar) (fun k : Fin r => (dFun k)⁻¹)
      (inv_nonneg.mpr hdpos.le) hinv_abs_le
    simpa [mul_comm] using h
  have hfirst_sub_bound : twoToInfNorm (firstOrder - Ustar) ≤ phi 1 * S := by
    rw [hfirst_sub]
    calc
      twoToInfNorm (((A - Astar) * Ustar) * LamStar⁻¹)
          ≤ twoToInfNorm ((A - Astar) * Ustar) * dStar⁻¹ := htwo_first_sub
      _ ≤ (dStar * phi 1 * S) * dStar⁻¹ := by
        exact mul_le_mul_of_nonneg_right hEU_le (inv_nonneg.mpr hdpos.le)
      _ = phi 1 * S := by
        have hdne : dStar ≠ 0 := ne_of_gt hdpos
        calc
          (dStar * phi 1 * S) * dStar⁻¹ =
              (phi 1 * S) * (dStar * dStar⁻¹) := by ring
          _ = phi 1 * S := by rw [mul_inv_cancel₀ hdne, mul_one]
  have hdecomp : U * sgnH - Ustar =
      (U * sgnH - firstOrder) + (firstOrder - Ustar) := by
    abel
  have hthird : twoToInfNorm (U * sgnH - Ustar) ≤
      twoToInfNorm (U * sgnH - firstOrder) + phi 1 * S := by
    calc
      twoToInfNorm (U * sgnH - Ustar)
          = twoToInfNorm ((U * sgnH - firstOrder) + (firstOrder - Ustar)) := by
        rw [hdecomp]
      _ ≤ twoToInfNorm (U * sgnH - firstOrder) +
            twoToInfNorm (firstOrder - Ustar) :=
        twoInf_add_le _ _
      _ ≤ twoToInfNorm (U * sgnH - firstOrder) + phi 1 * S :=
        add_le_add_right hfirst_sub_bound _
  exact ⟨hUbound, hsecond, hthird⟩
  /- @proof-region region.target-node.session.3d0ecddabe1d8feb end -/

end Statlib.Imported

