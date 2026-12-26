import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_1892922766_c31bb23c_1e7bb05f
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3395676756_8c9752a0_5909ced1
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
theorem two_to_inf_norm_sign_comparison_bound_af8481c2 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ))),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let sgnH : Matrix (Fin r) (Fin r) ℝ := matrixSign H
    let firstOrder : Matrix (Fin n) (Fin r) ℝ := A * Ustar * LamStar⁻¹
    0 < dStar →
    twoToInfNorm Astar ≤ gamma * dStar →
    32 * kappa * max gamma (phi gamma) ≤ 1 →
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar →
    twoToInfNorm ((A - Astar) * Ustar) ≤ dStar * phi 1 * twoToInfNorm Ustar →
    twoToInfNorm U ≤
      128 * ((kappa + phi 1) * twoToInfNorm Ustar +
        gamma * twoToInfNorm Astar / dStar) →
    (∀ m : Fin n,
      let Am : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j);
      ∃ (Um : Matrix (Fin n) (Fin r) ℝ) (hm : Am.IsHermitian),
        Um.transpose * Um = 1 ∧
        Am * Um = Um * eigenBlockDiag (sortedEigenvalues Am hm) hsr ∧
        l2VecNorm (fun k : Fin r =>
            ∑ i : Fin n, A i m * (Um * (Um.transpose * Ustar) - Ustar) i k) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma *
              (4 * kappa * twoToInfNorm (U * H) + 6 * twoToInfNorm Ustar)) →
    twoToInfNorm (U * sgnH - firstOrder) ≤
      1024 * (kappa * (kappa + phi 1) * (gamma + phi gamma) * twoToInfNorm Ustar +
        gamma * twoToInfNorm Astar / dStar) := by
  /- @proof-region region.target-node.session.1539781f986f3d7a begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma phi hphi_nonneg hphi_mono
  intro lamStar Ustar LamStar dStar kappa U H sgnH firstOrder
  intro hd hAstar_le hsmall hE_le hEU_le hU_le hpoint
  have hDelta_le_absMin : deltaStar lamStar hr hsr ≤ absEigMin lamStar hsr := by
    unfold deltaStar
    dsimp only
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
  have habsMin_pos : 0 < absEigMin lamStar hsr := lt_of_lt_of_le hd hDelta_le_absMin
  have hMin_le_Max : absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
    let k0 : Fin r := ⟨0, by omega⟩
    let f : Fin r → ℝ := fun k => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
    dsimp only [absEigMin, absEigMax, f]
    exact le_trans (Finite.ciInf_le (fun k : Fin r => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|) k0)
      (Finite.le_ciSup (fun k : Fin r => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|) k0)
  have hDelta_le_absMax : dStar ≤ absEigMax lamStar hsr := by
    dsimp [dStar]
    exact le_trans hDelta_le_absMin hMin_le_Max
  have hkappa_ge_one : 1 ≤ kappa := by
    dsimp only [kappa, kappaOf]
    exact (le_div_iff₀ hd).mpr (by simpa using hDelta_le_absMax)
  let p : ℝ := phi 1
  let q : ℝ := phi gamma
  let K : ℝ := kappa + p
  let B : ℝ := twoToInfNorm Astar
  let S : ℝ := twoToInfNorm Ustar
  let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
  let gammaBar : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm E / dStar
  let M : ℝ := twoToInfNorm (U * H)
  have hp_nonneg : 0 ≤ p := by
    dsimp only [p]
    exact hphi_nonneg 1 (by norm_num)
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]
    exact hphi_nonneg gamma hgamma
  have hkappa_nonneg : 0 ≤ kappa := by linarith
  have hmax_ge_gamma : gamma ≤ max gamma q := le_max_left _ _
  have hmax_ge_q : q ≤ max gamma q := le_max_right _ _
  have hκγ_le : kappa * gamma ≤ 1 / 32 := by
    have h1 : kappa * gamma ≤ kappa * max gamma q :=
      mul_le_mul_of_nonneg_left hmax_ge_gamma hkappa_nonneg
    nlinarith [h1, hsmall]
  have hgamma_le_32 : gamma ≤ 1 / 32 := by
    have hκγ_ge_gamma : gamma ≤ kappa * gamma := by nlinarith [hkappa_ge_one, hgamma]
    linarith
  have hgamma_le_one : gamma ≤ 1 := by linarith
  have hq_le_p : q ≤ p := by
    dsimp only [q, p]
    exact hphi_mono hgamma (by norm_num) hgamma_le_one
  have hκq_le : kappa * q ≤ 1 / 32 := by
    have h1 : kappa * q ≤ kappa * max gamma q :=
      mul_le_mul_of_nonneg_left hmax_ge_q hkappa_nonneg
    nlinarith [h1, hsmall]
  have h16κq : 16 * kappa * q ≤ 1 / 2 := by nlinarith [hκq_le]
  have hκsum_le : kappa * (gamma + q) ≤ 1 / 16 := by
    have hsum : kappa * (gamma + q) = kappa * gamma + kappa * q := by ring
    nlinarith [hsum, hκγ_le, hκq_le]
  have hK_ge_one : 1 ≤ K := by
    dsimp only [K]
    linarith [hkappa_ge_one, hp_nonneg]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hp_le_K : p ≤ K := by
    dsimp only [K]
    linarith [hkappa_nonneg]
  have hκ_le_K : kappa ≤ K := by
    dsimp only [K]
    linarith [hp_nonneg]
  have hgammaBar_le_gamma : gammaBar ≤ gamma := by
    dsimp only [gammaBar, E]
    exact (div_le_iff₀ hd).mpr (by simpa using hE_le)
  have hgammaBar_le_ten : gammaBar ≤ 1 / 10 := by linarith
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have l2VecNorm_eq_norm : ∀ {d : ℕ} (v : Fin d → ℝ),
      l2VecNorm v = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
    intro d v
    have h := Statlib.HighDim.Geometry.l2NormSq_sub_toEuclidean_eq_norm_sq v (0 : Fin d → ℝ)
    have ht0 : Statlib.HighDim.Vocabulary.toEuclidean (0 : Fin d → ℝ) = 0 := by
      ext i
      simp [Statlib.HighDim.Vocabulary.toEuclidean]
    have hs : Statlib.HighDim.Vocabulary.l2NormSq v =
        ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ ^ 2 := by
      simpa [ht0] using h
    dsimp only [l2VecNorm]
    rw [hs, Real.sqrt_sq (norm_nonneg _)]
  have toEuclidean_add : ∀ {d : ℕ} (v w : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.toEuclidean (fun j => v j + w j) =
        Statlib.HighDim.Vocabulary.toEuclidean v + Statlib.HighDim.Vocabulary.toEuclidean w := by
    intro d v w
    ext j
    simp [Statlib.HighDim.Vocabulary.toEuclidean]
  have toEuclidean_sub : ∀ {d : ℕ} (v w : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.toEuclidean (fun j => v j - w j) =
        Statlib.HighDim.Vocabulary.toEuclidean v - Statlib.HighDim.Vocabulary.toEuclidean w := by
    intro d v w
    ext j
    simp [Statlib.HighDim.Vocabulary.toEuclidean]
  have l2VecNorm_add_le : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (fun j => v j + w j) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm, l2VecNorm_eq_norm, toEuclidean_add]
    exact norm_add_le _ _
  have l2VecNorm_sub_le : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (fun j => v j - w j) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm, l2VecNorm_eq_norm, toEuclidean_sub]
    exact norm_sub_le _ _
  have row_le_twoToInfNorm : ∀ {r' : ℕ} (N : Matrix (Fin n) (Fin r') ℝ) (i : Fin n),
      l2VecNorm (fun j => N i j) ≤ twoToInfNorm N := by
    intro r' N i
    dsimp only [twoToInfNorm]
    exact Finite.le_ciSup (fun t : Fin n => l2VecNorm (fun j => N t j)) i
  have twoToInfNorm_le : ∀ {r' : ℕ} (N : Matrix (Fin n) (Fin r') ℝ) (C : ℝ),
      (∀ i : Fin n, l2VecNorm (fun j => N i j) ≤ C) → twoToInfNorm N ≤ C := by
    intro r' N C hC
    dsimp only [twoToInfNorm]
    exact ciSup_le hC
  have twoToInfNorm_add_le : ∀ {r' : ℕ} (M N : Matrix (Fin n) (Fin r') ℝ),
      twoToInfNorm (M + N) ≤ twoToInfNorm M + twoToInfNorm N := by
    intro r' M N
    apply twoToInfNorm_le
    intro i
    have hrow : l2VecNorm (fun j => (M + N) i j) =
        l2VecNorm (fun j => M i j + N i j) := rfl
    rw [hrow]
    exact le_trans (l2VecNorm_add_le _ _)
      (add_le_add (row_le_twoToInfNorm M i) (row_le_twoToInfNorm N i))
  have twoToInfNorm_sub_le : ∀ {r' : ℕ} (M N : Matrix (Fin n) (Fin r') ℝ),
      twoToInfNorm (M - N) ≤ twoToInfNorm M + twoToInfNorm N := by
    intro r' M N
    apply twoToInfNorm_le
    intro i
    have hrow : l2VecNorm (fun j => (M - N) i j) =
        l2VecNorm (fun j => M i j - N i j) := rfl
    rw [hrow]
    exact le_trans (l2VecNorm_sub_le _ _)
      (add_le_add (row_le_twoToInfNorm M i) (row_le_twoToInfNorm N i))
  have row_mul_le : ∀ {k l : ℕ} (v : Fin k → ℝ) (W : Matrix (Fin k) (Fin l) ℝ),
      l2VecNorm (fun j => ∑ i, v i * W i j) ≤
        l2VecNorm v * Statlib.HighDim.MatrixAnalysis.opNorm W := by
    intro k l v W
    let vf : Fin l → ℝ := fun j => ∑ i, v i * W i j
    have hvec : (EuclideanSpace.equiv (Fin l) ℝ).symm
          ((W.transpose).mulVec (Statlib.HighDim.Vocabulary.toEuclidean v).ofLp) =
        Statlib.HighDim.Vocabulary.toEuclidean vf := by
      ext j
      simp [vf, Statlib.HighDim.Vocabulary.toEuclidean, Matrix.mulVec, dotProduct,
        Matrix.transpose, EuclideanSpace.equiv, mul_comm, mul_left_comm, mul_assoc]
    have hmv := Matrix.l2_opNorm_mulVec W.transpose
      (Statlib.HighDim.Vocabulary.toEuclidean v)
    rw [hvec] at hmv
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 W.transpose,
      Statlib.HighDim.MatrixAnalysis.opNorm_transpose] at hmv
    rw [l2VecNorm_eq_norm vf, l2VecNorm_eq_norm v]
    rw [mul_comm (Statlib.HighDim.MatrixAnalysis.opNorm W)] at hmv
    exact hmv
  have twoToInfNorm_nonneg : ∀ {r' : ℕ} (N : Matrix (Fin n) (Fin r') ℝ),
      0 ≤ twoToInfNorm N := by
    intro r' N
    let i0 : Fin n := ⟨0, by omega⟩
    have h1 := row_le_twoToInfNorm N i0
    have h2 : 0 ≤ l2VecNorm (fun j : Fin r' => N i0 j) := by
      dsimp only [l2VecNorm]
      exact Real.sqrt_nonneg _
    linarith
  have hS_nonneg : 0 ≤ S := by
    dsimp only [S]
    exact twoToInfNorm_nonneg Ustar
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    exact twoToInfNorm_nonneg Astar
  have hQ_bound : twoToInfNorm (U * H - firstOrder) ≤
      690 * kappa * (kappa + p) * (gamma + q) * S + 48 * gamma * B / dStar :=
    q_uh_first_order_bound_8c9752a0 n r s hr hsr A Astar hA hAstar
      gamma hgamma phi hphi_nonneg hphi_mono hd hAstar_le hsmall hE_le hEU_le hpoint
  have hB1 := PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
    n r s hr hsr A Astar hA hAstar hd
  have hgammaBar_lt_one : gammaBar < 1 := by
    linarith [hgammaBar_le_gamma, hgamma_le_32]
  have hB1p := hB1.2.1 hgammaBar_lt_one
  have opNorm_nonneg : ∀ {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℝ),
      0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm N := by
    intro a b N
    exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg N
  have hgammaBar_nonneg : 0 ≤ gammaBar := by
    dsimp only [gammaBar]
    exact div_nonneg (by
      dsimp only [E]
      exact opNorm_nonneg (A - Astar)) (le_of_lt hd)
  have hsqrt_le_ratio : Real.sqrt
      (Statlib.HighDim.MatrixAnalysis.opNorm (H - sgnH)) ≤
      gammaBar / (1 - gammaBar) := by
    exact le_trans hB1p.1 (le_trans hB1p.2.1 hB1p.2.2.1)
  have hden_pos : 0 < 1 - gammaBar := by linarith
  have hratio_le_twoGamma : gammaBar / (1 - gammaBar) ≤ 2 * gamma := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [hgammaBar_le_gamma, hgammaBar_nonneg, hgamma]
  have hsqrt_le_twoGamma : Real.sqrt
      (Statlib.HighDim.MatrixAnalysis.opNorm (H - sgnH)) ≤ 2 * gamma :=
    le_trans hsqrt_le_ratio hratio_le_twoGamma
  have hopHminusSgn_nonneg : 0 ≤
      Statlib.HighDim.MatrixAnalysis.opNorm (H - sgnH) := opNorm_nonneg (H - sgnH)
  have hopHminusSgn_le : Statlib.HighDim.MatrixAnalysis.opNorm (H - sgnH) ≤
      4 * gamma ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_twoGamma 2
    rw [Real.sq_sqrt hopHminusSgn_nonneg, mul_pow] at hsq
    norm_num at hsq
    exact hsq
  have twoToInfNorm_mul_le : ∀ {k : ℕ}
      (L : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin k) (Fin r) ℝ),
      twoToInfNorm (L * W) ≤
        twoToInfNorm L * Statlib.HighDim.MatrixAnalysis.opNorm W := by
    intro k L W
    apply twoToInfNorm_le
    intro i
    have h := row_mul_le (fun t : Fin k => L i t) W
    have hrow : l2VecNorm (fun j : Fin r => (L * W) i j) =
        l2VecNorm (fun j : Fin r => ∑ t : Fin k, L i t * W t j) := rfl
    rw [hrow]
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (row_le_twoToInfNorm L i) (opNorm_nonneg W)
  have twoToInfNorm_neg : ∀ {r' : ℕ} (N : Matrix (Fin n) (Fin r') ℝ),
      twoToInfNorm (-N) = twoToInfNorm N := by
    intro r' N
    have hrow_neg : ∀ i : Fin n,
        l2VecNorm (fun j : Fin r' => (-N) i j) =
        l2VecNorm (fun j : Fin r' => N i j) := by
      intro i
      have hto : Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin r' => (-N) i j) =
          - Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin r' => N i j) := by
        ext j
        simp [Statlib.HighDim.Vocabulary.toEuclidean]
      rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm, hto]
      exact norm_neg _
    apply le_antisymm
    · apply twoToInfNorm_le
      intro i
      rw [hrow_neg i]
      exact row_le_twoToInfNorm N i
    · apply twoToInfNorm_le
      intro i
      have h := row_le_twoToInfNorm (-N) i
      rw [hrow_neg i] at h
      exact h
  have hU_bound' : twoToInfNorm U ≤ 128 * (K * S + gamma * B / dStar) := by
    simpa [K, S, B, p] using hU_le
  have hP_eq_neg : twoToInfNorm (U * (sgnH - H)) =
      twoToInfNorm (U * (H - sgnH)) := by
    have hmat : sgnH - H = -(H - sgnH) := by abel
    rw [hmat, Matrix.mul_neg, twoToInfNorm_neg]
  have hP_bound : twoToInfNorm (U * (sgnH - H)) ≤
      16 * kappa * K * (gamma + q) * S + (1 / 2) * (gamma * B / dStar) := by
    rw [hP_eq_neg]
    have hgamma_sq_nonneg : 0 ≤ gamma ^ 2 := sq_nonneg gamma
    have h4_nonneg : 0 ≤ 4 * gamma ^ 2 := mul_nonneg (by norm_num) hgamma_sq_nonneg
    have hKS_nonneg : 0 ≤ K * S :=
      mul_nonneg (by linarith [hK_ge_one]) hS_nonneg
    have hD_nonneg : 0 ≤ gamma * B / dStar :=
      div_nonneg (mul_nonneg hgamma hB_nonneg) (le_of_lt hd)
    have h512γ_le16 : 512 * gamma ≤ 16 := by linarith [hgamma_le_32]
    have h512γ2_le16γ : 512 * gamma ^ 2 ≤ 16 * gamma := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h512γ_le16 hgamma
    have h512γ2_le_half : 512 * gamma ^ 2 ≤ 1 / 2 := by
      linarith [h512γ2_le16γ, hgamma_le_32]
    have hterm1 : 128 * (K * S) * (4 * gamma ^ 2) ≤
        16 * kappa * K * (gamma + q) * S := by
      have hEq : 128 * (K * S) * (4 * gamma ^ 2) = (512 * gamma ^ 2) * (K * S) := by ring
      rw [hEq]
      have hstep1 := mul_le_mul_of_nonneg_right h512γ2_le16γ hKS_nonneg
      have hstep2 : (16 * gamma) * (K * S) ≤ (16 * K * S) * (gamma + q) := by
        have h16K_nonneg : 0 ≤ 16 * K :=
          mul_nonneg (by norm_num) (by linarith [hK_ge_one])
        have hA_nonneg : 0 ≤ 16 * K * S := mul_nonneg h16K_nonneg hS_nonneg
        have hEq2 : (16 * gamma) * (K * S) = (16 * K * S) * gamma := by ring
        rw [hEq2]
        exact mul_le_mul_of_nonneg_left (by linarith) hA_nonneg
      have h16K_nonneg2 : 0 ≤ 16 * K :=
        mul_nonneg (by norm_num) (by linarith [hK_ge_one])
      have hAq_nonneg : 0 ≤ (16 * K * S) * (gamma + q) :=
        mul_nonneg (mul_nonneg h16K_nonneg2 hS_nonneg)
          (by linarith [hgamma, hq_nonneg])
      have hstep3 : (16 * K * S) * (gamma + q) ≤
          ((16 * K * S) * (gamma + q)) * kappa :=
        le_mul_of_one_le_right hAq_nonneg hkappa_ge_one
      have hEq3 : ((16 * K * S) * (gamma + q)) * kappa =
          16 * kappa * K * (gamma + q) * S := by ring
      exact le_trans hstep1 (le_trans hstep2 (by rwa [hEq3] at hstep3))
    have hterm2 : 128 * (gamma * B / dStar) * (4 * gamma ^ 2) ≤
        (1 / 2) * (gamma * B / dStar) := by
      have hEq : 128 * (gamma * B / dStar) * (4 * gamma ^ 2) =
          (512 * gamma ^ 2) * (gamma * B / dStar) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right h512γ2_le_half hD_nonneg
    calc
      twoToInfNorm (U * (H - sgnH))
          ≤ twoToInfNorm U * Statlib.HighDim.MatrixAnalysis.opNorm (H - sgnH) :=
            twoToInfNorm_mul_le U (H - sgnH)
      _ ≤ twoToInfNorm U * (4 * gamma ^ 2) :=
            mul_le_mul_of_nonneg_left hopHminusSgn_le (twoToInfNorm_nonneg U)
      _ ≤ 128 * (K * S + gamma * B / dStar) * (4 * gamma ^ 2) :=
            mul_le_mul_of_nonneg_right hU_bound' h4_nonneg
      _ = 128 * (K * S) * (4 * gamma ^ 2) +
            128 * (gamma * B / dStar) * (4 * gamma ^ 2) := by
            rw [mul_add, add_mul]
      _ ≤ 16 * kappa * K * (gamma + q) * S +
            (1 / 2) * (gamma * B / dStar) := add_le_add hterm1 hterm2
  have hdecomp : U * sgnH - firstOrder =
      (U * H - firstOrder) + U * (sgnH - H) := by
    rw [Matrix.mul_sub]
    abel
  have htri : twoToInfNorm (U * sgnH - firstOrder) ≤
      twoToInfNorm (U * H - firstOrder) +
        twoToInfNorm (U * (sgnH - H)) := by
    rw [hdecomp]
    exact twoToInfNorm_add_le _ _
  let Aterm : ℝ := kappa * (kappa + p) * (gamma + q) * S
  let Dterm : ℝ := gamma * B / dStar
  have hκp_nonneg : 0 ≤ kappa * (kappa + p) := by
    exact mul_nonneg (by linarith [hkappa_ge_one])
      (by linarith [hkappa_ge_one, hp_nonneg])
  have hκpγ_nonneg : 0 ≤ kappa * (kappa + p) * (gamma + q) :=
    mul_nonneg hκp_nonneg (by linarith [hgamma, hq_nonneg])
  have hAterm_nonneg : 0 ≤ Aterm := by
    dsimp only [Aterm]
    exact mul_nonneg hκpγ_nonneg hS_nonneg
  have hDterm_nonneg : 0 ≤ Dterm := by
    dsimp only [Dterm]
    exact div_nonneg (mul_nonneg hgamma hB_nonneg) (le_of_lt hd)
  have hQ' : twoToInfNorm (U * H - firstOrder) ≤
      690 * Aterm + 48 * Dterm := by
    have hEq : 690 * kappa * (kappa + p) * (gamma + q) * S +
          48 * gamma * B / dStar = 690 * Aterm + 48 * Dterm := by
      dsimp only [Aterm, Dterm]
      ring
    exact le_trans hQ_bound (le_of_eq hEq)
  have hP' : twoToInfNorm (U * (sgnH - H)) ≤
      16 * Aterm + (1 / 2) * Dterm := by
    have hEq : 16 * kappa * K * (gamma + q) * S +
          (1 / 2) * (gamma * B / dStar) = 16 * Aterm + (1 / 2) * Dterm := by
      dsimp only [Aterm, Dterm, K]
      ring
    exact le_trans hP_bound (le_of_eq hEq)
  have hQP : twoToInfNorm (U * H - firstOrder) +
      twoToInfNorm (U * (sgnH - H)) ≤
      690 * Aterm + 48 * Dterm + (16 * Aterm + (1 / 2) * Dterm) :=
    add_le_add hQ' hP'
  have hfinal_arith : 690 * Aterm + 48 * Dterm +
      (16 * Aterm + (1 / 2) * Dterm) ≤ 1024 * (Aterm + Dterm) := by
    linarith [hAterm_nonneg, hDterm_nonneg]
  have hresult : twoToInfNorm (U * sgnH - firstOrder) ≤
      1024 * (Aterm + Dterm) :=
    le_trans htri (le_trans hQP hfinal_arith)
  simpa [Aterm, Dterm] using hresult
  /- @proof-region region.target-node.session.1539781f986f3d7a end -/

end Statlib.Imported

