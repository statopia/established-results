import Statlib.HighDim.Concentration.HansonWright
import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_2441295383_987d8996_88ee6da9
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_4260364031_277dbfad_d03665ac

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21
open Theorem21

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

set_option autoImplicit false in
theorem spectral_alignment_rows_66aeef67 : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ) (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hGap : 0 < eigenGap hr hs lamStar)
    (hSmall : ‖A - Astar‖ / eigenGap hr hs lamStar ≤ (1 : ℝ) / 10),
    let d : ℝ := eigenGap hr hs lamStar
    let t : ℝ := ‖A - Astar‖ / d
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
    let S : Matrix (Fin r) (Fin r) ℝ := matrixSign H
    twoToInf U = twoToInf (U * S) ∧
      twoToInf (U * S - U * H) ≤ (t ^ 2 / (1 - 2 * t)) * twoToInf (U * H) := by
  /- @proof-region region.target-node.session.f06b50d74f584b3a begin -/
  classical
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap hSmall
  dsimp only
  let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
  let V : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
  let H := Uᵀ * V
  let d := eigenGap hr hs lamStar
  let t := ‖A - Astar‖ / d
  change twoToInf U = twoToInf (U * matrixSign H) ∧
    twoToInf (U * matrixSign H - U * H) ≤ (t ^ 2 / (1 - 2 * t)) * twoToInf (U * H)
  have hd : 0 < d := hGap
  have ht : t ≤ (1 : ℝ) / 10 := hSmall
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hd.le
  have hidx : Function.Injective (blockIndex hs : Fin r → Fin n) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    change s + i.val = s + j.val at h
    omega
  have hcols (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ * P = 1) :
      let W : Matrix (Fin n) (Fin r) ℝ := fun i j => P i (blockIndex hs j)
      Wᵀ * W = 1 := by
    dsimp only
    ext i j
    have h := congrFun (congrFun hP (blockIndex hs i)) (blockIndex hs j)
    simpa [Matrix.mul_apply, Matrix.one_apply, hidx.eq_iff] using h
  have hU : Uᵀ * U = 1 := hcols Q hEig.2.1
  have hV : Vᵀ * V = 1 := hcols Qstar hEigStar.2.1
  let sv := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H)
  change twoToInf U = twoToInf (U * (sv.U * sv.Vᵀ)) ∧
    twoToInf (U * (sv.U * sv.Vᵀ) - U * H) ≤ (t ^ 2 / (1 - 2 * t)) * twoToInf (U * H)
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - U * Uᵀ
  let Z := P * V
  let q := t / (1 - t)
  have hProj : ‖Z‖ ≤ q :=
    selected_block_projection_bound_277dbfad n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap hSmall
  have hPform : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPidem : P * P = P := by
    have hUU : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU]
      simp
    simp [P, mul_sub, sub_mul, hUU]
  have hGram : Zᵀ * Z = 1 - Hᵀ * H := by
    unfold Z
    rw [Matrix.transpose_mul, hPform, Matrix.mul_assoc, ← Matrix.mul_assoc P P V, hPidem]
    simp [P, H, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, hV, Matrix.mul_assoc]
  let L := sv.U
  let R := sv.V
  let D := sv.sigma
  have hL : Lᵀ * L = 1 := sv.hU_orth
  have hR : Rᵀ * R = 1 := sv.hV_orth
  have hSVD : H = L * D * Rᵀ := sv.h_eq
  have hDnonneg (j : Fin r) : 0 ≤ D j j := sv.hsigma_nonneg j j
  have hDdiag : D = Matrix.diagonal (fun j => D j j) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq]
    · simpa [Matrix.diagonal, hij] using sv.hsigma_diag i j (fun h => hij (Fin.ext h))
  have hDt : Dᵀ = D := by
    conv_lhs => rw [hDdiag]
    conv_rhs => rw [hDdiag]
    ext i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [Matrix.transpose_apply, Matrix.diagonal, hij, Ne.symm hij]
  have hRR : R * Rᵀ = 1 := Matrix.mul_eq_one_comm.mp hR
  have hLL : L * Lᵀ = 1 := Matrix.mul_eq_one_comm.mp hL
  have hHH : Hᵀ * H = R * (D * D) * Rᵀ := by
    rw [hSVD]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L, hL]
    simp
  have hZrot : (Z * R)ᵀ * (Z * R) = 1 - D * D := by
    calc
      _ = Rᵀ * (Zᵀ * Z) * R := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 - D * D := by
        rw [hGram, hHH, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc, hR, hRR]
        simp [← Matrix.mul_assoc, hR]
  have hOneNorm : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  have hOrthoNorm (W : Matrix (Fin r) (Fin r) ℝ) (hW : Wᵀ * W = 1) : ‖W‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self W
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hW] at h
    have hh : ‖W‖ * ‖W‖ ≤ 1 := h ▸ hOneNorm
    nlinarith [norm_nonneg W]
  have hRnorm := hOrthoNorm R hR
  have hZRnorm : ‖Z * R‖ ≤ q :=
    (Matrix.l2_opNorm_mul Z R).trans <| by
      calc
        ‖Z‖ * ‖R‖ ≤ ‖Z‖ * 1 := mul_le_mul_of_nonneg_left hRnorm (norm_nonneg _)
        _ ≤ q := by simpa using hProj
  have hZgramNorm : ‖(Z * R)ᵀ * (Z * R)‖ ≤ q ^ 2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self]
    simpa [pow_two] using mul_le_mul hZRnorm hZRnorm (norm_nonneg _) ((norm_nonneg _).trans hZRnorm)
  have hDsq (j : Fin r) : (D * D) j j = (D j j) ^ 2 := by
    have he := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => (M * M) j j) hDdiag
    simpa [Matrix.diagonal_mul_diagonal, pow_two] using he
  have hsing (j : Fin r) : 0 ≤ 1 - (D j j) ^ 2 ∧ 1 - (D j j) ^ 2 ≤ q ^ 2 := by
    have he : ((Z * R)ᵀ * (Z * R)) j j = 1 - (D j j) ^ 2 := by
      rw [hZrot]
      change (1 : Matrix (Fin r) (Fin r) ℝ) j j - (D * D) j j = _
      simp [hDsq]
    have hp : 0 ≤ ((Z * R)ᵀ * (Z * R)) j j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hb := Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm ((Z * R)ᵀ * (Z * R)) j j
    rw [abs_of_nonneg hp, he] at hb
    exact ⟨he ▸ hp, hb.trans hZgramNorm⟩
  have ht1 : 0 < 1 - t := by linarith
  have ht2 : 0 < 1 - 2 * t := by linarith
  have hq0 : 0 ≤ q := div_nonneg ht0 ht1.le
  have hq1 : q < 1 := (div_lt_iff₀ ht1).2 (by linarith)
  have hbase : 0 < 1 - q ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < 1 + q by linarith)]
  have hcoeff : q ^ 2 / (1 - q ^ 2) = t ^ 2 / (1 - 2 * t) := by
    dsimp [q]
    field_simp [ht1.ne', ht2.ne']
    <;> ring
  let k : Fin r → ℝ := fun j => (D j j)⁻¹ - 1
  have hDj (j : Fin r) : 1 - q ^ 2 ≤ D j j ∧ D j j ≤ 1 := by
    have hp := hDnonneg j
    have h1 : D j j ≤ 1 := by nlinarith [(hsing j).1]
    refine ⟨?_, h1⟩
    nlinarith [(hsing j).2, mul_nonneg hp (sub_nonneg.mpr h1)]
  have hDpos (j : Fin r) : 0 < D j j := hbase.trans_le (hDj j).1
  have hk (j : Fin r) : 0 ≤ k j ∧ k j ≤ t ^ 2 / (1 - 2 * t) := by
    have hrep : k j = (1 - D j j) / D j j := by
      dsimp [k]
      field_simp [(hDpos j).ne']
    rw [hrep, ← hcoeff]
    refine ⟨div_nonneg (sub_nonneg.mpr (hDj j).2) (hDpos j).le, ?_⟩
    apply (div_le_div_iff₀ (hDpos j) hbase).2
    nlinarith [(hDj j).1]
  let K := R * Matrix.diagonal k * Rᵀ
  have hDiagK : ‖Matrix.diagonal k‖ ≤ t ^ 2 / (1 - 2 * t) := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (sq_nonneg t) ht2.le)).2
    intro j
    simpa [Real.norm_eq_abs, abs_of_nonneg (hk j).1] using (hk j).2
  have hRtNorm : ‖Rᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hRnorm
  have hKnorm : ‖K‖ ≤ t ^ 2 / (1 - 2 * t) := by
    unfold K
    calc
      _ ≤ ‖R * Matrix.diagonal k‖ * ‖Rᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖R * Matrix.diagonal k‖ := by
        simpa using mul_le_mul_of_nonneg_left hRtNorm (norm_nonneg (R * Matrix.diagonal k))
      _ ≤ ‖R‖ * ‖Matrix.diagonal k‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Matrix.diagonal k‖ := by
        simpa using mul_le_mul_of_nonneg_right hRnorm (norm_nonneg (Matrix.diagonal k))
      _ ≤ _ := hDiagK
  have hDK : D * Matrix.diagonal k = 1 - D := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.mul_diagonal]
      change D i i * k i = (1 : Matrix (Fin r) (Fin r) ℝ) i i - D i i
      dsimp [k]
      rw [mul_sub, mul_inv_cancel₀ (hDpos i).ne', mul_one]
      simp
    · rw [Matrix.mul_diagonal]
      change D i j * k j = (1 : Matrix (Fin r) (Fin r) ℝ) i j - D i j
      have hz : D i j = 0 := sv.hsigma_diag i j (fun h => hij (Fin.ext h))
      rw [Matrix.one_apply_ne hij, hz]
      simp
  have hHK : H * K = L * Rᵀ - H := by
    unfold K
    rw [hSVD]
    calc
      _ = L * (D * Matrix.diagonal k) * Rᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᵀ R, hR]
        simp
      _ = _ := by rw [hDK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  let S := L * Rᵀ
  change twoToInf U = twoToInf (U * S) ∧
    twoToInf (U * S - U * H) ≤ (t ^ 2 / (1 - 2 * t)) * twoToInf (U * H)
  have hSS : S * Sᵀ = 1 := by
    dsimp [S]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hR]
    simpa using hLL
  have hRowSq (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
      (M * Mᵀ) i i = ∑ j, (M i j) ^ 2 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hRow (M : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (i : Fin n) :
      rowNorm ((M * W) i) ≤ ‖W‖ * rowNorm (M i) := by
    let x : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm (M i)
    have hnorm (v : Fin r → ℝ) :
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm v‖ = rowNorm v := by
      rw [EuclideanSpace.norm_eq]
      simp [rowNorm, Real.norm_eq_abs, sq_abs]
    have hv : Wᵀ.mulVec x.ofLp = (M * W) i := by
      funext j
      simp [x, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
    have hb := Matrix.l2_opNorm_mulVec Wᵀ x
    rw [hv, hnorm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose] at hb
    change _ ≤ _ * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M i)‖ at hb
    rwa [hnorm] at hb
  constructor
  · unfold twoToInf
    congr 1
    funext i
    unfold rowNorm
    rw [← hRowSq, ← hRowSq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS]
  · have hDiff : U * S - U * H = (U * H) * K := by
      rw [Matrix.mul_assoc, hHK, Matrix.mul_sub]
    rw [hDiff]
    unfold twoToInf
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply ciSup_le
    intro i
    calc
      _ ≤ ‖K‖ * rowNorm ((U * H) i) := hRow (U * H) K i
      _ ≤ (t ^ 2 / (1 - 2 * t)) * rowNorm ((U * H) i) :=
        mul_le_mul_of_nonneg_right hKnorm (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finite.le_ciSup (fun j : Fin n => rowNorm ((U * H) j)) i)
        (div_nonneg (sq_nonneg t) ht2.le)
  /- @proof-region region.target-node.session.f06b50d74f584b3a end -/

end Statlib.Imported

