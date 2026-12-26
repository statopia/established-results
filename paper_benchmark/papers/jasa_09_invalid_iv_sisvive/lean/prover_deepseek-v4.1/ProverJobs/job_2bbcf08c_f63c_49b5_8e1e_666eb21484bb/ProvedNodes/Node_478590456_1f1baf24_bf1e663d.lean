import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sisvive_profiling_reduction_1f1baf24 : ∀ (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (Y D : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin L) ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_symm : P.transpose = P)
    (hP_idem : P * P = P)
    (hPZ : P * Z = Z)
    (hatD : Fin n → ℝ) (h_hatD : hatD = P.mulVec D)
    (h_hatD_ne : hatD ≠ 0)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q = 1 - projVec hatD)
    (A : Matrix (Fin n) (Fin L) ℝ)
    (hA : A = Q * Z)
    (b0 : Fin n → ℝ)
    (hb0 : b0 = Q.mulVec (P.mulVec Y))
    (alphaHat : Fin L → ℝ) (betaHat : ℝ)
    (h_min : ∀ theta : (Fin L → ℝ) × ℝ,
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (P.mulVec (Y - Z.mulVec alphaHat - betaHat • D)) +
        lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (P.mulVec (Y - Z.mulVec theta.1 - theta.2 • D)) +
        lam * Statlib.HighDim.Vocabulary.l1Norm theta.1),
    ∀ alpha : Fin L → ℝ,
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (b0 - A.mulVec alphaHat) +
        lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (b0 - A.mulVec alpha) +
        lam * Statlib.HighDim.Vocabulary.l1Norm alpha := by
  /- @proof-region region.target-node.session.dd6fbc4adffc38f6 begin -/
  intro n L hn hL Y D Z lam hlam P hP_symm hP_idem hPZ
    hatD h_hatD h_hatD_ne Q hQ A hA b0 hb0 alphaHat betaHat h_min alpha
  let v : Fin n → ℝ := hatD
  let s : ℝ := ∑ i : Fin n, (v i) ^ 2
  have hs_def : s = Statlib.HighDim.Vocabulary.l2NormSq v := by
    simp [s, v, Statlib.HighDim.Vocabulary.l2NormSq]
  have hs_pos : 0 < s := by
    classical
    have hsum_nonneg : 0 ≤ s := by
      apply Finset.sum_nonneg
      intro i hi
      positivity
    by_contra hpos
    have hs_zero : s = 0 := le_antisymm (le_of_not_gt hpos) hsum_nonneg
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i : Fin n => (v i) ^ 2)
      (by intro i hi; positivity)).mp hs_zero
    apply h_hatD_ne
    funext i
    have hsq : (v i) ^ 2 = 0 := hall i (Finset.mem_univ i)
    simpa [v] using (sq_eq_zero_iff.mp hsq)
  have hproj_mulVec : ∀ x : Fin n → ℝ,
      (projVec v).mulVec x = ((∑ j : Fin n, v j * x j) / s) • v := by
    intro x
    let M : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => v i)
    let N : Matrix (Fin 1) (Fin 1) ℝ := M.transpose * M
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => s⁻¹)
    have hNmulB : N * B = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      have hN00 : N 0 0 = s := by
        simp [N, M, s, Matrix.mul_apply, Matrix.transpose_apply, sq]
      simp [B, Matrix.mul_apply, Fin.sum_univ_one, hN00, hs_pos.ne']
    have hNinv : N⁻¹ = B := Matrix.inv_eq_right_inv hNmulB
    have hPmat : projVec v = M * B * M.transpose := by
      change M * N⁻¹ * M.transpose = M * B * M.transpose
      rw [hNinv]
    rw [hPmat]
    ext i
    simp only [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin n, (M * B * M.transpose) i j * x j
          = ∑ j : Fin n, (v i * s⁻¹) * (v j * x j) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [M, B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
              ring
      _ = (v i * s⁻¹) * ∑ j : Fin n, v j * x j := by
              rw [Finset.mul_sum]
      _ = ((∑ j : Fin n, v j * x j) / s) * v i := by
              rw [div_eq_mul_inv]
              ring
  have hQw : ∀ a : Fin L → ℝ,
      Q.mulVec (P.mulVec (Y - Z.mulVec a)) = b0 - A.mulVec a := by
    intro a
    have hPw : P.mulVec (Y - Z.mulVec a) = P.mulVec Y - Z.mulVec a := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPZ]
    rw [hPw, Matrix.mulVec_sub]
    have h1 : Q.mulVec (P.mulVec Y) = b0 := hb0.symm
    have h2 : Q.mulVec (Z.mulVec a) = A.mulVec a := by
      rw [Matrix.mulVec_mulVec, ← hA]
    rw [h1, h2]
  have hnorm_decomp : ∀ (w : Fin n → ℝ) (b : ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq (w - b • v) =
        Statlib.HighDim.Vocabulary.l2NormSq (Q.mulVec w) +
          (((∑ j : Fin n, v j * w j) / s - b) ^ 2 * s) := by
    intro w b
    let c : ℝ := (∑ j : Fin n, v j * w j) / s
    let u : Fin n → ℝ := w - c • v
    have hQw_eq : Q.mulVec w = u := by
      rw [hQ, Matrix.sub_mulVec, Matrix.one_mulVec, hproj_mulVec]
    have hu_orth : ∑ i : Fin n, u i * v i = 0 := by
      calc
        ∑ i : Fin n, u i * v i
            = ∑ i : Fin n, (w i * v i - c * (v i) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                ring
        _ = (∑ i : Fin n, w i * v i) - c * s := by
                rw [Finset.sum_sub_distrib]
                congr 1
                rw [← Finset.mul_sum]
        _ = 0 := by
                have hdot : (∑ i : Fin n, w i * v i) =
                    (∑ i : Fin n, v i * w i) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
                rw [hdot]
                simp only [c]
                field_simp [hs_pos.ne']
                ring
    have hpoint : w - b • v = u + (c - b) • v := by
      ext i
      simp only [u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsum_expand :
        ∑ i : Fin n, (u i + (c - b) * v i) ^ 2 =
          (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * s := by
      calc
        ∑ i : Fin n, (u i + (c - b) * v i) ^ 2
            = ∑ i : Fin n,
                ((u i) ^ 2 + 2 * (c - b) * (u i * v i) +
                  (c - b) ^ 2 * (v i) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = ∑ i : Fin n, (u i) ^ 2 +
              ∑ i : Fin n, 2 * (c - b) * (u i * v i) +
              ∑ i : Fin n, (c - b) ^ 2 * (v i) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = ∑ i : Fin n, (u i) ^ 2 +
              2 * (c - b) * (∑ i : Fin n, u i * v i) +
              (c - b) ^ 2 * (∑ i : Fin n, (v i) ^ 2) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * s := by
                rw [hu_orth]
                simp [s]
    have hl2 : ∀ z : Fin n → ℝ,
        Statlib.HighDim.Vocabulary.l2NormSq z = ∑ i : Fin n, (z i) ^ 2 := by
      intro z
      simp [Statlib.HighDim.Vocabulary.l2NormSq]
    have hfinal_norm :
        Statlib.HighDim.Vocabulary.l2NormSq (w - b • v) =
          Statlib.HighDim.Vocabulary.l2NormSq u + (c - b) ^ 2 * s := by
      calc
        Statlib.HighDim.Vocabulary.l2NormSq (w - b • v)
            = Statlib.HighDim.Vocabulary.l2NormSq (u + (c - b) • v) := by
                rw [hpoint]
        _ = ∑ i : Fin n, (u i + (c - b) * v i) ^ 2 := by
                rw [hl2]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        _ = (∑ i : Fin n, (u i) ^ 2) + (c - b) ^ 2 * s := hsum_expand
        _ = Statlib.HighDim.Vocabulary.l2NormSq u + (c - b) ^ 2 * s := by
                rw [hl2 u]
    rw [hfinal_norm, hQw_eq]
  have hmulP : ∀ (a : Fin L → ℝ) (b : ℝ),
      P.mulVec (Y - Z.mulVec a - b • D) =
        P.mulVec (Y - Z.mulVec a) - b • v := by
    intro a b
    dsimp [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h_hatD]
  let wHat : Fin n → ℝ := P.mulVec (Y - Z.mulVec alphaHat)
  let wAlpha : Fin n → ℝ := P.mulVec (Y - Z.mulVec alpha)
  let cHat : ℝ := (∑ j : Fin n, v j * wHat j) / s
  let cAlpha : ℝ := (∑ j : Fin n, v j * wAlpha j) / s
  have h_act_hat :
      Statlib.HighDim.Vocabulary.l2NormSq
        (P.mulVec (Y - Z.mulVec alphaHat - betaHat • D)) =
      Statlib.HighDim.Vocabulary.l2NormSq (b0 - A.mulVec alphaHat) +
        (cHat - betaHat) ^ 2 * s := by
    rw [hmulP alphaHat betaHat]
    rw [hnorm_decomp wHat betaHat, hQw alphaHat]
  have h_act_alpha :
      Statlib.HighDim.Vocabulary.l2NormSq
        (P.mulVec (Y - Z.mulVec alpha - cAlpha • D)) =
      Statlib.HighDim.Vocabulary.l2NormSq (b0 - A.mulVec alpha) := by
    rw [hmulP alpha cAlpha]
    rw [hnorm_decomp wAlpha cAlpha, hQw alpha]
    simp [cAlpha]
  have h_extra_nonneg :
      0 ≤ (cHat - betaHat) ^ 2 * s := by
    exact mul_nonneg (sq_nonneg _) hs_pos.le
  have h_lhs_le_act :
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (b0 - A.mulVec alphaHat) +
        lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq
          (P.mulVec (Y - Z.mulVec alphaHat - betaHat • D)) +
        lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat := by
    rw [h_act_hat]
    linarith [h_extra_nonneg]
  have h_min_alpha := h_min (alpha, cAlpha)
  rw [h_act_alpha] at h_min_alpha
  exact le_trans h_lhs_le_act h_min_alpha
  /- @proof-region region.target-node.session.dd6fbc4adffc38f6 end -/

end Statlib.Imported

