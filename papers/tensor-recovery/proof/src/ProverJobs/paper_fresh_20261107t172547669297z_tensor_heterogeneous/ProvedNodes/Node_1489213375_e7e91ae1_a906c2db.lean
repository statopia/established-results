import Statlib.HighDim.MatrixAnalysis.FenchelDualNuclearNormProx
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SVDFoundation
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3652286582_c38ffb49_52633c0a
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3843288066_6bff06ae_9c94a68a
open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open scoped Matrix.Norms.L2Operator
open scoped Matrix.NormedAddCommGroup

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1489213375_e7e91ae1 : ∀ (m n : ℕ)
    (M : Matrix (Fin m) (Fin n) ℝ),
    Statlib.HighDim.MatrixAnalysis.opNorm
        (Statlib.HighDim.MatrixAnalysis.svdPosU
            (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)) *
          (Statlib.HighDim.MatrixAnalysis.svdPosV
            (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M))).transpose) ≤ 1 ∧
      Statlib.HighDim.MatrixAnalysis.traceInner
          (Statlib.HighDim.MatrixAnalysis.svdPosU
              (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)) *
            (Statlib.HighDim.MatrixAnalysis.svdPosV
              (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M))).transpose) M
        = Statlib.HighDim.Vocabulary.nuclearNorm M ∧
      (∀ (p : ℕ) (U : Matrix (Fin m) (Fin p) ℝ),
          Matrix.transpose U * M = 0 →
          Matrix.transpose U *
            (Statlib.HighDim.MatrixAnalysis.svdPosU
                (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)) *
              (Statlib.HighDim.MatrixAnalysis.svdPosV
                (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M))).transpose)
          = 0) ∧
      (∀ (q : ℕ) (V : Matrix (Fin n) (Fin q) ℝ),
          M * V = 0 →
          (Statlib.HighDim.MatrixAnalysis.svdPosU
              (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)) *
            (Statlib.HighDim.MatrixAnalysis.svdPosV
              (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M))).transpose) *
            V
          = 0) := by
  /- @proof-region region.target-node.session.4eebcbcf319403f0 begin -/
  intro m n M
  classical
  set s := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M) with hs
  set Ub := Statlib.HighDim.MatrixAnalysis.svdPosU s with hUb
  set Vb := Statlib.HighDim.MatrixAnalysis.svdPosV s with hVb
  obtain ⟨sU, sV, ssigma, hsUU, hsVV, hsdiag, hsnn, hsdec⟩ := s
  let I := { k : Fin (Nat.min m n) // 0 < ssigma (Fin.castLE (Nat.min_le_left m n) k) (Fin.castLE (Nat.min_le_right m n) k) }
  have hUdef : Ub = sU.submatrix id (fun k => Fin.castLE (Nat.min_le_left m n) k.1) := by
    rw [hUb]; rfl
  have hVdef : Vb = sV.submatrix id (fun k => Fin.castLE (Nat.min_le_right m n) k.1) := by
    rw [hVb]; rfl
  have hId_norm : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by
    have h : ‖(1 : Matrix I I ℝ)‖ = ‖(1 : Matrix I I ℝ)‖ * ‖(1 : Matrix I I ℝ)‖ := by
      have key := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℝ)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_one, one_mul] at key
      exact key
    have h2 : ‖(1 : Matrix I I ℝ)‖ * (1 - ‖(1 : Matrix I I ℝ)‖) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp h2 with h0 | h1
    · have hnn := norm_nonneg (1 : Matrix I I ℝ); linarith
    · linarith
  have hUo : Ub.transpose * Ub = 1 := by
    rw [hUdef, Matrix.transpose_submatrix]
    rw [← Matrix.submatrix_mul sU.transpose sU (fun k : I => Fin.castLE (Nat.min_le_left m n) k.1) id (fun k : I => Fin.castLE (Nat.min_le_left m n) k.1) Function.bijective_id]
    rw [hsUU]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hf : (fun k : I => Fin.castLE (Nat.min_le_left m n) k.1) i ≠ (fun k : I => Fin.castLE (Nat.min_le_left m n) k.1) j := by
        intro hh; exact hij (Subtype.ext (Fin.castLE_injective (Nat.min_le_left m n) hh))
      rw [if_neg hf, if_neg hij]
  have hVo : Vb.transpose * Vb = 1 := by
    rw [hVdef, Matrix.transpose_submatrix]
    rw [← Matrix.submatrix_mul sV.transpose sV (fun k : I => Fin.castLE (Nat.min_le_right m n) k.1) id (fun k : I => Fin.castLE (Nat.min_le_right m n) k.1) Function.bijective_id]
    rw [hsVV]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hf : (fun k : I => Fin.castLE (Nat.min_le_right m n) k.1) i ≠ (fun k : I => Fin.castLE (Nat.min_le_right m n) k.1) j := by
        intro hh; exact hij (Subtype.ext (Fin.castLE_injective (Nat.min_le_right m n) hh))
      rw [if_neg hf, if_neg hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let r : ℕ := Fintype.card I
    let φ : Fin r → I := ⇑(Fintype.equivFin I).symm
    have hφinj : Function.Injective φ := (Fintype.equivFin I).symm.injective
    have hφbij : Function.Bijective φ := (Fintype.equivFin I).symm.bijective
    let U' : Matrix (Fin m) (Fin r) ℝ := Ub.submatrix id φ
    let V' : Matrix (Fin n) (Fin r) ℝ := Vb.submatrix id φ
    have hUorth : U'.transpose * U' = 1 := by
      rw [Matrix.transpose_submatrix]
      rw [← Matrix.submatrix_mul Ub.transpose Ub φ id φ Function.bijective_id, hUo]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (hφinj h)), if_neg hab]
    have hVorth : V'.transpose * V' = 1 := by
      rw [Matrix.transpose_submatrix]
      rw [← Matrix.submatrix_mul Vb.transpose Vb φ id φ Function.bijective_id, hVo]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (hφinj h)), if_neg hab]
    have hprod : U' * V'.transpose = Ub * Vb.transpose := by
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul Ub Vb.transpose id φ id hφbij, Matrix.submatrix_id_id]
    have h0op : Statlib.HighDim.MatrixAnalysis.opNorm (0 : Matrix (Fin m) (Fin n) ℝ) ≤ 1 := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]; simp
    have hmain := statopia_math_node_3652286582_c38ffb49 m n r U' V' (0 : Matrix (Fin m) (Fin n) ℝ) hUorth hVorth (by rw [Matrix.mul_zero]) (by rw [Matrix.zero_mul]) h0op
    rw [hprod, add_zero] at hmain
    exact hmain
  · rw [hUb, hVb, hs]
    rw [Statlib.HighDim.MatrixAnalysis.nuclearNorm_eq_svd_singularValue_sum M]
    exact statopia_math_node_3843288066_6bff06ae m n M
  · intro p U' hU'
    have hM : U'.transpose * M * sV = 0 := by
      rw [hU', Matrix.zero_mul]
    have h1 : U'.transpose * sU * ssigma = 0 := by
      rw [← hM, hsdec]
      simp only [Matrix.mul_assoc, hsVV, Matrix.mul_one]
    have hUt : U'.transpose * Ub = 0 := by
      ext a i
      rw [Matrix.mul_apply]
      have hsummand : ∀ k : Fin m, U'.transpose a k * Ub k i = U'.transpose a k * sU k (Fin.castLE (Nat.min_le_left m n) i.1) := by
        intro k
        rw [hUdef, Matrix.submatrix_apply]
        rfl
      rw [Finset.sum_congr rfl (fun k _ => hsummand k), ← Matrix.mul_apply]
      have hentry : (U'.transpose * sU * ssigma) a (Fin.castLE (Nat.min_le_right m n) i.1) = 0 := by
        rw [h1]; simp
      have hmul : (U'.transpose * sU * ssigma) a (Fin.castLE (Nat.min_le_right m n) i.1)
          = (U'.transpose * sU) a (Fin.castLE (Nat.min_le_left m n) i.1) * ssigma (Fin.castLE (Nat.min_le_left m n) i.1) (Fin.castLE (Nat.min_le_right m n) i.1) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE (Nat.min_le_left m n) i.1)]
        · intro j _ hj
          rw [hsdiag _ _ (by intro hval; exact hj (Fin.ext (by rw [hval]; rfl)))]
          simp
        · intro hnotin; exact absurd (Finset.mem_univ _) hnotin
      rw [hmul] at hentry
      rcases mul_eq_zero.mp hentry with hz | hX
      · exact hz
      · exact absurd hX (ne_of_gt i.2)
    rw [← Matrix.mul_assoc, hUt, Matrix.zero_mul]
  · intro q V' hV'
    have h1 : ssigma * (sV.transpose * V') = 0 := by
      have h0 : sU * (ssigma * (sV.transpose * V')) = 0 := by
        rw [← hV', hsdec, Matrix.mul_assoc, Matrix.mul_assoc]
      have h2 := congrArg (fun W => sU.transpose * W) h0
      simp only [Matrix.mul_zero] at h2
      rwa [← Matrix.mul_assoc, hsUU, Matrix.one_mul] at h2
    have hVt : Vb.transpose * V' = 0 := by
      ext i b
      rw [Matrix.mul_apply]
      have hsummand : ∀ j : Fin n, Vb.transpose i j = sV.transpose (Fin.castLE (Nat.min_le_right m n) i.1) j := by
        intro j
        rw [Matrix.transpose_apply, hVdef, Matrix.submatrix_apply]
        rfl
      rw [Finset.sum_congr rfl (fun j _ => by rw [hsummand j]), ← Matrix.mul_apply]
      have hentry : (ssigma * (sV.transpose * V')) (Fin.castLE (Nat.min_le_left m n) i.1) b = 0 := by
        rw [h1]; simp
      have hmul : (ssigma * (sV.transpose * V')) (Fin.castLE (Nat.min_le_left m n) i.1) b
          = ssigma (Fin.castLE (Nat.min_le_left m n) i.1) (Fin.castLE (Nat.min_le_right m n) i.1) * (sV.transpose * V') (Fin.castLE (Nat.min_le_right m n) i.1) b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE (Nat.min_le_right m n) i.1)]
        · intro j _ hj
          rw [hsdiag _ _ (by intro hval; exact hj (Fin.ext (by rw [← hval]; rfl)))]
          simp
        · intro hnotin; exact absurd (Finset.mem_univ _) hnotin
      rw [hmul] at hentry
      rcases mul_eq_zero.mp hentry with hz | hX
      · exact absurd hz (ne_of_gt i.2)
      · exact hX
    rw [Matrix.mul_assoc, hVt, Matrix.mul_zero]
  /- @proof-region region.target-node.session.4eebcbcf319403f0 end -/

end Statlib.Imported
