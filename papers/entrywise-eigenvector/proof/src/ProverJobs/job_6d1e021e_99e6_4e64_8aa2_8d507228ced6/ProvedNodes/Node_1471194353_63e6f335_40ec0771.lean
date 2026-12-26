import Statlib.HighDim.MatrixAnalysis.KyFan
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

import Statlib.HighDim.MatrixAnalysis.SingularValueProperties
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties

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
theorem statopia_math_node_1471194353_63e6f335 : ∀ (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (X Y : Matrix (Fin n) (Fin r) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1),
    let thetaMax : ℝ := Real.arccos
      (Statlib.HighDim.MatrixAnalysis.singularValues (Xᵀ * Y)
        ⟨r - 1, by rw [Nat.min_self]; omega⟩)
    ‖X * Xᵀ - Y * Yᵀ‖ = Real.sin thetaMax := by
  /- @proof-region region.external.5f87b2c830b0056c2f23c65cc3cb52e0 begin -/
  classical
  intro n r hr hrn X Y hX hY
  dsimp only
  let C := Xᵀ * Y
  let j : Fin (min r r) := ⟨r - 1, by rw [Nat.min_self]; omega⟩
  let c := Statlib.HighDim.MatrixAnalysis.singularValues C j
  change ‖X * Xᵀ - Y * Yᵀ‖ = Real.sin (Real.arccos c)
  let P := X * Xᵀ
  let Q := Y * Yᵀ
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX, Matrix.one_mul]
  have hQQ : Q * Q = Q := by
    dsimp [Q]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hY, Matrix.one_mul]
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hQt : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
  have hlast (i : Fin (min r r)) : j ≤ i → j = i := by
    intro hi
    apply Fin.ext
    have hib : i.val < r := lt_of_lt_of_eq i.isLt (Nat.min_self r)
    change r - 1 ≤ i.val at hi
    change r - 1 = i.val
    omega
  have hmin (i : Fin (min r r)) : c ≤ Statlib.HighDim.MatrixAnalysis.singularValues C i := by
    apply Statlib.HighDim.MatrixAnalysis.singularValues_antitone
    exact le_of_not_gt fun h => (ne_of_lt h) (hlast i h.le)
  have htrans {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose] using Matrix.l2_opNorm_conjTranspose A
  have hgram {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
    simpa [Matrix.conjTranspose, pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self A
  let A := (1 - Q) * X
  let B := (1 - P) * Y
  have hAtA : Aᵀ * A = 1 - C * Cᵀ := by
    have hE : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hQt,
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q), hE, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hX]
    dsimp [Q, C]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hBtB : Bᵀ * B = 1 - Cᵀ * C := by
    have hE : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPt,
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), hE, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hY]
    dsimp [P, C]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  letI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨s, hs⟩ := Statlib.HighDim.MatrixAnalysis.sorted_svd_exists r C
  let j' : Fin r := ⟨r - 1, by omega⟩
  have hsmin (i : Fin r) : s.sigma j' j' ≤ s.sigma i i := by
    rw [hs, hs, ← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary,
      ← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary]
    exact hmin _
  have hsc : s.sigma j' j' = c := by
    rw [hs, ← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary]
    rfl
  rw [Real.sin_arccos]
  change ‖P - Q‖ = √(1 - c ^ 2)
  rcases s with ⟨U, V, S, hU, hV, hS, hSn, hC⟩
  change ∀ i : Fin r, S j' j' ≤ S i i at hsmin
  change S j' j' = c at hsc
  clear hs
  let d : Fin r → ℝ := fun i => S i i
  have hd : S = Matrix.diagonal d := by
    ext i k
    by_cases e : i = k
    · subst k
      simp [d]
    · rw [hS i k (fun hh => e (Fin.ext hh))]
      simp [Matrix.diagonal, e]
  have hSt : Sᵀ = S := by
    rw [hd]
    ext i k
    by_cases e : i = k
    · subst k
      rfl
    · simp [Matrix.diagonal, e, Ne.symm e]
  have hUU := Statlib.HighDim.MatrixAnalysis.orth_square_mul_transpose U hU
  have hVV := Statlib.HighDim.MatrixAnalysis.orth_square_mul_transpose V hV
  have hD : 1 - S * S = Matrix.diagonal (fun i => 1 - d i ^ 2) := by
    rw [hd, Matrix.diagonal_mul_diagonal]
    ext i k
    by_cases e : i = k
    · subst k
      simp [pow_two]
    · simp [Matrix.diagonal, e]
  have hGA : Aᵀ * A = U * (1 - S * S) * Uᵀ := by
    rw [hAtA, hC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSt]
    have he : (U * S * Vᵀ) * (V * (S * Uᵀ)) = U * (S * S) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
    rw [he]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUU]
  have hGB : Bᵀ * B = V * (1 - S * S) * Vᵀ := by
    rw [hBtB, hC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSt]
    have he : (V * (S * Uᵀ)) * (U * S * Vᵀ) = V * (S * S) * Vᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
    rw [he, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hVV]
  have hOne : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
    have he : (1 : Matrix (Fin r) (Fin r) ℝ) = Matrix.diagonal (fun _ => 1) := by
      ext i k
      simp [Matrix.one_apply, Matrix.diagonal]
    rw [he, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have hframe {m : ℕ} (T : Matrix (Fin m) (Fin r) ℝ) (ht : Tᵀ * T = 1) : ‖T‖ ≤ 1 := by
    have hb := hgram T
    rw [ht] at hb
    nlinarith [norm_nonneg T]
  have hconj (T M : Matrix (Fin r) (Fin r) ℝ) (ht : Tᵀ * T = 1) : ‖T * M * Tᵀ‖ = ‖M‖ := by
    have hT := hframe T ht
    have hTt : ‖Tᵀ‖ ≤ 1 := by rwa [htrans]
    have hb (N : Matrix (Fin r) (Fin r) ℝ) : ‖T * N * Tᵀ‖ ≤ ‖N‖ := by
      calc
        ‖T * N * Tᵀ‖ ≤ ‖T * N‖ * ‖Tᵀ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖T * N‖ := by simpa using mul_le_mul_of_nonneg_left hTt (norm_nonneg (T * N))
        _ ≤ ‖T‖ * ‖N‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖N‖ := by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg N)
    have hc (N : Matrix (Fin r) (Fin r) ℝ) : ‖Tᵀ * N * T‖ ≤ ‖N‖ := by
      calc
        ‖Tᵀ * N * T‖ ≤ ‖Tᵀ * N‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Tᵀ * N‖ := by simpa using mul_le_mul_of_nonneg_left hT (norm_nonneg (Tᵀ * N))
        _ ≤ ‖Tᵀ‖ * ‖N‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖N‖ := by simpa using mul_le_mul_of_nonneg_right hTt (norm_nonneg N)
    refine le_antisymm (hb M) ?_
    have hh := hc (T * M * Tᵀ)
    rwa [← Matrix.mul_assoc Tᵀ (T * M), ← Matrix.mul_assoc Tᵀ T, ht, Matrix.one_mul,
      Matrix.mul_assoc M, ht, Matrix.mul_one] at hh
  have hdd (i : Fin r) : 0 ≤ 1 - d i ^ 2 := by
    have hp : (1 - S * S).PosSemidef := by
      have he : (Uᵀ * Aᵀ) * (A * U) = 1 - S * S := by
        rw [← Matrix.mul_assoc (Uᵀ * Aᵀ), Matrix.mul_assoc Uᵀ Aᵀ A, hGA]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, Matrix.mul_one]
      rw [← he]
      simpa [Matrix.conjTranspose, Matrix.transpose_mul] using
        Matrix.posSemidef_conjTranspose_mul_self (A * U)
    rw [hD] at hp
    simpa using (hp.diag_nonneg (i := i))
  have hc0 : 0 ≤ c := hsc ▸ hSn j' j'
  have hdc : d j' = c := hsc
  have hdiag : ‖1 - S * S‖ = 1 - c ^ 2 := by
    rw [hD, Matrix.l2_opNorm_diagonal]
    have hn (i : Fin r) : ‖(1 - d i ^ 2 : ℝ)‖ = 1 - d i ^ 2 := by
      exact abs_of_nonneg (hdd i)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hdc ▸ hdd j')).2 fun i => ?_) ?_
    · rw [hn]
      have hh : c ≤ d i := hsc ▸ hsmin i
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (hSn i i) hc0)]
    · have hh := norm_le_pi_norm (fun i => 1 - d i ^ 2) j'
      rwa [hn, hdc] at hh
  have hAn : ‖A‖ ^ 2 = 1 - c ^ 2 := by rw [← hgram, hGA, hconj U _ hU, hdiag]
  have hBn : ‖B‖ ^ 2 = 1 - c ^ 2 := by rw [← hgram, hGB, hconj V _ hV, hdiag]
  let t := √(1 - c ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (hdc ▸ hdd j')
  have hAeq : ‖A‖ = t := by nlinarith [norm_nonneg A]
  have hBeq : ‖B‖ = t := by nlinarith [norm_nonneg B]
  have hx : ‖X‖ ≤ 1 := hframe X hX
  have hy : ‖Y‖ ≤ 1 := hframe Y hY
  change ‖P - Q‖ = t
  apply le_antisymm
  · let L := (1 - Q) * P
    let R := Q * (1 - P)
    have hL : L = A * Xᵀ := by simp only [L, P, A, Matrix.mul_assoc]
    have hR : R = Y * Bᵀ := by
      simp only [R, Q, B, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        hPt, Matrix.mul_assoc]
    have hLn : ‖L‖ ≤ t := calc
      ‖L‖ = ‖A * Xᵀ‖ := congrArg norm hL
      _ ≤ ‖A‖ * ‖Xᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ t := by rw [hAeq, htrans]; simpa using mul_le_mul_of_nonneg_left hx ht
    have hRn : ‖R‖ ≤ t := calc
      ‖R‖ = ‖Y * Bᵀ‖ := congrArg norm hR
      _ ≤ ‖Y‖ * ‖Bᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ t := by rw [htrans, hBeq]; simpa using mul_le_mul_of_nonneg_right hy ht
    have hLR : P - Q = L - R := by
      dsimp [L, R]
      rw [sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      abel
    have hLP : L * P = L := by simp only [L, Matrix.mul_assoc, hPP]
    have hRP : R * (1 - P) = R := by
      have he : (1 - P) * (1 - P) = 1 - P := by
        rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
      simp only [R, Matrix.mul_assoc, he]
    have hPQzero : Pᵀ * (1 - P) = 0 := by rw [hPt, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hLRzero : Lᵀ * R = 0 := by
      have he : (1 - Q) * (Q * (1 - P)) = 0 := by
        rw [← Matrix.mul_assoc, sub_mul, Matrix.one_mul, hQQ, sub_self, zero_mul]
      simp only [L, R, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPt,
        hQt, Matrix.mul_assoc, he, Matrix.mul_zero]
    let F := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
    have hForth (M N : Matrix (Fin n) (Fin n) ℝ) (hm : Mᵀ * N = 0)
        (z : EuclideanSpace ℝ (Fin n)) : inner ℝ (F M z) (F N z) = 0 := by
      have had : (F M).adjoint = F Mᵀ := by
        have hh := StarRingEquivClass.map_star F M
        rwa [Matrix.star_eq_conjTranspose, ContinuousLinearMap.star_eq_adjoint,
          show M.conjTranspose = Mᵀ by ext i j; simp [Matrix.conjTranspose], eq_comm] at hh
      rw [← ContinuousLinearMap.adjoint_inner_right, had, ← ContinuousLinearMap.mul_apply,
        ← map_mul, hm, map_zero, ContinuousLinearMap.zero_apply]
      simp
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    change ‖F (P - Q)‖ ≤ t
    apply ContinuousLinearMap.opNorm_le_bound _ ht
    intro z
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (F P z) (F (1 - P) z) (hForth P (1 - P) hPQzero z)
    have hp' : F P z + F (1 - P) z = z := by
      rw [← ContinuousLinearMap.add_apply, ← map_add, add_comm P, sub_add_cancel,
        map_one, ContinuousLinearMap.one_apply]
    rw [hp'] at hp
    have hlz : F L (F P z) = F L z := by rw [← ContinuousLinearMap.mul_apply, ← map_mul, hLP]
    have hrz : F R (F (1 - P) z) = F R z := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, hRP]
    have hlb : ‖F L z‖ ≤ t * ‖F P z‖ := by
      rw [← hlz]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (Matrix.l2_opNorm_toEuclideanCLM L).trans_le hLn
    have hrb : ‖F R z‖ ≤ t * ‖F (1 - P) z‖ := by
      rw [← hrz]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (Matrix.l2_opNorm_toEuclideanCLM R).trans_le hRn
    have hi : inner ℝ (F L z) (-F R z) = 0 := by simp [hForth L R hLRzero z]
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (F L z) (-F R z) hi
    rw [norm_neg, ← sub_eq_add_neg, ← ContinuousLinearMap.sub_apply, ← map_sub, ← hLR] at hs
    have hl2 := mul_le_mul hlb hlb (norm_nonneg _) (mul_nonneg ht (norm_nonneg (F P z)))
    have hr2 := mul_le_mul hrb hrb (norm_nonneg _) (mul_nonneg ht (norm_nonneg (F (1 - P) z)))
    have hh := congrArg (fun u : ℝ => t ^ 2 * u) hp
    have hsq : ‖F (P - Q) z‖ ^ 2 ≤ (t * ‖z‖) ^ 2 := by nlinarith only [hs, hl2, hr2, hh]
    nlinarith [norm_nonneg (F (P - Q) z), mul_nonneg ht (norm_nonneg z)]
  · have hPX : P * X = X := by simp only [P, Matrix.mul_assoc, hX, Matrix.mul_one]
    have he : (P - Q) * X = A := by rw [Matrix.sub_mul, hPX]; simp [A, Matrix.sub_mul]
    calc
      t = ‖A‖ := hAeq.symm
      _ = ‖(P - Q) * X‖ := congrArg norm he.symm
      _ ≤ ‖P - Q‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖P - Q‖ := by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg (P - Q))
  /- @proof-region region.external.5f87b2c830b0056c2f23c65cc3cb52e0 end -/

end Statlib.Imported

