import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_1395618013_d7c13a8c_dca47a32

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
theorem projected_first_order_rows_a5051abb : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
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
    let invLambdaStar : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun j : Fin r => (lamStar (blockIndex hs j))⁻¹)
    let T : Matrix (Fin n) (Fin r) ℝ := A * Ustar * invLambdaStar
    ∀ m : Fin n,
      rowNorm ((U * H - T) m) ≤
        (6 * t / d) * rowNorm ((A * Ustar) m) +
        (2 / d) * rowNorm ((A * (U * H - Ustar)) m) := by
  /- @proof-region region.target-node.session.c0f12b2f2a612b13 begin -/
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap hSmall
  intro d t U Ustar H invLambdaStar T m
  let e : ℝ := ‖A - Astar‖
  let l : Fin r → ℝ := fun j => lam (blockIndex hs j)
  let ls : Fin r → ℝ := fun j => lamStar (blockIndex hs j)
  let L := Matrix.diagonal l
  let Ls := Matrix.diagonal ls
  let R := Matrix.diagonal (fun j => (l j)⁻¹)
  have hd : 0 < d := hGap
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hd.le
  have ht1 : t ≤ 1 / 10 := hSmall
  have he : e = t * d := by
    change e = e / d * d
    rw [div_mul_cancel₀ _ hd.ne']
  have h₁ : 0 < 1 - t := by linarith
  have h₂ : 0 < 1 - 2 * t := by linarith
  have h₄ : 0 < 1 - 4 * t := by linarith
  have hden : 0 < (1 - t) * d := mul_pos h₁ hd
  obtain ⟨hshift, _, _, hunit, hInv⟩ :=
    spectral_overlap_control_d7c13a8c n r s hr hs A Astar lam lamStar Q Qstar
      hEig hEigStar hGap hSmall
  change ‖L - Ls‖ ≤ e at hshift
  change IsUnit H at hunit
  change ‖H⁻¹‖ ≤ (1 - t) ^ 2 / (1 - 2 * t) at hInv
  have hpop (j : Fin r) : d ≤ |ls j| := by
    change eigenGap hr hs lamStar ≤ _
    unfold eigenGap
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (f := fun k : Fin r => |ls k|) (Finset.mem_univ j)))
  have hshift' (j : Fin r) : |l j - ls j| ≤ e := by
    have hh := hshift
    rw [show L - Ls = Matrix.diagonal (fun k => l k - ls k) from
      Matrix.diagonal_sub l ls, Matrix.l2_opNorm_diagonal] at hh
    exact (norm_le_pi_norm (fun k => l k - ls k) j).trans hh
  have hsample (j : Fin r) : (1 - t) * d ≤ |l j| := by
    have hh := abs_sub_abs_le_abs_sub (ls j) (l j)
    rw [abs_sub_comm] at hh
    linarith [hpop j, hshift' j, he]
  have hl (j : Fin r) : l j ≠ 0 := by
    intro hz
    have hh := hsample j
    rw [hz, abs_zero] at hh
    exact (not_le_of_gt hden) hh
  have hls (j : Fin r) : ls j ≠ 0 := by
    intro hz
    have hh := hpop j
    rw [hz, abs_zero] at hh
    exact (not_le_of_gt hd) hh
  have hR : ‖R‖ ≤ 1 / ((1 - t) * d) := by
    change ‖Matrix.diagonal (fun j => (l j)⁻¹)‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hden.le)).2
    intro j
    rw [Real.norm_eq_abs, abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hden (hsample j)
  have hRL : L * R = 1 := by
    change Matrix.diagonal l * Matrix.diagonal (fun j => (l j)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hl i]
    · simp [hij]
  have hdiff : ‖R - invLambdaStar‖ ≤ 2 * t / d := by
    change ‖Matrix.diagonal (fun j => (l j)⁻¹) - Matrix.diagonal (fun j => (ls j)⁻¹)‖ ≤ _
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) hd.le)).2
    intro j
    rw [Real.norm_eq_abs, show (l j)⁻¹ - (ls j)⁻¹ = (ls j - l j) / (l j * ls j) by
      field_simp [hl j, hls j] <;> ring, abs_div, abs_mul, abs_sub_comm]
    have hp : 0 < (1 - t) * d * d := mul_pos hden hd
    have hle : (1 - t) * d * d ≤ |l j| * |ls j| :=
      mul_le_mul (hsample j) (hpop j) hd.le (abs_nonneg _)
    calc
      _ ≤ e / ((1 - t) * d * d) := by
        exact (div_le_div_of_nonneg_right (hshift' j) (hp.trans_le hle).le).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) hp hle)
      _ ≤ 2 * t / d := by
        rw [he]
        apply (div_le_div_iff₀ hp hd).2
        have hb : 0 ≤ 2 * (1 - t) - 1 := by linarith
        nlinarith [mul_nonneg (mul_nonneg ht (sq_nonneg d)) hb]
  have hbInj : Function.Injective (blockIndex hs) := by
    intro i j hij
    have hh := congrArg Fin.val hij
    change s + i.val = s + j.val at hh
    exact Fin.ext (by omega)
  have horth (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ * P = 1) :
      let V : Matrix (Fin n) (Fin r) ℝ := fun i j => P i (blockIndex hs j)
      Vᵀ * V = 1 := by
    intro V
    ext i j
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M (blockIndex hs i) (blockIndex hs j)) hP
    change (Pᵀ * P) (blockIndex hs i) (blockIndex hs j) = _ at hh
    rw [Matrix.mul_apply] at hh ⊢
    change (∑ k, P k (blockIndex hs i) * P k (blockIndex hs j)) = _ at hh ⊢
    rw [hh]
    by_cases hij : i = j
    · subst j; simp
    · have hij' : blockIndex hs i ≠ blockIndex hs j := fun h => hij (hbInj h)
      simp [hij, hij']
  have hUt : Uᵀ * U = 1 := horth Q hEig.2.1
  have hUst : Ustarᵀ * Ustar = 1 := horth Qstar hEigStar.2.1
  have htr {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have hcon (V : Matrix (Fin n) (Fin r) ℝ) (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hV] at hh
    have hOne : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by norm_num)
    nlinarith [norm_nonneg V]
  have hUn := hcon U hUt
  have hUsn := hcon Ustar hUst
  have hUtn : ‖Uᵀ‖ ≤ 1 := by rwa [htr]
  have hHn : ‖H‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul Uᵀ Ustar).trans
      (by simpa using mul_le_mul hUtn hUsn (norm_nonneg Ustar) zero_le_one)
  have hblock (M P : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
      (hP : OrderedEigenbasis M f P) :
      let V : Matrix (Fin n) (Fin r) ℝ := fun i j => P i (blockIndex hs j)
      M * V = V * Matrix.diagonal (fun j => f (blockIndex hs j)) := by
    intro V
    have hfull : M * P = P * Matrix.diagonal f := by
      rw [hP.2.2, Matrix.mul_assoc, hP.2.1, Matrix.mul_one]
    ext i j
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i (blockIndex hs j)) hfull
    change (M * P) i (blockIndex hs j) = (P * Matrix.diagonal f) i (blockIndex hs j) at hh
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at hh
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact hh
  have hAU : A * U = U * L := hblock A Q lam hEig
  have hASU : Astar * Ustar = Ustar * Ls := hblock Astar Qstar lamStar hEigStar
  have hsym : Aᵀ = A := by
    rw [hEig.2.2]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hleft : Uᵀ * A = L * Uᵀ := by
    have hh := congrArg Matrix.transpose hAU
    simpa [Matrix.transpose_mul, hsym, L] using hh
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hEid : L * H - H * Ls = Uᵀ * (A - Astar) * Ustar := by
    change L * (Uᵀ * Ustar) - (Uᵀ * Ustar) * Ls = _
    rw [← Matrix.mul_assoc L, ← hleft, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc Uᵀ Astar, hASU, ← Matrix.mul_assoc Uᵀ Ustar]
  let C := H * L - L * H
  have hCn : ‖C‖ ≤ 2 * e := by
    have hCid : C = H * (L - Ls) - (L * H - H * Ls) := by
      dsimp only [C]; rw [Matrix.mul_sub]; abel
    have hEn : ‖Uᵀ * (A - Astar) * Ustar‖ ≤ e := calc
      _ ≤ ‖Uᵀ * (A - Astar)‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᵀ‖ * e) * ‖Ustar‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * e) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hUtn (norm_nonneg _)) hUsn
          (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = e := by ring
    have hLn : ‖H * (L - Ls)‖ ≤ e := (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul hHn hshift (norm_nonneg _) zero_le_one)
    rw [hCid, hEid]
    exact (norm_sub_le _ _).trans (by linarith)
  let X := U * H
  let B := A * Ustar
  let F := A * (X - Ustar)
  have hXid : X - B * R = (X * H⁻¹ * C + F) * R := by
    have hx : X * H⁻¹ = U := by dsimp only [X]; rw [Matrix.mul_assoc, hHinv, Matrix.mul_one]
    have hmain : X * L - B = U * C + F := by
      dsimp only [X, B, C, F]
      rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A U, hAU]
      simp only [Matrix.mul_assoc]
      abel
    rw [hx, ← hmain, Matrix.sub_mul, Matrix.mul_assoc X, hRL, Matrix.mul_one]
  let vnorm {k : ℕ} (v : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm v
  have hvnorm {k : ℕ} (v : Fin k → ℝ) : ‖vnorm v‖ = rowNorm v := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖v i‖ ^ 2) = Real.sqrt (∑ i, v i ^ 2)
    simp [Real.norm_eq_abs]
  have hrow {a b : ℕ} (P : Matrix (Fin n) (Fin a) ℝ) (D : Matrix (Fin a) (Fin b) ℝ) :
      rowNorm ((P * D) m) ≤ rowNorm (P m) * ‖D‖ := by
    have hv : Dᵀ.mulVec (vnorm (P m)).ofLp = (P * D) m := by
      funext j
      rw [Matrix.mul_apply]
      change (∑ i, D i j * P m i) = ∑ i, P m i * D i j
      simp only [mul_comm (D _ _)]
    have hh := Matrix.l2_opNorm_mulVec Dᵀ (vnorm (P m))
    rw [hv, htr] at hh
    change ‖vnorm ((P * D) m)‖ ≤ ‖D‖ * ‖vnorm (P m)‖ at hh
    simpa only [hvnorm, mul_comm] using hh
  have hrowAdd (P D : Matrix (Fin n) (Fin r) ℝ) :
      rowNorm ((P + D) m) ≤ rowNorm (P m) + rowNorm (D m) := by
    have hv : vnorm ((P + D) m) = vnorm (P m) + vnorm (D m) := rfl
    simpa only [← hvnorm, hv] using norm_add_le (vnorm (P m)) (vnorm (D m))
  let x := rowNorm (X m)
  let a := rowNorm (B m)
  let q := rowNorm (F m)
  let Y := X - B * R
  let y := rowNorm (Y m)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy : y ≤ (x * ‖H⁻¹‖ * ‖C‖ + q) * ‖R‖ := by
    change rowNorm ((X - B * R) m) ≤ _
    rw [hXid]
    have hrowC : rowNorm ((X * H⁻¹ * C) m) ≤ x * ‖H⁻¹‖ * ‖C‖ :=
      (hrow _ _).trans (mul_le_mul_of_nonneg_right (hrow X _) (norm_nonneg _))
    exact (hrow _ _).trans (mul_le_mul_of_nonneg_right
      ((hrowAdd _ _).trans (add_le_add_left hrowC q)) (norm_nonneg _))
  have hx : x ≤ y + a * (1 / ((1 - t) * d)) := by
    have hXY : X = Y + B * R := (sub_add_cancel _ _).symm
    change rowNorm (X m) ≤ _
    rw [hXY]
    exact (hrowAdd _ _).trans (add_le_add_right ((hrow _ _).trans
      (mul_le_mul_of_nonneg_left hR ha0)) y)
  let p := 2 * t / (1 - 2 * t)
  let w := 1 / ((1 - t) * d)
  have hp0 : 0 ≤ p := div_nonneg (by positivity) h₂.le
  have hw0 : 0 ≤ w := div_nonneg zero_le_one hden.le
  have hcoef : ((1 - t) ^ 2 / (1 - 2 * t)) * (2 * e) * w ≤ p := by
    dsimp only [w, p]
    rw [he]
    have heq : ((1 - t) ^ 2 / (1 - 2 * t)) * (2 * (t * d)) * (1 / ((1 - t) * d)) =
        (1 - t) * (2 * t / (1 - 2 * t)) := by
      field_simp [h₁.ne', h₂.ne', hd.ne'] <;> ring
    rw [heq]
    exact mul_le_of_le_one_left hp0 (by linarith)
  have hy' : y ≤ p * x + q * w := by
    have h1 : x * ‖H⁻¹‖ * ‖C‖ ≤ x * ((1 - t) ^ 2 / (1 - 2 * t)) * (2 * e) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hInv hx0) hCn (norm_nonneg _) (by positivity)
    calc
      y ≤ (x * ‖H⁻¹‖ * ‖C‖ + q) * ‖R‖ := hy
      _ ≤ (x * ((1 - t) ^ 2 / (1 - 2 * t)) * (2 * e) + q) * w :=
        mul_le_mul (add_le_add_left h1 q) hR (norm_nonneg _) (by positivity)
      _ = x * (((1 - t) ^ 2 / (1 - 2 * t)) * (2 * e) * w) + q * w := by ring
      _ ≤ p * x + q * w := by
        rw [mul_comm p x]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hcoef hx0) _
  have habsorb : (1 - p) * y ≤ (p * a + q) * w := by
    have hh := hy'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hp0) (q * w))
    change y ≤ p * (y + a * w) + q * w at hh
    linarith only [hh, show (1 - p) * y - (p * a + q) * w =
      y - (p * (y + a * w) + q * w) by ring]
  have hpy : 1 - p = (1 - 4 * t) / (1 - 2 * t) := by
    dsimp only [p]
    field_simp [h₂.ne'] <;> ring
  have hsharp : y ≤ (2 * t * a + (1 - 2 * t) * q) / (((1 - t) * (1 - 4 * t)) * d) := by
    have hd2 : 0 < ((1 - t) * (1 - 4 * t)) * d := mul_pos (mul_pos h₁ h₄) hd
    have heq : (p * a + q) * w = (2 * t * a + (1 - 2 * t) * q) / ((1 - 2 * t) * ((1 - t) * d)) := by
      dsimp only [p, w]
      field_simp [h₂.ne', h₁.ne', hd.ne'] <;> ring
    rw [hpy, heq] at habsorb
    apply (le_div_iff₀ hd2).2
    have hh := (le_div_iff₀ (mul_pos h₂ hden)).1 habsorb
    have hh' : (1 - 4 * t) / (1 - 2 * t) * y * ((1 - 2 * t) * ((1 - t) * d)) =
        y * (((1 - t) * (1 - 4 * t)) * d) := by
      calc
        _ = ((1 - 4 * t) / (1 - 2 * t) * (1 - 2 * t)) * (y * ((1 - t) * d)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ h₂.ne']; ring
    rwa [hh'] at hh
  have hyfinal : y ≤ (4 * t / d) * a + (2 / d) * q := by
    have hd2 : 0 < ((1 - t) * (1 - 4 * t)) * d := mul_pos (mul_pos h₁ h₄) hd
    have hh : 1 / 2 ≤ (1 - t) * (1 - 4 * t) := by nlinarith [sq_nonneg t]
    have heq : (4 * t / d) * a + (2 / d) * q = (4 * t * a + 2 * q) / d := by ring
    rw [heq]
    apply hsharp.trans
    apply (div_le_div_iff₀ hd2 hd).2
    have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ (4 * t * a + 2 * q) * d by positivity)
    have hq' := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * t) hq0) hd.le
    linarith only [hprod, hq', show (4 * t * a + 2 * q) * (((1 - t) * (1 - 4 * t)) * d) -
      (2 * t * a + (1 - 2 * t) * q) * d =
      ((1 - t) * (1 - 4 * t)) * ((4 * t * a + 2 * q) * d) -
        1 / 2 * ((4 * t * a + 2 * q) * d) + (2 * t * q) * d by ring]
  have hend : X - T = Y + B * (R - invLambdaStar) := by
    change X - B * invLambdaStar = (X - B * R) + B * (R - invLambdaStar)
    rw [Matrix.mul_sub, sub_add_sub_cancel]
  change rowNorm ((X - T) m) ≤ (6 * t / d) * a + (2 / d) * q
  rw [hend]
  calc
    _ ≤ y + rowNorm ((B * (R - invLambdaStar)) m) := hrowAdd _ _
    _ ≤ y + a * (2 * t / d) := add_le_add_right
      ((hrow _ _).trans (mul_le_mul_of_nonneg_left hdiff ha0)) y
    _ ≤ _ := by
      calc
        _ ≤ ((4 * t / d) * a + (2 / d) * q) + a * (2 * t / d) := add_le_add_left hyfinal _
        _ = _ := by ring
  /- @proof-region region.target-node.session.c0f12b2f2a612b13 end -/

end Statlib.Imported

