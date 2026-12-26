import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

import Statlib.HighDim.MatrixAnalysis.WedinSinTheta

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
theorem statopia_math_node_1255147342_5168c437 : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ) (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q) (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (delta : ℝ) (hDelta : 0 < delta)
    (hSep :
      let I : Set ℝ := Set.Icc
        (lamStar (blockIndex hs (⟨r - 1, by omega⟩ : Fin r)))
        (lamStar (blockIndex hs (⟨0, hr⟩ : Fin r)))
      ∀ i : Fin n, i ∉ Set.range (blockIndex hs) → delta ≤ Metric.infDist (lam i) I),
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    let LambdaStar : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun j => lamStar (blockIndex hs j))
    
    
    ‖U * Uᵀ - Ustar * Ustarᵀ‖ ≤ ‖A * Ustar - Ustar * LambdaStar‖ / delta ∧
      ‖A * Ustar - Ustar * LambdaStar‖ / delta = ‖(A - Astar) * Ustar‖ / delta := by
  /- @proof-region region.external.f58b9941d889b66531a395ddeb615d51 begin -/
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar delta hDelta hSep
  intro U Ustar LambdaStar
  have block_eig (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ) (he : OrderedEigenbasis M l V) :
      M * (show Matrix (Fin n) (Fin r) ℝ from fun i j => V i (blockIndex hs j)) =
        (show Matrix (Fin n) (Fin r) ℝ from fun i j => V i (blockIndex hs j)) *
          Matrix.diagonal (fun j => l (blockIndex hs j)) := by
    have hMV : M * V = V * Matrix.diagonal l := by
      rw [he.2.2, Matrix.mul_assoc, Matrix.mul_assoc, he.2.1, Matrix.mul_one]
    ext i j
    have hij := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i (blockIndex hs j)) hMV
    simp only [Matrix.mul_diagonal] at hij ⊢
    exact hij
  have hStar : Astar * Ustar = Ustar * LambdaStar := block_eig Astar lamStar Qstar hEigStar
  have hRes : A * Ustar - Ustar * LambdaStar = (A - Astar) * Ustar := by
    rw [Matrix.sub_mul, hStar]
  refine ⟨?_, by rw [hRes]⟩
  classical
  let lo := lamStar (blockIndex hs (⟨r - 1, by omega⟩ : Fin r))
  let hi := lamStar (blockIndex hs (⟨0, hr⟩ : Fin r))
  let c := (lo + hi) / 2
  let w := (hi - lo) / 2
  have hbounds (j : Fin r) : lo ≤ lamStar (blockIndex hs j) ∧ lamStar (blockIndex hs j) ≤ hi := by
    constructor <;> apply hEigStar.1
    · change s + j.val ≤ s + (r - 1)
      have hj := j.isLt
      omega
    · change s + 0 ≤ s + j.val
      omega
  have hlohi : lo ≤ hi := le_trans (hbounds ⟨0, hr⟩).1 (hbounds ⟨0, hr⟩).2
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hwD : 0 < w + delta := by linarith
  have hgap (i : Fin n) (hi' : i ∉ Set.range (blockIndex hs)) : w + delta ≤ |lam i - c| := by
    have hsep : delta ≤ Metric.infDist (lam i) (Set.Icc lo hi) := hSep i hi'
    have hd (x : ℝ) (hx : x ∈ Set.Icc lo hi) : delta ≤ |lam i - x| := by
      rw [← Real.dist_eq]
      exact hsep.trans (Metric.infDist_le_dist_of_mem hx)
    by_cases hl : lam i < lo
    · have hh := hd lo ⟨le_rfl, hlohi⟩
      rw [abs_of_neg (sub_neg.mpr hl)] at hh
      have hc : lam i - c < 0 := by dsimp [c]; linarith
      rw [abs_of_neg hc]
      dsimp [w, c] at *
      linarith
    · have hl' : lo ≤ lam i := le_of_not_gt hl
      have hh' : hi < lam i := by
        by_contra! hn
        have hh := hd (lam i) ⟨hl', hn⟩
        simp at hh
        linarith
      have hh := hd hi ⟨hlohi, le_rfl⟩
      rw [abs_of_pos (sub_pos.mpr hh')] at hh
      have hc : 0 < lam i - c := by dsimp [c]; linarith
      rw [abs_of_pos hc]
      dsimp [w, c] at *
      linarith
  have nt {m k : ℕ} (F : Matrix (Fin m) (Fin k) ℝ) : ‖Fᵀ‖ = ‖F‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose F
  have nsq {m k : ℕ} (F : Matrix (Fin m) (Fin k) ℝ) : ‖Fᵀ * F‖ = ‖F‖ ^ 2 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self F
  have dn {m : ℕ} (f : Fin m → ℝ) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ i, |f i| ≤ b) :
      ‖Matrix.diagonal f‖ ≤ b := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]
    simpa only [Real.norm_eq_abs] using hf
  have hn : 0 < n := by omega
  have oneNorm (m : ℕ) : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact dn _ 1 zero_le_one (fun _ => by simp)
  have hQn : ‖Q‖ ≤ 1 := by
    have hh := nsq Q
    rw [hEig.2.1] at hh
    have := oneNorm n
    nlinarith [norm_nonneg Q]
  let mask : Fin n → ℝ := fun i => if i ∈ Set.range (blockIndex hs) then 0 else 1
  let C := Matrix.diagonal mask
  let R := A * Ustar - Ustar * LambdaStar
  let X := C * (Qᵀ * Ustar)
  let b : Fin r → ℝ := fun j => lamStar (blockIndex hs j) - c
  let B := Matrix.diagonal b
  let d : Fin n → ℝ := fun i => if i ∈ Set.range (blockIndex hs) then w + delta else lam i - c
  let D := Matrix.diagonal d
  let Di := Matrix.diagonal fun i => (d i)⁻¹
  have hC : ‖C‖ ≤ 1 := dn _ 1 zero_le_one (fun i => by dsimp [mask]; split <;> norm_num)
  have hB : ‖B‖ ≤ w := dn _ w hw (fun j => by
    apply abs_le.mpr
    obtain ⟨hl, hu⟩ := hbounds j
    dsimp [b, w, c]
    constructor <;> linarith)
  have hd (i : Fin n) : w + delta ≤ |d i| := by
    dsimp [d]
    split
    · rw [abs_of_pos hwD]
    · exact hgap i (by assumption)
  have hDi : ‖Di‖ ≤ (w + delta)⁻¹ := dn _ _ (inv_nonneg.mpr hwD.le) (fun i => by
    rw [abs_inv]
    exact (inv_le_inv₀ (hwD.trans_le (hd i)) hwD).mpr (hd i))
  have hDiD : Di * D = 1 := by
    rw [show Di = Matrix.diagonal (fun i => (d i)⁻¹) from rfl,
      show D = Matrix.diagonal d from rfl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hpos := hwD.trans_le (hd i)
    have hne : d i ≠ 0 := by intro hh; simp [hh] at hpos
    simp [hne]
  have hDX : (w + delta) * ‖X‖ ≤ ‖D * X‖ := by
    have hh := Matrix.l2_opNorm_mul Di (D * X)
    rw [← Matrix.mul_assoc, hDiD, Matrix.one_mul] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hDi (norm_nonneg (D * X)))
    rw [mul_comm]
    apply (le_div_iff₀ hwD).mp
    simpa only [div_eq_mul_inv, mul_comm (w + delta)⁻¹] using hh'
  have hQA : Qᵀ * A = Matrix.diagonal lam * Qᵀ := by
    rw [hEig.2.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEig.2.1, Matrix.one_mul]
  have hY : D * X - X * B = C * (Qᵀ * R) := by
    have hh : Qᵀ * R = Matrix.diagonal lam * (Qᵀ * Ustar) - (Qᵀ * Ustar) * LambdaStar := by
      dsimp [R]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Qᵀ A, hQA, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ Ustar]
    rw [hh]
    let Y := Qᵀ * Ustar
    change Matrix.diagonal d * (Matrix.diagonal mask * Y) -
      (Matrix.diagonal mask * Y) * Matrix.diagonal b =
      Matrix.diagonal mask * (Matrix.diagonal lam * Y - Y *
        Matrix.diagonal (fun j => lamStar (blockIndex hs j)))
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi' : i ∈ Set.range (blockIndex hs)
    · simp only [mask, d, hi', if_true, zero_mul, mul_zero, sub_zero]
    · simp only [mask, d, hi', if_false, one_mul, b]
      ring
  have hX : ‖X‖ ≤ ‖R‖ / delta := by
    have hCR : ‖C * (Qᵀ * R)‖ ≤ ‖R‖ := by
      calc
        _ ≤ ‖C‖ * ‖Qᵀ * R‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖Qᵀ * R‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
        _ = ‖Qᵀ * R‖ := one_mul _
        _ ≤ ‖Qᵀ‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖Q‖ * ‖R‖ := by rw [nt]
        _ ≤ 1 * ‖R‖ := mul_le_mul_of_nonneg_right hQn (norm_nonneg _)
        _ = _ := one_mul _
    have hXB : ‖X * B‖ ≤ w * ‖X‖ := by
      rw [mul_comm]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    have hdecomp : D * X = C * (Qᵀ * R) + X * B := (sub_eq_iff_eq_add).mp hY
    have hh : (w + delta) * ‖X‖ ≤ ‖R‖ + w * ‖X‖ := hDX.trans (calc
      ‖D * X‖ = ‖C * (Qᵀ * R) + X * B‖ := by rw [hdecomp]
      _ ≤ ‖C * (Qᵀ * R)‖ + ‖X * B‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hCR hXB)
    apply (le_div_iff₀ hDelta).mpr
    linarith only [hh, add_mul w delta ‖X‖, mul_comm delta ‖X‖]
  have idxInj : Function.Injective (blockIndex hs) := by
    intro i j hij
    have hh := congrArg Fin.val hij
    change s + i.val = s + j.val at hh
    apply Fin.ext
    omega
  have block_orth (V : Matrix (Fin n) (Fin n) ℝ) (hV : Vᵀ * V = 1) :
      let T : Matrix (Fin n) (Fin r) ℝ := fun i j => V i (blockIndex hs j)
      Tᵀ * T = 1 := by
    dsimp only
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (blockIndex hs i) (blockIndex hs j)) hV
    simp only [Matrix.one_apply] at hij ⊢
    have he : blockIndex hs i = blockIndex hs j ↔ i = j := ⟨fun hh => idxInj hh, congrArg _⟩
    simpa only [he] using hij
  have hU : Uᵀ * U = 1 := block_orth Q hEig.2.1
  have hUs : Ustarᵀ * Ustar = 1 := block_orth Qstar hEigStar.2.1
  let P := U * Uᵀ
  let S := Ustar * Ustarᵀ
  have hP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hS : S * S = S := by
    dsimp [S]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ustarᵀ, hUs, Matrix.one_mul]
  have htP : Pᵀ = P := by simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htS : Sᵀ = S := by simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hEig.2.1
  let J : Matrix (Fin n) (Fin r) ℝ := fun i j => if i = blockIndex hs j then 1 else 0
  have hJ : Qᵀ * U = J := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i (blockIndex hs j)) hEig.2.1
    simp only [Matrix.one_apply] at hh
    exact hh
  have hJrow : J * Uᵀ = (1 - C) * Qᵀ := by
    rw [← Matrix.diagonal_one, show C = Matrix.diagonal mask from rfl, Matrix.diagonal_sub]
    ext i k
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    by_cases hi' : i ∈ Set.range (blockIndex hs)
    · obtain ⟨j, rfl⟩ := hi'
      rw [Finset.sum_eq_single j]
      · simp only [mask, Set.mem_range_self, if_true, sub_zero, one_mul, J, if_pos rfl]
        rfl
      · intro l hl hlj
        have hh : blockIndex hs j ≠ blockIndex hs l := fun he => hlj (idxInj he).symm
        simp only [J, hh, if_false, zero_mul]
      · simp
    · have hh (j : Fin r) : i ≠ blockIndex hs j := fun he => hi' ⟨j, he.symm⟩
      simp only [J, hh, if_false, zero_mul, Finset.sum_const_zero, mask, hi', sub_self, zero_mul]
  have hPX : (1 - P) * Ustar = Q * X := by
    have hQP : Qᵀ * (1 - P) = C * Qᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, show P = U * Uᵀ from rfl, ← Matrix.mul_assoc, hJ, hJrow,
        Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
    calc
      _ = Q * (Qᵀ * ((1 - P) * Ustar)) := by
        rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
      _ = Q * X := by
        rw [← Matrix.mul_assoc Qᵀ, hQP, Matrix.mul_assoc C]
  have hE : ‖(1 - P) * Ustar‖ ≤ ‖X‖ := by
    rw [hPX]
    have hh := mul_le_mul_of_nonneg_right hQn (norm_nonneg X)
    rw [one_mul] at hh
    exact (Matrix.l2_opNorm_mul Q X).trans hh
  have orthoNorm {m k : ℕ} (F : Matrix (Fin m) (Fin k) ℝ) (hF : Fᵀ * F = 1) : ‖F‖ ≤ 1 := by
    have hh := nsq F
    rw [hF] at hh
    have h1 := oneNorm k
    nlinarith [norm_nonneg F]
  have conjNorm (V Z : Matrix (Fin r) (Fin r) ℝ) (hv : Vᵀ * V = 1) :
      ‖V * Z * Vᵀ‖ = ‖Z‖ := by
    have hvn := orthoNorm V hv
    have hvtn : ‖Vᵀ‖ ≤ 1 := by rw [nt]; exact hvn
    have bound (L T M : Matrix (Fin r) (Fin r) ℝ) (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) :
        ‖L * T * M‖ ≤ ‖T‖ := by
      have hLT := (Matrix.l2_opNorm_mul L T).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg T))
      have hLTM := (Matrix.l2_opNorm_mul (L * T) M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg (L * T)))
      rw [mul_one] at hLTM
      rw [one_mul] at hLT
      exact hLTM.trans hLT
    apply le_antisymm (bound V Z Vᵀ hvn hvtn)
    have hh := bound Vᵀ (V * Z * Vᵀ) V hvtn hvn
    have hid : Vᵀ * (V * Z * Vᵀ) * V = Z := by
      calc
        _ = (Vᵀ * V) * Z * (Vᵀ * V) := by noncomm_ring
        _ = _ := by rw [hv, Matrix.one_mul, Matrix.mul_one]
    rwa [hid] at hh
  have squareSwap (H : Matrix (Fin r) (Fin r) ℝ) : ‖1 - Hᵀ * H‖ = ‖1 - H * Hᵀ‖ := by
    obtain ⟨sv⟩ := Statlib.HighDim.MatrixAnalysis.svd_exists H
    obtain ⟨L, V, T, hL, hV, hT, _, hH⟩ := sv
    have hTt : Tᵀ = T := by
      ext i j
      by_cases he : i = j
      · subst j; rfl
      · change T j i = T i j
        rw [hT j i (fun hh => he (Fin.ext hh.symm)), hT i j (fun hh => he (Fin.ext hh))]
    have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    have hL' : L * Lᵀ = 1 := mul_eq_one_comm.mp hL
    have h1 : Hᵀ * H = V * (T * T) * Vᵀ := by
      rw [hH]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hTt]
      calc
        _ = V * T * (Lᵀ * L) * T * Vᵀ := by noncomm_ring
        _ = _ := by rw [hL, Matrix.mul_one, Matrix.mul_assoc V T T]
    have h2 : H * Hᵀ = L * (T * T) * Lᵀ := by
      rw [hH]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hTt]
      calc
        _ = L * T * (Vᵀ * V) * T * Lᵀ := by noncomm_ring
        _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc L T T]
    have h3 : 1 - Hᵀ * H = V * (1 - T * T) * Vᵀ := by
      rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
    have h4 : 1 - H * Hᵀ = L * (1 - T * T) * Lᵀ := by
      rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL']
    rw [h3, h4, conjNorm V _ hV, conjNorm L _ hL]
  let E := (1 - P) * Ustar
  let F := (1 - S) * U
  let G := (1 - S) * P
  have comp (T : Matrix (Fin n) (Fin n) ℝ) (hT : T * T = T) (htt : Tᵀ = T) :
      (1 - T)ᵀ * (1 - T) = 1 - T := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, htt]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hT, sub_self, sub_zero]
  let H := Uᵀ * Ustar
  have hET : Eᵀ * E = 1 - Hᵀ * H := by
    dsimp only [E, H]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P)ᵀ, comp P hP htP,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hUs, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [show P = U * Uᵀ from rfl, Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc Ustarᵀ U]
  have hFT : Fᵀ * F = 1 - H * Hᵀ := by
    dsimp only [F, H]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - S)ᵀ, comp S hS htS,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hU, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [show S = Ustar * Ustarᵀ from rfl, Matrix.mul_assoc Ustar Ustarᵀ, ← Matrix.mul_assoc Uᵀ Ustar]
  have hFE : ‖F‖ ≤ ‖E‖ := by
    have hh := squareSwap H
    rw [← hET, ← hFT, nsq, nsq] at hh
    nlinarith [norm_nonneg E, norm_nonneg F]
  have hGE : ‖G‖ ≤ ‖E‖ := by
    have hG : G = F * Uᵀ := by dsimp [G, F, P]; rw [Matrix.mul_assoc]
    rw [hG]
    have hUn : ‖Uᵀ‖ ≤ 1 := by rw [nt]; exact orthoNorm U hU
    calc
      _ ≤ ‖F‖ * ‖Uᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖F‖ * 1 := mul_le_mul_of_nonneg_left hUn (norm_nonneg _)
      _ = ‖F‖ := mul_one _
      _ ≤ _ := hFE
  let L := E * Eᵀ
  let M := Gᵀ * G
  have hL : L = (1 - P) * S * (1 - P) := by
    dsimp only [L, E, S]
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, htP, Matrix.mul_assoc]
  have hM : M = P * (1 - S) * P := by
    dsimp only [M, G]
    rw [Matrix.transpose_mul, htP, Matrix.mul_assoc P, ← Matrix.mul_assoc (1 - S)ᵀ, comp S hS htS,
      ← Matrix.mul_assoc]
  have hLM : L * M = 0 := by
    rw [hL, hM]
    calc
      _ = ((1 - P) * S) * ((1 - P) * P) * ((1 - S) * P) := by noncomm_ring
      _ = 0 := by
        have h0 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
        rw [h0, mul_zero, zero_mul]
  have htL : Lᵀ = L := by simp only [L, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htM : Mᵀ = M := by simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hML : M * L = 0 := by
    have hh := congrArg Matrix.transpose hLM
    simpa only [Matrix.transpose_mul, htM, htL, Matrix.transpose_zero] using hh
  have hPS : (P - S)ᵀ * (P - S) = L + M := by
    rw [Matrix.transpose_sub, htP, htS, hL, hM]
    calc
      _ = P * P - P * S - S * P + S * S := by noncomm_ring
      _ = P - P * S - S * P + S := by rw [hP, hS]
      _ = (1 - P) * S * (1 - P) + P * (1 - S) * P := by
        rw [show P * (1 - S) * P = P * P - P * S * P by noncomm_ring, hP]
        noncomm_ring
  have hLn : ‖L‖ ≤ ‖E‖ ^ 2 := by
    have hh := nsq Eᵀ
    simpa only [L, Matrix.transpose_transpose, nt] using hh.le
  have hMn : ‖M‖ ≤ ‖E‖ ^ 2 := by
    change ‖Gᵀ * G‖ ≤ ‖E‖ ^ 2
    rw [nsq]
    exact pow_le_pow_left₀ (norm_nonneg G) hGE 2
  have hsumPow (k : ℕ) : (L + M) ^ (k + 1) = L ^ (k + 1) + M ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : L ^ (k + 1) * M = 0 := by rw [pow_succ, mul_assoc, hLM, mul_zero]
      have h1 : M ^ (k + 1) * L = 0 := by rw [pow_succ, mul_assoc, hML, mul_zero]
      rw [pow_succ (L + M) (k + 1), ih, add_mul, mul_add, mul_add, h0, h1, add_zero, zero_add,
        ← pow_succ, ← pow_succ]
  have selfNorm (T : Matrix (Fin n) (Fin n) ℝ) (hT : Tᵀ = T) (k : ℕ) :
      ‖T ^ (2 ^ k : ℕ)‖ = ‖T‖ ^ (2 ^ k : ℕ) := by
    have hh : IsSelfAdjoint T := by
      change star T = T
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hT
    exact hh.norm_pow_two_pow k
  let v := ‖E‖ ^ 2
  have hv : 0 ≤ v := sq_nonneg _
  have hsum : ‖L + M‖ ≤ v := by
    by_cases hv0 : v = 0
    · have hl : ‖L‖ ≤ 0 := hLn.trans (le_of_eq hv0)
      have hm : ‖M‖ ≤ 0 := hMn.trans (le_of_eq hv0)
      rw [hv0]
      have hh := norm_add_le L M
      linarith
    by_contra! hb
    have hpos : 0 < ‖L + M‖ := hv.trans_lt hb
    have hrate : 0 < v / ‖L + M‖ := div_pos (lt_of_le_of_ne hv (Ne.symm hv0)) hpos
    have hrate1 : v / ‖L + M‖ < 1 := (div_lt_iff₀ hpos).mpr (by simpa only [one_mul] using hb)
    have hexp (k : ℕ) : k ≤ (2 : ℕ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hp := Nat.two_pow_pos k
        rw [pow_succ]
        omega
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hrate1
    have hk' := ((pow_le_pow_iff_right_of_lt_one₀ hrate hrate1).mpr (hexp k)).trans_lt hk
    rw [div_pow] at hk'
    have htw : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    have hsplit : (L + M) ^ (2 ^ k : ℕ) = L ^ (2 ^ k : ℕ) + M ^ (2 ^ k : ℕ) := by
      have he : (2 : ℕ) ^ k - 1 + 1 = 2 ^ k := by omega
      simpa only [he] using hsumPow ((2 : ℕ) ^ k - 1)
    have ht : (L + M)ᵀ = L + M := by rw [Matrix.transpose_add, htL, htM]
    have hle : ‖L + M‖ ^ (2 ^ k : ℕ) ≤ v ^ (2 ^ k : ℕ) + v ^ (2 ^ k : ℕ) := by
      rw [← selfNorm _ ht k, hsplit]
      apply (norm_add_le _ _).trans
      rw [selfNorm L htL k, selfNorm M htM k]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hLn _) (pow_le_pow_left₀ (norm_nonneg _) hMn _)
    have hlt := (div_lt_iff₀ (pow_pos hpos (2 ^ k : ℕ))).mp hk'
    linarith only [hle, hlt]
  have hfinal : ‖P - S‖ ≤ ‖E‖ := by
    rw [← hPS, nsq] at hsum
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg E) hsum
  exact hfinal.trans (hE.trans hX)
  /- @proof-region region.external.f58b9941d889b66531a395ddeb615d51 end -/

end Statlib.Imported

