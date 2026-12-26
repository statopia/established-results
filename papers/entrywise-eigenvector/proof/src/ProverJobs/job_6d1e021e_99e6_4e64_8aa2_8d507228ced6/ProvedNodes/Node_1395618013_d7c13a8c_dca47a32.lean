import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_1255147342_5168c437_35bc7775
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_1471194353_63e6f335_40ec0771
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_2441295383_987d8996_88ee6da9
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_2504203247_1d5eb2ec_a0068e19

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
theorem spectral_overlap_control_d7c13a8c : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ) (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hGap : 0 < eigenGap hr hs lamStar)
    (hSmall : ‖A - Astar‖ / eigenGap hr hs lamStar ≤ (1 : ℝ) / 10),
    let d : ℝ := eigenGap hr hs lamStar
    let e : ℝ := ‖A - Astar‖
    let t : ℝ := e / d
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    let Lambda : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun j => lam (blockIndex hs j))
    let LambdaStar : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun j => lamStar (blockIndex hs j))
    let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
    let S : Matrix (Fin r) (Fin r) ℝ := matrixSign H
    ‖Lambda - LambdaStar‖ ≤ e ∧
      (Sᵀ * S = 1 ∧ S * Sᵀ = 1) ∧
      ‖H - S‖ ≤ (t / (1 - t)) ^ 2 ∧
      (IsUnit H ∧ ‖H⁻¹‖ ≤ (1 - t) ^ 2 / (1 - 2 * t)) := by
  /- @proof-region region.target-node.session.9181ee8fb968eb0b begin -/
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap hSmall
  dsimp only
  let d : ℝ := eigenGap hr hs lamStar
  let e : ℝ := ‖A - Astar‖
  let t : ℝ := e / d
  let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
  let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
  let L := Matrix.diagonal (fun j => lam (blockIndex hs j))
  let Lstar := Matrix.diagonal (fun j => lamStar (blockIndex hs j))
  let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
  let S := matrixSign H
  change ‖L - Lstar‖ ≤ e ∧ (Sᵀ * S = 1 ∧ S * Sᵀ = 1) ∧
    ‖H - S‖ ≤ (t / (1 - t)) ^ 2 ∧ (IsUnit H ∧ ‖H⁻¹‖ ≤ (1 - t) ^ 2 / (1 - 2 * t))
  have hd : 0 < d := hGap
  have he : 0 ≤ e := norm_nonneg _
  have ht : 0 ≤ t := div_nonneg he hd.le
  have hts : t ≤ 1 / 10 := hSmall
  have htd : t * d = e := div_mul_cancel₀ _ hd.ne'
  have hdelta : 0 < d - e := by
    rw [← htd, ← one_sub_mul]
    exact mul_pos (by linarith) hd
  have horth (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ * P = 1) :
      let W : Matrix (Fin n) (Fin r) ℝ := fun i j => P i (blockIndex hs j)
      Wᵀ * W = 1 := by
    dsimp only
    classical
    ext i j
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B (blockIndex hs i) (blockIndex hs j)) hP
    have hinj : blockIndex hs i = blockIndex hs j ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        have hh' := congrArg Fin.val h
        change s + i.val = s + j.val at hh'
        omega
      · rintro rfl
        rfl
    simpa [Matrix.mul_apply, Matrix.one_apply, hinj, eq_comm] using hh
  have hU : Uᵀ * U = 1 := horth Q hEig.2.1
  have hUs : Ustarᵀ * Ustar = 1 := horth Qstar hEigStar.2.1
  have hsym (B : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ) (hb : OrderedEigenbasis B f P) : B.IsSymm := by
    have hdiag : (Matrix.diagonal f)ᵀ = Matrix.diagonal f := by
      classical
      ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [Matrix.diagonal_apply, h, Ne.symm h]
    change Bᵀ = B
    rw [hb.2.2, Matrix.transpose_mul, Matrix.transpose_mul, hdiag]
    simp [Matrix.mul_assoc]
  have hordered (B : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ) (hb : OrderedEigenbasis B f P) (i : Fin n) :
      (Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm (hsym B f P hb)).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) = f i := by
    classical
    have hc : B.charpoly = (Matrix.diagonal f).charpoly := by
      rw [hb.2.2, Matrix.charpoly_mul_comm (P * Matrix.diagonal f) Pᵀ,
        ← Matrix.mul_assoc, hb.2.1, one_mul]
    have hroots : B.charpoly.roots = Multiset.map f Finset.univ.val := by
      rw [hc, Matrix.charpoly_diagonal]
      simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
        (Polynomial.roots_multiset_prod_X_sub_C (Multiset.map f Finset.univ.val))
    let hB := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm (hsym B f P hb)
    have hlist := hB.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Multiset.map_map] at hlist
    have hcomp : (RCLike.re : ℝ → ℝ) ∘ f = f := by
      funext j
      exact RCLike.re_to_real
    have hp : List.Pairwise (fun a b : ℝ => a ≥ b) (List.ofFn f) :=
      List.pairwise_ofFn.mpr (fun {_ _} hij => hb.1 hij.le)
    rw [hcomp, Fin.univ_val_map, Multiset.coe_sort, List.mergeSort_eq_self _ hp] at hlist
    have hi : i.val < (List.ofFn hB.eigenvalues₀).length := by
      simpa using i.isLt
    have hh := congrArg (fun l : List ℝ => l[i.val]?) hlist
    simpa [hB, show i.val < (List.ofFn f).length by simpa using i.isLt, hi] using hh.symm
  have hshift (i : Fin n) : |lam i - lamStar i| ≤ e := by
    have hh := statopia_math_node_2441295383_987d8996 n (by omega) A Astar
      (hsym A lam Q hEig) (hsym Astar lamStar Qstar hEigStar) i
    dsimp only at hh
    rw [hordered A lam Q hEig, hordered Astar lamStar Qstar hEigStar] at hh
    exact hh
  have hL : ‖L - Lstar‖ ≤ e := by
    letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    dsimp [L, Lstar]
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonempty _).2
    intro j
    exact hshift (blockIndex hs j)
  let lo := lamStar (blockIndex hs (⟨r - 1, by omega⟩ : Fin r))
  let hi := lamStar (blockIndex hs (⟨0, hr⟩ : Fin r))
  have hInterval : (Set.Icc lo hi).Nonempty := by
    apply Set.nonempty_Icc.mpr
    apply hEigStar.1
    change s + 0 ≤ s + (r - 1)
    omega
  have hSep (i : Fin n) (hiout : i ∉ Set.range (blockIndex hs)) :
      d - e ≤ Metric.infDist (lam i) (Set.Icc lo hi) := by
    have hout : i.val < s ∨ s + r ≤ i.val := by
      by_contra! hh
      apply hiout
      refine ⟨⟨i.val - s, by omega⟩, Fin.ext ?_⟩
      change s + (i.val - s) = i.val
      omega
    obtain ⟨hminus, hplus⟩ := abs_le.mp (hshift i)
    apply (Metric.le_infDist hInterval).mpr
    intro y hy
    rw [Real.dist_eq]
    rcases hout with htop | hbot
    · have hspos : 0 < s := by omega
      let j : Fin n := ⟨s - 1, by omega⟩
      have hg : d ≤ lamStar j - hi := by
        dsimp [d, eigenGap, j, hi, blockIndex]
        rw [dif_pos hspos]
        exact min_le_left _ _
      have ho : lamStar j ≤ lamStar i := hEigStar.1 (show i ≤ j from by
        change i.val ≤ s - 1
        omega)
      exact (show d - e ≤ lam i - y by linarith [hy.2]).trans (le_abs_self _)
    · have hn : s + r < n := lt_of_le_of_lt hbot i.isLt
      let j : Fin n := ⟨s + r, hn⟩
      have hg : d ≤ lo - lamStar j := by
        have heq : blockIndex hs (⟨r - 1, by omega⟩ : Fin r) = ⟨s + r - 1, by omega⟩ := by
          apply Fin.ext
          change s + (r - 1) = s + r - 1
          omega
        dsimp only [d, eigenGap, lo, j]
        rw [dif_pos hn, heq]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have ho : lamStar i ≤ lamStar j := hEigStar.1 (show j ≤ i from hbot)
      exact (show d - e ≤ -(lam i - y) by linarith [hy.1]).trans (neg_le_abs _)
  have hDK := statopia_math_node_1255147342_5168c437 n r s hr hs A Astar lam lamStar
    Q Qstar hEig hEigStar (d - e) hdelta hSep
  change ‖U * Uᵀ - Ustar * Ustarᵀ‖ ≤ ‖A * Ustar - Ustar * Lstar‖ / (d - e) ∧
    ‖A * Ustar - Ustar * Lstar‖ / (d - e) = ‖(A - Astar) * Ustar‖ / (d - e) at hDK
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hn1 : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hcontraction {m : ℕ} (W : Matrix (Fin m) (Fin r) ℝ) (hW : Wᵀ * W = 1) : ‖W‖ = 1 := by
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self W
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hW, hn1] at hh
    nlinarith [norm_nonneg W]
  have ht1 : 0 < 1 - t := by linarith
  have hratio : e / (d - e) = t / (1 - t) := by
    rw [← htd, ← one_sub_mul]
    field_simp [hd.ne', ht1.ne']
  have hproj : ‖U * Uᵀ - Ustar * Ustarᵀ‖ ≤ t / (1 - t) := by
    rw [← hratio]
    apply (hDK.1.trans_eq hDK.2).trans
    apply div_le_div_of_nonneg_right _ hdelta.le
    simpa only [hcontraction Ustar hUs, mul_one] using Matrix.l2_opNorm_mul (A - Astar) Ustar
  let a : ℝ := t / (1 - t)
  have ha : 0 ≤ a := div_nonneg ht ht1.le
  have haSmall : a < 1 := (div_lt_iff₀ ht1).2 (by linarith)
  have hbpos : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr haSmall) (show 0 < 1 + a by linarith)]
  have hformula : 1 / (1 - a ^ 2) = (1 - t) ^ 2 / (1 - 2 * t) := by
    have hh : 0 < 1 - 2 * t := by linarith
    apply (div_eq_div_iff hbpos.ne' hh.ne').2
    dsimp [a]
    field_simp [ht1.ne']
    <;> ring
  let sv := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H)
  have hSign : S = sv.U * sv.Vᵀ := rfl
  have hAorth : sv.Uᵀ * sv.U = 1 := sv.hU_orth
  have hBorth : sv.Vᵀ * sv.V = 1 := sv.hV_orth
  have hAorth' : sv.U * sv.Uᵀ = 1 := Matrix.mul_eq_one_comm.mp hAorth
  have hBorth' : sv.V * sv.Vᵀ = 1 := Matrix.mul_eq_one_comm.mp hBorth
  have hSorth : Sᵀ * S = 1 ∧ S * Sᵀ = 1 := by
    rw [hSign, Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose]
    constructor
    · rw [← Matrix.mul_assoc (sv.V * sv.Uᵀ), Matrix.mul_assoc sv.V sv.Uᵀ sv.U,
        hAorth, mul_one, hBorth']
    · rw [← Matrix.mul_assoc (sv.U * sv.Vᵀ), Matrix.mul_assoc sv.U sv.Vᵀ sv.V,
        hBorth, mul_one, hAorth']
  let sig : Fin r → ℝ := fun i => sv.sigma i i
  have hsig : sv.sigma = Matrix.diagonal sig := by
    classical
    ext i j
    by_cases h : i = j
    · subst j; simp [sig]
    · rw [sv.hsigma_diag _ _ (fun hh => h (Fin.ext hh))]
      simp [h]
  have hSVD : H = sv.U * Matrix.diagonal sig * sv.Vᵀ := sv.h_eq.trans (by rw [hsig])
  have hnormT {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ) : ‖Wᵀ‖ = ‖W‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hH : ‖H‖ ≤ 1 := by
    exact (Matrix.l2_opNorm_mul Uᵀ Ustar).trans_eq (by
      rw [hnormT, hcontraction U hU, hcontraction Ustar hUs, mul_one])
  have hdiagH : Matrix.diagonal sig = sv.Uᵀ * H * sv.V := by
    symm
    calc
      sv.Uᵀ * H * sv.V = sv.Uᵀ * (sv.U * Matrix.diagonal sig * sv.Vᵀ) * sv.V :=
        congrArg (fun M => sv.Uᵀ * M * sv.V) hSVD
      _ = Matrix.diagonal sig := by
        rw [← Matrix.mul_assoc sv.Uᵀ, ← Matrix.mul_assoc sv.Uᵀ, hAorth, one_mul,
          Matrix.mul_assoc (Matrix.diagonal sig), hBorth, mul_one]
  have hnormSandwich (X Z Y : Matrix (Fin r) (Fin r) ℝ) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) :
      ‖X * Z * Y‖ ≤ ‖Z‖ := by
    calc
      _ ≤ ‖X * Z‖ * ‖Y‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖X * Z‖ := by rw [hy, mul_one]
      _ ≤ ‖X‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
      _ = _ := by rw [hx, one_mul]
  have hna : ‖sv.U‖ = 1 := hcontraction sv.U hAorth
  have hnb : ‖sv.V‖ = 1 := hcontraction sv.V hBorth
  have hnat : ‖sv.Uᵀ‖ = 1 := (hnormT _).trans hna
  have hnbt : ‖sv.Vᵀ‖ = 1 := (hnormT _).trans hnb
  have hsigNonneg (i : Fin r) : 0 ≤ sig i := sv.hsigma_nonneg _ _
  have hsigLe (i : Fin r) : sig i ≤ 1 := by
    have hh : ‖Matrix.diagonal sig‖ ≤ 1 := by
      rw [hdiagH]
      exact (hnormSandwich _ _ _ hnat hnb).trans hH
    rw [Matrix.l2_opNorm_diagonal] at hh
    simpa [Real.norm_eq_abs, abs_of_nonneg (hsigNonneg i)] using (pi_norm_le_iff_of_nonempty _).1 hh i
  let W := Ustar - U * H
  have hW : W = (Ustar * Ustarᵀ - U * Uᵀ) * Ustar := by
    simp only [W, H, Matrix.sub_mul, Matrix.mul_assoc, hUs, Matrix.mul_one]
  have hWnorm : ‖W‖ ≤ a := by
    rw [hW]
    calc
      _ ≤ ‖Ustar * Ustarᵀ - U * Uᵀ‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ a := by rw [hcontraction Ustar hUs, mul_one, norm_sub_rev]; exact hproj
  have hWt : Wᵀ = Ustarᵀ - Hᵀ * Uᵀ := by
    simp only [W, Matrix.transpose_sub, Matrix.transpose_mul]
  have hUzero : Uᵀ * W = 0 := by
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ, hU, one_mul]
    exact sub_self _
  have hcross : Ustarᵀ * U = Hᵀ := by
    simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hWtW : Wᵀ * W = 1 - Hᵀ * H := by
    rw [hWt, Matrix.sub_mul, Matrix.mul_assoc, hUzero, mul_zero, sub_zero]
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc Ustarᵀ, hUs, hcross]
  have hGr : ‖1 - Hᵀ * H‖ ≤ a ^ 2 := by
    rw [← hWtW, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [mul_nonneg (sub_nonneg.mpr hWnorm) (add_nonneg ha (norm_nonneg W))]
  have hdiagT : (Matrix.diagonal sig)ᵀ = Matrix.diagonal sig := by
    classical
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  let D := Matrix.diagonal sig
  have hGrEq : Hᵀ * H = sv.V * (D * D) * sv.Vᵀ := by
    have hh : H = sv.U * D * sv.Vᵀ := hSVD
    calc
      Hᵀ * H = (sv.U * D * sv.Vᵀ)ᵀ * (sv.U * D * sv.Vᵀ) :=
        congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => Mᵀ * M) hh
      _ = _ := by
        have hDT : Dᵀ = D := hdiagT
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDT]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc sv.Uᵀ sv.U, hAorth, one_mul]
  have hOneVD : (1 : Matrix (Fin r) (Fin r) ℝ) = sv.V * 1 * sv.Vᵀ := by
    rw [mul_one, hBorth']
  have hGrD : 1 - Hᵀ * H = sv.V * (1 - D * D) * sv.Vᵀ := by
    calc
      1 - Hᵀ * H = sv.V * 1 * sv.Vᵀ - sv.V * (D * D) * sv.Vᵀ :=
        congrArg₂ (· - ·) hOneVD hGrEq
      _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hGrrot : 1 - D * D = sv.Vᵀ * (1 - Hᵀ * H) * sv.V := by
    symm
    calc
      _ = sv.Vᵀ * (sv.V * (1 - D * D) * sv.Vᵀ) * sv.V :=
        congrArg (fun M => sv.Vᵀ * M * sv.V) hGrD
      _ = _ := by
        rw [← Matrix.mul_assoc sv.Vᵀ, ← Matrix.mul_assoc sv.Vᵀ, hBorth, one_mul,
          Matrix.mul_assoc (1 - D * D), hBorth, mul_one]
  have hSigGr : ‖1 - D * D‖ ≤ a ^ 2 := by
    rw [hGrrot]
    exact (hnormSandwich _ _ _ hnbt hnb).trans hGr
  have hSiglo (i : Fin r) : 1 - a ^ 2 ≤ sig i := by
    have hh := hSigGr
    dsimp only [D] at hh
    rw [← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub,
      Matrix.l2_opNorm_diagonal] at hh
    have hj := (pi_norm_le_iff_of_nonempty _).1 hh i
    change |1 - sig i * sig i| ≤ a ^ 2 at hj
    have hj' := (le_abs_self (1 - sig i * sig i)).trans hj
    nlinarith [mul_nonneg (hsigNonneg i) (sub_nonneg.mpr (hsigLe i))]
  have hdiff : H - S = sv.U * (D - 1) * sv.Vᵀ := by
    have hs' : S = sv.U * 1 * sv.Vᵀ := by rw [mul_one]; exact hSign
    calc
      H - S = sv.U * D * sv.Vᵀ - sv.U * 1 * sv.Vᵀ := congrArg₂ (· - ·) hSVD hs'
      _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hClose : ‖H - S‖ ≤ a ^ 2 := by
    rw [hdiff]
    apply (hnormSandwich _ _ _ hna hnbt).trans
    dsimp only [D]
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    change |sig i - 1| ≤ a ^ 2
    rw [abs_of_nonpos (sub_nonpos.mpr (hsigLe i))]
    linarith [hSiglo i]
  let Dinv := Matrix.diagonal (fun i => (sig i)⁻¹)
  have hSigpos (i : Fin r) : 0 < sig i := hbpos.trans_le (hSiglo i)
  have hDDinv : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hSigpos i).ne'
  let K := sv.V * Dinv * sv.Uᵀ
  have hHK : H * K = 1 := by
    calc
      H * K = (sv.U * D * sv.Vᵀ) * K := congrArg (fun B => B * K) hSVD
      _ = 1 := by
        dsimp only [K]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc sv.Vᵀ sv.V, hBorth, one_mul,
          ← Matrix.mul_assoc D Dinv, hDDinv, one_mul, hAorth']
  have hInvNorm : ‖H⁻¹‖ ≤ 1 / (1 - a ^ 2) := by
    rw [Matrix.inv_eq_right_inv hHK]
    apply (hnormSandwich _ _ _ hnb hnat).trans
    dsimp only [Dinv]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    change |(sig i)⁻¹| ≤ 1 / (1 - a ^ 2)
    rw [abs_of_nonneg (inv_nonneg.mpr (hSigpos i).le), ← one_div]
    exact one_div_le_one_div_of_le hbpos (hSiglo i)
  exact ⟨hL, hSorth, hClose, isUnit_of_mul_eq_one K hHK, hInvNorm.trans_eq hformula⟩
  /- @proof-region region.target-node.session.9181ee8fb968eb0b end -/

end Statlib.Imported

