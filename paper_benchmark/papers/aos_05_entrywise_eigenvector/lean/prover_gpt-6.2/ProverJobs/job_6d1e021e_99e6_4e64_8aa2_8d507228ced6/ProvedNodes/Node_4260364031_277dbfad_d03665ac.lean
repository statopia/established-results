import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_2441295383_987d8996_88ee6da9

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
theorem selected_block_projection_bound_277dbfad : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ) (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar),
    let d : ℝ := eigenGap hr hs lamStar
    let t : ℝ := ‖A - Astar‖ / d
    ∀ (hGap : 0 < d) (hSmall : t ≤ (1 : ℝ) / 10),
      let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
      let V : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ) * V‖ ≤ t / (1 - t) := by
  /- @proof-region region.target-node.session.497b66aba218061d begin -/
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar d t hGap hSmall U V
  obtain ⟨hLam, hQ, hA⟩ := hEig
  obtain ⟨hLamStar, hQstar, hAstar⟩ := hEigStar
  have hn : 1 ≤ n := by omega
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hSym : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ), M = S * Matrix.diagonal l * Sᵀ → M.IsSymm := by
    intro M l S hM
    have hd : (Matrix.diagonal l).transpose = Matrix.diagonal l := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij, Ne.symm hij]
    change M.transpose = M
    rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hd, mul_assoc]
  have hAs := hSym A lam Q hA
  have hAstars := hSym Astar lamStar Qstar hAstar
  have hChar : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ), Sᵀ * S = 1 →
      M = S * Matrix.diagonal l * Sᵀ → M.charpoly = (Matrix.diagonal l).charpoly := by
    intro M l S hS hM
    rw [hM, Matrix.charpoly_mul_comm, ← mul_assoc, hS, one_mul]
  have hSorted : ∀ {k : ℕ} (l : Fin k → ℝ), Antitone l →
      (List.ofFn l).Pairwise (fun x y => x ≥ y) := by
    intro k l hl
    rw [List.pairwise_iff_get]
    intro i j hij
    rw [List.get_ofFn, List.get_ofFn]
    exact hl (show i.val ≤ j.val from Nat.le_of_lt hij)
  have hIdentify : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
      (l : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ), Antitone l → Sᵀ * S = 1 →
      M = S * Matrix.diagonal l * Sᵀ → ∀ i : Fin n,
      l i = (Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) := by
    intro M hM l S hl hS hdiag i
    let hH := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hM
    have hroots : M.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map l := by
      rw [hChar M l S hS hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero (l j))
    have hsort : ((↑(List.ofFn l) : Multiset ℝ).sort (fun x y => x ≥ y)) =
        List.ofFn hH.eigenvalues₀ := by
      have hh := hH.sort_roots_charpoly_eq_eigenvalues₀
      have hre : (RCLike.re : ℝ → ℝ) = id := rfl
      rw [hre, Multiset.map_id, hroots, Finset.val_univ_fin] at hh
      rw [List.ofFn_eq_map]
      exact hh
    have hlist : List.ofFn l = List.ofFn hH.eigenvalues₀ := by
      let R : ℝ → ℝ → Prop := fun x y => x ≥ y
      have hp : ((↑(List.ofFn l) : Multiset ℝ).sort R).Perm (List.ofFn l) :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq _ R)
      rw [← hsort]
      exact hp.symm.eq_of_pairwise' (hSorted l hl) (Multiset.pairwise_sort _ R)
    have hlen₁ : i.val < (List.ofFn l).length := by simpa using i.isLt
    have hlen₂ : i.val < (List.ofFn hH.eigenvalues₀).length := by
      simpa using i.isLt
    have hget : (List.ofFn l)[i.val] = (List.ofFn hH.eigenvalues₀)[i.val] := by
      exact List.getElem_of_eq hlist hlen₁
    simpa only [List.getElem_ofFn] using hget
  have hWeyl : ∀ i : Fin n, |lam i - lamStar i| ≤ ‖A - Astar‖ := by
    intro i
    rw [hIdentify A hAs lam Q hLam hQ hA i, hIdentify Astar hAstars lamStar Qstar hLamStar hQstar hAstar i]
    exact statopia_math_node_2441295383_987d8996 n hn A Astar hAs hAstars i
  let e := ‖A - Astar‖
  let δ := d - e
  have he : 0 ≤ e := norm_nonneg _
  have ht : t = e / d := rfl
  have htd : t * d = e := by rw [ht]; exact div_mul_cancel₀ _ hGap.ne'
  have hδeq : δ = (1 - t) * d := by dsimp only [δ]; nlinarith [htd]
  have hδ : 0 < δ := by rw [hδeq]; exact mul_pos (by linarith) hGap
  let a := lamStar ⟨s + r - 1, by omega⟩
  let b := lamStar ⟨s, by omega⟩
  let c := (a + b) / 2
  let w := (b - a) / 2
  have hsel : ∀ j : Fin r, a ≤ lamStar (blockIndex hs j) ∧ lamStar (blockIndex hs j) ≤ b := by
    intro j
    have hj := j.isLt
    constructor
    · apply hLamStar
      change s + j.val ≤ s + r - 1
      omega
    · apply hLamStar
      change s ≤ s + j.val
      omega
  have hab : a ≤ b := (hsel ⟨0, hr⟩).1.trans (hsel ⟨0, hr⟩).2
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have htop (h : 0 < s) : d ≤ lamStar ⟨s - 1, by omega⟩ - b := by
    change eigenGap hr hs lamStar ≤ _
    unfold eigenGap
    dsimp only
    rw [dif_pos h]
    exact min_le_left _ _
  have hbot (h : s + r < n) : d ≤ a - lamStar ⟨s + r, h⟩ := by
    change eigenGap hr hs lamStar ≤ _
    unfold eigenGap
    dsimp only
    rw [dif_pos h]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hout (i : Fin n) (hi : i.val < s ∨ s + r ≤ i.val) : w + δ ≤ |lam i - c| := by
    have hi' := i.isLt
    have hdev := abs_le.mp (hWeyl i)
    rcases hi with hi | hi
    · have h : 0 < s := by omega
      have hh := htop h
      have hm : lamStar ⟨s - 1, by omega⟩ ≤ lamStar i := hLamStar (by change i.val ≤ s - 1; omega)
      have ha := le_abs_self (lam i - c)
      dsimp only [c, w, δ] at *
      linarith
    · have h : s + r < n := by omega
      have hh := hbot h
      have hm : lamStar i ≤ lamStar ⟨s + r, h⟩ := hLamStar (by exact hi)
      have ha := neg_le_abs (lam i - c)
      dsimp only [c, w, δ] at *
      linarith
  classical
  let J : Matrix (Fin n) (Fin r) ℝ := fun i j => if i = blockIndex hs j then 1 else 0
  have hJinj : Function.Injective (blockIndex hs) := by
    intro i j hij
    have hh := congrArg Fin.val hij
    change s + i.val = s + j.val at hh
    apply Fin.ext
    omega
  have hJmul (S : Matrix (Fin n) (Fin n) ℝ) : S * J = fun i j => S i (blockIndex hs j) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (blockIndex hs j)]
    · simp [J]
    · intro k _ hk
      simp [J, hk]
    · simp
  have hUJ : U = Q * J := (hJmul Q).symm
  have hVJ : V = Qstar * J := (hJmul Qstar).symm
  have hV : Vᵀ * V = 1 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (blockIndex hs i) (blockIndex hs j)) hQstar
    change (Qstarᵀ * Qstar) (blockIndex hs i) (blockIndex hs j) = _ at hh
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hh ⊢
    simpa only [V, hJinj.eq_iff] using hh
  let p : Fin n → ℝ := fun i => if ∃ j, i = blockIndex hs j then 0 else 1
  let P := Matrix.diagonal p
  have hPJJ : P = 1 - J * Jᵀ := by
    ext i k
    simp only [P, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hik : i = k
    · subst k
      by_cases hj : ∃ j, i = blockIndex hs j
      · obtain ⟨j, hj⟩ := hj
        subst i
        rw [Finset.sum_eq_single j]
        · simp [p, J]
        · intro k _ hk
          simp [J, hJinj.eq_iff, Ne.symm hk]
        · simp
      · have hh (j : Fin r) : i ≠ blockIndex hs j := fun hj' => hj ⟨j, hj'⟩
        simp [p, J, hj, hh]
    · have hz (j : Fin r) : J i j * J k j = 0 := by
        by_cases hi : i = blockIndex hs j
        · have hk : k ≠ blockIndex hs j := fun hk => hik (hi.trans hk.symm)
          simp [J, hk]
        · simp [J, hi]
      simp [hik, hz]
  have hPout (i : Fin n) (hi : p i ≠ 0) : i.val < s ∨ s + r ≤ i.val := by
    by_contra! hh
    let j : Fin r := ⟨i.val - s, by omega⟩
    have hij : i = blockIndex hs j := by
      apply Fin.ext
      change i.val = s + (i.val - s)
      omega
    exact hi (if_pos ⟨j, hij⟩)
  let X := P * Qᵀ * V
  have hproj : Q * X = ((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ) * V := by
    rw [hUJ, Matrix.transpose_mul]
    dsimp only [X]
    rw [← Matrix.mul_assoc Q (P * Qᵀ) V, ← mul_assoc Q P Qᵀ,
      hPJJ, Matrix.mul_sub, Matrix.sub_mul, mul_one, hQQ]
    simp only [Matrix.mul_assoc]
  let L := Matrix.diagonal lam
  let F₀ := Matrix.diagonal (fun j : Fin r => lamStar (blockIndex hs j))
  let D := Matrix.diagonal (fun i => lam i - c)
  let F := Matrix.diagonal (fun j : Fin r => lamStar (blockIndex hs j) - c)
  let Y := P * Qᵀ
  let E := Y * (A - Astar) * V
  have hYA : Y * A = L * Y := by
    have hcomm : P * L = L * P := by
      dsimp only [P, L]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    have hqa : Qᵀ * A = L * Qᵀ := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, one_mul]
    dsimp only [Y]
    rw [Matrix.mul_assoc, hqa, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hAV : Astar * V = V * F₀ := by
    have hJF : Matrix.diagonal lamStar * J = J * F₀ := by
      ext i j
      simp only [F₀, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = blockIndex hs j
      · simp [J, hij]
      · simp [J, hij]
    rw [hAstar, hVJ, Matrix.mul_assoc (Qstar * Matrix.diagonal lamStar),
      ← Matrix.mul_assoc Qstarᵀ Qstar J, hQstar, Matrix.one_mul,
      Matrix.mul_assoc, hJF, Matrix.mul_assoc]
  have hE : E = L * X - X * F₀ := by
    change Y * (A - Astar) * V = L * (Y * V) - (Y * V) * F₀
    rw [Matrix.mul_sub, Matrix.sub_mul, hYA, Matrix.mul_assoc L,
      Matrix.mul_assoc Y Astar V, hAV, ← Matrix.mul_assoc Y V F₀]
  have hSyl : D * X = E + X * F := by
    rw [hE]
    ext i j
    simp only [D, F, L, F₀, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.add_apply, Matrix.sub_apply]
    ring
  have hDiagNorm {k : ℕ} (f : Fin k → ℝ) (bnd : ℝ) (hbnd : 0 ≤ bnd)
      (hf : ∀ i, |f i| ≤ bnd) : ‖Matrix.diagonal f‖ ≤ bnd := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hbnd).2 (fun i => by simpa only [Real.norm_eq_abs] using hf i)
  have hIsom {k m : ℕ} (S : Matrix (Fin k) (Fin m) ℝ) (hS : Sᵀ * S = 1) : ‖S‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS] at h
    have hOne : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one]
      exact hDiagNorm _ 1 (by norm_num) (by intro i; norm_num)
    nlinarith [norm_nonneg S]
  have hQn : ‖Q‖ ≤ 1 := hIsom Q hQ
  have hQtn : ‖Qᵀ‖ ≤ 1 := hIsom Qᵀ (by simpa only [Matrix.transpose_transpose] using hQQ)
  have hVn : ‖V‖ ≤ 1 := hIsom V hV
  have hPn : ‖P‖ ≤ 1 := by
    apply hDiagNorm p 1 (by norm_num)
    intro i
    by_cases hi : ∃ j, i = blockIndex hs j <;> simp [p, hi]
  have hFn : ‖F‖ ≤ w := by
    apply hDiagNorm _ _ hw
    intro j
    obtain ⟨h₁, h₂⟩ := hsel j
    apply abs_le.mpr
    dsimp only [w, c]
    constructor <;> linarith
  have hYn : ‖Y‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul P Qᵀ).trans
    calc
      ‖P‖ * ‖Qᵀ‖ ≤ 1 * ‖Qᵀ‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hQtn
  have hEn : ‖E‖ ≤ e := by
    calc
      ‖E‖ ≤ ‖Y * (A - Astar)‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Y * (A - Astar)‖ * 1 := mul_le_mul_of_nonneg_left hVn (norm_nonneg _)
      _ ≤ ‖Y‖ * e := by simpa only [mul_one] using Matrix.l2_opNorm_mul Y (A - Astar)
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hYn he
      _ = e := one_mul _
  have hDX : ‖D * X‖ ≤ e + w * ‖X‖ := by
    rw [hSyl]
    calc
      ‖E + X * F‖ ≤ ‖E‖ + ‖X * F‖ := norm_add_le _ _
      _ ≤ e + ‖X‖ * ‖F‖ := add_le_add hEn (Matrix.l2_opNorm_mul _ _)
      _ ≤ e + ‖X‖ * w := add_le_add le_rfl (mul_le_mul_of_nonneg_left hFn (norm_nonneg _))
      _ = e + w * ‖X‖ := by ring
  have hpos : 0 < w + δ := by linarith
  let k : Fin n → ℝ := fun i => if p i = 0 then 0 else (lam i - c)⁻¹
  let K := Matrix.diagonal k
  have hKn : ‖K‖ ≤ (w + δ)⁻¹ := by
    apply hDiagNorm k _ (by positivity)
    intro i
    by_cases hi : p i = 0
    · simpa [k, hi] using (show 0 ≤ (w + δ)⁻¹ by positivity)
    · have hh := hout i (hPout i hi)
      have hh' : 0 < |lam i - c| := hpos.trans_le hh
      simpa only [k, if_neg hi, abs_inv] using (inv_le_inv₀ hh' hpos).2 hh
  have hKDX : K * (D * X) = X := by
    ext i j
    have hXi : X i j = p i * (Qᵀ * V) i j := by
      dsimp only [X, P]
      rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    simp only [K, D, Matrix.diagonal_mul]
    by_cases hi : p i = 0
    · simp [k, hi, hXi]
    · have hne : lam i - c ≠ 0 := by
        have hh := hout i (hPout i hi)
        intro hz
        rw [hz, abs_zero] at hh
        linarith
      simp only [k, if_neg hi, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hLower : (w + δ) * ‖X‖ ≤ ‖D * X‖ := by
    have hh : ‖X‖ ≤ (w + δ)⁻¹ * ‖D * X‖ := by
      calc
        ‖X‖ = ‖K * (D * X)‖ := congrArg norm hKDX.symm
        _ ≤ ‖K‖ * ‖D * X‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (w + δ)⁻¹ * ‖D * X‖ := mul_le_mul_of_nonneg_right hKn (norm_nonneg _)
    rw [mul_comm (w + δ) ‖X‖]
    apply (le_div_iff₀ hpos).1
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hBound : ‖X‖ ≤ e / δ := by
    apply (le_div_iff₀ hδ).2
    nlinarith only [hLower, hDX]
  calc
    ‖((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ) * V‖ = ‖Q * X‖ := congrArg norm hproj.symm
    _ ≤ ‖Q‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hQn (norm_nonneg _)
    _ ≤ e / δ := by simpa only [one_mul] using hBound
    _ = t / (1 - t) := by
      have hp : 0 < 1 - t := by linarith
      rw [hδeq, ← htd]
      field_simp [hGap.ne', hp.ne']
  /- @proof-region region.target-node.session.497b66aba218061d end -/

end Statlib.Imported

