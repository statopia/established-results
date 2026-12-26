import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.ProvedNodes.Node_13819295_144abbf6_e7937d63

namespace PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab

open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2
open EigenvectorLemma2

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2

set_option autoImplicit false in
theorem masked_block_residual_dab4fcc7 : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hSmall : ‖A - Astar‖ < eigenGap hr hs lamStar),
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let gap : ℝ := eigenGap hr hs lamStar
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let V : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    (gap - ‖E‖) * ‖((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ) * V‖ ≤ ‖E * V‖ := by
  /- @proof-region region.target-node.session.e28ba2dc049250d8 begin -/
  classical
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hSmall E gap U V
  have hW := ordered_basis_weyl_144abbf6 n A Astar lam lamStar Q Qstar hEig hEigStar
  obtain ⟨hmono, hQ, hA⟩ := hEig
  obtain ⟨hmonoStar, hQStar, hAStar⟩ := hEigStar
  let lo : Fin n := ⟨s + r - 1, by omega⟩
  let hi : Fin n := ⟨s, by omega⟩
  let a := lamStar lo
  let b := lamStar hi
  let d := gap - ‖E‖
  let c := (a + b) / 2
  let w := (b - a) / 2
  have hd : 0 < d := sub_pos.mpr hSmall
  have hblock (j : Fin r) : a ≤ lamStar (blockIndex hs j) ∧ lamStar (blockIndex hs j) ≤ b := by
    constructor
    · apply hmonoStar
      change s + j.val ≤ s + r - 1
      have := j.isLt
      omega
    · apply hmonoStar
      change s ≤ s + j.val
      omega
  have hw : 0 ≤ w := by
    obtain ⟨hl, hu⟩ := hblock (⟨0, hr⟩ : Fin r)
    dsimp [w]
    linarith
  have hwd : 0 < w + d := by linarith
  have htop (i : Fin n) (hi' : i.val < s) : b + d ≤ lam i := by
    have ht : 0 < s := by omega
    let k : Fin n := ⟨s - 1, by omega⟩
    have hg : gap ≤ lamStar k - b := by
      dsimp only [gap, eigenGap]
      rw [dif_pos ht]
      exact min_le_left _ _
    have hk : lam k ≤ lam i := hmono (show i ≤ k by change i.val ≤ s - 1; omega)
    have he := (abs_le.mp (hW k)).1
    change -‖E‖ ≤ lam k - lamStar k at he
    dsimp only [d]
    linarith
  have hbot (i : Fin n) (hi' : s + r ≤ i.val) : lam i ≤ a - d := by
    have hb : s + r < n := by have := i.isLt; omega
    let k : Fin n := ⟨s + r, hb⟩
    have hg : gap ≤ a - lamStar k := by
      dsimp only [gap, eigenGap]
      rw [dif_pos hb]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hk : lam i ≤ lam k := hmono (show k ≤ i from hi')
    have he := (abs_le.mp (hW k)).2
    change lam k - lamStar k ≤ ‖E‖ at he
    dsimp only [d]
    linarith
  let inside (i : Fin n) : Prop := s ≤ i.val ∧ i.val < s + r
  have hsep (i : Fin n) (hout : ¬ inside i) : w + d ≤ |lam i - c| := by
    change ¬ (s ≤ i.val ∧ i.val < s + r) at hout
    by_cases ht : i.val < s
    · have h := htop i ht
      have hab := le_abs_self (lam i - c)
      dsimp only [w, c] at *
      linarith
    · have h := hbot i (by omega)
      have hab := neg_le_abs (lam i - c)
      dsimp only [w, c] at *
      linarith
  let T : Matrix (Fin n) (Fin r) ℝ := fun i j => if i = blockIndex hs j then 1 else 0
  let m : Fin n → ℝ := fun i => if inside i then 0 else 1
  let J := Matrix.diagonal m
  let D := Matrix.diagonal lam
  let L := Matrix.diagonal (fun j : Fin r => lamStar (blockIndex hs j))
  have hinj : Function.Injective (blockIndex hs) := by
    intro j k heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    change s + j.val = s + k.val at hv
    omega
  have hmem (i : Fin n) : inside i ↔ ∃ j : Fin r, i = blockIndex hs j := by
    change (s ≤ i.val ∧ i.val < s + r) ↔ _
    constructor
    · rintro ⟨hl, hu⟩
      refine ⟨⟨i.val - s, by omega⟩, Fin.ext ?_⟩
      change i.val = s + (i.val - s)
      omega
    · rintro ⟨j, rfl⟩
      change s ≤ s + j.val ∧ s + j.val < s + r
      have := j.isLt
      omega
  have hcol (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin r) :
      (M * T) i j = M i (blockIndex hs j) := by
    simp [Matrix.mul_apply, T, mul_ite, Finset.sum_ite_eq']
  have hU : U = Q * T := by
    ext i j
    exact (hcol Q i j).symm
  have hV : V = Qstar * T := by
    ext i j
    exact (hcol Qstar i j).symm
  have hTT : T * Tᵀ = 1 - J := by
    ext i k
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
    change (∑ j : Fin r, (if i = blockIndex hs j then (1 : ℝ) else 0) *
      (if k = blockIndex hs j then (1 : ℝ) else 0)) =
      (if i = k then 1 else 0) - Matrix.diagonal m i k
    by_cases hh : inside i
    · obtain ⟨j, hj⟩ := (hmem i).mp hh
      have he (l : Fin r) : (i = blockIndex hs l) ↔ l = j := by
        rw [hj]
        exact ⟨fun h => (hinj h).symm, fun h => congrArg (blockIndex hs) h.symm⟩
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Matrix.diagonal_apply, m, hh]
      rw [← hj]
      by_cases hik : i = k
      · subst k
        simp
      · simp [hik, Ne.symm hik]
    · have he (l : Fin r) : i ≠ blockIndex hs l := fun h => hh ((hmem i).mpr ⟨l, h⟩)
      simp [he, Matrix.diagonal_apply, m, hh]
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hproj : 1 - U * Uᵀ = Q * J * Qᵀ := by
    rw [hU, Matrix.transpose_mul, Matrix.mul_assoc Q T, ← Matrix.mul_assoc T Tᵀ,
      hTT, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hQQ]
    rw [← Matrix.mul_assoc, sub_sub_cancel]
  have hleft : Qᵀ * A = D * Qᵀ := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hrestrict : Matrix.diagonal lamStar * T = T * L := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    change lamStar i * (if i = blockIndex hs j then (1 : ℝ) else 0) =
      (if i = blockIndex hs j then (1 : ℝ) else 0) * lamStar (blockIndex hs j)
    by_cases he : i = blockIndex hs j
    · simp [he]
    · simp [he]
  have hright : Astar * V = V * L := by
    rw [hAStar, hV, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Qstarᵀ Qstar T,
      hQStar, Matrix.one_mul, hrestrict, ← Matrix.mul_assoc]
  let X := J * (Qᵀ * V)
  let F := J * (Qᵀ * (E * V))
  have hDX : D * X - X * L = F := by
    have hcomm : D * J = J * D := by
      dsimp only [D, J]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    have hres : A * V - V * L = E * V := by
      change A * V - V * L = (A - Astar) * V
      rw [Matrix.sub_mul, hright]
    dsimp only [X, F]
    rw [← Matrix.mul_assoc D, hcomm, Matrix.mul_assoc J D, ← Matrix.mul_assoc D,
      ← hleft, Matrix.mul_assoc (Qᵀ) A, Matrix.mul_assoc J, Matrix.mul_assoc (Qᵀ),
      ← Matrix.mul_sub, ← Matrix.mul_sub, hres]
  have hJX : J * X = X := by
    have hJJ : J * J = J := by
      dsimp only [J]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hh : inside i <;> simp [m, hh]
    dsimp only [X]
    rw [← Matrix.mul_assoc, hJJ]
  have hPX : (1 - U * Uᵀ) * V = Q * X := by
    rw [hproj, Matrix.mul_assoc, Matrix.mul_assoc]
  have hdiag {k : ℕ} (v : Fin k → ℝ) {z : ℝ} (hz : 0 ≤ z)
      (hv : ∀ i, |v i| ≤ z) : ‖Matrix.diagonal v‖ ≤ z := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hz]
    simpa only [Real.norm_eq_abs] using hv
  have hJn : ‖J‖ ≤ 1 := by
    apply hdiag m (by norm_num)
    intro i
    by_cases hi' : inside i <;> simp [m, hi']
  have hOn : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact hdiag _ (by norm_num) (by intro i; norm_num)
  have hQt : ‖Qᵀ‖ = ‖Q‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hQn : ‖Q‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ] at h
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh (show 0 < ‖Q‖ by linarith)
    rw [mul_one] at hh'
    linarith
  have hFn : ‖F‖ ≤ ‖E * V‖ := by
    calc
      ‖F‖ ≤ ‖J‖ * ‖Qᵀ * (E * V)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖Qᵀ * (E * V)‖ := mul_le_mul_of_nonneg_right hJn (norm_nonneg _)
      _ = ‖Qᵀ * (E * V)‖ := one_mul _
      _ ≤ ‖Qᵀ‖ * ‖E * V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖E * V‖ := by
        rw [hQt]
        exact (mul_le_mul_of_nonneg_right hQn (norm_nonneg (E * V))).trans_eq (one_mul _)
  have hQXn : ‖Q * X‖ ≤ ‖X‖ := by
    calc
      ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hQn (norm_nonneg _)
      _ = ‖X‖ := one_mul _
  let D' := Matrix.diagonal (fun i => lam i - c)
  let L' := Matrix.diagonal (fun j : Fin r => lamStar (blockIndex hs j) - c)
  let k : Fin n → ℝ := fun i => if inside i then 0 else (lam i - c)⁻¹
  let K := Matrix.diagonal k
  have hLn : ‖L'‖ ≤ w := by
    apply hdiag _ hw
    intro j
    obtain ⟨hl, hu⟩ := hblock j
    rw [abs_le]
    dsimp only [c, w]
    constructor <;> linarith
  have hKn : ‖K‖ ≤ (w + d)⁻¹ := by
    apply hdiag k (by positivity)
    intro i
    by_cases hh : inside i
    · simp only [k, hh, if_true, abs_zero]
      positivity
    · simp only [k, hh, if_false, abs_inv]
      exact inv_anti₀ hwd (hsep i hh)
  have hKD : K * D' = J := by
    dsimp only [K, D', J]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hh : inside i
    · simp [k, m, hh]
    · have hne : lam i - c ≠ 0 := by
        intro hz
        have h := hsep i hh
        rw [hz, abs_zero] at h
        linarith
      simp [k, m, hh, hne]
  have hshift : D' * X = F + X * L' := by
    rw [← hDX]
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (fun i => lam i - c) * X) i j =
      (D * X) i j - (X * L) i j + (X * L') i j
    dsimp only [D, L, L']
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal]
    ring
  have hlow : (w + d) * ‖X‖ ≤ ‖D' * X‖ := by
    apply (le_inv_mul_iff₀ hwd).mp
    calc
      ‖X‖ = ‖K * (D' * X)‖ := by rw [← Matrix.mul_assoc, hKD, hJX]
      _ ≤ ‖K‖ * ‖D' * X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (w + d)⁻¹ * ‖D' * X‖ := mul_le_mul_of_nonneg_right hKn (norm_nonneg _)
  have hup : ‖D' * X‖ ≤ ‖F‖ + w * ‖X‖ := by
    calc
      ‖D' * X‖ = ‖F + X * L'‖ := congrArg norm hshift
      _ ≤ ‖F‖ + ‖X * L'‖ := norm_add_le _ _
      _ ≤ ‖F‖ + ‖X‖ * ‖L'‖ := add_le_add_right (Matrix.l2_opNorm_mul _ _) _
      _ ≤ ‖F‖ + ‖X‖ * w := add_le_add_right (mul_le_mul_of_nonneg_left hLn (norm_nonneg X)) _
      _ = ‖F‖ + w * ‖X‖ := by rw [mul_comm ‖X‖ w]
  have hbound : d * ‖X‖ ≤ ‖F‖ := by
    have hh := hlow.trans hup
    rw [add_mul] at hh
    linarith
  rw [hPX]
  exact (mul_le_mul_of_nonneg_left hQXn hd.le).trans (hbound.trans hFn)
  /- @proof-region region.target-node.session.e28ba2dc049250d8 end -/

end Statlib.Imported

