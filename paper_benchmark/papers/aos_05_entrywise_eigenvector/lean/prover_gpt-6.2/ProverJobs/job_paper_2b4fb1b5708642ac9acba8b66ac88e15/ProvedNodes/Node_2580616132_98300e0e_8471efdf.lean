import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_3638125650_f4e6caa8_e9f04711
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_4024048611_3bc7307d_3d33ca3f
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ExternalNodes.Node_48994e7022ef4e3e8098

namespace PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15


open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3
open EigenvectorLemma3

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3

set_option autoImplicit false in
theorem aligned_row_inequality_98300e0e : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar),
    let gap : ℝ := eigenGap hr hs lamStar
    ∀ (hGap : 0 < gap) (hPerturb : ‖A - Astar‖ / gap ≤ (1 : ℝ) / 10),
      let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
      let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
      let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
      ∀ m : Fin n,
        rowNorm ((U * H) m) ≤
          (2 / gap) * (rowNorm ((A * Ustar) m) + rowNorm ((A * (U * H - Ustar)) m)) := by
  /- @proof-region region.target-node.session.214ac1161bd73b6a begin -/
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar gap hGap hPerturb U Ustar H m
  let e : ℝ := ‖A - Astar‖
  let b : ℝ := e / gap
  let L : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => lam (blockIndex hs j))
  have hb : b ≤ (1 : ℝ) / 10 := hPerturb
  have hb0 : 0 ≤ b := div_nonneg (norm_nonneg _) hGap.le
  have he : e ≤ gap / 10 := by
    have hh := (div_le_iff₀ hGap).mp hb
    linarith
  have hcomm : (1 - 2 * b) * rowNorm ((U * (H * L - L * H)) m) ≤
      2 * (1 - b)^2 * e * rowNorm ((U * H) m) := by
    have h := PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab
      n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap
    exact (h.2.2 (show b ≤ (1 : ℝ) / 2 by linarith)).2 m
  obtain ⟨hA, hlam⟩ := ordered_eigenbasis_sorted_eigenvalues_3bc7307d A lam Q hEig
  obtain ⟨hAstar, hlamStar⟩ :=
    ordered_eigenbasis_sorted_eigenvalues_3bc7307d Astar lamStar Qstar hEigStar
  have hweyl (i : Fin n) : |lam i - lamStar i| ≤ e := by
    have hh := statopia_math_node_3638125650_f4e6caa8 n (by omega) A Astar hA hAstar i
    rw [hlam, hlamStar] at hh
    exact hh
  have hgapabs (j : Fin r) : gap ≤ |lamStar (blockIndex hs j)| := by
    dsimp only [gap, eigenGap]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (fun k : Fin r => |lamStar (blockIndex hs k)|) (Finset.mem_univ j)))
  have habs (j : Fin r) : (9 / 10 : ℝ) * gap ≤ |lam (blockIndex hs j)| := by
    have hh := abs_sub_abs_le_abs_sub (lamStar (blockIndex hs j)) (lam (blockIndex hs j))
    rw [abs_sub_comm (lamStar (blockIndex hs j)) (lam (blockIndex hs j))] at hh
    linarith [hgapabs j, hweyl (blockIndex hs j)]
  have hAQ : A * Q = Q * Matrix.diagonal lam := by
    calc
      A * Q = (Q * Matrix.diagonal lam * Qᵀ) * Q := by rw [hEig.2.2]
      _ = Q * Matrix.diagonal lam := by rw [Matrix.mul_assoc, hEig.2.1, mul_one]
  have hAU : A * U = U * L := by
    ext i j
    have hh := congrFun (congrFun hAQ i) (blockIndex hs j)
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at hh
    change (A * U) i j = (U * Matrix.diagonal (fun k => lam (blockIndex hs k))) i j
    rw [Matrix.mul_apply (M := A), Matrix.mul_diagonal]
    exact hh
  have htriangle (v w : Fin r → ℝ) : rowNorm (v + w) ≤ rowNorm v + rowNorm w := by
    let F := (WithLp.equiv 2 (Fin r → ℝ)).symm
    have hF (z : Fin r → ℝ) : ‖(F z : EuclideanSpace ℝ (Fin r))‖ = rowNorm z := by
      rw [EuclideanSpace.norm_eq]
      simp only [F, WithLp.equiv_symm_apply_ofLp, Real.norm_eq_abs, sq_abs, rowNorm]
    have hAdd : F (v + w) = F v + F w := by
      apply (WithLp.equiv 2 (Fin r → ℝ)).injective
      change (F (v + w)).ofLp = (F v + F w).ofLp
      rw [WithLp.ofLp_add]
      rfl
    rw [← hF, ← hF v, ← hF w, hAdd]
    exact norm_add_le (F v) (F w)
  have hdiag : ((9 / 10 : ℝ) * gap) * rowNorm ((U * H) m) ≤
      rowNorm (((U * H) * L) m) := by
    have hc : 0 ≤ (9 / 10 : ℝ) * gap := by positivity
    unfold rowNorm
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg ((9 / 10 : ℝ) * gap))]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change ((9 / 10 : ℝ) * gap)^2 * ((U * H) m j)^2 ≤
      (((U * H) * Matrix.diagonal (fun k => lam (blockIndex hs k))) m j)^2
    rw [Matrix.mul_diagonal]
    calc
      _ = (((9 / 10 : ℝ) * gap) * |(U * H) m j|)^2 := by
        rw [mul_pow ((9 / 10 : ℝ) * gap), sq_abs]
      _ ≤ (|lam (blockIndex hs j)| * |(U * H) m j|)^2 :=
        pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (habs j) (abs_nonneg _)) 2
      _ = _ := by rw [mul_comm, ← abs_mul, sq_abs]
  let C : Matrix (Fin n) (Fin r) ℝ := U * (H * L - L * H)
  let X : Matrix (Fin n) (Fin r) ℝ := A * Ustar
  let Y : Matrix (Fin n) (Fin r) ℝ := A * (U * H - Ustar)
  have hsplit : (U * H) * L = C + (X + Y) := by
    dsimp only [C, X, Y]
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc U L H, ← hAU,
      Matrix.mul_assoc A U H, Matrix.mul_assoc U H L]
    abel
  have hupper : rowNorm (((U * H) * L) m) ≤
      rowNorm (C m) + (rowNorm (X m) + rowNorm (Y m)) := by
    rw [hsplit]
    calc
      rowNorm ((C + (X + Y)) m) ≤ rowNorm (C m) + rowNorm ((X + Y) m) :=
        htriangle _ _
      _ ≤ _ := add_le_add_right (htriangle (X m) (Y m)) _
  let t := rowNorm ((U * H) m)
  let c := rowNorm (C m)
  let z := rowNorm (X m) + rowNorm (Y m)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hsquare : (1 - b)^2 ≤ 1 := by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 2 - b by linarith)]
  have hcoef : 2 * (1 - b)^2 * e ≤ gap / 5 := calc
    _ ≤ 2 * 1 * e := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ gap / 5 := by linarith
  have hleft : (4 / 5 : ℝ) * c ≤ (1 - 2 * b) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have hright : 2 * (1 - b)^2 * e * t ≤ (gap / 5) * t :=
    mul_le_mul_of_nonneg_right hcoef ht
  have hct : (4 / 5 : ℝ) * c ≤ (gap / 5) * t :=
    hleft.trans ((show (1 - 2 * b) * c ≤ 2 * (1 - b)^2 * e * t from hcomm).trans hright)
  have htz : (9 / 10 : ℝ) * gap * t ≤ c + z := hdiag.trans hupper
  have hfin : t * gap ≤ 2 * z := by
    nlinarith [mul_nonneg hGap.le ht]
  change t ≤ (2 / gap) * z
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hGap).mpr hfin
  /- @proof-region region.target-node.session.214ac1161bd73b6a end -/

end Statlib.Imported

