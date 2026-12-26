import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_3512354562_02618ae6_279586e1
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_3638125650_f4e6caa8_e9f04711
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
theorem localized_product_bound_6f5c7bfe : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hGap : 0 < eigenGap hr hs lamStar)
    (gamma : ℝ) (hGammaNonneg : 0 ≤ gamma) (hGammaSmall : gamma ≤ (1 : ℝ) / 32)
    (hSpectral : ‖A - Astar‖ ≤ gamma * eigenGap hr hs lamStar)
    (hRow : twoToInf A ≤ 2 * gamma * eigenGap hr hs lamStar)
    (m : Fin n),
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
    let selected : Fin r → ℝ := fun j => lamStar (blockIndex hs j)
    let L : ℝ :=
      Finset.univ.sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩) (fun j : Fin r => |selected j|)
    ‖(A - zeroRowCol A m) * (U * H)‖ ≤ ((6 : ℝ) / 5) * rowNorm ((U * H) m) * L := by
  /- @proof-region region.target-node.session.9009af7fc3b24e5b begin -/
  classical
  intro n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap gamma hGammaNonneg
    hGammaSmall hSpectral hRow m U Ustar H selected L
  let d := eigenGap hr hs lamStar
  let e := ‖A - Astar‖
  let g := e / d
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => lam (blockIndex hs j))
  let V := U * H
  let t := rowNorm (V m)
  have hd : 0 < d := hGap
  have he : e ≤ gamma * d := hSpectral
  have hg : g ≤ gamma := (div_le_iff₀ hd).2 he
  have hg0 : 0 ≤ g := div_nonneg (norm_nonneg _) hd.le
  have hg32 : g ≤ (1 : ℝ) / 32 := hg.trans hGammaSmall
  have hdL : d ≤ L := by
    let j : Fin r := ⟨0, hr⟩
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin r => |selected j|) (Finset.mem_univ j))
    unfold d eigenGap
    dsimp only
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (fun j : Fin r => |lamStar (blockIndex hs j)|) (Finset.mem_univ j)))
  have hL : 0 ≤ L := hd.le.trans hdL
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have heL : e ≤ L / 32 := by
    calc
      e ≤ gamma * d := he
      _ ≤ (1 / 32 : ℝ) * L := mul_le_mul hGammaSmall hdL hd.le (by norm_num)
      _ = L / 32 := by ring
  have hRowL : twoToInf A ≤ L / 16 := by
    calc
      twoToInf A ≤ 2 * gamma * d := hRow
      _ ≤ (1 / 16 : ℝ) * L := mul_le_mul (by linarith) hdL hd.le (by norm_num)
      _ = L / 16 := by ring
  have hAux := PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab
    n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap
  have hComm : (1 - 2 * g) * rowNorm ((U * (H * D - D * H)) m) ≤
      2 * (1 - g)^2 * e * t := by
    exact (hAux.2.2 (show g ≤ 1 / 2 by linarith)).2 m
  have hComm' : rowNorm ((U * (H * D - D * H)) m) ≤ (1 / 15 : ℝ) * t * L := by
    let x := rowNorm ((U * (H * D - D * H)) m)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hcoef : (1 - g)^2 ≤ 1 := by nlinarith [mul_nonneg hg0 (show 0 ≤ 2 - g by linarith)]
    have hb : (15 / 16 : ℝ) * x ≤ 2 * e * t := calc
      _ ≤ (1 - 2 * g) * x := mul_le_mul_of_nonneg_right (by linarith) hx
      _ ≤ 2 * (1 - g)^2 * e * t := hComm
      _ ≤ 2 * e * t := by
        have he0 : 0 ≤ e := norm_nonneg (A - Astar)
        gcongr
        linarith
    have hc := mul_le_mul_of_nonneg_right heL ht
    change x ≤ _
    nlinarith only [hb, hc]
  have symm_of_eig (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ) (h : OrderedEigenbasis M l P) : M.IsSymm := by
    change Mᵀ = M
    rw [h.2.2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hh : (Matrix.diagonal l)ᵀ = Matrix.diagonal l := Matrix.isSymm_diagonal l
    rw [hh, Matrix.mul_assoc]
  have hSymm : A.IsSymm := symm_of_eig A lam Q hEig
  have hHA : A.IsHermitian := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hSymm
  have hHStar : Astar.IsHermitian := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm
    (symm_of_eig Astar lamStar Qstar hEigStar)
  have hLam (j : Fin r) : |lam (blockIndex hs j)| ≤ (33 / 32 : ℝ) * L := by
    let i := blockIndex hs j
    have hw := statopia_math_node_3638125650_f4e6caa8 n (by omega) A Astar hHA hHStar i
    rw [ordered_eigenbasis_sorted_eigenvalues_rev_02618ae6 n A hHA lam Q hEig i,
      ordered_eigenbasis_sorted_eigenvalues_rev_02618ae6 n Astar hHStar lamStar Qstar hEigStar i] at hw
    have hj : |lamStar i| ≤ L := Finset.le_sup' (fun k : Fin r => |selected k|) (Finset.mem_univ j)
    change |lam i - lamStar i| ≤ e at hw
    change |lam i| ≤ _
    have htri : |lam i| ≤ |lam i - lamStar i| + |lamStar i| := by
      simpa only [sub_add_cancel] using abs_add_le (lam i - lamStar i) (lamStar i)
    linarith only [hw, hj, htri, heL]
  have hAQ : A * Q = Q * Matrix.diagonal lam := by
    conv_lhs => rw [hEig.2.2, Matrix.mul_assoc, hEig.2.1, Matrix.mul_one]
  have hAU : A * U = U * D := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i (blockIndex hs j)) hAQ
    change (A * Q) i (blockIndex hs j) = (Q * Matrix.diagonal lam) i (blockIndex hs j) at h
    rw [Matrix.mul_diagonal] at h
    unfold D
    rw [Matrix.mul_diagonal]
    exact h
  let B := (A - zeroRowCol A m) * V
  have hBm : B m = (A * V) m := by
    funext j
    change ((A - zeroRowCol A m) * V) m j = (A * V) m j
    simp [Matrix.mul_apply, zeroRowCol]
  have hAV : A * V = V * D - U * (H * D - D * H) := by
    dsimp only [V]
    rw [← Matrix.mul_assoc A U H, hAU, Matrix.mul_sub,
      Matrix.mul_assoc U H D, Matrix.mul_assoc U D H, sub_sub_cancel]
  have row_sq {k : ℕ} (v : Fin k → ℝ) : rowNorm v ^ 2 = ∑ j, v j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (v j))
  have row_eucl {k : ℕ} (v : Fin k → ℝ) : ‖WithLp.toLp 2 v‖ = rowNorm v := by
    change ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ = _
    rw [EuclideanSpace.norm_eq]
    unfold rowNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖v j‖ ^ 2 = v j ^ 2
    simp [Real.norm_eq_abs]
  have row_sub {k : ℕ} (v w : Fin k → ℝ) : rowNorm (v - w) ≤ rowNorm v + rowNorm w := by
    rw [← row_eucl, ← row_eucl v, ← row_eucl w]
    exact norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k)) (WithLp.toLp 2 w)
  have hDiag : rowNorm ((V * D) m) ≤ (33 / 32 : ℝ) * L * t := by
    let c : ℝ := (33 / 32 : ℝ) * L
    have hc : 0 ≤ c := mul_nonneg (by norm_num) hL
    change rowNorm ((V * D) m) ≤ c * t
    have hdn : 0 ≤ rowNorm ((V * D) m) := Real.sqrt_nonneg _
    apply (sq_le_sq₀ hdn (mul_nonneg hc ht)).1
    rw [row_sq, mul_pow, show t ^ 2 = ∑ j, V m j ^ 2 from row_sq (V m), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    change ((V * Matrix.diagonal (fun k => lam (blockIndex hs k))) m j) ^ 2 ≤ _
    rw [Matrix.mul_diagonal, mul_pow, mul_comm (V m j ^ 2)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hj := (sq_le_sq₀ (abs_nonneg (lam (blockIndex hs j))) hc).2 (hLam j)
    simpa using hj
  have hMainRow : rowNorm (B m) ≤ (11 / 10 : ℝ) * t * L := by
    rw [hBm, hAV]
    change rowNorm ((V * D) m - (U * (H * D - D * H)) m) ≤ _
    have htri := row_sub ((V * D) m) ((U * (H * D - D * H)) m)
    nlinarith only [htri, hDiag, hComm', mul_nonneg ht hL]
  have hOff (i : Fin n) (hi : i ≠ m) (j : Fin r) : B i j = A i m * V m j := by
    change ((A - zeroRowCol A m) * V) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp [zeroRowCol]
    · intro k _ hk
      simp [zeroRowCol, hi, hk]
    · simp
  let S := (Finset.univ : Finset (Fin n)).erase m
  have hColSq : (∑ i ∈ S, A i m ^ 2) ≤ (L / 16) ^ 2 := by
    have hle : rowNorm (A m) ≤ L / 16 :=
      (le_ciSup (Finite.bddAbove_range (fun i : Fin n => rowNorm (A i))) m).trans hRowL
    have hsq := (sq_le_sq₀ (show 0 ≤ rowNorm (A m) from Real.sqrt_nonneg _)
      (by positivity : 0 ≤ L / 16)).2 hle
    rw [row_sq] at hsq
    calc
      (∑ i ∈ S, A i m ^ 2) = ∑ i ∈ S, A m i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hSymm.apply m i]
      _ ≤ ∑ i, A m i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun i _ _ => sq_nonneg (A m i))
      _ ≤ _ := hsq
  have hOffSq (i : Fin n) (hi : i ∈ S) : rowNorm (B i) ^ 2 = A i m ^ 2 * t ^ 2 := by
    rw [row_sq, show t ^ 2 = ∑ j, V m j ^ 2 from row_sq (V m), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hOff i (Finset.mem_erase.mp hi).1, mul_pow]
  let K : ℝ := (6 / 5 : ℝ) * t * L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hFrob : (∑ i, rowNorm (B i) ^ 2) ≤ K ^ 2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun i => rowNorm (B i) ^ 2) (Finset.mem_univ m)]
    change (∑ i ∈ S, rowNorm (B i) ^ 2) + rowNorm (B m) ^ 2 ≤ K ^ 2
    have hOffSum : (∑ i ∈ S, rowNorm (B i) ^ 2) = (∑ i ∈ S, A i m ^ 2) * t ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl hOffSq
    rw [hOffSum]
    have h1 := mul_le_mul_of_nonneg_right hColSq (sq_nonneg t)
    have h2 := (sq_le_sq₀ (show 0 ≤ rowNorm (B m) from Real.sqrt_nonneg _)
      (by positivity : 0 ≤ (11 / 10 : ℝ) * t * L)).2 hMainRow
    dsimp only [K]
    nlinarith only [h1, h2, sq_nonneg (t * L)]
  change ‖B‖ ≤ K
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B.mulVec x.ofLp)
  change ‖(Matrix.toEuclideanLin B) x‖ ≤ K * ‖x‖
  rw [Matrix.toEuclideanLin_apply]
  change ‖y‖ ≤ K * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hK (norm_nonneg x))).1
  have hy : ‖y‖ ^ 2 = ∑ i, (B.mulVec x.ofLp i) ^ 2 := by
    change ‖WithLp.toLp 2 (B.mulVec x.ofLp)‖ ^ 2 = _
    rw [row_eucl, row_sq]
  rw [hy, mul_pow]
  calc
    (∑ i, (B.mulVec x.ofLp i) ^ 2) ≤ ∑ i, rowNorm (B i) ^ 2 * ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      let z : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (B i)
      have hinner : inner ℝ x z = B.mulVec x.ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        rfl
      have hz : ‖z‖ = rowNorm (B i) := row_eucl (B i)
      have habs := abs_real_inner_le_norm x z
      rw [hinner, hz, mul_comm ‖x‖] at habs
      have hsquare := (sq_le_sq₀ (abs_nonneg (B.mulVec x.ofLp i))
        (show 0 ≤ rowNorm (B i) * ‖x‖ from mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).2 habs
      simpa [mul_pow] using hsquare
    _ = (∑ i, rowNorm (B i) ^ 2) * ‖x‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ K ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hFrob (sq_nonneg _)
  /- @proof-region region.target-node.session.9009af7fc3b24e5b end -/

end Statlib.Imported

