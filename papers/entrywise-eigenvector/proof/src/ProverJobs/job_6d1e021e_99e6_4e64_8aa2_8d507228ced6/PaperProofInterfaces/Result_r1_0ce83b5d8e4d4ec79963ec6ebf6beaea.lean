import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.ProvedNodes
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base

namespace PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab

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

theorem paper_158000960e604483908feb67dc2053ab
    (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hGap : 0 < eigenGap hr hs lamStar) :
    let gap : ℝ := eigenGap hr hs lamStar
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let g : ℝ := ‖E‖ / gap
    let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
    let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
    let Lambda : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun j : Fin r => lam (blockIndex hs j))
    let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
    let Pdiff : Matrix (Fin n) (Fin n) ℝ := U * Uᵀ - Ustar * Ustarᵀ
    ‖H‖ ≤ 1 ∧
      (g ≤ 1 →
        Real.sqrt ‖H - matrixSign H‖ ≤ ‖Pdiff‖ ∧
        ((1 - g) * gap) * ‖Pdiff‖ ≤ ‖E * Ustar‖ ∧
        (1 - g) * ‖E * Ustar‖ ≤ ((1 - g) * gap) * g ∧
        ‖Lambda * H - H * Lambda‖ ≤ 2 * ‖E‖) ∧
      (g ≤ (1 : ℝ) / 2 →
        (g < (1 : ℝ) / 2 → IsUnit H ∧ (1 - 2 * g) * ‖H⁻¹‖ ≤ (1 - g) ^ 2) ∧
        ∀ m : Fin n,
          (1 - 2 * g) * rowNorm ((U * (H * Lambda - Lambda * H)) m) ≤
            2 * (1 - g) ^ 2 * ‖E‖ * rowNorm ((U * H) m))
:= by
  /- @proof-region region.root.6cebb20577ef begin -/
  intro gap E g U Ustar Lambda H Pdiff
  have hgap : 0 < gap := hGap
  have hg0 : 0 ≤ g := div_nonneg (norm_nonneg _) hgap.le
  have hEg : gap * g = ‖E‖ := by
    change gap * (‖E‖ / gap) = ‖E‖
    field_simp
  have hindex : Function.Injective (blockIndex hs) := by
    intro i j hij
    have hv := congrArg Fin.val hij
    change s + i.val = s + j.val at hv
    exact Fin.ext (by omega)
  have hcols (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ * B = 1) :
      let C : Matrix (Fin n) (Fin r) ℝ := fun i j => B i (blockIndex hs j)
      Cᵀ * C = 1 := by
    intro C
    ext i j
    calc
      (Cᵀ * C) i j = (Bᵀ * B) (blockIndex hs i) (blockIndex hs j) := rfl
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
        rw [hB, Matrix.one_apply, Matrix.one_apply]
        simp only [hindex.eq_iff]
  have hU := hcols Q hEig.2.1
  have hV := hcols Qstar hEigStar.2.1
  change Uᵀ * U = 1 at hU
  change Ustarᵀ * Ustar = 1 at hV
  have htrans {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) : ‖Bᵀ‖ = ‖B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose B
  have hcontract {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) (hB : Bᵀ * B = 1) : ‖B‖ ≤ 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB] at hsq
    have hone : ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ ≤ 1 := by
      have hd : (1 : Matrix (Fin b) (Fin b) ℝ) = Matrix.diagonal (fun _ => 1) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [hd, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
    nlinarith [norm_nonneg B]
  have hUt : ‖Uᵀ‖ ≤ 1 := (htrans U).trans_le (hcontract U hU)
  have hVn : ‖Ustar‖ ≤ 1 := hcontract Ustar hV
  have hH : ‖H‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul Uᵀ Ustar).trans (mul_le_one₀ hUt (norm_nonneg _) hVn)
  have hEV : ‖E * Ustar‖ ≤ ‖E‖ := by
    calc
      _ ≤ ‖E‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖E‖ * 1 := mul_le_mul_of_nonneg_left hVn (norm_nonneg _)
      _ = _ := mul_one _
  let mu : ℝ := 1 - ‖H - matrixSign H‖
  let W : Matrix (Fin n) (Fin r) ℝ := (1 - U * Uᵀ) * Ustar
  have hproj : ‖Pdiff‖ ^ 2 = ‖W‖ ^ 2 ∧ ‖W‖ ^ 2 = 1 - mu ^ 2 :=
    projector_distance_03f9bced n r hr U Ustar hU hV
  have hZW : ‖Pdiff‖ = ‖W‖ := by
    have h := hproj.1
    nlinarith [norm_nonneg Pdiff, norm_nonneg W]
  have hres (hg : g ≤ 1) : (1 - g) * gap * ‖Pdiff‖ ≤ ‖E * Ustar‖ := by
    rcases lt_or_eq_of_le hg with hlt | heq
    · have hsmall : ‖E‖ < gap := (div_lt_iff₀ hgap).mp hlt |>.trans_eq (one_mul _)
      have hh : (gap - ‖E‖) * ‖W‖ ≤ ‖E * Ustar‖ :=
        masked_block_residual_dab4fcc7 n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hsmall
      have he : (1 - g) * gap = gap - ‖E‖ := by nlinarith [hEg]
      rwa [he, hZW]
    · simpa [heq] using (norm_nonneg (E * Ustar))
  have hres2 (hg : g ≤ 1) : (1 - g) * ‖E * Ustar‖ ≤ (1 - g) * gap * g := by
    rw [mul_assoc, hEg]
    exact mul_le_mul_of_nonneg_left hEV (sub_nonneg.mpr hg)
  let LambdaStar : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => lamStar (blockIndex hs j))
  have hL : ‖LambdaStar - Lambda‖ ≤ ‖E‖ := by
    change ‖Matrix.diagonal (fun j : Fin r => lamStar (blockIndex hs j)) -
      Matrix.diagonal (fun j : Fin r => lam (blockIndex hs j))‖ ≤ ‖E‖
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg E)).2 (fun j => ?_)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      ordered_basis_weyl_872ebfc6 n A Astar lam lamStar Q Qstar hEig hEigStar (blockIndex hs j)
  have heigs (M B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
      (hb : OrderedEigenbasis M b B) :
      let C : Matrix (Fin n) (Fin r) ℝ := fun i j => B i (blockIndex hs j)
      let L : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => b (blockIndex hs j))
      M * C = C * L ∧ Cᵀ * M = L * Cᵀ := by
    intro C L
    have hMB : M * B = B * Matrix.diagonal b := by
      rw [hb.2.2, Matrix.mul_assoc, hb.2.1, Matrix.mul_one]
    have heq : M * C = C * L := by
      ext i j
      change (M * B) i (blockIndex hs j) = _
      rw [hMB, Matrix.mul_diagonal]
      change B i (blockIndex hs j) * b (blockIndex hs j) =
        (C * Matrix.diagonal (fun j : Fin r => b (blockIndex hs j))) i j
      rw [Matrix.mul_diagonal]
    have hsM : Mᵀ = M := by
      rw [hb.2.2]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    refine ⟨heq, ?_⟩
    have heqT := congrArg Matrix.transpose heq
    simp only [Matrix.transpose_mul, hsM] at heqT
    have hLT : Lᵀ = L := Matrix.diagonal_transpose _
    rwa [hLT] at heqT
  have hAU : Uᵀ * A = Lambda * Uᵀ := (heigs A Q lam hEig).2
  have hAV : Astar * Ustar = Ustar * LambdaStar := (heigs Astar Qstar lamStar hEigStar).1
  have hcommEq : Lambda * H - H * Lambda = Uᵀ * (E * Ustar) + H * (LambdaStar - Lambda) := by
    change Lambda * (Uᵀ * Ustar) - (Uᵀ * Ustar) * Lambda =
      Uᵀ * ((A - Astar) * Ustar) + (Uᵀ * Ustar) * (LambdaStar - Lambda)
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ A Ustar, hAU,
      Matrix.mul_assoc Lambda Uᵀ Ustar, hAV, ← Matrix.mul_assoc Uᵀ Ustar LambdaStar,
      Matrix.mul_sub]
    abel
  have hcomm : ‖Lambda * H - H * Lambda‖ ≤ 2 * ‖E‖ := by
    rw [hcommEq]
    calc
      _ ≤ ‖Uᵀ * (E * Ustar)‖ + ‖H * (LambdaStar - Lambda)‖ := norm_add_le _ _
      _ ≤ ‖Uᵀ‖ * ‖E * Ustar‖ + ‖H‖ * ‖LambdaStar - Lambda‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * ‖E‖ + 1 * ‖E‖ := add_le_add
        (mul_le_mul hUt hEV (norm_nonneg _) zero_le_one)
        (mul_le_mul hH hL (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hprofile : 0 ≤ mu ∧ (0 < mu → IsUnit H ∧ ‖H⁻¹‖ ≤ mu⁻¹) := by
    let d := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H)
    let sig : Fin r → ℝ := fun j => d.sigma j j
    have hsvd (D : Statlib.HighDim.Vocabulary.SVD H) :
        D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧
        H = D.U * Matrix.diagonal (fun j => D.sigma j j) * D.Vᵀ ∧
        ∀ j, 0 ≤ D.sigma j j := by
      have hdiag : D.sigma = Matrix.diagonal (fun j => D.sigma j j) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp
        · rw [Matrix.diagonal_apply, if_neg hij]
          exact D.hsigma_diag i j (fun hv => hij (Fin.ext hv))
      refine ⟨D.hU_orth, D.hV_orth, ?_, fun j => D.hsigma_nonneg j j⟩
      calc
        H = D.U * D.sigma * D.Vᵀ := D.h_eq
        _ = _ := congrArg (fun M => D.U * M * D.Vᵀ) hdiag
    obtain ⟨hl, hr', hHfact, hsig0⟩ := hsvd d
    have hsign : matrixSign H = d.U * d.Vᵀ := rfl
    have hl' : d.U * d.Uᵀ = 1 := mul_eq_one_comm.mp hl
    have hmulL (B C : Matrix (Fin r) (Fin r) ℝ) (hb : ‖B‖ ≤ 1) : ‖B * C‖ ≤ ‖C‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg C))
    have hmulR (B C : Matrix (Fin r) (Fin r) ℝ) (hc : ‖C‖ ≤ 1) : ‖B * C‖ ≤ ‖B‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by simpa using mul_le_mul_of_nonneg_left hc (norm_nonneg B))
    have hln := hcontract d.U hl
    have hrn := hcontract d.V hr'
    have hltn : ‖d.Uᵀ‖ ≤ 1 := (htrans d.U).trans_le hln
    have hrtn : ‖d.Vᵀ‖ ≤ 1 := (htrans d.V).trans_le hrn
    have hconj (B : Matrix (Fin r) (Fin r) ℝ) : ‖d.U * B * d.Vᵀ‖ = ‖B‖ := by
      apply le_antisymm ((hmulR _ _ hrtn).trans (hmulL _ _ hln))
      have hh := (hmulR (d.Uᵀ * (d.U * B * d.Vᵀ)) d.V hrn).trans
        (hmulL d.Uᵀ (d.U * B * d.Vᵀ) hltn)
      rw [← Matrix.mul_assoc d.Uᵀ (d.U * B) d.Vᵀ,
        ← Matrix.mul_assoc d.Uᵀ d.U B, hl, Matrix.one_mul,
        Matrix.mul_assoc B d.Vᵀ d.V, hr', Matrix.mul_one] at hh
      exact hh
    have hsig1 (j : Fin r) : sig j ≤ 1 := by
      have hb : ‖sig‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_diagonal, ← hconj, ← hHfact]
        exact hH
      have h0 : 0 ≤ sig j := hsig0 j
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using
        (pi_norm_le_iff_of_nonneg zero_le_one).1 hb j
    have hsignD : ‖H - matrixSign H‖ = ‖fun j : Fin r => sig j - 1‖ := by
      have he : H - matrixSign H = d.U * (Matrix.diagonal sig - 1) * d.Vᵀ := by
        calc
          _ = (d.U * Matrix.diagonal sig - d.U) * d.Vᵀ := by
            rw [Matrix.sub_mul, ← hHfact, hsign]
          _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one]
      rw [he, hconj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    have hsle : ‖H - matrixSign H‖ ≤ 1 := by
      rw [hsignD]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => ?_)
      change ‖sig j - 1‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hsig1 j))]
      have h0 : 0 ≤ sig j := hsig0 j
      linarith
    refine ⟨sub_nonneg.mpr hsle, ?_⟩
    intro hm
    have hms (j : Fin r) : mu ≤ sig j := by
      let f : Fin r → ℝ := fun i => sig i - 1
      have hh := (pi_norm_le_iff_of_nonneg (norm_nonneg f)).1 le_rfl j
      change ‖sig j - 1‖ ≤ ‖fun i : Fin r => sig i - 1‖ at hh
      rw [← hsignD, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hsig1 j))] at hh
      change 1 - ‖H - matrixSign H‖ ≤ sig j
      linarith only [hh]
    let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun j => (sig j)⁻¹)
    have hDI : Matrix.diagonal sig * Dinv = 1 := by
      change Matrix.diagonal sig * Matrix.diagonal (fun j => (sig j)⁻¹) = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      exact mul_inv_cancel₀ (hm.trans_le (hms j)).ne'
    let K := d.V * Dinv * d.Uᵀ
    have hHK : H * K = 1 := by
      change H * (d.V * Dinv * d.Uᵀ) = 1
      calc
        _ = (d.U * Matrix.diagonal sig * d.Vᵀ) * (d.V * Dinv * d.Uᵀ) :=
          congrArg (fun B : Matrix (Fin r) (Fin r) ℝ => B * (d.V * Dinv * d.Uᵀ)) hHfact
        _ = _ := by
          rw [← Matrix.mul_assoc (d.U * Matrix.diagonal sig * d.Vᵀ) (d.V * Dinv) d.Uᵀ,
            Matrix.mul_assoc (d.U * Matrix.diagonal sig) d.Vᵀ (d.V * Dinv),
            ← Matrix.mul_assoc d.Vᵀ d.V Dinv, hr', Matrix.one_mul,
            Matrix.mul_assoc d.U (Matrix.diagonal sig) Dinv, hDI, Matrix.mul_one, hl']
    refine ⟨isUnit_of_mul_eq_one K hHK, ?_⟩
    rw [Matrix.inv_eq_right_inv hHK]
    change ‖d.V * Dinv * d.Uᵀ‖ ≤ mu⁻¹
    calc
      _ ≤ ‖d.V * Dinv‖ := hmulR _ _ hltn
      _ ≤ ‖Dinv‖ := hmulL _ _ hrn
      _ ≤ _ := by
        change ‖Matrix.diagonal (fun j : Fin r => (sig j)⁻¹)‖ ≤ mu⁻¹
        rw [Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)).2 (fun j => ?_)
        have hj := hm.trans_le (hms j)
        change ‖(sig j)⁻¹‖ ≤ mu⁻¹
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hj.le)]
        exact (inv_le_inv₀ hj hm).2 (hms j)
  have hZsq := hproj.1.trans hproj.2
  have hsignSq : ‖H - matrixSign H‖ ≤ ‖Pdiff‖ ^ 2 := by
    have hmu1 : mu ≤ 1 := sub_le_self _ (norm_nonneg _)
    have ht := mul_nonneg hprofile.1 (sub_nonneg.mpr hmu1)
    have he : mu = 1 - ‖H - matrixSign H‖ := rfl
    linarith only [hZsq, he, show mu - mu ^ 2 ≥ 0 by nlinarith only [ht]]
  have hstrict (hg : g < (1 : ℝ) / 2) : IsUnit H ∧ (1 - 2 * g) * ‖H⁻¹‖ ≤ (1 - g) ^ 2 := by
    have hg1 : g ≤ 1 := by linarith
    have hp : 0 ≤ 1 - g := sub_nonneg.mpr hg1
    have hscale : (1 - g) * ‖Pdiff‖ ≤ g := by
      apply le_of_mul_le_mul_left _ hgap
      calc
        gap * ((1 - g) * ‖Pdiff‖) = (1 - g) * gap * ‖Pdiff‖ := by ring
        _ ≤ ‖E * Ustar‖ := hres hg1
        _ ≤ ‖E‖ := hEV
        _ = gap * g := hEg.symm
    have hsq : (1 - g) ^ 2 * ‖Pdiff‖ ^ 2 ≤ g ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hp (norm_nonneg _)) hg0).2 hscale
    have ht := (mul_le_mul_of_nonneg_left hsignSq (sq_nonneg (1 - g))).trans hsq
    have he : ‖H - matrixSign H‖ = 1 - mu := by dsimp [mu]; ring
    rw [he] at ht
    have hb : 1 - 2 * g ≤ (1 - g) ^ 2 * mu := by nlinarith only [ht]
    have hh : 0 < 1 - 2 * g := by linarith
    have hm : 0 < mu := by
      by_contra! hm
      have hnp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - g)) hm
      linarith only [hb, hh, hnp]
    obtain ⟨hu, hinv⟩ := hprofile.2 hm
    refine ⟨hu, (mul_le_mul_of_nonneg_left hinv hh.le).trans ?_⟩
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hm).2 hb
  have hrowPos (x : Fin r → ℝ) : 0 ≤ rowNorm x := Real.sqrt_nonneg _
  have hrow (B : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
      (m : Fin n) : rowNorm ((B * M) m) ≤ rowNorm (B m) * ‖M‖ := by
    have hv (x : Fin r → ℝ) : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm x‖ = rowNorm x := by
      rw [EuclideanSpace.norm_eq, rowNorm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      change ‖x i‖ ^ 2 = x i ^ 2
      simp [Real.norm_eq_abs]
    have he : Mᵀ.mulVec (B m) = (B * M) m := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rfl
    have hh := Matrix.l2_opNorm_mulVec Mᵀ ((EuclideanSpace.equiv (Fin r) ℝ).symm (B m))
    change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Mᵀ.mulVec (B m))‖ ≤
      ‖Mᵀ‖ * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (B m)‖ at hh
    simpa only [he, hv, htrans, mul_comm] using hh
  refine ⟨hH, ?_, ?_⟩
  · intro hg
    exact ⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsignSq⟩, hres hg, hres2 hg, hcomm⟩
  · intro hg
    refine ⟨hstrict, ?_⟩
    intro m
    rcases lt_or_eq_of_le hg with hlt | heq
    · let M := H * Lambda - Lambda * H
      change (1 - 2 * g) * rowNorm ((U * M) m) ≤ _
      have hM : ‖M‖ ≤ 2 * ‖E‖ := by
        change ‖H * Lambda - Lambda * H‖ ≤ _
        rw [← neg_sub (Lambda * H) (H * Lambda), norm_neg]
        exact hcomm
      obtain ⟨hu, hinv⟩ := hstrict hlt
      have hu' : (U * H) * H⁻¹ = U := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hu), Matrix.mul_one]
      have hrowU := hrow (U * H) H⁻¹ m
      rw [hu'] at hrowU
      have hc : 0 ≤ 1 - 2 * g := by linarith
      calc
        _ ≤ (1 - 2 * g) * (rowNorm (U m) * ‖M‖) :=
          mul_le_mul_of_nonneg_left (hrow U M m) hc
        _ ≤ (1 - 2 * g) * ((rowNorm ((U * H) m) * ‖H⁻¹‖) * ‖M‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrowU (norm_nonneg _)) hc
        _ = ((1 - 2 * g) * ‖H⁻¹‖) * ‖M‖ * rowNorm ((U * H) m) := by ring
        _ ≤ (1 - g) ^ 2 * (2 * ‖E‖) * rowNorm ((U * H) m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hinv hM (norm_nonneg _) (sq_nonneg _)) (hrowPos _)
        _ = _ := by ring
    · have hz : 1 - 2 * g = 0 := by linarith
      rw [hz, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (norm_nonneg _)) (hrowPos _)
  /- @proof-region region.root.6cebb20577ef end -/

end Statlib.Imported

