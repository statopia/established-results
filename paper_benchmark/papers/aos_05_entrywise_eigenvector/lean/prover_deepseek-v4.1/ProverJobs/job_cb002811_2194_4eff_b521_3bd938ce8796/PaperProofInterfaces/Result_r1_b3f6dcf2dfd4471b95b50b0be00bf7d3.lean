import Lean
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.ExternalNodes.Node_ead2b7e68b5e47d68f72
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.Vocabulary
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.ProvedNodes
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.Base

namespace PaperProofTasks.job_paper_225a90fc335844d5a48ce223131863dc

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_225a90fc335844d5a48ce223131863dc
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian) :
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let gammaBar : ℝ :=
      Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar
    0 < dStar → gammaBar ≤ (1 : ℝ) / 10 →
    ∀ m : Fin n,
      l2VecNorm (fun j : Fin r => (U * H) m j) ≤
          (2 : ℝ) / dStar *
            (l2VecNorm (fun k : Fin r => (A * Ustar) m k) +
              l2VecNorm (fun k : Fin r => (A * (U * H - Ustar)) m k)) ∧
      l2VecNorm (fun j : Fin r => (U * H - A * Ustar * LamStar⁻¹) m j) ≤
          (6 * gammaBar / dStar) *
              l2VecNorm (fun k : Fin r => (A * Ustar) m k) +
            (2 : ℝ) / dStar *
              l2VecNorm (fun k : Fin r => (A * (U * H - Ustar)) m k)
:= by
  /- @proof-region region.root.b50e1d14b7ca begin -/
  dsimp only
  intro hd hg m
  let lam : Fin n → ℝ := sortedEigenvalues A hA
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let Lam : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lam hsr
  let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  let d : ℝ := deltaStar lamStar hr hsr
  let γ : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / d
  have hn : 0 < n := by omega
  let idx : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
  have hnorm (v : Fin r → ℝ) :
      l2VecNorm v = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
    calc
      l2VecNorm v = Real.sqrt (∑ i, v i ^ 2) := by
        simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
      _ = Real.sqrt (∑ i, ‖(Statlib.HighDim.Vocabulary.toEuclidean v).ofLp i‖ ^ 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp [Statlib.HighDim.Vocabulary.toEuclidean, Real.norm_eq_abs]
      _ = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
        rw [EuclideanSpace.norm_eq]
  have hcol (k : Fin r) :
      A.mulVec (fun i => U i k) = lam (idx k) • (fun i => U i k) := by
    simpa [U, eigenBlock, sortedEigenvectorBasis, sortedEigenvalues, idx,
      OrthonormalBasis.reindex_apply] using
        (hA.mulVec_eigenvectorBasis (eigenOrderPerm A hA (idx k)))
  have hAU : A * U = U * Lam := by
    ext i k
    change (A.mulVec fun j => U j k) i = (U.mulVec fun j => Lam j k) i
    rw [congr_fun (hcol k) i]
    change lam (idx k) * U i k = ∑ j, U i j * Lam j k
    rw [Finset.sum_eq_single k]
    · simp [Lam, eigenBlockDiag, idx, mul_comm]
    · intro b _ hb
      simp [Lam, eigenBlockDiag, hb]
    · intro hnot
      exact (hnot (Finset.mem_univ k)).elim
  have hrow_mul (v : Fin r → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
      l2VecNorm (fun j => ∑ k, v k * M k j) ≤ l2VecNorm v * ‖M‖ := by
    rw [hnorm (fun j => ∑ k, v k * M k j), hnorm v]
    have h := Matrix.l2_opNorm_mulVec M.transpose
      (Statlib.HighDim.Vocabulary.toEuclidean v)
    have ht : ‖M.transpose‖ = ‖M‖ := by
      have hc := Matrix.l2_opNorm_conjTranspose M
      have hconj : M.transpose = M.conjTranspose := by
        ext i j
        simp [Matrix.conjTranspose_apply]
      rw [hconj]
      exact hc
    calc
      ‖Statlib.HighDim.Vocabulary.toEuclidean (fun j => ∑ k, v k * M k j)‖
          = ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
                ((M.transpose).mulVec
                  (Statlib.HighDim.Vocabulary.toEuclidean v).ofLp)‖ := by
            congr 1
            ext j
            simp only [Statlib.HighDim.Vocabulary.toEuclidean, Matrix.mulVec,
              Matrix.transpose_apply]
            change ∑ k, v k * M k j = ∑ k, M k j * v k
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_comm]
      _ ≤ ‖M.transpose‖ * ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := h
      _ = ‖M‖ * ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by rw [ht]
      _ = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ * ‖M‖ := by rw [mul_comm]
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hd_le_absMin : d ≤ absEigMin lamStar hsr := by
    dsimp [d, deltaStar]
    split_ifs <;> simp [min_le_iff]
  have hd_le_star (k : Fin r) : d ≤ |lamStar (idx k)| := by
    have h := Finite.ciInf_le
      (fun j : Fin r => |lamStar ⟨s + j.1, by have hj := j.2; omega⟩|) k
    exact le_trans hd_le_absMin (by simpa [absEigMin, idx] using h)
  have hγ_nonneg : 0 ≤ γ := by
    dsimp [γ]
    exact div_nonneg (by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact norm_nonneg _) (le_of_lt hd)
  have hγ_le : γ ≤ (1 : ℝ) / 10 := by
    simpa [γ, d] using hg
  have hγ_lt_half : γ < (1 : ℝ) / 2 := by linarith
  have hopE : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) = γ * d := by
    dsimp [γ]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
  have hdiff_le (k : Fin r) : |lam (idx k) - lamStar (idx k)| ≤ γ * d := by
    have hw := ext_weyl_s_inequality_stewart_and_sun_1990_chp_iv_4e38c0b2
      n hn A Astar hA hAstar (idx k)
    simpa [lam, lamStar, idx, hopE] using hw
  have hlam_lower (k : Fin r) : (1 - γ) * d ≤ |lam (idx k)| := by
    have htri : |lamStar (idx k)| ≤ |lam (idx k)| + |lam (idx k) - lamStar (idx k)| := by
      have h := abs_add_le (lam (idx k)) (lamStar (idx k) - lam (idx k))
      rw [abs_sub_comm (lamStar (idx k)) (lam (idx k))] at h
      simpa using h
    have hlowStar := hd_le_star k
    have hdiff := hdiff_le k
    nlinarith
  have hlamStar_pos (k : Fin r) : 0 < |lamStar (idx k)| :=
    lt_of_lt_of_le hd (hd_le_star k)
  have hlam_pos (k : Fin r) : 0 < |lam (idx k)| := by
    have hc : 0 < (1 - γ) * d := by nlinarith
    exact lt_of_lt_of_le hc (hlam_lower k)
  let w : Fin r → ℝ := fun k => (lam (idx k))⁻¹
  let wStar : Fin r → ℝ := fun k => (lamStar (idx k))⁻¹
  have hLam_diag : Lam = Matrix.diagonal (fun k => lam (idx k)) := rfl
  have hLamStar_diag : LamStar = Matrix.diagonal (fun k => lamStar (idx k)) := rfl
  have hinvLam_mul : Lam * Matrix.diagonal w = 1 := by
    rw [hLam_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [w, mul_inv_cancel₀ (abs_pos.mp (hlam_pos i))]
    · simp [hij]
  have hinvLam : Lam⁻¹ = Matrix.diagonal w := Matrix.inv_eq_right_inv hinvLam_mul
  have hinvLamStar_mul : LamStar * Matrix.diagonal wStar = 1 := by
    rw [hLamStar_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [wStar, mul_inv_cancel₀ (abs_pos.mp (hlamStar_pos i))]
    · simp [hij]
  have hinvLamStar : LamStar⁻¹ = Matrix.diagonal wStar :=
    Matrix.inv_eq_right_inv hinvLamStar_mul
  have hc_pos : 0 < (1 - γ) * d := by nlinarith
  have hLam_inv_norm : ‖Lam⁻¹‖ ≤ ((1 - γ) * d)⁻¹ := by
    rw [hinvLam, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonempty]
    intro k
    have hk := inv_anti₀ hc_pos (hlam_lower k)
    simpa [w, abs_inv, Real.norm_eq_abs] using hk
  have hLamStar_inv_norm : ‖LamStar⁻¹‖ ≤ d⁻¹ := by
    rw [hinvLamStar, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonempty]
    intro k
    have hk := inv_anti₀ hd (hd_le_star k)
    simpa [wStar, abs_inv, Real.norm_eq_abs] using hk
  have hnorm_add (v u : Fin r → ℝ) :
      l2VecNorm (fun j => v j + u j) ≤ l2VecNorm v + l2VecNorm u := by
    rw [hnorm, hnorm, hnorm]
    have h := norm_add_le (Statlib.HighDim.Vocabulary.toEuclidean v)
      (Statlib.HighDim.Vocabulary.toEuclidean u)
    simpa [Statlib.HighDim.Vocabulary.toEuclidean] using h
  let x : ℝ := l2VecNorm (fun j => (U * H) m j)
  let p : ℝ := l2VecNorm (fun k => (A * Ustar) m k)
  let q : ℝ := l2VecNorm (fun k => (A * (U * H - Ustar)) m k)
  let y : ℝ := l2VecNorm (fun j => (U * H - A * Ustar * Lam⁻¹) m j)
  let z : ℝ := l2VecNorm (fun j => (U * H - A * Ustar * LamStar⁻¹) m j)
  have hModel :=
    PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
      n r s hr hsr A Astar hA hAstar hd
  dsimp only at hModel
  have hModelHalf := hModel.2.2 (by simpa [γ, d] using hγ_lt_half)
  have hB2 := hModelHalf.2 m
  have hLam_mul_inv : Lam * Lam⁻¹ = 1 := by
    rw [hinvLam]
    exact hinvLam_mul
  have hIdentity : U * H * Lam - A * Ustar =
      U * (H * Lam - Lam * H) + A * (U * H - Ustar) := by
    rw [Matrix.mul_sub, Matrix.mul_sub]
    have h1 : A * (U * H) = U * Lam * H := by rw [← Matrix.mul_assoc, hAU]
    rw [h1]
    simp only [Matrix.mul_assoc]
    abel
  have hYdecomp : U * H - A * Ustar * Lam⁻¹ =
      (U * (H * Lam - Lam * H)) * Lam⁻¹ +
        (A * (U * H - Ustar)) * Lam⁻¹ := by
    calc
      U * H - A * Ustar * Lam⁻¹ = (U * H * Lam - A * Ustar) * Lam⁻¹ := by
        simp only [Matrix.sub_mul, Matrix.mul_assoc, hLam_mul_inv, Matrix.mul_one]
      _ = ((U * (H * Lam - Lam * H)) +
            A * (U * H - Ustar)) * Lam⁻¹ := by rw [hIdentity]
      _ = (U * (H * Lam - Lam * H)) * Lam⁻¹ +
            (A * (U * H - Ustar)) * Lam⁻¹ := by rw [Matrix.add_mul]
  have hnorm_nonneg (v : Fin r → ℝ) : 0 ≤ l2VecNorm v := by
    rw [l2VecNorm]
    exact Real.sqrt_nonneg _
  have hrow_mat (V : Matrix (Fin n) (Fin r) ℝ)
      (M : Matrix (Fin r) (Fin r) ℝ) :
      l2VecNorm (fun j => (V * M) m j) ≤
        l2VecNorm (fun k => V m k) * ‖M‖ := by
    simpa [Matrix.mul_apply] using hrow_mul (fun k => V m k) M
  have hop_nonneg : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact norm_nonneg _
  let rcoef : ℝ :=
    (2 * (1 - γ) ^ 2 / (1 - 2 * γ)) *
      Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar)
  let c : ℝ := 2 * γ / (1 - 2 * γ)
  let b : ℝ := ((1 - γ) * d)⁻¹
  have hrcoef_nonneg : 0 ≤ rcoef := by
    dsimp [rcoef]
    have hden : 0 < 1 - 2 * γ := by linarith
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hden))
      hop_nonneg
  have hcoef_bound : rcoef * b ≤ c := by
    dsimp [rcoef, b, c]
    rw [hopE]
    have h1 : 0 < 1 - 2 * γ := by linarith
    have h2 : 0 < 1 - γ := by linarith
    have hdne : d ≠ 0 := ne_of_gt hd
    have h1ne : 1 - γ ≠ 0 := ne_of_gt h2
    have h2ne : 1 - 2 * γ ≠ 0 := ne_of_gt h1
    have hsub : γ * d * ((1 - γ) * d)⁻¹ = γ * (1 - γ)⁻¹ := by
      field_simp [hdne, h1ne]
    have hrewrite :
        (2 * (1 - γ) ^ 2 / (1 - 2 * γ)) * (γ * (1 - γ)⁻¹) =
          (2 * γ / (1 - 2 * γ)) * (1 - γ) := by
      field_simp [h1ne, h2ne]
    calc
      (2 * (1 - γ) ^ 2 / (1 - 2 * γ)) * (γ * d) * ((1 - γ) * d)⁻¹
          = (2 * (1 - γ) ^ 2 / (1 - 2 * γ)) *
              (γ * d * ((1 - γ) * d)⁻¹) := by ring
      _ = (2 * (1 - γ) ^ 2 / (1 - 2 * γ)) * (γ * (1 - γ)⁻¹) := by rw [hsub]
      _ = (2 * γ / (1 - 2 * γ)) * (1 - γ) := hrewrite
      _ ≤ 2 * γ / (1 - 2 * γ) := by
        have hc_nonneg : 0 ≤ 2 * γ / (1 - 2 * γ) :=
          div_nonneg (by linarith) (le_of_lt h1)
        calc
          (2 * γ / (1 - 2 * γ)) * (1 - γ) ≤ (2 * γ / (1 - 2 * γ)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
          _ = 2 * γ / (1 - 2 * γ) := by ring
  have hUrow : l2VecNorm (fun k => (U * (H * Lam - Lam * H)) m k) ≤ rcoef * x := by
    simpa [rcoef, x, γ, d, lam, lamStar, Matrix.mul_apply] using hB2
  have hUrow_inv :
      l2VecNorm (fun j => ((U * (H * Lam - Lam * H)) * Lam⁻¹) m j) ≤ c * x := by
    calc
      l2VecNorm (fun j => ((U * (H * Lam - Lam * H)) * Lam⁻¹) m j)
          ≤ l2VecNorm (fun k => (U * (H * Lam - Lam * H)) m k) * ‖Lam⁻¹‖ :=
            hrow_mat _ _
      _ ≤ (rcoef * x) * ‖Lam⁻¹‖ :=
        mul_le_mul_of_nonneg_right hUrow (norm_nonneg _)
      _ ≤ (rcoef * x) * b :=
        mul_le_mul_of_nonneg_left hLam_inv_norm
          (mul_nonneg hrcoef_nonneg (hnorm_nonneg _))
      _ = (rcoef * b) * x := by ring
      _ ≤ c * x := mul_le_mul_of_nonneg_right hcoef_bound (hnorm_nonneg _)
  have hQ_inv :
      l2VecNorm (fun j => (A * (U * H - Ustar) * Lam⁻¹) m j) ≤ q * b := by
    calc
      l2VecNorm (fun j => (A * (U * H - Ustar) * Lam⁻¹) m j)
          ≤ l2VecNorm (fun k => (A * (U * H - Ustar)) m k) * ‖Lam⁻¹‖ :=
            hrow_mat _ _
      _ = q * ‖Lam⁻¹‖ := rfl
      _ ≤ q * b :=
        mul_le_mul_of_nonneg_left hLam_inv_norm (hnorm_nonneg _)
  have hy_tri : y ≤
      l2VecNorm (fun j => ((U * (H * Lam - Lam * H)) * Lam⁻¹) m j) +
        l2VecNorm (fun j => ((A * (U * H - Ustar)) * Lam⁻¹) m j) := by
    change l2VecNorm (fun j => (U * H - A * Ustar * Lam⁻¹) m j) ≤ _
    rw [hYdecomp]
    simpa [Matrix.add_apply] using hnorm_add
      (fun j => ((U * (H * Lam - Lam * H)) * Lam⁻¹) m j)
      (fun j => ((A * (U * H - Ustar)) * Lam⁻¹) m j)
  have hy_upper : y ≤ c * x + q * b := by
    linarith [hy_tri, hUrow_inv, hQ_inv]
  have hP_inv :
      l2VecNorm (fun j => (A * Ustar * Lam⁻¹) m j) ≤ p * b := by
    calc
      l2VecNorm (fun j => (A * Ustar * Lam⁻¹) m j)
          ≤ l2VecNorm (fun k => (A * Ustar) m k) * ‖Lam⁻¹‖ :=
            hrow_mat _ _
      _ = p * ‖Lam⁻¹‖ := rfl
      _ ≤ p * b :=
        mul_le_mul_of_nonneg_left hLam_inv_norm (hnorm_nonneg _)
  have hx_split : x ≤ y + l2VecNorm (fun j => (A * Ustar * Lam⁻¹) m j) := by
    have h := hnorm_add (fun j => (U * H - A * Ustar * Lam⁻¹) m j)
      (fun j => (A * Ustar * Lam⁻¹) m j)
    simpa [x, y, Matrix.sub_apply] using h
  have hx_le : x ≤ y + p * b := by
    linarith [hx_split, hP_inv]
  have hx_rev : x - p * b ≤ y := by linarith
  have hx_c : x - c * x ≤ p * b + q * b := by
    linarith [hx_rev, hy_upper]
  have hcomb : (1 - c) * x ≤ (p + q) * b := by
    calc
      (1 - c) * x = x - c * x := by ring
      _ ≤ p * b + q * b := hx_c
      _ = (p + q) * b := by ring
  have hden1 : 0 < 1 - 2 * γ := by linarith
  have hden2 : 0 < 1 - 4 * γ := by linarith
  have hc_eq : 1 - c = (1 - 4 * γ) / (1 - 2 * γ) := by
    dsimp [c]
    field_simp [ne_of_gt hden1] <;> ring
  let k : ℝ := (1 - 2 * γ) / (1 - 4 * γ)
  have hk_nonneg : 0 ≤ k :=
    div_nonneg (le_of_lt hden1) (le_of_lt hden2)
  have hx_factor : x ≤ k * ((p + q) * b) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb hk_nonneg
    have hleft : k * ((1 - c) * x) = x := by
      have ha : 1 - 2 * γ ≠ 0 := ne_of_gt hden1
      have hb : 1 - 4 * γ ≠ 0 := ne_of_gt hden2
      calc
        k * ((1 - c) * x)
            = ((1 - 2 * γ) * (1 - 4 * γ)⁻¹) *
                (((1 - 4 * γ) * (1 - 2 * γ)⁻¹) * x) := by
              rw [hc_eq]
              dsimp [k]
              rw [div_eq_mul_inv, div_eq_mul_inv]
        _ = (((1 - 2 * γ) * (1 - 4 * γ)⁻¹) * (1 - 4 * γ) *
              (1 - 2 * γ)⁻¹) * x := by ring
        _ = ((1 - 2 * γ) * ((1 - 4 * γ)⁻¹ * (1 - 4 * γ)) *
              (1 - 2 * γ)⁻¹) * x := by ring
        _ = ((1 - 2 * γ) * 1 * (1 - 2 * γ)⁻¹) * x := by
              rw [inv_mul_cancel₀ hb]
        _ = ((1 - 2 * γ) * (1 - 2 * γ)⁻¹) * x := by simp
        _ = x := by rw [mul_inv_cancel₀ ha]; simp
    simpa [hleft] using hmul
  have hprod_ge : (1 / 2 : ℝ) ≤ (1 - γ) * (1 - 4 * γ) := by
    nlinarith [sq_nonneg γ, hγ_le]
  let D : ℝ := (1 - γ) * (1 - 4 * γ) * d
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (mul_pos (by linarith) hden2) hd
  have hD_ge : d / 2 ≤ D := by
    have h := mul_le_mul_of_nonneg_right hprod_ge (le_of_lt hd)
    dsimp [D]
    calc
      d / 2 = (1 / 2 : ℝ) * d := by ring
      _ ≤ (1 - γ) * (1 - 4 * γ) * d := h
  have hDinv_le : D⁻¹ ≤ 2 / d := by
    have hhalfpos : 0 < d / 2 := by positivity
    have hinv := inv_anti₀ hhalfpos hD_ge
    calc
      D⁻¹ ≤ (d / 2)⁻¹ := hinv
      _ = 2 / d := by field_simp [ne_of_gt hd] <;> ring
  have hDinv_nonneg : 0 ≤ D⁻¹ := le_of_lt (inv_pos.mpr hDpos)
  have hk_b_eq : k * b = (1 - 2 * γ) * D⁻¹ := by
    dsimp [k, b, D]
    field_simp [ne_of_gt hden2, ne_of_gt hden1,
      ne_of_gt (by linarith : 0 < 1 - γ), ne_of_gt hd] <;> ring
  have hk_b_le : k * b ≤ 2 / d := by
    rw [hk_b_eq]
    calc
      (1 - 2 * γ) * D⁻¹ ≤ 1 * D⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hDinv_nonneg
      _ = D⁻¹ := by ring
      _ ≤ 2 / d := hDinv_le
  have hpq_nonneg : 0 ≤ p + q :=
    add_nonneg (hnorm_nonneg _) (hnorm_nonneg _)
  have hx_rough : x ≤ (2 / d) * (p + q) := by
    calc
      x ≤ k * ((p + q) * b) := hx_factor
      _ = (k * b) * (p + q) := by ring
      _ ≤ (2 / d) * (p + q) := mul_le_mul_of_nonneg_right hk_b_le hpq_nonneg
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (by linarith) (le_of_lt hden1)
  have hcx := mul_le_mul_of_nonneg_left hx_factor hc_nonneg
  have hy_pre : y ≤ c * (k * ((p + q) * b)) + q * b := by
    linarith [hy_upper, hcx]
  have halg : c * (k * ((p + q) * b)) + q * b =
      (2 * γ * p + (1 - 2 * γ) * q) / D := by
    have hAne : 1 - 2 * γ ≠ 0 := ne_of_gt hden1
    have hBne : 1 - 4 * γ ≠ 0 := ne_of_gt hden2
    dsimp [c, k, b, D]
    simp only [div_eq_mul_inv]
    have hstep1 :
        (2 * γ * (1 - 2 * γ)⁻¹) *
            (((1 - 2 * γ) * (1 - 4 * γ)⁻¹) *
              ((p + q) * ((1 - γ) * d)⁻¹)) =
          (2 * γ * (1 - 4 * γ)⁻¹) *
            ((p + q) * ((1 - γ) * d)⁻¹) := by
      calc
        _ = 2 * γ * ((1 - 2 * γ)⁻¹ * (1 - 2 * γ)) *
              (1 - 4 * γ)⁻¹ * ((p + q) * ((1 - γ) * d)⁻¹) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hAne]; ring
    rw [hstep1]
    have hq : q * ((1 - γ) * d)⁻¹ =
        q * ((1 - 4 * γ) * (1 - 4 * γ)⁻¹) * ((1 - γ) * d)⁻¹ := by
      rw [mul_inv_cancel₀ hBne]
      ring
    rw [hq]
    have hstep2 :
        (2 * γ * (1 - 4 * γ)⁻¹) * ((p + q) * ((1 - γ) * d)⁻¹) +
          q * ((1 - 4 * γ) * (1 - 4 * γ)⁻¹) * ((1 - γ) * d)⁻¹ =
          (2 * γ * p + (1 - 2 * γ) * q) *
            ((1 - 4 * γ)⁻¹ * ((1 - γ) * d)⁻¹) := by
      ring
    rw [hstep2]
    have hinv_eq : (1 - 4 * γ)⁻¹ * ((1 - γ) * d)⁻¹ =
        ((1 - γ) * (1 - 4 * γ) * d)⁻¹ := by
      calc
        (1 - 4 * γ)⁻¹ * ((1 - γ) * d)⁻¹
            = (1 - 4 * γ)⁻¹ * ((1 - γ)⁻¹ * d⁻¹) := by rw [mul_inv]
        _ = (1 - γ)⁻¹ * (1 - 4 * γ)⁻¹ * d⁻¹ := by ring
        _ = ((1 - γ) * (1 - 4 * γ))⁻¹ * d⁻¹ := by rw [← mul_inv]
        _ = ((1 - γ) * (1 - 4 * γ) * d)⁻¹ := by rw [← mul_inv]
    rw [hinv_eq]
  have hy_exact : y ≤ (2 * γ * p + (1 - 2 * γ) * q) / D := by
    rw [← halg]
    exact hy_pre
  have htermP : (2 * γ * p) / D ≤ (4 * γ / d) * p := by
    have hnum_nonneg : 0 ≤ 2 * γ * p :=
      mul_nonneg (by linarith) (hnorm_nonneg _)
    calc
      (2 * γ * p) / D = (2 * γ * p) * D⁻¹ := by ring
      _ ≤ (2 * γ * p) * (2 / d) :=
        mul_le_mul_of_nonneg_left hDinv_le hnum_nonneg
      _ = (4 * γ / d) * p := by ring
  have htermQ : ((1 - 2 * γ) * q) / D ≤ (2 / d) * q := by
    have hcoef : (1 - 2 * γ) * D⁻¹ ≤ 2 / d := by
      calc
        (1 - 2 * γ) * D⁻¹ ≤ 1 * D⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hDinv_nonneg
        _ = D⁻¹ := by ring
        _ ≤ 2 / d := hDinv_le
    calc
      ((1 - 2 * γ) * q) / D = ((1 - 2 * γ) * D⁻¹) * q := by ring
      _ ≤ (2 / d) * q :=
        mul_le_mul_of_nonneg_right hcoef (hnorm_nonneg _)
  have hy_final : y ≤ (4 * γ / d) * p + (2 / d) * q := by
    calc
      y ≤ (2 * γ * p + (1 - 2 * γ) * q) / D := hy_exact
      _ = (2 * γ * p) / D + ((1 - 2 * γ) * q) / D := by rw [add_div]
      _ ≤ (4 * γ / d) * p + (2 / d) * q := add_le_add htermP htermQ
  have hdiag_entry (k : Fin r) : |w k - wStar k| ≤ 2 * γ / d := by
    let a : ℝ := lam (idx k)
    let b : ℝ := lamStar (idx k)
    have ha : a ≠ 0 := abs_pos.mp (hlam_pos k)
    have hb : b ≠ 0 := abs_pos.mp (hlamStar_pos k)
    have hval : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
      rw [div_eq_mul_inv, mul_inv]
      calc
        a⁻¹ - b⁻¹ = b * b⁻¹ * a⁻¹ - a * a⁻¹ * b⁻¹ := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ ha]
          ring
        _ = (b - a) * (a⁻¹ * b⁻¹) := by ring
    have habs : |w k - wStar k| = |b - a| / (|a| * |b|) := by
      dsimp [w, wStar]
      change |a⁻¹ - b⁻¹| = |b - a| / (|a| * |b|)
      rw [hval, abs_div, abs_mul]
    have hnum_le : |b - a| ≤ γ * d := by
      dsimp [a, b]
      simpa [abs_sub_comm] using hdiff_le k
    have hden_ge : (1 - γ) * d * d ≤ |a| * |b| := by
      dsimp [a, b]
      exact mul_le_mul (hlam_lower k) (hd_le_star k) (le_of_lt hd)
        (le_of_lt (hlam_pos k))
    have hden_pos : 0 < |a| * |b| :=
      mul_pos (hlam_pos k) (hlamStar_pos k)
    have hCpos : 0 < (1 - γ) * d * d := mul_pos hc_pos hd
    have hdeninv : (|a| * |b|)⁻¹ ≤ ((1 - γ) * d * d)⁻¹ :=
      inv_anti₀ hCpos hden_ge
    have hfr : |w k - wStar k| ≤
        (γ * d) * (((1 - γ) * d * d)⁻¹) := by
      rw [habs]
      calc
        |b - a| / (|a| * |b|) = |b - a| * (|a| * |b|)⁻¹ := by ring
        _ ≤ (γ * d) * (|a| * |b|)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr (le_of_lt hden_pos))
        _ ≤ (γ * d) * (((1 - γ) * d * d)⁻¹) :=
          mul_le_mul_of_nonneg_left hdeninv (mul_nonneg hγ_nonneg (le_of_lt hd))
    have hsimp1 : (γ * d) * (((1 - γ) * d * d)⁻¹) =
        γ / ((1 - γ) * d) := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hd] <;> ring
    have hbound2 : γ / ((1 - γ) * d) ≤ 2 * γ / d := by
      rw [div_le_iff₀ hc_pos]
      have hR : (2 * γ / d) * ((1 - γ) * d) = 2 * γ * (1 - γ) := by
        rw [div_eq_mul_inv]
        calc
          (2 * γ * d⁻¹) * ((1 - γ) * d) =
              2 * γ * (1 - γ) * (d⁻¹ * d) := by ring
          _ = 2 * γ * (1 - γ) := by
            rw [inv_mul_cancel₀ (ne_of_gt hd)]
            ring
      rw [hR]
      nlinarith [hγ_nonneg, hγ_le]
    calc
      |w k - wStar k| ≤ (γ * d) * (((1 - γ) * d * d)⁻¹) := hfr
      _ = γ / ((1 - γ) * d) := hsimp1
      _ ≤ 2 * γ / d := hbound2
  have hdiag_diff : Lam⁻¹ - LamStar⁻¹ =
      Matrix.diagonal (fun k => w k - wStar k) := by
    rw [hinvLam, hinvLamStar]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, hij]
  have hdiag_opnorm : ‖Lam⁻¹ - LamStar⁻¹‖ ≤ 2 * γ / d := by
    rw [hdiag_diff, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonempty]
    intro k
    simpa [Real.norm_eq_abs] using hdiag_entry k
  have hZdecomp : U * H - A * Ustar * LamStar⁻¹ =
      (U * H - A * Ustar * Lam⁻¹) +
        A * Ustar * (Lam⁻¹ - LamStar⁻¹) := by
    rw [Matrix.mul_sub]
    abel
  have hz_tri : z ≤ y +
      l2VecNorm (fun j => (A * Ustar * (Lam⁻¹ - LamStar⁻¹)) m j) := by
    change l2VecNorm (fun j => (U * H - A * Ustar * LamStar⁻¹) m j) ≤ _
    rw [hZdecomp]
    simpa [Matrix.add_apply] using hnorm_add
      (fun j => (U * H - A * Ustar * Lam⁻¹) m j)
      (fun j => (A * Ustar * (Lam⁻¹ - LamStar⁻¹)) m j)
  have hz_row :
      l2VecNorm (fun j => (A * Ustar * (Lam⁻¹ - LamStar⁻¹)) m j) ≤
        p * (2 * γ / d) := by
    calc
      l2VecNorm (fun j => (A * Ustar * (Lam⁻¹ - LamStar⁻¹)) m j)
          ≤ l2VecNorm (fun k => (A * Ustar) m k) * ‖Lam⁻¹ - LamStar⁻¹‖ :=
            hrow_mat _ _
      _ = p * ‖Lam⁻¹ - LamStar⁻¹‖ := rfl
      _ ≤ p * (2 * γ / d) :=
        mul_le_mul_of_nonneg_left hdiag_opnorm (hnorm_nonneg _)
  have hz_pre : z ≤ y + p * (2 * γ / d) := by
    linarith [hz_tri, hz_row]
  have hz_final : z ≤ (6 * γ / d) * p + (2 / d) * q := by
    calc
      z ≤ y + p * (2 * γ / d) := hz_pre
      _ ≤ ((4 * γ / d) * p + (2 / d) * q) + p * (2 * γ / d) := by
        linarith [hy_final]
      _ = (6 * γ / d) * p + (2 / d) * q := by ring
  exact ⟨hx_rough, hz_final⟩
  /- @proof-region region.root.b50e1d14b7ca end -/

end Statlib.Imported
-- Main formalization revision 4ca7944bba6194f917bcbcbe

-- Main formalization revision 4ca7944bba6194f917bcbcbe5c8a8f86e7924f8c9700193ce2daeb0731c8e627

