import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base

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
theorem sign_singular_profile_f777d3a9 : ∀ (r : ℕ) (hr : 0 < r) (H : Matrix (Fin r) (Fin r) ℝ)
    (hH : ‖H‖ ≤ 1),
    let mu : ℝ := 1 - ‖H - matrixSign H‖
    0 ≤ mu ∧ mu ≤ 1 ∧
      ‖(1 : Matrix (Fin r) (Fin r) ℝ) - H * Hᵀ‖ = 1 - mu ^ 2 ∧
      ‖(1 : Matrix (Fin r) (Fin r) ℝ) - Hᵀ * H‖ = 1 - mu ^ 2 ∧
      (0 < mu → IsUnit H ∧ ‖H⁻¹‖ = 1 / mu) := by
  /- @proof-region region.target-node.session.35ebebee87038e3a begin -/
  intro r hr H hH
  classical
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let d := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H)
  let L := d.U
  let R := d.V
  have hsign : matrixSign H = L * Rᵀ := rfl
  have hone : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  have horth : ∀ S : Matrix (Fin r) (Fin r) ℝ, Sᵀ * S = 1 →
      S * Sᵀ = 1 ∧ ‖S‖ ≤ 1 ∧ ‖Sᵀ‖ ≤ 1 := by
    intro S hS
    have hh : S * Sᵀ = 1 := mul_eq_one_comm.mp hS
    have ht : S.conjTranspose = Sᵀ := by
      ext i j
      simp
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [ht, hS] at hn
    have hb : ‖S‖ ≤ 1 := by nlinarith [norm_nonneg S]
    have he := Matrix.l2_opNorm_conjTranspose S
    rw [ht] at he
    exact ⟨hh, hb, he ▸ hb⟩
  have hnorm : ∀ (S T A : Matrix (Fin r) (Fin r) ℝ),
      Sᵀ * S = 1 → Tᵀ * T = 1 → ‖S * A * Tᵀ‖ = ‖A‖ := by
    intro S T A hS hT
    obtain ⟨hS', hSn, hSt⟩ := horth S hS
    obtain ⟨hT', hTn, hTt⟩ := horth T hT
    have hcontract : ∀ (B C D : Matrix (Fin r) (Fin r) ℝ),
        ‖B‖ ≤ 1 → ‖D‖ ≤ 1 → ‖B * C * D‖ ≤ ‖C‖ := by
      intro B C D hB hD
      calc
        ‖B * C * D‖ ≤ ‖B * C‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖B * C‖ * 1 := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
        _ = ‖B * C‖ := mul_one _
        _ ≤ ‖B‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖C‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
        _ = ‖C‖ := one_mul _
    refine le_antisymm (hcontract S A Tᵀ hSn hTt) ?_
    have hcancel : Sᵀ * (S * A * Tᵀ) * T = A := by
      rw [← mul_assoc, ← mul_assoc, hS, one_mul, mul_assoc, hT, mul_one]
    simpa only [hcancel] using hcontract Sᵀ (S * A * Tᵀ) T hSt hTn
  have hd : Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧
      H = L * d.sigma * Rᵀ ∧ (∀ i, 0 ≤ d.sigma i i) ∧
      (∀ i j, i ≠ j → d.sigma i j = 0) := by
    change d.Uᵀ * d.U = 1 ∧ d.Vᵀ * d.V = 1 ∧
      H = d.U * d.sigma * d.Vᵀ ∧ (∀ i, 0 ≤ d.sigma i i) ∧
      (∀ i j, i ≠ j → d.sigma i j = 0)
    obtain ⟨U, V, D, hU, hV, hdiag, hnonneg, heq⟩ := d
    exact ⟨hU, hV, heq, fun i => hnonneg i i,
      fun i j hij => hdiag i j (fun h => hij (Fin.val_injective h))⟩
  obtain ⟨hL, hR, hdec, hσ₀, hd₀⟩ := hd
  have hL' : L * Lᵀ = 1 := (horth L hL).1
  have hR' : R * Rᵀ = 1 := (horth R hR).1
  let σ : Fin r → ℝ := fun i => d.sigma i i
  have hdσ : d.sigma = Matrix.diagonal σ := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [σ]
    · simp [hij, hd₀ i j hij]
  rw [hdσ] at hdec
  have hσ₁ (i : Fin r) : σ i ≤ 1 := by
    have hσnorm : ‖σ‖ = ‖H‖ := by
      calc
        ‖σ‖ = ‖Matrix.diagonal σ‖ := (Matrix.l2_opNorm_diagonal σ).symm
        _ = ‖L * Matrix.diagonal σ * Rᵀ‖ := (hnorm L R _ hL hR).symm
        _ = ‖H‖ := congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => ‖A‖) hdec.symm
    calc
      σ i = ‖σ i‖ := (Real.norm_of_nonneg (hσ₀ i)).symm
      _ ≤ ‖σ‖ := norm_le_pi_norm σ i
      _ = ‖H‖ := hσnorm
      _ ≤ 1 := hH
  obtain ⟨imin, hmin⟩ := Finite.exists_min σ
  let m := σ imin
  have hm₀ : 0 ≤ m := hσ₀ imin
  have hm₁ : m ≤ 1 := hσ₁ imin
  have hdiag_norm (v : Fin r → ℝ) (i : Fin r) (hv : ∀ j, ‖v j‖ ≤ ‖v i‖) :
      ‖Matrix.diagonal v‖ = ‖v i‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hv) (norm_le_pi_norm v i)
  let D := Matrix.diagonal σ
  change H = L * D * Rᵀ at hdec
  have hsub (A B C X : Matrix (Fin r) (Fin r) ℝ) :
      A * B * X - A * C * X = A * (B - C) * X := by
    rw [mul_sub, sub_mul]
  have hprod (A B X C Y : Matrix (Fin r) (Fin r) ℝ) (hX : Xᵀ * X = 1) :
      (A * B * Xᵀ) * (X * C * Yᵀ) = A * (B * C) * Yᵀ := by
    simp only [mul_assoc]
    rw [← mul_assoc Xᵀ X, hX, one_mul]
  have hdiff : H - matrixSign H = L * Matrix.diagonal (fun i => σ i - 1) * Rᵀ := by
    have hdiag_diff : D - 1 = Matrix.diagonal (fun i => σ i - 1) := by
      dsimp only [D]
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    calc
      H - matrixSign H = L * D * Rᵀ - L * 1 * Rᵀ := by rw [hsign, hdec, mul_one]
      _ = L * (D - 1) * Rᵀ := hsub L D 1 Rᵀ
      _ = _ := by rw [hdiag_diff]
  have hsignnorm : ‖H - matrixSign H‖ = 1 - m := by
    have hentries (i : Fin r) : ‖σ i - 1‖ = 1 - σ i := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hσ₁ i))]
      ring
    rw [hdiff, hnorm L R _ hL hR, hdiag_norm _ imin, hentries]
    intro j
    dsimp only
    rw [hentries, hentries]
    exact sub_le_sub_left (hmin j) 1
  have hmu : 1 - ‖H - matrixSign H‖ = m := by rw [hsignnorm]; ring
  have htrans : Hᵀ = R * D * Lᵀ := by
    rw [hdec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Dᵀ = D from Matrix.diagonal_transpose σ, mul_assoc]
  let q : Fin r → ℝ := fun i => 1 - σ i ^ 2
  have hdiag_def : 1 - D * D = Matrix.diagonal q := by
    dsimp only [D, q]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    simp only [pow_two]
  have hgram (A : Matrix (Fin r) (Fin r) ℝ) (hA : Aᵀ * A = 1) (hA' : A * Aᵀ = 1) :
      ‖(1 : Matrix (Fin r) (Fin r) ℝ) - A * (D * D) * Aᵀ‖ = 1 - m ^ 2 := by
    have hq₀ (i : Fin r) : 0 ≤ q i := by
      change 0 ≤ 1 - σ i ^ 2
      have h := mul_le_mul (hσ₁ i) (hσ₁ i) (hσ₀ i) (zero_le_one : (0 : ℝ) ≤ 1)
      nlinarith
    calc
      ‖(1 : Matrix (Fin r) (Fin r) ℝ) - A * (D * D) * Aᵀ‖ =
          ‖A * 1 * Aᵀ - A * (D * D) * Aᵀ‖ := by rw [mul_one, hA']
      _ = ‖A * (1 - D * D) * Aᵀ‖ := by rw [hsub]
      _ = ‖Matrix.diagonal q‖ := by rw [hdiag_def, hnorm A A _ hA hA]
      _ = ‖q imin‖ := by
        apply hdiag_norm
        intro j
        rw [Real.norm_of_nonneg (hq₀ j), Real.norm_of_nonneg (hq₀ imin)]
        change 1 - σ j ^ 2 ≤ 1 - m ^ 2
        have h : m * m ≤ σ j * σ j := mul_le_mul (hmin j) (hmin j) hm₀ (hσ₀ j)
        nlinarith
      _ = 1 - m ^ 2 := Real.norm_of_nonneg (hq₀ imin)
  have hgramL : ‖(1 : Matrix (Fin r) (Fin r) ℝ) - H * Hᵀ‖ = 1 - m ^ 2 := by
    rw [htrans, hdec, hprod L D R D L hR]
    exact hgram L hL hL'
  have hgramR : ‖(1 : Matrix (Fin r) (Fin r) ℝ) - Hᵀ * H‖ = 1 - m ^ 2 := by
    rw [htrans, hdec, hprod R D L D R hL]
    exact hgram R hR hR'
  dsimp only
  rw [hmu]
  refine ⟨hm₀, hm₁, hgramL, hgramR, ?_⟩
  intro hm
  have hσpos (i : Fin r) : 0 < σ i := lt_of_lt_of_le hm (hmin i)
  let v : Fin r → ℝ := fun i => (σ i)⁻¹
  let E := Matrix.diagonal v
  have hDE : D * E = 1 := by
    dsimp only [D, E]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ne_of_gt (hσpos i))
  have hED : E * D = 1 := by
    dsimp only [D, E]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (ne_of_gt (hσpos i))
  let J := R * E * Lᵀ
  have hHJ : H * J = 1 := by
    dsimp only [J]
    rw [hdec, hprod L D R E L hR, hDE, mul_one, hL']
  have hJH : J * H = 1 := by
    dsimp only [J]
    rw [hdec, hprod R E L D R hL, hED, mul_one, hR']
  have hunit : IsUnit H := ⟨⟨H, J, hHJ, hJH⟩, rfl⟩
  have hInv : H⁻¹ = J := by
    calc
      H⁻¹ = H⁻¹ * (H * J) := by rw [hHJ, mul_one]
      _ = (H⁻¹ * H) * J := (mul_assoc _ _ _).symm
      _ = J := by
        have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hunit
        rw [Matrix.nonsing_inv_mul H hdet, one_mul]
  refine ⟨hunit, ?_⟩
  rw [hInv]
  change ‖R * E * Lᵀ‖ = 1 / m
  rw [hnorm R L _ hR hL]
  have hv₀ (i : Fin r) : 0 ≤ v i := le_of_lt (inv_pos.mpr (hσpos i))
  calc
    ‖E‖ = ‖v imin‖ := by
      apply hdiag_norm
      intro j
      rw [Real.norm_of_nonneg (hv₀ j), Real.norm_of_nonneg (hv₀ imin)]
      exact inv_anti₀ hm (hmin j)
    _ = 1 / m := by rw [Real.norm_of_nonneg (hv₀ imin), one_div]
  /- @proof-region region.target-node.session.35ebebee87038e3a end -/

end Statlib.Imported

