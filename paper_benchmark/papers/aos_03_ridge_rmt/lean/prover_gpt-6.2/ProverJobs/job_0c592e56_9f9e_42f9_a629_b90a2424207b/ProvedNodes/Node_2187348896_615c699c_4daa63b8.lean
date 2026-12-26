import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_1765953731_3b7cf398_0dcf89e5
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_2046557588_861ea76f_213d0823

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_finite_row_resolvent_bounds_615c699c : ∀ (r d : ℕ) (hr : 0 < r) (hd : 0 < d)
    (Z : Matrix (Fin r) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef)
    (C : ℝ) (hC : 0 < C)
    (hEig : ∀ j : Fin d, hP.isHermitian.eigenvalues j ≤ C)
    (lam : ℝ) (hlam : 0 < lam),
    let R := hP.sqrt
    let X := Z * R
    let S := ridgeSampleCov X
    let I : Matrix (Fin d) (Fin d) ℝ := 1
    let Q := (S + lam • I)⁻¹
    let a : ℝ := (1 + Matrix.trace (P * Q) / (r : ℝ))⁻¹
    let v := (ridgeStieltjes (ridgeCompanionSpectral X) (-(lam : ℂ))).re
    let Zzero (i : Fin r) : Matrix (Fin r) (Fin d) ℝ :=
      Matrix.of (fun (k : Fin r) (j : Fin d) => if k = i then 0 else Z k j)
    let Qrow (i : Fin r) := (ridgeSampleCov (Zzero i * R) + lam • I)⁻¹
    let B (i : Fin r) := R * Qrow i * R
    let T (s : ℝ) := (lam • I + s • P)⁻¹
    let D (s : ℝ) (i : Fin r) := R * Qrow i * P * T s * R
    let E (M : Fin r → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
      (r : ℝ)⁻¹ * ∑ i : Fin r,
        |(dotProduct (Z i) ((M i).mulVec (Z i)) - Matrix.trace (M i)) / (r : ℝ)|
    let L : ℝ := (r : ℝ)⁻¹ * Matrix.trace (ridgeCompanionCov X)
    let eta := E B + C / ((r : ℝ) * lam)
    let e := hP.isHermitian.eigenvalues
    0 < a ∧ a ≤ 1 ∧
    (∀ i : Fin r, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (B i)‖ ≤ C / lam) ∧
    (∀ (i : Fin r) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (D s i)‖ ≤ C ^ 2 / lam ^ 2) ∧
    |lam * v - a| ≤ eta ∧
    |1 - a - (r : ℝ)⁻¹ * ∑ j : Fin d, a * e j / (lam + a * e j)| ≤
      E (D a) + C ^ 2 / ((r : ℝ) * lam ^ 2) +
        ((d : ℝ) / (r : ℝ)) * (C ^ 2 / lam ^ 2) * eta ∧
    (∀ (s t : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      |E (D s) - E (D t)| ≤
        (C ^ 2 / lam ^ 3) * (L + ((d : ℝ) / (r : ℝ)) * C) * |s - t|) := by
  /- @proof-region region.target-node.session.f28511460fa807bc begin -/
  intro r d hr hd Z P hP C hC hEig lam hlam
  intro R X S I Q a v Zzero Qrow B T D E L eta e
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hcov : ∀ A : Matrix (Fin r) (Fin d) ℝ, (ridgeSampleCov A).PosSemidef := by
    intro A
    exact (Matrix.posSemidef_conjTranspose_mul_self A).smul (inv_nonneg.mpr hrR.le)
  have hQ : Q.PosSemidef := by
    apply Matrix.PosSemidef.inv
    exact (hcov X).add (Matrix.PosSemidef.one.smul hlam.le)
  have hQrow (i : Fin r) : (Qrow i).PosSemidef := by
    apply Matrix.PosSemidef.inv
    exact (hcov (Zzero i * R)).add (Matrix.PosSemidef.one.smul hlam.le)
  have hT (s : ℝ) (hs : 0 ≤ s) : (T s).PosSemidef := by
    apply Matrix.PosSemidef.inv
    exact (Matrix.PosSemidef.one.smul hlam.le).add (hP.smul hs)
  let U : Matrix (Fin d) (Fin d) ℝ := ↑hP.isHermitian.eigenvectorUnitary
  let f : Fin d → ℝ := fun j => Real.sqrt (e j)
  have hU : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hP.isHermitian.eigenvectorUnitary.property
  have hRd : R = U * Matrix.diagonal f * star U := rfl
  have hPd : P = U * Matrix.diagonal e * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hP.isHermitian.spectral_theorem
  have hR : R.PosSemidef := by
    rw [hRd, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun j => Real.sqrt_nonneg (e j))).mul_mul_conjTranspose_same U
  have hRR : R * R = P := by
    have hf : Matrix.diagonal f * Matrix.diagonal f = Matrix.diagonal e := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      exact Real.mul_self_sqrt (hP.eigenvalues_nonneg j)
    rw [hRd, hPd]
    calc
      U * Matrix.diagonal f * star U * (U * Matrix.diagonal f * star U) =
          U * Matrix.diagonal f * (star U * U) * Matrix.diagonal f * star U := by noncomm_ring
      _ = U * Matrix.diagonal e * star U := by rw [hU, mul_one, mul_assoc U, hf]
  have hδ : 0 ≤ Matrix.trace (P * Q) := by
    have h := hQ.conjTranspose_mul_mul_same R
    rw [hR.isHermitian.eq] at h
    have ht := Matrix.trace_mul_cycle R Q R
    rw [hRR] at ht
    exact ht ▸ h.trace_nonneg
  have ha : 0 < a := inv_pos.mpr (by linarith [div_nonneg hδ hrR.le])
  have ha1 : a ≤ 1 := by
    change (1 + Matrix.trace (P * Q) / (r : ℝ))⁻¹ ≤ 1
    rw [inv_le_one₀ (by linarith [div_nonneg hδ hrR.le])]
    linarith [div_nonneg hδ hrR.le]
  have hv : v = (r : ℝ)⁻¹ * Matrix.trace
      ((ridgeCompanionCov X + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) :=
    ridge_companion_stieltjes_eq_normalized_inverse_861ea76f r d hr X lam hlam
  have hShift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
      (A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hlam)
  have hShiftMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
      let H := A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
      H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 := by
    intro H
    have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp (hShift A hA).isUnit
    exact ⟨Matrix.mul_nonsing_inv H hu, Matrix.nonsing_inv_mul H hu⟩
  exact (open scoped Matrix.Norms.L2Operator in by {
  have hNormConj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (hV : star V * V = 1)
      (A : Matrix (Fin n) (Fin n) ℝ) : ‖V * A * star V‖ ≤ ‖A‖ := by
    have hV2 : ‖V‖ * ‖V‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, hV,
        ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simp)
    calc
      ‖V * A * star V‖ ≤ ‖V * A‖ * ‖star V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖V‖ * ‖A‖) * ‖star V‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖V‖ * ‖V‖) * ‖A‖ := by
        rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]; ring
      _ ≤ ‖A‖ := by simpa using mul_le_mul_of_nonneg_right hV2 (norm_nonneg A)
  have hDiagShift {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
      (hvl : star V * V = 1) (hvr : V * star V = 1) (g : Fin n → ℝ)
      (hg : ∀ j, 0 < lam + g j) :
      (V * Matrix.diagonal g * star V + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        V * Matrix.diagonal (fun j => (lam + g j)⁻¹) * star V := by
    have hs : V * Matrix.diagonal g * star V + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
        V * Matrix.diagonal (fun j => lam + g j) * star V := by
      have hh : Matrix.diagonal (fun _ : Fin n => lam) = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← Matrix.diagonal_one', ← Matrix.diagonal_smul]
        congr 1
        funext j
        change lam = lam * 1
        exact (mul_one _).symm
      rw [← Matrix.diagonal_add, hh, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, hvr, add_comm]
    rw [hs]
    apply Matrix.inv_eq_left_inv
    calc
      V * Matrix.diagonal (fun j => (lam + g j)⁻¹) * star V *
          (V * Matrix.diagonal (fun j => lam + g j) * star V) =
          V * Matrix.diagonal (fun j => (lam + g j)⁻¹) * (star V * V) *
            Matrix.diagonal (fun j => lam + g j) * star V := by noncomm_ring
      _ = 1 := by
        rw [hvl, mul_one, mul_assoc V, Matrix.diagonal_mul_diagonal]
        simp only [inv_mul_cancel₀ (ne_of_gt (hg _)), Matrix.diagonal_one, mul_one, hvr]
  have hShiftNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
      ‖(A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹‖ ≤ lam⁻¹ := by
    let W := hA.isHermitian.eigenvectorUnitary
    let V : Matrix (Fin n) (Fin n) ℝ := ↑W
    let g := hA.isHermitian.eigenvalues
    have hl : star V * V = 1 := Unitary.star_mul_self_of_mem W.property
    have hv' : V * star V = 1 := Unitary.mul_star_self_of_mem W.property
    have hg (j : Fin n) : 0 < lam + g j := add_pos_of_pos_of_nonneg hlam (hA.eigenvalues_nonneg j)
    have hAd : A = V * Matrix.diagonal g * star V := by
      simpa only [Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
    have hh := hDiagShift V hl hv' g hg
    rw [← hAd] at hh
    rw [hh]
    apply (hNormConj V hl _).trans
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlam.le)).mpr
    intro j
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg j))]
    exact (inv_le_inv₀ (hg j) hlam).mpr (le_add_of_nonneg_right (hA.eigenvalues_nonneg j))
  have hPnorm : ‖P‖ ≤ C := by
    rw [hPd]
    apply (hNormConj U hU _).trans
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hC.le).mpr
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hP.eigenvalues_nonneg j)]
    exact hEig j
  have hRnorm : ‖R‖ * ‖R‖ ≤ C := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hR.isHermitian.eq, hRR]
    exact hPnorm
  have hQnorm : ‖Q‖ ≤ lam⁻¹ := hShiftNorm S (hcov X)
  have hQrownorm (i : Fin r) : ‖Qrow i‖ ≤ lam⁻¹ :=
    hShiftNorm (ridgeSampleCov (Zzero i * R)) (hcov (Zzero i * R))
  have hTnorm (s : ℝ) (hs : 0 ≤ s) : ‖T s‖ ≤ lam⁻¹ := by
    change ‖(lam • I + s • P)⁻¹‖ ≤ lam⁻¹
    rw [add_comm]
    exact hShiftNorm (s • P) (hP.smul hs)
  have hBnorm (i : Fin r) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (B i)‖ ≤ C / lam := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    change ‖R * Qrow i * R‖ ≤ C / lam
    calc
      _ ≤ ‖R * Qrow i‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖R‖ * lam⁻¹) * ‖R‖ := by
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hQrownorm i) (norm_nonneg _))
      _ = (‖R‖ * ‖R‖) * lam⁻¹ := by ring
      _ ≤ C / lam := by simpa only [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hRnorm (inv_nonneg.mpr hlam.le)
  have hDnorm (i : Fin r) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) (D s i)‖ ≤ C ^ 2 / lam ^ 2 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    change ‖R * Qrow i * P * T s * R‖ ≤ _
    calc
      _ ≤ ((‖R‖ * lam⁻¹) * C * lam⁻¹) * ‖R‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine mul_le_mul ?_ (hTnorm s hs.1) (norm_nonneg _) (by positivity)
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine mul_le_mul ?_ hPnorm (norm_nonneg _) (by positivity)
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hQrownorm i) (norm_nonneg _))
      _ = (‖R‖ * ‖R‖) * (C * lam⁻¹ ^ 2) := by ring
      _ ≤ C ^ 2 / lam ^ 2 := by
        calc
          _ ≤ C * (C * lam⁻¹ ^ 2) := mul_le_mul_of_nonneg_right hRnorm (by positivity)
          _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  have hQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
      |dotProduct x (M.mulVec x)| ≤ ‖M‖ * dotProduct x x := by
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.mulVec x)
    have hy : ‖y‖ ^ 2 = dotProduct x x := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [y]
    have hz : inner ℝ z y = dotProduct x (M.mulVec x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [y, z]
    have hb : ‖z‖ ≤ ‖M‖ * ‖y‖ := Matrix.l2_opNorm_mulVec M y
    rw [← hz, ← hy]
    calc
      _ ≤ ‖z‖ * ‖y‖ := abs_real_inner_le_norm z y
      _ ≤ (‖M‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring
  have hTrace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
      |M.trace| ≤ (n : ℝ) * ‖M‖ := by
    unfold Matrix.trace
    calc
      _ ≤ ∑ j : Fin n, |M j j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ‖M‖ := Finset.sum_le_sum fun j _ =>
        Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm M j j
      _ = _ := by simp [nsmul_eq_mul]
  have hTinv (s : ℝ) (hs : 0 ≤ s) :
      (lam • I + s • P) * T s = 1 ∧ T s * (lam • I + s • P) = 1 := by
    change (lam • I + s • P) * (lam • I + s • P)⁻¹ = 1 ∧
      (lam • I + s • P)⁻¹ * (lam • I + s • P) = 1
    rw [add_comm (lam • I)]
    exact hShiftMul (s • P) (hP.smul hs)
  have hTdiff (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      T s - T t = (t - s) • (T s * P * T t) := by
    have h : (t - s) • P = (lam • I + t • P) - (lam • I + s • P) := by
      rw [sub_smul]
      abel
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, h, mul_sub, sub_mul]
    rw [mul_assoc (T s) (lam • I + t • P), (hTinv t ht).1, (hTinv s hs).2, mul_one, one_mul]
  have hTdiffnorm (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      ‖T s - T t‖ ≤ (C / lam ^ 2) * |s - t| := by
    rw [hTdiff s t hs ht, norm_smul, Real.norm_eq_abs, abs_sub_comm t s]
    have hb : ‖T s * P * T t‖ ≤ (lam⁻¹ * C) * lam⁻¹ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine mul_le_mul ?_ (hTnorm t ht) (norm_nonneg _) (by positivity)
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hTnorm s hs) hPnorm (norm_nonneg _) (by positivity))
    calc
      _ ≤ |s - t| * ((lam⁻¹ * C) * lam⁻¹) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring
  have hRs : R.transpose = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.isHermitian.eq
  have hXrow (i : Fin r) : X i = R.mulVec (Z i) := by
    change Matrix.vecMul (Z i) R = _
    rw [← Matrix.mulVec_transpose, hRs]
  have hCenter (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin r) :
      dotProduct (Z i) ((R * M * R).mulVec (Z i)) = dotProduct (X i) (M.mulVec (X i)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hXrow,
      ← Matrix.mulVec_transpose, hRs]
  have hMdiffnorm (i : Fin r) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      ‖Qrow i * P * (T s - T t)‖ ≤ (C ^ 2 / lam ^ 3) * |s - t| := by
    calc
      _ ≤ ‖Qrow i * P‖ * ‖T s - T t‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (lam⁻¹ * C) * ((C / lam ^ 2) * |s - t|) := by
        apply mul_le_mul _ (hTdiffnorm s t hs ht) (norm_nonneg _) (by positivity)
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hQrownorm i) hPnorm (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  have hSandwich (M : Matrix (Fin d) (Fin d) ℝ) : ‖R * M * R‖ ≤ C * ‖M‖ := by
    calc
      _ ≤ (‖R‖ * ‖M‖) * ‖R‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = (‖R‖ * ‖R‖) * ‖M‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _)
  have hL : L = (r : ℝ)⁻¹ * ∑ i : Fin r, dotProduct (X i) (X i) / (r : ℝ) := by
    change _ * Matrix.trace (ridgeCompanionCov X) = _
    congr 1
    unfold ridgeCompanionCov Matrix.trace
    apply Finset.sum_congr rfl
    intro i hi
    change ((r : ℝ)⁻¹ • (X * X.conjTranspose)) i i = _
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_apply, dotProduct, smul_eq_mul, div_eq_mul_inv]
    ring
  let b : ℝ := (Real.sqrt (r : ℝ))⁻¹
  have hb2 : b * b = (r : ℝ)⁻¹ := by
    change (Real.sqrt (r : ℝ))⁻¹ * (Real.sqrt (r : ℝ))⁻¹ = _
    rw [← mul_inv, Real.mul_self_sqrt hrR.le]
  let Y : Matrix (Fin r) (Fin d) ℝ := b • X
  have hYS : S = Y.transpose * Y := by
    change (r : ℝ)⁻¹ • (X.conjTranspose * X) = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hb2]
    ring
  have hYK : ridgeCompanionCov X = Y * Y.transpose := by
    unfold ridgeCompanionCov
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hb2]
    ring
  have hYzero (i k : Fin r) (j : Fin d) :
      (Zzero i * R) k j = if k = i then 0 else X k j := by
    simp only [Matrix.mul_apply, Zzero, Matrix.of_apply, X]
    by_cases h : k = i <;> simp [h]
  let A (i : Fin r) := ridgeSampleCov (Zzero i * R) + lam • I
  have hsplit (i : Fin r) : S + lam • I = A i + Matrix.vecMulVec (Y i) (Y i) := by
    change ridgeSampleCov X + lam • I =
      ridgeSampleCov (Zzero i * R) + lam • I + Matrix.vecMulVec (Y i) (Y i)
    have hh : ridgeSampleCov X = ridgeSampleCov (Zzero i * R) + Matrix.vecMulVec (Y i) (Y i) := by
      ext j k
      simp only [ridgeSampleCov, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Y, hYzero]
      rw [← Finset.sum_erase_add Finset.univ (fun l : Fin r => X l j * X l k) (Finset.mem_univ i)]
      have hz : (∑ l : Fin r, (if l = i then 0 else X l j) * (if l = i then 0 else X l k)) =
          ∑ l ∈ Finset.univ.erase i, X l j * X l k := by
        rw [← Finset.sum_erase_add Finset.univ
          (fun l : Fin r => (if l = i then 0 else X l j) * (if l = i then 0 else X l k)) (Finset.mem_univ i)]
        simp only [if_true, mul_zero, add_zero]
        exact Finset.sum_congr rfl (fun l hl => by simp [Finset.ne_of_mem_erase hl])
      rw [hz, ← hb2]
      ring
    rw [hh]
    abel
  let q (i : Fin r) := dotProduct (Y i) ((Qrow i).mulVec (Y i))
  let w (i : Fin r) := (1 + q i)⁻¹
  have hRank (i : Fin r) : 0 ≤ q i ∧ 0 < 1 + q i ∧
      Matrix.vecMul (Y i) Q = w i • Matrix.vecMul (Y i) (Qrow i) ∧
      (∀ M : Matrix (Fin d) (Fin d) ℝ,
        |Matrix.trace ((Qrow i - Q) * M)| ≤ ‖Qrow i‖ * ‖M‖) := by
    have h := ridge_rank_one_inverse_row_trace_update_3b7cf398 d (A i) (Y i)
      (hShift (ridgeSampleCov (Zzero i * R)) (hcov (Zzero i * R)))
    dsimp only at h
    rw [← hsplit i] at h
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using h
  have hYform (i : Fin r) (M : Matrix (Fin d) (Fin d) ℝ) :
      dotProduct (Y i) (M.mulVec (Y i)) = dotProduct (X i) (M.mulVec (X i)) / (r : ℝ) := by
    change dotProduct (b • X i) (M.mulVec (b • X i)) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, ← mul_assoc, hb2, div_eq_mul_inv, mul_comm]
  have hCyc (M : Matrix (Fin d) (Fin d) ℝ) :
      Matrix.trace (R * M * R) = Matrix.trace (M * P) := by
    rw [Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]
  let δ : ℝ := Matrix.trace (P * Q) / (r : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg hδ hrR.le
  let avg (f : Fin r → ℝ) : ℝ := (r : ℝ)⁻¹ * ∑ i, f i
  have havgConst (u : ℝ) : avg (fun _ => u) = u := by
    simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hrR.ne', one_mul]
  have havgLe (f g : Fin r → ℝ) (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (inv_nonneg.mpr hrR.le)
  have havgSub (f g : Fin r → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
    simp only [avg, Finset.sum_sub_distrib, mul_sub]
  have havgAdd (f g : Fin r → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
    simp only [avg, Finset.sum_add_distrib, mul_add]
  have havgMul (u : ℝ) (f : Fin r → ℝ) : avg (fun i => u * f i) = u * avg f := by
    simp only [avg, ← Finset.mul_sum]
    ring
  have havgAbs (f : Fin r → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
    unfold avg
    rw [abs_mul, abs_of_pos (inv_pos.mpr hrR)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hrR.le)
  let err (M : Fin r → Matrix (Fin d) (Fin d) ℝ) (i : Fin r) : ℝ :=
    |(dotProduct (Z i) ((M i).mulVec (Z i)) - Matrix.trace (M i)) / (r : ℝ)|
  have hCenterBound (i : Fin r) (N : Matrix (Fin d) (Fin d) ℝ) (k : ℝ) (hk : ‖N * P‖ ≤ k) :
      |dotProduct (Y i) ((Qrow i * N).mulVec (Y i)) - Matrix.trace (Q * (N * P)) / (r : ℝ)| ≤
        |(dotProduct (Z i) ((R * (Qrow i * N) * R).mulVec (Z i)) -
          Matrix.trace (R * (Qrow i * N) * R)) / (r : ℝ)| + k / ((r : ℝ) * lam) := by
    let M := Qrow i * N
    let m := Matrix.trace (R * M * R) / (r : ℝ)
    let c := Matrix.trace (Q * (N * P)) / (r : ℝ)
    have hmc : |m - c| ≤ k / ((r : ℝ) * lam) := by
      change |(R * M * R).trace / (r : ℝ) - (Q * (N * P)).trace / (r : ℝ)| ≤ _
      rw [hCyc, mul_assoc (Qrow i), ← sub_div, ← Matrix.trace_sub, ← sub_mul, abs_div, abs_of_pos hrR]
      have hh := (hRank i).2.2.2 (N * P)
      have hbnd : ‖Qrow i‖ * ‖N * P‖ ≤ lam⁻¹ * k :=
        mul_le_mul (hQrownorm i) hk (norm_nonneg _) (inv_nonneg.mpr hlam.le)
      calc
        _ ≤ (lam⁻¹ * k) / (r : ℝ) := div_le_div_of_nonneg_right (hh.trans hbnd) hrR.le
        _ = _ := by field_simp
    rw [hYform]
    change |dotProduct (X i) (M.mulVec (X i)) / (r : ℝ) - c| ≤ _
    calc
      _ = |(dotProduct (X i) (M.mulVec (X i)) / (r : ℝ) - m) + (m - c)| := by congr 1; ring
      _ ≤ |dotProduct (X i) (M.mulVec (X i)) / (r : ℝ) - m| + |m - c| := abs_add_le _ _
      _ ≤ _ := by rw [← hCenter M i, ← sub_div]; exact add_le_add_right hmc _
  have hqavg : avg (fun i => |q i - δ|) ≤ eta := by
    have hh (i : Fin r) : |q i - δ| ≤ err B i + C / ((r : ℝ) * lam) := by
      simpa only [one_mul, mul_one, Matrix.trace_mul_comm Q P, q, δ, err, B] using
        hCenterBound i (1 : Matrix (Fin d) (Fin d) ℝ) C (by simpa only [one_mul] using hPnorm)
    apply (havgLe _ _ hh).trans
    rw [havgAdd, havgConst]
  have hwpos (i : Fin r) : 0 < w i := inv_pos.mpr (hRank i).2.1
  have hwle (i : Fin r) : w i ≤ 1 := by
    change (1 + q i)⁻¹ ≤ 1
    rw [inv_le_one₀ (hRank i).2.1]
    linarith [(hRank i).1]
  have hwerr (i : Fin r) : |w i - a| ≤ |q i - δ| := by
    have h1 := (hRank i).2.1
    have h2 : 0 < 1 + δ := by linarith
    have hh : w i - a = (δ - q i) * (w i * a) := by
      change (1 + q i)⁻¹ - (1 + δ)⁻¹ = (δ - q i) * ((1 + q i)⁻¹ * (1 + δ)⁻¹)
      field_simp [h1.ne', h2.ne']
      <;> ring
    rw [hh, abs_mul, abs_of_nonneg (mul_nonneg (hwpos i).le ha.le), abs_sub_comm δ]
    have hm : w i * a ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right (hwle i) ha.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (abs_nonneg (q i - δ))
  have hwavg : avg (fun i => |w i - a|) ≤ eta := (havgLe _ _ hwerr).trans hqavg
  have hSQ : (S + lam • I) * Q = 1 := (hShiftMul S (hcov X)).1
  have hQS : Q * (S + lam • I) = 1 := (hShiftMul S (hcov X)).2
  have hcomp : lam * v = avg w := by
    let K := ridgeCompanionCov X
    let J : Matrix (Fin r) (Fin r) ℝ := 1
    let H := K + lam • J
    have hK : K.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose X).smul (inv_nonneg.mpr hrR.le)
    have hH : H⁻¹ * H = 1 := (hShiftMul K hK).2
    have hHY : H * Y = Y * (S + lam • I) := by
      change (ridgeCompanionCov X + lam • J) * Y = _
      rw [hYK, hYS, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul lam J Y,
        Matrix.mul_smul Y lam I, show J * Y = Y from Matrix.one_mul Y,
        show Y * I = Y from Matrix.mul_one Y, Matrix.mul_assoc Y Y.transpose Y]
    have hh : H * (J - Y * Q * Y.transpose) = lam • J := by
      rw [Matrix.mul_sub, show H * J = H from mul_one H, ← Matrix.mul_assoc H (Y * Q),
        ← Matrix.mul_assoc H Y, hHY, Matrix.mul_assoc Y (S + lam • I), hSQ, Matrix.mul_one]
      change K + lam • J - Y * Y.transpose = _
      rw [← hYK]
      abel
    have hj : J - Y * Q * Y.transpose = lam • H⁻¹ := by
      calc
        _ = H⁻¹ * (H * (J - Y * Q * Y.transpose)) := by rw [← mul_assoc, hH, one_mul]
        _ = _ := by rw [hh, Matrix.mul_smul, show H⁻¹ * J = H⁻¹ from mul_one _]
    have hdiag (i : Fin r) : (lam • H⁻¹) i i = w i := by
      rw [← hj, Matrix.sub_apply, show J i i = 1 from Matrix.one_apply_eq i]
      change 1 - dotProduct (Matrix.vecMul (Y i) Q) (Y i) = w i
      rw [(hRank i).2.2.1, smul_dotProduct, ← Matrix.dotProduct_mulVec]
      change 1 - w i * q i = w i
      simp only [w]
      field_simp [(hRank i).2.1.ne']
      <;> ring
    rw [hv]
    change lam * ((r : ℝ)⁻¹ * H⁻¹.trace) = avg w
    rw [mul_left_comm]
    change (r : ℝ)⁻¹ * (lam • H⁻¹.trace) = avg w
    rw [← Matrix.trace_smul]
    unfold avg Matrix.trace
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hdiag i)
  refine ⟨ha, ha1, hBnorm, hDnorm, ?_, ?_, ?_⟩
  · rw [hcomp, ← havgConst a, ← havgSub]
    exact (havgAbs _).trans hwavg
  · let N := P * T a
    let c : ℝ := (Q * (N * P)).trace / (r : ℝ)
    let u (i : Fin r) : ℝ := dotProduct (Y i) ((Qrow i * N).mulVec (Y i))
    let m : ℝ := (d : ℝ) / (r : ℝ) * (C ^ 2 / lam ^ 2)
    have hN : ‖N * P‖ ≤ C ^ 2 / lam := by
      calc
        _ ≤ (C * lam⁻¹) * C := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          refine mul_le_mul ?_ hPnorm (norm_nonneg _) (by positivity)
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul hPnorm (hTnorm a ha.le) (norm_nonneg _) hC.le)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hc : |c| ≤ m := by
      have hM : ‖Q * (N * P)‖ ≤ C ^ 2 / lam ^ 2 := by
        calc
          _ ≤ lam⁻¹ * (C ^ 2 / lam) := (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul hQnorm hN (norm_nonneg _) (inv_nonneg.mpr hlam.le))
          _ = _ := by field_simp
      change |(Q * (N * P)).trace / (r : ℝ)| ≤ _
      rw [abs_div, abs_of_pos hrR]
      calc
        _ ≤ ((d : ℝ) * (C ^ 2 / lam ^ 2)) / (r : ℝ) := div_le_div_of_nonneg_right
          ((hTrace _).trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg d))) hrR.le
        _ = _ := by unfold m; ring
    have huavg : avg (fun i => |u i - c|) ≤ E (D a) + C ^ 2 / ((r : ℝ) * lam ^ 2) := by
      have hh (i : Fin r) : |u i - c| ≤ err (D a) i + C ^ 2 / ((r : ℝ) * lam ^ 2) := by
        have hk : (C ^ 2 / lam) / ((r : ℝ) * lam) = C ^ 2 / ((r : ℝ) * lam ^ 2) := by field_simp
        simpa only [hk, u, c, err, D, N, mul_assoc] using hCenterBound i N (C ^ 2 / lam) hN
      apply (havgLe _ _ hh).trans
      rw [havgAdd, havgConst]
    have hSSum : S = ∑ i : Fin r, Matrix.vecMulVec (Y i) (Y i) := by
      rw [hYS]
      ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hSTrace : (S * (Q * N)).trace = ∑ i : Fin r, w i * u i := by
      rw [hSSum, Matrix.sum_mul, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, ← Matrix.vecMul_vecMul,
        (hRank i).2.2.1]
      rw [Matrix.smul_vecMul, dotProduct_smul, Matrix.vecMul_vecMul,
        dotProduct_comm (Y i) (Matrix.vecMul (Y i) (Qrow i * N)), ← Matrix.dotProduct_mulVec]
      rfl
    have hdiff : Q - T a = T a * (a • P - S) * Q := by
      have h : a • P - S = (lam • I + a • P) - (S + lam • I) := by abel
      rw [h, mul_sub, sub_mul, (hTinv a ha.le).2, one_mul,
        mul_assoc (T a) (S + lam • I), hSQ, mul_one]
    let τ : ℝ := (P * T a).trace / (r : ℝ)
    have htrace : δ - τ = a * c - avg (fun i => w i * u i) := by
      change (P * Q).trace / (r : ℝ) - (P * T a).trace / (r : ℝ) = _
      rw [← sub_div, ← Matrix.trace_sub, ← mul_sub, hdiff, ← mul_assoc P,
        ← mul_assoc P (T a)]
      change (N * (a • P - S) * Q).trace / (r : ℝ) = _
      rw [Matrix.trace_mul_cycle, mul_sub, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm (Q * N) S,
        Matrix.mul_assoc Q N P, hSTrace]
      unfold c avg
      change (a * (Q * (N * P)).trace - (∑ i, w i * u i)) / (r : ℝ) = _
      ring
    have hcancel : δ - τ = avg (fun i => c * (a - w i) + w i * (c - u i)) := by
      rw [htrace]
      have hpoint (i : Fin r) : c * (a - w i) + w i * (c - u i) = a * c - w i * u i := by ring
      simp only [hpoint, havgSub, havgConst]
    have hres : |δ - τ| ≤ E (D a) + C ^ 2 / ((r : ℝ) * lam ^ 2) + m * eta := by
      rw [hcancel]
      refine (havgAbs _).trans ?_
      have hp (i : Fin r) : |c * (a - w i) + w i * (c - u i)| ≤
          m * |w i - a| + |u i - c| := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_sub_comm a, abs_sub_comm c, abs_of_pos (hwpos i)]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwle i) (abs_nonneg (u i - c)))
      apply (havgLe _ _ hp).trans
      rw [havgAdd, havgMul]
      have hm : 0 ≤ m := by unfold m; positivity
      linarith [mul_le_mul_of_nonneg_left hwavg hm, huavg]
    have hUs : U * star U = 1 :=
      Unitary.mul_star_self_of_mem hP.isHermitian.eigenvectorUnitary.property
    let g (j : Fin d) := a * e j
    let k (j : Fin d) := (lam + g j)⁻¹
    have hg (j : Fin d) : 0 < lam + g j :=
      add_pos_of_pos_of_nonneg hlam (mul_nonneg ha.le (hP.eigenvalues_nonneg j))
    have hdiag : a • P = U * Matrix.diagonal g * star U := by
      have hh : Matrix.diagonal g = a • Matrix.diagonal e := Matrix.diagonal_smul a e
      rw [hh, Matrix.mul_smul U, Matrix.smul_mul, ← hPd]
    have ht : T a = U * Matrix.diagonal k * star U := by
      change (lam • I + a • P)⁻¹ = _
      rw [add_comm, hdiag]
      exact hDiagShift U hU hUs g hg
    have hτ : a * τ = (r : ℝ)⁻¹ * ∑ j : Fin d, a * e j / (lam + a * e j) := by
      unfold τ
      rw [hPd, ht]
      have hh : U * Matrix.diagonal e * star U * (U * Matrix.diagonal k * star U) =
          U * Matrix.diagonal e * (star U * U) * Matrix.diagonal k * star U := by noncomm_ring
      rw [hh, hU, mul_one, mul_assoc U, Matrix.diagonal_mul_diagonal,
        Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_diagonal]
      simp only [div_eq_mul_inv, k, g, mul_assoc, ← Finset.mul_sum]
      ring
    have hact : a * δ = 1 - a := by
      change (1 + δ)⁻¹ * δ = 1 - (1 + δ)⁻¹
      have hh : 0 < 1 + δ := by linarith
      field_simp [hh.ne']
      <;> ring
    rw [← hτ, ← hact, ← mul_sub, abs_mul, abs_of_pos ha]
    have hlast : a * |δ - τ| ≤ |δ - τ| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (abs_nonneg (δ - τ))
    exact hlast.trans hres
  · intro s t hs ht
    let k : ℝ := C ^ 2 / lam ^ 3 * |s - t|
    let p (i : Fin r) : ℝ := dotProduct (X i) (X i) / (r : ℝ)
    let F (u : ℝ) (i : Fin r) :=
      (dotProduct (Z i) ((D u i).mulVec (Z i)) - Matrix.trace (D u i)) / (r : ℝ)
    have hpoint (i : Fin r) : |(|F s i| - |F t i|)| ≤ k * (p i + (d : ℝ) / (r : ℝ) * C) := by
      let M := Qrow i * P * (T s - T t)
      have hM : D s i - D t i = R * M * R := by
        change R * Qrow i * P * T s * R - R * Qrow i * P * T t * R = _
        unfold M
        noncomm_ring
      have hf : F s i - F t i =
          (dotProduct (X i) (M.mulVec (X i)) - Matrix.trace (R * M * R)) / (r : ℝ) := by
        unfold F
        rw [← sub_div]
        have hz := hCenter M i
        rw [← hM, Matrix.sub_mulVec, dotProduct_sub] at hz
        rw [← hz, ← hM, Matrix.trace_sub]
        ring
      have hmn : ‖M‖ ≤ k := hMdiffnorm i s t hs.1 ht.1
      have hx : 0 ≤ dotProduct (X i) (X i) := by
        exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (X i j))
      have hq := (hQuad M (X i)).trans (mul_le_mul_of_nonneg_right hmn hx)
      have htr := (hTrace (R * M * R)).trans (mul_le_mul_of_nonneg_left
        ((hSandwich M).trans (mul_le_mul_of_nonneg_left hmn hC.le)) (Nat.cast_nonneg d))
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [hf, abs_div, abs_of_pos hrR]
      calc
        _ ≤ (|dotProduct (X i) (M.mulVec (X i))| + |(R * M * R).trace|) / (r : ℝ) := by
          gcongr
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le (dotProduct (X i) (M.mulVec (X i))) (- (R * M * R).trace))
        _ ≤ (k * dotProduct (X i) (X i) + (d : ℝ) * (C * k)) / (r : ℝ) := by gcongr
        _ = _ := by unfold p; ring
    change |(r : ℝ)⁻¹ * (∑ i, |F s i|) - (r : ℝ)⁻¹ * (∑ i, |F t i|)| ≤ _
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hrR)]
    calc
      _ ≤ (r : ℝ)⁻¹ * ∑ i : Fin r, |(|F s i| - |F t i|)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (r : ℝ)⁻¹ * ∑ i : Fin r, k * (p i + (d : ℝ) / (r : ℝ) * C) := by
        gcongr with i
        exact hpoint i
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hL]
        change (r : ℝ)⁻¹ * (k * ((∑ i, p i) + ((d : ℝ) / (r : ℝ)) * ((r : ℝ) * C))) =
          (C ^ 2 / lam ^ 3) * ((r : ℝ)⁻¹ * (∑ i, p i) + (d : ℝ) / (r : ℝ) * C) * |s - t|
        unfold k
        field_simp
        <;> ring
  })
  /- @proof-region region.target-node.session.f28511460fa807bc end -/

end Statlib.Imported

