import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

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
theorem ridge_companion_transform_finite_72f635ef : ∀ {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (hp : 0 < p)
    (z : ℂ) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)),
    ((p : ℂ) / (n : ℂ)) * (ridgeStieltjes (ridgeSampleSpectral A) z + 1 / z) =
      ridgeStieltjes (ridgeCompanionSpectral A) z + 1 / z := by
  /- @proof-region region.target-node.session.aa52ccd8df01d214 begin -/
  classical
  intro n p A hn hp z hz
  have hz_sub (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) - z ≠ 0 := by
    intro h
    exact hz ⟨t, ht, sub_eq_zero.mp h⟩
  have hz0 : z ≠ 0 := by simpa using (hz_sub 0 le_rfl)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hsum {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
      ridgeStieltjes (ridgeSpectralMeasure hM.isHermitian) z =
        (d : ℂ)⁻¹ * ∑ j : Fin d, ((hM.isHermitian.eigenvalues j : ℂ) - z)⁻¹ := by
    let μ (j : Fin d) := Measure.dirac (hM.isHermitian.eigenvalues j)
    have hμ : (∑ j, μ j).restrict (Set.Ici 0) = ∑ j, μ j := by
      rw [← Measure.sum_fintype, Measure.restrict_sum μ measurableSet_Ici,
        Measure.sum_fintype, Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      have hj : hM.isHermitian.eigenvalues j ∈ Set.Ici (0 : ℝ) := hM.eigenvalues_nonneg j
      simp [μ, restrict_dirac, hj]
    unfold ridgeStieltjes ridgeSpectralMeasure
    change (∫ t, ((t : ℂ) - z)⁻¹ ∂(((d : ENNReal)⁻¹ • ∑ j, μ j).restrict _)) = _
    rw [Measure.restrict_smul, hμ, integral_smul_measure,
      integral_finset_sum_measure (fun j _ => integrable_dirac (by simp))]
    simp [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  have hres {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
      ∃ R : Matrix (Fin d) (Fin d) ℂ,
        let S := M.map Complex.ofRealHom - z • (1 : Matrix (Fin d) (Fin d) ℂ)
        S * R = 1 ∧ R * S = 1 ∧
          R.trace = ∑ j : Fin d, ((hM.isHermitian.eigenvalues j : ℂ) - z)⁻¹ := by
    let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ :=
      Complex.ofRealHom.mapMatrix
    let u := hM.isHermitian.eigenvectorUnitary
    let U := f (↑u)
    let V := f (star (↑u))
    have hVU : V * U = 1 := by
      rw [← map_mul, Matrix.UnitaryGroup.star_mul_self, map_one]
    have hUV : U * V = 1 := by
      change f (↑u) * f (↑(star u)) = 1
      rw [← map_mul, Unitary.coe_mul_star_self, map_one]
    let D := Matrix.diagonal (fun j : Fin d => (hM.isHermitian.eigenvalues j : ℂ))
    have hD : M.map Complex.ofRealHom = U * D * V := by
      have h := congrArg f hM.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul] at h
      change M.map Complex.ofRealHom = _ at h
      change _ = f (↑u) * D * f (star (↑u))
      simpa [u, f, D, Matrix.diagonal_map Complex.ofRealHom.map_zero,
        RCLike.ofReal_real_eq_id] using h
    let E := Matrix.diagonal (fun j : Fin d => (hM.isHermitian.eigenvalues j : ℂ) - z)
    let F := Matrix.diagonal (fun j : Fin d => ((hM.isHermitian.eigenvalues j : ℂ) - z)⁻¹)
    have hE : E = D - z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    have hS : M.map Complex.ofRealHom - z • (1 : Matrix (Fin d) (Fin d) ℂ) = U * E * V := by
      rw [hD, hE, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUV]
    have hEF : E * F = 1 := by
      simp [E, F, Matrix.diagonal_mul_diagonal,
        fun j => hz_sub _ (hM.eigenvalues_nonneg j), Matrix.diagonal_one]
    have hFE : F * E = 1 := by
      simp [E, F, Matrix.diagonal_mul_diagonal,
        fun j => hz_sub _ (hM.eigenvalues_nonneg j), Matrix.diagonal_one]
    have hconj (X Y : Matrix (Fin d) (Fin d) ℂ) :
        (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
      rw [← Matrix.mul_assoc (U * X * V) (U * Y) V,
        ← Matrix.mul_assoc (U * X * V) U Y, Matrix.mul_assoc (U * X) V U,
        hVU, Matrix.mul_one, Matrix.mul_assoc U X Y]
    refine ⟨U * F * V, ?_⟩
    dsimp only
    rw [hS, hconj, hconj, hEF, hFE, Matrix.mul_one, hUV]
    refine ⟨rfl, rfl, ?_⟩
    rw [Matrix.trace_mul_comm (U * F) V, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
    exact Matrix.trace_diagonal _
  let c : ℝ := (n : ℝ)⁻¹
  let hP := (Matrix.posSemidef_conjTranspose_mul_self A).smul
    (show 0 ≤ c from inv_nonneg.mpr (Nat.cast_nonneg n))
  let hG := (Matrix.posSemidef_self_mul_conjTranspose A).smul
    (show 0 ≤ c from inv_nonneg.mpr (Nat.cast_nonneg n))
  let B : Matrix (Fin p) (Fin n) ℝ := c • A.conjTranspose
  let X := A.map Complex.ofRealHom
  let Y := B.map Complex.ofRealHom
  have hPmap : (c • (A.conjTranspose * A)).map Complex.ofRealHom = Y * X := by
    rw [← Matrix.smul_mul, Matrix.map_mul (f := Complex.ofRealHom)]
  have hGmap : (c • (A * A.conjTranspose)).map Complex.ofRealHom = X * Y := by
    rw [← Matrix.mul_smul, Matrix.map_mul (f := Complex.ofRealHom)]
  obtain ⟨P, hPl, hPr, hPt⟩ := hres hP
  obtain ⟨G, hGl, hGr, hGt⟩ := hres hG
  let S : Matrix (Fin p) (Fin p) ℂ := Y * X - z • 1
  let T : Matrix (Fin n) (Fin n) ℂ := X * Y - z • 1
  have hPS : S * P = 1 := by simpa only [S, ← hPmap] using hPl
  have hSP : P * S = 1 := by simpa only [S, ← hPmap] using hPr
  have hTG : T * G = 1 := by simpa only [T, ← hGmap] using hGl
  have hGT : G * T = 1 := by simpa only [T, ← hGmap] using hGr
  have hTX : T * X = X * S := by
    dsimp only [T, S]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hXP : X * P = G * X := calc
    X * P = (G * T) * X * P := by rw [hGT, Matrix.one_mul]
    _ = G * (X * S) * P := by rw [Matrix.mul_assoc G T X, hTX]
    _ = G * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc X S P, hPS, Matrix.mul_one]
  have htr : (P * (Y * X)).trace = (G * (X * Y)).trace := calc
    _ = ((P * Y) * X).trace := by rw [Matrix.mul_assoc]
    _ = (X * (P * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (G * (X * Y)).trace := by rw [← Matrix.mul_assoc X P Y, hXP, Matrix.mul_assoc]
  have hpa : P * (Y * X) = 1 + z • P := by
    apply eq_add_of_sub_eq
    simpa only [S, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hSP
  have hga : G * (X * Y) = 1 + z • G := by
    apply eq_add_of_sub_eq
    simpa only [T, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hGT
  rw [hpa, hga, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_fin, Fintype.card_fin, Matrix.trace_smul, Matrix.trace_smul] at htr
  change (p : ℂ) + z * P.trace = (n : ℂ) + z * G.trace at htr
  unfold ridgeSampleSpectral ridgeCompanionSpectral
  rw [hsum hP, hsum hG, ← hPt, ← hGt]
  apply mul_left_cancel₀ (mul_ne_zero hn0 hz0)
  calc
    _ = (p : ℂ) + z * P.trace := by field_simp; ring
    _ = (n : ℂ) + z * G.trace := htr
    _ = _ := by field_simp; ring
  /- @proof-region region.target-node.session.aa52ccd8df01d214 end -/

end Statlib.Imported

