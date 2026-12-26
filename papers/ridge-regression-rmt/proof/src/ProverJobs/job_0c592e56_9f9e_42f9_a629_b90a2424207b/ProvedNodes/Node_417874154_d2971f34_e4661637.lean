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
theorem ridge_companion_transform_finite_d2971f34 : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) ℝ) (z : ℂ)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)),
    ((p : ℂ) / (n : ℂ)) * (ridgeStieltjes (ridgeSampleSpectral A) z + 1 / z) =
      ridgeStieltjes (ridgeCompanionSpectral A) z + 1 / z := by
  /- @proof-region region.target-node.session.76b47180dc1c4f0d begin -/
  classical
  intro n p hn hp A z hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hz
    exact ⟨0, by simp, by simpa using h.symm⟩
  have hsum (d : ℕ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
      ridgeStieltjes (ridgeSpectralMeasure hM.isHermitian) z =
        ((d : ℝ)⁻¹ : ℝ) • ∑ i : Fin d, ((hM.isHermitian.eigenvalues i : ℂ) - z)⁻¹ := by
    let μ (i : Fin d) : Measure ℝ := Measure.dirac (hM.isHermitian.eigenvalues i)
    let f (t : ℝ) : ℂ := ((t : ℂ) - z)⁻¹
    have hres (s : Finset (Fin d)) :
        (∑ i ∈ s, μ i).restrict (Set.Ici (0 : ℝ)) = ∑ i ∈ s, μ i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hi' : hM.isHermitian.eigenvalues i ∈ Set.Ici (0 : ℝ) := hM.eigenvalues_nonneg i
        simp [Finset.sum_insert hi, Measure.restrict_add, ih, μ, restrict_dirac, hi']
    change (∫ t in Set.Ici (0 : ℝ), f t ∂((d : ENNReal)⁻¹ • ∑ i, μ i)) = _
    rw [Measure.restrict_smul, hres, integral_smul_measure, integral_finset_sum_measure]
    · simp [μ, f, integral_dirac]
    · intro i _
      exact integrable_dirac (by simp)
  have hresolvent (d : ℕ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
      ∃ R : Matrix (Fin d) (Fin d) ℂ,
        (M.map Complex.ofReal - z • 1) * R = 1 ∧
        R * (M.map Complex.ofReal - z • 1) = 1 ∧
        ridgeStieltjes (ridgeSpectralMeasure hM.isHermitian) z = (d : ℂ)⁻¹ * R.trace := by
    let u := hM.isHermitian.eigenvectorUnitary
    let F : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
    let U := F (u : Matrix (Fin d) (Fin d) ℝ)
    let V := F (star (u : Matrix (Fin d) (Fin d) ℝ))
    let D (i : Fin d) : ℂ := (hM.isHermitian.eigenvalues i : ℂ)
    have hUV : U * V = 1 := by
      change F _ * F _ = 1
      have hu : (u : Matrix (Fin d) (Fin d) ℝ) * star (u : Matrix (Fin d) (Fin d) ℝ) = 1 :=
        (Unitary.mem_iff.mp u.property).2
      rw [← map_mul, hu, map_one]
    have hVU : V * U = 1 := by
      change F _ * F _ = 1
      rw [← map_mul, Unitary.coe_star_mul_self u, map_one]
    have hdiag : F (Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues)) =
        Matrix.diagonal D := by
      change (Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues)).map Complex.ofReal = _
      rw [Matrix.diagonal_map (by simp : Complex.ofReal 0 = 0)]
      rfl
    have hspec : M.map Complex.ofReal = U * Matrix.diagonal D * V := by
      change F M = _
      have h := hM.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      calc
        F M = F ((u : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) *
            star (u : Matrix (Fin d) (Fin d) ℝ)) := congrArg F h
        _ = _ := by rw [map_mul, map_mul, hdiag]
    have hshift : M.map Complex.ofReal - z • 1 = U * Matrix.diagonal (fun i => D i - z) * V := by
      have hc : Matrix.diagonal (fun _ : Fin d => z) = z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        calc
          _ = Matrix.diagonal (z • (fun _ : Fin d => (1 : ℂ))) := by
            congr 1
            funext i
            change z = z * 1
            simp
          _ = _ := by rw [Matrix.diagonal_smul, Matrix.diagonal_one]
      rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← hspec, hc,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUV]
    have hne (i : Fin d) : D i - z ≠ 0 := by
      intro h
      exact hz ⟨_, hM.eigenvalues_nonneg i, sub_eq_zero.mp h⟩
    let E := Matrix.diagonal (fun i : Fin d => (D i - z)⁻¹)
    let L := Matrix.diagonal (fun i : Fin d => D i - z)
    have hLE : L * E = 1 := by
      dsimp [L, E]
      rw [Matrix.diagonal_mul_diagonal]
      simpa [hne] using (Matrix.diagonal_one (n := Fin d) (α := ℂ))
    have hEL : E * L = 1 := by
      dsimp [L, E]
      rw [Matrix.diagonal_mul_diagonal]
      simpa [hne] using (Matrix.diagonal_one (n := Fin d) (α := ℂ))
    have hprod (X Y : Matrix (Fin d) (Fin d) ℂ) (h : X * Y = 1) :
        (U * X * V) * (U * Y * V) = 1 := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V U, hVU, Matrix.one_mul,
        ← Matrix.mul_assoc X Y, h, Matrix.one_mul, hUV]
    refine ⟨U * E * V, ?_, ?_, ?_⟩
    · rw [hshift]
      exact hprod L E hLE
    · rw [hshift]
      exact hprod E L hEL
    · rw [Matrix.trace_mul_comm (U * E) V, ← Matrix.mul_assoc, hVU,
        Matrix.one_mul, hsum d hM, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [show E.trace = ∑ i : Fin d, (D i - z)⁻¹ from Matrix.trace_diagonal _]
  let B := A.map Complex.ofReal
  let C := A.conjTranspose.map Complex.ofReal
  let c : ℂ := (n : ℂ)⁻¹
  let S := (ridgeSampleCov A).map Complex.ofReal
  let T := (ridgeCompanionCov A).map Complex.ofReal
  have hmap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
      ((n : ℝ)⁻¹ • M).map Complex.ofReal = c • M.map Complex.ofReal := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, c]
  have hS : S = c • (C * B) := by
    change ((n : ℝ)⁻¹ • (A.conjTranspose * A)).map Complex.ofReal = _
    rw [hmap]
    change c • (A.conjTranspose * A).map Complex.ofRealHom = _
    rw [Matrix.map_mul]
    rfl
  have hT : T = c • (B * C) := by
    change ((n : ℝ)⁻¹ • (A * A.conjTranspose)).map Complex.ofReal = _
    rw [hmap]
    change c • (A * A.conjTranspose).map Complex.ofRealHom = _
    rw [Matrix.map_mul]
    rfl
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hpS : (ridgeSampleCov A).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self A).smul hnonneg
  have hpT : (ridgeCompanionCov A).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose A).smul hnonneg
  obtain ⟨R, hSR, _, hP⟩ := hresolvent p hpS
  obtain ⟨Q, _, hQT, hG⟩ := hresolvent n hpT
  change (S - z • 1) * R = 1 at hSR
  change Q * (T - z • 1) = 1 at hQT
  change ridgeStieltjes (ridgeSampleSpectral A) z = _ at hP
  change ridgeStieltjes (ridgeCompanionSpectral A) z = _ at hG
  have hTB : T * B = B * S := by
    rw [hT, hS, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hinter : (T - z • 1) * B = B * (S - z • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hTB]
  have hBR : B * R = Q * B := by
    calc
      B * R = (Q * (T - z • 1)) * (B * R) := by rw [hQT, Matrix.one_mul]
      _ = Q * (((T - z • 1) * B) * R) := by simp only [Matrix.mul_assoc]
      _ = Q * (B * ((S - z • 1) * R)) := by rw [hinter, Matrix.mul_assoc B]
      _ = Q * B := by rw [hSR, Matrix.mul_one]
  have htrace : (S * R).trace = (Q * T).trace := by
    calc
      (S * R).trace = (c • (C * (B * R))).trace := by
        rw [hS, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (c • ((B * R) * C)).trace := by
        rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm C (B * R)]
      _ = (Q * T).trace := by rw [hBR, Matrix.mul_assoc, hT, Matrix.mul_smul]
  have hSR' : S * R = 1 + z • R := by
    apply sub_eq_iff_eq_add.mp
    simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hSR
  have hQT' : Q * T = 1 + z • Q := by
    apply sub_eq_iff_eq_add.mp
    simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hQT
  have htr : (p : ℂ) + z * R.trace = (n : ℂ) + z * Q.trace := by
    simpa only [hSR', hQT', Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] using htrace
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  rw [hP, hG]
  calc
    _ = ((n : ℂ) * z)⁻¹ * ((p : ℂ) + z * R.trace) := by
      field_simp [hn0, hp0, hz0] <;> ring
    _ = ((n : ℂ) * z)⁻¹ * ((n : ℂ) + z * Q.trace) := by rw [htr]
    _ = _ := by field_simp [hn0, hz0] <;> ring
  /- @proof-region region.target-node.session.76b47180dc1c4f0d end -/

end Statlib.Imported

