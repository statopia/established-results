import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem signed_hessian_pure_kernel_08789c0a : ∀ (r : ℕ) (f : Support r → ℝ) (hf : ContDiff ℝ 4 f)
    (x z : Support r) (g h : ℝ),
      -(1 / 2 : ℝ) * (∫ v in (0 : ℝ)..1,
        (2 * (1 + h - (1 + 2 * h) * v)) *
          iteratedFDeriv ℝ 2 f (x + (v * g) • z) ![z, z]) =
        -(1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![z, z] -
          (g * (1 - h) / 6) * iteratedFDeriv ℝ 3 f x ![z, z, z] +
          (∫ s in (0 : ℝ)..1,
            (g ^ 2 * (1 - s) ^ 2 * (h - 1 + (1 + 2 * h) * s) / 6) *
              iteratedFDeriv ℝ 4 f (x + (s * g) • z) ![z, z, z, z]) := by
  /- @proof-region region.target-node.session.52757a9aa14b4b26 begin -/
  intro r f hf x z g h
  let p (s : ℝ) : Support r := x + (s * g) • z
  let D (n : ℕ) (s : ℝ) : ℝ := iteratedFDeriv ℝ n f (p s) (fun _ => z)
  have hp (s : ℝ) : HasDerivAt p (g • z) s := by
    have hi : HasDerivAt (fun v : ℝ => v) 1 s := hasDerivAt_id s
    simpa [p] using ((hi.mul_const g).smul_const z).const_add x
  have hD (n : ℕ) (hn : (n : WithTop ℕ∞) < 4) (s : ℝ) :
      HasDerivAt (D n) (g * D (n + 1) s) s := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Support r) ℝ (fun _ => z)
    have h1 := ((hf.differentiable_iteratedFDeriv hn (p s)).hasFDerivAt).comp_hasDerivAt s (hp s)
    have h2 := L.hasFDerivAt.comp_hasDerivAt s h1
    change HasDerivAt (D n)
      ((fderiv ℝ (iteratedFDeriv ℝ n f) (p s) (g • z)) (fun _ => z)) s at h2
    rw [map_smul] at h2
    rw [show D (n + 1) s = (fderiv ℝ (iteratedFDeriv ℝ n f) (p s) z) (fun _ => z) from
      iteratedFDeriv_succ_apply_left (fun _ => z)]
    exact h2
  let K (s : ℝ) : ℝ := (1 - s) ^ 2 * (h - 1 + (1 + 2 * h) * s) / 6
  let J (s : ℝ) : ℝ := (1 - s) * (1 - (1 + 2 * h) * s) / 2
  let W (s : ℝ) : ℝ := 2 * (1 + h - (1 + 2 * h) * s)
  have hK (s : ℝ) : HasDerivAt K (J s) s := by
    have hi : HasDerivAt (fun v : ℝ => v) 1 s := hasDerivAt_id s
    have ha := hi.const_sub (1 : ℝ)
    have hb := ((hi.const_mul (1 + 2 * h)).const_add (h - 1))
    convert ((ha.pow 2).mul hb).div_const (6 : ℝ) using 1
    change J s = (2 * (1 - s) ^ (2 - 1 : ℕ) * (-1) * (h - 1 + (1 + 2 * h) * s) +
      (1 - s) ^ 2 * ((1 + 2 * h) * 1)) / 6
    unfold J
    ring
  have hJ (s : ℝ) : HasDerivAt J (-(1 / 2 : ℝ) * W s) s := by
    have hi : HasDerivAt (fun v : ℝ => v) 1 s := hasDerivAt_id s
    have ha := hi.const_sub (1 : ℝ)
    have hb := (hi.const_mul (1 + 2 * h)).const_sub (1 : ℝ)
    convert (ha.mul hb).div_const (2 : ℝ) using 1
    unfold W
    ring
  have hn2 : (2 : WithTop ℕ∞) < 4 := by decide
  have hn3 : (3 : WithTop ℕ∞) < 4 := by decide
  let F (s : ℝ) := J s * D 2 s - K s * (g * D 3 s)
  let A (s : ℝ) := W s * D 2 s
  let B (s : ℝ) := K s * (g * (g * D 4 s))
  have hF (s : ℝ) : HasDerivAt F (-(1 / 2 : ℝ) * A s - B s) s := by
    have h2 : HasDerivAt (D 2) (g * D 3 s) s := hD 2 hn2 s
    have h3 : HasDerivAt (D 3) (g * D 4 s) s := hD 3 hn3 s
    convert ((hJ s).mul h2).sub ((hK s).mul (h3.const_mul g)) using 1
    unfold A B
    ring
  have hc (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 4) : Continuous (D n) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Support r) ℝ (fun _ => z)
    exact L.continuous.comp ((hf.continuous_iteratedFDeriv hn).comp (by unfold p; fun_prop))
  have hA : Continuous A := by
    have h := hc 2 (by decide)
    unfold A W
    fun_prop
  have hB : Continuous B := by
    have h := hc 4 (by decide)
    unfold B K
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun s _ => hF s)
    (show IntervalIntegrable (fun s => -(1 / 2 : ℝ) * A s - B s) volume 0 1 from
      (show Continuous (fun s => -(1 / 2 : ℝ) * A s - B s) by fun_prop).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun s => -(1 / 2 : ℝ) * A s) by fun_prop).intervalIntegrable 0 1)
    (hB.intervalIntegrable 0 1), intervalIntegral.integral_const_mul] at hFTC
  have hend : F 1 - F 0 = -(1 / 2 : ℝ) * D 2 0 - (g * (1 - h) / 6) * D 3 0 := by
    unfold F J K
    ring
  rw [hend] at hFTC
  have hresult : -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, A s) =
      -(1 / 2 : ℝ) * D 2 0 - (g * (1 - h) / 6) * D 3 0 + (∫ s in (0 : ℝ)..1, B s) := by
    linarith only [hFTC]
  have hv2 : (fun _ : Fin 2 => z) = ![z, z] := by
    funext i
    fin_cases i <;> rfl
  have hv3 : (fun _ : Fin 3 => z) = ![z, z, z] := by
    funext i
    fin_cases i <;> rfl
  have hv4 : (fun _ : Fin 4 => z) = ![z, z, z, z] := by
    funext i
    fin_cases i <;> rfl
  have hkernel (s : ℝ) : B s = (g ^ 2 * (1 - s) ^ 2 * (h - 1 + (1 + 2 * h) * s) / 6) * D 4 s := by
    unfold B K
    ring
  have hBi : (∫ s in (0 : ℝ)..1, B s) =
      ∫ s in (0 : ℝ)..1, (g ^ 2 * (1 - s) ^ 2 * (h - 1 + (1 + 2 * h) * s) / 6) * D 4 s := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hkernel s
  rw [hBi] at hresult
  simpa [A, W, D, p, hv2, hv3, hv4] using hresult
  /- @proof-region region.target-node.session.52757a9aa14b4b26 end -/

end

end Statlib.Imported

