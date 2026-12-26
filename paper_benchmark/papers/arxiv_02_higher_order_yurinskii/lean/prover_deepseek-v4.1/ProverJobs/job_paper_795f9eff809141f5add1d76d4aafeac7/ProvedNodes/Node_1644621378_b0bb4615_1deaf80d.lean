import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_3828294239_6b293b9d_003aec1e

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7
open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem complex_partial_derivative_differentiable_b0bb4615 : ∀ (d : ℕ) (j : Fin d) (G : (Fin d → ℂ) → ℂ) (hG : Differentiable ℂ G),
    Differentiable ℂ
      (fun z : Fin d → ℂ => fderiv ℂ G z (Pi.single j (1 : ℂ))) := by
  /- @proof-region region.target-node.session.502b79eae0735ea2 begin -/
  intro d j G hG
  intro z
  let c : ℂ := z j
  let R : ℝ := 2
  have hslice : ∀ w : Fin d → ℂ, dist (w j) c < R →
      fderiv ℂ G w (Pi.single j (1 : ℂ)) =
        (2 * ↑Real.pi * Complex.I)⁻¹ •
          ∮ (ζ : ℂ) in C(c, R), ((ζ - w j) ^ 2)⁻¹ • G (Function.update w j ζ) := by
    intro w hw
    let f : ℂ → ℂ := fun s => G (Function.update w j s)
    have hdiff : Differentiable ℂ f := by
      intro s
      have hupd : DifferentiableAt ℂ (fun t : ℂ => Function.update w j t) s := by
        rw [differentiableAt_pi]
        intro k
        by_cases hk : k = j
        · subst k
          simpa [Function.update] using (differentiableAt_id : DifferentiableAt ℂ (fun t : ℂ => t) s)
        · have hconst : (fun t : ℂ => Function.update w j t k) = fun _ => w k := by
            funext t
            simp [Function.update, hk]
          rw [hconst]
          exact differentiableAt_const _
      exact (hG (Function.update w j s)).comp s hupd
    have hball : w j ∈ Metric.ball c R := by simpa using hw
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        (E := ℂ) (U := Set.univ) (c := c) (w₀ := w j) (R := R) (f := f)
        isOpen_univ (by simp) hdiff.differentiableOn hball
    have hupdderiv : HasDerivAt (fun t : ℂ => Function.update w j t)
        (Pi.single j (1 : ℂ)) (w j) := by
      rw [hasDerivAt_pi]
      intro k
      by_cases hk : k = j
      · subst k
        simpa [Function.update] using (hasDerivAt_id (𝕜 := ℂ) (w j))
      · have hconst : (fun t : ℂ => Function.update w j t k) = fun _ => w k := by
          funext t
          simp [Function.update, hk]
        rw [hconst]
        simpa [Pi.single, hk] using (hasDerivAt_const (𝕜 := ℂ) (x := w j) (c := w k))
    have hupdval : Function.update w j (w j) = w := by
      funext k
      by_cases hk : k = j <;> simp [Function.update, hk]
    have hG' : HasFDerivAt G (fderiv ℂ G w) (Function.update w j (w j)) := by
      simpa [hupdval] using (hG w).hasFDerivAt
    have hderiv : HasDerivAt f (fderiv ℂ G w (Pi.single j (1 : ℂ))) (w j) :=
      hG'.comp_hasDerivAt (w j) hupdderiv
    rw [← hderiv.deriv, ← hcauchy]
  let F : (Fin d → ℂ) → ℝ → ℂ := fun w θ =>
    deriv (circleMap c R) θ •
      (((circleMap c R θ - w j) ^ 2)⁻¹ • G (Function.update w j (circleMap c R θ)))
  let I : (Fin d → ℂ) → ℂ := fun w =>
    ∫ θ in Set.Icc 0 (2 * Real.pi), F w θ
  have heq_event : (fun w : Fin d → ℂ => fderiv ℂ G w (Pi.single j (1 : ℂ))) =ᶠ[nhds z]
      (fun w : Fin d → ℂ => (2 * ↑Real.pi * Complex.I)⁻¹ • I w) := by
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hwz : dist w z < 1 / 2 := by simpa [Metric.mem_ball] using hw
    have hcoord : dist (w j) c < R := by
      have h₁ : dist (w j) (z j) ≤ dist w z := by
        simpa [dist_eq_norm] using norm_le_pi_norm (w - z) j
      have h₂ : dist (w j) c = dist (w j) (z j) := rfl
      rw [h₂]
      linarith
    have hwformula := hslice w hcoord
    change fderiv ℂ G w (Pi.single j (1 : ℂ)) = (2 * ↑Real.pi * Complex.I)⁻¹ • I w
    rw [hwformula, circleIntegral_def_Icc]
  have hI : DifferentiableAt ℂ I z := by
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 (2 * Real.pi))
    let s : Set (Fin d → ℂ) := Metric.closedBall z (1 / 2)
    let proj_j : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    let Rj : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      ContinuousLinearMap.pi fun k =>
        if k = j then (0 : (Fin d → ℂ) →L[ℂ] ℂ) else ContinuousLinearMap.proj k
    let F' : ℝ → (Fin d → ℂ) →L[ℂ] ℂ := fun θ =>
      let ζ := circleMap c R θ
      let u := ζ - z j
      (deriv (circleMap c R) θ) •
        (((u ^ 2)⁻¹) •
            (fderiv ℂ (fun w : Fin d → ℂ => G (Function.update w j ζ)) z) +
          G (Function.update z j ζ) •
            ((2 * (u ^ 3)⁻¹) • proj_j))
    have hderiv_all : ∀ θ : ℝ,
        HasFDerivAt (fun w : Fin d → ℂ => F w θ) (F' θ) z := by
      intro θ
      let ζ : ℂ := circleMap c R θ
      let u : ℂ := ζ - z j
      have hupdate_eq : (fun w : Fin d → ℂ => Function.update w j ζ) =
          fun w => Function.update z j ζ + Rj (w - z) := by
        funext w k
        by_cases hk : k = j
        · subst k
          simp [Rj, Function.update]
        · simp [Rj, Function.update, hk]
      have hsub : HasFDerivAt (fun w : Fin d → ℂ => w - z)
          (ContinuousLinearMap.id ℂ (Fin d → ℂ)) z := by
        simpa using (hasFDerivAt_id (𝕜 := ℂ) (x := z)).sub_const z
      have hupdate : HasFDerivAt (fun w : Fin d → ℂ => Function.update w j ζ) Rj z := by
        have hRj : HasFDerivAt Rj Rj (z - z) :=
          ContinuousLinearMap.hasFDerivAt Rj (x := z - z)
        have hconst : HasFDerivAt (fun _ : Fin d → ℂ => Function.update z j ζ)
            (0 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) z :=
          hasFDerivAt_const _ _
        have hadd := hconst.add
          (hRj.comp (f := fun w : Fin d → ℂ => w - z) z hsub)
        simpa [hupdate_eq] using hadd
      let dGθ : (Fin d → ℂ) →L[ℂ] ℂ :=
        fderiv ℂ (fun w : Fin d → ℂ => G (Function.update w j ζ)) z
      have hGA : HasFDerivAt (fun w : Fin d → ℂ => G (Function.update w j ζ))
          ((fderiv ℂ G (Function.update z j ζ)).comp Rj) z :=
        (hG (Function.update z j ζ)).hasFDerivAt.comp z hupdate
      have hGA' : HasFDerivAt (fun w : Fin d → ℂ => G (Function.update w j ζ)) dGθ z := by
        dsimp [dGθ]
        rw [hGA.fderiv]
        exact hGA
      have hu_norm : ‖u‖ = R := by
        change ‖circleMap c R θ - c‖ = R
        rw [circleMap_sub_center, norm_circleMap_zero]
        norm_num [R]
      have hu : u ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hu_norm
        norm_num [R] at hu_norm
      have hlin : HasDerivAt (fun t : ℂ => ζ - t) (-1) (z j) := by
        simpa using (hasDerivAt_const (𝕜 := ℂ) (x := z j) (c := ζ)).sub
          (hasDerivAt_id (𝕜 := ℂ) (z j))
      have hinv : HasDerivAt (fun t : ℂ => (ζ - t)⁻¹) ((u ^ 2)⁻¹) (z j) := by
        have h := (hasDerivAt_inv (𝕜 := ℂ) hu).comp (z j) hlin
        simpa [u] using h
      have hder_eq : 2 * u⁻¹ * (u ^ 2)⁻¹ = 2 * (u ^ 3)⁻¹ := by
        field_simp [hu]
      have hq : HasDerivAt (fun t : ℂ => ((ζ - t) ^ 2)⁻¹) (2 * (u ^ 3)⁻¹) (z j) := by
        have hsq := hinv.pow 2
        have hpow_fun : ((fun t : ℂ => (ζ - t)⁻¹) ^ 2) =
            (fun t : ℂ => ((ζ - t) ^ 2)⁻¹) := by
          funext t
          simp [inv_pow]
        rw [hpow_fun] at hsq
        simpa [u, hder_eq] using hsq
      have hqF : HasFDerivAt (fun t : ℂ => ((ζ - t) ^ 2)⁻¹)
          (ContinuousLinearMap.toSpanSingleton ℂ (2 * (u ^ 3)⁻¹)) (z j) :=
        hq.hasFDerivAt
      have hDen : HasFDerivAt (fun w : Fin d → ℂ => ((ζ - w j) ^ 2)⁻¹)
          ((2 * (u ^ 3)⁻¹) • proj_j) z := by
        have hcomp := hqF.comp z proj_j.hasFDerivAt
        have hden_eq :
            (ContinuousLinearMap.toSpanSingleton ℂ (2 * (u ^ 3)⁻¹)).comp proj_j =
              (2 * (u ^ 3)⁻¹) • proj_j := by
          ext v
          simp [ContinuousLinearMap.comp_apply, mul_comm]
        simpa [hden_eq] using hcomp
      have hprod : HasFDerivAt
          (fun w : Fin d → ℂ => ((ζ - w j) ^ 2)⁻¹ * G (Function.update w j ζ))
          (((u ^ 2)⁻¹) • dGθ +
            G (Function.update z j ζ) •
              ((2 * (u ^ 3)⁻¹) • proj_j)) z := by
        have hmul := hDen.mul hGA'
        simpa [u] using hmul
      have hscaled := hprod.const_smul (deriv (circleMap c R) θ)
      simpa [F, F', ζ, u, dGθ] using hscaled
    obtain ⟨L, hL0, hL⟩ :=
      complex_differentiable_lipschitz_on_compact_6b293b9d d (Metric.closedBall z R)
        (ProperSpace.isCompact_closedBall z R) G hG
    let B : ℝ := R * (5 * ‖G z‖ + (1 + 5 * R) * L)
    have hB0 : 0 ≤ B := by
      positivity
    have hcircle_norm : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
      intro θ
      rw [circleMap_sub_center, norm_circleMap_zero]
      norm_num [R]
    have hcircle_deriv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = R := by
      intro θ
      simp [deriv_circleMap, norm_circleMap_zero, R]
    have hcoord_le : ∀ w ∈ s, ‖w j - c‖ ≤ 1 / 2 := by
      intro w hw
      have hwz : ‖w - z‖ ≤ 1 / 2 := by
        simpa [s, Metric.mem_closedBall, dist_eq_norm] using hw
      have h := norm_le_pi_norm (w - z) j
      simpa [c] using le_trans h hwz
    have hmem_update : ∀ w ∈ s, ∀ θ : ℝ,
        Function.update w j (circleMap c R θ) ∈ Metric.closedBall z R := by
      intro w hw θ
      refine (dist_pi_le_iff (by norm_num [R] : (0 : ℝ) ≤ R)).mpr ?_
      intro k
      by_cases hk : k = j
      · subst k
        have hζ : dist (circleMap c R θ) (z j) = R := by
          rw [dist_eq_norm]
          change ‖circleMap c R θ - c‖ = R
          exact hcircle_norm θ
        have hupd : Function.update w j (circleMap c R θ) j = circleMap c R θ := by
          simp [Function.update]
        rw [hupd]
        exact le_of_eq hζ
      · have hupd : Function.update w j (circleMap c R θ) k = w k := by
          simp [Function.update, hk]
        have hwk : dist (w k) (z k) ≤ 1 / 2 := by
          have hwz : ‖w - z‖ ≤ 1 / 2 := by
            simpa [s, Metric.mem_closedBall, dist_eq_norm] using hw
          have hnorm : ‖w k - z k‖ ≤ 1 / 2 := by
            have h := norm_le_pi_norm (w - z) k
            simpa using le_trans h hwz
          simpa [dist_eq_norm] using hnorm
        rw [hupd]
        linarith [show (1 / 2 : ℝ) ≤ R by norm_num [R]]
    have hupd_dist : ∀ (w w' : Fin d → ℂ) (ζ : ℂ),
        dist (Function.update w j ζ) (Function.update w' j ζ) ≤ dist w w' := by
      intro w w' ζ
      refine (dist_pi_le_iff dist_nonneg).mpr ?_
      intro k
      by_cases hk : k = j
      · subst k
        simp [Function.update]
      · have hupd1 : Function.update w j ζ k = w k := by simp [Function.update, hk]
        have hupd2 : Function.update w' j ζ k = w' k := by simp [Function.update, hk]
        rw [hupd1, hupd2]
        have h := norm_le_pi_norm (w - w') k
        simpa [dist_eq_norm] using h
    have hu_bounds : ∀ w ∈ s, ∀ θ : ℝ,
        1 ≤ ‖circleMap c R θ - w j‖ ∧ ‖circleMap c R θ - w j‖ ≤ 5 / 2 := by
      intro w hw θ
      have hwj := hcoord_le w hw
      constructor
      · have h := norm_sub_norm_le (circleMap c R θ - c) (w j - c)
        have heq : (circleMap c R θ - c) - (w j - c) = circleMap c R θ - w j := by ring
        rw [heq] at h
        rw [hcircle_norm θ] at h
        linarith [show (1 : ℝ) ≤ R - 1 / 2 by norm_num [R]]
      · have h := norm_sub_le (circleMap c R θ - c) (w j - c)
        have heq : (circleMap c R θ - c) - (w j - c) = circleMap c R θ - w j := by ring
        rw [heq] at h
        rw [hcircle_norm θ] at h
        linarith [show R + 1 / 2 = 5 / 2 by norm_num [R]]
    have hD_bound : ∀ w ∈ s, ∀ θ : ℝ,
        ‖((circleMap c R θ - w j) ^ 2)⁻¹‖ ≤ 1 := by
      intro w hw θ
      have hx := (hu_bounds w hw θ).1
      have hx2 : 1 ≤ ‖(circleMap c R θ - w j) ^ 2‖ := by
        rw [norm_pow]
        nlinarith [hx, norm_nonneg (circleMap c R θ - w j)]
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx2
    have hD_diff : ∀ w ∈ s, ∀ w' ∈ s, ∀ θ : ℝ,
        ‖((circleMap c R θ - w j) ^ 2)⁻¹ - ((circleMap c R θ - w' j) ^ 2)⁻¹‖
          ≤ 5 * dist w w' := by
      intro w hw w' hw' θ
      let x : ℂ := circleMap c R θ - w j
      let y : ℂ := circleMap c R θ - w' j
      have hxlow : 1 ≤ ‖x‖ := by simpa [x] using (hu_bounds w hw θ).1
      have hylow : 1 ≤ ‖y‖ := by simpa [y] using (hu_bounds w' hw' θ).1
      have hxup : ‖x‖ ≤ 5 / 2 := by simpa [x] using (hu_bounds w hw θ).2
      have hyup : ‖y‖ ≤ 5 / 2 := by simpa [y] using (hu_bounds w' hw' θ).2
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxlow
        linarith
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hylow
        linarith
      have hident : (x ^ 2)⁻¹ - (y ^ 2)⁻¹ = (y - x) * (y + x) * (x ^ 2 * y ^ 2)⁻¹ := by
        field_simp [hx0, hy0]
        ring
      have hyx : ‖y - x‖ ≤ dist w w' := by
        have hyxeq : y - x = w j - w' j := by simp [x, y]
        rw [hyxeq]
        have h := norm_le_pi_norm (w - w') j
        simpa [dist_eq_norm] using h
      have hyplus : ‖y + x‖ ≤ 5 := by
        calc
          ‖y + x‖ ≤ ‖y‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 5 / 2 + 5 / 2 := add_le_add hyup hxup
          _ = 5 := by norm_num
      have hdeninv : ‖(x ^ 2 * y ^ 2)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_mul, norm_pow, norm_pow]
        have hx2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith [hxlow, norm_nonneg x]
        have hy2 : 1 ≤ ‖y‖ ^ 2 := by nlinarith [hylow, norm_nonneg y]
        exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hx2 hy2)
      have hmain : ‖(x ^ 2)⁻¹ - (y ^ 2)⁻¹‖ ≤ 5 * ‖y - x‖ := by
        calc
          ‖(x ^ 2)⁻¹ - (y ^ 2)⁻¹‖
              = ‖(y - x) * (y + x) * (x ^ 2 * y ^ 2)⁻¹‖ := by rw [hident]
          _ = ‖y - x‖ * ‖y + x‖ * ‖(x ^ 2 * y ^ 2)⁻¹‖ := by simp [norm_mul]
          _ ≤ ‖y - x‖ * 5 * 1 := by gcongr
          _ = 5 * ‖y - x‖ := by ring
      calc
        ‖((circleMap c R θ - w j) ^ 2)⁻¹ - ((circleMap c R θ - w' j) ^ 2)⁻¹‖
            = ‖(x ^ 2)⁻¹ - (y ^ 2)⁻¹‖ := by simp [x, y]
        _ ≤ 5 * ‖y - x‖ := hmain
        _ ≤ 5 * dist w w' := by gcongr
    have hG_update_lip : ∀ w ∈ s, ∀ w' ∈ s, ∀ θ : ℝ,
        ‖G (Function.update w j (circleMap c R θ)) -
            G (Function.update w' j (circleMap c R θ))‖ ≤ L * dist w w' := by
      intro w hw w' hw' θ
      have h1 := hL _ (hmem_update w hw θ) _ (hmem_update w' hw' θ)
      have h2 : ‖Function.update w j (circleMap c R θ) -
          Function.update w' j (circleMap c R θ)‖ ≤ dist w w' := by
        simpa [dist_eq_norm] using hupd_dist w w' (circleMap c R θ)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hL0)
    have hG_abs_bound : ∀ w ∈ s, ∀ θ : ℝ,
        ‖G (Function.update w j (circleMap c R θ))‖ ≤ ‖G z‖ + L * R := by
      intro w hw θ
      have hmem := hmem_update w hw θ
      have hzmem : z ∈ Metric.closedBall z R := by
        simp [Metric.mem_closedBall, R]
      have h1 := hL _ hmem z hzmem
      have hdist : ‖Function.update w j (circleMap c R θ) - z‖ ≤ R := by
        have hd : dist (Function.update w j (circleMap c R θ)) z ≤ R := by
          simpa [Metric.mem_closedBall] using hmem
        simpa [dist_eq_norm] using hd
      have h2 := mul_le_mul_of_nonneg_left hdist hL0
      have hGdiff : ‖G (Function.update w j (circleMap c R θ)) - G z‖ ≤ L * R :=
        le_trans h1 h2
      have htri : ‖G (Function.update w j (circleMap c R θ))‖ ≤
          ‖G z‖ + ‖G (Function.update w j (circleMap c R θ)) - G z‖ := by
        have h := norm_add_le (G z) (G (Function.update w j (circleMap c R θ)) - G z)
        have heq : G z + (G (Function.update w j (circleMap c R θ)) - G z) =
            G (Function.update w j (circleMap c R θ)) := by ring
        rw [heq] at h
        exact h
      linarith
    have hlip_all : ∀ θ : ℝ, LipschitzOnWith (Real.nnabs B) (fun w => F w θ) s := by
      intro θ
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro w hw w' hw'
      rw [dist_eq_norm]
      let D1 : ℂ := ((circleMap c R θ - w j) ^ 2)⁻¹
      let D2 : ℂ := ((circleMap c R θ - w' j) ^ 2)⁻¹
      let G1 : ℂ := G (Function.update w j (circleMap c R θ))
      let G2 : ℂ := G (Function.update w' j (circleMap c R θ))
      let hθ : ℂ := deriv (circleMap c R) θ
      let d : ℝ := dist w w'
      have hD1 : ‖D1‖ ≤ 1 := by simpa [D1] using hD_bound w hw θ
      have hDdiff : ‖D1 - D2‖ ≤ 5 * d := by
        simpa [D1, D2, d] using hD_diff w hw w' hw' θ
      have hGlip : ‖G1 - G2‖ ≤ L * d := by
        simpa [G1, G2, d] using hG_update_lip w hw w' hw' θ
      have hG2 : ‖G2‖ ≤ ‖G z‖ + L * R := by simpa [G2] using hG_abs_bound w' hw' θ
      have hprod_bound : ‖D1 * G1 - D2 * G2‖ ≤
          (5 * ‖G z‖ + (1 + 5 * R) * L) * d := by
        have hdecomp : D1 * G1 - D2 * G2 = D1 * (G1 - G2) + (D1 - D2) * G2 := by ring
        calc
          ‖D1 * G1 - D2 * G2‖ = ‖D1 * (G1 - G2) + (D1 - D2) * G2‖ := by rw [hdecomp]
          _ ≤ ‖D1 * (G1 - G2)‖ + ‖(D1 - D2) * G2‖ := norm_add_le _ _
          _ = ‖D1‖ * ‖G1 - G2‖ + ‖D1 - D2‖ * ‖G2‖ := by simp
          _ ≤ 1 * (L * d) + (5 * d) * (‖G z‖ + L * R) := by gcongr
          _ = (5 * ‖G z‖ + (1 + 5 * R) * L) * d := by ring
      have hFdiff : ‖F w θ - F w' θ‖ ≤
          R * ((5 * ‖G z‖ + (1 + 5 * R) * L) * d) := by
        have hdecomp : F w θ - F w' θ = hθ • (D1 * G1 - D2 * G2) := by
          simp only [F, hθ, D1, D2, G1, G2]
          exact (smul_sub _ _ _).symm
        calc
          ‖F w θ - F w' θ‖ = ‖hθ • (D1 * G1 - D2 * G2)‖ := by rw [hdecomp]
          _ = ‖hθ‖ * ‖D1 * G1 - D2 * G2‖ := norm_smul _ _
          _ ≤ R * ((5 * ‖G z‖ + (1 + 5 * R) * L) * d) := by
            rw [hcircle_deriv θ]
            exact mul_le_mul_of_nonneg_left hprod_bound (by norm_num [R])
      have hcoerce : (Real.nnabs B : ℝ) = B := by
        simp [Real.nnabs, abs_of_nonneg hB0]
      rw [hcoerce]
      change ‖F w θ - F w' θ‖ ≤ B * d
      calc
        ‖F w θ - F w' θ‖ ≤ R * ((5 * ‖G z‖ + (1 + 5 * R) * L) * d) := hFdiff
        _ = B * d := by simp [B, mul_assoc]
    have hupd_cont : ∀ w : Fin d → ℂ,
        Continuous (fun θ : ℝ => Function.update w j (circleMap c R θ)) := by
      intro w
      refine continuous_pi ?_
      intro k
      by_cases hk : k = j
      · subst k
        simpa [Function.update] using (continuous_circleMap c R)
      · have hconst : (fun θ : ℝ => Function.update w j (circleMap c R θ) k) =
            fun _ => w k := by
          funext θ
          simp [Function.update, hk]
        rw [hconst]
        exact continuous_const
    have hderiv_meas : Measurable (fun θ : ℝ => deriv (circleMap c R) θ) := by
      have hcont : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
        have heq : (fun θ : ℝ => deriv (circleMap c R) θ) =
            fun θ => circleMap 0 R θ * Complex.I := by
          funext θ
          rw [deriv_circleMap]
        rw [heq]
        exact (continuous_circleMap 0 R).mul continuous_const
      exact hcont.measurable
    have hF_meas : ∀ w : Fin d → ℂ, Measurable (fun θ : ℝ => F w θ) := by
      intro w
      have hcircle_meas : Measurable (fun θ : ℝ => circleMap c R θ) :=
        (continuous_circleMap c R).measurable
      have hslope : Measurable (fun θ : ℝ => circleMap c R θ - w j) :=
        hcircle_meas.sub measurable_const
      have hsq : Measurable (fun θ : ℝ => (circleMap c R θ - w j) ^ 2) := by
        simpa [pow_two] using hslope.mul hslope
      have hden : Measurable (fun θ : ℝ => ((circleMap c R θ - w j) ^ 2)⁻¹) :=
        hsq.inv
      have hGpart : Measurable (fun θ : ℝ =>
          G (Function.update w j (circleMap c R θ))) :=
        (hG.continuous.comp (hupd_cont w)).measurable
      have hinner : Measurable (fun θ : ℝ =>
          ((circleMap c R θ - w j) ^ 2)⁻¹ • G (Function.update w j (circleMap c R θ))) :=
        hden.smul hGpart
      simpa [F] using hderiv_meas.smul hinner
    have hfamily_cont : Continuous
        (Function.uncurry (fun (θ : ℝ) (w : Fin d → ℂ) =>
          G (Function.update w j (circleMap c R θ)))) := by
      have hupdate_prod : Continuous
          (fun p : ℝ × (Fin d → ℂ) =>
            Function.update p.2 j (circleMap c R p.1)) := by
        refine continuous_pi ?_
        intro k
        by_cases hk : k = j
        · subst k
          have hcomp : (fun p : ℝ × (Fin d → ℂ) =>
              Function.update p.2 j (circleMap c R p.1) j) =
              fun p => circleMap c R p.1 := by
            funext p
            simp [Function.update]
          rw [hcomp]
          exact (continuous_circleMap c R).comp continuous_fst
        · have hcomp : (fun p : ℝ × (Fin d → ℂ) =>
              Function.update p.2 j (circleMap c R p.1) k) =
              fun p => p.2 k := by
            funext p
            simp [Function.update, hk]
          rw [hcomp]
          exact (continuous_apply k).comp continuous_snd
      simpa [Function.uncurry] using hG.continuous.comp hupdate_prod
    have hdG_meas : Measurable (fun θ : ℝ =>
        fderiv ℂ (fun w : Fin d → ℂ =>
          G (Function.update w j (circleMap c R θ))) z) := by
      have hparam := measurable_fderiv_with_param (𝕜 := ℂ)
        (E := Fin d → ℂ) (F := ℂ) (α := ℝ)
        (f := fun (θ : ℝ) (w : Fin d → ℂ) =>
          G (Function.update w j (circleMap c R θ))) hfamily_cont
      have hpair : Measurable (fun θ : ℝ => (θ, z)) :=
        measurable_id.prod measurable_const
      exact hparam.comp hpair
    have hF'_meas : Measurable F' := by
      have hcircle_meas : Measurable (fun θ : ℝ => circleMap c R θ) :=
        (continuous_circleMap c R).measurable
      have hu_meas : Measurable (fun θ : ℝ => circleMap c R θ - z j) :=
        hcircle_meas.sub measurable_const
      have hsq_meas : Measurable (fun θ : ℝ => (circleMap c R θ - z j) ^ 2) := by
        simpa [pow_two] using hu_meas.mul hu_meas
      have hD_meas : Measurable (fun θ : ℝ =>
          ((circleMap c R θ - z j) ^ 2)⁻¹) :=
        hsq_meas.inv
      have hcube_meas : Measurable (fun θ : ℝ => (circleMap c R θ - z j) ^ 3) := by
        simpa [pow_succ, pow_two] using hsq_meas.mul hu_meas
      have hdD_meas : Measurable (fun θ : ℝ =>
          2 * ((circleMap c R θ - z j) ^ 3)⁻¹) :=
        measurable_const.mul hcube_meas.inv
      have hGz_meas : Measurable (fun θ : ℝ =>
          G (Function.update z j (circleMap c R θ))) :=
        (hG.continuous.comp (hupd_cont z)).measurable
      have hsum : Measurable (fun θ : ℝ =>
          (((circleMap c R θ - z j) ^ 2)⁻¹ • (fderiv ℂ
              (fun w : Fin d → ℂ => G (Function.update w j (circleMap c R θ))) z) +
            G (Function.update z j (circleMap c R θ)) •
              ((2 * ((circleMap c R θ - z j) ^ 3)⁻¹) • proj_j))) := by
        have h1 : Measurable (fun θ : ℝ =>
            ((circleMap c R θ - z j) ^ 2)⁻¹ • (fderiv ℂ
              (fun w : Fin d → ℂ => G (Function.update w j (circleMap c R θ))) z)) :=
          hD_meas.smul hdG_meas
        have h2 : Measurable (fun θ : ℝ =>
            G (Function.update z j (circleMap c R θ)) •
              ((2 * ((circleMap c R θ - z j) ^ 3)⁻¹) • proj_j)) :=
          hGz_meas.smul (hdD_meas.smul measurable_const)
        exact h1.add h2
      simpa [F'] using hderiv_meas.smul hsum
    have hFz_int : Integrable (F z) μ := by
      let C : ℝ := R * (‖G z‖ + L * R)
      refine MeasureTheory.Integrable.of_bound (hF_meas z).aestronglyMeasurable C ?_
      refine Filter.Eventually.of_forall ?_
      intro θ
      have hzs : z ∈ s := by
        simp [s, Metric.mem_closedBall]
      have hD := hD_bound z hzs θ
      have hGz := hG_abs_bound z hzs θ
      have hh := hcircle_deriv θ
      let inner : ℂ := ((circleMap c R θ - z j) ^ 2)⁻¹ •
        G (Function.update z j (circleMap c R θ))
      have hinner_norm : ‖inner‖ ≤ ‖G z‖ + L * R := by
        calc
          ‖inner‖ = ‖((circleMap c R θ - z j) ^ 2)⁻¹‖ *
              ‖G (Function.update z j (circleMap c R θ))‖ := by
            simp [inner, norm_smul]
          _ ≤ 1 * (‖G z‖ + L * R) := by gcongr
          _ = ‖G z‖ + L * R := by ring
      have hnorm : ‖F z θ‖ = ‖deriv (circleMap c R) θ‖ * ‖inner‖ := by
        simp [F, inner, norm_smul]
      rw [hnorm, hh]
      calc
        R * ‖inner‖ ≤ R * (‖G z‖ + L * R) := by gcongr
        _ = C := by simp [C]
    have hs_nhds : s ∈ nhds z :=
      Metric.closedBall_mem_nhds z (by norm_num)
    have hbound_int : Integrable (fun _ : ℝ => B) μ := integrable_const B
    have hres := hasFDerivAt_integral_of_dominated_loc_of_lip
      (μ := μ) (𝕜 := ℂ) (E := ℂ) (H := Fin d → ℂ)
      (F := F) (x₀ := z) (bound := fun _ : ℝ => B) (s := s) (F' := F')
      hs_nhds
      (Filter.Eventually.of_forall fun w => (hF_meas w).aestronglyMeasurable)
      hFz_int
      hF'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => hlip_all θ)
      hbound_int
      (Filter.Eventually.of_forall fun θ => hderiv_all θ)
    exact hres.2.differentiableAt
  have hJ : DifferentiableAt ℂ
      (fun w : Fin d → ℂ => (2 * ↑Real.pi * Complex.I)⁻¹ • I w) z := by
    simpa using hI.const_smul ((2 * ↑Real.pi * Complex.I)⁻¹)
  exact hJ.congr_of_eventuallyEq heq_event
  /- @proof-region region.target-node.session.502b79eae0735ea2 end -/

end Statlib.Imported

