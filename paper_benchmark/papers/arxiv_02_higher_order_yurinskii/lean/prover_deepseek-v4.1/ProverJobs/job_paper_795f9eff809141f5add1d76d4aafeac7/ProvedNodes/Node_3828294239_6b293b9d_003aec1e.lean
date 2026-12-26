import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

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
theorem complex_differentiable_lipschitz_on_compact_6b293b9d : ∀ (d : ℕ) (K : Set (Fin d → ℂ)) (hK : IsCompact K)
    (G : (Fin d → ℂ) → ℂ)
    (hG : Differentiable ℂ G),
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
  /- @proof-region region.target-node.session.9084e89bce332802 begin -/
  intro d K hK G hG
  classical
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ i, ‖x i‖ ≤ B := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max r 0, le_max_right _ _, ?_⟩
    intro x hx i
    have hxr : ‖x‖ ≤ r := by
      have hx' := hr hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hx'
    exact le_trans (norm_le_pi_norm x i) (le_trans hxr (le_max_left _ _))
  obtain ⟨B, hB0, hBK⟩ := hB
  let inner : Set (Fin d → ℂ) := {z | ∀ i, ‖z i‖ ≤ B}
  have hKinner : K ⊆ inner := by
    intro x hx i
    exact hBK x hx i
  have hinner_convex : Convex ℝ inner := by
    intro x hx y hy a b ha hb hab i
    have hxi : ‖x i‖ ≤ B := hx i
    have hyi : ‖y i‖ ≤ B := hy i
    calc
      ‖(a • x + b • y) i‖ = ‖a • x i + b • y i‖ := rfl
      _ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
      _ = a * ‖x i‖ + b * ‖y i‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hxi ha)
          (mul_le_mul_of_nonneg_left hyi hb)
      _ = B := by rw [← add_mul, hab, one_mul]
  let outer : Set (Fin d → ℂ) := {z | ∀ i, ‖z i‖ ≤ B + 1}
  have houter_compact : IsCompact outer := by
    have hpi : IsCompact
        (Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : ℂ) (B + 1))) :=
      isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) (B + 1))
    have hset : Set.univ.pi (fun _ : Fin d => Metric.closedBall (0 : ℂ) (B + 1)) = outer := by
      ext z
      simp [outer, Metric.mem_closedBall, dist_zero_right]
    rw [← hset]
    exact hpi
  have hG_cont : Continuous G :=
    hG.continuous
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ outer, ‖G z‖ ≤ C := by
    have hcomp : IsCompact ((fun z : Fin d → ℂ => ‖G z‖) '' outer) :=
      houter_compact.image (continuous_norm.comp hG_cont)
    obtain ⟨R, hR⟩ := hcomp.bddAbove
    refine ⟨max R 0, le_max_right _ _, ?_⟩
    intro z hz
    exact le_trans (hR ⟨z, hz, rfl⟩) (le_max_left _ _)
  obtain ⟨C, hC0, hCbound⟩ := hC
  have hcoord : ∀ z ∈ inner, ∀ i : Fin d,
      ‖(fderiv ℂ G z) (Pi.single i 1)‖ ≤ 2 * C := by
    intro z hz i
    let F : ℂ → ℂ := fun w => G (Function.update z i w)
    have hFdiff : Differentiable ℂ F := by
      intro w
      have hG_at : HasFDerivAt G (fderiv ℂ G (Function.update z i w))
          (Function.update z i w) :=
        (hG.differentiableAt (x := Function.update z i w)).hasFDerivAt
      have hcurve : HasDerivAt (Function.update z i) (Pi.single i 1) w :=
        hasDerivAt_update z i w
      exact (hG_at.comp_hasDerivAt w hcurve).differentiableAt
    have hz_outer : z ∈ outer := by
      intro j
      exact le_trans (hz j) (by linarith)
    have hFmaps : Set.MapsTo F (Metric.ball (z i) 1)
        (Metric.closedBall (F (z i)) (2 * C)) := by
      intro w hw
      rw [Metric.mem_closedBall]
      have hwz : ‖w - z i‖ < 1 := by
        have hw' := hw
        simpa [Metric.mem_ball, dist_eq_norm] using hw'
      have hupdate_outer : Function.update z i w ∈ outer := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hupd : Function.update z j w j = w := by simp
          rw [hupd]
          calc
            ‖w‖ = ‖(w - z j) + z j‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - z j‖ + ‖z j‖ := norm_add_le _ _
            _ ≤ 1 + B := add_le_add (le_of_lt hwz) (hz j)
            _ = B + 1 := by ring
        · have hupd : Function.update z i w j = z j := by
            simp [Function.update, hji]
          rw [hupd]
          exact le_trans (hz j) (by linarith)
      have hCw : ‖G (Function.update z i w)‖ ≤ C :=
        hCbound _ hupdate_outer
      have hCz : ‖G z‖ ≤ C := hCbound z hz_outer
      have hdist : dist (F w) (F (z i)) ≤ 2 * C := by
        rw [dist_eq_norm]
        have hFz : F (z i) = G z := by simp [F]
        rw [hFz]
        calc
          ‖G (Function.update z i w) - G z‖ ≤
              ‖G (Function.update z i w)‖ + ‖G z‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add hCw hCz
          _ = 2 * C := by ring
      exact hdist
    have hcurve0 : HasDerivAt (Function.update z i) (Pi.single i 1) (z i) :=
      hasDerivAt_update z i (z i)
    have hGz0 : HasFDerivAt G (fderiv ℂ G z) (Function.update z i (z i)) := by
      simpa using (hG.differentiableAt (x := z)).hasFDerivAt
    have hFderiv : HasDerivAt F ((fderiv ℂ G z) (Pi.single i 1)) (z i) :=
      hGz0.comp_hasDerivAt (z i) hcurve0
    have hderiv_eq : deriv F (z i) = (fderiv ℂ G z) (Pi.single i 1) :=
      hFderiv.deriv
    have hcauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
      (f := F) (c := z i) (R₁ := 1) (R₂ := 2 * C)
      hFdiff.differentiableOn hFmaps zero_lt_one
    rw [hderiv_eq] at hcauchy
    simpa using hcauchy
  have hfderiv_bound : ∀ z ∈ inner,
      ‖fderiv ℂ G z‖ ≤ (d : ℝ) * (2 * C) := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℂ G z) ?_ ?_
    · exact mul_nonneg (Nat.cast_nonneg d) (by linarith)
    · intro v
      have hv : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : Fin d → ℂ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hC2 : 0 ≤ 2 * C := by linarith
      calc
        ‖(fderiv ℂ G z) v‖ =
            ‖∑ i : Fin d, v i • (fderiv ℂ G z) (Pi.single i (1 : ℂ))‖ := by
          nth_rewrite 1 [hv]
          simp only [map_sum, map_smul]
        _ ≤ ∑ i : Fin d,
            ‖v i • (fderiv ℂ G z) (Pi.single i (1 : ℂ))‖ :=
          norm_sum_le Finset.univ _
        _ = ∑ i : Fin d,
            ‖v i‖ * ‖(fderiv ℂ G z) (Pi.single i (1 : ℂ))‖ := by
          simp only [norm_smul]
        _ ≤ ∑ _i : Fin d, ‖v‖ * (2 * C) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (norm_le_pi_norm v i) (hcoord z hz i)
            (norm_nonneg _) (norm_nonneg _)
        _ = (d : ℝ) * (2 * C) * ‖v‖ := by
          rw [Fin.sum_const]
          simp only [nsmul_eq_mul]
          ring
  refine ⟨(d : ℝ) * (2 * C), mul_nonneg (Nat.cast_nonneg d) (by positivity), ?_⟩
  intro x hx y hy
  have h := hinner_convex.norm_image_sub_le_of_norm_fderiv_le
    (s := inner) (f := G) (C := (d : ℝ) * (2 * C))
    (fun z _ => hG.differentiableAt) hfderiv_bound (hKinner hx) (hKinner hy)
  simpa [norm_sub_rev] using h
  /- @proof-region region.target-node.session.9084e89bce332802 end -/

end Statlib.Imported

