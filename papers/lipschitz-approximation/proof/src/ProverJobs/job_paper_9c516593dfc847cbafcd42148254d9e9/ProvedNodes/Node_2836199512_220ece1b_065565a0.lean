import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2836199512_220ece1b : ∀ (t C : ℝ) (phi phiDeriv phiSecondDeriv : ℝ → ℝ)
    (ht : 0 ≤ t)
    (hderiv1 : ∀ σ ∈ Set.Ioo (-t) t, HasDerivAt phi (phiDeriv σ) σ)
    (hderiv2 : ∀ σ ∈ Set.Ioo (-t) t, HasDerivAt phiDeriv (phiSecondDeriv σ) σ)
    (hbound : ∀ σ ∈ Set.Ioo (-t) t, |phiSecondDeriv σ| ≤ C)
    (hcont : ContinuousOn phi (Set.Icc (-t) t)),
    |(phi t + phi (-t)) / 2 - phi 0| ≤ (t ^ 2 / 2) * C := by
  /- @proof-region region.target-node.session.2062b9561e72d924 begin -/
  intro t C phi phiDeriv phiSecondDeriv ht hderiv1 hderiv2 hbound hcont
  rcases eq_or_lt_of_le ht with h0 | hpos
  · obtain rfl : t = 0 := h0.symm
    simp
  · have stepA : ∀ σ ∈ Set.Ioo (0 : ℝ) t, |phiDeriv σ - phiDeriv (-σ)| ≤ 2 * σ * C := by
      intro σ hσ
      have hσt : σ < t := hσ.2
      have hsub : Set.Icc (-σ) σ ⊆ Set.Ioo (-t) t := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        exact ⟨by linarith, by linarith⟩
      have hderiv : ∀ x ∈ Set.Icc (-σ) σ, HasDerivWithinAt phiDeriv (phiSecondDeriv x) (Set.Icc (-σ) σ) x := by
        intro x hx
        exact (hderiv2 x (hsub hx)).hasDerivWithinAt
      have hbound' : ∀ x ∈ Set.Ico (-σ) σ, ‖phiSecondDeriv x‖ ≤ C := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        have hx' : x ∈ Set.Ioo (-t) t := ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]
        exact hbound x hx'
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound'
      have hσmem : σ ∈ Set.Icc (-σ) σ := ⟨by linarith [hσ.1], le_refl σ⟩
      have hres := hmvt σ hσmem
      rw [Real.norm_eq_abs] at hres
      calc |phiDeriv σ - phiDeriv (-σ)| ≤ C * (σ - -σ) := hres
        _ = 2 * σ * C := by ring
    have hρ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => phi s + phi (-s) - 2 * phi 0) (phiDeriv x - phiDeriv (-x)) x := by
      intro x hx
      have hx1 : x ∈ Set.Ioo (-t) t := ⟨by linarith [hx.1], hx.2⟩
      have hxn : -x ∈ Set.Ioo (-t) t := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 : HasDerivAt phi (phiDeriv x) x := hderiv1 x hx1
      have h2 : HasDerivAt (fun s : ℝ => phi (-s)) (-(phiDeriv (-x))) x := by
        have hcomp := HasDerivAt.comp x (hderiv1 (-x) hxn) (hasDerivAt_neg x)
        simpa using hcomp
      have h3 : HasDerivAt (fun s : ℝ => phi s + phi (-s)) (phiDeriv x + -(phiDeriv (-x))) x := h1.add h2
      have hc := h3.sub (hasDerivAt_const x (2 * phi 0))
      rw [sub_zero] at hc
      exact hc
    have hcontIcc : ContinuousOn phi (Set.Icc (0 : ℝ) t) :=
      hcont.mono (Set.Icc_subset_Icc (by linarith) (le_refl t))
    have hcontNeg : ContinuousOn (fun s : ℝ => phi (-s)) (Set.Icc (0 : ℝ) t) := by
      refine hcont.comp continuous_neg.continuousOn ?_
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨by linarith, by linarith⟩
    have hcontRho : ContinuousOn (fun s : ℝ => phi s + phi (-s) - 2 * phi 0) (Set.Icc (0 : ℝ) t) :=
      (hcontIcc.add hcontNeg).sub continuous_const.continuousOn
    have hcontSq : ContinuousOn (fun s : ℝ => C * s ^ 2) (Set.Icc (0 : ℝ) t) :=
      (continuous_const.mul (continuous_pow 2)).continuousOn
    have hderivG : ∀ x ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2)
          (phiDeriv x - phiDeriv (-x) + C * (2 * x)) x := by
      intro x hx
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hcsq : HasDerivAt (fun s : ℝ => C * s ^ 2) (C * (2 * x)) x := by
        have h := (hasDerivAt_const x C).mul hsq
        simpa using h
      exact (hρ_deriv x hx).add hcsq
    have hderivF : ∀ x ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2)
          (-(phiDeriv x - phiDeriv (-x)) + C * (2 * x)) x := by
      intro x hx
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hcsq : HasDerivAt (fun s : ℝ => C * s ^ 2) (C * (2 * x)) x := by
        have h := (hasDerivAt_const x C).mul hsq

        simpa using h
      exact (hρ_deriv x hx).neg.add hcsq
    have hG_bound : 0 ≤ phi t + phi (-t) - 2 * phi 0 + C * t ^ 2 := by
      have hdiffG : DifferentiableOn ℝ (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2) (Set.Ioo (0 : ℝ) t) := by
        intro x hx
        exact ((hderivG x hx).differentiableAt).differentiableWithinAt
      have hinnerG : ∀ x ∈ interior (Set.Icc (0 : ℝ) t), 0 ≤ deriv (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hd : deriv (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2) x = phiDeriv x - phiDeriv (-x) + C * (2 * x) := (hderivG x hx).deriv
        rw [hd]
        have hb := abs_le.mp (stepA x hx)
        nlinarith [hb.1, hb.2]
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t) (hcontRho.add hcontSq) (by rw [interior_Icc]; exact hdiffG) hinnerG
      have hres := hmono (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) t from ⟨le_refl 0, ht⟩) (show t ∈ Set.Icc (0 : ℝ) t from ⟨ht, le_refl t⟩) ht
      have hL : (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2) (0 : ℝ) = 0 := by
        show phi 0 + phi (-0) - 2 * phi 0 + C * 0 ^ 2 = 0
        rw [neg_zero]; ring
      have hR : (fun s : ℝ => phi s + phi (-s) - 2 * phi 0 + C * s ^ 2) t = phi t + phi (-t) - 2 * phi 0 + C * t ^ 2 := rfl
      rw [hL, hR] at hres
      exact hres
    have hF_bound : 0 ≤ -(phi t + phi (-t) - 2 * phi 0) + C * t ^ 2 := by
      have hdiffF : DifferentiableOn ℝ (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2) (Set.Ioo (0 : ℝ) t) := by
        intro x hx
        exact ((hderivF x hx).differentiableAt).differentiableWithinAt
      have hinnerF : ∀ x ∈ interior (Set.Icc (0 : ℝ) t), 0 ≤ deriv (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hd : deriv (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2) x = -(phiDeriv x - phiDeriv (-x)) + C * (2 * x) := (hderivF x hx).deriv
        rw [hd]
        have hb := abs_le.mp (stepA x hx)
        nlinarith [hb.1, hb.2]
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t) (hcontRho.neg.add hcontSq) (by rw [interior_Icc]; exact hdiffF) hinnerF
      have hres := hmono (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) t from ⟨le_refl 0, ht⟩) (show t ∈ Set.Icc (0 : ℝ) t from ⟨ht, le_refl t⟩) ht
      have hL : (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2) (0 : ℝ) = 0 := by
        show -(phi 0 + phi (-0) - 2 * phi 0) + C * 0 ^ 2 = 0
        rw [neg_zero]; ring
      have hR : (fun s : ℝ => -(phi s + phi (-s) - 2 * phi 0) + C * s ^ 2) t = -(phi t + phi (-t) - 2 * phi 0) + C * t ^ 2 := rfl
      rw [hL, hR] at hres
      exact hres
    have hD : |phi t + phi (-t) - 2 * phi 0| ≤ C * t ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [hG_bound, hF_bound]
    have hgoal : |(phi t + phi (-t)) / 2 - phi 0| = |phi t + phi (-t) - 2 * phi 0| / 2 := by
      have h1 : (phi t + phi (-t)) / 2 - phi 0 = (phi t + phi (-t) - 2 * phi 0) / 2 := by ring
      rw [h1, abs_div]
      norm_num
    calc |(phi t + phi (-t)) / 2 - phi 0| = |phi t + phi (-t) - 2 * phi 0| / 2 := hgoal
      _ ≤ (C * t ^ 2) / 2 := by linarith [hD]
      _ = (t ^ 2 / 2) * C := by ring
  /- @proof-region region.target-node.session.2062b9561e72d924 end -/

end Statlib.Imported

