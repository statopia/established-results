import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem radial_cutoff_derivative_bound_1efc3269 : ∀ (d n : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 0 < R →
        ∃ χ : (Fin n → (Fin d → ℝ)) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
          (∀ x : Fin n → (Fin d → ℝ), (0 : ℝ) ≤ χ x ∧ χ x ≤ 1) ∧
          (∀ x : Fin n → (Fin d → ℝ), ‖x‖ ≤ R → χ x = 1) ∧
          (∀ x : Fin n → (Fin d → ℝ), 2 * R < ‖x‖ → χ x = 0) ∧
          HasCompactSupport χ ∧
          (∀ (x : Fin n → (Fin d → ℝ)) (i : Fin n) (a : Fin d),
            |fderiv ℝ (fun y : Fin d → ℝ => χ (Function.update x i y)) (x i)
              (Pi.single a (1 : ℝ))| ≤ C / R) := by
  /- @proof-region region.target-node.session.f9873400c7118617 begin -/
  intro d n
  let X := Fin n → (Fin d → ℝ)
  haveI : HasContDiffBump X := inferInstance
  let b : ContDiffBumpBase X := someContDiffBumpBase X
  let ρ : X → ℝ := fun x => b.toFun 2 x
  have hρ_mem : ∀ x : X, ρ x ∈ Set.Icc (0 : ℝ) 1 := fun x => b.mem_Icc 2 x
  have hρ_one : ∀ x : X, ‖x‖ ≤ 1 → ρ x = 1 := fun x hx => b.eq_one 2 (by norm_num) x hx
  have hρ_supp : Function.support ρ = Metric.ball (0 : X) 2 := b.support 2 (by norm_num)
  have hρ_zero : ∀ x : X, 2 < ‖x‖ → ρ x = 0 := by
    intro x hx
    have hxnot : x ∉ Metric.ball (0 : X) 2 := by
      simp only [Metric.mem_ball, Set.mem_setOf_eq, not_lt]
      rw [show dist x (0 : X) = ‖x‖ by simp]
      exact le_of_lt hx
    have hxnot' : x ∉ Function.support ρ := by simpa [hρ_supp] using hxnot
    exact by_contra (fun h => hxnot' (by simpa [Function.mem_support] using h))
  have hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hset : (Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set X)) ∈ nhds ((2 : ℝ), x) := by
      exact (isOpen_Ioi.prod isOpen_univ).mem_nhds (by simp)
    have hcurry : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry b.toFun) ((2 : ℝ), x) :=
      b.smooth.contDiffAt hset
    have hpair : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : X => ((2 : ℝ), y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : X => b.toFun 2 y) x :=
      hcurry.comp x hpair
    simpa [ρ] using hcomp
  have hρ_deriv_cont : Continuous (fun z : X => fderiv ℝ ρ z) :=
    hρ_smooth.continuous_fderiv (by simp)
  have hcompact : IsCompact (Metric.closedBall (0 : X) 2) := isCompact_closedBall (0 : X) 2
  rcases hcompact.exists_bound_of_continuousOn hρ_deriv_cont.continuousOn with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hρ_deriv_bound : ∀ z : X, ‖fderiv ℝ ρ z‖ ≤ C := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : X) 2
    · exact (hC₀ z hz).trans (le_max_left _ _)
    · have hz_norm : 2 < ‖z‖ := by
        have hz' : ¬ dist z (0 : X) ≤ 2 := by simpa [Metric.mem_closedBall] using hz
        have hdist : dist z (0 : X) = ‖z‖ := by simp
        linarith
      have hopen : IsOpen {z : X | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : ρ =ᶠ[nhds z] (fun _ : X => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hz_norm] with y hy using hρ_zero y hy
      have hfd0 : HasFDerivAt ρ (0 : X →L[ℝ] ℝ) z :=
        hasFDerivAt_zero_of_eventually_const (f := ρ) (x := z) 0 hev
      have hzero : fderiv ℝ ρ z = 0 := hfd0.fderiv
      rw [hzero]
      simpa using hC_nonneg
  refine ⟨C, hC_nonneg, ?_⟩
  intro R hR
  let χ : X → ℝ := fun x => ρ (R⁻¹ • x)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hscale_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : X => R⁻¹ • x) :=
      contDiff_const_smul R⁻¹
    simpa [χ] using hρ_smooth.comp hscale_smooth
  · intro x
    have hmem := hρ_mem (R⁻¹ • x)
    simpa [χ, hmem.1, hmem.2]
  · intro x hx
    have hscaled : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc
        R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hρscaled : ρ (R⁻¹ • x) = 1 := hρ_one (R⁻¹ • x) hscaled
    simpa [χ, hρscaled]
  · intro x hx
    have hscaled : 2 < ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      have hcalc : R⁻¹ * (2 * R) < R⁻¹ * ‖x‖ :=
        mul_lt_mul_of_pos_left hx (inv_pos.mpr hR)
      calc
        (2 : ℝ) = R⁻¹ * (2 * R) := by field_simp [hR.ne']
        _ < R⁻¹ * ‖x‖ := hcalc
    have hρscaled : ρ (R⁻¹ • x) = 0 := hρ_zero (R⁻¹ • x) hscaled
    simpa [χ, hρscaled]
  · have hsupp_sub : Function.support χ ⊆ Metric.closedBall (0 : X) (2 * R) := by
      intro x hx
      have hxρ : ρ (R⁻¹ • x) ≠ 0 := by simpa [χ] using hx
      have hball : (R⁻¹ • x) ∈ Metric.ball (0 : X) 2 := by
        have : (R⁻¹ • x) ∈ Function.support ρ := hxρ
        simpa [hρ_supp] using this
      have hnorm_scaled : ‖R⁻¹ • x‖ < 2 := by
        have hlt : dist (R⁻¹ • x) (0 : X) < 2 := Metric.mem_ball.mp hball
        rwa [show dist (R⁻¹ • x) (0 : X) = ‖R⁻¹ • x‖ by simp] at hlt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hnorm_scaled
      have hxnorm_lt : ‖x‖ < 2 * R := by
        have hmul := mul_lt_mul_of_pos_right hnorm_scaled hR
        have hleft : (R⁻¹ * ‖x‖) * R = ‖x‖ := by field_simp [hR.ne']
        rwa [hleft] at hmul
      rw [Metric.mem_closedBall]
      rw [show dist x (0 : X) = ‖x‖ by simp]
      exact le_of_lt hxnorm_lt
    have hclosure_sub : closure (Function.support χ) ⊆ Metric.closedBall (0 : X) (2 * R) :=
      closure_minimal hsupp_sub Metric.isClosed_closedBall
    exact (isCompact_closedBall (0 : X) (2 * R)).of_isClosed_subset isClosed_closure hclosure_sub
  · have hχ_deriv_at : ∀ x : X,
        HasFDerivAt χ
          ((fderiv ℝ ρ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ X)) x := by
      intro x
      have hscale : HasFDerivAt (fun y : X => R⁻¹ • y)
          (R⁻¹ • ContinuousLinearMap.id ℝ X) x := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul (R⁻¹)
      have hρ_at : HasFDerivAt ρ (fderiv ℝ ρ (R⁻¹ • x)) (R⁻¹ • x) :=
        ((hρ_smooth.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt
      simpa [χ] using hρ_at.comp x hscale
    intro x i a
    let f : (j : Fin n) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
      Pi.single i (ContinuousLinearMap.id ℝ (Fin d → ℝ))
    let L : (Fin d → ℝ) →L[ℝ] X := ContinuousLinearMap.pi f
    have hslice : HasFDerivAt (Function.update x i) L (x i) := by
      simpa [L, f] using hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
    have hχ_x' : HasFDerivAt χ
        ((fderiv ℝ ρ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ X))
        (Function.update x i (x i)) := by
      simpa using hχ_deriv_at x
    have hcomp := hχ_x'.comp (x i) hslice
    have hsingle_le : ‖(Pi.single a (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro b'
      by_cases hba : b' = a
      · subst b'
        simp [Function.update_apply]
      · simp [Function.update_apply, hba]
    let w : X := Function.update (0 : X) i (Pi.single a (1 : ℝ))
    have hw_apply : ∀ j : Fin n, w j = if j = i then Pi.single a (1 : ℝ) else 0 := by
      intro j
      dsimp [w]
      rw [Function.update_apply]
      split_ifs <;> rfl
    have hLbasis : L (Pi.single a (1 : ℝ)) = w := by
      funext j
      have hLap : L (Pi.single a (1 : ℝ)) j = f j (Pi.single a (1 : ℝ)) :=
        ContinuousLinearMap.pi_apply (R := ℝ) (f := f) (c := Pi.single a (1 : ℝ)) j
      rw [hLap]
      by_cases hji : j = i
      · rw [hji]
        have hfself : f i = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
          simp [f, Function.update_apply]
        rw [hfself, hw_apply i]
        simp
      · have hfj : f j = 0 := by
          simp [f, Pi.single, hji]
        rw [hfj, hw_apply j, if_neg hji]
        simp
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      by_cases hji : j = i
      · rw [hji, hw_apply i, if_pos rfl]
        exact hsingle_le
      · rw [hw_apply j, if_neg hji]
        simp
    have hpoint : fderiv ℝ (fun y : Fin d → ℝ => χ (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ)) =
        fderiv ℝ ρ (R⁻¹ • x) (R⁻¹ • w) := by
      rw [show (fun y : Fin d → ℝ => χ (Function.update x i y)) =
          (χ ∘ Function.update x i) by rfl]
      rw [hcomp.fderiv]
      simp [L, hLbasis]
    rw [hpoint, ← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ ρ (R⁻¹ • x) (R⁻¹ • w)‖
          ≤ ‖fderiv ℝ ρ (R⁻¹ • x)‖ * ‖R⁻¹ • w‖ :=
        (fderiv ℝ ρ (R⁻¹ • x)).le_opNorm _
      _ ≤ C * ‖R⁻¹ • w‖ :=
        mul_le_mul_of_nonneg_right (hρ_deriv_bound (R⁻¹ • x)) (norm_nonneg _)
      _ ≤ C * R⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        simpa using mul_le_mul_of_nonneg_left hw_norm (le_of_lt (inv_pos.mpr hR))
      _ = C / R := by rw [div_eq_mul_inv]
  /- @proof-region region.target-node.session.f9873400c7118617 end -/

end Statlib.Imported

