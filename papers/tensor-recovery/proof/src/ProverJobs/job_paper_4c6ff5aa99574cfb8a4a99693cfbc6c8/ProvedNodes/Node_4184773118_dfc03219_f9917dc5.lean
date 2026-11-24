import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_4184773118_dfc03219 : ∀ (lam c q : ℝ) (hlam : 0 < lam) (hc : 0 < c) (hq : 0 ≤ q),
    ConvexOn ℝ (Set.Icc (-(c * q)) (c * q))
      (fun p : ℝ =>
        Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) -
          (Real.cosh (lam * c) + (lam * Real.sinh (lam * c) / c) * p +
            Real.cosh (lam * c) * (Real.exp (lam * q) - 1 - lam * q))) := by
  /- @proof-region region.target-node.session.08fdb9cc2b9242be begin -/
  intro lam c q hlam hc hq
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun p => lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) / Real.sqrt (c ^ 2 + 2 * p + q ^ 2) - lam * Real.sinh (lam * c) / c)
    (f'' := fun p => lam * (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2) * Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) - Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2))) / Real.sqrt (c ^ 2 + 2 * p + q ^ 2) ^ 3)
    (convex_Icc (-(c * q)) (c * q)) ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    continuity
  · intro x hx
    rw [interior_Icc] at hx
    have hu_pos : 0 < c ^ 2 + 2 * x + q ^ 2 := by
      nlinarith [sq_nonneg (c - q), hx.1]
    have hsx : 0 < Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := Real.sqrt_pos.mpr hu_pos
    have hsx_ne : Real.sqrt (c ^ 2 + 2 * x + q ^ 2) ≠ 0 := ne_of_gt hsx
    have hux_ne : c ^ 2 + 2 * x + q ^ 2 ≠ 0 := ne_of_gt hu_pos
    have hu : HasDerivAt (fun p : ℝ => c ^ 2 + 2 * p + q ^ 2) 2 x := by
      have key : (fun p : ℝ => c ^ 2 + 2 * p + q ^ 2) = fun p => (c ^ 2 + q ^ 2) + 2 * p := by
        funext p; ring
      rw [key]
      have hlin : HasDerivAt (fun p : ℝ => 2 * p) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hlin.const_add (c ^ 2 + q ^ 2)
    have hs : HasDerivAt (fun p : ℝ => Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) x := by
      have hc1 : HasDerivAt (fun p : ℝ => Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) ((1 / (2 * Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) * 2) x :=
        (Real.hasDerivAt_sqrt hux_ne).comp x hu
      have hval : (1 / (2 * Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) * 2 = 1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := by
        field_simp
      exact hc1.congr_deriv hval
    have hm : HasDerivAt (fun p : ℝ => lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) (lam * (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) x :=
      hs.const_mul lam
    have hcosh : HasDerivAt (fun p : ℝ => Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2))) (Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) * (lam * (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2)))) x :=
      hm.cosh
    have hphi : HasDerivAt (fun p : ℝ => Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2))) (lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) / Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) x := by
      apply hcosh.congr_deriv
      ring
    have haff : HasDerivAt (fun p : ℝ => Real.cosh (lam * c) + (lam * Real.sinh (lam * c) / c) * p + Real.cosh (lam * c) * (Real.exp (lam * q) - 1 - lam * q)) (lam * Real.sinh (lam * c) / c) x := by
      have key : (fun p : ℝ => Real.cosh (lam * c) + (lam * Real.sinh (lam * c) / c) * p + Real.cosh (lam * c) * (Real.exp (lam * q) - 1 - lam * q)) = fun p => (Real.cosh (lam * c) + Real.cosh (lam * c) * (Real.exp (lam * q) - 1 - lam * q)) + (lam * Real.sinh (lam * c) / c) * p := by
        funext p; ring
      rw [key]
      have hlin : HasDerivAt (fun p : ℝ => (lam * Real.sinh (lam * c) / c) * p) (lam * Real.sinh (lam * c) / c) x := by
        simpa using (hasDerivAt_id x).const_mul (lam * Real.sinh (lam * c) / c)
      exact hlin.const_add (Real.cosh (lam * c) + Real.cosh (lam * c) * (Real.exp (lam * q) - 1 - lam * q))
    exact (hphi.sub haff).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hu_pos : 0 < c ^ 2 + 2 * x + q ^ 2 := by
      nlinarith [sq_nonneg (c - q), hx.1]
    have hsx : 0 < Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := Real.sqrt_pos.mpr hu_pos
    have hsx_ne : Real.sqrt (c ^ 2 + 2 * x + q ^ 2) ≠ 0 := ne_of_gt hsx
    have hux_ne : c ^ 2 + 2 * x + q ^ 2 ≠ 0 := ne_of_gt hu_pos
    have hu : HasDerivAt (fun p : ℝ => c ^ 2 + 2 * p + q ^ 2) 2 x := by
      have key : (fun p : ℝ => c ^ 2 + 2 * p + q ^ 2) = fun p => (c ^ 2 + q ^ 2) + 2 * p := by
        funext p; ring
      rw [key]
      have hlin : HasDerivAt (fun p : ℝ => 2 * p) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hlin.const_add (c ^ 2 + q ^ 2)
    have hs : HasDerivAt (fun p : ℝ => Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) x := by
      have hc1 : HasDerivAt (fun p : ℝ => Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) ((1 / (2 * Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) * 2) x :=
        (Real.hasDerivAt_sqrt hux_ne).comp x hu
      have hval : (1 / (2 * Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) * 2 = 1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := by
        field_simp
      exact hc1.congr_deriv hval
    have hw : HasDerivAt (fun p : ℝ => lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) (lam * (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) x :=
      hs.const_mul lam
    have hsinh : HasDerivAt (fun p : ℝ => Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2))) (Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) * (lam * (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2)))) x :=
      hw.sinh
    have hnum2 : HasDerivAt (fun p : ℝ => lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2))) (lam * (Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) * (lam * (1 / Real.sqrt (c ^ 2 + 2 * x + q ^ 2))))) x :=
      hsinh.const_mul lam
    have hdiv : HasDerivAt (fun p : ℝ => lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) / Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) (lam * (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2) * Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) - Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2))) / Real.sqrt (c ^ 2 + 2 * x + q ^ 2) ^ 3) x := by
      have h := hnum2.div hs hsx_ne
      refine h.congr_deriv ?_
      field_simp
    have hB : HasDerivAt (fun _ : ℝ => lam * Real.sinh (lam * c) / c) 0 x := hasDerivAt_const x _
    have h := hdiv.sub hB
    have key : ((fun p : ℝ => lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) / Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) - (fun _ : ℝ => lam * Real.sinh (lam * c) / c)) = fun p : ℝ => lam * Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * p + q ^ 2)) / Real.sqrt (c ^ 2 + 2 * p + q ^ 2) - lam * Real.sinh (lam * c) / c := by
      funext p; simp
    rw [key] at h
    rw [sub_zero] at h
    exact h.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hu_pos : 0 < c ^ 2 + 2 * x + q ^ 2 := by
      nlinarith [sq_nonneg (c - q), hx.1]
    have hsx : 0 < Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := Real.sqrt_pos.mpr hu_pos
    have hsinh : ∀ v : ℝ, 0 ≤ v → Real.sinh v ≤ v * Real.cosh v := by
      have hmono : MonotoneOn (fun u : ℝ => u * Real.cosh u - Real.sinh u) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · apply Continuous.continuousOn
          continuity
        · fun_prop
        · intro u hu
          have hu_ge : 0 ≤ u := interior_subset hu
          have hd : HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t) (u * Real.sinh u) u := by
            have h1 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh u + u * Real.sinh u) u :=
              (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
            have h2 : HasDerivAt (fun t : ℝ => Real.sinh t) (Real.cosh u) u := Real.hasDerivAt_sinh u
            have h := h1.sub h2
            have key : ((fun t : ℝ => t * Real.cosh t) - (fun t : ℝ => Real.sinh t)) = fun t : ℝ => t * Real.cosh t - Real.sinh t := by
              funext t; simp
            rw [key] at h
            have hval : 1 * Real.cosh u + u * Real.sinh u - Real.cosh u = u * Real.sinh u := by ring
            rw [hval] at h
            exact h
          rw [hd.deriv]
          apply mul_nonneg hu_ge
          have hv := Real.self_le_sinh_iff.mpr hu_ge
          linarith
      intro v hv
      have key : (fun u : ℝ => u * Real.cosh u - Real.sinh u) 0 ≤ (fun u : ℝ => u * Real.cosh u - Real.sinh u) v :=
        hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
      have h0 : (fun u : ℝ => u * Real.cosh u - Real.sinh u) 0 = 0 := by simp
      rw [h0] at key
      linarith
    have hnum : 0 ≤ lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2) * Real.cosh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) - Real.sinh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) := by
      have hv : 0 ≤ lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2) := le_of_lt (mul_pos hlam hsx)
      have := hsinh (lam * Real.sqrt (c ^ 2 + 2 * x + q ^ 2)) hv
      linarith
    apply div_nonneg
    · exact mul_nonneg (le_of_lt hlam) hnum
    · exact le_of_lt (pow_pos hsx 3)
  /- @proof-region region.target-node.session.08fdb9cc2b9242be end -/

end Statlib.Imported
end

