import Lean
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Vocabulary
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Base

namespace PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1

open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem unit_laplace_translation_domination_0658a43b : ∀ (m : ℕ),
    let lam : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
    let mu : Measure (Fin m → ℝ) := lam.withDensity (fun u : Fin m → ℝ =>
      ENNReal.ofReal (Finset.univ.prod (fun j : Fin m => (1 / 2 : ℝ) * Real.exp (-|u j|))))
    ∀ (h : Fin m → ℝ) (B : Set (Fin m → ℝ)), MeasurableSet B →
      (Measure.map (fun u : Fin m → ℝ => h + u) mu) B ≤
        ENNReal.ofReal (Real.exp (Finset.univ.sum (fun j : Fin m => |h j|))) * mu B := by
  /- @proof-region region.target-node.session.a8dddbe5debad899 begin -/
  intro m lam mu h B hB
  let F : (Fin m → ℝ) → ℝ := fun u => Finset.univ.prod (fun j => (1 / 2 : ℝ) * Real.exp (-|u j|))
  let G : (Fin m → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (F u)
  let C : ℝ := Real.exp (Finset.univ.sum (fun j : Fin m => |h j|))
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.addLeft h
  letI : lam.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hmap : Measure.map e lam = lam := by
    change Measure.map (fun u => h + u) lam = lam
    exact map_add_left_eq_self lam h
  have hchange : (∫⁻ v in B, G (v - h) ∂lam) = ∫⁻ u in e ⁻¹' B, G u ∂lam := by
    have hm : lam.restrict B = Measure.map e (lam.restrict (e ⁻¹' B)) :=
      (congrArg (fun M : Measure (Fin m → ℝ) => M.restrict B) hmap.symm).trans
        (e.restrict_map lam B)
    rw [hm, e.measurableEmbedding.lintegral_map]
    apply lintegral_congr
    intro u
    change G (h + u - h) = G u
    rw [add_sub_cancel_left]
  change (Measure.map e (lam.withDensity G)) B ≤ ENNReal.ofReal C * (lam.withDensity G) B
  rw [Measure.map_apply e.measurable hB, withDensity_apply G (e.measurable hB),
    withDensity_apply G hB, ← hchange]
  have hG : Measurable G := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro j _
    exact (measurable_pi_apply j).abs.neg.exp.const_mul (1 / 2)
  rw [← lintegral_const_mul (ENNReal.ofReal C) hG]
  apply lintegral_mono
  intro v
  change ENNReal.ofReal (F (v - h)) ≤ ENNReal.ofReal C * ENNReal.ofReal (F v)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _ : 0 ≤ C)]
  apply ENNReal.ofReal_le_ofReal
  calc
    F (v - h) ≤ ∏ j ∈ Finset.univ, Real.exp (|h j|) * ((1 / 2 : ℝ) * Real.exp (-|v j|)) := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j _
        change (1 / 2 : ℝ) * Real.exp (-|v j - h j|) ≤
          Real.exp (|h j|) * ((1 / 2 : ℝ) * Real.exp (-|v j|))
        have habs := abs_add_le (v j - h j) (h j)
        have heq : v j - h j + h j = v j := by ring
        rw [heq] at habs
        have hexp : Real.exp (-|v j - h j|) ≤ Real.exp (|h j| + -|v j|) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add] at hexp
        calc
          _ ≤ (1 / 2 : ℝ) * (Real.exp (|h j|) * Real.exp (-|v j|)) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
          _ = _ := by ring
    _ = C * F v := by
      rw [Finset.prod_mul_distrib]
      unfold C F
      rw [Real.exp_sum]
  /- @proof-region region.target-node.session.a8dddbe5debad899 end -/

end Statlib.Imported

