import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem standard_gaussian_pair_rotation_b7eb105d : ∀ (p : ℕ) (t : ℝ),
    let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
    let d : ℝ := Real.sqrt (1 + t ^ (2 : ℕ))
    let R : (Fin p → ℝ) × (Fin p → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) :=
      fun uv => (fun i : Fin p => (t * uv.1 i + uv.2 i) / d,
                 fun i : Fin p => (uv.1 i - t * uv.2 i) / d)
    MeasurePreserving R (G.prod G) (G.prod G) := by
  /- @proof-region region.target-node.session.4aec43f10216359d begin -/
  intro p t
  change MeasurePreserving _ _ _
  let E := Fin p → ℝ
  let G : Measure E := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let d : ℝ := Real.sqrt (1 + t ^ (2 : ℕ))
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  let R : E × E → E × E := fun uv =>
    (fun i => (t * uv.1 i + uv.2 i) / d, fun i => (uv.1 i - t * uv.2 i) / d)
  change MeasurePreserving R (G.prod G) (G.prod G)
  have hsq (a b : ℝ) : ((t * a + b) / d) ^ 2 + ((a - t * b) / d) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hd.ne'), hd2]
    ring
  have hR : Continuous R := by
    dsimp [R, E]
    fun_prop
  let Rl : (E × E) →L[ℝ] (E × E) :=
    { toLinearMap :=
        { toFun := R
          map_add' := by
            intro x y
            apply Prod.ext <;> funext i <;> change _ = _ <;>
              simp [R, E, mul_add, add_div, sub_div] <;> ring
          map_smul' := by
            intro c x
            apply Prod.ext <;> funext i <;>
              simp [R, E] <;> ring }
      cont := hR }
  refine ⟨hR.measurable, ?_⟩
  letI : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  letI : IsProbabilityMeasure (Measure.map R (G.prod G)) :=
    Measure.isProbabilityMeasure_map hR.measurable.aemeasurable
  have hreal (L : StrongDual ℝ ℝ) :
      charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
    have h (x : ℝ) : L x = L 1 * x := by
      calc
        L x = L (x • (1 : ℝ)) := by simp
        _ = L 1 * x := by rw [L.map_smul]; exact mul_comm _ _
    rw [show charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) by
      rw [charFunDual_apply, charFun_apply_real]
      congr 1
      funext x
      rw [h x, Complex.ofReal_mul], charFun_gaussianReal]
    simp <;> congr 1 <;> ring
  let e (i : Fin p) : E := Pi.single i 1
  have hpi (L : StrongDual ℝ E) : charFunDual G L =
      Complex.exp (∑ i : Fin p, -((L (e i) : ℝ) : ℂ) ^ 2 / 2) := by
    change charFunDual (Measure.pi (fun _ : Fin p => gaussianReal 0 1)) L = _
    rw [charFunDual_pi, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hreal]
    rfl
  have hprod (L : StrongDual ℝ (E × E)) : charFunDual (G.prod G) L =
      Complex.exp (∑ i : Fin p, (-((L (e i, 0) : ℝ) : ℂ) ^ 2 / 2 +
        -((L (0, e i) : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [charFunDual_prod, hpi, hpi, ← Complex.exp_add, Finset.sum_add_distrib]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
  apply Measure.ext_of_charFunDual
  funext L
  change charFunDual (Measure.map Rl (G.prod G)) L = _
  rw [charFunDual_map, hprod, hprod]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hl : R (e i, 0) = (t / d) • (e i, (0 : E)) + (1 / d) • ((0 : E), e i) := by
    apply Prod.ext <;> funext j <;> by_cases hij : i = j <;>
      simp [R, e, E, Pi.single, hij] <;> ring
  have hr : R (0, e i) = (1 / d) • (e i, (0 : E)) + (-t / d) • ((0 : E), e i) := by
    apply Prod.ext <;> funext j <;> by_cases hij : i = j <;>
      simp [R, e, E, Pi.single, hij] <;> ring
  have hleft : L (R (e i, 0)) = (t * L (e i, 0) + L (0, e i)) / d := by
    rw [hl, L.map_add, L.map_smul, L.map_smul]
    change t / d * L (e i, 0) + 1 / d * L (0, e i) = _
    ring
  have hright : L (R (0, e i)) = (L (e i, 0) - t * L (0, e i)) / d := by
    rw [hr, L.map_add, L.map_smul, L.map_smul]
    change 1 / d * L (e i, 0) + (-t / d) * L (0, e i) = _
    ring
  change -((L (R (e i, 0)) : ℝ) : ℂ) ^ 2 / 2 +
    -((L (R (0, e i)) : ℝ) : ℂ) ^ 2 / 2 = _
  have hc := congrArg (fun x : ℝ => (x : ℂ)) (hsq (L (e i, 0)) (L (0, e i)))
  push_cast at hc
  rw [hleft, hright]
  push_cast
  linear_combination -hc / 2
  /- @proof-region region.target-node.session.4aec43f10216359d end -/

end Statlib.Imported

