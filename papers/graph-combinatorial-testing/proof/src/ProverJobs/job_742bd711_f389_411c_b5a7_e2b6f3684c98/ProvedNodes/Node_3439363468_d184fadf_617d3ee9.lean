import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem gaussian_product_finset_sum_tails_d184fadf : ∀ (m : ℕ) (b : CliqueEdge m → ℝ) (s : Finset (CliqueEdge m))
    (hs : s.Nonempty) (a : ℝ) (ha : 0 ≤ a),
    let P : Measure (CliqueObs m) := Measure.pi (fun e : CliqueEdge m => gaussianReal (b e) 1)
    let d : ℝ := (s.card : ℝ)
    let B : ℝ := ∑ e ∈ s, b e
    let T : CliqueObs m → ℝ := fun y => ∑ e ∈ s, y e
    P.real {y : CliqueObs m | B + a ≤ T y} ≤ Real.exp (-(a ^ (2 : ℕ)) / (2 * d)) ∧
    P.real {y : CliqueObs m | T y ≤ B - a} ≤ Real.exp (-(a ^ (2 : ℕ)) / (2 * d)) := by
  /- @proof-region region.target-node.session.744d766646a76ad7 begin -/
  classical
  intro m b s hs a ha P d B T
  let μ : CliqueEdge m → Measure ℝ := fun e => gaussianReal (b e) 1
  let X : CliqueEdge m → CliqueObs m → ℝ := fun e y => y e
  letI : ∀ e, IsProbabilityMeasure (μ e) := fun e => by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.pi μ)
    infer_instance
  have hpres (e : CliqueEdge m) : MeasurePreserving (X e) P (μ e) :=
    measurePreserving_eval μ e
  have hmeas (e : CliqueEdge m) : Measurable (X e) := (hpres e).measurable
  have hind : iIndepFun X P := by
    change iIndepFun (fun e y => (id : ℝ → ℝ) (y e)) (Measure.pi μ)
    exact iIndepFun_pi (fun e => measurable_id.aemeasurable)
  have hT : (∑ e ∈ s, X e) = T := by
    funext y
    simp [X, T]
  have hint (t : ℝ) : Integrable (fun y => Real.exp (t * T y)) P := by
    rw [← hT]
    apply hind.integrable_exp_mul_sum hmeas
    intro e he
    have hf : Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop
    exact ((hpres e).integrable_comp hf.aestronglyMeasurable).2
      (integrable_exp_mul_gaussianReal t)
  have hmgf (t : ℝ) : mgf T P t = Real.exp (B * t + d * t ^ 2 / 2) := by
    rw [← hT, hind.mgf_sum hmeas s]
    simp_rw [mgf_gaussianReal (hpres _).map_eq]
    rw [← Real.exp_sum]
    congr 1
    simp [Finset.sum_add_distrib, ← Finset.sum_mul, B, d, mul_div_assoc]
  have hd : 0 < d := by
    change (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  constructor
  · have h := measure_ge_le_exp_mul_mgf (X := T) (μ := P) (t := a / d)
      (B + a) (div_nonneg ha hd.le) (hint (a / d))
    rw [hmgf, ← Real.exp_add] at h
    convert h using 1
    congr 1
    field_simp [hd.ne']
    <;> ring
  · have h := measure_le_le_exp_mul_mgf (X := T) (μ := P) (t := -(a / d))
      (B - a) (neg_nonpos.mpr (div_nonneg ha hd.le)) (hint (-(a / d)))
    rw [hmgf, ← Real.exp_add] at h
    convert h using 1
    congr 1
    field_simp [hd.ne']
    <;> ring
  /- @proof-region region.target-node.session.744d766646a76ad7 end -/

end

end Statlib.Imported

