import Lean
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Vocabulary
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Base
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.ProvedNodes.Node_398662667_1517845e_aaaa985f

namespace PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df

open Filter MeasureTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported

open Filter MeasureTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem approximate_borel_event_expression_00a1fff1 : ∀ {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P Q : ProbabilityMeasure Z) (a : ℝ) (ha : 0 ≤ a),
    ∀ (A : Set Z), MeasurableSet A → ∀ (eta : ℝ), 0 < eta →
      ∃ phi : BoundedContinuousFunction Z ℝ,
        (∀ z : Z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        |((P : Measure Z).real A - a * (Q : Measure Z).real A) -
          ((∫ z, phi z ∂(P : Measure Z)) - a * (∫ z, phi z ∂(Q : Measure Z)))| < eta := by
  /- @proof-region region.target-node.session.2e14b9e86f36628c begin -/
  intro Z _ _ _ _ P Q a ha A hA eta heta
  let rho : Measure Z := (P : Measure Z) + ENNReal.ofReal a • (Q : Measure Z)
  letI : IsFiniteMeasure rho := by
    dsimp [rho]
    constructor
    rw [Measure.add_apply, Measure.smul_apply]
    simp
  obtain ⟨F, G, hF, hG, hFA, hAG, hsmall⟩ :=
    statopia_math_node_398662667_1517845e rho A hA eta heta
  have hdisj : Disjoint Gᶜ F := by
    rw [Set.disjoint_left]
    intro z hzG hzF
    exact hzG (hAG (hFA hzF))
  obtain ⟨phi, hzero, hone, hphi⟩ :=
    exists_bounded_zero_one_of_closed hG.isClosed_compl hF hdisj
  have hgap : MeasurableSet (G \ F) := hG.measurableSet.diff hF.measurableSet
  let ind (S : Set Z) : Z → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hpoint : ∀ z, ‖ind A z - phi z‖ ≤ ind (G \ F) z := by
    intro z
    by_cases hzF : z ∈ F
    · have h1 : phi z = 1 := hone hzF
      have hzGap : z ∉ G \ F := fun hz => hz.2 hzF
      simp [ind, Set.indicator_of_mem (hFA hzF), Set.indicator_of_notMem hzGap, h1]
    · by_cases hzG : z ∈ G
      · have hzGap : z ∈ G \ F := ⟨hzG, hzF⟩
        have hb : 0 ≤ phi z ∧ phi z ≤ 1 := hphi z
        rw [show ind (G \ F) z = 1 by simp [ind, Set.indicator_of_mem hzGap],
          Real.norm_eq_abs, abs_le]
        by_cases hzA : z ∈ A <;> simp [ind, hzA] <;> constructor <;> linarith [hb.1, hb.2]
      · have h0 : phi z = 0 := hzero hzG
        have hzA : z ∉ A := fun hz => hzG (hAG hz)
        have hzGap : z ∉ G \ F := fun hz => hzG hz.1
        simp [ind, Set.indicator_of_notMem hzA, Set.indicator_of_notMem hzGap, h0]
  have herror (M : Measure Z) [IsFiniteMeasure M] :
      |M.real A - ∫ z, phi z ∂M| ≤ M.real (G \ F) := by
    have hint (S : Set Z) (hS : MeasurableSet S) : Integrable (ind S) M := by
      exact (integrable_const (1 : ℝ)).indicator hS
    have hcalc (S : Set Z) (hS : MeasurableSet S) : (∫ z, ind S z ∂M) = M.real S := by
      simpa [ind] using (integral_indicator_const (μ := M) (1 : ℝ) hS)
    have hsub := (hint A hA).sub (phi.integrable M)
    rw [← hcalc A hA, ← integral_sub (hint A hA) (phi.integrable M), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ z, ‖ind A z - phi z‖ ∂M := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ind (G \ F) z ∂M := integral_mono hsub.norm (hint _ hgap) hpoint
      _ = _ := hcalc _ hgap
  have hrho : rho.real (G \ F) = (P : Measure Z).real (G \ F) +
      a * (Q : Measure Z).real (G \ F) := by
    simp only [rho, measureReal_def, Measure.add_apply, Measure.smul_apply]
    change (((P : Measure Z) (G \ F)) + ENNReal.ofReal a * (Q : Measure Z) (G \ F)).toReal = _
    rw [ENNReal.toReal_add (measure_ne_top (P : Measure Z) _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q : Measure Z) _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  apply Exists.intro phi
  constructor
  · exact hphi
  calc
    _ = |((P : Measure Z).real A - ∫ z, phi z ∂(P : Measure Z)) -
        a * ((Q : Measure Z).real A - ∫ z, phi z ∂(Q : Measure Z))| := by
          congr 1
          ring
    _ ≤ |(P : Measure Z).real A - ∫ z, phi z ∂(P : Measure Z)| +
        a * |(Q : Measure Z).real A - ∫ z, phi z ∂(Q : Measure Z)| := by
          simpa only [abs_mul, abs_of_nonneg ha] using
            (abs_sub ((P : Measure Z).real A - ∫ z, phi z ∂(P : Measure Z))
              (a * ((Q : Measure Z).real A - ∫ z, phi z ∂(Q : Measure Z))))
    _ ≤ (P : Measure Z).real (G \ F) + a * (Q : Measure Z).real (G \ F) :=
      add_le_add (herror (P : Measure Z)) (mul_le_mul_of_nonneg_left (herror (Q : Measure Z)) ha)
    _ = rho.real (G \ F) := hrho.symm
    _ < eta := hsmall
  /- @proof-region region.target-node.session.2e14b9e86f36628c end -/

end Statlib.Imported

