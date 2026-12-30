import Lean
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Vocabulary
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Base

namespace PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk
open LimitingOutputRisk

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk

set_option autoImplicit false in
theorem compactified_quadratic_loss_lsc_fcd9c0c6 : ∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef) (b : Vec m),
    LowerSemicontinuous (fun x : CompactOutput m =>
      match x with
      | OnePoint.some z => Statlib.Imported.LimitingOutputRisk.loss W z b
      | OnePoint.infty => (⊤ : ℝ≥0∞)) := by
  /- @proof-region region.target-node.session.3346c740aa36cb6c begin -/
  intro m W hW b
  let Q : Vec m → ℝ := fun u => ∑ i : Fin m, u i * (∑ j : Fin m, W i j * u j)
  have hcoord (i : Fin m) : Continuous (fun u : Vec m => u i) :=
    PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i
  have hQ : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hQzero : Q 0 = 0 := by
    simp [Q]
  have hQpos (u : Vec m) (hu : u ≠ 0) : 0 < Q u := by
    have hv : u.ofLp ≠ 0 := by
      intro he
      apply hu
      exact (WithLp.equiv 2 _).injective he
    simpa [Q, Matrix.mulVec, dotProduct] using hW.dotProduct_mulVec_pos hv
  have hQsmul (a : ℝ) (u : Vec m) : Q (a • u) = a ^ 2 * Q u := by
    have hscale (i : Fin m) : (a • u) i = a * u i := by rfl
    simp only [Q, hscale, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnormalize (u : Vec m) (hu : u ≠ 0) : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ u : Vec m, c * ‖u‖ ^ 2 ≤ Q u := by
    by_cases hs : (Metric.sphere (0 : Vec m) 1).Nonempty
    · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMinOn hs hQ.continuousOn
      have hvnorm : ‖v‖ = 1 := by
        simpa [dist_eq_norm] using Metric.mem_sphere.mp hv
      have hvne : v ≠ 0 := by
        intro h
        simp [h] at hvnorm
      refine ⟨Q v, hQpos v hvne, ?_⟩
      intro u
      by_cases hu : u = 0
      · simp [hu, hQzero]
      · let w : Vec m := (‖u‖⁻¹ : ℝ) • u
        have hw : w ∈ Metric.sphere (0 : Vec m) 1 := by
          simpa [Metric.mem_sphere, dist_eq_norm, w] using hnormalize u hu
        have hbound : Q v ≤ Q w := hmin hw
        have hrescale : ‖u‖ ^ 2 * Q w = Q u := by
          dsimp [w]
          rw [hQsmul]
          have hn : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
          field_simp
        calc
          Q v * ‖u‖ ^ 2 = ‖u‖ ^ 2 * Q v := mul_comm _ _
          _ ≤ ‖u‖ ^ 2 * Q w := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
          _ = Q u := hrescale
    · refine ⟨1, by norm_num, ?_⟩
      intro u
      have hu : u = 0 := by
        by_contra h
        apply hs
        refine ⟨(‖u‖⁻¹ : ℝ) • u, ?_⟩
        simpa [Metric.mem_sphere, dist_eq_norm] using hnormalize u h
      simp [hu, hQzero]
  obtain ⟨c, hc, hbound⟩ := hcoercive
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a = ⊤
  · simp [ha]
  let C : Set (Vec m) := {z | Q (z - b) ≤ a.toReal}
  have hCclosed : IsClosed C := by
    exact isClosed_le (hQ.comp (continuous_id.sub continuous_const)) continuous_const
  have hCball : C ⊆ Metric.closedBall b (Real.sqrt (a.toReal / c)) := by
    intro z hz
    change Q (z - b) ≤ a.toReal at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg ENNReal.toReal_nonneg hc.le)).2
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using (hbound (z - b)).trans hz)
  have hCcompact : IsCompact C :=
    (ProperSpace.isCompact_closedBall b (Real.sqrt (a.toReal / c))).of_isClosed_subset hCclosed hCball
  have hsub : (fun x : CompactOutput m => match x with
      | OnePoint.some z => Statlib.Imported.LimitingOutputRisk.loss W z b
      | OnePoint.infty => (⊤ : ℝ≥0∞)) ⁻¹' Set.Iic a = OnePoint.some '' C := by
    ext x
    cases x with
    | none =>
      change ((⊤ : ℝ≥0∞) ≤ a) ↔ ∃ z ∈ C, OnePoint.some z = OnePoint.infty
      constructor
      · intro h
        exact (ha (le_antisymm le_top h)).elim
      · rintro ⟨z, _, hz⟩
        cases hz
    | some z =>
      change ENNReal.ofReal (Q (z - b)) ≤ a ↔ ∃ y ∈ C, OnePoint.some y = OnePoint.some z
      rw [ENNReal.ofReal_le_iff_le_toReal ha]
      constructor
      · intro hz
        exact ⟨z, hz, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        cases hyz
        exact hy
  rw [hsub]
  exact (hCcompact.image OnePoint.continuous_coe).isClosed
  /- @proof-region region.target-node.session.3346c740aa36cb6c end -/

end Statlib.Imported

