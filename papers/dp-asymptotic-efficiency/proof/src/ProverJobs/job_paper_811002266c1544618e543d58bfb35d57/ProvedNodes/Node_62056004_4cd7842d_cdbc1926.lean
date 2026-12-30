import Lean
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Vocabulary
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Base

namespace PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyDominated then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyDominated))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated
open PrivacyDominated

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyDominated then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyDominated))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated

set_option autoImplicit false in
theorem bounded_centered_dense_set_4cd7842d : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P0 : ProbabilityMeasure X),
    ∃ D : Set (TangentSpace (P0 : Measure X)),
      D.Countable ∧
      (∀ (f : TangentSpace (P0 : Measure X)) (r : ℝ), 0 < r →
        ∃ g : TangentSpace (P0 : Measure X), g ∈ D ∧ tangentDist f g < r) ∧
      (0 : Lp ℝ 1 (P0 : Measure X)) ∈ Subtype.val '' D ∧
      (∀ f : TangentSpace (P0 : Measure X), f ∈ D →
        ∃ B : ℝ, ∀ᵐ x : X ∂(P0 : Measure X), |f.val x| ≤ B) := by
  /- @proof-region region.target-node.session.83499f824010c70e begin -/
  classical
  intro X _ _ P0
  let μ : Measure X := P0
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P0 : Measure X))
  letI : MeasurableSpace.CountablyGenerated X := inferInstance
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology (Lp ℝ 1 μ) := MeasureTheory.Lp.SecondCountableTopology
  let S : Set (TangentSpace μ) := {f | ∃ B : ℝ, ∀ᵐ x : X ∂μ, |f.val x| ≤ B}
  have hs : Dense S := by
    let I : Lp ℝ 1 μ → ℝ := fun v => ∫ x : X, v x ∂μ
    let C : ℝ →+ Lp ℝ 1 μ := Lp.const 1 μ
    let c : Lp ℝ 1 μ → Lp ℝ 1 μ := fun v => v - C (I v)
    have hI : Continuous I := MeasureTheory.continuous_integral
    have hC : Continuous (fun a : ℝ => C a) := by
      refine Metric.continuous_iff.mpr ?_
      intro b ε hε
      refine ⟨ε, hε, ?_⟩
      intro a ha
      rw [dist_eq_norm, ← map_sub C]
      change ‖Lp.const 1 μ (a - b)‖ < ε
      rw [Lp.norm_const 1 μ (a - b) (by simp), probReal_univ]
      simpa [dist_eq_norm] using ha
    have hc : Continuous c := continuous_id.sub (hC.comp hI)
    have hcint (v : Lp ℝ 1 μ) : I (c v) = 0 := by
      have heq : (fun x : X => (c v) x) =ᶠ[ae μ] (fun x => v x - I v) := by
        filter_upwards [Lp.coeFn_sub v (C (I v)), Lp.coeFn_const 1 μ (I v)] with x hx hy
        change (c v) x = v x - (C (I v)) x at hx
        change (C (I v)) x = I v at hy
        rw [hx, hy]
      have hint : Integrable (fun _ : X => I v) μ :=
        (L1.integrable_coeFn (C (I v))).congr (Lp.coeFn_const 1 μ (I v))
      change (∫ x : X, (c v) x ∂μ) = 0
      rw [integral_congr_ae heq, integral_sub (L1.integrable_coeFn v) hint,
        integral_const, probReal_univ, one_smul]
      exact sub_self (I v)
    refine Metric.dense_iff.mpr ?_
    intro f r hr
    have hcf : c f.val = f.val := by
      have hf : I f.val = 0 := f.property
      change f.val - C (I f.val) = f.val
      rw [hf, map_zero, sub_zero]
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuous_iff.mp hc f.val r hr
    have hsimple : DenseRange (fun v : Lp.simpleFunc ℝ 1 μ => (v : Lp ℝ 1 μ)) :=
      Lp.simpleFunc.denseRange (by simp)
    obtain ⟨v, hd⟩ := hsimple.exists_dist_lt f.val hδ
    refine ⟨⟨c v.val, hcint v.val⟩, Metric.mem_ball.mpr ?_, ?_⟩
    · change dist (c v.val) f.val < r
      have hd' : dist v.val f.val < δ := by
        simpa only [dist_comm v.val f.val] using hd
      simpa only [hcf] using hdist v.val hd'
    · let s := Lp.simpleFunc.toSimpleFunc v
      obtain ⟨B, hB⟩ := (s.finite_range.image (fun a : ℝ => |a|)).bddAbove
      refine ⟨B + |I v.val|, ?_⟩
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun v,
        Lp.coeFn_sub v.val (C (I v.val)), Lp.coeFn_const 1 μ (I v.val)] with x hx hy hz
      change s x = v.val x at hx
      change (c v.val) x = v.val x - (C (I v.val)) x at hy
      change (C (I v.val)) x = I v.val at hz
      change |(c v.val) x| ≤ B + |I v.val|
      rw [hy, hz, ← hx]
      exact (abs_sub (s x) (I v.val)).trans
        (by
          have hb : |s x| ≤ B := hB ⟨s x, ⟨x, rfl⟩, rfl⟩
          linarith)
  obtain ⟨T, hTS, hTc, hTd⟩ := hs.exists_countable_dense_subset
  have hzint : (∫ x : X, (0 : Lp ℝ 1 μ) x ∂μ) = 0 := by
    exact (integral_congr_ae (Lp.coeFn_zero ℝ 1 μ)).trans (integral_zero X ℝ)
  let z : TangentSpace μ := ⟨0, hzint⟩
  have hzs : z ∈ S := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    change |(0 : Lp ℝ 1 μ) x| ≤ 0
    change (0 : Lp ℝ 1 μ) x = 0 at hx
    rw [hx]
    exact le_of_eq (abs_zero)
  refine ⟨insert z T, hTc.insert z, ?_, ?_, ?_⟩
  · intro f r hr
    obtain ⟨g, hg, hfg⟩ := hTd.exists_dist_lt f hr
    refine ⟨g, Or.inr hg, ?_⟩
    have hd : dist f.val g.val < r := hfg
    change (1 / 2 : ℝ) * ‖f.val - g.val‖ < r
    rw [dist_eq_norm] at hd
    linarith
  · exact ⟨z, Or.inl rfl, rfl⟩
  · intro f hf
    rcases hf with h | h
    · subst f
      exact hzs
    · exact hTS h
  /- @proof-region region.target-node.session.83499f824010c70e end -/

end Statlib.Imported

