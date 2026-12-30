import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

import Statlib.StatFoundation.Convergence.AnalysisTools.LevyContinuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1086127612_13858130 : ∀ (mus : ℕ → ProbabilityMeasure ℝ),
    (∀ muInf : ProbabilityMeasure ℝ, Tendsto mus atTop (𝓝 muInf) →
      ∀ t : ℝ, Tendsto (fun n : ℕ => charFun (mus n).toMeasure t) atTop
        (𝓝 (charFun muInf.toMeasure t))) ∧
    (∀ phi : ℝ → ℂ,
      (∀ t : ℝ, Tendsto (fun n : ℕ => charFun (mus n).toMeasure t) atTop (𝓝 (phi t))) →
      ContinuousAt phi (0 : ℝ) →
      IsTightMeasureSet (Set.range (fun n : ℕ => (mus n).toMeasure)) ∧
      ∃ mu : ProbabilityMeasure ℝ,
        Tendsto mus atTop (𝓝 mu) ∧
        (∀ t : ℝ, charFun mu.toMeasure t = phi t) ∧
        (∀ nu : ProbabilityMeasure ℝ, (∀ t : ℝ, charFun nu.toMeasure t = phi t) → nu = mu)) := by
  /- @proof-region region.external.a9b90d364251a532577ac7c27f62e62e begin -/
  intro mus
  have hcontChar (t : ℝ) : Continuous (fun q : ProbabilityMeasure ℝ => charFun q.toMeasure t) := by
    let e : ℝ → ℂ := fun x => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
    have he : Continuous e := Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have heb (x : ℝ) : ‖e x‖ ≤ 1 := by
      simp [e, Complex.norm_exp, ← Complex.ofReal_mul]
    let E := BoundedContinuousFunction.ofNormedAddCommGroup e he 1 heb
    let r := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => RCLike.re (e x)) (RCLike.continuous_re.comp he) 1
      (fun x => (RCLike.norm_re_le_norm (e x)).trans (heb x))
    let i := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => RCLike.im (e x)) (RCLike.continuous_im.comp he) 1
      (fun x => (RCLike.norm_im_le_norm (e x)).trans (heb x))
    have hr := ProbabilityMeasure.continuous_integral_boundedContinuousFunction r
    have hi := ProbabilityMeasure.continuous_integral_boundedContinuousFunction i
    have heq (q : ProbabilityMeasure ℝ) :
        (RCLike.ofReal (∫ x, r x ∂q.toMeasure) : ℂ) +
          RCLike.ofReal (∫ x, i x ∂q.toMeasure) * RCLike.I = charFun q.toMeasure t := by
      rw [MeasureTheory.charFun_apply_real]
      exact integral_re_add_im (E.integrable q.toMeasure)
    simp only [← heq]
    exact (RCLike.continuous_ofReal.comp hr).add
      ((RCLike.continuous_ofReal.comp hi).mul continuous_const)
  refine ⟨fun mu h t => (hcontChar t).tendsto mu |>.comp h, ?_⟩
  intro phi hphi hcont
  have hzero : phi 0 = 1 := by
    apply tendsto_nhds_unique (hphi 0)
    simp [MeasureTheory.charFun_zero]
  have htight : IsTightMeasureSet (Set.range (fun n => (mus n).toMeasure)) :=
    Statlib.StatFoundation.Convergence.isTight_of_charFun_tendsto hphi hzero hcont
  refine ⟨htight, ?_⟩
  have hc : IsCompact (closure (Set.range mus)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨q, ⟨n, rfl⟩, hm⟩
      exact ⟨n, hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨mus n, ⟨n, rfl⟩, hn⟩
  have hrange : ∀ᶠ n in atTop, mus n ∈ closure (Set.range mus) :=
    Filter.Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n))
  have hmapped : Filter.map mus atTop ≤ Filter.principal (closure (Set.range mus)) :=
    Filter.le_principal_iff.mpr hrange
  obtain ⟨mu, _, hmu⟩ := hc.exists_clusterPt hmapped
  have hidentify (q : ProbabilityMeasure ℝ) (hq : ClusterPt q (Filter.map mus atTop)) :
      ∀ t : ℝ, charFun q.toMeasure t = phi t := by
    intro t
    have hq' : ClusterPt (charFun q.toMeasure t) (𝓝 (phi t)) :=
      hq.map (hcontChar t).continuousAt (hphi t)
    let L := 𝓝 (charFun q.toMeasure t) ⊓ 𝓝 (phi t)
    letI : L.NeBot := hq'
    have hleft : Tendsto id L (𝓝 (charFun q.toMeasure t)) := by
      change Filter.map id L ≤ 𝓝 (charFun q.toMeasure t)
      simpa only [Filter.map_id] using (inf_le_left : L ≤ 𝓝 (charFun q.toMeasure t))
    have hright : Tendsto id L (𝓝 (phi t)) := by
      change Filter.map id L ≤ 𝓝 (phi t)
      simpa only [Filter.map_id] using (inf_le_right : L ≤ 𝓝 (phi t))
    exact tendsto_nhds_unique hleft hright
  have hchar := hidentify mu hmu
  have hunique (q : ProbabilityMeasure ℝ) (hq : ∀ t : ℝ, charFun q.toMeasure t = phi t) : q = mu :=
    Statlib.StatFoundation.Convergence.probMeasure_eq_of_charFun_eq
      (fun t => (hq t).trans (hchar t).symm)
  exact ⟨mu, hc.tendsto_nhds_of_unique_mapClusterPt hrange
    (fun q _ hq => hunique q (hidentify q hq)), hchar, hunique⟩
  /- @proof-region region.external.a9b90d364251a532577ac7c27f62e62e end -/

end

end Statlib.Imported

