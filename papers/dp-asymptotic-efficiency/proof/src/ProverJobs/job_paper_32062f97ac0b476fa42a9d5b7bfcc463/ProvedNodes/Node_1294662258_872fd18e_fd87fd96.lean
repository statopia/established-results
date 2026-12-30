import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes.Node_3717267405_aefc2db0_e657bd98
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ExternalNodes.Node_369ec7a9be6d45d180f5

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound
open PaperProofTasks.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem dense_profile_extension_872fd18e : ∀ {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [StandardBorelSpace Z]
    (D : Set E) (hD : Dense D) (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (nu : D → ProbabilityMeasure Z)
    (hprofile : ∀ (a b : D) (A : Set Z), MeasurableSet A →
      (nu a : Measure Z) A ≤
        ENNReal.ofReal (Real.exp (kappa * ‖a.val - b.val‖)) * (nu b : Measure Z) A +
          ENNReal.ofReal (TVModulus.delta kappa ‖a.val - b.val‖)),
    let Markov := {L : Kernel E Z // IsMarkovKernel L}
    let law : Markov → E → ProbabilityMeasure Z := fun K x =>
      letI : IsMarkovKernel K.val := K.property
      ⟨K.val x, inferInstance⟩
    let tvContinuous : Markov → Prop := fun K =>
      ∀ x : E, Tendsto (fun y : E => TVModulus.distance (law K y) (law K x))
        (𝓝 x) (𝓝 (0 : ℝ))
    ∃ K : Markov,
      (∀ a : D, law K a.val = nu a) ∧
      tvContinuous K ∧
      (∀ (x y : E) (A : Set Z), MeasurableSet A →
        K.val x A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) * K.val y A +
          ENNReal.ofReal (TVModulus.delta kappa ‖x - y‖)) ∧
      (∀ x y : E, TVModulus.distance (law K x) (law K y) ≤
        TVModulus.omega kappa ‖x - y‖) ∧
      (∀ L : Markov, (∀ a : D, law L a.val = nu a) → tvContinuous L → L = K) := by
  /- @proof-region region.target-node.session.74e70c0f2d074f3b begin -/
  classical
  intro E Z _ _ _ _ _ _ D hD kappa hkappa nu hprofile
  dsimp only
  have hseq (x : E) : ∃ u : ℕ → D, Tendsto (fun n => (u n).val) atTop (𝓝 x) := by
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.mp (hD x)
    exact ⟨fun n => ⟨u n, huD n⟩, hu⟩
  choose u hu using hseq
  have hphi : Continuous (TVModulus.phi kappa) := by
    unfold TVModulus.phi
    by_cases hk : kappa = 0
    · simpa only [if_pos hk] using (continuous_id : Continuous (fun t : ℝ => t))
    · simp only [if_neg hk]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const kappa)
  have hphi0 : TVModulus.phi kappa 0 = 0 := by
    simp [TVModulus.phi]
  have hdelta : Continuous (TVModulus.delta kappa) := by
    exact continuous_const.mul hphi
  have hzero : TVModulus.delta kappa 0 = 0 := by
    simp [TVModulus.delta, hphi0]
  have homega : Continuous (TVModulus.omega kappa) := by
    exact continuous_const.min hphi
  have homega0 : TVModulus.omega kappa 0 = 0 := by
    simp [TVModulus.omega, hphi0]
  have habs (P Q : ProbabilityMeasure Z) (A : Set Z) (hA : MeasurableSet A) :
      |(P : Measure Z).real A - (Q : Measure Z).real A| ≤ TVModulus.distance P Q := by
    unfold TVModulus.distance
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨B, _, rfl⟩
      apply abs_le.mpr
      have hp0 : 0 ≤ (P : Measure Z).real B := measureReal_nonneg
      have hq0 : 0 ≤ (Q : Measure Z).real B := measureReal_nonneg
      have hp1 : (P : Measure Z).real B ≤ 1 := measureReal_le_one
      have hq1 : (Q : Measure Z).real B ≤ 1 := measureReal_le_one
      constructor <;> linarith
    · exact ⟨A, hA, rfl⟩
  have hnn (P Q : ProbabilityMeasure Z) : 0 ≤ TVModulus.distance P Q :=
    (abs_nonneg _).trans (habs P Q ∅ MeasurableSet.empty)
  have hfinite (P : ProbabilityMeasure Z) (A : Set Z) : (P : Measure Z) A ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt prob_le_one (by simp))
  let bound := fun t : ℝ => Real.exp (kappa * t) - 1 + TVModulus.delta kappa t
  have hbound : Continuous bound := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).add hdelta
  have hbound0 : bound 0 = 0 := by
    simp [bound, hzero]
  have hdelta_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ TVModulus.delta kappa t := by
    unfold TVModulus.delta TVModulus.phi
    refine mul_nonneg (sub_nonneg.mpr hkappa.2) ?_
    split_ifs
    · exact ht
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hkappa.1 ht))) hkappa.1
  have hordered (a b : D) (A : Set Z) (hA : MeasurableSet A) :
      (nu a : Measure Z).real A - (nu b : Measure Z).real A ≤ bound ‖a.val - b.val‖ := by
    have hp := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite (nu b) A), ENNReal.ofReal_ne_top⟩)
      (hprofile a b A hA)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite (nu b) A))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (hdelta_nn _ (norm_nonneg _))] at hp
    change (nu a : Measure Z).real A ≤
      Real.exp (kappa * ‖a.val - b.val‖) * (nu b : Measure Z).real A +
      TVModulus.delta kappa ‖a.val - b.val‖ at hp
    have he := Real.one_le_exp (mul_nonneg hkappa.1 (norm_nonneg (a.val - b.val)))
    have hmul := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := (nu b : Measure Z)) (s := A))
      (sub_nonneg.mpr he)
    dsimp [bound]
    nlinarith only [hp, hmul]
  have hclose (a b : D) (A : Set Z) (hA : MeasurableSet A) :
      |(nu a : Measure Z).real A - (nu b : Measure Z).real A| ≤ bound ‖a.val - b.val‖ := by
    have h := hordered b a A hA
    rw [← dist_eq_norm, dist_comm, dist_eq_norm] at h
    exact abs_le.mpr ⟨by linarith, hordered a b A hA⟩
  have hcauchy (x : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ∀ A : Set Z, MeasurableSet A →
          |(nu (u x m) : Measure Z).real A - (nu (u x n) : Measure Z).real A| ≤ ε := by
    have hb : Tendsto bound (𝓝 0) (𝓝 0) := by
      simpa only [hbound0] using (hbound.continuousAt (x := (0 : ℝ))).tendsto
    have hev := (Metric.tendsto_nhds.mp hb ε hε)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu x) (δ / 2) (by positivity)
    refine ⟨N, fun m n hm hn A hA => (hclose _ _ A hA).trans ?_⟩
    have hd : dist (u x m).val (u x n).val < δ := by
      have ht := dist_triangle (u x m).val x (u x n).val
      rw [dist_comm x (u x n).val] at ht
      linarith [hN m hm, hN n hn]
    have harg : dist (‖(u x m).val - (u x n).val‖) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
      exact hd
    have h := hδb harg
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have hlimit (x : E) := probability_uniform_event_complete_aefc2db0
    (fun n => nu (u x n)) (hcauchy x)
  choose q hq hqUniform using hlimit
  have habs_limit {f : ℕ → ℝ} {b c : ℝ} (hf : Tendsto f atTop (𝓝 b))
      (h0 : Tendsto (fun n => |f n - c|) atTop (𝓝 (0 : ℝ))) : b = c := by
    have h := tendsto_nhds_unique ((hf.sub tendsto_const_nhds).norm) h0
    have h' : |b - c| = 0 := h
    exact sub_eq_zero.mp (by simpa using h')
  have heval (x : E) (A : Set Z) (hA : MeasurableSet A) :
      Tendsto (fun n => (nu (u x n) : Measure Z) A) atTop (𝓝 ((q x : Measure Z) A)) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hq x A hA)
    simpa only [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal (hfinite _ _)] using ht
  have hagree (a : D) : q a.val = nu a := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    have hn : Tendsto (fun n => ‖(u a.val n).val - a.val‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self, norm_zero] using
        ((hu a.val).sub (tendsto_const_nhds (x := a.val))).norm
    have hb := (hbound.tendsto 0).comp hn
    rw [hbound0] at hb
    have hz : Tendsto (fun n => |(nu (u a.val n) : Measure Z).real A -
        (nu a : Measure Z).real A|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => abs_nonneg _) (fun n => hclose (u a.val n) a A hA)
    have he := habs_limit (hq a.val A hA) hz
    simpa only [measureReal_def, ENNReal.ofReal_toReal (hfinite _ _)] using congrArg ENNReal.ofReal he
  have hfull (x y : E) (A : Set Z) (hA : MeasurableSet A) :
      (q x : Measure Z) A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) *
        (q y : Measure Z) A + ENNReal.ofReal (TVModulus.delta kappa ‖x - y‖) := by
    have hn := ((hu x).sub (hu y)).norm
    have hexp : Continuous (fun t : ℝ => ENNReal.ofReal (Real.exp (kappa * t))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hdel : Continuous (fun t : ℝ => ENNReal.ofReal (TVModulus.delta kappa t)) :=
      ENNReal.continuous_ofReal.comp hdelta
    have hm := ENNReal.Tendsto.mul ((hexp.tendsto ‖x - y‖).comp hn)
      (Or.inr (hfinite (q y) A)) (heval y A hA) (Or.inr ENNReal.ofReal_ne_top)
    have hd := (hdel.tendsto ‖x - y‖).comp hn
    exact le_of_tendsto_of_tendsto (heval x A hA) (hm.add hd)
      (Eventually.of_forall fun n => hprofile (u x n) (u y n) A hA)
  have hsharp :=
    PaperProofTasks.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Statlib.Imported.paper_7cfdf1f611e34dd5ac39c225b10f48bb
      kappa hkappa q hfull
  have htv (x : E) : Tendsto (fun y : E => TVModulus.distance (q y) (q x)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E => TVModulus.omega kappa ‖y - x‖) :=
      homega.comp ((continuous_id.sub continuous_const).norm)
    have h0 : Tendsto (fun y : E => TVModulus.omega kappa ‖y - x‖) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, norm_zero, homega0] using hc.tendsto x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun y => hnn (q y) (q x)) (fun y => hsharp y x)
  have hfromTV (p : E → ProbabilityMeasure Z) (x : E)
      (ht : Tendsto (fun y => TVModulus.distance (p y) (p x)) (𝓝 x) (𝓝 0))
      (A : Set Z) (hA : MeasurableSet A) :
      Tendsto (fun y => (p y : Measure Z).real A) (𝓝 x) (𝓝 ((p x : Measure Z).real A)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with y hy
    rw [Real.dist_eq]
    exact (habs (p y) (p x) A hA).trans_lt hy
  have hmeas : Measurable (fun x => (q x : Measure Z)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hc : Continuous (fun x => (q x : Measure Z).real A) :=
      continuous_iff_continuousAt.mpr (fun x => hfromTV q x (htv x) A hA)
    have hm := (ENNReal.continuous_ofReal.comp hc).measurable
    simpa only [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal (hfinite _ _)] using hm
  let ker : Kernel E Z := ⟨fun x => (q x : Measure Z), hmeas⟩
  have hker : IsMarkovKernel ker := ⟨fun x => (q x).property⟩
  let K : {L : Kernel E Z // IsMarkovKernel L} := ⟨ker, hker⟩
  refine ⟨K, hagree, htv, hfull, hsharp, ?_⟩
  intro L hL hLt
  letI : IsMarkovKernel L.val := L.property
  let p : E → ProbabilityMeasure Z := fun x => ⟨L.val x, inferInstance⟩
  apply Subtype.ext
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro A hA
  have hev := (hfromTV p x (hLt x) A hA).comp (hu x)
  have hev' : Tendsto (fun n => (nu (u x n) : Measure Z).real A) atTop
      (𝓝 ((p x : Measure Z).real A)) := by
    refine hev.congr' (Eventually.of_forall fun n => ?_)
    change (p ((u x n).val) : Measure Z).real A = (nu (u x n) : Measure Z).real A
    rw [show p ((u x n).val) = nu (u x n) from hL (u x n)]
  have he := tendsto_nhds_unique hev' (hq x A hA)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (hfinite _ _)] using congrArg ENNReal.ofReal he
  /- @proof-region region.target-node.session.74e70c0f2d074f3b end -/

end Statlib.Imported

