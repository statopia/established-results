import Lean
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Vocabulary
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Base
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.ProvedNodes.Node_1106694203_9c5f4563_cb4fccba
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.ProvedNodes.Node_3036236313_3df8132f_61b03770

namespace PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions
open ScorePartitions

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions

set_option autoImplicit false in
theorem exhaustive_conditional_scores_l2_65b965a7 : ∀ {X : Type*} [m : MeasurableSpace X] (P0 : Measure X) [IsProbabilityMeasure P0]
    (G : Filtration ℕ m) (hG : (⨆ j : ℕ, G j) = m)
    {p : ℕ} (s : X → Vec p) (hs : Measurable s) (hsL2 : MemLp s 2 P0),
    Tendsto (fun j : ℕ => eLpNorm (fun x : X => condExp (G j) P0 s x - s x) 2 P0)
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.a0a1e135366b7de9 begin -/
  intro X m P0 hP G hG p s hs hsL2
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsI : Integrable s P0 := hsL2.integrable htwo
  have hscalar (f : X → ℝ) (hf : Measurable f) (hf₂ : MemLp f 2 P0) :
      Tendsto (fun j : ℕ => eLpNorm (fun x => condExp (G j) P0 f x - f x) 2 P0)
        atTop (𝓝 0) := by
    have hfI := hf₂.integrable htwo
    have hmom : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j : ℕ,
        (∫⁻ x, ENNReal.ofReal (|condExp (G j) P0 f x| ^ (2 : ℝ)) ∂P0) ≤ C := by
      refine ⟨eLpNorm f 2 P0 ^ (2 : ℝ),
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf₂.eLpNorm_lt_top.ne, ?_⟩
      intro j
      calc
        (∫⁻ x, ENNReal.ofReal (|condExp (G j) P0 f x| ^ (2 : ℝ)) ∂P0) =
            ∫⁻ x, ‖condExp (G j) P0 f x‖ₑ ^ (2 : ℝ) ∂P0 := by
          simp only [Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
        _ = eLpNorm (condExp (G j) P0 f) 2 P0 ^ (2 : ℝ) := by
          rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
            eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
            ENNReal.toReal_ofNat]
        _ ≤ eLpNorm f 2 P0 ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow eLpNorm_condExp_le (by norm_num)
    obtain ⟨Y, _, hYa, hY₂⟩ := statopia_math_node_1106694203_9c5f4563 P0 G
      (fun j => condExp (G j) P0 f) (martingale_condExp f G P0) 2 (by norm_num) hmom
    have heq : condExp (⨆ j : ℕ, G j) P0 f = f := by
      rw [hG]
      exact condExp_of_stronglyMeasurable le_rfl hf.stronglyMeasurable hfI
    have hfa := (statopia_math_node_3036236313_3df8132f P0 G f hf hfI).1
    change (∀ᵐ x ∂P0, Tendsto (fun j : ℕ => condExp (G j) P0 f x) atTop
      (𝓝 (condExp (⨆ j : ℕ, G j) P0 f x))) at hfa
    rw [heq] at hfa
    have hYf : Y =ᵐ[P0] f := by
      filter_upwards [hYa, hfa] with x hx hy
      exact tendsto_nhds_unique hx hy
    have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h₂] at hY₂
    convert hY₂ using 1
    ext j
    apply eLpNorm_congr_ae
    filter_upwards [hYf] with x hx
    simp only [hx]
  let d (j : ℕ) (x : X) : Vec p := condExp (G j) P0 s x - s x
  let c (i : Fin p) (j : ℕ) (x : X) : ℝ := EuclideanSpace.proj i (d j x)
  have hc (i : Fin p) : Tendsto (fun j => eLpNorm (c i j) 2 P0) atTop (𝓝 0) := by
    let T : Vec p →L[ℝ] ℝ := EuclideanSpace.proj i
    let f : X → ℝ := T ∘ s
    have hf : Measurable f := T.continuous.measurable.comp hs
    have hf₂ : MemLp f 2 P0 := by
      apply hsL2.mono hf.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (s x) i
    have ht := hscalar f hf hf₂
    convert ht using 1
    ext j
    apply eLpNorm_congr_ae
    have hcomm : T ∘ condExp (G j) P0 s =ᵐ[P0] condExp (G j) P0 f :=
      ContinuousLinearMap.comp_condExp_comm (m := G j) hsI T
    filter_upwards [hcomm] with x hx
    change T (condExp (G j) P0 s x - s x) = condExp (G j) P0 f x - T (s x)
    rw [map_sub]
    exact congrArg (fun z : ℝ => z - T (s x)) hx
  let v (i : Fin p) (j : ℕ) (x : X) : Vec p := EuclideanSpace.single i (c i j x)
  have hv (i : Fin p) (j : ℕ) : AEStronglyMeasurable (v i j) P0 := by
    have hd : Measurable (d j) := by
      have h : StronglyMeasurable (condExp (G j) P0 s) :=
        stronglyMeasurable_condExp.mono (G.le j)
      exact h.measurable.sub hs
    have hsingle : Continuous (EuclideanSpace.single i : ℝ → Vec p) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).comp
        (continuous_single (A := fun _ : Fin p => ℝ) i)
    exact (hsingle.measurable.comp ((EuclideanSpace.proj i).continuous.measurable.comp hd)).aestronglyMeasurable
  have hnorm (i : Fin p) (j : ℕ) : eLpNorm (v i j) 2 P0 = eLpNorm (c i j) 2 P0 := by
    have hh (x : X) : ‖v i j x‖ = ‖c i j x‖ := EuclideanSpace.norm_single i _
    exact le_antisymm (eLpNorm_mono fun x => (hh x).le) (eLpNorm_mono fun x => (hh x).ge)
  have hdecomp (j : ℕ) : (∑ i : Fin p, v i j) = d j := by
    funext x
    rw [Finset.sum_apply]
    apply PiLp.ext
    intro i
    change EuclideanSpace.proj i (∑ k : Fin p, v k j x) = c i j x
    rw [map_sum]
    have hh (k : Fin p) : EuclideanSpace.proj i (v k j x) =
        if i = k then c k j x else 0 := EuclideanSpace.single_apply k _ i
    simp [hh]
  have hbound (j : ℕ) : eLpNorm (d j) 2 P0 ≤ ∑ i : Fin p, eLpNorm (c i j) 2 P0 := by
    rw [← hdecomp j]
    calc
      _ ≤ ∑ i : Fin p, eLpNorm (v i j) 2 P0 :=
        eLpNorm_sum_le (fun i _ => hv i j) htwo
      _ = _ := by simp only [hnorm]
  change Tendsto (fun j => eLpNorm (d j) 2 P0) atTop (𝓝 0)
  have hsum (I : Finset (Fin p)) :
      Tendsto (fun j => ∑ i ∈ I, eLpNorm (c i j) 2 P0) atTop (𝓝 0) := by
    induction I using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    | insert i I hi hI =>
      have ha : Continuous (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2) := by fun_prop
      have ht := (ha.tendsto (0, 0)).comp ((hc i).prodMk_nhds hI)
      simpa [Finset.sum_insert hi, Function.comp_def] using ht
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hsum Finset.univ) ε hε] with j hj
  exact (hbound j).trans hj
  /- @proof-region region.target-node.session.a0a1e135366b7de9 end -/

end Statlib.Imported

