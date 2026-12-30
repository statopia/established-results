import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem convex_continuous_ae_differentiable_ioo_08a6e720 : ∀ (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1)),
    volume {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ DifferentiableAt ℝ f x} = 0 := by
  /- @proof-region region.target-node.session.d417216de7efc229 begin -/
  intro f hconv hcont
  let I : ℕ → Set ℝ := fun n =>
    Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))
  have hconv_open : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) f := by
    refine ⟨convex_Ioo 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hconv.2 (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) ha hb hab
  have hcont_open : ContinuousOn f (Set.Ioo (0 : ℝ) 1) :=
    hcont.mono Set.Ioo_subset_Icc_self
  have hloc : LocallyLipschitzOn (Set.Ioo (0 : ℝ) 1) f :=
    (ConvexOn.locallyLipschitzOn_iff_continuousOn isOpen_Ioo hconv_open).2 hcont_open
  have hI_subset : ∀ n, I n ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro n x hx
    have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hpos : 0 < 1 / ((n : ℝ) + 3) := one_div_pos.mpr hden
    have hupper : (1 : ℝ) - 1 / ((n : ℝ) + 3) < 1 := by linarith
    exact ⟨lt_of_lt_of_le hpos hx.1, lt_of_le_of_lt hx.2 hupper⟩
  have hI_lip : ∀ n, ∃ K : NNReal, LipschitzOnWith K f (I n) := by
    intro n
    have hlocI : LocallyLipschitzOn (I n) f := hloc.mono (hI_subset n)
    exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hlocI
  have hE_null : ∀ n, volume {x : ℝ | x ∈ I n ∧ ¬ DifferentiableWithinAt ℝ f (I n) x} = 0 := by
    intro n
    obtain ⟨K, hK⟩ := hI_lip n
    have hmeas : MeasurableSet (I n) := measurableSet_Icc
    have hae : ∀ᵐ x ∂volume.restrict (I n), DifferentiableWithinAt ℝ f (I n) x :=
      hK.ae_differentiableWithinAt hmeas
    have hae' : ∀ᵐ x ∂volume, x ∈ I n → DifferentiableWithinAt ℝ f (I n) x :=
      (MeasureTheory.ae_restrict_iff' hmeas).1 hae
    have hzero := (MeasureTheory.ae_iff).1 hae'
    simpa only [_root_.not_imp] using hzero
  have hcover : {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ DifferentiableAt ℝ f x} ⊆
      ⋃ n, {x : ℝ | x ∈ I n ∧ ¬ DifferentiableWithinAt ℝ f (I n) x} := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx.1.1
    have hx1 : x < (1 : ℝ) := hx.1.2
    let δ : ℝ := min x (1 - x)
    have hδpos : 0 < δ := lt_min hx0 (sub_pos.mpr hx1)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hinv_lt : 1 / δ < (n : ℝ) + 3 := by linarith
    have hmul : (1 : ℝ) < δ * ((n : ℝ) + 3) := by
      have hm := mul_lt_mul_of_pos_left hinv_lt hδpos
      field_simp [δ, hδpos.ne'] at hm
      linarith
    have hltδ : 1 / ((n : ℝ) + 3) < δ := (div_lt_iff₀ hden).2 hmul
    have hltx : 1 / ((n : ℝ) + 3) < x := lt_of_lt_of_le hltδ (min_le_left _ _)
    have hlt1x : 1 / ((n : ℝ) + 3) < 1 - x := lt_of_lt_of_le hltδ (min_le_right _ _)
    have hltx_upper : x < 1 - 1 / ((n : ℝ) + 3) := by linarith
    have hxI : x ∈ I n := ⟨le_of_lt hltx, le_of_lt hltx_upper⟩
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    refine ⟨hxI, ?_⟩
    intro hdiffWithin
    have hI_nhds : I n ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hltx, hltx_upper⟩) Set.Ioo_subset_Icc_self
    exact hx.2 (hdiffWithin.differentiableAt hI_nhds)
  have hUnion_null : volume (⋃ n, {x : ℝ | x ∈ I n ∧ ¬ DifferentiableWithinAt ℝ f (I n) x}) = 0 := by
    exact measure_iUnion_null hE_null
  exact measure_mono_null hcover hUnion_null
  /- @proof-region region.target-node.session.d417216de7efc229 end -/

end Statlib.Imported

