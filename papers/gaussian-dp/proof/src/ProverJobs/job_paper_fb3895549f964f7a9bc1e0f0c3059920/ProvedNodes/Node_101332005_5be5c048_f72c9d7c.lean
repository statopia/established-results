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
theorem finite_measure_cdf_left_lim_eq_measure_real_lt_5be5c048 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (t : ℝ),
    Tendsto (fun s : ℝ => μ.real {ω : Ω | X ω ≤ s}) (𝓝[<] t)
      (𝓝 (μ.real {ω : Ω | X ω < t})) := by
  /- @proof-region region.target-node.session.2558bf6d6d775769 begin -/
  intro Ω mΩ μ hμ X hX t
  haveI : MeasurableSpace Ω := mΩ
  haveI : IsFiniteMeasure μ := hμ
  classical
  let F : ℝ → ℝ := fun s => μ.real {ω : Ω | X ω ≤ s}
  let L : ℝ := μ.real {ω : Ω | X ω < t}
  have hmono : Monotone F := by
    intro a b hab
    dsimp [F]
    apply measureReal_mono
    · intro ω hω
      exact le_trans hω hab
    · exact measure_ne_top μ _
  have hleft : ∀ s < t, F s ≤ L := by
    intro s hs
    dsimp [F, L]
    apply measureReal_mono
    · intro ω hω
      exact lt_of_le_of_lt hω hs
    · exact measure_ne_top μ _
  let s : ℕ → ℝ := fun n => t - 1 / ((n : ℝ) + 1)
  let A : ℕ → Set Ω := fun n => {ω : Ω | X ω ≤ s n}
  have hAs : Monotone A := by
    intro m n hmn ω hω
    dsimp [A, s] at hω ⊢
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hmn
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrec : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos hmn'
    linarith
  have hUnion : (⋃ n : ℕ, A n) = {ω : Ω | X ω < t} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      dsimp [A, s] at hn ⊢
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hω
      have hd : 0 < t - X ω := sub_pos.2 hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      apply Set.mem_iUnion.2
      refine ⟨n, ?_⟩
      dsimp [A, s]
      linarith
  have hμtend : Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
    tendsto_measure_iUnion_atTop hAs
  have hseq : Tendsto (fun n => F (s n)) atTop (𝓝 L) := by
    have hreal : Tendsto (fun n => (μ (A n)).toReal) atTop
        (𝓝 (μ (⋃ n, A n)).toReal) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hμtend
    simpa [F, L, A, hUnion, Measure.real_def] using hreal
  change Tendsto F (𝓝[<] t) (𝓝 L)
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : ∀ᶠ n in atTop, a < F (s n) :=
      (tendsto_order.mp hseq).1 a ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha'
    have hsNlt : s N < t := by
      dsimp [s]
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    have hEventNhd : ∀ᶠ x in 𝓝 t, s N < x := Ioi_mem_nhds hsNlt
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hEventNhd] with x hx _
    exact lt_of_lt_of_le (hN N le_rfl) (hmono (le_of_lt hx))
  · intro b hb
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards with x hx
    exact lt_of_le_of_lt (hleft x hx) hb
  /- @proof-region region.target-node.session.2558bf6d6d775769 end -/

end Statlib.Imported

