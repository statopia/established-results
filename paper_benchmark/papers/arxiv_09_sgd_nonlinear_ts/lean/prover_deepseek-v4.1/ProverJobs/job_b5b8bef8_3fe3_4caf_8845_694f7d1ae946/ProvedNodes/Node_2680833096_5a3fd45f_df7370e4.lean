import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1870539028_5be49c40_a1b9ffd2
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2357758723_3f793493_0d760080

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem stationary_and_forward_weak_from_reversed_limit_5a3fd45f : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (G : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (θs : Vec d)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => G θs x) (ENNReal.ofReal p) dataDist < ⊤)
    (γ : ℝ) (hγ : 0 < γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate G γ x θ - sgdUpdate G γ x θ')
        (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (Blim : Ω → Vec d)
    (hBlim_meas : AEMeasurable Blim μΩ)
    (hB_conv : ∀ θ : Vec d,
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω =>
          sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω - Blim ω)
          (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞))),
    IsProbabilityMeasure (Measure.map Blim μΩ) ∧
    IsStationary dataDist G γ (Measure.map Blim μΩ) ∧
    (∀ θ0 : Vec d,
      WeakConvergesToMeasure μΩ
        (fun k => sgdIter G γ X θ0 k)
        (Measure.map Blim μΩ)) := by
  /- @proof-region region.target-node.session.e43b767a33c0151d begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law G hG_meas θs p hp hp_moment γ hγ r hr0 hr1 hcontr Blim hBlim_meas hB_conv
  classical
  have hπ_prob : IsProbabilityMeasure (Measure.map Blim μΩ) := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hBlim_meas MeasurableSet.univ]
    simp
  have hB_conv_neg : ∀ θ : Vec d,
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω =>
          Blim ω - sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω)
          (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    intro θ
    have hneg : (fun n : ℕ =>
        eLpNorm (fun ω : Ω =>
          Blim ω - sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω)
          (ENNReal.ofReal p) μΩ) =
        (fun n : ℕ =>
          eLpNorm (fun ω : Ω =>
            sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω - Blim ω)
            (ENNReal.ofReal p) μΩ) := by
      funext n
      have hsub : (fun ω : Ω =>
          Blim ω - sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω) =
          -(fun ω : Ω =>
            sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω - Blim ω) := by
        funext ω
        exact (neg_sub (sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω) (Blim ω)).symm
      rw [hsub, MeasureTheory.eLpNorm_neg]
    rw [hneg]
    exact hB_conv θ
  let C : ℕ → ℕ → Ω → Vec d → Vec d :=
    fun s n ω =>
      Nat.rec (motive := fun _ => Vec d → Vec d) id
        (fun k acc => fun θ' => acc (sgdUpdate G γ (X (s + k) ω) θ')) n
  have hC_append : ∀ (n s : ℕ) (ω : Ω) (θ : Vec d),
      C s (n + 1) ω θ =
        sgdUpdate G γ (X s ω) (C (s + 1) n ω θ) := by
    intro n
    induction n with
    | zero =>
        intro s ω θ
        rfl
    | succ n ih =>
        intro s ω θ
        change C s (n + 1) ω (sgdUpdate G γ (X (s + (n + 1)) ω) θ) =
          sgdUpdate G γ (X s ω) (C (s + 1) (n + 1) ω θ)
        rw [ih s ω (sgdUpdate G γ (X (s + (n + 1)) ω) θ)]
        have hidx : s + (n + 1) = (s + 1) + n := by omega
        rw [hidx]
  have hC_sgd : ∀ (n s : ℕ) (θ : Vec d) (ω : Ω),
      C s n ω θ =
        sgdIter G γ (fun j ω' => X (s + n - j) ω') θ n ω := by
    intro n
    induction n with
    | zero =>
        intro s θ ω
        rfl
    | succ n ih =>
        intro s θ ω
        change C s n ω (sgdUpdate G γ (X (s + n) ω) θ) =
          sgdUpdate G γ (X (s + (n + 1) - (n + 1)) ω)
            (sgdIter G γ (fun j ω' => X (s + (n + 1) - j) ω') θ n ω)
        have houter : s + (n + 1) - (n + 1) = s := by omega
        rw [houter]
        have hY : (fun j ω' => X (s + (n + 1) - j) ω') =
            (fun j ω' => X ((s + 1) + n - j) ω') := by
          have hs : s + (n + 1) = (s + 1) + n := by omega
          rw [hs]
        rw [hY]
        rw [← ih (s + 1) θ ω]
        exact hC_append n s ω θ
  have hB_conv_fold : ∀ θ : Vec d,
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω =>
          (Nat.rec (motive := fun _ => Vec d → Vec d) id
            (fun k acc => fun θ' => acc (sgdUpdate G γ (X k ω) θ')) n) θ
            - Blim ω)
          (ENNReal.ofReal p) μΩ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    intro θ
    convert hB_conv θ using 1
    · ext n
      apply MeasureTheory.eLpNorm_congr_ae
      filter_upwards with ω
      have h1 : C 0 n ω θ =
          sgdIter G γ (fun j ω' => X (n - j) ω') θ n ω := by
        simpa only [Nat.zero_add] using hC_sgd n 0 θ ω
      have h2 : C 0 n ω θ =
          (Nat.rec (motive := fun _ => Vec d → Vec d) id
            (fun k acc => fun θ' => acc (sgdUpdate G γ (X k ω) θ')) n) θ := by
        simp only [C, Nat.zero_add]
      have hrec : (Nat.rec (motive := fun _ => Vec d → Vec d) id
            (fun k acc => fun θ' => acc (sgdUpdate G γ (X k ω) θ')) n) θ =
          sgdIter G γ (fun j ω' => X (n - j) ω') θ n ω := h2.symm.trans h1
      rw [hrec]
  have hfix : pushForwardStep dataDist G γ (Measure.map Blim μΩ) =
      Measure.map Blim μΩ :=
    sgd_law_fixed_point_from_reversed_lp_limit_3f793493 (d := d) (𝒳 := 𝒳) (Ω := Ω)
      hd dataDist μΩ X hX_indep hX_meas hX_law G hG_meas θs p hp hp_moment
      γ hγ r hr0 hr1 hcontr Blim hBlim_meas hB_conv_fold
  have hweak : ∀ θ0 : Vec d,
      WeakConvergesToMeasure μΩ (fun k => sgdIter G γ X θ0 k)
        (Measure.map Blim μΩ) := by
    intro θ0
    exact forward_sgd_iter_weak_convergence_from_reversed_5be49c40
      (d := d) (𝒳 := 𝒳) (Ω := Ω)
      hd dataDist μΩ X hX_indep hX_meas hX_law G hG_meas γ p hp
      Blim hBlim_meas hB_conv_neg θ0
  exact ⟨hπ_prob, ⟨hπ_prob, hfix⟩, hweak⟩
  /- @proof-region region.target-node.session.e43b767a33c0151d end -/

end Statlib.Imported

