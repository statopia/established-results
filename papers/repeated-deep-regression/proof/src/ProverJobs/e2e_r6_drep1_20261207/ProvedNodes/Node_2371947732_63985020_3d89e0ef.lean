import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2371947732_63985020 : ∀ {Ωs : Type*} [MeasurableSpace Ωs] (Px : Measure Ωs)
    (𝓕 : FunctionClass Ωs) (f0 : Ωs → ℝ) (b1 rstar : ℝ) (φ : ℝ → ℝ)
    {n m : ℕ} {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp)
    (hμ : IsProbabilityMeasure μ) (X : Ωp → Fin n → Fin m → Ωs),
    (∀ ρ : ℝ,
      localizedRademacherExpectation μ Px 𝓕 f0 ρ X
        = ⨆ Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
            ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool,
                (if h : Fs.1.Nonempty then
                  Fs.1.sup' h (fun f =>
                    |((n : ℝ) * (m : ℝ))⁻¹ *
                      ∑ i : Fin n, ∑ j : Fin m,
                        repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
                else 0)) ∂μ) ∧
    (IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X →
      IsSubRootFrom φ rstar ∧ φ rstar ≤ rstar ∧
        ∀ r : ℝ, rstar ≤ r →
          b1⁻¹ * (⨆ Fs : {Fs : Finset (Ωs → ℝ) //
                ∀ f ∈ Fs, f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ b1 ^ 2 * r},
              ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ∑ σ : Fin n → Fin m → Bool,
                  (if h : Fs.1.Nonempty then
                    Fs.1.sup' h (fun f =>
                      |((n : ℝ) * (m : ℝ))⁻¹ *
                        ∑ i : Fin n, ∑ j : Fin m,
                          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
                  else 0)) ∂μ) ≤ φ r) := by
  /- @proof-region region.target-node.session.03cfc11968bbb4fe begin -/
  intro Ωs _ Px 𝓕 f0 b1 rstar φ n m Ωp _ μ hμ X
  classical
  have hid : ∀ ρ : ℝ,
      localizedRademacherExpectation μ Px 𝓕 f0 ρ X
        = ⨆ Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
            ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool,
                (if h : Fs.1.Nonempty then
                  Fs.1.sup' h (fun f =>
                    |((n : ℝ) * (m : ℝ))⁻¹ *
                      ∑ i : Fin n, ∑ j : Fin m,
                        repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
                else 0)) ∂μ := by
    intro ρ
    classical
    set emb : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} ↪ (Ωs → ℝ) :=
      Function.Embedding.subtype (fun f : Ωs → ℝ => f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ) with hemb
    have key : ∀ (s : Finset {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})
        (Fs : Finset (Ωs → ℝ)), s.map emb = Fs → ∀ ω : Ωp,
        localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s
          = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              (if h : Fs.Nonempty then
                Fs.sup' h (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ i : Fin n, ∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
              else 0) := by
      intro s Fs hFs ω
      subst hFs
      unfold localizedRademacherFiniteAverage
      by_cases hs : s.Nonempty
      · have hs' : (s.map emb).Nonempty := Finset.map_nonempty.mpr hs
        simp only [dif_pos hs, dif_pos hs']
        congr 1
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          intro x hx
          rw [Finset.le_sup'_iff]
          exact ⟨emb x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, le_rfl⟩
        · rw [Finset.sup'_le_iff]
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          rw [Finset.le_sup'_iff]
          exact ⟨x, hx, le_rfl⟩
      · have hs' : ¬ (s.map emb).Nonempty := fun hh => hs (Finset.map_nonempty.mp hh)
        simp only [dif_neg hs, dif_neg hs']
    unfold localizedRademacherExpectation
    rw [← sSup_range, ← sSup_range]
    congr 1
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨⟨s.map emb, ?_⟩, ?_⟩
      · rintro f hf
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hf
        exact x.2
      · exact (integral_congr_ae (Filter.Eventually.of_forall (key s (s.map emb) rfl))).symm
    · rintro ⟨⟨Fs, hFs⟩, rfl⟩
      let e : {x : Ωs → ℝ // x ∈ Fs} ↪ {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} :=
        ⟨fun x : {x : Ωs → ℝ // x ∈ Fs} => ⟨x.1, hFs x.1 x.2⟩,
          fun x y hxy => Subtype.ext
            (congrArg (fun z : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} => z.1) hxy)⟩
      have hmap : (Fs.attach.map e).map emb = Fs := by
        ext y
        constructor
        · intro hy
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hz
          rw [← hzy]
          exact a.2
        · intro hy
          exact Finset.mem_map.mpr ⟨e ⟨y, hy⟩, Finset.mem_map.mpr ⟨⟨y, hy⟩, by simp, rfl⟩, rfl⟩
      exact ⟨Fs.attach.map e, integral_congr_ae (Filter.Eventually.of_forall (key _ Fs hmap))⟩
  refine ⟨hid, ?_⟩
  intro hfix
  obtain ⟨-, -, hsub, hφr, hineq⟩ := hfix
  refine ⟨hsub, hφr, ?_⟩
  intro r hr
  rw [← hid (b1 ^ 2 * r)]
  exact hineq r hr
  /- @proof-region region.target-node.session.03cfc11968bbb4fe end -/

end

end Statlib.Imported

