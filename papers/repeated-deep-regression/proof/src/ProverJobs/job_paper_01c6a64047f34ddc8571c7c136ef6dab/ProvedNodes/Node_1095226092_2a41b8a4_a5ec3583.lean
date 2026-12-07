import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_1960230693_571483dc_ab206acd
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_3021961334_5dddade9_61dd96b1
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1095226092_2a41b8a4 : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (Px : Measure Ωs) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (𝓕 : FunctionClass Ωs)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (rstar : ℝ) (hrstar : 0 < rstar)
    (φ : ℝ → ℝ) (hφ : IsSubRootFrom φ rstar)
    (hfix : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ (T : Finset (Ωs → ℝ)), T.Nonempty →
        (∀ g ∈ T, Measurable g) →
        (∀ g ∈ T, g ∈ 𝓕) →
        (∀ g ∈ T, integratedSquaredError Px g f0 ≤ ρ') →
        (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              ⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|) ∂μ)
          ≤ b1 * φ (ρ' / b1 ^ 2))
    (ρ : ℝ) (hρ : b1 ^ 2 * rstar ≤ ρ)
    (S : Finset (Ωs → ℝ))
    (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_mem : ∀ f ∈ S, f ∈ 𝓕)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1)
    (hS_err : ∀ f ∈ S, integratedSquaredError Px f f0 ≤ ρ),
    (∫ ω, (⨆ f ∈ S, |integratedSquaredError Px f f0 -
            ((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) ∂μ)
      ≤ 16 * b1 ^ 2 * φ (ρ / b1 ^ 2) := by
  /- @proof-region region.target-node.session.9618280511feda41 begin -/
  classical
  intro Ωs _ Ωp _ μ _ Px _ n m hn hm X hX_meas hX_indep hX_law 𝓕 f0 hf0_meas b1 hb1 hf0_bound
    rstar hrstar φ hφ hfix ρ hρ S hS_meas hS_mem hS_bound hS_err
  have hb1sq : (0 : ℝ) < b1 ^ 2 := by positivity
  have hρ' : rstar ≤ ρ / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    linarith [hρ]
  have hφnn : 0 ≤ φ (ρ / b1 ^ 2) := by
    have hsqrt : 0 < Real.sqrt (ρ / b1 ^ 2) := Real.sqrt_pos.mpr (lt_of_lt_of_le hrstar hρ')
    have h := hφ.1 _ hρ'
    rcases div_nonneg_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · linarith
  by_cases hS : S.Nonempty
  · have hbridge : ∀ (e : (Ωs → ℝ) → ℝ),
        ((S.sup (fun f => Real.nnabs (e f)) : ℝ≥0) : ℝ) = ⨆ f ∈ S, |e f| := by
      intro e
      obtain ⟨g, hg, hgsup⟩ := Finset.exists_mem_eq_sup S hS (fun f => Real.nnabs (e f))
      have hXg : ((S.sup (fun f => Real.nnabs (e f)) : ℝ≥0) : ℝ) = |e g| := by
        simp only [hgsup, Real.coe_nnabs]
      have hX0 : (0 : ℝ) ≤ ((S.sup (fun f => Real.nnabs (e f)) : ℝ≥0) : ℝ) := by
        rw [hXg]
        exact abs_nonneg _
      have hmem : ∀ f ∈ S, |e f| ≤ ((S.sup (fun f => Real.nnabs (e f)) : ℝ≥0) : ℝ) := by
        intro f hf
        rw [← Real.coe_nnabs (e f)]
        have h := Finset.le_sup (s := S) (f := fun f => Real.nnabs (e f)) hf
        exact_mod_cast h
      refine le_antisymm ?_ ?_
      · rw [hXg]
        have h1 : |e g| ≤ ⨆ (_ : g ∈ S), |e g| :=
          le_ciSup (f := fun _ : (g ∈ S) => |e g|) ⟨|e g|, by
            rintro _ ⟨h, rfl⟩
            exact le_rfl⟩ hg
        have h2 : (⨆ (_ : g ∈ S), |e g|) ≤ ⨆ f : Ωs → ℝ, ⨆ (_ : f ∈ S), |e f| :=
          le_ciSup (f := fun f : Ωs → ℝ => ⨆ (_ : f ∈ S), |e f|)
            ⟨((S.sup (fun f => Real.nnabs (e f)) : ℝ≥0) : ℝ), by
              rintro _ ⟨f, rfl⟩
              exact Real.iSup_le (fun hf => hmem f hf) hX0⟩ g
        exact le_trans h1 h2
      · exact Real.iSup_le (fun f => Real.iSup_le (fun hf => hmem f hf) hX0) hX0
    set Q : Ωp → ℝ := fun ω => ((S.sup (fun f : Ωs → ℝ => Real.nnabs ((∫ x, (f x - f0 x) ^ 2 ∂Px) -
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ) with hQ
    set R : Ωp → ℝ := fun ω => ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool, ((S.sup (fun f : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ)) with hR
    set Sq : Ωp → ℝ := fun ω => ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|) with hSq
    set Lin : Ωp → ℝ := fun ω => ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool, ⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|) with hLin
    have hA' : ∫ ω, Q ω ∂μ ≤ 2 * ∫ ω, R ω ∂μ :=
      statopia_math_node_1960230693_571483dc μ (by infer_instance) Px (by infer_instance) n m hn hm
        X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
    have hB' : ∫ ω, Sq ω ∂μ ≤ 8 * b1 * ∫ ω, Lin ω ∂μ :=
      statopia_math_node_3021961334_5dddade9 μ n m hn hm X hX_meas b1 hb1 f0 hf0_meas hf0_bound
        S hS_meas hS_bound
    have hfixS' : ∫ ω, Lin ω ∂μ ≤ b1 * φ (ρ / b1 ^ 2) :=
      hfix ρ hρ S hS hS_meas hS_mem hS_err
    have hRS : R = Sq := by
      funext ω
      show ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
          ((S.sup (fun f : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ))
        = ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
          ⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|)
      congr 1
      exact Finset.sum_congr rfl (fun σ _ => hbridge (fun f : Ωs → ℝ => ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2))
    calc (∫ ω, ⨆ f ∈ S, |integratedSquaredError Px f f0 - ((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2| ∂μ)
        = ∫ ω, Q ω ∂μ := by
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall (fun ω => (hbridge (fun f : Ωs → ℝ =>
            (∫ x, (f x - f0 x) ^ 2 ∂Px) - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (f (X ω i j) - f0 (X ω i j)) ^ 2)).symm)
      _ ≤ 2 * ∫ ω, R ω ∂μ := hA'
      _ = 2 * ∫ ω, Sq ω ∂μ := by rw [hRS]
      _ ≤ 2 * (8 * b1 * ∫ ω, Lin ω ∂μ) := mul_le_mul_of_nonneg_left hB' (by norm_num)
      _ ≤ 2 * (8 * b1 * (b1 * φ (ρ / b1 ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfixS' (by linarith)) (by norm_num)
      _ = 16 * b1 ^ 2 * φ (ρ / b1 ^ 2) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hzero : ∀ ω, (⨆ f ∈ (∅ : Finset (Ωs → ℝ)), |integratedSquaredError Px f f0 -
            ((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) = 0 := by
      intro ω
      simp
    simp only [hzero, MeasureTheory.integral_zero]
    have h16 : (0 : ℝ) ≤ 16 * b1 ^ 2 * φ (ρ / b1 ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hb1sq)) hφnn
    linarith
  /- @proof-region region.target-node.session.9618280511feda41 end -/

end
end Statlib.Imported

