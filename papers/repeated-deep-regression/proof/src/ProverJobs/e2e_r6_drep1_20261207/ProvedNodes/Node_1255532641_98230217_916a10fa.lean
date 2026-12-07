import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_3af2af7736d446499f65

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
theorem statopia_math_node_1255532641_98230217 : ∃ c801 c802 : ℝ,
      (1 / 2 : ℝ) ≤ c801 ∧ 0 < c802 ∧
        ∀ (d : ℕ) (Ωs : Set (Fin d → ℝ)),
          Ωs ⊆ unitCubeSet d →
          MeasurableSet Ωs →
          ∀ (Px : Measure Ωs), IsProbabilityMeasure Px →
            Px ≪ Measure.comap (Subtype.val : Ωs → (Fin d → ℝ))
                    ((volume : Measure (Fin d → ℝ)).restrict Ωs) →
            ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
              ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp), IsProbabilityMeasure μ →
                ∀ (f0 : Ωs → ℝ) (𝓕 : FunctionClass Ωs) (b1 b2 b3 rstar : ℝ) (φ : ℝ → ℝ)
                  (X : Ωp → Fin n → Fin m → Ωs) (U : Ωp → Fin n → Ωs → ℝ)
                  (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ)
                  (fhat : Ωp → Ωs → ℝ),
                  RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0 →
                  SupNormBoundAssumption 𝓕 f0 b1 →
                  IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X →
                  IsEmpiricalRiskMinimizer Y X 𝓕 fhat →
                  Measurable f0 →
                  IsMeasurableClass 𝓕 →
                  HasCountablePointwiseDenseSubclass 𝓕 →
                  Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ →
                  Measurable (fun p : Ωp × Ωs => fhat p.1 p.2) →
                  ∀ t : ℝ, 0 ≤ t →
                    1 - Real.exp (-t) ≤
                      μ.real {ω |
                        abs ((∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) -
                          (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                            (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2))
                        ≤ (1 / 2) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
                          + c801 * b1 ^ 2 * rstar
                          + c802 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))} := by
  /- @proof-region region.target-node.session.d56e1c5df29811e5 begin -/
  obtain ⟨c801, c802, hc801, hc802, hmain⟩ :=
    PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.paper_01c6a64047f34ddc8571c7c136ef6dab
  refine ⟨c801, c802, hc801, hc802, ?_⟩
  intro d Ωs hΩs hΩmeas Px hPx hPxac n m hn hm Ωp inst μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y
    fhat hmodel hsup hfix herm hf0 hclass hdense hint hjoint t ht
  have hlib : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0 := hmodel
  rcases hlib with
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, mU1, mU2, mU3, mU4, m9, m10, m11, m12, m13, m14, m15, m16,
      m17, m18, m19, m20, m21, m22, m23, m24⟩
  have hpaperModel :
      PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.RepeatedMeasurementsModel
        μ Px b2 b3 X U ε Y f0 :=
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20,
      m21, m22, m23, m24⟩
  have hpaperSup :
      PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.SupNormBoundAssumption
        𝓕 f0 b1 := hsup
  have hpaperClass : ∀ f ∈ 𝓕, Measurable f := hclass
  have hpaperERM :
      PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.IsEmpiricalRiskMinimizer
        Y X 𝓕 fhat := herm
  have hb1pos : 0 < b1 := hsup.1
  have hf0b : ∀ x, |f0 x| ≤ b1 := hsup.2.1
  have hFb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1 := hsup.2.2
  have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) := by
      have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : (0 : ℝ) < (m : ℝ) := by
      have h2' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact mul_pos h1 h2
  have hsignabs : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b
    cases b <;> simp [repeatedMeasuresRademacherSign]
  have habs_sub : ∀ (f : Ωs → ℝ), (∀ x, |f x| ≤ b1) → ∀ x : Ωs, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    calc |f x - f0 x| ≤ |f x| + |f0 x| := by
          simpa using abs_add_le (f x) (-(f0 x))
      _ ≤ 2 * b1 := by
          have h1 := hf x
          have h2 := hf0b x
          linarith
  have hpt : ∀ (f : Ωs → ℝ), (∀ x, |f x| ≤ b1) → ∀ (σ : Fin n → Fin m → Bool) (x : Fin n → Fin m → Ωs),
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))| ≤ 2 * b1 := by
    intro f hf σ x
    have hrow : ∀ i : Fin n,
        |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))| ≤
          (m : ℝ) * (2 * b1) := by
      intro i
      refine le_trans (Finset.abs_sum_le_sum_abs
        (fun j : Fin m => repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j)))
        Finset.univ) ?_
      calc ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))|
          ≤ ∑ j : Fin m, (2 * b1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, hsignabs, one_mul]
            exact habs_sub f hf (x i j)
        _ = (m : ℝ) * (2 * b1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : |∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))| ≤
        (n : ℝ) * (m : ℝ) * (2 * b1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs
        (fun i : Fin n => ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))) Finset.univ) ?_
      calc ∑ i : Fin n, |∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))|
          ≤ ∑ i : Fin n, ((m : ℝ) * (2 * b1)) := Finset.sum_le_sum fun i _ => hrow i
        _ = (n : ℝ) * ((m : ℝ) * (2 * b1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) * (m : ℝ) * (2 * b1) := by ring
    calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))|
        = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (x i j) - f0 (x i j))| := by
          rw [abs_mul, abs_inv, abs_of_pos hnmpos]
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnmpos.le)
      _ = 2 * b1 := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnmpos), one_mul]
  have hlibavg : ∀ (ρ : ℝ) (s : Finset {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})
      (x : Fin n → Fin m → Ωs), |localizedRademacherFiniteAverage Px 𝓕 f0 ρ x s| ≤ 2 * b1 := by
    intro ρ s x
    have hcardpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
      haveI : Nonempty (Fin n → Fin m → Bool) := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_pos
    have hle_pt : ∀ σ : Fin n → Fin m → Bool,
        (if h : s.Nonempty then
          s.sup' h (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|)
        else 0) ≤ 2 * b1 := by
      intro σ
      by_cases hs : s.Nonempty
      · rw [dif_pos hs]
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f _
        exact hpt f.1 (hFb f.1 f.2.1) σ x
      · rw [dif_neg hs]
        linarith
    have hnn_pt : ∀ σ : Fin n → Fin m → Bool,
        0 ≤ (if h : s.Nonempty then
          s.sup' h (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|)
        else 0) := by
      intro σ
      by_cases hs : s.Nonempty
      · rw [dif_pos hs]
        have hs' : s.Nonempty := hs
        obtain ⟨f, hf⟩ := hs'
        have h1 : (0 : ℝ) ≤ |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))| := abs_nonneg _
        have h2 : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|
            ≤ s.sup' hs (fun g : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (g.1 (x i j) - f0 (x i j))|) :=
          Finset.le_sup' (fun g : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (g.1 (x i j) - f0 (x i j))|) hf
        exact le_trans h1 h2
      · rw [dif_neg hs]
    unfold localizedRademacherFiniteAverage
    rw [abs_le]
    constructor
    · have hsum_nn : (0 : ℝ) ≤ ∑ σ : Fin n → Fin m → Bool,
          (if h : s.Nonempty then
            s.sup' h (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|)
          else 0) := Finset.sum_nonneg fun σ _ => hnn_pt σ
      have h2 := mul_nonneg (inv_nonneg.mpr hcardpos.le) hsum_nn
      linarith
    · calc ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|)
            else 0)
          ≤ ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, (2 * b1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hle_pt σ)
              (inv_nonneg.mpr hcardpos.le)
        _ = 2 * b1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hcardpos), one_mul]
  have hBdd : ∀ ρ : ℝ,
      BddAbove (Set.range fun s : Finset {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ) := by
    intro ρ
    haveI hfin : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    refine ⟨2 * b1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω : Ωp => localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) (C := 2 * b1)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact hlibavg ρ s (X ω))
    calc ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ
        ≤ |∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ| := le_abs_self _
      _ = ‖∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (2 * b1) * μ.real Set.univ := hnorm
      _ = 2 * b1 := by
          have hone : μ.real Set.univ = 1 := by simp [Measure.real, hμ.measure_univ]
          rw [hone, mul_one]
  have hGempty : ∀ ρ : ℝ,
      (∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω)
        (∅ : Finset {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}) ∂μ) = 0 := by
    intro ρ
    have hz : ∀ ω : Ωp, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω)
        (∅ : Finset {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}) = 0 := by
      intro ω
      simp [localizedRademacherFiniteAverage]
    simp [hz]
  have hle : ∀ ρ : ℝ,
      PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.finiteSubclassLocalizedRademacherAverage
          μ Px 𝓕 f0 ρ X ≤
        localizedRademacherExpectation μ Px 𝓕 f0 ρ X := by
    intro ρ
    classical
    unfold PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.finiteSubclassLocalizedRademacherAverage
      localizedRademacherExpectation
    refine ciSup_le fun k => ?_
    by_cases hne : Nonempty (Fin (k + 1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})
    · haveI := hne
      refine ciSup_le fun g => ?_
      have hs₀ : (Finset.univ.image g).Nonempty :=
        ⟨g 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
      refine le_trans (le_of_eq ?_) (le_ciSup (hBdd ρ) (Finset.univ.image g))
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      show PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.finiteSubclassRademacherAverage
          Px 𝓕 f0 ρ (X ω) k g
        = localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) (Finset.univ.image g)
      unfold PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.finiteSubclassRademacherAverage
        localizedRademacherFiniteAverage
      refine congrArg (fun t => ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * t) ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hdif :
          (if h : (Finset.univ.image g).Nonempty then
            (Finset.univ.image g).sup' h
              (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i' j) * (f.1 (X ω i' j) - f0 (X ω i' j))|)
          else 0) =
            (Finset.univ.image g).sup' hs₀
              (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i' j) * (f.1 (X ω i' j) - f0 (X ω i' j))|) :=
        dif_pos hs₀
      rw [hdif, ← Finset.sup'_univ_eq_ciSup]
      refine le_antisymm ?_ ?_
      · refine (Finset.sup'_le_iff _ _).mpr ?_
        intro i _
        exact Finset.le_sup' (fun f : {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i' j) * (f.1 (X ω i' j) - f0 (X ω i' j))|)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · refine (Finset.sup'_le_iff hs₀ _).mpr ?_
        intro f hf
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
        exact Finset.le_sup' (fun i'' : Fin (k + 1) =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i' j) * ((g i'').1 (X ω i' j) - f0 (X ω i' j))|)
          (Finset.mem_univ i)
    · haveI hempty :
          IsEmpty (Fin (k + 1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}) :=
        ⟨fun x => hne ⟨x⟩⟩
      rw [Real.iSup_of_isEmpty]
      rw [← hGempty ρ]
      exact le_ciSup (hBdd ρ) ∅
  have hpaperFix :
      PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.IsFiniteSubclassRademacherFixedPoint
        μ Px 𝓕 f0 b1 rstar φ X :=
    ⟨hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2.1, fun r hr => by
      refine le_trans (mul_le_mul_of_nonneg_left (hle (b1 ^ 2 * r)) (inv_nonneg.mpr hb1pos.le))
        (hfix.2.2.2.2 r hr)⟩
  exact hmain d Ωs hΩs hΩmeas Px hPx hPxac n m hn hm μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y fhat
    hpaperModel hpaperSup hf0 hpaperClass hdense hpaperFix hpaperERM t ht
  /- @proof-region region.target-node.session.d56e1c5df29811e5 end -/

end

end Statlib.Imported

