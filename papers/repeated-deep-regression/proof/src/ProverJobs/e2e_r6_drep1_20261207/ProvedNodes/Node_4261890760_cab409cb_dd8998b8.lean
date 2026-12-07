import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1692328963_d4d34168_bfad7988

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
theorem statopia_math_node_4261890760_cab409cb : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 : ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (φ : ℝ → ℝ) (rstar : ℝ)
    (h𝓕 : IsMeasurableClass 𝓕) (hf0 : Measurable f0)
    (hb1_pos : 0 < b1) (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (S : Set (𝒳 → ℝ)) (hSF : S ⊆ 𝓕)
    (β : ℝ) (hβ : 0 ≤ β)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i, Measurable (u i))
    (ρ : ℝ) (hρ : b1 ^ 2 * rstar ≤ ρ)
    (s : Finset {g : 𝒳 → ℝ // g ∈ S})
    (hs : ∀ g ∈ s, integratedSquaredError Px g.1 f0 ≤ ρ),
    ∫ xarr, (if h : s.Nonempty then
        s.sup' h (fun g =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (SignType.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                  (g.1 (xarr i j) - f0 (xarr i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (SignType.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px|)
      else 0) ∂(μ.map X) ≤ 4 * β * b1 * φ (ρ / b1 ^ 2) := by
  /- @proof-region region.target-node.session.f653950e1edf4e81 begin -/
  intro 𝒳 hms𝒳 htop𝒳 Px hPx 𝓕 f0 b1 n m hn hm Ωp hmsΩ μ hμ X φ rstar h𝓕 hf0 hb1_pos hb1_f0
    hb1_class hX_meas hX_indep hX_law hfix S hSF β hβ u hu ρ hρ s hs
  letI : MeasurableSpace 𝒳 := hms𝒳
  letI : MeasurableSpace Ωp := hmsΩ
  classical
  set gmap : {x // x ∈ s} → {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} :=
    fun x => ⟨x.1.1, hSF x.1.2, hs x.1 x.2⟩ with hgmapdef
  set s' : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} :=
    s.attach.image gmap with hs'def
  set Fs : {g : 𝒳 → ℝ // g ∈ S} → (Fin n → Fin m → 𝒳) → ℝ :=
    (fun g xarr =>
      |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (SignType.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
              (g.1 (xarr i j) - f0 (xarr i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (SignType.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px|) with hFsdef
  set Ft : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → (Fin n → Fin m → 𝒳) → ℝ :=
    (fun f xarr =>
      |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (SignType.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
              (f.1 (xarr i j) - f0 (xarr i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|) with hFtdef
  have hval : ∀ (x : {x // x ∈ s}) (xarr : Fin n → Fin m → 𝒳),
      Ft (gmap x) xarr = Fs x.1 xarr := fun x xarr => rfl
  have hEq : ∀ xarr : Fin n → Fin m → 𝒳,
      (if h : s.Nonempty then s.sup' h (fun g => Fs g xarr) else 0)
        = (if h : s'.Nonempty then s'.sup' h (fun f => Ft f xarr) else 0) := by
    intro xarr
    by_cases hne : s.Nonempty
    · have hne' : s'.Nonempty := by
        rw [hs'def]
        obtain ⟨g0, hg0⟩ := hne
        exact Finset.image_nonempty.mpr ⟨⟨g0, hg0⟩, by simp⟩
      rw [dif_pos hne, dif_pos hne']
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro g hg
        have hmem : gmap ⟨g, hg⟩ ∈ s' := by
          rw [hs'def]
          exact Finset.mem_image.mpr ⟨⟨g, hg⟩, by simp, rfl⟩
        rw [← hval ⟨g, hg⟩ xarr]
        exact Finset.le_sup' (fun f => Ft f xarr) hmem
      · rw [Finset.sup'_le_iff]
        intro f hf
        rw [hs'def] at hf
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
        rw [hval x xarr]
        exact Finset.le_sup' (fun g => Fs g xarr) x.2
    · have hne' : ¬ s'.Nonempty := by
        intro hcon
        rw [hs'def] at hcon
        obtain ⟨f, hf⟩ := hcon
        obtain ⟨x, hx, hxf⟩ := Finset.mem_image.mp hf
        exact hne ⟨x.1, x.2⟩
      rw [dif_neg hne, dif_neg hne']
  have hXmeas : Measurable (fun ω : Ωp => fun i : Fin n => fun j : Fin m => X ω i j) := by
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    exact hX_meas (i, j)
  have hr0 : rstar ≤ ρ / b1 ^ 2 := by
    have hb : (0 : ℝ) < b1 ^ 2 := by positivity
    field_simp [ne_of_gt hb]
    linarith [hρ]
  have hφ0 : 0 ≤ φ (ρ / b1 ^ 2) := by
    have h1 : 0 ≤ φ (ρ / b1 ^ 2) / Real.sqrt (ρ / b1 ^ 2) := hfix.2.2.1.1 _ hr0
    have hb : (0 : ℝ) < b1 ^ 2 := by positivity
    have hρpos : 0 < ρ := by
      have h0 : 0 < b1 ^ 2 * rstar := mul_pos hb hfix.1
      linarith [hρ]
    have h2 : 0 < Real.sqrt (ρ / b1 ^ 2) := Real.sqrt_pos.mpr (div_pos hρpos hb)
    rcases div_nonneg_iff.mp h1 with ⟨h, -⟩ | ⟨h, hle⟩
    · exact h
    · linarith
  have hfixloc : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'},
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) t ∂μ ≤ b1 * φ (ρ' / b1 ^ 2) := by
    intro ρ' hρ' t
    set Estep : (Fin n → Fin m → Bool) → Ωp →
        {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} → ℝ :=
      (fun σ ω f =>
        |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|) with hEstep
    have hfb : ∀ (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}) (y : 𝒳),
        |f.1 y - f0 y| ≤ 2 * b1 := by
      intro f y
      have h1 := abs_le.mp (hb1_class f.1 f.2.1 y)
      have h2 := abs_le.mp (hb1_f0 y)
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hE : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp)
        (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}),
        |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
      intro σ ω f
      have hc : ∀ (i : Fin n) (j : Fin m),
          |repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
        intro i j
        rw [abs_mul]
        have hσ : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
          unfold repeatedMeasuresRademacherSign
          split <;> norm_num
        rw [hσ, one_mul]
        exact hfb f (X ω i j)
      have hsum : |∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
          ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1) := by
        calc |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
            ≤ ∑ i : Fin n, |∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| := by
              simpa using Finset.abs_sum_le_sum_abs
                (fun i : Fin n => ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))) Finset.univ
          _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              calc |∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
                  ≤ ∑ j : Fin m,
                      |repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| := by
                    simpa using Finset.abs_sum_le_sum_abs
                      (fun j : Fin m =>
                        repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))) Finset.univ
                _ ≤ ∑ j : Fin m, (2 * b1) := Finset.sum_le_sum (fun j _ => hc i j)
      have hsumval : (∑ i : Fin n, ∑ j : Fin m, (2 * b1)) = (n : ℝ) * (m : ℝ) * (2 * b1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      calc |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
          = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hsumval]
            exact hsum
        _ = 2 * b1 := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hstep : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp)
        (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}),
        (if h : s.Nonempty then s.sup' h (fun f => Estep σ ω f) else 0) ≤ 2 * b1 := by
      intro σ ω s
      by_cases h : s.Nonempty
      · rw [dif_pos h, Finset.sup'_le_iff]
        intro f _
        exact hE σ ω f
      · rw [dif_neg h]
        linarith
    have hstep0 : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp)
        (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}),
        0 ≤ (if h : s.Nonempty then s.sup' h (fun f => Estep σ ω f) else 0) := by
      intro σ ω s
      by_cases h : s.Nonempty
      · rw [dif_pos h]
        obtain ⟨f, hf⟩ := h
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun f => Estep σ ω f) hf)
      · rw [dif_neg h]
    have hbdd : BddAbove (Set.range (fun s : Finset
        {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} =>
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ∂μ)) := by
      refine ⟨∫ ω, (2 * b1) ∂μ, ?_⟩
      rintro _ ⟨s, rfl⟩
      have hupper : ∀ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s ≤ 2 * b1 := by
        intro ω
        unfold localizedRademacherFiniteAverage
        have hcard : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
          exact_mod_cast Fintype.card_pos
        have hsumle : (∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f => Estep σ ω f) else 0))
            ≤ ∑ _σ : Fin n → Fin m → Bool, (2 * b1) :=
          Finset.sum_le_sum (fun σ _ => hstep σ ω s)
        have hsumval : (∑ _σ : Fin n → Fin m → Bool, (2 * b1))
            = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool,
                (if h : s.Nonempty then s.sup' h (fun f => Estep σ ω f) else 0)
            ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← hsumval]
              exact hsumle
          _ = 2 * b1 := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard), one_mul]
      have hlower : ∀ ω, 0 ≤ localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) s := by
        intro ω
        unfold localizedRademacherFiniteAverage
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => hstep0 σ ω s))
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall hlower)
        (integrable_const (2 * b1)) (Filter.Eventually.of_forall hupper)
    have hr : rstar ≤ ρ' / b1 ^ 2 := by
      have hb : (0 : ℝ) < b1 ^ 2 := by positivity
      field_simp [ne_of_gt hb]
      linarith [hρ']
    have hfixb := hfix.2.2.2.2 (ρ' / b1 ^ 2) hr
    have harg : b1 ^ 2 * (ρ' / b1 ^ 2) = ρ' := by
      field_simp
    rw [harg] at hfixb
    have hbig : localizedRademacherExpectation μ Px 𝓕 f0 ρ' X ≤ b1 * φ (ρ' / b1 ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hfixb (le_of_lt hb1_pos)
      have h2 : b1 * (b1⁻¹ * localizedRademacherExpectation μ Px 𝓕 f0 ρ' X)
          = localizedRademacherExpectation μ Px 𝓕 f0 ρ' X := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb1_pos), one_mul]
      linarith
    exact le_trans (le_ciSup hbdd t) hbig
  have hIntEq : (∫ xarr, (if h : s.Nonempty then s.sup' h (fun g => Fs g xarr) else 0) ∂(μ.map X))
      = ∫ xarr, (if h : s'.Nonempty then s'.sup' h (fun f => Ft f xarr) else 0) ∂(μ.map X) :=
    integral_congr_ae (Filter.Eventually.of_forall hEq)
  by_cases hInt : Integrable (fun xarr : Fin n → Fin m → 𝒳 =>
      if h : s'.Nonempty then s'.sup' h (fun f => Ft f xarr) else 0) (μ.map X)
  · calc (∫ xarr, (if h : s.Nonempty then s.sup' h (fun g => Fs g xarr) else 0) ∂(μ.map X))
        = ∫ xarr, (if h : s'.Nonempty then s'.sup' h (fun f => Ft f xarr) else 0) ∂(μ.map X) :=
          hIntEq
      _ = ∫ ω, (if h : s'.Nonempty then s'.sup' h (fun f => Ft f (X ω)) else 0) ∂μ :=
          integral_map hXmeas.aemeasurable hInt.aestronglyMeasurable
      _ ≤ 4 * β * b1 * φ (ρ / b1 ^ 2) :=
          statopia_math_node_1692328963_d4d34168 Px hPx 𝓕 f0 b1 n m hn hm μ hμ X φ rstar h𝓕 hf0
            hb1_pos hb1_f0 hb1_class hX_meas hX_indep hX_law hfix.1 hfixloc ρ hρ β hβ u hu s'
  · rw [hIntEq, MeasureTheory.integral_undef hInt]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) hb1_pos.le) hφ0
  /- @proof-region region.target-node.session.f653950e1edf4e81 end -/

end

end Statlib.Imported

