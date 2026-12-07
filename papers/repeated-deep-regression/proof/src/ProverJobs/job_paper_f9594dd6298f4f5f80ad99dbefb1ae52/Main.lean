import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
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
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

theorem paper_f9594dd6298f4f5f80ad99dbefb1ae52 :
    ∃ c803 c804 : ℝ, 0 < c803 ∧ 0 < c804 ∧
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
                Integrable (fun ω => integratedSquaredError Px (fhat ω) f0) μ →
                0 < b1 →
                0 ≤ b2 →
                0 ≤ b3 →
                0 < rstar →
                ∀ (betaE t : ℝ), 0 ≤ betaE → 0 ≤ t →
                  1 - Real.exp (-t) ≤
                    μ.real {ω | |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω| ≤
                      (1 / 16) * integratedSquaredError Px (fhat ω) f0
                        + c803 * (b1 ^ 2 + betaE ^ 2) * rstar
                        + c804 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))}
:= by
  /- @proof-region region.root.ebb41a497858 begin -/
  obtain ⟨C1, C2, C3, hC1, hC2, hC3, hratio_raw⟩ := statopia_math_node_4221259829_ccea972b
  obtain ⟨c111, c112, hc111, hc112, hmain⟩ :=
    statopia_math_node_3650864021_8a6639cb C1 C2 C3 hC1 hC2 hC3
  refine ⟨c111 / 16, c112 / 16, by linarith, by linarith, ?_⟩
  intro d Ωs hΩs hΩsmeas Px hPx hAC n m hn hm Ωp instΩp μ hμ f0 𝓕 b1 b2 b3 rstar φ X U ε Y fhat
  intro hdata hsup hfixM hminim hf0meas h𝓕meas hdense hInt hb1 hb2 hb3 hrstar betaE t hbeta ht
  haveI hPxI : IsProbabilityMeasure Px := hPx
  haveI hμI : IsProbabilityMeasure μ := hμ
  obtain ⟨hmod, hYmeas, hXmeas, hεmeas, hcont, hUint, hUzero, hUindep, hUlaw, hXindep, hXlaw,
    hIndep1, hIndep2, hSubjIndep, hεindep, hεint, hεzero, hb3', hExpInt, hExpLe, hZeroScale,
    hb2', hUmeas, hUExpInt, hUExpLe, hUZero⟩ := hdata
  have hsup' := hsup
  obtain ⟨hb1', hf0bound, h𝓕bdd⟩ := hsup'
  have hfixM' := hfixM
  obtain ⟨hsub, hphir, hfixpoint⟩ := hfixM'
  have h𝓕bound : ∀ f : Ωs → ℝ, f ∈ 𝓕 → ∀ x : Ωs, |f x| ≤ b1 := by
    intro f hf x
    exact h𝓕bdd f hf x
  have hpair_Xε : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => (X ω p.1 p.2, ε ω p.1 p.2)) μ :=
    statopia_math_node_2238248273_4f106428 X ε (fun i j => hXmeas i j) (fun i j => hεmeas i j)
      hXindep hεindep hIndep2
  have hpair_εX : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => (ε ω p.1 p.2, X ω p.1 p.2)) μ := by
    have hsw := hpair_Xε.comp (fun _ => Prod.swap) (fun _ => measurable_swap)
    simpa using hsw
  have hnoiseIndep : ∀ p : Fin n × Fin m,
      IndepFun (fun ω : Ωp => ε ω p.1 p.2) (fun ω : Ωp => X ω p.1 p.2) μ := by
    intro p
    have hkey1 : MeasurableSpace.comap (fun g : Fin n × Fin m → ℝ => g p)
        (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ)) :=
      measurable_iff_comap_le.mp (measurable_pi_apply p)
    have h1 : MeasurableSpace.comap (fun ω : Ωp => ε ω p.1 p.2)
        (inferInstance : MeasurableSpace ℝ) ≤ noiseBlock ε := by
      calc MeasurableSpace.comap (fun ω : Ωp => ε ω p.1 p.2)
              (inferInstance : MeasurableSpace ℝ)
          = MeasurableSpace.comap (fun ω : Ωp => fun q : Fin n × Fin m => ε ω q.1 q.2)
              (MeasurableSpace.comap (fun g : Fin n × Fin m → ℝ => g p)
                (inferInstance : MeasurableSpace ℝ)) :=
            (MeasurableSpace.comap_comp (f := fun g : Fin n × Fin m → ℝ => g p)
              (g := fun ω : Ωp => fun q : Fin n × Fin m => ε ω q.1 q.2)
              (m := (inferInstance : MeasurableSpace ℝ))).symm
        _ ≤ MeasurableSpace.comap (fun ω : Ωp => fun q : Fin n × Fin m => ε ω q.1 q.2)
              (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ)) :=
            MeasurableSpace.comap_mono hkey1
        _ = noiseBlock ε := rfl
    have hkey2 : MeasurableSpace.comap (fun g : Fin n × Fin m → Ωs => g p)
        (inferInstance : MeasurableSpace Ωs) ≤
        (inferInstance : MeasurableSpace (Fin n × Fin m → Ωs)) :=
      measurable_iff_comap_le.mp (measurable_pi_apply p)
    have h2 : MeasurableSpace.comap (fun ω : Ωp => X ω p.1 p.2)
        (inferInstance : MeasurableSpace Ωs) ≤ designBlock X := by
      calc MeasurableSpace.comap (fun ω : Ωp => X ω p.1 p.2)
              (inferInstance : MeasurableSpace Ωs)
          = MeasurableSpace.comap (fun ω : Ωp => fun q : Fin n × Fin m => X ω q.1 q.2)
              (MeasurableSpace.comap (fun g : Fin n × Fin m → Ωs => g p)
                (inferInstance : MeasurableSpace Ωs)) :=
            (MeasurableSpace.comap_comp (f := fun g : Fin n × Fin m → Ωs => g p)
              (g := fun ω : Ωp => fun q : Fin n × Fin m => X ω q.1 q.2)
              (m := (inferInstance : MeasurableSpace Ωs))).symm
        _ ≤ MeasurableSpace.comap (fun ω : Ωp => fun q : Fin n × Fin m => X ω q.1 q.2)
              (inferInstance : MeasurableSpace (Fin n × Fin m → Ωs)) :=
            MeasurableSpace.comap_mono hkey2
        _ = designBlock X := rfl
    have hsw : Indep
        (MeasurableSpace.comap (fun ω : Ωp => X ω p.1 p.2) (inferInstance : MeasurableSpace Ωs))
        (MeasurableSpace.comap (fun ω : Ωp => ε ω p.1 p.2) (inferInstance : MeasurableSpace ℝ)) μ := by
      intro t1 t2 ht1 ht2
      exact hIndep2 t1 t2 (h2 t1 ht1) (h1 t2 ht2)
    exact hsw.symm
  have hsq : ∀ (f : Ωs → ℝ), f ∈ 𝓕 → ∀ p : Fin n × Fin m,
      ∫ ω, (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2 ∂μ = integratedSquaredError Px f f0 := by
    intro f hf p
    have hfmeas : Measurable f := h𝓕meas f hf
    have hgm : Measurable fun x : Ωs => (f x - f0 x) ^ 2 := by
      simpa [pow_two] using (hfmeas.sub hf0meas).mul (hfmeas.sub hf0meas)
    simp only [Statlib.Nonparametric.Vocabulary.integratedSquaredError]
    rw [← hXlaw p,
      MeasureTheory.integral_map (hXmeas p.1 p.2).aemeasurable hgm.aestronglyMeasurable]
  have habs_sign : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b
    cases b <;> simp [repeatedMeasuresRademacherSign]
  have hfun_bound : ∀ (f : Ωs → ℝ), f ∈ 𝓕 → ∀ x : Ωs, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 : |f x - f0 x| ≤ |f x| + |f0 x| := abs_sub _ _
    have h2 : |f x| ≤ b1 := h𝓕bound f hf x
    have h3 : |f0 x| ≤ b1 := hf0bound x
    linarith
  have hsum_bound : ∀ (σ : Fin n → Fin m → Bool) (f : Ωs → ℝ), f ∈ 𝓕 →
      ∀ (X' : Fin n → Fin m → Ωs),
      |∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))| ≤
        (n : ℝ) * (m : ℝ) * (2 * b1) := by
    intro σ f hf X'
    calc |∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))|
        ≤ ∑ i : Fin n,
            |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
            |repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [abs_mul, habs_sign (σ i j), one_mul]
          exact hfun_bound f hf (X' i j)
      _ = (n : ℝ) * (m : ℝ) * (2 * b1) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hradem_bound : ∀ (X' : Fin n → Fin m → Ωs) (Fs : Finset (Ωs → ℝ)),
      (∀ f ∈ Fs, f ∈ 𝓕) → finiteSubclassRademacherSup f0 X' Fs ≤ 2 * b1 := by
    intro X' Fs hFs
    have hNpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    rw [finiteSubclassRademacherSup]
    split_ifs with hne
    · have hterm : ∀ σ : Fin n → Fin m → Bool,
          Fs.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))|) ≤ 2 * b1 := by
        intro σ
        apply Finset.sup'_le
        intro f hf
        have h1 : |∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))| ≤
            (n : ℝ) * (m : ℝ) * (2 * b1) := hsum_bound σ f (hFs f hf) X'
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
        have h2 : ((n : ℝ) * (m : ℝ))⁻¹ *
            |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))| ≤
            ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) = 2 * b1 := by
          rw [inv_mul_cancel_left₀ (ne_of_gt hNpos)]
        linarith
      have hcardpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
        have h := Fintype.card_pos (α := Fin n → Fin m → Bool)
        exact_mod_cast h
      calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              Fs.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (f (X' i j) - f0 (X' i j))|)
          ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ _σ : Fin n → Fin m → Bool, (2 * b1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum (fun σ _ => hterm σ)
        _ = 2 * b1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ (ne_of_gt hcardpos)]
    · have : (0 : ℝ) ≤ 2 * b1 := by linarith
      exact this
  have hfix' : ∀ (ρ : ℝ), rstar ≤ ρ → ∀ (G : Finset (Ωs → ℝ)),
      (∀ f ∈ G, f ∈ 𝓕) → (∀ f ∈ G, integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
      ∫ ω, finiteSubclassRademacherSup f0 (X ω) G ∂μ ≤ b1 * φ ρ := by
    intro ρ hρ G hG1 hG2
    have hG' : ∀ f ∈ G, f ∈ localizedClass Px 𝓕 f0 (b1 ^ 2 * ρ) :=
      fun f hf => ⟨hG1 f hf, hG2 f hf⟩
    haveI : Nonempty {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ localizedClass Px 𝓕 f0 (b1 ^ 2 * ρ)} :=
      ⟨⟨∅, by simp⟩⟩
    have hbdd : BddAbove (Set.range (fun Fs : {Fs : Finset (Ωs → ℝ) //
        ∀ f ∈ Fs, f ∈ localizedClass Px 𝓕 f0 (b1 ^ 2 * ρ)} =>
        ∫ ω, finiteSubclassRademacherSup f0 (X ω) Fs.1 ∂μ)) := by
      refine ⟨∫ ω, (2 * b1) ∂μ, ?_⟩
      rintro _ ⟨Fs, rfl⟩
      by_cases hg : Integrable (fun ω => finiteSubclassRademacherSup f0 (X ω) Fs.1) μ
      · refine MeasureTheory.integral_mono hg (integrable_const (2 * b1)) (fun ω => ?_)
        exact hradem_bound (X ω) Fs.1 (fun f hf => (Fs.2 f hf).1)
      · exact (le_of_eq (MeasureTheory.integral_undef hg)).trans
          (MeasureTheory.integral_nonneg (fun ω => mul_nonneg (by norm_num) (le_of_lt hb1)))
    have hle : ∫ ω, finiteSubclassRademacherSup f0 (X ω) G ∂μ ≤
        localizedRademacherAverageFinite μ Px 𝓕 f0 (b1 ^ 2 * ρ) X :=
      le_ciSup hbdd ⟨G, hG'⟩
    have hfp := hfixpoint ρ hρ
    have h2 : b1 * (b1⁻¹ * localizedRademacherAverageFinite μ Px 𝓕 f0 (b1 ^ 2 * ρ) X) ≤
        b1 * φ ρ := mul_le_mul_of_nonneg_left hfp (le_of_lt hb1)
    have h3 : b1 * (b1⁻¹ * localizedRademacherAverageFinite μ Px 𝓕 f0 (b1 ^ 2 * ρ) X) =
        localizedRademacherAverageFinite μ Px 𝓕 f0 (b1 ^ 2 * ρ) X := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb1), one_mul]
    rw [h3] at h2
    linarith
  have hnoiseExp : ∀ p : Fin n × Fin m,
      (0 < b3 → Integrable (fun ω : Ωp => Real.exp (|ε ω p.1 p.2| / b3)) μ ∧
        ∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ ≤ 2) ∧
      (b3 = 0 → ∀ᵐ ω ∂μ, ε ω p.1 p.2 = 0) := by
    intro p
    exact ⟨fun _ => ⟨hExpInt p.1 p.2, hExpLe p.1 p.2⟩, fun hb => hZeroScale hb p.1 p.2⟩
  have hratio_child := hratio_raw (𝒳 := Ωs) (Ωp := Ωp) Px hPx μ hμ n m hn hm X ε f0 𝓕 b1 b3 rstar φ
    hf0meas (fun i j => hXmeas i j) (fun i j => hεmeas i j) h𝓕meas hsup hb3 hrstar hsub hphir
    hpair_Xε hXlaw hnoiseIndep hfix' hnoiseExp hsq hdense
  have hratio : ∀ (beta : ℝ), 0 ≤ beta → ∀ (r : ℝ), b1 ^ 2 * rstar ≤ r → ∀ t : ℝ, 0 ≤ t →
      1 - Real.exp (-t) ≤
        μ.real {ω : Ωp |
          (⨆ (Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
            if h : Fs.1.Nonempty then
              Fs.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (truncateNoise beta (ε ω i j) - truncatedNoiseExpectation μ beta ε i j) *
                    (f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r)|)
            else 0)
          ≤ C1 * beta * b1 * φ (r / b1 ^ 2) / r
            + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
            + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r)} := by
    intro beta hbeta r hr t ht
    have hb1sq : (0 : ℝ) < b1 ^ 2 := by positivity
    have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hden : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) * r := by
      have h := mul_pos (mul_pos hnpos hmpos) hrpos
      linarith
    have hrge : rstar ≤ r / b1 ^ 2 := by
      rw [le_div_iff₀ hb1sq]
      calc rstar * b1 ^ 2 = b1 ^ 2 * rstar := by ring
        _ ≤ r := hr
    have hφnn : 0 ≤ φ (r / b1 ^ 2) := by
      have hφdiv : 0 ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) := hsub.1 _ hrge
      have hspos : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.mpr (div_pos hrpos hb1sq)
      have h := mul_nonneg hφdiv hspos.le
      rwa [div_mul_cancel₀ _ hspos.ne'] at h
    have henvnn : 0 ≤ C1 * beta * b1 * φ (r / b1 ^ 2) / r
        + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
        + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r) := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1.le hbeta) hb1.le) hφnn) hrpos.le
      · exact mul_nonneg hC2.le (Real.sqrt_nonneg _)
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC3.le hbeta) hb1.le) ht) hden
    have hbase := hratio_child beta r t hbeta hr ht
    have hsub_set : {ω : Ωp | ∀ (G : Finset (Ωs → ℝ)), (∀ f ∈ G, f ∈ 𝓕) →
        ∀ f ∈ G, |noiseErrorCorrelationStatistic μ beta ε X (fun _ => f) f0 ω / (integratedSquaredError Px f f0 + r)| ≤
          C1 * beta * b1 * φ (r / b1 ^ 2) / r + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
            + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r)} ⊆
        {ω : Ωp | (⨆ (Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
            if h : Fs.1.Nonempty then
              Fs.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (truncateNoise beta (ε ω i j) - truncatedNoiseExpectation μ beta ε i j) *
                    (f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 + r)|)
            else 0) ≤
          C1 * beta * b1 * φ (r / b1 ^ 2) / r + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
            + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r)} := by
      intro ω hω
      haveI : Nonempty {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕} := ⟨⟨∅, by simp⟩⟩
      refine ciSup_le (f := fun G : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕} =>
        if h : G.1.Nonempty then
          G.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise beta (ε ω i j) - truncatedNoiseExpectation μ beta ε i j) *
                (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r)|)
        else 0) ?_
      intro G
      dsimp only
      by_cases hne : G.1.Nonempty
      · rw [dif_pos hne]
        apply Finset.sup'_le
        intro f hf
        have h1 := hω G.1 G.2 f hf
        have hkey : ((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise beta (ε ω i j) - truncatedNoiseExpectation μ beta ε i j) *
                (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 + r) =
            noiseErrorCorrelationStatistic μ beta ε X (fun _ => f) f0 ω /
              (integratedSquaredError Px f f0 + r) := by
          simp only [noiseErrorCorrelationStatistic, truncatedNoiseExpectation]
          simp only [Finset.sum_div, mul_div_assoc]
        rw [hkey]
        exact h1
      · rw [dif_neg hne]
        exact henvnn
    exact le_trans hbase (MeasureTheory.measureReal_mono hsub_set)
  have hmain' := hmain (n := n) (m := m) (hn := hn) (hm := hm) (μ := μ) (Px := Px)
    (𝓕 := 𝓕) (f0 := f0) (b1 := b1) (b3 := b3) (hb1 := hb1) (hb3 := hb3) (rstar := rstar)
    (hrstar := hrstar) (φ := φ) (hf0_meas := hf0meas) (hF_meas := h𝓕meas)
    (hf0_bound := hf0bound) (hF_bound := h𝓕bound) (X := X) (ε := ε)
    (hX_law := hXlaw) (hpair_ind := hpair_εX) (hεX_ind := hnoiseIndep)
    (hnoise_int := fun p => hExpInt p.1 p.2) (hnoise_bound := fun p => hExpLe p.1 p.2)
    (hnoise_zero := fun hb p => hZeroScale hb p.1 p.2) (hmoment := hsq)
    (hX_meas := fun p => hXmeas p.1 p.2) (hε_meas := fun p => hεmeas p.1 p.2)
    (hfix := hfixM) (hratio := hratio)
  have hres := hmain' betaE hbeta t ht
  dsimp only at hres
  obtain ⟨hr3ge, hr3pos, hprob⟩ := hres
  have hpoint : ∀ ω : Ωp,
      (⨆ (Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
        if h : Fs.1.Nonempty then
          Fs.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 +
                  ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                    + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|)
        else 0) ≤ 1 / 16 →
      |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω| ≤
        (1 / 16) * integratedSquaredError Px (fhat ω) f0
          + (c111 / 16) * (b1 ^ 2 + betaE ^ 2) * rstar
          + (c112 / 16) * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) := by
    intro ω hω
    have habs_trunc : ∀ (β y : ℝ), 0 ≤ β → |truncateNoise β y| ≤ β := by
      intro β y hβ
      rw [truncateNoise]
      by_cases hy : |y| ≤ β
      · rw [if_pos hy, if_neg (not_lt.mpr hy), mul_one, mul_zero, add_zero]
        exact hy
      · have hygt : β < |y| := lt_of_not_ge hy
        rw [if_neg hy, if_pos hygt, mul_zero, zero_add, mul_one]
        rcases lt_trichotomy y 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg, abs_mul, abs_of_nonneg hβ]
          norm_num
        · subst hzero
          simp only [abs_zero] at hygt
          linarith
        · rw [Real.sign_of_pos hpos, abs_mul, abs_of_nonneg hβ]
          norm_num
    have hmem : fhat ω ∈ 𝓕 := (hminim ω).1
    haveI : Nonempty {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕} := ⟨⟨∅, by simp⟩⟩
    have hNpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    haveI : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    have hμuniv : μ.real (Set.univ : Set Ωp) = 1 := by
      show (μ Set.univ).toReal = 1
      rw [hμ.measure_univ, ENNReal.toReal_one]
    have hexp : ∀ (i : Fin n) (j : Fin m),
        |truncatedNoiseExpectation μ betaE ε i j| ≤ betaE := by
      intro i j
      have h1 : ‖∫ ω, truncateNoise betaE (ε ω i j) ∂μ‖ ≤
          betaE * μ.real (Set.univ : Set Ωp) :=
        MeasureTheory.norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact habs_trunc betaE (ε ω i j) hbeta)
      have h2 : betaE * μ.real (Set.univ : Set Ωp) ≤ betaE := by
        rw [hμuniv, mul_one]
      calc |truncatedNoiseExpectation μ betaE ε i j|
          = ‖∫ ω, truncateNoise betaE (ε ω i j) ∂μ‖ := by
            rw [truncatedNoiseExpectation, Real.norm_eq_abs]
        _ ≤ betaE * μ.real (Set.univ : Set Ωp) := h1
        _ ≤ betaE := h2
    have ha : ∀ (i : Fin n) (j : Fin m),
        |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j| ≤ 2 * betaE := by
      intro i j
      have h1 : |truncateNoise betaE (ε ω i j)| ≤ betaE := habs_trunc betaE _ hbeta
      have h2 : |truncatedNoiseExpectation μ betaE ε i j| ≤ betaE := hexp i j
      have h3 : |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j|
          ≤ |truncateNoise betaE (ε ω i j)| + |truncatedNoiseExpectation μ betaE ε i j| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (truncateNoise betaE (ε ω i j))
            (-(truncatedNoiseExpectation μ betaE ε i j))
      linarith
    have hterm_bound : ∀ (f : Ωs → ℝ), f ∈ 𝓕 →
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 +
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| ≤
          4 * betaE * b1 / ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
            + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
      intro f hf
      have hden : 0 < integratedSquaredError Px f f0 +
          ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
            + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
        have h0 :=
          Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
        linarith
      have hterm : ∀ (i : Fin n) (j : Fin m),
          |(truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 +
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| ≤
            4 * betaE * b1 / ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
        intro i j
        rw [abs_div, abs_of_pos hden, abs_mul]
        have h1 := ha i j
        have h2 := hfun_bound f hf (X ω i j)
        have hnum : |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j| *
            |f (X ω i j) - f0 (X ω i j)| ≤ (2 * betaE) * (2 * b1) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        calc |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j| *
              |f (X ω i j) - f0 (X ω i j)| /
              (integratedSquaredError Px f f0 +
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))
            ≤ (2 * betaE) * (2 * b1) /
              (integratedSquaredError Px f f0 +
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)
          _ ≤ (2 * betaE) * (2 * b1) /
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left
                (inv_anti₀ hr3pos (by
                  have h0 :=
                    Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
                  linarith))
                (by nlinarith [hbeta, hb1])
          _ = 4 * betaE * b1 /
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by ring
      have hSUM : |∑ i : Fin n, ∑ j : Fin m,
          (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 +
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|
          ≤ (n : ℝ) * (m : ℝ) * (4 * betaE * b1 /
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := by
        calc |∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 +
                  ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                    + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|
            ≤ ∑ i : Fin n, |∑ j : Fin m,
                (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                  (f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 +
                    ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                      + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                |(truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                  (f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 +
                    ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                      + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                (4 * betaE * b1 / ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
          _ = (n : ℝ) * (m : ℝ) * (4 * betaE * b1 /
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := by
              rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
                Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
              ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      have h1 : ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 +
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| ≤
          ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (4 * betaE * b1 /
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))) :=
        mul_le_mul_of_nonneg_left hSUM (by positivity)
      have h2 : ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (4 * betaE * b1 /
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))) =
          4 * betaE * b1 / ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
            + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hNpos)]
      linarith
    have hbdd : BddAbove (Set.range (fun G : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕} =>
        if h : G.1.Nonempty then
          G.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j)) /
                (integratedSquaredError Px f f0 +
                  ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                    + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|)
        else 0)) := by
      refine ⟨4 * betaE * b1 / ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
          + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))), ?_⟩
      rintro _ ⟨G, rfl⟩
      dsimp only
      by_cases hne : G.1.Nonempty
      · rw [dif_pos hne]
        exact Finset.sup'_le _ _ (fun f hf => hterm_bound f (G.2 f hf))
      · rw [dif_neg hne]
        exact div_nonneg (by nlinarith [hbeta, hb1]) hr3pos.le
    have hsup_le : (if h : ({fhat ω} : Finset (Ωs → ℝ)).Nonempty then
        ({fhat ω} : Finset (Ωs → ℝ)).sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 +
                ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                  + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|)
        else 0) ≤ 1 / 16 :=
      le_trans (le_ciSup hbdd ⟨{fhat ω}, by simp [hmem]⟩) hω
    have hsingle : |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (fhat ω (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px (fhat ω) f0 +
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| ≤ 1 / 16 := by
      have h0 := hsup_le
      rw [dif_pos (Finset.singleton_nonempty (fhat ω))] at h0
      rw [Finset.sup'_singleton] at h0
      exact h0
    have hden : 0 < integratedSquaredError Px (fhat ω) f0 +
        ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
          + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by
      have h0 :=
        Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px (fhat ω) f0
      linarith
    have hconv : ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (fhat ω (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px (fhat ω) f0 +
              ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) =
        noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω /
          (integratedSquaredError Px (fhat ω) f0 +
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := by
      simp only [noiseErrorCorrelationStatistic, truncatedNoiseExpectation]
      simp only [Finset.sum_div, mul_div_assoc]
    have hdiv : |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω /
          (integratedSquaredError Px (fhat ω) f0 +
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))| ≤ 1 / 16 := by
      rw [← hconv]
      exact hsingle
    have hdiv2 : |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω| /
          (integratedSquaredError Px (fhat ω) f0 +
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) ≤ 1 / 16 := by
      rwa [abs_div, abs_of_pos hden] at hdiv
    have hmul : |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω| ≤
        (1 / 16) * (integratedSquaredError Px (fhat ω) f0 +
          ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
            + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := by
      have h := mul_le_mul_of_nonneg_right hdiv2 hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at h
    have hkey1 : (1 / 16) * ((b1 ^ 2 + c111 * betaE ^ 2) * rstar) ≤
        (c111 / 16) * ((b1 ^ 2 + betaE ^ 2) * rstar) := by
      have h1 : b1 ^ 2 ≤ c111 * b1 ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hc111 (sq_nonneg b1)
        simpa using h
      have h2 : b1 ^ 2 + c111 * betaE ^ 2 ≤ c111 * (b1 ^ 2 + betaE ^ 2) := by linarith
      have h3 : (b1 ^ 2 + c111 * betaE ^ 2) * rstar ≤ (c111 * (b1 ^ 2 + betaE ^ 2)) * rstar :=
        mul_le_mul_of_nonneg_right h2 hrstar.le
      nlinarith [h3]
    have hkey2 : (1 / 16) * (c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) =
        (c112 / 16) * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) := by ring
    calc |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω|
        ≤ (1 / 16) * (integratedSquaredError Px (fhat ω) f0 +
            ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
              + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)))) := hmul
      _ = (1 / 16) * integratedSquaredError Px (fhat ω) f0
            + (1 / 16) * ((b1 ^ 2 + c111 * betaE ^ 2) * rstar)
            + (1 / 16) * (c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))) := by ring
      _ ≤ (1 / 16) * integratedSquaredError Px (fhat ω) f0
            + (c111 / 16) * ((b1 ^ 2 + betaE ^ 2) * rstar)
            + (c112 / 16) * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) := by
          rw [hkey2]
          linarith
      _ = (1 / 16) * integratedSquaredError Px (fhat ω) f0
            + (c111 / 16) * (b1 ^ 2 + betaE ^ 2) * rstar
            + (c112 / 16) * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) := by ring
  have hrealmono : ∀ ⦃s t : Set Ωp⦄, s ⊆ t → μ.real s ≤ μ.real t := by
    intro s t hst
    have hfin : μ t ≠ ⊤ := by
      have h1 : μ t ≤ μ Set.univ := measure_mono (Set.subset_univ t)
      rw [measure_univ] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
    exact ENNReal.toReal_mono hfin (measure_mono hst)
  calc 1 - Real.exp (-t)
      ≤ μ.real {ω : Ωp |
          (⨆ (Fs : {Fs : Finset (Ωs → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
            if h : Fs.1.Nonempty then
              Fs.1.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                    (f (X ω i j) - f0 (X ω i j)) /
                    (integratedSquaredError Px f f0 +
                      ((b1 ^ 2 + c111 * betaE ^ 2) * rstar
                        + c112 * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))))|)
            else 0)
          ≤ 1 / 16} := hprob
    _ ≤ μ.real {ω : Ωp |
          |noiseErrorCorrelationStatistic μ betaE ε X fhat f0 ω| ≤
            (1 / 16) * integratedSquaredError Px (fhat ω) f0
              + (c111 / 16) * (b1 ^ 2 + betaE ^ 2) * rstar
              + (c112 / 16) * (b1 * betaE + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ))} :=
        hrealmono (fun ω hω => hpoint ω hω)
  /- @proof-region region.root.ebb41a497858 end -/

-- Paper root revision 5bfd0355-5244-46f8-a0be-88621bab285c

