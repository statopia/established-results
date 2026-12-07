import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ExternalNodes.Node_b2cc1bfc444053ead1cb
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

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

theorem paper_01c6a64047f34ddc8571c7c136ef6dab :
    ∃ c801 c802 : ℝ, (1 / 2 : ℝ) ≤ c801 ∧ 0 < c802 ∧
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
                Measurable f0 →
                (∀ f ∈ 𝓕, Measurable f) →
                HasCountablePointwiseDenseSubclass 𝓕 →
                IsFiniteSubclassRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X →
                IsEmpiricalRiskMinimizer Y X 𝓕 fhat →
                ∀ t : ℝ, 0 ≤ t →
                  μ.real {ω | |(∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
                              - ((n : ℝ) * (m : ℝ))⁻¹ *
                                  ∑ i : Fin n, ∑ j : Fin m,
                                    (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2|
                            ≤ (1 / 2 : ℝ) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
                              + c801 * b1 ^ 2 * rstar
                              + c802 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))} ≥
                    1 - Real.exp (-t)
:= by
  /- @proof-region region.root.53f6ad73d60a begin -/
  refine ⟨131072, 1000000, by norm_num, by norm_num, ?_⟩
  intro d Ωs hΩs_sub hΩs_meas Px hPx_prob hPx_ac n m hn hm Ωp inst μ hμ_prob
  intro f0 𝓕 b1 b2 b3 rstar φ X U ε Y fhat
  intro hmodel hsup hf0_meas h𝓕_meas hdense hfixpt hmin
  intro t ht
  haveI := hμ_prob
  haveI := hPx_prob
  obtain ⟨hYeq, hYmeas, hXmeas, hUint, hUmean, hUindep, hUlaw, hUcont,
    hXindep, hXlaw, hb2nn, hUXmeas, hUexpint, hUexpbd, hUzero,
    hεindep, hεmeas, hεint, hεmean, hb3nn, hεexpint, hεexpbd, hεzero, hindep3⟩ := hmodel
  obtain ⟨hb1_sup, hf0_bound, h𝓕_bound⟩ := hsup
  obtain ⟨hrstar, hb1_fix, hsubroot, hφle, hfp⟩ := hfixpt
  have hfhat_mem : ∀ ω, fhat ω ∈ 𝓕 := fun ω => (hmin ω).1
  have hrad := (statopia_math_node_3039109636_0658e54a).2.2 b1 hb1_fix rstar hrstar
    n m hn hm t ht φ hsubroot hφle
  dsimp only at hrad
  obtain ⟨hr1ge, hr1pos, hr1num⟩ := hrad
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := pow_pos hb1_fix 2
  have hb1ne : b1 ≠ 0 := ne_of_gt hb1_fix
  have hfix : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ (T : Finset (Ωs → ℝ)), T.Nonempty →
        (∀ g ∈ T, Measurable g) → (∀ g ∈ T, g ∈ 𝓕) →
        (∀ g ∈ T, integratedSquaredError Px g f0 ≤ ρ') →
        (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              ⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|) ∂μ)
          ≤ b1 * φ (ρ' / b1 ^ 2) := by
    intro ρ' hρ' T hT hTmeas hTmem hTbound
    have hρ'ge : rstar ≤ ρ' / b1 ^ 2 := by
      rw [le_div_iff₀ hb1sq_pos]; linarith
    have hsq : b1 ^ 2 * (ρ' / b1 ^ 2) = ρ' := by field_simp
    have hfp' := hfp (ρ' / b1 ^ 2) hρ'ge
    rw [hsq] at hfp'
    have hcardpos : 0 < T.card := Finset.card_pos.mpr hT
    obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by omega⟩
    have hloc : finiteSubclassLocalizedRademacherAverage μ Px 𝓕 f0 ρ' X ≤ b1 * φ (ρ' / b1 ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hfp' (le_of_lt hb1_fix)
      rwa [show b1 * (b1⁻¹ * finiteSubclassLocalizedRademacherAverage μ Px 𝓕 f0 ρ' X)
            = finiteSubclassLocalizedRademacherAverage μ Px 𝓕 f0 ρ' X from by
            rw [mul_inv_cancel_left₀ hb1ne]] at h
    set e : Fin (k + 1) ≃ T := (finCongr hk).symm.trans T.equivFin.symm with he
    set GG : Fin (k + 1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} :=
      fun i => ⟨(e i).1, hTmem _ (e i).2, hTbound _ (e i).2⟩ with hGG
    have hsurj : ∀ g ∈ T, ∃ i : Fin (k + 1), (GG i).1 = g := by
      intro g hg
      obtain ⟨i, hi⟩ := e.surjective ⟨g, hg⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    have hbdpt : ∀ (ω : Ωp) (σ : Fin n → Fin m → Bool) (g : Ωs → ℝ), g ∈ T →
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))| ≤ 2 * b1 := by
      intro ω σ g hg
      have hgn : ∀ i' j', |g (X ω i' j') - f0 (X ω i' j')| ≤ 2 * b1 := by
        intro i' j'
        have h1 : |g (X ω i' j')| ≤ b1 := h𝓕_bound g (hTmem g hg) _
        have h2 : |f0 (X ω i' j')| ≤ b1 := hf0_bound _
        have h3 : |g (X ω i' j') + -f0 (X ω i' j')| ≤ |g (X ω i' j')| + |f0 (X ω i' j')| := by
          simpa using abs_add_le (g (X ω i' j')) (-f0 (X ω i' j'))
        calc |g (X ω i' j') - f0 (X ω i' j')| = |g (X ω i' j') + -f0 (X ω i' j')| := by rw [sub_eq_add_neg]
          _ ≤ |g (X ω i' j')| + |f0 (X ω i' j')| := h3
          _ ≤ b1 + b1 := add_le_add h1 h2
          _ = 2 * b1 := by ring
      have hNpos : (0:ℝ) < (n:ℝ)*(m:ℝ) := by
        have h := Nat.mul_pos (show 0 < n by omega) (show 0 < m by omega); exact_mod_cast h
      have hterm : ∀ i' j', |repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))| ≤ 2 * b1 := by
        intro i' j'
        rw [abs_mul, show |repeatedMeasuresRademacherSign (σ i' j')| = 1 from by unfold repeatedMeasuresRademacherSign; split <;> simp, one_mul]
        exact hgn i' j'
      have hsum : |∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))| ≤ (n:ℝ)*(m:ℝ) * (2*b1) := by
        calc |∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))|
            ≤ ∑ i' : Fin n, |∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i' : Fin n, ∑ j' : Fin m, |repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))| := by
              apply Finset.sum_le_sum; intro i' _; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i' : Fin n, ∑ j' : Fin m, (2*b1) := by
              apply Finset.sum_le_sum; intro i' _
              apply Finset.sum_le_sum; intro j' _
              exact hterm i' j'
          _ = (n:ℝ)*(m:ℝ)*(2*b1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      calc ((n:ℝ)*(m:ℝ))⁻¹ * |∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))|
          ≤ ((n:ℝ)*(m:ℝ))⁻¹ * ((n:ℝ)*(m:ℝ)*(2*b1)) := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hNpos))
        _ = 2 * b1 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have hsupi : ∀ {ι : Type} (U : Finset ι) (hU : U.Nonempty) (x : ι → ℝ), (∀ f, 0 ≤ x f) → (⨆ f ∈ U, x f) = U.sup' hU x := by
      intro ι U hU x hx
      have h0 : 0 ≤ U.sup' hU x := by obtain ⟨g, hg⟩ := hU; exact le_trans (hx g) (Finset.le_sup' x hg)
      apply le_antisymm
      · exact Real.iSup_le (fun f => Real.iSup_le (fun hf => Finset.le_sup' x hf) h0) h0
      · apply (Finset.sup'_le_iff hU x).mpr
        intro b hb
        have hbdd : BddAbove (Set.range (fun f => ⨆ (_ : f ∈ U), x f)) := by
          refine ⟨U.sup' hU x, ?_⟩; rintro _ ⟨f, rfl⟩; exact Real.iSup_le (fun hf => Finset.le_sup' x hf) h0
        have hin : (⨆ (_ : b ∈ U), x b) ≤ x b := Real.iSup_le (fun _ => le_refl (x b)) (hx b)
        have hig : x b ≤ ⨆ (_ : b ∈ U), x b := le_ciSup ⟨x b, by rintro _ ⟨_, rfl⟩; exact le_refl (x b)⟩ hb
        calc x b = ⨆ (_ : b ∈ U), x b := (le_antisymm hin hig).symm
          _ ≤ ⨆ f, ⨆ (_ : f ∈ U), x f := le_ciSup hbdd b
    have hpt : ∀ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool,
          ⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|)
        = finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k GG := by
      intro ω
      rw [finiteSubclassRademacherAverage]
      congr 1
      apply Finset.sum_congr rfl
      intro σ hσ
      have hTc : (⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|)
          = T.sup' hT (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|) :=
        hsupi T hT _ (fun g => abs_nonneg _)
      have himg : T.sup' hT (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|)
          = (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|) := by
        apply le_antisymm
        · apply (Finset.sup'_le_iff hT _).mpr
          intro g hg
          obtain ⟨i, hi⟩ := hsurj g hg
          rw [← hi]
          exact Finset.le_sup' (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|) (Finset.mem_univ i)
        · apply (Finset.sup'_le_iff Finset.univ_nonempty _).mpr
          intro i _
          exact Finset.le_sup' (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (g (X ω i' j') - f0 (X ω i' j'))|) ((e i).2)
      have hbddU : BddAbove (Set.range (fun i : Fin (k + 1) => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|)) := by
        refine ⟨2 * b1, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hbdpt ω σ (GG i).1 (e i).2
      have h0sup : (0:ℝ) ≤ (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|) (Finset.mem_univ 0))
      have hUc : (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|)
          = ⨆ i : Fin (k + 1), |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))| := by
        apply le_antisymm
        · apply (Finset.sup'_le_iff Finset.univ_nonempty _).mpr
          intro i _
          exact le_ciSup hbddU i
        · exact Real.iSup_le (fun i => Finset.le_sup' (fun i => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((GG i).1 (X ω i' j') - f0 (X ω i' j'))|) (Finset.mem_univ i)) h0sup
      rw [hTc, himg, hUc]
    have heqint : (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            ⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|) ∂μ)
        = ∫ ω, finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k GG ∂μ := by
      congr 1; funext ω; exact hpt ω
    rw [heqint]
    have hle : (∫ ω, finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k GG ∂μ)
        ≤ finiteSubclassLocalizedRademacherAverage μ Px 𝓕 f0 ρ' X := by
      have hNpos : (0:ℝ) < (n:ℝ)*(m:ℝ) := by
        have h := Nat.mul_pos (show 0 < n by omega) (show 0 < m by omega); exact_mod_cast h
      have hcardpos : (0:ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
        haveI : Nonempty (Fin n → Fin m → Bool) := ⟨fun _ _ => false⟩
        exact_mod_cast Fintype.card_pos
      have hgen : ∀ (ω : Ωp) (f : Ωs → ℝ), f ∈ 𝓕 → ∀ (σ : Fin n → Fin m → Bool),
          |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))| ≤ 2 * b1 := by
        intro ω f hf σ
        have hgn : ∀ i' j', |f (X ω i' j') - f0 (X ω i' j')| ≤ 2 * b1 := by
          intro i' j'
          have h1 : |f (X ω i' j')| ≤ b1 := h𝓕_bound f hf _
          have h2 : |f0 (X ω i' j')| ≤ b1 := hf0_bound _
          have h3 : |f (X ω i' j') + -f0 (X ω i' j')| ≤ |f (X ω i' j')| + |f0 (X ω i' j')| := by
            simpa using abs_add_le (f (X ω i' j')) (-f0 (X ω i' j'))
          calc |f (X ω i' j') - f0 (X ω i' j')| = |f (X ω i' j') + -f0 (X ω i' j')| := by rw [sub_eq_add_neg]
            _ ≤ |f (X ω i' j')| + |f0 (X ω i' j')| := h3
            _ ≤ b1 + b1 := add_le_add h1 h2
            _ = 2 * b1 := by ring
        have hterm : ∀ i' j', |repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))| ≤ 2 * b1 := by
          intro i' j'
          rw [abs_mul, show |repeatedMeasuresRademacherSign (σ i' j')| = 1 from by unfold repeatedMeasuresRademacherSign; split <;> simp, one_mul]
          exact hgn i' j'
        have hsum : |∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))| ≤ (n:ℝ)*(m:ℝ) * (2*b1) := by
          calc |∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))|
              ≤ ∑ i' : Fin n, |∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i' : Fin n, ∑ j' : Fin m, |repeatedMeasuresRademacherSign (σ i' j') * (f (X ω i' j') - f0 (X ω i' j'))| := by
                apply Finset.sum_le_sum; intro i' _; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i' : Fin n, ∑ j' : Fin m, (2*b1) := by
                apply Finset.sum_le_sum; intro i' _
                apply Finset.sum_le_sum; intro j' _
                exact hterm i' j'
            _ = (n:ℝ)*(m:ℝ)*(2*b1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
        calc ((n:ℝ)*(m:ℝ))⁻¹ * _ ≤ ((n:ℝ)*(m:ℝ))⁻¹ * ((n:ℝ)*(m:ℝ)*(2*b1)) := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hNpos))
          _ = 2 * b1 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
      have FSRA_le : ∀ (k' : ℕ) (g' : Fin (k'+1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}) (ω : Ωp),
          finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k' g' ≤ 2 * b1 := by
        intro k' g' ω
        rw [finiteSubclassRademacherAverage]
        have hsum2 : ∑ σ : Fin n → Fin m → Bool, ⨆ i : Fin (k'+1), |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((g' i).1 (X ω i' j') - f0 (X ω i' j'))| ≤ ∑ σ : Fin n → Fin m → Bool, (2*b1) := by
          apply Finset.sum_le_sum; intro σ _
          exact Real.iSup_le (fun i => hgen ω (g' i).1 (g' i).2.1 σ) (by linarith [hb1_fix])
        calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, ⨆ i : Fin (k'+1), |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i' : Fin n, ∑ j' : Fin m, repeatedMeasuresRademacherSign (σ i' j') * ((g' i).1 (X ω i' j') - f0 (X ω i' j'))|
            ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, (2*b1) := mul_le_mul_of_nonneg_left hsum2 (le_of_lt (inv_pos.mpr hcardpos))
          _ = 2 * b1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcardpos), one_mul]
      have FSRA_nn : ∀ (k' : ℕ) (g' : Fin (k'+1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}) (ω : Ωp),
          0 ≤ finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k' g' := by
        intro k' g' ω
        rw [finiteSubclassRademacherAverage]
        apply mul_nonneg (le_of_lt (inv_pos.mpr hcardpos))
        apply Finset.sum_nonneg
        intro σ _
        exact Real.iSup_nonneg (fun i => abs_nonneg _)
      have Fb : ∀ (k' : ℕ) (g' : Fin (k'+1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}),
          (∫ ω, finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k' g' ∂μ) ≤ 2 * b1 := by
        intro k' g'
        have h := MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun ω => FSRA_nn k' g' ω))
          (integrable_const (2 * b1) : Integrable (fun _ : Ωp => 2 * b1) μ)
          (Filter.Eventually.of_forall (fun ω => FSRA_le k' g' ω))
        simpa [MeasureTheory.integral_const] using h
      rw [finiteSubclassLocalizedRademacherAverage]
      have hbdd_inner : BddAbove (Set.range (fun g' : Fin (k+1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'} => ∫ ω, finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k g' ∂μ)) :=
        ⟨2 * b1, by rintro _ ⟨g', rfl⟩; exact Fb k g'⟩
      refine le_trans (le_ciSup hbdd_inner GG) ?_
      have hbdd_outer : BddAbove (Set.range (fun k' : ℕ => ⨆ (g' : Fin (k'+1) → {f : Ωs → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'}), ∫ ω, finiteSubclassRademacherAverage Px 𝓕 f0 ρ' (X ω) k' g' ∂μ)) :=
        ⟨2 * b1, by rintro _ ⟨k', rfl⟩; exact Real.iSup_le (fun g' => Fb k' g') (by linarith [hb1_fix])⟩
      exact le_ciSup hbdd_outer k
    exact le_trans hle hloc
  set R : ℝ := 2 * 131072 * b1 ^ 2 * rstar + 2 * 1000000 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ)) with hRdef
  have hRge : b1 ^ 2 * rstar ≤ R := hr1ge
  have hRpos : 0 < R := hr1pos
  have hRnum : 160 * b1 ^ 2 * φ (R / b1 ^ 2) / R
      + Real.sqrt (8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * R))
      + 140 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * R) ≤ 1 / 2 := hr1num
  have hpeel : ∀ (S : Finset (Ωs → ℝ)), (∀ f ∈ S, f ∈ 𝓕) →
      (∫ ω, (⨆ f ∈ S, |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2) /
              (integratedSquaredError Px f f0 + R)|) ∂μ) ≤ 80 * b1 ^ 2 * φ (R / b1 ^ 2) / R := by
    intro S hS
    exact statopia_math_node_3586376209_0a0d3e42 μ Px n m hn hm X hXmeas hXindep hXlaw
      𝓕 f0 hf0_meas b1 hb1_fix hf0_bound h𝓕_meas h𝓕_bound rstar hrstar φ hsubroot hfix R hRge S hS
  let Wfun : Ωp → Fin (n * m) → (↥𝓕) → ℝ := fun ω i f =>
    (integratedSquaredError Px f.1 f0 -
        (f.1 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) -
          f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) /
      (integratedSquaredError Px f.1 f0 + R)
  have hsSup : sSup {y : ℝ | ∃ (S : Finset (↥𝓕)) (hS : S.Nonempty),
      y = ∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ}
      ≤ 80 * b1 ^ 2 * φ (R / b1 ^ 2) / R := by
    classical
    have hφnn : 0 ≤ φ (R / b1 ^ 2) := by
      have h1 : rstar ≤ R / b1 ^ 2 := by rw [le_div_iff₀ hb1sq_pos]; linarith [hRge]
      have h3 : 0 < Real.sqrt (R / b1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h2 := hsubroot.1 _ h1
      have : φ (R / b1 ^ 2) / Real.sqrt (R / b1 ^ 2) * Real.sqrt (R / b1 ^ 2) = φ (R / b1 ^ 2) :=
        div_mul_cancel₀ _ (ne_of_gt h3)
      rw [← this]; exact mul_nonneg h2 (le_of_lt h3)
    have hbound_nn : 0 ≤ 80 * b1 ^ 2 * φ (R / b1 ^ 2) / R :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b1)) hφnn) (le_of_lt hRpos)
    have hNcast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by push_cast; ring
    apply Real.sSup_le _ hbound_nn
    rintro y ⟨S, hS, rfl⟩
    set S' : Finset (Ωs → ℝ) := S.image Subtype.val with hS'def
    have hS'ne : S'.Nonempty := hS.image _
    have hS'mem : ∀ g ∈ S', g ∈ 𝓕 := by
      intro g hg; rw [hS'def] at hg; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg; exact f.2
    have hWsum : ∀ (f : ↥𝓕) (ω' : Ωp), ∑ i : Fin (n * m), Wfun ω' i f
        = ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px f.1 f0 - (f.1 (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px f.1 f0 + R) := by
      intro f ω'
      rw [show ∑ i : Fin (n * m), Wfun ω' i f
            = ∑ i : Fin (n * m), (integratedSquaredError Px f.1 f0 - (f.1 (X ω' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) / (integratedSquaredError Px f.1 f0 + R) from
            Finset.sum_congr rfl (fun i _ => by simp only [Wfun]),
          Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m => (integratedSquaredError Px f.1 f0 - (f.1 (X ω' p.1 p.2) - f0 (X ω' p.1 p.2)) ^ 2) / (integratedSquaredError Px f.1 f0 + R)),
          Fintype.sum_prod_type]
    have hpt : ∀ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|)
        = ⨆ g ∈ S', |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px g f0 - (g (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px g f0 + R)| := by
      intro ω'
      have hχ : ∀ f : ↥𝓕, |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|
          = |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px f.1 f0 - (f.1 (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px f.1 f0 + R)| := by
        intro f; rw [hWsum f ω', hNcast]
      have hsupi : ∀ (x : (Ωs → ℝ) → ℝ), (∀ f, 0 ≤ x f) → (⨆ f ∈ S', x f) = S'.sup' hS'ne x := by
        intro x hx
        have h0 : 0 ≤ S'.sup' hS'ne x := by
          obtain ⟨g, hg⟩ := hS'ne
          exact le_trans (hx g) (Finset.le_sup' x hg)
        apply le_antisymm
        · exact Real.iSup_le (fun f => Real.iSup_le (fun hf => Finset.le_sup' x hf) h0) h0
        · apply (Finset.sup'_le_iff hS'ne x).mpr
          intro b hb
          have hbdd : BddAbove (Set.range (fun f => ⨆ (_ : f ∈ S'), x f)) := by
            refine ⟨S'.sup' hS'ne x, ?_⟩
            rintro _ ⟨f, rfl⟩
            exact Real.iSup_le (fun hf => Finset.le_sup' x hf) h0
          have hinner_le : (⨆ (_ : b ∈ S'), x b) ≤ x b := Real.iSup_le (fun _ => le_refl (x b)) (hx b)
          have hinner_ge : x b ≤ ⨆ (_ : b ∈ S'), x b :=
            le_ciSup ⟨x b, by rintro _ ⟨_, rfl⟩; exact le_refl (x b)⟩ hb
          calc x b = ⨆ (_ : b ∈ S'), x b := (le_antisymm hinner_le hinner_ge).symm
            _ ≤ ⨆ f, ⨆ (_ : f ∈ S'), x f := le_ciSup hbdd b
      have himg : S.sup' hS (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px f.1 f0 - (f.1 (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px f.1 f0 + R)|)
          = S'.sup' hS'ne (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px g f0 - (g (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px g f0 + R)|) := by
        apply le_antisymm
        · apply (Finset.sup'_le_iff hS _).mpr
          intro f hf
          have hmem : f.1 ∈ S' := by rw [hS'def]; exact Finset.mem_image_of_mem Subtype.val hf
          exact Finset.le_sup' (fun g => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px g f0 - (g (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px g f0 + R)|) hmem
        · apply (Finset.sup'_le_iff hS'ne _).mpr
          intro g hg
          rw [hS'def] at hg
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
          exact Finset.le_sup' (fun f' : ↥𝓕 => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px f'.1 f0 - (f'.1 (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px f'.1 f0 + R)|) hf
      rw [show (fun f : ↥𝓕 => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|)
            = (fun f : ↥𝓕 => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px f.1 f0 - (f.1 (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px f.1 f0 + R)|) from funext hχ,
          himg, hsupi _ (fun g => abs_nonneg _)]
    rw [show (∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ)
          = ∫ ω', (⨆ g ∈ S', |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (integratedSquaredError Px g f0 - (g (X ω' i j) - f0 (X ω' i j)) ^ 2) / (integratedSquaredError Px g f0 + R)|) ∂μ from by
        congr 1; funext ω'; exact hpt ω']
    exact hpeel S' hS'mem
  have hWfacts : ∀ (f : ↥𝓕) (i : Fin (n * m)),
      Measurable (fun ω => Wfun ω i f) ∧ (∫ ω, Wfun ω i f ∂μ) = 0 ∧
      (∀ ω, |Wfun ω i f| ≤ 4 * b1 ^ 2 / R) ∧
      (∫ ω, (Wfun ω i f) ^ 2 ∂μ) ≤ b1 ^ 2 / R := by
    intro f i
    have hpm := statopia_math_node_1935500225_d82177ab μ Px n m hn hm X hXmeas hXindep
      (fun i j => hXlaw (i, j)) b1 hb1_fix f0 hf0_meas hf0_bound f.1 (h𝓕_meas f.1 f.2)
      (h𝓕_bound f.1 f.2) R hRpos
    obtain ⟨_, _, hper, _⟩ := hpm
    obtain ⟨_, _, hWmeas, _, hWmean, hWbound, hWmom, _⟩ := hper (finProdFinEquiv.symm i)
    exact ⟨hWmeas, hWmean, hWbound, hWmom⟩
  have hbound : 2 * (sSup {y : ℝ | ∃ (S : Finset (↥𝓕)) (hS : S.Nonempty),
        y = ∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ})
      + Real.sqrt (8 * (b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ))
      + 35 * (4 * b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ) ≤ 1 / 2 := by
    have hNcast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by push_cast; ring
    have h2 : 2 * (sSup {y : ℝ | ∃ (S : Finset (↥𝓕)) (hS : S.Nonempty),
        y = ∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ})
        ≤ 160 * b1 ^ 2 * φ (R / b1 ^ 2) / R := by
      calc 2 * (sSup {y : ℝ | ∃ (S : Finset (↥𝓕)) (hS : S.Nonempty),
            y = ∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ})
          ≤ 2 * (80 * b1 ^ 2 * φ (R / b1 ^ 2) / R) := by
            apply mul_le_mul_of_nonneg_left hsSup; norm_num
        _ = 160 * b1 ^ 2 * φ (R / b1 ^ 2) / R := by ring
    have key : Real.sqrt (8 * (b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ))
        = Real.sqrt (8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * R)) := by
      rw [hNcast]; congr 1; field_simp
    have key2 : 35 * (4 * b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ)
        = 140 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * R) := by
      rw [hNcast]; field_simp; ring
    rw [key, key2]
    linarith [h2, hRnum]
  have h_indep : iIndepFun (fun i : Fin (n * m) => fun ω => fun f : ↥𝓕 => Wfun ω i f) μ := by
    have hXindep' : iIndepFun (fun i : Fin (n * m) => fun ω => X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) μ :=
      hXindep.precomp finProdFinEquiv.symm.injective
    have hmeasg : ∀ i : Fin (n * m), Measurable (fun x : Ωs => fun f : ↥𝓕 =>
        (integratedSquaredError Px f.1 f0 - (f.1 x - f0 x) ^ 2) / (integratedSquaredError Px f.1 f0 + R)) := by
      intro i
      apply measurable_pi_iff.mpr
      intro f
      have hf : Measurable f.1 := h𝓕_meas f.1 f.2
      have h1 : Measurable (fun x : Ωs => (f.1 x - f0 x) ^ 2) := by
        have h := (hf.sub hf0_meas); simpa only [pow_two] using h.mul h
      exact (measurable_const.sub h1).div measurable_const
    have hcomp := hXindep'.comp (fun (_ : Fin (n * m)) (x : Ωs) => fun f : ↥𝓕 =>
        (integratedSquaredError Px f.1 f0 - (f.1 x - f0 x) ^ 2) / (integratedSquaredError Px f.1 f0 + R)) hmeasg
    simpa only [Wfun, Function.comp] using hcomp
  -- Uniform concentration is applied only after verifying that this process
  -- is determined by a countable class. Bounded dominated convergence controls
  -- the population error in the normalizing denominator.
  have hW_separable : ∃ S : Set (↥𝓕), S.Countable ∧
      ∀ f : ↥𝓕, ∃ u : ℕ → (↥𝓕), (∀ k, u k ∈ S) ∧
        ∀ (ω : Ωp) (i : Fin (n * m)),
          Filter.Tendsto (fun k => Wfun ω i (u k)) Filter.atTop
            (nhds (Wfun ω i f)) := by
    obtain ⟨G, hG_count, hG_sub, hG_dense⟩ := hdense
    haveI : Countable {g : Ωs → ℝ // g ∈ G} := hG_count
    let embed : {g : Ωs → ℝ // g ∈ G} → (↥𝓕) := fun g => ⟨g.1, hG_sub g.2⟩
    refine ⟨Set.range embed, Set.countable_range embed, ?_⟩
    intro f
    obtain ⟨g, hg_mem, hg_tend⟩ := hG_dense f.1 f.2
    let u : ℕ → (↥𝓕) := fun k => ⟨g k, hG_sub (hg_mem k)⟩
    refine ⟨u, ?_, ?_⟩
    · intro k
      exact ⟨⟨g k, hg_mem k⟩, rfl⟩
    · have hC_tend : Filter.Tendsto
          (fun k : ℕ => integratedSquaredError Px (g k) f0) Filter.atTop
          (nhds (integratedSquaredError Px f.1 f0)) := by
        have hmeas : ∀ k : ℕ,
            AEStronglyMeasurable (fun x => (g k x - f0 x) ^ 2) Px := by
          intro k
          have hm := (h𝓕_meas (g k) (hG_sub (hg_mem k))).sub hf0_meas
          have hm2 : Measurable (fun x => (g k x - f0 x) ^ 2) := by
            simpa only [pow_two] using hm.mul hm
          exact hm2.aestronglyMeasurable
        have hbound : ∀ k : ℕ, ∀ᵐ x ∂Px,
            ‖(g k x - f0 x) ^ 2‖ ≤ (2 * b1) ^ 2 := by
          intro k
          refine Filter.Eventually.of_forall (fun x => ?_)
          have habs : |g k x - f0 x| ≤ 2 * b1 := by
            calc |g k x - f0 x| ≤ |g k x| + |f0 x| := abs_sub _ _
              _ ≤ 2 * b1 := by
                linarith [h𝓕_bound (g k) (hG_sub (hg_mem k)) x, hf0_bound x]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq,
            abs_of_pos (by linarith : (0 : ℝ) < 2 * b1)]
          exact habs
        have hconv : ∀ᵐ x ∂Px, Filter.Tendsto
            (fun k : ℕ => (g k x - f0 x) ^ 2) Filter.atTop
            (nhds ((f.1 x - f0 x) ^ 2)) :=
          Filter.Eventually.of_forall (fun x =>
            ((hg_tend x).sub tendsto_const_nhds).pow 2)
        exact MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ : Ωs => (2 * b1) ^ 2) hmeas (integrable_const _) hbound hconv
      intro ω i
      have hC_nonneg : 0 ≤ integratedSquaredError Px f.1 f0 :=
        integral_nonneg (fun _ => sq_nonneg _)
      have hden : integratedSquaredError Px f.1 f0 + R ≠ 0 := by
        linarith [hRpos]
      have hpoint : Filter.Tendsto (fun k : ℕ =>
          (g k (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) -
            f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2)
          Filter.atTop (nhds
            ((f.1 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) -
              f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2)) :=
        ((hg_tend (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).sub
          tendsto_const_nhds).pow 2
      simpa only [Wfun, u] using
        (hC_tend.sub hpoint).div (hC_tend.add tendsto_const_nhds) hden
  have hTal := ExternalRevision_c4dc75bc954da59b692294af14480d897fd899669225620c9ca307a80cdcacba.citation
    μ (n * m) (by
      have h1 : 0 < n := by omega
      have h2 : 0 < m := by omega
      have h3 := Nat.mul_pos h1 h2
      omega)
    (↥𝓕) Wfun hW_separable (4 * b1 ^ 2 / R) (b1 ^ 2 / R)
    (by positivity) (by positivity)
    h_indep
    (fun i f => Filter.Eventually.of_forall (hWfacts f i).2.2.1)
    (fun i f => (hWfacts f i).1)
    (fun i f => (hWfacts f i).2.1)
    (fun i f => (hWfacts f i).2.2.2) t ht
  have hmeasure1 :
      {ω : Ωp | (⨆ f : ↥𝓕, |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i f|) ≤
          2 * (sSup {y : ℝ | ∃ (S : Finset (↥𝓕)) (hS : S.Nonempty),
                y = ∫ ω', S.sup' hS (fun f => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω' i f|) ∂μ})
            + Real.sqrt (8 * (b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ))
            + 35 * (4 * b1 ^ 2 / R) * t / ((n * m : ℕ) : ℝ)}
        ⊆ {ω : Ωp | (⨆ f : ↥𝓕, |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i f|) ≤ 1 / 2} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    linarith [hbound]
  have hsubset :
      {ω : Ωp | (⨆ f : ↥𝓕, |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i f|) ≤ 1 / 2}
        ⊆ {ω : Ωp | |∫ (x : Ωs), (fhat ω x - f0 x) ^ 2 ∂Px
              - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2|
            ≤ (1 / 2 : ℝ) * ∫ (x : Ωs), (fhat ω x - f0 x) ^ 2 ∂Px
              + 131072 * b1 ^ 2 * rstar + 1000000 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    set A : ℝ := ∫ (x : Ωs), (fhat ω x - f0 x) ^ 2 ∂Px with hA
    set G : ℝ := ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 with hG
    have hNcast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by push_cast; ring
    have hNpos : (0:ℝ) < ((n * m : ℕ) : ℝ) := by
      have h3 := Nat.mul_pos (show 0 < n by omega) (show 0 < m by omega); exact_mod_cast h3
    have hA0 : 0 ≤ A := by
      rw [hA]; exact Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px (fhat ω) f0
    have hden : 0 < A + R := by linarith [hA0, hRpos]
    have hbdd : BddAbove (Set.range (fun f : ↥𝓕 => |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i f|)) := by
      refine ⟨4 * b1 ^ 2 / R, ?_⟩
      rintro _ ⟨f, rfl⟩
      show |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i f| ≤ 4 * b1 ^ 2 / R
      have hb : ∀ i : Fin (n * m), |Wfun ω i f| ≤ 4 * b1 ^ 2 / R := fun i => (hWfacts f i).2.2.1 ω
      have hsum : |∑ i : Fin (n * m), Wfun ω i f| ≤ ∑ i : Fin (n * m), (4 * b1 ^ 2 / R) := by
        calc |∑ i : Fin (n * m), Wfun ω i f| ≤ ∑ i : Fin (n * m), |Wfun ω i f| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (n * m), (4 * b1 ^ 2 / R) := Finset.sum_le_sum (fun i _ => hb i)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      calc ((n * m : ℕ) : ℝ)⁻¹ * |∑ i : Fin (n * m), Wfun ω i f|
          ≤ ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), (4 * b1 ^ 2 / R) :=
            mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hNpos))
        _ = 4 * b1 ^ 2 / R := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have hterm : |((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i ⟨fhat ω, hfhat_mem ω⟩| ≤ 1 / 2 :=
      le_trans (le_ciSup hbdd ⟨fhat ω, hfhat_mem ω⟩) hω
    have hg : ∀ i : Fin (n * m), Wfun ω i ⟨fhat ω, hfhat_mem ω⟩ =
        (A - (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) / (A + R) := by
      intro i; simp only [Wfun, integratedSquaredError, hA]
    have hsum_eq : ∑ i : Fin (n * m), (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2
        = ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 := by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m => (fhat ω (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2),
        Fintype.sum_prod_type]
    have hGN : ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2 = G := by
      rw [hsum_eq, hG, hNcast]
    have hmul : ((n * m : ℕ) : ℝ)⁻¹ * (((n * m : ℕ) : ℝ) * A) = A := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have hWeq : ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n * m), Wfun ω i ⟨fhat ω, hfhat_mem ω⟩ = (A - G) / (A + R) := by
      have hS : ∑ i : Fin (n * m), Wfun ω i ⟨fhat ω, hfhat_mem ω⟩
          = (((n * m : ℕ) : ℝ) * A - ∑ i : Fin (n * m), (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) / (A + R) := by
        have h1 : ∑ i : Fin (n * m), Wfun ω i ⟨fhat ω, hfhat_mem ω⟩
            = ∑ i : Fin (n * m), (A - (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) / (A + R) :=
          Finset.sum_congr rfl (fun i _ => hg i)
        rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hX : ((n * m : ℕ) : ℝ)⁻¹ * (((n * m : ℕ) : ℝ) * A - ∑ i : Fin (n * m), (fhat ω (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - f0 (X ω (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) ^ 2) = A - G := by
        rw [mul_sub, hmul, hGN]
      rw [hS, ← mul_div_assoc, hX]
    rw [hWeq] at hterm
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden] at hterm
    have hkey : (1 / 2 : ℝ) * (A + R)
        = 1 / 2 * A + (131072 * b1 ^ 2 * rstar + 1000000 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))) := by
      rw [hRdef]; ring
    linarith [hterm, hkey]
  exact le_trans (le_trans hTal (measureReal_mono hmeasure1)) (measureReal_mono hsubset)
  /- @proof-region region.root.53f6ad73d60a end -/

end
-- Main formalization revision f969759b5f8380dff10b7b24

-- Main formalization revision f969759b5f8380dff10b7b243230b622c258819ba68792288a01a1aca124d66a

