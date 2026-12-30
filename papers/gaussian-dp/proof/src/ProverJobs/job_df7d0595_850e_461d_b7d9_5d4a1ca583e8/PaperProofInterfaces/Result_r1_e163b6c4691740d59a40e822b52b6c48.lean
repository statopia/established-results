import Lean
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.ExternalNodes.Node_1e27764c402f458eb415
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.ExternalNodes.Node_884320a0cba9455a802a
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Vocabulary
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.ProvedNodes
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Base

namespace PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

theorem Theorem_3_5
    {Ω : Type u} [MeasurableSpace Ω]
    (μ ν : (n : ℕ) → Fin n → Measure Ω)
    (hμ : ∀ (n : ℕ) (i : Fin n), IsProbabilityMeasure (μ n i))
    (hν : ∀ (n : ℕ) (i : Fin n), IsProbabilityMeasure (ν n i))
    (hsym : ∀ (n : ℕ) (i : Fin n),
      IsSymmetricTradeOff.{u} (tradeOff (μ n i) (ν n i)))
    (K s : ℝ) (hK : 0 ≤ K) (hs : 0 < s)
    (h1 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kl (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (ENNReal.ofReal K)))
    (h2 : Tendsto
      (fun n : ℕ => Finset.univ.sup (fun i : Fin n => kl (tradeOff (μ n i) (ν n i))))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (h3 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (ENNReal.ofReal (s ^ 2))))
    (h4 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kappa3 (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (0 : ℝ≥0∞)))
    : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        |tradeOff (Measure.pi (fun i : Fin n => μ n i))
                  (Measure.pi (fun i : Fin n => ν n i)) α
          - gaussianTradeOff (2 * K / s) α| < ε
:= by
  /- @proof-region region.root.7fb66191edb2 begin -/
  intro ε hε
  let F : ℕ → ℝ → ℝ := fun n α =>
    tradeOff (Measure.pi (fun i : Fin n => μ n i))
      (Measure.pi (fun i : Fin n => ν n i)) α
  let G : ℝ → ℝ := fun α => gaussianTradeOff (2 * K / s) α
  have hmu_nonneg : 0 ≤ 2 * K / s :=
    div_nonneg (mul_nonneg (by norm_num) hK) (le_of_lt hs)
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    exact (gaussian_tradeoff_formula_continuity_e0a4cd60.2.2 (2 * K / s) hmu_nonneg).2.2.2.2
  have tradeOff_antitone : ∀ {Ω' : Type u} [MeasurableSpace Ω']
      (P Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      tradeOff P Q b ≤ tradeOff P Q a := by
    intro Ω' _ P Q _ _ a b ha hab
    let S : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : Ω' → ℝ, Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧ y = 1 - ∫ ω, φ ω ∂Q}
    have hsub : S a ⊆ S b := by
      intro y hy
      rcases hy with ⟨φ, hmeas, hbound, hle, rfl⟩
      exact ⟨φ, hmeas, hbound, le_trans hle hab, rfl⟩
    have hnonempty : (S a).Nonempty := by
      refine ⟨1, fun _ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro ω
        norm_num
      · simpa using ha.1
      · simp
    have hbdd : BddBelow (S b) := by
      refine ⟨0, ?_⟩
      intro y hy
      rcases hy with ⟨φ, hmeas, hbound, _, rfl⟩
      have hφ_int : Integrable φ Q := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
        exact (hbound ω).2
      have h1_int : Integrable (fun _ : Ω' => (1 : ℝ)) Q :=
        integrable_const (1 : ℝ)
      have hint_le : ∫ ω, φ ω ∂Q ≤ 1 := by
        have h := integral_mono hφ_int h1_int (fun ω => (hbound ω).2)
        simpa using h
      linarith
    change sInf (S a) ≥ sInf (S b)
    exact csInf_le_csInf hbdd hnonempty hsub
  have tradeOff_bounds : ∀ {Ω' : Type u} [MeasurableSpace Ω']
      (P Q : Measure Ω') [IsProbabilityMeasure Q] {a : ℝ},
      a ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff P Q a ≤ 1 ∧ 0 ≤ tradeOff P Q a := by
    intro Ω' _ P Q _ a ha
    let S0 : Set ℝ := {y : ℝ | ∃ φ : Ω' → ℝ, Measurable φ ∧
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ a ∧ y = 1 - ∫ ω, φ ω ∂Q}
    change sInf S0 ≤ 1 ∧ 0 ≤ sInf S0
    have hbdd : BddBelow S0 := by
      refine ⟨0, ?_⟩
      intro y hy
      rcases hy with ⟨φ, hmeas, hbound, _, rfl⟩
      have hφ_int : Integrable φ Q := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
        exact (hbound ω).2
      have h1_int : Integrable (fun _ : Ω' => (1 : ℝ)) Q :=
        integrable_const (1 : ℝ)
      have hint_le : ∫ ω, φ ω ∂Q ≤ 1 := by
        have h := integral_mono hφ_int h1_int (fun ω => (hbound ω).2)
        simpa using h
      linarith
    have hnonempty : S0.Nonempty :=
      ⟨1, fun _ => 0, measurable_const, by intro ω; norm_num,
        by simpa using ha.1, by simp⟩
    constructor
    · exact csInf_le hbdd
        ⟨fun _ => 0, measurable_const, by intro ω; norm_num,
          by simpa using ha.1, by simp⟩
    · apply le_csInf hnonempty
      intro y hy
      rcases hy with ⟨φ, hmeas, hbound, _, rfl⟩
      have hφ_int : Integrable φ Q := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
        exact (hbound ω).2
      have h1_int : Integrable (fun _ : Ω' => (1 : ℝ)) Q :=
        integrable_const (1 : ℝ)
      have hint_le : ∫ ω, φ ω ∂Q ≤ 1 := by
        have h := integral_mono hφ_int h1_int (fun ω => (hbound ω).2)
        simpa using h
      linarith
  have hanti : ∀ n : ℕ, AntitoneOn (F n) (Set.Icc (0 : ℝ) 1) := by
    intro n a ha b hb hab
    haveI : ∀ i : Fin n, IsProbabilityMeasure (μ n i) := hμ n
    haveI : ∀ i : Fin n, IsProbabilityMeasure (ν n i) := hν n
    have h := tradeOff_antitone (Ω' := (Fin n → Ω))
      (Measure.pi (fun i : Fin n => μ n i))
      (Measure.pi (fun i : Fin n => ν n i)) ha hab
    simpa [F] using h
  let f : (n : ℕ) → Fin n → ℝ → ℝ := fun n i => tradeOff (μ n i) (ν n i)
  let M : ℕ → ℝ := fun n =>
    (Finset.univ.sup (fun i : Fin n => kl (f n i))).toReal
  let Kr : ℕ → ℝ := fun n => ∑ i : Fin n, (kl (f n i)).toReal
  let K2r : ℕ → ℝ := fun n => ∑ i : Fin n, (kappa2 (f n i)).toReal
  let Q : ℕ → ℝ := fun n => ∑ i : Fin n, ((kl (f n i)).toReal) ^ 2
  let D : ℕ → ℝ := fun n => K2r n - Q n
  have hsumkl_lt : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin n, kl (f n i)) < ⊤ :=
    h1.eventually (Iio_mem_nhds ENNReal.ofReal_lt_top)
  have hsumk2_lt : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin n, kappa2 (f n i)) < ⊤ :=
    h3.eventually (Iio_mem_nhds ENNReal.ofReal_lt_top)
  rw [Filter.eventually_atTop] at hsumkl_lt hsumk2_lt
  rcases hsumkl_lt with ⟨Nkl, hNkl⟩
  rcases hsumk2_lt with ⟨Nk2, hNk2⟩
  let N0 : ℕ := max Nkl Nk2
  have hDfin : ∀ n ≥ N0,
      (∀ i : Fin n,
        kl (f n i) < ⊤ ∧ kappa2 (f n i) < ⊤) ∧
      (∑ i : Fin n, kl (f n i)) < ⊤ ∧
      (∑ i : Fin n, kappa2 (f n i)) < ⊤ := by
    intro n hn
    have hnkl : Nkl ≤ n := le_trans (le_max_left _ _) hn
    have hnk2 : Nk2 ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨?_, hNkl n hnkl, hNk2 n hnk2⟩
    intro i
    have hkl_le : kl (f n i) ≤ ∑ j : Fin n, kl (f n j) :=
      Finset.single_le_sum (f := fun j : Fin n => kl (f n j))
        (fun j _ => zero_le _) (Finset.mem_univ i)
    have hk2_le : kappa2 (f n i) ≤ ∑ j : Fin n, kappa2 (f n j) :=
      Finset.single_le_sum (f := fun j : Fin n => kappa2 (f n j))
        (fun j _ => zero_le _) (Finset.mem_univ i)
    exact ⟨lt_of_le_of_lt hkl_le (hNkl n hnkl),
      lt_of_le_of_lt hk2_le (hNk2 n hnk2)⟩
  have hM0 : Tendsto M atTop (𝓝 (0 : ℝ)) := by
    have h := (ENNReal.tendsto_toReal
      (show (0 : ℝ≥0∞) ≠ ⊤ from ne_of_lt ENNReal.zero_lt_top)).comp h2
    simpa [M, f] using h
  have hsumkl_toReal : Tendsto
      (fun n : ℕ => (∑ i : Fin n, kl (f n i)).toReal) atTop (𝓝 K) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    simpa [f, Function.comp_def, ENNReal.toReal_ofReal hK] using h
  have hsumkl_eq :
      (fun n : ℕ => (∑ i : Fin n, kl (f n i)).toReal) =ᶠ[atTop] Kr := by
    change ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, kl (f n i)).toReal = Kr n
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro n hn
    dsimp [Kr]
    rw [ENNReal.toReal_sum]
    intro i _
    exact ne_of_lt ((hDfin n hn).1 i).1
  have hKr_tend : Tendsto Kr atTop (𝓝 K) :=
    Filter.Tendsto.congr' hsumkl_eq hsumkl_toReal
  have hsumk2_toReal : Tendsto
      (fun n : ℕ => (∑ i : Fin n, kappa2 (f n i)).toReal)
      atTop (𝓝 (s ^ 2)) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h3
    simpa [f, Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg s)] using h
  have hsumk2_eq :
      (fun n : ℕ => (∑ i : Fin n, kappa2 (f n i)).toReal) =ᶠ[atTop] K2r := by
    change ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, kappa2 (f n i)).toReal = K2r n
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro n hn
    dsimp [K2r]
    rw [ENNReal.toReal_sum]
    intro i _
    exact ne_of_lt ((hDfin n hn).1 i).2
  have hK2r_tend : Tendsto K2r atTop (𝓝 (s ^ 2)) :=
    Filter.Tendsto.congr' hsumk2_eq hsumk2_toReal
  have hQ_le : ∀ᶠ n : ℕ in atTop, Q n ≤ M n * Kr n := by
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro n hn
    have hDn := hDfin n hn
    have hsup_le_sum :
        Finset.univ.sup (fun j : Fin n => kl (f n j)) ≤
          ∑ j : Fin n, kl (f n j) := by
      apply Finset.sup_le
      intro j hj
      exact Finset.single_le_sum (f := fun l : Fin n => kl (f n l))
        (fun l _ => zero_le _) hj
    have hsup_ne : Finset.univ.sup (fun j : Fin n => kl (f n j)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hsup_le_sum hDn.2.1)
    have hper : ∀ i : Fin n, ((kl (f n i)).toReal) ^ 2 ≤
        M n * (kl (f n i)).toReal := by
      intro i
      have ha0 : 0 ≤ (kl (f n i)).toReal := ENNReal.toReal_nonneg
      have hle_sup : kl (f n i) ≤
          Finset.univ.sup (fun j : Fin n => kl (f n j)) :=
        Finset.le_sup (s := Finset.univ)
          (f := fun j : Fin n => kl (f n j)) (Finset.mem_univ i)
      have ha_le_M : (kl (f n i)).toReal ≤ M n :=
        ENNReal.toReal_mono hsup_ne hle_sup
      have hsq : ((kl (f n i)).toReal) ^ 2 ≤ M n * (kl (f n i)).toReal := by
        simpa [pow_two] using mul_le_mul_of_nonneg_right ha_le_M ha0
      exact hsq
    calc
      Q n = ∑ i : Fin n, ((kl (f n i)).toReal) ^ 2 := rfl
      _ ≤ ∑ i : Fin n, M n * (kl (f n i)).toReal :=
          Finset.sum_le_sum (fun i _ => hper i)
      _ = M n * Kr n := by
          dsimp [Kr]
          rw [Finset.mul_sum]
  have hQ_nonneg : ∀ n : ℕ, 0 ≤ Q n := by
    intro n
    dsimp [Q]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hQ0 : Tendsto Q atTop (𝓝 (0 : ℝ)) := by
    have hMmul : Tendsto (fun n => M n * Kr n) atTop (𝓝 (0 * K)) :=
      hM0.mul hKr_tend
    have hMmul0 : Tendsto (fun n => M n * Kr n) atTop (𝓝 (0 : ℝ)) := by
      simpa using hMmul
    exact squeeze_zero' (Filter.Eventually.of_forall hQ_nonneg) hQ_le hMmul0
  have hDtend : Tendsto D atTop (𝓝 (s ^ 2)) := by
    have h := hK2r_tend.sub hQ0
    simpa [D] using h
  have hDpos_ev : ∀ᶠ n : ℕ in atTop, 0 < D n :=
    hDtend.eventually (Ioi_mem_nhds (pow_pos hs 2))
  rw [Filter.eventually_atTop] at hDpos_ev
  rcases hDpos_ev with ⟨Npos, hNpos⟩
  have hD : ∃ N0 : ℕ,
      (∀ n ≥ N0,
        (∀ i : Fin n,
          kl (f n i) < ⊤ ∧ kappa2 (f n i) < ⊤) ∧
        (∑ i : Fin n, kl (f n i)) < ⊤ ∧
        (∑ i : Fin n, kappa2 (f n i)) < ⊤) ∧
      Tendsto
        (fun n : ℕ =>
          (∑ i : Fin n, (kappa2 (f n i)).toReal) -
          (∑ i : Fin n, ((kl (f n i)).toReal) ^ 2))
        atTop (𝓝 (s ^ 2)) ∧
      ∃ N1 : ℕ, ∀ n ≥ N1,
        0 <
          (∑ i : Fin n, (kappa2 (f n i)).toReal) -
          (∑ i : Fin n, ((kl (f n i)).toReal) ^ 2) := by
    refine ⟨N0, hDfin, ?_, ⟨Npos, hNpos⟩⟩
    simpa [D, K2r, Q] using hDtend
  have hberry := berry_esseen_error_asymptotic_a8a2ab87
    μ ν hμ hν K s hK hs h1 h2 h4 hD
  rcases hberry with ⟨Nberry, hberry_fin_pos, hgamma_tend, Nhalf, hNhalf_le, hgamma_half⟩
  let bar : (n : ℕ) → Fin n → ℝ≥0∞ := fun n i =>
    if kl (f n i) = ⊤ then ⊤
    else ∫⁻ x in Set.Ioo (0 : ℝ) 1,
      if deriv (f n i) x = 0 then ⊤
      else ENNReal.ofReal
        ((|Real.log (|deriv (f n i) x|) + (kl (f n i)).toReal|) ^ 3)
  let Sbar : ℕ → ℝ := fun n => ∑ i : Fin n, (bar n i).toReal
  let gammaSeq : ℕ → ℝ := fun n =>
    (0.56 : ℝ) * Sbar n / Real.rpow (D n) ((3 : ℝ) / 2)
  let muSeq : ℕ → ℝ := fun n => 2 * Kr n / Real.sqrt (D n)
  have hgamma_tend' : Tendsto gammaSeq atTop (𝓝 (0 : ℝ)) := by
    simpa [gammaSeq, Sbar, bar, D, K2r, Q] using hgamma_tend
  have hgamma_half' : ∃ N : ℕ, Nberry ≤ N ∧ ∀ n ≥ N, gammaSeq n < (1 : ℝ) / 2 := by
    refine ⟨max Nberry Nhalf, le_max_left _ _, ?_⟩
    intro n hn
    have hn1 : Nhalf ≤ n := le_trans (le_max_right _ _) hn
    have hn2 : Nberry ≤ n := le_trans (le_max_left _ _) hn
    exact hgamma_half n hn1
  have hD_tend_again : Tendsto D atTop (𝓝 (s ^ 2)) := hDtend
  have hsqrtD_tend : Tendsto (fun n : ℕ => Real.sqrt (D n)) atTop (𝓝 s) := by
    have h := (Real.continuous_sqrt.tendsto (s ^ 2)).comp hDtend
    simpa [Real.sqrt_sq (le_of_lt hs)] using h
  have hKr2_tend : Tendsto (fun n : ℕ => 2 * Kr n) atTop (𝓝 (2 * K)) := by
    simpa using hKr_tend.const_mul (2 : ℝ)
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hmu_tend : Tendsto muSeq atTop (𝓝 (2 * K / s)) := by
    have h := hKr2_tend.div hsqrtD_tend hs_ne
    simpa [muSeq] using h
  have gaussianExt_eq : ∀ (μ x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.gaussianTradeOffExt
          μ x = gaussianTradeOff μ x := by
    intro μ x hx
    dsimp [PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.gaussianTradeOffExt]
    have hx0 : ¬ x < 0 := not_lt.mpr (le_of_lt hx.1)
    have hx1 : ¬ (1 : ℝ) < x := not_lt.mpr (le_of_lt hx.2)
    simp only [hx0, hx1, if_false]
    rfl
  have hinterior : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => F n α) atTop (𝓝 (G α)) := by
    intro α hαI
    have hα0 : 0 < α := hαI.1
    have hα1 : α < 1 := hαI.2
    have hgamma_nonneg_at : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ gammaSeq n := by
      refine ⟨Npos, ?_⟩
      intro n hn
      have hDn : 0 < D n := hNpos n hn
      have hDpow : 0 < Real.rpow (D n) ((3 : ℝ) / 2) :=
        Real.rpow_pos_of_pos hDn ((3 : ℝ) / 2)
      have hS_nonneg : 0 ≤ Sbar n := by
        dsimp [Sbar]
        exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
      dsimp [gammaSeq]
      exact div_nonneg (mul_nonneg (by norm_num) hS_nonneg) (le_of_lt hDpow)
    rcases hgamma_nonneg_at with ⟨Ngn, hNgn⟩
    have hm_pos : 0 < min α (1 - α) := lt_min hα0 (by linarith)
    have hgamma_lt_min_ev : ∀ᶠ n : ℕ in atTop, gammaSeq n < min α (1 - α) :=
      hgamma_tend'.eventually (Iio_mem_nhds hm_pos)
    let lo : ℕ → ℝ := fun n =>
      gaussianTradeOff (muSeq n) (α + gammaSeq n) - gammaSeq n
    let hi : ℕ → ℝ := fun n =>
      gaussianTradeOff (muSeq n) (α - gammaSeq n) + gammaSeq n
    have hmuSeq_nonneg : ∀ n : ℕ, 0 ≤ muSeq n := by
      intro n
      dsimp [muSeq]
      have hKr_nonneg : 0 ≤ Kr n := by
        dsimp [Kr]
        exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
      exact div_nonneg (mul_nonneg (by norm_num) hKr_nonneg) (Real.sqrt_nonneg _)
    let dom : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
    have hp0 : ((2 * K / s), α) ∈ dom := ⟨hmu_nonneg, hα0, hα1⟩
    have hgauss_pair_cont : ContinuousWithinAt
        (fun p : ℝ × ℝ => gaussianTradeOff p.1 p.2) dom ((2 * K / s), α) :=
      gaussian_tradeoff_formula_continuity_e0a4cd60.2.1 ((2 * K / s), α) hp0
    have gauss_comp_limit : ∀ (a : ℕ → ℝ),
        Tendsto a atTop (𝓝 α) →
        (∀ᶠ n : ℕ in atTop, (muSeq n, a n) ∈ dom) →
        Tendsto (fun n : ℕ => gaussianTradeOff (muSeq n) (a n))
          atTop (𝓝 (gaussianTradeOff (2 * K / s) α)) := by
      intro a ha hmem
      have hpair : Tendsto (fun n : ℕ => (muSeq n, a n))
          atTop (𝓝 ((2 * K / s), α)) :=
        Filter.Tendsto.prodMk_nhds hmu_tend ha
      have hpairWithin : Tendsto (fun n : ℕ => (muSeq n, a n))
          atTop (𝓝[dom] ((2 * K / s), α)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hpair, hmem⟩
      have h := Filter.Tendsto.comp hgauss_pair_cont hpairWithin
      simpa [Function.comp_def] using h
    have hplus_tend : Tendsto (fun n : ℕ => α + gammaSeq n) atTop (𝓝 α) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => α) atTop (𝓝 α)).add
        hgamma_tend'
      simpa using h
    have hminus_tend : Tendsto (fun n : ℕ => α - gammaSeq n) atTop (𝓝 α) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => α) atTop (𝓝 α)).sub
        hgamma_tend'
      simpa using h
    have hmember_plus : ∀ᶠ n : ℕ in atTop, (muSeq n, α + gammaSeq n) ∈ dom := by
      filter_upwards [hgamma_lt_min_ev,
        (Filter.eventually_atTop.mpr ⟨Ngn, hNgn⟩)] with n hlt hγ0
      have hγ_lt_α : gammaSeq n < α := (lt_min_iff.mp hlt).1
      have hγ_lt_sub : gammaSeq n < 1 - α := (lt_min_iff.mp hlt).2
      exact ⟨hmuSeq_nonneg n, by linarith, by linarith⟩
    have hmember_minus : ∀ᶠ n : ℕ in atTop, (muSeq n, α - gammaSeq n) ∈ dom := by
      filter_upwards [hgamma_lt_min_ev,
        (Filter.eventually_atTop.mpr ⟨Ngn, hNgn⟩)] with n hlt hγ0
      have hγ_lt_α : gammaSeq n < α := (lt_min_iff.mp hlt).1
      exact ⟨hmuSeq_nonneg n, by linarith, by linarith⟩
    have hplus_gauss : Tendsto
        (fun n : ℕ => gaussianTradeOff (muSeq n) (α + gammaSeq n))
        atTop (𝓝 (gaussianTradeOff (2 * K / s) α)) :=
      gauss_comp_limit (fun n => α + gammaSeq n) hplus_tend hmember_plus
    have hminus_gauss : Tendsto
        (fun n : ℕ => gaussianTradeOff (muSeq n) (α - gammaSeq n))
        atTop (𝓝 (gaussianTradeOff (2 * K / s) α)) :=
      gauss_comp_limit (fun n => α - gammaSeq n) hminus_tend hmember_minus
    have hlo_tend : Tendsto lo atTop (𝓝 (G α)) := by
      have h := hplus_gauss.sub hgamma_tend'
      simpa [lo, G] using h
    have hhi_tend : Tendsto hi atTop (𝓝 (G α)) := by
      have h := hminus_gauss.add hgamma_tend'
      simpa [hi, G] using h
    have ext_bound : ∀ (n : ℕ), 0 < n →
        (∀ i : Fin n, kappa3 (f n i) < ⊤) →
        0 < D n →
        gammaSeq n < (1 : ℝ) / 2 →
        α + gammaSeq n ∈ Set.Ioo (0 : ℝ) 1 →
        α - gammaSeq n ∈ Set.Ioo (0 : ℝ) 1 →
        lo n ≤ F n α ∧ F n α ≤ hi n := by
      intro n hn hfin hDpos hgam hplusI hminusI
      have hvar_eq :
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.varianceTerm
            (fun i : Fin n => f n i) = D n := by
        dsimp [PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.varianceTerm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l1Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l2Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.kappa2Vec,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.klVec,
          D, K2r, Q]
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        simp only [abs_of_nonneg ENNReal.toReal_nonneg]
        rfl
      have hgam_eq :
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.gammaParam
            (fun i : Fin n => f n i) = gammaSeq n := by
        dsimp [PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.gammaParam,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l1Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.barKappa3Vec,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.varianceTerm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l2Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.kappa2Vec,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.klVec,
          gammaSeq, Sbar, bar, D, K2r, Q]
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        simp only [abs_of_nonneg ENNReal.toReal_nonneg]
        rfl
      have hmu_eq :
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.muParam
            (fun i : Fin n => f n i) = muSeq n := by
        dsimp [PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.muParam,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l1Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.klVec,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.varianceTerm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.l2Norm,
          PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.kappa2Vec,
          muSeq, Kr, D, K2r, Q]
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        simp only [abs_of_nonneg ENNReal.toReal_nonneg]
        rfl
      have hExt := PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.paper_fb3895549f964f7a9bc1e0f0c3059920
        (n := n) hn
        (P := fun i : Fin n => μ n i)
        (Q := fun i : Fin n => ν n i)
        (f := fun i : Fin n => f n i)
        (hμ n) (hν n)
        (fun i a ha => rfl)
        (hsym n)
        (fun i => hfin i)
        (by rw [hvar_eq]; exact hDpos)
        (by rw [hgam_eq]; exact hgam)
        α ⟨le_of_lt hα0, le_of_lt hα1⟩
      have hlower := hExt.1
      have hupper := hExt.2
      rw [hmu_eq, hgam_eq,
        gaussianExt_eq (muSeq n) (α + gammaSeq n) hplusI] at hlower
      rw [hmu_eq, hgam_eq,
        gaussianExt_eq (muSeq n) (α - gammaSeq n) hminusI] at hupper
      exact ⟨by simpa [lo, F] using hlower, by simpa [hi, F] using hupper⟩
    have hzero_ev : ∀ᶠ n : ℕ in atTop, 0 < n :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => by omega⟩
    have hfin_ev : ∀ᶠ n : ℕ in atTop,
        ∀ i : Fin n, kappa3 (f n i) < ⊤ :=
      Filter.eventually_atTop.mpr
        ⟨Nberry, fun n hn i => ((hberry_fin_pos n hn).1 i).2.2.1⟩
    have hDpos_ev : ∀ᶠ n : ℕ in atTop, 0 < D n :=
      Filter.eventually_atTop.mpr ⟨Npos, hNpos⟩
    have hhalf_ev : ∀ᶠ n : ℕ in atTop, gammaSeq n < (1 : ℝ) / 2 :=
      Filter.eventually_atTop.mpr ⟨Nhalf, hgamma_half⟩
    have hgn_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ gammaSeq n :=
      Filter.eventually_atTop.mpr ⟨Ngn, hNgn⟩
    have hbound_ev : ∀ᶠ n : ℕ in atTop, lo n ≤ F n α ∧ F n α ≤ hi n := by
      filter_upwards [hzero_ev, hfin_ev, hDpos_ev, hhalf_ev,
        hgamma_lt_min_ev, hgn_ev] with n hpos hfin hDpos hhalf hlt hγ0
      have hγ_lt_α : gammaSeq n < α := (lt_min_iff.mp hlt).1
      have hγ_lt_sub : gammaSeq n < 1 - α := (lt_min_iff.mp hlt).2
      have hplusI : α + gammaSeq n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith, by linarith⟩
      have hminusI : α - gammaSeq n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith, by linarith⟩
      exact ext_bound n hpos hfin hDpos hhalf hplusI hminusI
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlo_close : ∀ᶠ n : ℕ in atTop, |lo n - G α| < δ / 2 := by
      apply Filter.eventually_atTop.mpr
      have h := (Metric.tendsto_atTop.mp hlo_tend) (δ / 2) (half_pos hδ)
      simpa [Real.dist_eq] using h
    have hhi_close : ∀ᶠ n : ℕ in atTop, |hi n - G α| < δ / 2 := by
      apply Filter.eventually_atTop.mpr
      have h := (Metric.tendsto_atTop.mp hhi_tend) (δ / 2) (half_pos hδ)
      simpa [Real.dist_eq] using h
    have hev := hbound_ev.and (hlo_close.and hhi_close)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    rcases hN n hn with ⟨⟨hlo_le, hle_hi⟩, ⟨hloc, hhic⟩⟩
    have hlo_b := (abs_lt.mp hloc).1
    have hhi_b := (abs_lt.mp hhic).2
    have hlow' : -(δ / 2) < F n α - G α := by linarith
    have hhigh' : F n α - G α < δ / 2 := by linarith
    have habs : |F n α - G α| < δ / 2 := by
      rw [abs_lt]
      exact ⟨hlow', hhigh'⟩
    have habsδ : |F n α - G α| < δ := by linarith
    simpa [Real.dist_eq] using habsδ
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => F n α) atTop (𝓝 (G α)) := by
    intro α hα
    by_cases hαz : α = 0
    · subst α
      have hG0 : G 0 = 1 :=
        (gaussian_tradeoff_formula_continuity_e0a4cd60.2.2
          (2 * K / s) hmu_nonneg).2.2.1
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have hcont0 : ContinuousWithinAt G (Set.Icc (0 : ℝ) 1) 0 := hGcont 0 h0mem
      have hδex := (Metric.continuousWithinAt_iff.mp hcont0) (ε / 2) (half_pos hε)
      rcases hδex with ⟨δ, hδpos, hδclose⟩
      let δ0 : ℝ := min (δ / 2) (1 / 2)
      have hδ0pos : 0 < δ0 := lt_min (half_pos hδpos) (by norm_num)
      have hδ0lt1 : δ0 < 1 := by
        have hle : δ0 ≤ 1 / 2 := min_le_right _ _
        linarith
      have hδ0_mem : δ0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hδ0pos, le_of_lt hδ0lt1⟩
      have hδ0_dist : dist δ0 0 < δ := by
        have hle : δ0 ≤ δ / 2 := min_le_left _ _
        have hlt : δ0 < δ := by linarith
        simpa [Real.dist_eq, abs_of_pos hδ0pos] using hlt
      have hG_close : dist (G δ0) (G 0) < ε / 2 := hδclose hδ0_mem hδ0_dist
      have hG_lower : 1 - ε / 2 < G δ0 := by
        have hH := hG_close
        rw [hG0] at hH
        have habs : |G δ0 - 1| < ε / 2 := by simpa [Real.dist_eq] using hH
        have hlow := (abs_lt.mp habs).1
        linarith
      have hFδ_tend : Tendsto (fun n : ℕ => F n δ0) atTop (𝓝 (G δ0)) :=
        hinterior δ0 ⟨hδ0pos, hδ0lt1⟩
      have hFδ_close : ∀ᶠ n : ℕ in atTop, |F n δ0 - G δ0| < ε / 2 := by
        apply Filter.eventually_atTop.mpr
        have h := (Metric.tendsto_atTop.mp hFδ_tend) (ε / 2) (half_pos hε)
        simpa [Real.dist_eq] using h
      have hFδ_gt : ∀ᶠ n : ℕ in atTop, 1 - ε < F n δ0 := by
        filter_upwards [hFδ_close] with n hn
        have hlow := (abs_lt.mp hn).1
        linarith
      have hF0_ge : ∀ n : ℕ, F n δ0 ≤ F n 0 := by
        intro n
        have hanti_n := hanti n
        exact hanti_n h0mem hδ0_mem (le_of_lt hδ0pos)
      have hF0_le1 : ∀ n : ℕ, F n 0 ≤ 1 := by
        intro n
        haveI : ∀ i : Fin n, IsProbabilityMeasure (μ n i) := hμ n
        haveI : ∀ i : Fin n, IsProbabilityMeasure (ν n i) := hν n
        have hb := tradeOff_bounds (Ω' := (Fin n → Ω))
          (P := Measure.pi (fun i : Fin n => μ n i))
          (Q := Measure.pi (fun i : Fin n => ν n i)) (a := 0) h0mem
        simpa [F] using hb.1
      have hfinal_ev : ∀ᶠ n : ℕ in atTop, |F n 0 - 1| < ε := by
        filter_upwards [hFδ_gt] with n hn
        have hge := hF0_ge n
        have hle := hF0_le1 n
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [Filter.eventually_atTop] at hfinal_ev
      rcases hfinal_ev with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have h := hN n hn
      simpa [hG0, Real.dist_eq] using h
    · by_cases hαo : α = 1
      · subst α
        have hG1 : G 1 = 0 :=
          (gaussian_tradeoff_formula_continuity_e0a4cd60.2.2
            (2 * K / s) hmu_nonneg).2.2.2.1
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
        have hcont1 : ContinuousWithinAt G (Set.Icc (0 : ℝ) 1) 1 := hGcont 1 h1mem
        have hδex := (Metric.continuousWithinAt_iff.mp hcont1) (ε / 2) (half_pos hε)
        rcases hδex with ⟨δ, hδpos, hδclose⟩
        let δ0 : ℝ := min (δ / 2) (1 / 2)
        have hδ0pos : 0 < δ0 := lt_min (half_pos hδpos) (by norm_num)
        have hδ0lt1 : δ0 < 1 := by
          have hle : δ0 ≤ 1 / 2 := min_le_right _ _
          linarith
        have hδ0_ltδ : δ0 < δ := by
          have hle : δ0 ≤ δ / 2 := min_le_left _ _
          linarith
        let α0 : ℝ := 1 - δ0
        have hα0Ioo : α0 ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
        have hα0mem : α0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt hα0Ioo.1, le_of_lt hα0Ioo.2⟩
        have hdist : dist α0 1 < δ := by
          rw [Real.dist_eq]
          have habs : |α0 - 1| = δ0 := by
            dsimp [α0]
            have hsub : (1 - δ0) - 1 = -δ0 := by ring
            rw [hsub, abs_neg, abs_of_pos hδ0pos]
          rw [habs]
          exact hδ0_ltδ
        have hG_close : dist (G α0) (G 1) < ε / 2 := hδclose hα0mem hdist
        have hG_upper : G α0 < ε / 2 := by
          have hH := hG_close
          rw [hG1] at hH
          have habs : |G α0| < ε / 2 := by simpa [Real.dist_eq] using hH
          exact (abs_lt.mp habs).2
        have hFα_tend : Tendsto (fun n : ℕ => F n α0) atTop (𝓝 (G α0)) :=
          hinterior α0 hα0Ioo
        have hFα_close : ∀ᶠ n : ℕ in atTop, |F n α0 - G α0| < ε / 2 := by
          apply Filter.eventually_atTop.mpr
          have h := (Metric.tendsto_atTop.mp hFα_tend) (ε / 2) (half_pos hε)
          simpa [Real.dist_eq] using h
        have hFα_lt : ∀ᶠ n : ℕ in atTop, F n α0 < ε := by
          filter_upwards [hFα_close] with n hn
          have hup := (abs_lt.mp hn).2
          linarith
        have hF1_le_Fα : ∀ n : ℕ, F n 1 ≤ F n α0 := by
          intro n
          have hanti_n := hanti n
          exact hanti_n hα0mem h1mem (le_of_lt hα0Ioo.2)
        have hF1_nonneg : ∀ n : ℕ, 0 ≤ F n 1 := by
          intro n
          haveI : ∀ i : Fin n, IsProbabilityMeasure (μ n i) := hμ n
          haveI : ∀ i : Fin n, IsProbabilityMeasure (ν n i) := hν n
          have hb := tradeOff_bounds (Ω' := (Fin n → Ω))
            (P := Measure.pi (fun i : Fin n => μ n i))
            (Q := Measure.pi (fun i : Fin n => ν n i)) (a := 1) h1mem
          simpa [F] using hb.2
        have hfinal_ev : ∀ᶠ n : ℕ in atTop, |F n 1| < ε := by
          filter_upwards [hFα_lt] with n hn
          have hle := hF1_le_Fα n
          have hnn := hF1_nonneg n
          rw [abs_of_nonneg hnn]
          linarith
        rw [Filter.eventually_atTop] at hfinal_ev
        rcases hfinal_ev with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        intro n hn
        have h := hN n hn
        simpa [hG1, Real.dist_eq] using h
      · exact hinterior α ⟨lt_of_le_of_ne hα.1 (Ne.symm hαz),
          lt_of_le_of_ne hα.2 hαo⟩
  have h := PaperProofTasks.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9.Statlib.Imported.paper_f6dbaf75542c4b518fe5cc1c627ed5b9
    (0 : ℝ) 1 (by norm_num) F G hanti hpt hGcont ε hε
  simpa [F, G] using h
  /- @proof-region region.root.7fb66191edb2 end -/

end Statlib.Imported

