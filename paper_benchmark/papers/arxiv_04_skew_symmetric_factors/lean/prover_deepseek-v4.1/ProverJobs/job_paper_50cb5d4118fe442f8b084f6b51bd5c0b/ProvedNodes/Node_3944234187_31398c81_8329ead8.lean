import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Vocabulary
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem finite_rank_semicircle_convergence_31398c81 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_law : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν),
    ∀ (r : ℕ) (θ : Fin r → ℝ) (u v : (n : ℕ) → Fin r → Fin n → ℝ),
      (∀ j : Fin r, 0 < θ j) → Antitone θ →
      (∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)) →
      ∀ᵐ ω ∂μ,
        Statlib.StatFoundation.Convergence.WeakConvergence
          (fun n : ℕ => observedESM θ u v ε n ω) semicircleProbMeasure := by
  /- @proof-region region.target-node.session.ca3f3b1df7ab7ca1 begin -/
  intro Ω _ μ _ ν _ hν_mean hν_var hν_moments ε hε_meas hε_indep hε_law
  intro r θ u v hθ_pos hθ_anti horth
  have hν_moments_real : ∀ q : ℝ, 0 < q → Integrable (fun x : ℝ => |x| ^ q) ν := by
    intro q hq
    obtain ⟨n, hn⟩ := exists_nat_gt q
    have hq_le_n : q ≤ (n : ℝ) := le_of_lt hn
    have hdom : Integrable (fun x : ℝ => 1 + |x| ^ n) ν :=
      (integrable_const (1 : ℝ)).add (hν_moments n)
    have hbound : ∀ x : ℝ, |x| ^ q ≤ 1 + |x| ^ n := by
      intro x
      by_cases hx : |x| ≤ 1
      · have hpow : |x| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx (le_of_lt hq)
        have hpow_n : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
        linarith
      · have hx1 : 1 ≤ |x| := le_of_not_ge hx
        have hpow' : |x| ^ q ≤ |x| ^ (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hq_le_n
        have hpow : |x| ^ q ≤ |x| ^ n := by simpa using hpow'
        have hpow_n : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
        linarith
    have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ q) ν :=
      (continuous_abs.rpow_const (fun _ => Or.inr (le_of_lt hq))).aestronglyMeasurable
    refine MeasureTheory.Integrable.mono' hdom hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    exact hbound x
  filter_upwards [ext_bai_and_silverstein_2010_theorem_2_5_4e38c0b2
    ν hν_mean hν_var hν_moments_real ε hε_meas hε_indep hε_law] with ω hω
  have hobs : Statlib.StatFoundation.Convergence.WeakConvergence
      (fun n : ℕ => observedESM θ u v ε n ω) semicircleProbMeasure := by
    have hdiff : ∀ n : ℕ,
        observedHermitianMatrix θ u v ε n ω - wignerHermitianMatrix ε n ω =
          (signalMatrix θ (u n) (v n)).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
      intro n
      ext i j
      simp only [Matrix.sub_apply, observedHermitianMatrix, wignerHermitianMatrix,
        realObservationMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul, smul_eq_mul]
      ring
    have hrank : ∀ n : ℕ,
        Matrix.rank (observedHermitianMatrix θ u v ε n ω -
          wignerHermitianMatrix ε n ω) ≤ 2 * r := by
      intro n
      let B : Matrix (Fin n) (Fin r ⊕ Fin r) ℂ := fun i p =>
        match p with
        | Sum.inl t => Complex.I * (θ t : ℂ) * (u n t i : ℂ)
        | Sum.inr t => -(Complex.I * (θ t : ℂ) * (v n t i : ℂ))
      let C : Matrix (Fin r ⊕ Fin r) (Fin n) ℂ := fun p j =>
        match p with
        | Sum.inl t => (v n t j : ℂ)
        | Sum.inr t => (u n t j : ℂ)
      have hfac : observedHermitianMatrix θ u v ε n ω -
          wignerHermitianMatrix ε n ω = B * C := by
        rw [hdiff n]
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, signalMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, B, C]
        push_cast
        rw [Finset.mul_sum]
        simp only [neg_mul]
        rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      calc
        Matrix.rank (observedHermitianMatrix θ u v ε n ω -
            wignerHermitianMatrix ε n ω)
            = Matrix.rank (B * C) := by rw [hfac]
        _ ≤ Matrix.rank B := Matrix.rank_mul_le_left B C
        _ ≤ Fintype.card (Fin r ⊕ Fin r) := Matrix.rank_le_card_width B
        _ = 2 * r := by simp [Fintype.card_sum, two_mul]
    unfold Statlib.StatFoundation.Convergence.WeakConvergence
    change Filter.Tendsto (fun n : ℕ => observedESM θ u v ε n ω) Filter.atTop
      (nhds semicircleProbMeasure)
    have hω' : Filter.Tendsto (fun n : ℕ => wignerESM ε n ω) Filter.atTop
        (nhds semicircleProbMeasure) := by
      simpa [Statlib.StatFoundation.Convergence.WeakConvergence] using hω
    have hport := Statlib.StatFoundation.Convergence.portmanteau_of_weak_conv hω'
    have hcont_sets := hport.continuity_sets
    have hcdf : ∀ x : ℝ,
        ContinuousAt (fun y : ℝ => ((semicircleProbMeasure : Measure ℝ) (Set.Iic y)).toReal) x →
        Filter.Tendsto
          (fun n : ℕ => ((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal)
          Filter.atTop
          (nhds ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal) := by
      intro x hxcont
      have hfront : ((semicircleProbMeasure : Measure ℝ) (frontier (Set.Iic x)) = 0) := by
        rw [frontier_Iic]
        let a : ℕ → ℝ := fun n => x - (((n + 1 : ℕ) : ℝ))⁻¹
        have ha_mono : Monotone a := by
          intro n m hnm
          dsimp [a]
          have hcast : (((n + 1 : ℕ) : ℝ)) ≤ (((m + 1 : ℕ) : ℝ)) := by
            exact_mod_cast Nat.succ_le_succ hnm
          have hposn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hinv : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ :=
            inv_anti₀ hposn hcast
          linarith
        have hset_mono : Monotone (fun n : ℕ => Set.Iic (a n)) := by
          intro n m hnm y hy
          exact le_trans hy (ha_mono hnm)
        have hUnion : (⋃ n : ℕ, Set.Iic (a n)) = Set.Iio x := by
          ext y
          constructor
          · intro hy
            rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
            have hlt : a n < x := by
              dsimp [a]
              have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have hposinv : 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr hpos
              linarith
            exact lt_of_le_of_lt hn hlt
          · intro hy
            have hpos : 0 < x - y := sub_pos.mpr hy
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - y))
            have hdenpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
            have hNle : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by
              have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
              linarith
            have hden_ge : 1 / (x - y) ≤ ((N + 1 : ℕ) : ℝ) :=
              le_trans (le_of_lt hN) (le_of_lt hNle)
            have hxyinv : (x - y)⁻¹ = 1 / (x - y) := by rw [one_div]
            rw [← hxyinv] at hden_ge
            have hposinv : 0 < (x - y)⁻¹ := inv_pos.mpr hpos
            have hinv_le : (((N + 1 : ℕ) : ℝ))⁻¹ ≤ x - y := by
              have := (inv_le_inv₀ hdenpos hposinv).mpr hden_ge
              simpa using this
            exact Set.mem_iUnion.mpr ⟨N, by simp only [Set.mem_Iic]; dsimp [a]; linarith⟩
        have hμU : Tendsto (fun n : ℕ =>
            ((semicircleProbMeasure : Measure ℝ) (Set.Iic (a n)))) Filter.atTop
            (nhds ((semicircleProbMeasure : Measure ℝ) (Set.Iio x))) := by
          have := MeasureTheory.tendsto_measure_iUnion_atTop
            (μ := (semicircleProbMeasure : Measure ℝ)) hset_mono
          simpa [hUnion] using this
        have hfin : ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)) ≠ ⊤ :=
          measure_ne_top _ _
        have hμU_real : Tendsto
            (fun n : ℕ => (((semicircleProbMeasure : Measure ℝ) (Set.Iic (a n))).toReal))
            Filter.atTop
            (nhds (((semicircleProbMeasure : Measure ℝ) (Set.Iio x)).toReal)) :=
          (ENNReal.tendsto_toReal hfin).comp hμU
        have hden_tend : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        have hinv_tend : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          hden_tend.inv_tendsto_atTop
        have ha_tend : Tendsto a Filter.atTop (nhds x) := by
          simpa [a] using (tendsto_const_nhds (x := x)).sub hinv_tend
        have hx_tend : Tendsto
            (fun y : ℝ => ((semicircleProbMeasure : Measure ℝ) (Set.Iic y)).toReal)
            (nhds x) (nhds ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal) := hxcont
        have hF_tend : Tendsto
            (fun n : ℕ => ((semicircleProbMeasure : Measure ℝ) (Set.Iic (a n))).toReal)
            Filter.atTop
            (nhds ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal) :=
          hx_tend.comp ha_tend
        have heq_real : ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)).toReal =
            ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal :=
          tendsto_nhds_unique hμU_real hF_tend
        have hIio_ne : ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)) ≠ ⊤ :=
          measure_ne_top _ _
        have hIic_ne : ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)) ≠ ⊤ :=
          measure_ne_top _ _
        have hIio_eq : ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)) =
            ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)) := by
          have hcases := (ENNReal.toReal_eq_toReal_iff _ _).mp heq_real
          rcases hcases with h | ⟨_, htop⟩ | ⟨htop, _⟩
          · exact h
          · exact absurd htop hIic_ne
          · exact absurd htop hIio_ne
        have hUnion_singleton : Set.Iio x ∪ {x} = Set.Iic x := by
          ext y
          simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
          constructor
          · rintro (hy | rfl)
            · exact le_of_lt hy
            · exact le_rfl
          · intro hy
            rcases lt_or_eq_of_le hy with hlt | rfl
            · exact Or.inl hlt
            · exact Or.inr rfl
        have hdisj : Disjoint (Set.Iio x) ({x} : Set ℝ) := by
          refine Set.disjoint_left.mpr ?_
          intro y hy hyx
          rw [Set.mem_singleton_iff] at hyx
          rw [hyx] at hy
          exact lt_irrefl x hy
        have hmeasure_singleton :
            ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)) =
              ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)) + 
                ((semicircleProbMeasure : Measure ℝ) {x}) := by
          rw [← hUnion_singleton]
          exact measure_union hdisj (measurableSet_singleton x)
        have hsum_toReal :
            ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal =
              ((semicircleProbMeasure : Measure ℝ) (Set.Iio x)).toReal +
                ((semicircleProbMeasure : Measure ℝ) {x}).toReal := by
          rw [hmeasure_singleton, ENNReal.toReal_add hIio_ne (measure_ne_top _ _)]
        have hsingle_toReal : ((semicircleProbMeasure : Measure ℝ) {x}).toReal = 0 := by
          linarith [heq_real, hsum_toReal]
        have hsingle_eq := (ENNReal.toReal_eq_zero_iff _).mp hsingle_toReal
        rcases hsingle_eq with h | htop
        · exact h
        · exact absurd htop (measure_ne_top _ _)
      have hcd_w_enn := hcont_sets (Set.Iic x) hfront
      have hbound : ∀ n : ℕ,
          |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
            ((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal| ≤
            (n : ℝ)⁻¹ * (2 * r : ℝ) := by
        intro n
        have h_ext := ext_bai_and_silverstein_2010_theorem_a_43_restated_6515c10a
          n (observedHermitianMatrix θ u v ε n ω) (wignerHermitianMatrix ε n ω)
          (observedHermitian_isHermitian θ u v ε n ω)
          (wignerHermitianMatrix_isHermitian ε n ω) x
        have h_ext' : |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
            ((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal| ≤
            (n : ℝ)⁻¹ * (Matrix.rank (observedHermitianMatrix θ u v ε n ω -
              wignerHermitianMatrix ε n ω) : ℝ) := by
          simpa [observedESM, wignerESM] using h_ext
        have hrankR : (Matrix.rank (observedHermitianMatrix θ u v ε n ω -
            wignerHermitianMatrix ε n ω) : ℝ) ≤ (2 * r : ℝ) := by
          exact_mod_cast hrank n
        exact le_trans h_ext' (mul_le_mul_of_nonneg_left hrankR (by positivity))
      have hlim_ne : ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)) ≠ ⊤ :=
        measure_ne_top _ _
      have hcd_w_real : Tendsto
          (fun n : ℕ => ((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal)
          Filter.atTop
          (nhds (((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal)) :=
        (ENNReal.tendsto_toReal hlim_ne).comp hcd_w_enn
      have hinv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      have hterm_tend : Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * (2 * r : ℝ)) Filter.atTop (nhds 0) := by
        simpa using hinv_nat.mul_const (2 * r : ℝ)
      have hwabs_tend : Tendsto
          (fun n : ℕ =>
            |((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
              ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal|)
          Filter.atTop (nhds 0) := by
        simpa [Real.norm_eq_abs] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hcd_w_real)
      have hgt_tend : Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * (2 * r : ℝ) +
            |((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
              ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal|)
          Filter.atTop (nhds 0) := by
        simpa using hterm_tend.add hwabs_tend
      have hrule : ∀ n : ℕ,
          |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
              ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal| ≤
            (n : ℝ)⁻¹ * (2 * r : ℝ) +
              |((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal| := by
        intro n
        calc
          |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
              ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal|
              = |(((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                    ((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal) +
                  (((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                    ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal)| := by
                    congr 1; ring
          _ ≤ |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                    ((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal| +
                |((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                    ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal| :=
                    abs_add_le _ _
          _ ≤ (n : ℝ)⁻¹ * (2 * r : ℝ) +
                |((wignerESM ε n ω : Measure ℝ) (Set.Iic x)).toReal -
                    ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal| := by
                    linarith [hbound n]
      have hobs_abs_tend : Tendsto
          (fun n : ℕ =>
            |((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal -
              ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal|)
          Filter.atTop (nhds 0) :=
        squeeze_zero (fun n => abs_nonneg _) hrule hgt_tend
      exact (tendsto_iff_norm_sub_tendsto_zero).mpr (by
        simpa [Real.norm_eq_abs] using hobs_abs_tend)
    have hnoatom_sc : NoAtoms (semicircleProbMeasure : Measure ℝ) := by
      change NoAtoms Statlib.RandomMatrix.Vocabulary.semicircleMeasure
      unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
      infer_instance
    have hclosed : ∀ F : Set ℝ, IsClosed F →
        Filter.limsup
          (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real F)
          Filter.atTop ≤
          (semicircleProbMeasure : Measure ℝ).real F := by
      intro F hF
      have hcdf_all : ∀ x : ℝ,
          Filter.Tendsto
            (fun n : ℕ => ((observedESM θ u v ε n ω : Measure ℝ) (Set.Iic x)).toReal)
            Filter.atTop
            (nhds ((semicircleProbMeasure : Measure ℝ) (Set.Iic x)).toReal) := by
        intro x
        apply hcdf x
        have hcont_cdf := Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms
          (semicircleProbMeasure : Measure ℝ) inferInstance hnoatom_sc
        have hcont : Continuous
            (fun y : ℝ => ((semicircleProbMeasure : Measure ℝ) (Set.Iic y)).toReal) := by
          convert hcont_cdf using 1
          funext y
          rw [ProbabilityTheory.cdf_eq_real]
          rfl
        exact hcont.continuousAt
      have hcompact_lower : ∀ K : Set ℝ, IsCompact K → K ⊆ Fᶜ →
          (semicircleProbMeasure : Measure ℝ).real K ≤
            Filter.liminf
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ)
              Filter.atTop := by
        intro K hK hKU
        obtain ⟨δ, hδpos, hδsub⟩ :=
          hK.exists_thickening_subset_open hF.isOpen_compl hKU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
        let M : ℝ := max R 1
        have hMpos : 0 < M := by
          dsimp [M]
          positivity
        have hKM : K ⊆ Set.Icc (-M) M := by
          intro y hy
          have hyR := hR hy
          rw [Metric.mem_closedBall] at hyR
          have hy_abs : |y| ≤ M := by
            have : dist y (0 : ℝ) = |y| := by simp [Real.dist_eq]
            rw [← this]
            exact le_trans hyR (le_max_left R 1)
          exact abs_le.mp hy_abs
        let h : ℝ := δ / 4
        have hhpos : 0 < h := by positivity
        have hhlt : h < δ := by dsimp [h]; linarith
        obtain ⟨N, hNgt⟩ := exists_nat_gt ((2 * M + h) / h)
        have hNpos : 0 < N := by
          have hratio : 0 < (2 * M + h) / h := by positivity
          have hNreal : (0 : ℝ) < N := lt_trans hratio hNgt
          exact_mod_cast hNreal
        let t : ℕ → ℝ := fun i => -M - h + (i : ℝ) * h
        have htN : M < t N := by
          have hmul := mul_lt_mul_of_pos_right hNgt hhpos
          field_simp [ne_of_gt hhpos] at hmul
          dsimp [t]
          linarith
        let cell : Fin N → Set ℝ := fun i => Set.Ioc (t i.1) (t (i.1 + 1))
        classical
        let S : Finset (Fin N) := Finset.univ.filter (fun i => (cell i ∩ K).Nonempty)
        let V : Set ℝ := ⋃ i ∈ S, cell i
        have hKV : K ⊆ V := by
          intro y hy
          have hyM : -M ≤ y ∧ y ≤ M := hKM hy
          have hex : ∃ n : ℕ, y ≤ t n :=
            ⟨N, le_of_lt (lt_of_le_of_lt hyM.2 htN)⟩
          let j : ℕ := Nat.find hex
          have hj_spec : y ≤ t j := Nat.find_spec hex
          have hj_le_N : j ≤ N :=
            Nat.find_min' hex (le_of_lt (lt_of_le_of_lt hyM.2 htN))
          have ht0_lt : t 0 < y := by
            dsimp [t]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            linarith
          have hj_pos : 0 < j := by
            by_contra h
            have hj0 : j = 0 := Nat.eq_zero_of_not_pos h
            rw [hj0] at hj_spec
            exact (not_le_of_gt ht0_lt) hj_spec
          let i : ℕ := j - 1
          have hi_lt : i < N := by dsimp [i]; omega
          have hti_lt : t i < y := by
            have hmin : ¬ y ≤ t i := Nat.find_min hex (by dsimp [i]; omega)
            exact lt_of_not_ge hmin
          have htij : t (i + 1) = t j := by dsimp [i]; congr 1; omega
          have hycell : y ∈ cell ⟨i, hi_lt⟩ := by
            dsimp [cell]
            simp only [Set.mem_Ioc]
            exact ⟨hti_lt, by simpa [htij] using hj_spec⟩
          have hiS : (⟨i, hi_lt⟩ : Fin N) ∈ S := by
            dsimp [S]
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, ⟨y, hycell, hy⟩⟩
          dsimp [V]
          simp only [Set.mem_iUnion]
          exact ⟨⟨i, hi_lt⟩, hiS, hycell⟩
        have hVU : V ⊆ Fᶜ := by
          intro x hx
          dsimp [V] at hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨i, hiS, hxcell⟩ := hx
          have hinter : (cell i ∩ K).Nonempty := by
            dsimp [S] at hiS
            rw [Finset.mem_filter] at hiS
            exact hiS.2
          obtain ⟨y, hycell, hyK⟩ := hinter
          have hcell_bound : ∀ z ∈ cell i, t i.1 < z ∧ z ≤ t i.1 + h := by
            intro z hz
            dsimp [cell] at hz
            simp only [Set.mem_Ioc] at hz
            have ht_succ : t (i.1 + 1) = t i.1 + h := by
              dsimp [t]
              push_cast
              ring
            refine ⟨hz.1, ?_⟩
            rw [← ht_succ]
            exact hz.2
          obtain ⟨hxlo, hxhi⟩ := hcell_bound x hxcell
          obtain ⟨hylo, hyhi⟩ := hcell_bound y hycell
          have hdist_lt : dist x y < δ := by
            rw [Real.dist_eq]
            have habs : |x - y| < h := by
              rw [abs_lt]
              constructor <;> linarith
            linarith
          have hxthick : x ∈ Metric.thickening δ K := by
            rw [Metric.mem_thickening_iff]
            exact ⟨y, hyK, hdist_lt⟩
          exact hδsub hxthick
        have ht_mono : Monotone t := by
          intro a b hab
          dsimp [t]
          have hcast : (a : ℝ) ≤ b := by exact_mod_cast hab
          nlinarith [mul_le_mul_of_nonneg_right hcast (le_of_lt hhpos)]
        have hpair : (↑S : Set (Fin N)).PairwiseDisjoint cell := by
          intro i _ j _ hij
          change Disjoint (cell i) (cell j)
          rw [Set.disjoint_left]
          intro x hxi hxj
          dsimp [cell] at hxi hxj
          simp only [Set.mem_Ioc] at hxi hxj
          rcases lt_or_gt_of_ne hij with hijlt | hjilt
          · have hsucc : i.1 + 1 ≤ j.1 := Nat.succ_le_of_lt hijlt
            have hle : t (i.1 + 1) ≤ t j.1 := ht_mono hsucc
            linarith [hxi.2, hxj.1]
          · have hsucc : j.1 + 1 ≤ i.1 := Nat.succ_le_of_lt hjilt
            have hle : t (j.1 + 1) ≤ t i.1 := ht_mono hsucc
            linarith [hxj.2, hxi.1]
        have hcell_meas : ∀ (μ' : Measure ℝ) [IsFiniteMeasure μ'] (i : Fin N),
            μ'.real (cell i) =
              μ'.real (Set.Iic (t (i.1 + 1))) - μ'.real (Set.Iic (t i.1)) := by
          intro μ' _ i
          have hle : t i.1 ≤ t (i.1 + 1) := ht_mono (Nat.le_succ _)
          have hcell_eq : cell i = Set.Iic (t (i.1 + 1)) \ Set.Iic (t i.1) := by
            dsimp [cell]
            rw [Set.Iic_diff_Iic]
          rw [hcell_eq]
          exact MeasureTheory.measureReal_diff (Set.Iic_subset_Iic.mpr hle)
            measurableSet_Iic (measure_ne_top _ _)
        have hcell_tend : ∀ i : Fin N,
            Filter.Tendsto
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real (cell i))
              Filter.atTop (nhds ((semicircleProbMeasure : Measure ℝ).real (cell i))) := by
          intro i
          have h1 : Filter.Tendsto
              (fun n : ℕ =>
                (observedESM θ u v ε n ω : Measure ℝ).real (Set.Iic (t (i.1 + 1))))
              Filter.atTop
              (nhds ((semicircleProbMeasure : Measure ℝ).real (Set.Iic (t (i.1 + 1))))) := by
            simpa [MeasureTheory.Measure.real] using hcdf_all (t (i.1 + 1))
          have h0 : Filter.Tendsto
              (fun n : ℕ =>
                (observedESM θ u v ε n ω : Measure ℝ).real (Set.Iic (t i.1)))
              Filter.atTop
              (nhds ((semicircleProbMeasure : Measure ℝ).real (Set.Iic (t i.1)))) := by
            simpa [MeasureTheory.Measure.real] using hcdf_all (t i.1)
          have hsub := h1.sub h0
          convert hsub using 1
          · funext n
            exact hcell_meas (observedESM θ u v ε n ω : Measure ℝ) i
          · exact congrArg nhds (hcell_meas (semicircleProbMeasure : Measure ℝ) i)
        have hsum_tend : ∀ T : Finset (Fin N),
            Filter.Tendsto
              (fun n : ℕ =>
                ∑ i ∈ T, (observedESM θ u v ε n ω : Measure ℝ).real (cell i))
              Filter.atTop
              (nhds (∑ i ∈ T, (semicircleProbMeasure : Measure ℝ).real (cell i))) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
              simpa using (tendsto_const_nhds :
                Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
          | insert a s ha ih =>
              have h := (hcell_tend a).add ih
              simpa [Finset.sum_insert ha, add_comm, add_assoc] using h
        have hV_eq_sc : (semicircleProbMeasure : Measure ℝ).real V =
            ∑ i ∈ S, (semicircleProbMeasure : Measure ℝ).real (cell i) := by
          dsimp [V]
          exact MeasureTheory.measureReal_biUnion_finset hpair
            (fun i _ => measurableSet_Ioc)
            (fun i _ => measure_ne_top (semicircleProbMeasure : Measure ℝ) (cell i))
        have hV_eq_n : ∀ n : ℕ,
            (observedESM θ u v ε n ω : Measure ℝ).real V =
              ∑ i ∈ S, (observedESM θ u v ε n ω : Measure ℝ).real (cell i) := by
          intro n
          dsimp [V]
          exact MeasureTheory.measureReal_biUnion_finset hpair
            (fun i _ => measurableSet_Ioc)
            (fun i _ => measure_ne_top (observedESM θ u v ε n ω : Measure ℝ) (cell i))
        have hV_tend : Filter.Tendsto
            (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real V)
            Filter.atTop (nhds ((semicircleProbMeasure : Measure ℝ).real V)) := by
          have hsum := hsum_tend S
          convert hsum using 1
          · funext n
            exact hV_eq_n n
          · exact congrArg nhds hV_eq_sc
        have hVleU : ∀ n : ℕ,
            (observedESM θ u v ε n ω : Measure ℝ).real V ≤
              (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ := by
          intro n
          exact MeasureTheory.measureReal_mono hVU (measure_ne_top _ _)
        have hVliminf : Filter.liminf
            (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real V)
            Filter.atTop =
              (semicircleProbMeasure : Measure ℝ).real V :=
          hV_tend.liminf_eq
        have hliminf_le : Filter.liminf
            (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real V)
            Filter.atTop ≤
            Filter.liminf
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ)
              Filter.atTop := by
          have hbdd : Filter.IsBoundedUnder (fun a b : ℝ => a ≥ b) Filter.atTop
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real V) := by
            refine ⟨0, ?_⟩
            rw [Filter.eventually_map]
            exact Filter.Eventually.of_forall (fun n => MeasureTheory.measureReal_nonneg)
          have hcobdd : Filter.IsCoboundedUnder (fun a b : ℝ => a ≥ b) Filter.atTop
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ) := by
            refine ⟨2, ?_⟩
            intro a ha
            rw [Filter.eventually_map, Filter.eventually_atTop] at ha
            obtain ⟨N, hN⟩ := ha
            have hle1 : (observedESM θ u v ε N ω : Measure ℝ).real Fᶜ ≤ 1 :=
              MeasureTheory.measureReal_le_one
            have hgea : a ≤ (observedESM θ u v ε N ω : Measure ℝ).real Fᶜ :=
              hN N (le_refl N)
            linarith
          exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hVleU) hbdd hcobdd
        calc
          (semicircleProbMeasure : Measure ℝ).real K
              ≤ (semicircleProbMeasure : Measure ℝ).real V :=
                MeasureTheory.measureReal_mono hKV (measure_ne_top _ _)
          _ = Filter.liminf
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real V)
              Filter.atTop := hVliminf.symm
          _ ≤ Filter.liminf
              (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ)
              Filter.atTop := hliminf_le
      let U : Set ℝ := Fᶜ
      let L : ℝ := Filter.liminf
        (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real U)
        Filter.atTop
      have hLnonneg : 0 ≤ L := by
        have h0 := hcompact_lower ∅ isCompact_empty (by intro x hx; exact False.elim hx)
        simpa [L, U] using h0
      have hopen_lower : (semicircleProbMeasure : Measure ℝ).real U ≤ L := by
        by_contra hnot
        let μU : ℝ := (semicircleProbMeasure : Measure ℝ).real U
        have hLlt : L < μU := lt_of_not_ge hnot
        let c : ℝ := (L + μU) / 2
        have hLc : L < c := by dsimp [c]; linarith
        have hcU : c < μU := by dsimp [c]; linarith
        have hc0 : 0 ≤ c := by dsimp [c]; linarith
        have hIR : (semicircleProbMeasure : Measure ℝ).InnerRegularWRT IsCompact IsOpen :=
          MeasureTheory.innerRegularWRT_isCompact_isOpen _
        have hsup := hIR.measure_eq_iSup hF.isOpen_compl
        have hc_lt : ENNReal.ofReal c <
            (semicircleProbMeasure : Measure ℝ) U := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top _ _)]
          simpa [Measure.real, μU] using hcU
        rw [hsup] at hc_lt
        rw [lt_iSup_iff] at hc_lt
        obtain ⟨K, hKc⟩ := hc_lt
        rw [lt_iSup_iff] at hKc
        obtain ⟨hKU, hKc⟩ := hKc
        rw [lt_iSup_iff] at hKc
        obtain ⟨hKcomp, hKc⟩ := hKc
        have hcK : c < (semicircleProbMeasure : Measure ℝ).real K := by
          rw [Measure.real]
          exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top _ _)).mp hKc
        have hKle : (semicircleProbMeasure : Measure ℝ).real K ≤ L :=
          hcompact_lower K hKcomp hKU
        linarith
      have hcomp_sc : (semicircleProbMeasure : Measure ℝ).real F =
          1 - (semicircleProbMeasure : Measure ℝ).real Fᶜ := by
        have h := MeasureTheory.measureReal_compl
          (μ := (semicircleProbMeasure : Measure ℝ))
          (s := Fᶜ) hF.isOpen_compl.measurableSet
        rw [MeasureTheory.probReal_univ] at h
        simpa using h
      have hcomp_n : ∀ n : ℕ,
          (observedESM θ u v ε n ω : Measure ℝ).real F =
            1 - (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ := by
        intro n
        have h := MeasureTheory.measureReal_compl
          (μ := (observedESM θ u v ε n ω : Measure ℝ))
          (s := Fᶜ) hF.isOpen_compl.measurableSet
        rw [MeasureTheory.probReal_univ] at h
        simpa using h
      have hcob_le : Filter.IsCoboundedUnder (fun a b : ℝ => a ≤ b) Filter.atTop
          (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real F) := by
        refine ⟨0, ?_⟩
        intro a ha
        rw [Filter.eventually_map, Filter.eventually_atTop] at ha
        obtain ⟨N, hN⟩ := ha
        have hnn : (0 : ℝ) ≤
            (observedESM θ u v ε N ω : Measure ℝ).real F :=
          MeasureTheory.measureReal_nonneg
        have hle : (observedESM θ u v ε N ω : Measure ℝ).real F ≤ a :=
          hN N (le_refl N)
        linarith
      have hbdd_le : Filter.IsBoundedUnder (fun a b : ℝ => a ≤ b) Filter.atTop
          (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real F) := by
        refine ⟨1, ?_⟩
        rw [Filter.eventually_map]
        exact Filter.Eventually.of_forall (fun n => MeasureTheory.measureReal_le_one)
      rw [Filter.limsup_le_iff hcob_le hbdd_le]
      intro y hy
      have hltU : 1 - y < (semicircleProbMeasure : Measure ℝ).real U := by
        change 1 - y < (semicircleProbMeasure : Measure ℝ).real Fᶜ
        have hltF : 1 - (semicircleProbMeasure : Measure ℝ).real Fᶜ < y := by
          rw [← hcomp_sc]
          exact hy
        linarith
      have hbdd_ge : Filter.IsBoundedUnder (fun a b : ℝ => a ≥ b) Filter.atTop
          (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ) := by
        refine ⟨0, ?_⟩
        rw [Filter.eventually_map]
        exact Filter.Eventually.of_forall (fun n => MeasureTheory.measureReal_nonneg)
      have hcob_ge : Filter.IsCoboundedUnder (fun a b : ℝ => a ≥ b) Filter.atTop
          (fun n : ℕ => (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ) := by
        refine ⟨2, ?_⟩
        intro a ha
        rw [Filter.eventually_map, Filter.eventually_atTop] at ha
        obtain ⟨N, hN⟩ := ha
        have hle1 : (observedESM θ u v ε N ω : Measure ℝ).real Fᶜ ≤ 1 :=
          MeasureTheory.measureReal_le_one
        have hgea : a ≤ (observedESM θ u v ε N ω : Measure ℝ).real Fᶜ :=
          hN N (le_refl N)
        linarith
      have hevent : ∀ᶠ n : ℕ in Filter.atTop,
          1 - y < (observedESM θ u v ε n ω : Measure ℝ).real Fᶜ :=
        (Filter.le_liminf_iff hcob_ge hbdd_ge).mp hopen_lower (1 - y) hltU
      filter_upwards [hevent] with n hn
      rw [hcomp_n n]
      linarith
    exact MeasureTheory.tendsto_of_forall_isClosed_limsup_real_le' hclosed
  exact hobs
  /- @proof-region region.target-node.session.ca3f3b1df7ab7ca1 end -/

end Statlib.Imported

