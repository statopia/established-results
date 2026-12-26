import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_890e1abc5f6f44b08ad0235c42a1ccae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : (n : ℕ) → SkewSpikeNoiseIndexAt n → Ω → ℝ)
    (hMeasurable : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), Measurable (eps n p))
    (hIndependent : ∀ n : ℕ, iIndepFun (eps n) μ)
    (hIdentical : ∀ (n m : ℕ) (p : SkewSpikeNoiseIndexAt n)
      (q : SkewSpikeNoiseIndexAt m), IdentDistrib (eps n p) (eps m q) μ μ)
    (hMean : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), (∫ ω, eps n p ω ∂μ) = 0)
    (hVariance : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), variance (eps n p) μ = 1)
    (hMoments : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n) (k : ℕ),
      Integrable (fun ω : Ω => |eps n p ω| ^ k) μ)
    (v w : (n : ℕ) → EuclideanSpace ℂ (Fin n))
    (hv : ∀ n : ℕ, 0 < n → ‖v n‖ = 1)
    (hw : ∀ n : ℕ, 0 < n → ‖w n‖ = 1)
    (x : ℂ) (hx : x ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      fun a b => Complex.I * (skewSpikeNoiseAt n (eps n) ω a b : ℂ) /
        (Real.sqrt (n : ℝ) : ℂ)
    let shifted (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := W n ω - x • 1
    let G (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := (shifted n ω)⁻¹
    let m (n : ℕ) (ω : Ω) : ℂ := (n : ℂ)⁻¹ * (G n ω).trace
    ∀ᵐ ω ∂μ,
      (∀ᶠ n : ℕ in atTop, (shifted n ω).det ≠ 0) ∧
      Tendsto (fun n : ℕ =>
        (∑ i : Fin n, star (w n i) * ((G n ω).mulVec (fun j : Fin n => v n j)) i) -
          m n ω * (∑ i : Fin n, star (w n i) * v n i)) atTop (𝓝 (0 : ℂ))
:= by
  /- @proof-region region.root.b0f01f380c1c begin -/
  intro W shifted G m
  let R (y : ℂ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := (W n ω - y • 1)⁻¹
  let tr (y : ℂ) (n : ℕ) (ω : Ω) : ℂ := (n : ℂ)⁻¹ * (R y n ω).trace
  let pair (n : ℕ) (u t : EuclideanSpace ℂ (Fin n)) : ℂ := ∑ i, star (u i) * t i
  let bil (n : ℕ) (u t : EuclideanSpace ℂ (Fin n)) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
    ∑ i, star (u i) * (A.mulVec (fun j => t j)) i
  let P (y : ℂ) (V U : (n : ℕ) → EuclideanSpace ℂ (Fin n)) (ω : Ω) : Prop :=
    (∀ᶠ n : ℕ in atTop, (W n ω - y • 1).det ≠ 0) ∧
      Tendsto (fun n => bil n (U n) (V n) (R y n ω) - tr y n ω * pair n (U n) (V n))
        atTop (𝓝 0)
  change ∀ᵐ ω ∂μ, P x v w ω
  have hskew (n : ℕ) (ω : Ω) (i j : Fin n) :
      skewSpikeNoiseAt n (eps n) ω j i = -skewSpikeNoiseAt n (eps n) ω i j := by
    rcases lt_trichotomy i j with hij | heq | hji
    · simp [skewSpikeNoiseAt, hij, not_lt_of_gt hij]
    · subst j
      simp [skewSpikeNoiseAt]
    · simp [skewSpikeNoiseAt, hji, not_lt_of_gt hji]
  have hW (n : ℕ) (ω : Ω) : (W n ω).IsHermitian := by
    change (W n ω).conjTranspose = W n ω
    ext i j
    change star (Complex.I * (skewSpikeNoiseAt n (eps n) ω j i : ℂ) /
        (Real.sqrt (n : ℝ) : ℂ)) =
      Complex.I * (skewSpikeNoiseAt n (eps n) ω i j : ℂ) / (Real.sqrt (n : ℝ) : ℂ)
    rw [hskew n ω i j]
    simp
  have hWmeas (n : ℕ) (i j : Fin n) : Measurable (fun ω => W n ω i j) := by
    have hs : Measurable (fun ω => skewSpikeNoiseAt n (eps n) ω i j) := by
      by_cases hij : i < j
      · simpa [skewSpikeNoiseAt, hij] using hMeasurable n ⟨(i,j), hij⟩
      · by_cases hji : j < i
        · simpa [skewSpikeNoiseAt, hij, hji] using (hMeasurable n ⟨(j,i), hji⟩).neg
        · simpa [skewSpikeNoiseAt, hij, hji] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hs)).div_const _
  have hUpper (y : ℂ) (hy : y ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2) (hyim : 0 ≤ y.im)
      (V U : (n : ℕ) → EuclideanSpace ℂ (Fin n))
      (hV : ∀ n : ℕ, 0 < n → ‖V n‖ = 1) (hU : ∀ n : ℕ, 0 < n → ‖U n‖ = 1) :
      ∀ᵐ ω ∂μ, P y V U ω := by
    let fair : Measure Bool := (PMF.bernoulli (1 / 2 : NNReal) (by norm_num)).toMeasure
    let ν : Measure (ℕ → Bool) := Measure.infinitePi (X := fun _ : ℕ => Bool) (fun _ : ℕ => fair)
    letI : IsProbabilityMeasure fair := by dsimp [fair]; infer_instance
    letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let ρ : Measure (Ω × (ℕ → Bool)) := μ.prod ν
    letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
    let sign (s : ℕ → Bool) (i : ℕ) : ℂ := if s i then 1 else -1
    let B (n : ℕ) (a : Ω × (ℕ → Bool)) : Matrix (Fin n) (Fin n) ℂ :=
      W n a.1 + (Real.sqrt (n : ℝ) : ℂ)⁻¹ • Matrix.diagonal (fun i : Fin n => sign a.2 i.val)
    obtain ⟨hB, hBM⟩ := fair_diagonal_completion_972b3fa3 μ eps hMeasurable hIndependent
      hIdentical hMean hVariance hMoments
    let L : ℝ := ‖y‖ + 2
    have hL : ‖y‖ + 1 < L := by dsimp [L]; linarith
    have hL' : 1 < L := by dsimp [L]; linarith [norm_nonneg y]
    have hGrid := local_law_finite_grid_f2628bf4 ρ B
      (fun n hn => (hB n hn).2.1) (fun n hn => (hB n hn).1)
      (fun n hn => (hB n hn).2.2.1)
      (fun n hn i j hij => ((hB n hn).2.2.2.1 ⟨(i,j), hij⟩).2)
      ⟨fun n hn => (hB n hn).2.2.2.2.2.2,
        ⟨1, 1, by norm_num, le_rfl, fun n hn => (hB n hn).2.2.2.2.2.1⟩⟩
      hBM V U hV hU L hL'
    have hNoise := noise_gap_trace_09174eb2 μ eps hMeasurable hIndependent hIdentical
      hMean hVariance hMoments y hy
    have hProj : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
    have hLift := hProj.quasiMeasurePreserving.ae hNoise
    have hPair (n : ℕ) (hn : 0 < n) : ‖pair n (U n) (V n)‖ ≤ 1 := by
      have hi := norm_inner_le_norm (𝕜 := ℂ) (U n) (V n)
      rw [hU n hn, hV n hn, one_mul, PiLp.inner_apply] at hi
      simpa [pair, RCLike.inner_apply, mul_comm] using hi
    let d := Metric.infDist y (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
    have hd : 0 < d := by
      apply ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.notMem_iff_infDist_pos _).mp hy
      exact ⟨0, ⟨0, by norm_num, by simp⟩⟩
    have hProd : ∀ᵐ a ∂ρ, P y V U a.1 := by
      filter_upwards [hLift, hGrid] with a ha hg
      rcases ha with ⟨hGap, hTr⟩
      let r (n : ℕ) (i : Fin n) : ℝ := if a.2 i.val then 1 else -1
      have hr (n : ℕ) (i : Fin n) : |r n i| ≤ 1 := by
        cases h : a.2 i.val <;> simp [r, h]
      have hB_eq (n : ℕ) : B n a =
          W n a.1 + ((Real.sqrt (n : ℝ))⁻¹ : ℝ) • Matrix.diagonal (fun i : Fin n => (r n i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst j
          cases h : a.2 i.val <;> simp [B, sign, r, h, Complex.real_smul]
        · simp [B, hij]
      let msc (z : ℂ) : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
      have hCmp := fixed_parameter_comparison_6267bf37 (fun n => W n a.1)
        (fun n _ => hW n a.1) r hr V U hV hU y hy hyim L hL
      have hc : Tendsto (fun n => bil n (U n) (V n) (R y n a.1) - msc y * pair n (U n) (V n))
          atTop (𝓝 0) := by
        apply hCmp
        · filter_upwards [hGap] with n hn
          refine ⟨hn.1, hn.2.1, ?_, ?_⟩
          · intro hn' j
            apply hn.2.2.1
            have hj := (hW n a.1).eigenvalues_mem_spectrum_real j
            rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hj ⊢
            simpa [Complex.real_smul] using hj
          · intro z hz
            apply hn.2.2.2 z
            change z ∈ spectrum ℂ ((Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) : ℂ) • W n a.1)
            change z ∈ spectrum ℂ (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) • W n a.1) at hz
            simpa only [Complex.real_smul] using hz
        · intro ε hε
          obtain ⟨N, hN⟩ := hg ε hε
          filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn' z hz
          have h := hN n hn hn' z hz
          change ‖bil n (U n) (V n) ((B n a - z • 1)⁻¹) - msc z * pair n (U n) (V n)‖ ≤ ε at h
          rw [hB_eq] at h
          exact h
      refine ⟨?_, ?_⟩
      · filter_upwards [hGap] with n hn
        intro hdet
        have hs : y ∈ spectrum ℂ (W n a.1) := by
          rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
          intro hu
          have hv' := hu.neg
          rw [neg_sub, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hv'
          exact hv' hdet
        have hb := hn.2.2.1 y hs
        change d / 2 ≤ ‖y - y‖ at hb
        simp at hb
        linarith
      · have ht : Tendsto (fun n => tr y n a.1) atTop (𝓝 (msc y)) := by
          convert hTr using 2
          unfold msc Statlib.RandomMatrix.Vocabulary.semicircleMeasure
            Statlib.RandomMatrix.Vocabulary.semicircleDensity
          congr 2
          funext t
          by_cases ht : -2 ≤ t ∧ t ≤ 2
          · have ht' : t ∈ Set.Icc (-2 : ℝ) 2 := ht
            rw [if_pos ht, if_pos ht']
            congr 1
            rw [div_eq_mul_inv, mul_comm]
          · have ht' : t ∉ Set.Icc (-2 : ℝ) 2 := ht
            rw [if_neg ht, if_neg ht']
        have ht' : Tendsto (fun n => msc y - tr y n a.1) atTop (𝓝 0) := by
          have hconst : Tendsto (fun _ : ℕ => msc y) atTop (𝓝 (msc y)) := tendsto_const_nhds
          simpa only [sub_self] using hconst.sub ht
        have he : Tendsto (fun n => (msc y - tr y n a.1) * pair n (U n) (V n)) atTop (𝓝 0) := by
          apply squeeze_zero_norm (a := fun n => ‖msc y - tr y n a.1‖)
          · intro n
            by_cases hn : 0 < n
            · rw [norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _) (hPair n hn)
            · have hn' : n = 0 := by omega
              subst n
              simp [pair]
          · simpa only [norm_zero] using ht'.norm
        have hadd := hc.add he
        rw [add_zero] at hadd
        have hEq : (fun n => bil n (U n) (V n) (R y n a.1) - tr y n a.1 * pair n (U n) (V n)) =
            (fun n => (bil n (U n) (V n) (R y n a.1) - msc y * pair n (U n) (V n)) +
              (msc y - tr y n a.1) * pair n (U n) (V n)) := by
          funext n
          ring
        rw [hEq]
        exact hadd
    let A (n : ℕ) (ω : Ω) := W n ω - y • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hA (n : ℕ) (i j : Fin n) : Measurable (fun ω => A n ω i j) :=
      (hWmeas n i j).sub measurable_const
    have hDet (n : ℕ) (F : Ω → Matrix (Fin n) (Fin n) ℂ)
        (hF : ∀ i j, Measurable (fun ω => F ω i j)) : Measurable (fun ω => (F ω).det) := by
      simp only [Matrix.det_apply]
      apply Finset.measurable_sum
      intro σ _
      refine Measurable.const_smul (Finset.measurable_prod _ ?_) _
      intro i _
      exact hF (σ i) i
    have hR (n : ℕ) (i j : Fin n) : Measurable (fun ω => R y n ω i j) := by
      change Measurable (fun ω => (A n ω)⁻¹ i j)
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
      apply (hDet n (A n) (hA n)).inv.mul
      apply hDet
      intro i' j'
      by_cases h : i' = j
      · simp only [Matrix.updateRow_apply, h, if_true]
        exact measurable_const
      · simp only [Matrix.updateRow_apply, h, if_false]
        exact hA n i' j'
    let E (n : ℕ) (ω : Ω) :=
      bil n (U n) (V n) (R y n ω) - tr y n ω * pair n (U n) (V n)
    have hE (n : ℕ) : Measurable (E n) := by
      apply Measurable.sub
      · unfold bil
        apply Finset.measurable_sum
        intro i _
        apply measurable_const.mul
        unfold Matrix.mulVec dotProduct
        exact Finset.measurable_sum _ (fun j _ => (hR n i j).mul_const _)
      · apply Measurable.mul_const
        unfold tr Matrix.trace
        exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => hR n i i))
    have hPmeas : MeasurableSet {ω | P y V U ω} := by
      have hDetSet : MeasurableSet {ω | ∀ᶠ n : ℕ in atTop, (A n ω).det ≠ 0} := by
        have heq : {ω | ∀ᶠ n : ℕ in atTop, (A n ω).det ≠ 0} =
            ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {ω | (A n ω).det ≠ 0} := by
          ext ω
          simp [eventually_atTop]
        rw [heq]
        exact MeasurableSet.iUnion (fun N => MeasurableSet.iInter (fun n =>
          MeasurableSet.iInter (fun _ => (measurableSet_singleton (0 : ℂ)).compl.preimage
            (hDet n (A n) (hA n)))))
      have hLimSet : MeasurableSet {ω | Tendsto (fun n => E n ω) atTop (𝓝 0)} := by
        have heq : {ω | Tendsto (fun n => E n ω) atTop (𝓝 0)} =
            ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {ω | ‖E n ω‖ < 1 / ((k : ℝ) + 1)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_nhds,
            dist_zero_right, eventually_atTop]
          constructor
          · intro h k
            exact h _ (by positivity)
          · intro h δ hδ
            obtain ⟨k, hk⟩ := exists_nat_gt (δ⁻¹)
            obtain ⟨N, hN⟩ := h k
            refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
            rw [div_lt_iff₀ (by positivity)]
            have hh : δ⁻¹ < (k : ℝ) + 1 := by linarith
            have hh' := mul_lt_mul_of_pos_left hh hδ
            rw [mul_inv_cancel₀ (ne_of_gt hδ)] at hh'
            exact hh'
        rw [heq]
        exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun N =>
          MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ =>
            measurableSet_lt (hE n).norm measurable_const))))
      exact hDetSet.inter hLimSet
    rw [← hProj.map_eq]
    exact (ae_map_iff hProj.measurable.aemeasurable hPmeas).mpr hProd
  by_cases hxim : 0 ≤ x.im
  · exact hUpper x hx hxim v w hv hw
  · have hy : star x ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2 := by
      rintro ⟨t, ht, heq⟩
      apply hx
      refine ⟨t, ht, ?_⟩
      simpa using congrArg star heq
    have hyim : 0 ≤ (star x).im := by
      change 0 ≤ ((starRingEnd ℂ) x).im
      rw [Complex.conj_im]
      linarith [lt_of_not_ge hxim]
    have hAdj (n : ℕ) (ω : Ω) : (W n ω - x • 1).conjTranspose = W n ω - star x • 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A - star x • 1) (hW n ω)
    have hInvAdj (n : ℕ) (ω : Ω) : (R x n ω).conjTranspose = R (star x) n ω := by
      unfold R
      rw [Matrix.conjTranspose_nonsing_inv, hAdj]
    have hTrAdj (n : ℕ) (ω : Ω) : star (tr x n ω) = tr (star x) n ω := by
      unfold tr
      rw [← hInvAdj, Matrix.trace_conjTranspose]
      simp
    have hPairAdj (n : ℕ) (u t : EuclideanSpace ℂ (Fin n)) :
        star (pair n u t) = pair n t u := by
      simp [pair, mul_comm]
    have hBilAdj (n : ℕ) (u t : EuclideanSpace ℂ (Fin n)) (A : Matrix (Fin n) (Fin n) ℂ) :
        star (bil n u t A) = bil n t u A.conjTranspose := by
      unfold bil Matrix.mulVec dotProduct
      simp only [star_sum, star_mul, star_star, Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext j
      ring
    filter_upwards [hUpper (star x) hy hyim w v hw hv] with ω hω
    rcases hω with ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with n hn
      intro hz
      apply hn
      rw [← hAdj, Matrix.det_conjTranspose, hz, star_zero]
    · have hEq (n : ℕ) :
          star (bil n (w n) (v n) (R x n ω) - tr x n ω * pair n (w n) (v n)) =
            bil n (v n) (w n) (R (star x) n ω) - tr (star x) n ω * pair n (v n) (w n) := by
        rw [star_sub, hBilAdj, hInvAdj, star_mul, hTrAdj, hPairAdj, mul_comm]
      have hc' := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hc
      change Tendsto (fun n => star (bil n (v n) (w n) (R (star x) n ω) -
        tr (star x) n ω * pair n (v n) (w n))) atTop (𝓝 (star (0 : ℂ))) at hc'
      simpa only [← hEq, star_star, star_zero] using hc'
  /- @proof-region region.root.b0f01f380c1c end -/

end Statlib.Imported

