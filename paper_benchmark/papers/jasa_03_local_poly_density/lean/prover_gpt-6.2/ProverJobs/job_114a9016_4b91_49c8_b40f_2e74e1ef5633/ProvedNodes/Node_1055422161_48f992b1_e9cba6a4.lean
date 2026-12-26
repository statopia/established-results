import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1430196727_473f0547_b8ae7478

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem weighted_sample_moments_48f992b1 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAC : ν ≪ (volume : Measure ℝ))
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit) (hDensityPos : 0 < f xLimit)
    (h xEval : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (hRate : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n))
    (K : ℝ → ℝ) (hKMeas : Measurable K)
    (hKBound : ∃ M : ℝ, ∀ u : ℝ, |K u| ≤ M)
    (hKSupport : Function.support K ⊆ Set.Icc (-1 : ℝ) 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ i : ℕ, Measurable (X i))
    (hIndep : iIndepFun X μ) (hLaw : ∀ i : ℕ, Measure.map (X i) μ = ν),
    let U := fun (n : ℕ) (t : ℝ) => (t - xEval n) / h n
    let w := fun (n : ℕ) (t : ℝ) (j : Fin (p + 1)) =>
      lpDensityBasis p (U n t) j * K (U n t) / h n
    let P := fun (n : ℕ) (t : ℝ) =>
      ∑ j ∈ Finset.range (p + 1),
        iteratedDerivWithin j F S (xEval n) * (t - xEval n) ^ j / (Nat.factorial j : ℝ)
    let G : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n ω j k => (1 / (n : ℝ)) * ∑ i : Fin n,
        w n (X i.val ω) j * lpDensityBasis p (U n (X i.val ω)) k
    let BS : ℕ → Ω → (Fin (p + 1) → ℝ) :=
      fun n ω j => (1 / (n : ℝ)) * ∑ i : Fin n,
        w n (X i.val ω) j * (F (X i.val ω) - P n (X i.val ω))
    let A := fun n : ℕ => lpDensityA p S K (f (xEval n)) (xEval n) (h n)
    let a := fun n : ℕ => lpDensitya p S K (f (xEval n))
      (iteratedDerivWithin (p + 1) F S (xEval n)) (xEval n) (h n)
    let meanG : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n j k => ∫ ω, G n ω j k ∂μ
    let meanBS : ℕ → (Fin (p + 1) → ℝ) :=
      fun n j => ∫ ω, BS n ω j ∂μ
    let frobeniusSq := fun (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) =>
      ∑ j : Fin (p + 1), ∑ k : Fin (p + 1), (M j k) ^ 2
    let euclideanSq := fun (v : Fin (p + 1) → ℝ) =>
      ∑ j : Fin (p + 1), (v j) ^ 2
    IsBigO atTop (fun n : ℕ => Real.sqrt (frobeniusSq (meanG n - A n))) h ∧
    IsBigO atTop (fun n : ℕ => ∫ ω, frobeniusSq (G n ω - meanG n) ∂μ)
      (fun n : ℕ => 1 / ((n : ℝ) * h n)) ∧
    IsLittleO atTop
      (fun n : ℕ => Real.sqrt (euclideanSq (meanBS n - h n ^ (p + 1) • a n)))
      (fun n : ℕ => h n ^ (p + 1)) ∧
    IsBigO atTop (fun n : ℕ => ∫ ω, euclideanSq (BS n ω - meanBS n) ∂μ)
      (fun n : ℕ => h n ^ (2 * p + 2) / ((n : ℝ) * h n)) := by
  /- @proof-region region.target-node.session.bedf0c225233e90e begin -/
  classical
  intro Ω _ μ _ ν _ hAC S hSupport hInterval F f hCDF xLimit hxLimit p hp
    hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRate hRegime hEvalMem
    hDensityEval K hKMeas hKBound hKSupport X hX hIndep hLaw
  intro U w P G BS A a meanG meanBS frobeniusSq euclideanSq
  obtain ⟨hxConv, d, b, lo, hi, g, hdb, hJ, hzeroJ, hlohi, hI, hxI, hgCont,
    hgEq, ⟨Mg, hgBound⟩, hRestr, hWin, hfConv, hInterior, hLeast, hGreatest,
    ⟨Md, hMd, hDBound⟩, ⟨C, hC, hgApprox⟩, hTaylor, hEnd, hChange⟩ :=
    local_window_calculus_473f0547 ν hAC S hSupport hInterval F f hCDF xLimit
      hxLimit p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero hRegime
      hEvalMem hDensityEval
  let J := Set.Icc d b
  let y := fun (n : ℕ) (u : ℝ) => xEval n + h n * u
  have hyU (n : ℕ) (t : ℝ) : y n (U n t) = t := by
    change xEval n + h n * ((t - xEval n) / h n) = t
    field_simp [(hhPos n).ne']
    <;> ring
  have hKzero (u : ℝ) (hu : u ∉ Set.Icc (-1 : ℝ) 1) : K u = 0 := by
    by_contra hk
    exact hu (hKSupport hk)
  obtain ⟨Mk, hMkBound⟩ := hKBound
  have hMk : 0 ≤ Mk := (abs_nonneg (K 0)).trans (hMkBound 0)
  have hBasis (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (j : Fin (p + 1)) :
      |lpDensityBasis p u j| ≤ 1 := by
    rw [lpDensityBasis, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu)
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hSample (H : ℝ → ℝ) (hm : Measurable H) (hb : ∃ B : ℝ, ∀ t, |H t| ≤ B)
      (n : ℕ) (hn' : 0 < n) :
      let Z := fun ω => (1 / (n : ℝ)) * ∑ i : Fin n, H (X i.val ω)
      (∫ ω, Z ω ∂μ) = (∫ t, H t ∂ν) ∧
      Integrable (fun ω => (Z ω - ∫ ω', Z ω' ∂μ) ^ 2) μ ∧
      (∫ ω, (Z ω - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ) ≤
        (∫ t, (H t) ^ 2 ∂ν) / (n : ℝ) := by
    let V : Fin n → Ω → ℝ := fun i ω => H (X i.val ω)
    let Z := fun ω => (1 / (n : ℝ)) * ∑ i : Fin n, V i ω
    change (∫ ω, Z ω ∂μ) = (∫ t, H t ∂ν) ∧
      Integrable (fun ω => (Z ω - ∫ ω', Z ω' ∂μ) ^ 2) μ ∧
      (∫ ω, (Z ω - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ) ≤ (∫ t, H t ^ 2 ∂ν) / (n : ℝ)
    obtain ⟨B, hB⟩ := hb
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hVm (i : Fin n) : Measurable (V i) := hm.comp (hX i.val)
    have hVi (i : Fin n) : MemLp (V i) ⊤ μ :=
      memLp_top_of_bound (hVm i).aestronglyMeasurable B
        (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs, V] using hB (X i.val ω))
    have hmap (L : ℝ → ℝ) (hL : Measurable L) (i : Fin n) :
        (∫ ω, L (X i.val ω) ∂μ) = (∫ t, L t ∂ν) := by
      rw [← hLaw i.val]
      exact (integral_map (hX i.val).aemeasurable hL.aestronglyMeasurable).symm
    have hZm : Measurable Z := by
      dsimp [Z]
      fun_prop
    have hzB (ω : Ω) : |Z ω| ≤ (1 / (n : ℝ)) * ((n : ℝ) * B) := by
      rw [show Z ω = (1 / (n : ℝ)) * ∑ i : Fin n, V i ω from rfl,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
      gcongr
      calc
        |∑ i : Fin n, V i ω| ≤ ∑ i : Fin n, |V i ω| := by simpa [Real.norm_eq_abs] using
          (norm_sum_le Finset.univ (fun i : Fin n => V i ω))
        _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hB (X i.val ω)
        _ = (n : ℝ) * B := by simp
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Z]
      rw [integral_const_mul, integral_finset_sum _ (fun i _ =>
        ((hVi i).mono_exponent (show (1 : ENNReal) ≤ ⊤ from le_top)).integrable (by norm_num))]
      simp only [V, hmap H hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    · let m := ∫ ω, Z ω ∂μ
      have hzcm : Measurable (fun ω => (Z ω - m) ^ 2) := by fun_prop
      have hzc := memLp_top_of_bound (μ := μ) hzcm.aestronglyMeasurable
        (((1 / (n : ℝ)) * ((n : ℝ) * B) + |m|) ^ 2) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          gcongr
          exact (abs_sub (Z ω) m).trans (by gcongr; exact hzB ω))
      exact (hzc.mono_exponent (show (1 : ENNReal) ≤ ⊤ from le_top)).integrable (by norm_num)
    · rw [← variance_eq_integral hZm.aemeasurable]
      have hz : Z = fun ω => (1 / (n : ℝ)) * (∑ i : Fin n, V i) ω := by
        funext ω
        simp [Z, Finset.sum_apply]
      rw [hz, variance_const_mul, IndepFun.variance_sum
        (fun i _ => (hVi i).mono_exponent le_top) (by
          intro i _ j _ hij
          exact (hIndep.indepFun (fun he => hij (Fin.ext he))).comp hm hm)]
      calc
        _ ≤ (1 / (n : ℝ)) ^ 2 * ∑ _i : Fin n, ∫ t, H t ^ 2 ∂ν := by
          gcongr with i hi
          exact (variance_le_expectation_sq (hVm i).aestronglyMeasurable).trans_eq
            (hmap (fun t => H t ^ 2) (hm.pow_const 2) i)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hgJ (n : ℕ) (hw : (fun u : ℝ => y n u) '' J ⊆ Set.Icc lo hi) :
      ContinuousOn (fun u => g (y n u)) J ∧ ∀ u ∈ J, 0 ≤ g (y n u) ∧ g (y n u) ≤ Mg := by
    have hym : Continuous (y n) := by dsimp [y]; fun_prop
    have hmaps : Set.MapsTo (y n) J (Set.Icc lo hi) := fun u hu => hw ⟨u, hu, rfl⟩
    exact ⟨hgCont.comp hym.continuousOn hmaps, fun u hu => hgBound _ (hmaps hu)⟩
  have hMg : 0 ≤ Mg := (hgBound _ hxI).1.trans (hgBound _ hxI).2
  have hJSize : (volume.restrict J).real Set.univ = b - d := by
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hdb.le)]
  have hIntBound (L : ℝ → ℝ) (B : ℝ) (hL : ∀ u ∈ J, |L u| ≤ B) :
      |∫ u in J, L u| ≤ B * (b - d) := by
    have hev : ∀ᵐ u ∂volume.restrict J, ‖L u‖ ≤ B := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with u hu
      simpa only [Real.norm_eq_abs] using hL u hu
    simpa only [Real.norm_eq_abs, hJSize] using norm_integral_le_of_norm_le_const hev
  have hInt (L : ℝ → ℝ) (B : ℝ) (hm : AEStronglyMeasurable L (volume.restrict J))
      (hL : ∀ u ∈ J, |L u| ≤ B) : Integrable L (volume.restrict J) := by
    have hLp := memLp_top_of_bound hm B (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with u hu
      simpa only [Real.norm_eq_abs] using hL u hu)
    exact (hLp.mono_exponent (show (1 : ENNReal) ≤ ⊤ from le_top)).integrable (by norm_num)
  have hRegInt (n : ℕ) (hw : J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n))
      (L : ℝ → ℝ) (hL : ∀ u ∉ Set.Icc (-1 : ℝ) 1, L u = 0) :
      (∫ u in lpDensityRegion S (xEval n) (h n), L u) = ∫ u in J, L u := by
    have hs : MeasurableSet S := by rw [hSupport]; exact ν.isClosed_support.measurableSet
    have hy : Continuous (y n) := by dsimp [y]; fun_prop
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (hy.measurable hs) ?_ ?_
    · rw [hw]; exact Set.inter_subset_right
    · intro u hu
      apply hL
      intro hui
      exact hu.2 (hw.symm ▸ ⟨hui, hu.1⟩)
  have hRescale (n : ℕ) (hc : ∀ H : ℝ → ℝ, Measurable H →
      (∃ M : ℝ, ∀ u, |H u| ≤ M) → Function.support H ⊆ Set.Icc (-1 : ℝ) 1 →
      (∫ t, H (U n t) ∂ν) = h n * ∫ u in J, H u * g (y n u))
      (q : ℝ → ℝ) (hm : Measurable q) (hb : ∃ B : ℝ, ∀ u, |q u| ≤ B)
      (hs : Function.support q ⊆ Set.Icc (-1 : ℝ) 1) :
      (∫ t, q (U n t) / h n ∂ν) = (∫ u in J, q u * g (y n u)) ∧
      (∫ t, (q (U n t) / h n) ^ 2 ∂ν) = (∫ u in J, (q u) ^ 2 * g (y n u)) / h n := by
    obtain ⟨B, hB⟩ := hb
    have hq2 := hc (fun u => q u ^ 2) (hm.pow_const 2)
      ⟨B ^ 2, fun u => by rw [abs_pow]; gcongr; exact hB u⟩ (by
        intro u hu
        apply hs
        intro hqu
        exact hu (by simp [hqu]))
    constructor
    · simp only [div_eq_mul_inv, integral_mul_const, hc q hm ⟨B, hB⟩ hs]
      field_simp [(hhPos n).ne']
    · change (∫ t, (q (U n t) / h n) ^ 2 ∂ν) = _
      simp only [div_eq_mul_inv, mul_pow, integral_mul_const]
      have hq2' : (∫ t, q (U n t) ^ 2 ∂ν) = h n * ∫ u in J, q u ^ 2 * g (y n u) := hq2
      rw [hq2']
      field_simp [(hhPos n).ne']
      <;> ring
  let Q := fun (j : Fin (p + 1)) (u : ℝ) => lpDensityBasis p u j * K u
  have hQm (j : Fin (p + 1)) : Measurable (Q j) := by
    dsimp [Q, lpDensityBasis]
    exact (measurable_id.pow_const _).mul hKMeas
  have hQb (j : Fin (p + 1)) (u : ℝ) : |Q j u| ≤ Mk := by
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [show Q j u = _ from rfl, abs_mul]
      calc
        _ ≤ 1 * Mk := mul_le_mul (hBasis u hu j) (hMkBound u) (abs_nonneg _) zero_le_one
        _ = Mk := one_mul _
    · simpa [Q, hKzero u hu] using hMk
  have hQsample (n : ℕ) (hn' : 0 < n)
      (hc : ∀ H : ℝ → ℝ, Measurable H → (∃ M : ℝ, ∀ u, |H u| ≤ M) →
        Function.support H ⊆ Set.Icc (-1 : ℝ) 1 →
        (∫ t, H (U n t) ∂ν) = h n * ∫ u in J, H u * g (y n u))
      (j : Fin (p + 1)) (R : ℝ → ℝ) (hm : Measurable R)
      (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R u| ≤ B)
      (B : ℝ) (hB : 0 ≤ B) (hR : ∀ u ∈ J, |R u| ≤ B)
      (hg : ∀ u ∈ J, 0 ≤ g (y n u) ∧ g (y n u) ≤ Mg) :
      let Z := fun ω => (1 / (n : ℝ)) * ∑ i : Fin n,
        w n (X i.val ω) j * R (U n (X i.val ω))
      let m := ∫ ω, Z ω ∂μ
      m = (∫ u in J, Q j u * R u * g (y n u)) ∧
      Integrable (fun ω => (Z ω - m) ^ 2) μ ∧
      (∫ ω, (Z ω - m) ^ 2 ∂μ) ≤
        ((Mk * B) ^ 2 * Mg * (b - d)) / ((n : ℝ) * h n) := by
    let q := fun u => Q j u * R u
    obtain ⟨B', hB', hR'⟩ := hb
    have hqz (u : ℝ) (hu : u ∉ Set.Icc (-1 : ℝ) 1) : q u = 0 := by
      simp [q, Q, hKzero u hu]
    have hqb : ∀ u, |q u| ≤ Mk * B' := by
      intro u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · change |Q j u * R u| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hQb j u) (hR' u hu) (abs_nonneg _) hMk
      · rw [hqz u hu, abs_zero]
        positivity
    have hqm : Measurable q := (hQm j).mul hm
    obtain ⟨hmq, hsq⟩ := hRescale n hc q hqm ⟨_, hqb⟩ (by
      intro u hu
      by_contra hnu
      exact hu (hqz u hnu))
    have hUm : Measurable (U n) := by dsimp [U]; fun_prop
    let H := fun t => q (U n t) / h n
    have hhB : ∃ B : ℝ, ∀ t, |H t| ≤ B := by
      refine ⟨Mk * B' / h n, fun t => ?_⟩
      change |q (U n t) / h n| ≤ _
      rw [abs_div, abs_of_pos (hhPos n)]
      exact div_le_div_of_nonneg_right (hqb _) (hhPos n).le
    obtain ⟨hme, hIntZ, hVar⟩ := hSample H ((hqm.comp hUm).div_const _) hhB n hn'
    have hZ (t : ℝ) : H t = w n t j * R (U n t) := by
      dsimp [H, q, Q, w]
      ring
    change (∫ t, H t ∂ν) = _ at hmq
    change (∫ t, (H t) ^ 2 ∂ν) = _ at hsq
    simp only [hZ] at hme hIntZ hVar hmq hsq
    refine ⟨hme.trans hmq, hIntZ, hVar.trans ?_⟩
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
      rw [hsq, div_div, mul_comm (h n) (n : ℝ)]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hnR.le (hhPos n).le)
      apply (le_abs_self _).trans
      apply hIntBound
      intro u hu
      rw [abs_mul, abs_pow, abs_of_nonneg (hg u hu).1]
      apply mul_le_mul _ (hg u hu).2 (hg u hu).1 (sq_nonneg _)
      gcongr
      change |Q j u * R u| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hQb j u) (hR u hu) (abs_nonneg _) hMk
  have hBasisM (k : Fin (p + 1)) : Measurable (fun u => lpDensityBasis p u k) := by
    dsimp [lpDensityBasis]; fun_prop
  have hGentry : ∀ᶠ n : ℕ in atTop, ∀ j k,
      |meanG n j k - A n j k| ≤ (Mk * C * (b - d)) * h n ∧
      Integrable (fun ω => (G n ω j k - meanG n j k) ^ 2) μ ∧
      (∫ ω, (G n ω j k - meanG n j k) ^ 2 ∂μ) ≤
        (Mk ^ 2 * Mg * (b - d)) / ((n : ℝ) * h n) := by
    filter_upwards [hn, hWin, hChange, hgApprox] with n hn' hw hc hga
    intro j k
    let r := fun u => lpDensityBasis p u k
    let L := fun u => Q j u * r u
    have hLm : Measurable L := (hQm j).mul (hBasisM k)
    have hLb (u : ℝ) (hu : u ∈ J) : |L u| ≤ Mk := by
      change |Q j u * r u| ≤ _
      rw [abs_mul]
      calc
        _ ≤ Mk * 1 := mul_le_mul (hQb j u) (hBasis u (hJ hu) k) (abs_nonneg _) hMk
        _ = Mk := mul_one _
    have hg := hgJ n hw.2.1
    obtain ⟨he, hi', hv⟩ := hQsample n hn' hc j r (hBasisM k)
      ⟨1, zero_le_one, fun u hu => hBasis u hu k⟩ 1 zero_le_one
      (fun u hu => hBasis u (hJ hu) k) hg.2
    refine ⟨?_, hi', ?_⟩
    · have he' : meanG n j k = ∫ u in J, L u * g (y n u) := he
      have hA : A n j k = f (xEval n) * ∫ u in J, L u := by
        change f (xEval n) * (∫ u in lpDensityRegion S (xEval n) (h n),
          lpDensityBasis p u j * lpDensityBasis p u k * K u) = _
        congr 1
        rw [hRegInt n hw.1 _ (fun u hu => by simp [hKzero u hu])]
        congr 1
        funext u
        dsimp [L, Q, r]
        ring
      have hgM := hg.1.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hIg : Integrable (fun u => L u * g (y n u)) (volume.restrict J) := by
        refine hInt _ (Mk * Mg) (hLm.aestronglyMeasurable.mul hgM) fun u hu => ?_
        rw [abs_mul, abs_of_nonneg (hg.2 u hu).1]
        exact mul_le_mul (hLb u hu) (hg.2 u hu).2 (hg.2 u hu).1 hMk
      have hIL := hInt L Mk hLm.aestronglyMeasurable hLb
      rw [he', hA, ← integral_const_mul, ← integral_sub hIg (hIL.const_mul _)]
      calc
        _ ≤ (Mk * (C * h n)) * (b - d) := by
          apply hIntBound
          intro u hu
          rw [show L u * g (y n u) - f (xEval n) * L u =
            L u * (g (y n u) - f (xEval n)) by ring, abs_mul]
          exact mul_le_mul (hLb u hu) (hga u hu).1 (abs_nonneg _) hMk
        _ = _ := by ring
    · simpa only [mul_one] using hv
  let R := fun (n : ℕ) (u : ℝ) => F (y n u) - P n (y n u)
  let D := fun n : ℕ => iteratedDerivWithin (p + 1) F S (xEval n) / (Nat.factorial (p + 1) : ℝ)
  let T := fun (n : ℕ) (u : ℝ) => h n ^ (p + 1) * D n * u ^ (p + 1)
  have hRm (n : ℕ) : Measurable (R n) := by
    have hFm : Measurable F := by rw [hCDF]; exact (monotone_cdf ν).measurable
    have hPm : Measurable (P n) := by
      dsimp [P]
      apply Finset.measurable_sum
      intro j hj
      fun_prop
    have hym : Measurable (y n) := by dsimp [y]; fun_prop
    exact (hFm.comp hym).sub (hPm.comp hym)
  have hRb (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R n u| ≤ B := by
    have hPc : Continuous (P n) := by dsimp [P]; fun_prop
    have hyc : Continuous (y n) := by dsimp [y]; fun_prop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hPc.comp hyc).continuousOn
    have h0 : 0 ∈ Set.Icc (-1 : ℝ) 1 := by norm_num [Set.mem_Icc]
    have hB0 := (norm_nonneg _).trans (hB 0 h0)
    refine ⟨1 + B, by linarith, fun u hu => ?_⟩
    have hF : |F (y n u)| ≤ 1 := by
      rw [hCDF, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    exact (abs_sub _ _).trans (add_le_add hF (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB u hu))
  have hRT (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ J, |R n u - T n u| ≤ ε * h n ^ (p + 1) := by
    filter_upwards [hTaylor ε hε] with n htn
    intro u hu
    have hy : y n u - xEval n = h n * u := by dsimp [y]; ring
    dsimp [R, T, D, P]
    rw [hy]
    convert htn u hu using 2
    ring
  have hTb : ∀ᶠ n : ℕ in atTop, ∀ u ∈ J, |T n u| ≤ Md * h n ^ (p + 1) := by
    filter_upwards [hDBound] with n hd
    intro u hu
    have hfac : (1 : ℝ) ≤ (Nat.factorial (p + 1) : ℝ) := by
      exact_mod_cast (Nat.factorial_pos (p + 1))
    have hD : |D n| ≤ Md := by
      dsimp [D]
      rw [abs_div, abs_of_pos (by linarith : 0 < (Nat.factorial (p + 1) : ℝ))]
      exact (div_le_self (abs_nonneg _) hfac).trans (hd _ le_rfl)
    have hh : 0 ≤ h n ^ (p + 1) := pow_nonneg (hhPos n).le _
    dsimp [T]
    rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_pow]
    calc
      _ ≤ (h n ^ (p + 1) * Md) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hD hh)
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hJ hu))) (pow_nonneg (abs_nonneg _) _)
        (mul_nonneg hh hMd)
      _ = _ := by ring
  have hRtail : ∀ᶠ n : ℕ in atTop, ∀ u ∈ J, |R n u| ≤ (Md + 1) * h n ^ (p + 1) := by
    filter_upwards [hRT 1 one_pos, hTb] with n hrt htb
    intro u hu
    calc
      |R n u| = |R n u - 0| := by rw [sub_zero]
      _ ≤ |R n u - T n u| + |T n u - 0| := abs_sub_le _ _ _
      _ ≤ 1 * h n ^ (p + 1) + Md * h n ^ (p + 1) := by
        rw [sub_zero]
        exact add_le_add (hrt u hu) (htb u hu)
      _ = _ := by ring
  have hBSentry (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ j,
      |meanBS n j - h n ^ (p + 1) * a n j| ≤
        (Mk * (ε * Mg + Md * C * h n) * (b - d)) * h n ^ (p + 1) ∧
      Integrable (fun ω => (BS n ω j - meanBS n j) ^ 2) μ ∧
      (∫ ω, (BS n ω j - meanBS n j) ^ 2 ∂μ) ≤
        ((Mk * (Md + 1)) ^ 2 * Mg * (b - d)) *
          (h n ^ (2 * p + 2) / ((n : ℝ) * h n)) := by
    filter_upwards [hn, hWin, hChange, hgApprox, hRT ε hε, hTb, hRtail]
      with n hn' hw hc hga hrt htb hrb
    intro j
    have hg := hgJ n hw.2.1
    have hhn := hhPos n
    have hh : 0 ≤ h n ^ (p + 1) := pow_nonneg hhn.le _
    have hB : 0 ≤ (Md + 1) * h n ^ (p + 1) := mul_nonneg (by linarith) hh
    have hRU (t : ℝ) : R n (U n t) = F t - P n t := by dsimp [R]; rw [hyU]
    obtain ⟨he, hi', hv⟩ := hQsample n hn' hc j (R n) (hRm n) (hRb n)
      ((Md + 1) * h n ^ (p + 1)) hB hrb hg.2
    simp only [hRU] at he hi' hv
    refine ⟨?_, hi', hv.trans_eq ?_⟩
    · have ha' : h n ^ (p + 1) * a n j = ∫ u in J, Q j u * T n u * f (xEval n) := by
        change h n ^ (p + 1) * (f (xEval n) * D n * ∫ u in
          lpDensityRegion S (xEval n) (h n), u ^ (p + 1) * lpDensityBasis p u j * K u) = _
        rw [hRegInt n hw.1 _ (fun u hu => by simp [hKzero u hu]), ← mul_assoc,
          ← integral_const_mul]
        congr 1
        funext u
        dsimp [Q, T]
        ring
      have he' : meanBS n j = ∫ u in J, Q j u * R n u * g (y n u) := he
      have hgM := hg.1.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hTm : Measurable (T n) := by dsimp [T]; fun_prop
      have hIg : Integrable (fun u => Q j u * R n u * g (y n u)) (volume.restrict J) := by
        refine hInt _ (Mk * ((Md + 1) * h n ^ (p + 1)) * Mg)
          (((hQm j).mul (hRm n)).aestronglyMeasurable.mul hgM) fun u hu => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hg.2 u hu).1]
        exact mul_le_mul (mul_le_mul (hQb j u) (hrb u hu) (abs_nonneg _) hMk)
          (hg.2 u hu).2 (hg.2 u hu).1 (mul_nonneg hMk hB)
      have hIT : Integrable (fun u => Q j u * T n u * f (xEval n)) (volume.restrict J) := by
        refine hInt _ (Mk * (Md * h n ^ (p + 1)) * |f (xEval n)|)
          ((((hQm j).mul hTm).mul_const _).aestronglyMeasurable) fun u hu => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hQb j u) (htb u hu) (abs_nonneg _) hMk) (abs_nonneg _)
      rw [he', ha', ← integral_sub hIg hIT]
      calc
        _ ≤ (Mk * ((ε * h n ^ (p + 1)) * Mg + (Md * h n ^ (p + 1)) * (C * h n))) *
            (b - d) := by
          apply hIntBound
          intro u hu
          rw [show Q j u * R n u * g (y n u) - Q j u * T n u * f (xEval n) =
            Q j u * ((R n u - T n u) * g (y n u) + T n u * (g (y n u) - f (xEval n))) by ring,
            abs_mul]
          refine mul_le_mul (hQb j u) ?_ (abs_nonneg _) hMk
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hg.2 u hu).1]
          exact add_le_add
            (mul_le_mul (hrt u hu) (hg.2 u hu).2 (hg.2 u hu).1 (mul_nonneg hε.le hh))
            (mul_le_mul (htb u hu) (hga u hu).1 (abs_nonneg _) (mul_nonneg hMd hh))
        _ = _ := by ring
    · have hp' : 2 * p + 2 = (p + 1) * 2 := by omega
      rw [hp', pow_mul]
      ring
  let N : ℝ := (p + 1 : ℕ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hSumBound (v : Fin (p + 1) → ℝ) (B : ℝ) (hv : ∀ j, v j ≤ B) :
      (∑ j, v j) ≤ N * B := by
    calc
      _ ≤ ∑ _j : Fin (p + 1), B := Finset.sum_le_sum fun j _ => hv j
      _ = _ := by simp [N]
  have hSqSum (v : Fin (p + 1) → ℝ) :
      (∑ j, v j ^ 2) ≤ (∑ j, |v j|) ^ 2 := by
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |v j|)
        (fun j _ => abs_nonneg (v j)))
  have hSqrtVec (v : Fin (p + 1) → ℝ) :
      Real.sqrt (∑ j, v j ^ 2) ≤ ∑ j, |v j| :=
    Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hSqSum v⟩
  have hSqrtMat (v : Fin (p + 1) → Fin (p + 1) → ℝ) :
      Real.sqrt (∑ j, ∑ k, v j k ^ 2) ≤ ∑ j, ∑ k, |v j k| := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    refine (Finset.sum_le_sum fun j _ => hSqSum (v j)).trans ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hIntSum (V : Fin (p + 1) → Ω → ℝ) (hv : ∀ j, Integrable (V j) μ) :
      (∫ ω, ∑ j, V j ω ∂μ) = ∑ j, ∫ ω, V j ω ∂μ :=
    integral_finset_sum _ fun j _ => hv j
  refine ⟨isBigO_iff.mpr ?_, isBigO_iff.mpr ?_, isLittleO_iff.mpr ?_, isBigO_iff.mpr ?_⟩
  · refine ⟨N * N * (Mk * C * (b - d)), ?_⟩
    filter_upwards [hGentry] with n he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hhPos n)]
    change Real.sqrt (∑ j, ∑ k, (meanG n j k - A n j k) ^ 2) ≤ _
    refine (hSqrtMat _).trans ?_
    calc
      _ ≤ N * (N * ((Mk * C * (b - d)) * h n)) :=
        hSumBound _ _ fun j => hSumBound _ _ fun k => (he j k).1
      _ = _ := by ring
  · refine ⟨N * N * (Mk ^ 2 * Mg * (b - d)), ?_⟩
    filter_upwards [hGentry] with n he
    change ‖∫ ω, ∑ j, ∑ k, (G n ω j k - meanG n j k) ^ 2 ∂μ‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (by have := (hhPos n).le; positivity)]
    rw [hIntSum (fun j ω => ∑ k, (G n ω j k - meanG n j k) ^ 2) (fun j =>
      integrable_finset_sum _ (fun k _ => (he j k).2.1))]
    calc
      _ ≤ N * (N * ((Mk ^ 2 * Mg * (b - d)) / ((n : ℝ) * h n))) := by
        apply hSumBound
        intro j
        rw [hIntSum (fun k ω => (G n ω j k - meanG n j k) ^ 2) (fun k => (he j k).2.1)]
        exact hSumBound _ _ fun k => (he j k).2.2
      _ = _ := by ring
  · intro c hc
    have hlen : 0 ≤ b - d := sub_nonneg.mpr hdb.le
    let M := N * Mk * (b - d) * (Mg + Md * C)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let ε := c / (M + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hBSentry ε hε, hhZero.eventually_le_const hε] with n he hhn
    have hh : 0 ≤ h n ^ (p + 1) := pow_nonneg (hhPos n).le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hh]
    change Real.sqrt (∑ j, (meanBS n j - h n ^ (p + 1) * a n j) ^ 2) ≤ _
    refine (hSqrtVec _).trans ((hSumBound _ _ fun j => (he j).1).trans ?_)
    calc
      _ ≤ N * ((Mk * (ε * Mg + Md * C * ε) * (b - d)) * h n ^ (p + 1)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (le_refl (ε * Mg)) (mul_le_mul_of_nonneg_left hhn (mul_nonneg hMd hC)))
            hMk) hlen) hh) hN
      _ = (M * ε) * h n ^ (p + 1) := by dsimp only [M]; ring
      _ ≤ c * h n ^ (p + 1) := by
        apply mul_le_mul_of_nonneg_right _ hh
        calc
          M * ε ≤ (M + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
          _ = c := by dsimp [ε]; field_simp [show M + 1 ≠ 0 by positivity]
  · refine ⟨N * ((Mk * (Md + 1)) ^ 2 * Mg * (b - d)), ?_⟩
    filter_upwards [hBSentry 1 one_pos] with n he
    change ‖∫ ω, ∑ j, (BS n ω j - meanBS n j) ^ 2 ∂μ‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by have := (hhPos n).le; positivity),
      hIntSum (fun j ω => (BS n ω j - meanBS n j) ^ 2) (fun j => (he j).2.1)]
    exact (hSumBound _ _ fun j => (he j).2.2).trans_eq (by ring)
  /- @proof-region region.target-node.session.bedf0c225233e90e end -/

end Statlib.Imported
