import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_795141110_34569677_1014f528
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb



open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem normalized_spectral_background_c30344de : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : SkewSpikeNoiseIndex → Ω → ℝ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hVariance : ∀ p : SkewSpikeNoiseIndex, variance (eps p) μ = 1)
    (hMoments : ∀ (p : SkewSpikeNoiseIndex) (k : ℕ), 0 < k →
      Integrable (fun ω : Ω => |eps p ω| ^ k) μ)
    (H : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ (n : ℕ) (ω : Ω), (H n ω).IsHermitian),
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise eps n ω)
    let nuH (n : ℕ) (ω : Ω) : Measure ℝ :=
      (n : ENNReal)⁻¹ • Finset.univ.sum (fun j : Fin n =>
        Measure.dirac ((hHermitian n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)))
    (∃ d N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ ω : Ω,
      Module.finrank ℂ (LinearMap.range (H n ω - W n ω).mulVecLin) ≤ d) →
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => ∫ x, f x ∂(nuH n ω)) atTop
          (𝓝 (∫ x, f x ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure))) := by
  /- @proof-region region.target-node.session.423f30a3ac88adfc begin -/
  intro Ω instΩ μ instμ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments H hHermitian W nuH hRank
  let T (n : ℕ) (ω : Ω) := skewSpikeTimesI (skewSpikeNoise eps n ω)
  let z (c : ℂ) (p : SkewSpikeNoiseIndex) (ω : Ω) := c * (eps p ω : ℂ)
  have hzMeas (c : ℂ) (p : SkewSpikeNoiseIndex) : Measurable (z c p) := by
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hMeasurable p))
  have hzIndep (c : ℂ) : iIndepFun (z c) μ := by
    exact hIndependent.comp (fun _ x => c * (x : ℂ))
      (fun _ => measurable_const.mul Complex.continuous_ofReal.measurable)
  have hzIdent (c : ℂ) (p q : SkewSpikeNoiseIndex) : IdentDistrib (z c p) (z c q) μ μ := by
    exact (hIdentical p q).comp
      (show Measurable (fun x : ℝ => c * (x : ℂ)) from
        measurable_const.mul Complex.continuous_ofReal.measurable)
  have hzNorm (c : ℂ) (hc : ‖c‖ = 1) (p : SkewSpikeNoiseIndex) (ω : Ω) :
      ‖z c p ω‖ = |eps p ω| := by
    simp [z, hc, Complex.norm_real, Real.norm_eq_abs]
  have hzMoment (c : ℂ) (hc : ‖c‖ = 1) (p : SkewSpikeNoiseIndex) (k : ℕ) (hk : 0 < k) :
      Integrable (fun ω => ‖z c p ω‖ ^ k) μ := by
    simpa only [hzNorm c hc] using hMoments p k hk
  have hzInt (c : ℂ) (hc : ‖c‖ = 1) (p : SkewSpikeNoiseIndex) : Integrable (z c p) μ := by
    apply (integrable_norm_iff (hzMeas c p).aestronglyMeasurable).mp
    simpa only [pow_one] using hzMoment c hc p 1 (by decide)
  have hzSecond (c : ℂ) (hc : ‖c‖ = 1) (p : SkewSpikeNoiseIndex) :
      (∫ ω, ‖z c p ω‖ ^ (2 : ℕ) ∂μ) = 1 := by
    simpa only [hzNorm c hc, sq_abs] using
      (variance_of_integral_eq_zero (hMeasurable p).aemeasurable (hMean p)).symm.trans (hVariance p)
  have hSkew (n : ℕ) (ω : Ω) (a b : Fin n) :
      skewSpikeNoise eps n ω b a = -skewSpikeNoise eps n ω a b := by
    rcases lt_trichotomy a.val b.val with hab | hab | hba
    · simp [skewSpikeNoise, hab, not_lt_of_gt hab]
    · simp [skewSpikeNoise, hab]
    · simp [skewSpikeNoise, hba, not_lt_of_gt hba]
  have hT (n : ℕ) (ω : Ω) : (T n ω).IsHermitian :=
    skewSpikeTimesI_isHermitian _ (hSkew n ω)
  have hzMean (c : ℂ) (p : SkewSpikeNoiseIndex) : (∫ ω, z c p ω ∂μ) = 0 := by
    change (∫ ω, c * (eps p ω : ℂ) ∂μ) = 0
    rw [integral_const_mul, integral_complex_ofReal, hMean p]
    simp
  have hEntries (n : ℕ) (ω : Ω) (a b : Fin n) :
      T n ω a b = if hab : a.val < b.val then z Complex.I ⟨(a.val, b.val), hab⟩ ω
        else if hba : b.val < a.val then star (z Complex.I ⟨(b.val, a.val), hba⟩ ω) else 0 := by
    by_cases hab : a.val < b.val
    · simp [T, skewSpikeTimesI, skewSpikeNoise, z, hab]
    · by_cases hba : b.val < a.val
      · simp [T, skewSpikeTimesI, skewSpikeNoise, z, hab, hba, Complex.ofReal_neg,
          mul_neg, neg_mul]
      · simp [T, skewSpikeTimesI, skewSpikeNoise, hab, hba]
  have hNegEntries (n : ℕ) (ω : Ω) (a b : Fin n) :
      (-T n ω) a b = if hab : a.val < b.val then z (-Complex.I) ⟨(a.val, b.val), hab⟩ ω
        else if hba : b.val < a.val then star (z (-Complex.I) ⟨(b.val, a.val), hba⟩ ω) else 0 := by
    change -(T n ω a b) = _
    rw [hEntries]
    by_cases hab : a.val < b.val
    · simp [hab, z, neg_mul]
    · by_cases hba : b.val < a.val <;> simp [hab, hba, z, neg_mul]
  have hScale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (r : ℝ) :
      ((r : ℂ) • A).IsHermitian := by
    change ((r : ℂ) • A).conjTranspose = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.eq]
    congr 1
    change (starRingEnd ℂ) (r : ℂ) = (r : ℂ)
    exact Complex.conj_ofReal r
  have hW (n : ℕ) (ω : Ω) : (W n ω).IsHermitian := by
    change (((Real.sqrt (n : ℝ) : ℂ)⁻¹) • T n ω).IsHermitian
    rw [← Complex.ofReal_inv]
    exact hScale _ (hT n ω) _
  have hNW (n : ℕ) (ω : Ω) : (-W n ω).IsHermitian := (hW n ω).neg
  have hPlus := ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2
    μ 1 zero_lt_one (z Complex.I) (hzMeas _) (hzIndep _) (hzIdent _)
    (hzInt _ Complex.norm_I) (hzMean _) (fun p => hzMoment _ Complex.norm_I p 2 (by decide))
    (fun p => by simpa using hzSecond _ Complex.norm_I p)
    (fun p => hzMoment _ Complex.norm_I p 4 (by decide)) T hEntries (fun n ω => hW (n+1) ω)
  have hNegNorm : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hMinus := ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2
    μ 1 zero_lt_one (z (-Complex.I)) (hzMeas _) (hzIndep _) (hzIdent _)
    (hzInt _ hNegNorm) (hzMean _) (fun p => hzMoment _ hNegNorm p 2 (by decide))
    (fun p => by simpa using hzSecond _ hNegNorm p)
    (fun p => hzMoment _ hNegNorm p 4 (by decide)) (fun n ω => -T n ω) hNegEntries
    (fun n ω => by simpa only [smul_neg] using hNW (n+1) ω)
  have hSC := ext_semicircle_law_bai_and_silverstein_2010_theorem_6515c10a
    μ (z Complex.I) (hzMeas _) (hzIndep _) (hzIdent _) (hzInt _ Complex.norm_I)
    (hzMean _) (fun p => hzMoment _ Complex.norm_I p 2 (by decide)) (hzSecond _ Complex.norm_I)
    T hT (fun n ω a => by simp [hEntries]) (fun n ω a b hab => by simp [hEntries, hab])
  filter_upwards [hPlus, hMinus, hSC] with ω hPlusω hMinusω hSCω
  have hNorm : Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) := by
    let top (n : ℕ) : Fin (Fintype.card (Fin (n+1))) :=
      ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos n⟩
    have h₁ : Tendsto (fun n => (hW (n+1) ω).eigenvalues₀ (top n)) atTop (𝓝 (2 : ℝ)) := by
      simpa only [mul_one] using hPlusω
    have h₂ : Tendsto (fun n => (hNW (n+1) ω).eigenvalues₀ (top n)) atTop (𝓝 (2 : ℝ)) := by
      simpa only [smul_neg, mul_one] using hMinusω
    have hTop {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian)
        {x : ℝ} (hx : x ∈ spectrum ℝ A) : x ≤ hA.eigenvalues₀ (top n) := by
      rw [hA.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨j, rfl⟩ := hx
      change hA.eigenvalues₀ _ ≤ _
      exact hA.eigenvalues₀_antitone (by change (0 : ℕ) ≤ _; exact Nat.zero_le _)
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hNormEq (n : ℕ) : ‖W (n+1) ω‖ =
        max ((hW (n+1) ω).eigenvalues₀ (top n)) ((hNW (n+1) ω).eigenvalues₀ (top n)) := by
      have hMem {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian) :
          hA.eigenvalues₀ (top n) ∈ spectrum ℝ A := by
        simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using
          hA.eigenvalues_mem_spectrum_real ((Fintype.equivOfCardEq
            (α := Fin (Fintype.card (Fin (n+1)))) (β := Fin (n+1))
            (Fintype.card_fin _)) (top n))
      apply le_antisymm
      · have hAbs (j : Fin (n+1)) : |(hW (n+1) ω).eigenvalues j| ≤
            max ((hW (n+1) ω).eigenvalues₀ (top n)) ((hNW (n+1) ω).eigenvalues₀ (top n)) := by
          have hj := (hW (n+1) ω).eigenvalues_mem_spectrum_real j
          have hj' : -(hW (n+1) ω).eigenvalues j ∈ spectrum ℝ (-W (n+1) ω) := by
            rw [← spectrum.neg_eq, Set.mem_neg, neg_neg]
            exact hj
          rw [abs_le]
          constructor
          · exact neg_le.mp (le_max_of_le_right (hTop (hNW (n+1) ω) hj'))
          · exact le_max_of_le_left (hTop (hW (n+1) ω) hj)
        let A := W (n+1) ω
        let U := (hW (n+1) ω).eigenvectorUnitary
        let v : Fin (n+1) → ℂ := RCLike.ofReal ∘ (hW (n+1) ω).eigenvalues
        have hAeq : A = (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * Matrix.diagonal v *
            (↑(star U) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
          simpa only [Unitary.conjStarAlgAut_apply] using (hW (n+1) ω).spectral_theorem
        letI : CStarRing (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := Matrix.instCStarRing
        change ‖A‖ ≤ _
        rw [hAeq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
          Matrix.l2_opNorm_diagonal]
        have hNonneg : 0 ≤ max ((hW (n+1) ω).eigenvalues₀ (top n))
            ((hNW (n+1) ω).eigenvalues₀ (top n)) := (abs_nonneg _).trans (hAbs ⟨0, Nat.succ_pos n⟩)
        apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
        intro j
        simpa only [v, Function.comp_apply, RCLike.norm_ofReal] using hAbs j
      · apply max_le
        · exact (le_abs_self _).trans (spectrum.norm_le_norm_of_mem (hMem (hW (n+1) ω)))
        · simpa only [norm_neg] using
            (le_abs_self _).trans (spectrum.norm_le_norm_of_mem (hMem (hNW (n+1) ω)))
    simpa only [hNormEq, max_self] using h₁.max h₂
  refine ⟨hNorm, ?_⟩
  obtain ⟨d, N, hN, hRank⟩ := hRank
  intro f
  let a (n : ℕ) := (hHermitian n ω).eigenvalues
  let b (n : ℕ) := (hW n ω).eigenvalues
  have hSupport : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, b n j ∈ Set.Ioo (-3 : ℝ) 3 := by
    filter_upwards [hNorm.eventually_lt_const (show (2 : ℝ) < 3 by norm_num)] with n hn j
    haveI : Nonempty (Fin n) := ⟨j⟩
    have hj : |b n j| ≤ ‖W n ω‖ :=
      spectrum.norm_le_norm_of_mem ((hW n ω).eigenvalues_mem_spectrum_real j)
    exact abs_lt.mp (hj.trans_lt hn)
  have hGap : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      let cdf (c : Fin n → ℝ) : ℝ :=
        ((Finset.univ.filter (fun j : Fin n => c j ≤ x)).card : ℝ) / (n : ℝ)
      |cdf (a n) - cdf (b n)| ≤ (d : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn x
    let F (x : ℝ) := |((Finset.univ.filter (fun j : Fin n => a n j ≤ x)).card : ℝ) / (n : ℝ) -
      ((Finset.univ.filter (fun j : Fin n => b n j ≤ x)).card : ℝ) / (n : ℝ)|
    have hB : BddAbove (Set.range F) := by
      refine ⟨1, ?_⟩
      rintro y ⟨z, rfl⟩
      have hCount (c : Fin n → ℝ) :
          ((Finset.univ.filter (fun j : Fin n => c j ≤ z)).card : ℝ) ≤ n := by
        have hh := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (fun j => c j ≤ z)
        exact_mod_cast (by simpa using hh : (Finset.univ.filter (fun j : Fin n => c j ≤ z)).card ≤ n)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h01 (c : Fin n → ℝ) :
          0 ≤ ((Finset.univ.filter (fun j : Fin n => c j ≤ z)).card : ℝ) / (n : ℝ) ∧
          ((Finset.univ.filter (fun j : Fin n => c j ≤ z)).card : ℝ) / (n : ℝ) ≤ 1 := by
        exact ⟨div_nonneg (by positivity) hn0.le, (div_le_iff₀ hn0).2 (by simpa using hCount c)⟩
      obtain ⟨ha0, ha1⟩ := h01 (a n)
      obtain ⟨hb0, hb1⟩ := h01 (b n)
      dsimp only [F]
      rw [abs_le]
      constructor <;> linarith
    have hExt := ext_empirical_spectral_distribution_rank_inequality_db4d645b n (hN.trans hn)
      (H n ω) (W n ω) (hHermitian n ω) (hW n ω)
    change F x ≤ (d : ℝ) / (n : ℝ)
    rw [div_eq_mul_inv, mul_comm]
    exact (le_ciSup hB x).trans (hExt.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hRank n hn ω) (by positivity)))
  have hDiff := empirical_test_difference_of_cdf_gap_34569677 a b 3 (by norm_num)
    (d : ℝ) (by positivity) hSupport hGap f
  have hInt (n : ℕ) : (∫ x, f x ∂(nuH n ω)) = (n : ℝ)⁻¹ * ∑ j : Fin n, f (a n j) := by
    let q (j : Fin n) := (hHermitian n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    change (∫ x, f x ∂((n : ENNReal)⁻¹ • ∑ j : Fin n, Measure.dirac (q j))) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [integral_finset_sum_measure (fun j _ => integrable_dirac (by simp))]
    simp only [integral_dirac]
    congr 1
    let e := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
      (Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (Fintype.card_fin _))
    apply Finset.sum_equiv e (by simp)
    intro j _
    simp [q, a, e, Matrix.IsHermitian.eigenvalues]
  have hSum (n : ℕ) : (∑ j : Fin n, f (b n j)) =
      ∑ j : Fin n, f ((hT n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) / Real.sqrt (n : ℝ)) := by
    let r := (Real.sqrt (n : ℝ))⁻¹
    let U := (hT n ω).eigenvectorUnitary
    let v : Fin n → ℂ := fun j => ((r * (hT n ω).eigenvalues j : ℝ) : ℂ)
    have hv : v = (r : ℂ) • (RCLike.ofReal ∘ (hT n ω).eigenvalues) := by
      funext j
      simp [v, Complex.ofReal_mul, RCLike.ofReal_eq_complex_ofReal]
    have hWEq : W n ω = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal v *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
      change ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • T n ω = _
      rw [← Complex.ofReal_inv]
      change (r : ℂ) • T n ω = _
      have ht := (hT n ω).spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at ht
      change T n ω = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ (hT n ω).eigenvalues) * star (U : Matrix (Fin n) (Fin n) ℂ) at ht
      conv_lhs => rw [ht]
      rw [hv, Matrix.diagonal_smul, mul_smul_comm, smul_mul_assoc]
    have hChar : (W n ω).charpoly = (Matrix.diagonal v).charpoly := by
      rw [hWEq, Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    have hRoots : (W n ω).charpoly.roots = Multiset.map v (Finset.univ : Finset (Fin n)).val := by
      rw [hChar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero (v j))
    rw [(hW n ω).roots_charpoly_eq_eigenvalues] at hRoots
    let g (z : ℂ) := f z.re
    have hS := congrArg (fun m : Multiset ℂ => (Multiset.map g m).sum) hRoots
    have hSeq : (∑ j : Fin n, f (b n j)) = ∑ j : Fin n, f ((hT n ω).eigenvalues j / Real.sqrt (n : ℝ)) := by
      simpa only [Multiset.map_map, Function.comp_def, g, v, b, r, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re, ← Finset.sum_eq_multiset_sum, div_eq_inv_mul] using hS
    rw [hSeq]
    let e := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
      (Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (Fintype.card_fin _))
    symm
    apply Finset.sum_equiv e (by simp)
    intro j _
    simp [e, Matrix.IsHermitian.eigenvalues]
  have hBase : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n, f (b n j)) atTop
      (𝓝 (∫ x, f x ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure)) := by
    simpa only [hSum] using hSCω f
  have hAdd := hDiff.add hBase
  simpa only [one_div, mul_sub, sub_add_cancel, zero_add, hInt] using hAdd
  /- @proof-region region.target-node.session.423f30a3ac88adfc end -/

end Statlib.Imported

