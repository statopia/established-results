import Quadratic
import Lemma3
import ProbabilityTools

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

local instance matrixMeasurableSpace (N : ℕ) :
    MeasurableSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin N → Fin N → ℝ))

local instance matrixOpensMeasurableSpace (N : ℕ) :
    OpensMeasurableSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (OpensMeasurableSpace (Fin N → Fin N → ℝ))

local instance matrixBorelSpace (N : ℕ) :
    BorelSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (BorelSpace (Fin N → Fin N → ℝ))

local instance matrixMeasurableSMul₂ (N : ℕ) :
    MeasurableSMul₂ ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (MeasurableSMul₂ ℝ (Fin N → Fin N → ℝ))

lemma measurable_matrix_inv (p : ℕ) :
    Measurable (fun G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => G⁻¹) := by
  classical
  let f : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ →
      Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun G =>
    if G.det = 0 then 0 else G.det⁻¹ • G.adjugate
  have hdet : Measurable (fun G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => G.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable
      (fun G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => G.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  have hzero : MeasurableSet
      {G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ | G.det = 0} :=
    measurableSet_eq_fun hdet measurable_const
  have hf : Measurable f := by
    exact Measurable.ite hzero measurable_const (hdet.inv.smul hadj)
  convert hf using 1
  funext G
  dsimp [f]
  by_cases hz : G.det = 0
  · have hnot : ¬ IsUnit G.det := by
      simpa [isUnit_iff_ne_zero] using hz
    simp [hz, Matrix.nonsing_inv_apply_not_isUnit G hnot]
  · have hunit : IsUnit G.det := by
      simpa [isUnit_iff_ne_zero] using hz
    rw [if_neg hz, Matrix.nonsing_inv_apply G hunit]
    congr 1
    have hval : (hunit.unit : ℝ) = G.det := hunit.unit_spec
    have hinv := Units.val_inv_eq_inv_val hunit.unit
    simpa [hval] using hinv

lemma measurable_gramSample_matrix {p : ℕ} (hk : Kernel) (n : ℕ) (h x : ℝ) :
    Measurable (fun ω : SampleSpace => gramSample p hk.K n h x ω) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  exact measurable_gramSample_entry p hk n h x i j

lemma measurable_rhsSample_entry {p : ℕ} (hk : Kernel) (n : ℕ) (h x : ℝ)
    (k : Fin (p + 1)) :
    Measurable (fun ω : SampleSpace => rhsSample p hk.K n h x ω k) := by
  have hpoly_cont : Continuous (fun u : ℝ => polyVec p u k) := by
    simp only [polyVec]
    fun_prop
  simp only [rhsSample, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum _ ?_)
  intro i _
  let ti : SampleSpace → ℝ := fun ω => obs (i : ℕ) ω
  have hti : Measurable ti := measurable_obs _
  have hK_i : Measurable (fun ω : SampleSpace =>
      (1 / h) * hk.K ((ti ω - x) / h)) :=
    measurable_const.mul (hk.measurable.comp (((hti.sub_const x).div_const h)))
  have hemp : Measurable (fun ω : SampleSpace => empiricalCDF n (ti ω) ω) := by
    unfold empiricalCDF
    refine measurable_const.mul (Finset.measurable_sum _ ?_)
    intro j _
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (measurable_obs (j : ℕ)) hti
  have hpoly : Measurable (fun ω : SampleSpace =>
      polyVec p ((ti ω - x) / h) k) :=
    hpoly_cont.measurable.comp ((hti.sub_const x).div_const h)
  exact (hK_i.mul hemp).mul hpoly

lemma measurable_rhsSample {p : ℕ} (hk : Kernel) (n : ℕ) (h x : ℝ) :
    Measurable (fun ω : SampleSpace => rhsSample p hk.K n h x ω) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_rhsSample_entry hk n h x k

lemma measurable_matrix_mulVec {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {v : Ω → Fin (p + 1) → ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun ω : Ω => M ω *ᵥ v ω) := by
  rw [measurable_pi_iff]
  intro i
  have hM_entry : ∀ j : Fin (p + 1), Measurable (fun ω : Ω => M ω i j) := by
    intro j
    exact (measurable_pi_iff.mp (measurable_pi_iff.mp hM i)) j
  have hv_entry : ∀ j : Fin (p + 1), Measurable (fun ω : Ω => v ω j) := by
    intro j
    exact (measurable_pi_iff.mp hv) j
  have hsum : Measurable (fun ω : Ω => ∑ j : Fin (p + 1), M ω i j * v ω j) :=
    Finset.measurable_sum _ (fun j _ => (hM_entry j).mul (hv_entry j))
  exact hsum

lemma measurable_gammaHat {p : ℕ} (hk : Kernel) (n : ℕ) (h x : ℝ) :
    Measurable (fun ω : SampleSpace => gammaHat p hk.K n h x ω) := by
  have hG : Measurable (fun ω : SampleSpace => gramSample p hk.K n h x ω) :=
    measurable_gramSample_matrix hk n h x
  have hGinv : Measurable (fun ω : SampleSpace => (gramSample p hk.K n h x ω)⁻¹) :=
    (measurable_matrix_inv p).comp hG
  have hr : Measurable (fun ω : SampleSpace => rhsSample p hk.K n h x ω) :=
    measurable_rhsSample hk n h x
  exact measurable_matrix_mulVec hGinv hr

lemma measurable_densityEstimator {p : ℕ} (hk : Kernel) (n : ℕ) (h x : ℝ) :
    Measurable (fun ω : SampleSpace => densityEstimator p hk.K n h x ω) := by
  have hgam : Measurable (fun ω : SampleSpace => gammaHat p hk.K n h x ω) :=
    measurable_gammaHat hk n h x
  have hgam_entry : ∀ k : Fin (p + 1),
      Measurable (fun ω : SampleSpace => gammaHat p hk.K n h x ω k) := by
    intro k
    exact (measurable_pi_iff.mp hgam) k
  have hdot : Measurable (fun ω : SampleSpace =>
      unitVec p 1 ⬝ᵥ gammaHat p hk.K n h x ω) := by
    have hsum : Measurable (fun ω : SampleSpace =>
        ∑ k : Fin (p + 1), unitVec p 1 k * gammaHat p hk.K n h x ω k) :=
      Finset.measurable_sum _ (fun k _ => measurable_const.mul (hgam_entry k))
    exact hsum
  exact hdot.div_const h

section MatrixNorm
variable {p : ℕ}

noncomputable local instance : NormedRing (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedRing (n := Fin (p + 1)) (α := ℝ)

noncomputable local instance : NormedAlgebra ℝ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedAlgebra (n := Fin (p + 1)) (R := ℝ) (α := ℝ)

lemma matrix_inv_mulVec_sub_eq {N : Type*} [Fintype N] [DecidableEq N]
    (G : Matrix N N ℝ) (hG : IsUnit G) (r b : N → ℝ) :
    G⁻¹ *ᵥ r - b = G⁻¹ *ᵥ (r - G *ᵥ b) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hleft : G⁻¹ *ᵥ (G *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, hleft]

lemma abs_row_mulVec_le_norm_mul_sum {p : ℕ} (hp : 1 ≤ p)
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (v : Fin (p + 1) → ℝ) :
    |unitVec p 1 ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * ∑ k : Fin (p + 1), |v k| := by
  classical
  let i : Fin (p + 1) := ⟨1, by omega⟩
  have hdot : unitVec p 1 ⬝ᵥ (M *ᵥ v) = ∑ k : Fin (p + 1), M i k * v k := by
    rw [unitVec_dotProduct (p := p) (v := 1) (M *ᵥ v) (by omega)]
    simp [Matrix.mulVec, dotProduct, i]
  rw [hdot]
  have hrow_le : (∑ k : Fin (p + 1), |M i k|) ≤ ‖M‖ := by
    have hle : (∑ k : Fin (p + 1), ‖M i k‖₊) ≤
        (Finset.univ : Finset (Fin (p + 1))).sup
          (fun r : Fin (p + 1) => ∑ k : Fin (p + 1), ‖M r k‖₊) :=
      Finset.le_sup (f := fun r : Fin (p + 1) => ∑ k : Fin (p + 1), ‖M r k‖₊)
        (Finset.mem_univ i)
    calc
      (∑ k : Fin (p + 1), |M i k|) = ((∑ k : Fin (p + 1), ‖M i k‖₊ : ℝ≥0) : ℝ) := by
        simp [Real.norm_eq_abs]
      _ ≤ (((Finset.univ : Finset (Fin (p + 1))).sup
          (fun r : Fin (p + 1) => ∑ k : Fin (p + 1), ‖M r k‖₊)) : ℝ≥0) := by
        exact_mod_cast hle
      _ = ‖M‖ := by rw [Matrix.linfty_opNorm_def M]
  calc
    |∑ k : Fin (p + 1), M i k * v k|
        ≤ ∑ k : Fin (p + 1), |M i k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (p + 1), |M i k| * |v k| := by simp_rw [abs_mul]
    _ ≤ ∑ k : Fin (p + 1), |M i k| * (∑ l : Fin (p + 1), |v l|) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun l _ => abs_nonneg (v l)) (Finset.mem_univ k))
          (abs_nonneg _)
    _ = (∑ k : Fin (p + 1), |M i k|) * (∑ l : Fin (p + 1), |v l|) := by
        rw [Finset.sum_mul]
    _ ≤ ‖M‖ * (∑ l : Fin (p + 1), |v l|) :=
        mul_le_mul_of_nonneg_right hrow_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

end MatrixNorm

lemma tendstoInMeasure_zero_mul_of_eventually_L2_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY2 : ∀ᶠ n in atTop, Integrable (fun ω => (Y n ω) ^ 2) μ)
    (hY : ∃ C ≥ 0, ∀ᶠ n in atTop, ∫ ω, (Y n ω) ^ 2 ∂μ ≤ C) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => 0) := by
  rcases hY with ⟨C, hC0, hYbound⟩
  rcases eventually_atTop.mp hY2 with ⟨N1, hN1⟩
  rcases eventually_atTop.mp hYbound with ⟨N2, hN2⟩
  let N0 : ℕ := max N1 N2
  let Y' : ℕ → Ω → ℝ := fun n ω => if n < N0 then 0 else Y n ω
  have hY'2 : ∀ n, Integrable (fun ω => (Y' n ω) ^ 2) μ := by
    intro n
    by_cases hn : n < N0
    · have hzero : (fun ω => (Y' n ω) ^ 2) = fun _ => (0 : ℝ) := by
        funext ω
        simp [Y', hn]
      rw [hzero]
      exact integrable_zero _ _ _
    · have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_of_not_gt hn)
      have heq : (fun ω => (Y' n ω) ^ 2) = fun ω => (Y n ω) ^ 2 := by
        funext ω
        simp [Y', hn]
      rw [heq]
      exact hN1 n hn1
  have hY'bound : ∃ C ≥ 0, ∀ n, ∫ ω, (Y' n ω) ^ 2 ∂μ ≤ C := by
    refine ⟨C, hC0, ?_⟩
    intro n
    by_cases hn : n < N0
    · have hzero : (fun ω => (Y' n ω) ^ 2) = fun _ => (0 : ℝ) := by
        funext ω
        simp [Y', hn]
      rw [hzero, integral_zero]
      exact hC0
    · have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_of_not_gt hn)
      have heq : (fun ω => (Y' n ω) ^ 2) = fun ω => (Y n ω) ^ 2 := by
        funext ω
        simp [Y', hn]
      rw [heq]
      exact hN2 n hn2
  have hprod' : TendstoInMeasure μ (fun n ω => X n ω * Y' n ω) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_mul_of_L2_bounded hX hY'2 hY'bound
  rw [tendstoInMeasure_iff_measureReal_norm] at hprod' ⊢
  intro ε hε
  refine hprod' ε hε |>.congr' ?_
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hsame : Y' n = Y n := by
    funext ω
    simp [Y', Nat.not_lt.mpr hn]
  simp [hsame]

lemma tendstoInMeasure_zero_abs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => |X n ω|) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  simpa [Real.norm_eq_abs, sub_zero, abs_abs] using hX ε hε

lemma tendstoInMeasure_zero_mul_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  let δ : ℝ := Real.sqrt ε
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hε
  have hsum : Tendsto (fun n => μ.real {ω | δ ≤ ‖X n ω - (0 : ℝ)‖} +
      μ.real {ω | δ ≤ ‖Y n ω - (0 : ℝ)‖}) atTop (𝓝 0) := by
    simpa using (hX δ hδpos).add (hY δ hδpos)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hsum
  filter_upwards with n
  have hsubset : {ω | ε ≤ ‖X n ω * Y n ω - 0‖} ⊆
      {ω | δ ≤ ‖X n ω - (0 : ℝ)‖} ∪ {ω | δ ≤ ‖Y n ω - (0 : ℝ)‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
    have hxlt : |X n ω| < δ := hnot.1
    have hylt : |Y n ω| < δ := hnot.2
    have hprod_lt : |X n ω| * |Y n ω| < δ * δ := by
      calc
        |X n ω| * |Y n ω| ≤ |X n ω| * δ :=
          mul_le_mul_of_nonneg_left hylt.le (abs_nonneg _)
        _ < δ * δ := mul_lt_mul_of_pos_right hxlt hδpos
    have hδsq : δ * δ = ε := by
      dsimp [δ]
      simpa [sq] using Real.sq_sqrt hε.le
    have hprod_eq : |X n ω * Y n ω| = |X n ω| * |Y n ω| := abs_mul _ _
    linarith
  calc
    μ.real {ω | ε ≤ ‖X n ω * Y n ω - 0‖}
        ≤ μ.real ({ω | δ ≤ ‖X n ω - (0 : ℝ)‖} ∪
            {ω | δ ≤ ‖Y n ω - (0 : ℝ)‖}) :=
          measureReal_mono hsubset (measure_ne_top μ _)
    _ ≤ μ.real {ω | δ ≤ ‖X n ω - (0 : ℝ)‖} +
          μ.real {ω | δ ≤ ‖Y n ω - (0 : ℝ)‖} :=
          measureReal_union_le _ _

lemma DGP.integral_sq_linInfluenceWeight_densityWeight_le {p : ℕ} (d : DGP p)
    (hk : Kernel) (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Set.Icc d.xL d.xU, ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
        x + h * u ∈ Set.Icc d.xL d.xU) →
      ∫ t, (linInfluenceWeight d hk.K (densityWeight d hk.K x pt c)
          x pt c h t) ^ 2 ∂(densityMeasure d.f) ≤ C * h := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  obtain ⟨C0, hC00, hC0⟩ :=
    d.integral_sq_linInfluenceWeight_base_sub_variance_le hk hp pt c hc0 hc1
  obtain ⟨Mv, hMv0, hMv⟩ := d.exists_varianceScalar_upper hk hp pt c hc0 hc1
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let C' : ℝ := C0 * (mf⁻¹) ^ 2
  have hC'0 : 0 ≤ C' := mul_nonneg hC00 (sq_nonneg _)
  refine ⟨Mv + C', add_nonneg hMv0 hC'0, ?_⟩
  intro x hx h hh hle hxreg
  let w0 := baseDensityWeight hk.K p pt c
  let hb : ℝ → ℝ := fun t => linInfluenceWeight d hk.K w0 x pt c h t
  have hw : densityWeight d hk.K x pt c = (d.f x)⁻¹ • w0 :=
    d.densityWeight_eq_smul_base hk pt c hc0 hc1 hx
  have hg_scale : ∀ t,
      linInfluenceWeight d hk.K (densityWeight d hk.K x pt c) x pt c h t =
        (d.f x)⁻¹ * hb t := by
    intro t
    dsimp [hb]
    rw [hw, d.linInfluenceWeight_smul hk (d.f x)⁻¹ w0 x pt c h t]
  have hI_scale : (∫ t,
        (linInfluenceWeight d hk.K (densityWeight d hk.K x pt c) x pt c h t) ^ 2 ∂μ) =
      ((d.f x)⁻¹) ^ 2 * (∫ t, (hb t) ^ 2 ∂μ) := by
    have hfun : (fun t =>
        (linInfluenceWeight d hk.K (densityWeight d hk.K x pt c) x pt c h t) ^ 2) =
        fun t => ((d.f x)⁻¹) ^ 2 * (hb t) ^ 2 := by
      funext t
      rw [hg_scale t]
      ring
    rw [hfun, integral_const_mul]
  let B0 := w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0)
  have hV_eq : d.varianceScalar hk.K x pt c = d.f x * B0 := by
    dsimp [B0, w0]
    exact d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx
  have hbase0 := hC0 x hx h hh hle hxreg
  have hbase : |(∫ t, (hb t) ^ 2 ∂μ) - h * (d.f x) ^ 3 * B0| ≤ C0 * h ^ 2 := by
    simpa [hb, w0, B0, μ] using hbase0
  have hbase_le : (∫ t, (hb t) ^ 2 ∂μ) ≤ h * (d.f x) ^ 3 * B0 + C0 * h ^ 2 := by
    have := (abs_le.mp hbase).2
    linarith
  have hfne : d.f x ≠ 0 := ne_of_gt (d.hf_pos x hx)
  calc
    (∫ t, (linInfluenceWeight d hk.K (densityWeight d hk.K x pt c)
          x pt c h t) ^ 2 ∂μ)
        = ((d.f x)⁻¹) ^ 2 * (∫ t, (hb t) ^ 2 ∂μ) := hI_scale
    _ ≤ ((d.f x)⁻¹) ^ 2 * (h * (d.f x) ^ 3 * B0 + C0 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hbase_le (sq_nonneg _)
    _ ≤ h * (d.f x * B0) + C' * h ^ 2 := by
        have hfinv_nonneg : 0 ≤ (d.f x)⁻¹ :=
          inv_nonneg.mpr (d.hf_nonneg x)
        have hfinv_le : (d.f x)⁻¹ ≤ mf⁻¹ := inv_anti₀ hmfpos (hmf x hx)
        have hfinv_sq_le : ((d.f x)⁻¹) ^ 2 ≤ (mf⁻¹) ^ 2 :=
          pow_le_pow_left₀ hfinv_nonneg hfinv_le 2
        have hconst_le : C0 * ((d.f x)⁻¹) ^ 2 * h ^ 2 ≤ C' * h ^ 2 := by
          dsimp [C']
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfinv_sq_le hC00) (sq_nonneg h)
        calc
          ((d.f x)⁻¹) ^ 2 * (h * (d.f x) ^ 3 * B0 + C0 * h ^ 2)
              = h * (d.f x * B0) + C0 * ((d.f x)⁻¹) ^ 2 * h ^ 2 := by
                field_simp [hfne]
          _ ≤ h * (d.f x * B0) + C' * h ^ 2 := add_le_add_right hconst_le _
    _ ≤ h * Mv + h * C' := by
        have hVle : d.f x * B0 ≤ Mv := by
          linarith [hMv x hx, hV_eq]
        have hh2_le_h : h ^ 2 ≤ h := by nlinarith [hh, hle]
        have h1 : h * (d.f x * B0) ≤ h * Mv :=
          mul_le_mul_of_nonneg_left hVle hh.le
        have h2 : C' * h ^ 2 ≤ C' * h :=
          mul_le_mul_of_nonneg_left hh2_le_h hC'0
        linarith
    _ = (Mv + C') * h := by ring

lemma DGP.weighted_linVec_L2_bound {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {mv : ℝ} (hmv0 : 0 < mv)
    (hmv : ∀ x ∈ Set.Icc d.xL d.xU,
      mv ≤ d.varianceScalar hk.K x pt c) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 0 < n → ∀ x ∈ Set.Icc d.xL d.xU,
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
        x + h * u ∈ Set.Icc d.xL d.xU) →
      let w := densityWeight d hk.K x pt c
      let Y : SampleSpace → ℝ := fun ω =>
        (Real.sqrt ((n : ℝ) / h) / Real.sqrt (d.varianceScalar hk.K x pt c)) *
          (w ⬝ᵥ linVec d hk.K x pt c n h ω)
      Integrable (fun ω => (Y ω) ^ 2) (sampleMeasure (densityMeasure d.f)) ∧
      ∫ ω, (Y ω) ^ 2 ∂(sampleMeasure (densityMeasure d.f)) ≤ C := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨Cw, hCw0, hCw⟩ :=
    d.integral_sq_linInfluenceWeight_densityWeight_le hk hp pt c hc0 hc1
  obtain ⟨B, hB0, hB⟩ := d.abs_linInfluenceWeight_densityWeight_le hk hp pt c hc0 hc1
  let C := Cw / mv
  have hC0 : 0 ≤ C := div_nonneg hCw0 hmv0.le
  refine ⟨C, hC0, ?_⟩
  intro n hn x hx h hh hle hxreg
  dsimp only
  let w := densityWeight d hk.K x pt c
  let g : ℝ → ℝ := fun t => linInfluenceWeight d hk.K w x pt c h t
  let V := d.varianceScalar hk.K x pt c
  let scale : ℝ := Real.sqrt ((n : ℝ) / h) / Real.sqrt V
  let Y : SampleSpace → ℝ := fun ω => scale * (w ⬝ᵥ linVec d hk.K x pt c n h ω)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hVpos : 0 < V := lt_of_lt_of_le hmv0 (hmv x hx)
  have hVge : mv ≤ V := hmv x hx
  have hg_meas : Measurable g := d.linInfluenceWeight_measurable hk x pt c hc0 hc1 h w
  have hg_bound : ∀ t, |g t| ≤ B := fun t => hB x h t
  have hg_Lp : MemLp g 2 μ :=
    CLT.integrable_comp_of_measurable_bound hg_meas hg_bound
  have hmean : ∫ t, g t ∂μ = 0 := by
    calc
      ∫ t, g t ∂μ
          = ∫ t, linInfluenceComb d hk.K x pt c h w t ∂μ := by
            apply integral_congr_ae
            filter_upwards with t
            dsimp [g]
            exact (d.linInfluenceComb_eq_weight hk x pt c hc0 hc1 h w t).symm
      _ = 0 := d.linInfluenceComb_mean_zero hk pt c hc0 hc1 x h w
  have hdot_eq : (fun ω => w ⬝ᵥ linVec d hk.K x pt c n h ω) =
      sampleMean n g := by
    funext ω
    exact (d.sampleMean_linInfluenceWeight_eq_dotProduct hk pt c hc0 hc1
      n x h w ω).symm
  have hsample_meas : Measurable (sampleMean n g) := by
    unfold sampleMean
    exact measurable_const.mul (Finset.measurable_sum _
      (fun i _ => hg_meas.comp (measurable_obs (i : ℕ))))
  have hsample_Lp : MemLp (sampleMean n g) 2 (sampleMeasure μ) := by
    have hsum_Lp : ∀ i : Fin n,
        MemLp (fun ω => g (obs (i : ℕ) ω)) 2 (sampleMeasure μ) :=
      fun i => hg_Lp.comp_measurePreserving (obs_measurePreserving μ (i : ℕ))
    have hsum : MemLp (fun ω => ∑ i : Fin n, g (obs (i : ℕ) ω)) 2 (sampleMeasure μ) := by
      simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
        (fun i _ => hsum_Lp i)
    exact hsum.const_mul (n : ℝ)⁻¹
  have hY_eq : Y = fun ω => scale * sampleMean n g ω := by
    funext ω
    dsimp [Y]
    rw [congrFun hdot_eq ω]
  have hY_Lp : MemLp Y 2 (sampleMeasure μ) := by
    rw [hY_eq]
    exact hsample_Lp.const_mul scale
  have hY2_int : Integrable (fun ω => (Y ω) ^ 2) (sampleMeasure μ) :=
    (memLp_two_iff_integrable_sq hY_Lp.1).mp hY_Lp
  have hsq_sample : ∫ ω, (sampleMean n g ω) ^ 2 ∂(sampleMeasure μ) =
      variance g μ / (n : ℝ) := by
    have hsq := integral_sq_sampleMean_sub_const μ hg_meas hg_Lp (Nat.ne_of_gt hn) 0
    simpa [hmean] using hsq
  have hsq_Y : ∫ ω, (Y ω) ^ 2 ∂(sampleMeasure μ) =
      scale ^ 2 * (variance g μ / (n : ℝ)) := by
    have hfun : (fun ω => (Y ω) ^ 2) =
        fun ω => scale ^ 2 * (sampleMean n g ω) ^ 2 := by
      funext ω
      rw [hY_eq]
      ring
    rw [hfun, integral_const_mul, hsq_sample]
  have hscale_sq : scale ^ 2 = ((n : ℝ) / h) / V := by
    dsimp [scale]
    rw [div_pow]
    have hsq1 : (Real.sqrt ((n : ℝ) / h)) ^ 2 = (n : ℝ) / h :=
      Real.sq_sqrt (div_nonneg hnpos.le hh.le)
    have hsq2 : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hVpos.le
    rw [hsq1, hsq2]
  have hvar_le : variance g μ ≤ ∫ t, (g t) ^ 2 ∂μ :=
    variance_le_integral_sq hg_Lp
  have hsharp : ∫ t, (g t) ^ 2 ∂μ ≤ Cw * h := by
    simpa [g, w, μ] using hCw x hx h hh hle hxreg
  have hratio_nonneg : 0 ≤ ((n : ℝ) / h) / V := by positivity
  have hratio_le : ((n : ℝ) / h) / V ≤ ((n : ℝ) / h) / mv :=
    div_le_div_of_nonneg_left (div_nonneg hnpos.le hh.le) hmv0 hVge
  refine ⟨hY2_int, ?_⟩
  rw [hsq_Y, hscale_sq]
  have hnRpos : (0 : ℝ) < n := hnpos
  calc
    ((n : ℝ) / h) / V * (variance g μ / (n : ℝ))
        ≤ ((n : ℝ) / h) / V * ((∫ t, (g t) ^ 2 ∂μ) / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hvar_le hnRpos.le
    _ ≤ ((n : ℝ) / h) / V * ((Cw * h) / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hsharp hnRpos.le
    _ = Cw / V := by
          field_simp [hh.ne', hnpos.ne']
    _ ≤ Cw / mv :=
          div_le_div_of_nonneg_left hCw0 hmv0 hVge
    _ = C := rfl

lemma DGP.exists_linVec_sq_integral_bound {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ), 0 < n → ∀ (x h : ℝ) (k : Fin (p + 1)),
      ∫ ω, (linVec d hk.K x pt c n h ω k) ^ 2
          ∂(sampleMeasure (densityMeasure d.f)) ≤ C / (n : ℝ) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨Clin, hClin0, hClin⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  refine ⟨Clin ^ 2, sq_nonneg Clin, ?_⟩
  intro n hn x h k
  let g : ℝ → ℝ := fun t => linInfluence d hk.K x pt c h k t
  have hg_meas : Measurable g := d.linInfluence_measurable_coord hk x pt c h k
  have hg_bound : ∀ t, |g t| ≤ Clin := fun t => hClin x h k t
  have hg_Lp : MemLp g 2 μ := CLT.integrable_comp_of_measurable_bound hg_meas hg_bound
  have hmean : ∫ t, g t ∂μ = 0 := d.linInfluence_mean_zero hk pt c hc0 hc1 x h k
  have hlin_eq : (fun ω => linVec d hk.K x pt c n h ω k) = sampleMean n g := by
    funext ω
    simp [linVec, sampleMean, g]
  have hsq_eq : (fun ω => (linVec d hk.K x pt c n h ω k) ^ 2) =
      fun ω => (sampleMean n g ω) ^ 2 := by
    funext ω
    rw [congrFun hlin_eq ω]
  rw [hsq_eq]
  have hsq := integral_sq_sampleMean_sub_const μ hg_meas hg_Lp (Nat.ne_of_gt hn) 0
  have hsq' : ∫ ω, (sampleMean n g ω) ^ 2 ∂(sampleMeasure μ) =
      variance g μ / (n : ℝ) + (∫ t, g t ∂μ) ^ 2 := by
    simpa using hsq
  rw [hsq', hmean]
  simp
  have hvar_le : variance g μ ≤ Clin ^ 2 := by
    have h := (variance_le_integral_sq hg_Lp).trans (by
      have hconst : Integrable (fun _ : ℝ => Clin ^ 2) μ := integrable_const _
      have hmono : ∫ t, (g t) ^ 2 ∂μ ≤ ∫ _ : ℝ, Clin ^ 2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hconst
        exact Eventually.of_forall fun t => by
          change (g t) ^ 2 ≤ Clin ^ 2
          rw [← sq_abs (g t)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound t) 2
      simpa using hmono)
    exact h
  have hnRpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    variance g μ / (n : ℝ) ≤ Clin ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right hvar_le hnRpos.le

end

end LocalPolyDensity
