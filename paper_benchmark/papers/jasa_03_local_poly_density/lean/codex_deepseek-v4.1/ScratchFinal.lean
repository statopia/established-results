import Theorem1

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

local instance scratchMatrixMeasurableSpace (N : ℕ) :
    MeasurableSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin N → Fin N → ℝ))

local instance scratchMatrixOpensMeasurableSpace (N : ℕ) :
    OpensMeasurableSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (OpensMeasurableSpace (Fin N → Fin N → ℝ))

local instance scratchMatrixBorelSpace (N : ℕ) :
    BorelSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (BorelSpace (Fin N → Fin N → ℝ))

local instance scratchMatrixMeasurableSMul₂ (N : ℕ) :
    MeasurableSMul₂ ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (MeasurableSMul₂ ℝ (Fin N → Fin N → ℝ))

noncomputable local instance matrixNormedRing (p : ℕ) :
    NormedRing (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedRing (n := Fin (p + 1)) (α := ℝ)

noncomputable local instance matrixNormedAlgebra (p : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedAlgebra (n := Fin (p + 1)) (R := ℝ) (α := ℝ)

lemma dotProduct_mulVec_transpose {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (u v : Fin (p + 1) → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_transpose]

lemma gammaHat_eq_beta_add_inv_residual {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℝ) (pt : PointType) (c : ℝ) {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : h ≠ 0)
    (ω : SampleSpace) (hG : IsUnit (gramSample p K n h x ω)) :
    gammaHat p K n h x ω =
      betaVec d x h + (gramSample p K n h x ω)⁻¹ *ᵥ
        (bsVec d K x n h ω + (1 - (n : ℝ)⁻¹) • linVec d K x pt c n h ω +
          liVec d K x n h ω + uStatResidual d K x pt c n h ω) := by
  let G := gramSample p K n h x ω
  let beta := betaVec d x h
  let R := bsVec d K x n h ω + (1 - (n : ℝ)⁻¹) • linVec d K x pt c n h ω +
    liVec d K x n h ω + uStatResidual d K x pt c n h ω
  have hdecomp : rhsSample p K n h x ω = R + G *ᵥ beta := by
    have h := rhs_decomp (d := d) (K := K) (x := x) (pt := pt) (c := c) hn h hh ω
    simpa [G, beta, R] using (sub_eq_iff_eq_add.mp h)
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  calc
    gammaHat p K n h x ω = G⁻¹ *ᵥ rhsSample p K n h x ω := rfl
    _ = G⁻¹ *ᵥ (R + G *ᵥ beta) := by rw [hdecomp]
    _ = G⁻¹ *ᵥ R + G⁻¹ *ᵥ (G *ᵥ beta) := by rw [Matrix.mulVec_add]
    _ = G⁻¹ *ᵥ R + (G⁻¹ * G) *ᵥ beta := by rw [Matrix.mulVec_mulVec]
    _ = G⁻¹ *ᵥ R + beta := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.one_mulVec]
    _ = beta + G⁻¹ *ᵥ R := add_comm _ _

lemma abs_dotProduct_le_l1_mul_l1 {p : ℕ} (u v : Fin (p + 1) → ℝ) :
    |u ⬝ᵥ v| ≤ (∑ i : Fin (p + 1), |u i|) * (∑ j : Fin (p + 1), |v j|) := by
  calc
    |u ⬝ᵥ v| = |∑ i : Fin (p + 1), u i * v i| := rfl
    _ ≤ ∑ i : Fin (p + 1), |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (p + 1), |u i| * |v i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin (p + 1), |u i| * (∑ j : Fin (p + 1), |v j|) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
          (abs_nonneg _)
    _ = (∑ i : Fin (p + 1), |u i|) * (∑ j : Fin (p + 1), |v j|) := by
        rw [← Finset.sum_mul]

lemma row_sum_le_norm {p : ℕ} (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (i : Fin (p + 1)) :
    ∑ j : Fin (p + 1), |M i j| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ j : Fin (p + 1), ‖M i j‖₊) ≤
      (Finset.univ : Finset (Fin (p + 1))).sup
        (fun i : Fin (p + 1) => ∑ j : Fin (p + 1), ‖M i j‖₊) :=
    Finset.le_sup (f := fun i : Fin (p + 1) => ∑ j : Fin (p + 1), ‖M i j‖₊)
      (Finset.mem_univ i)
  have hleR : ((∑ j : Fin (p + 1), ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
      (((Finset.univ : Finset (Fin (p + 1))).sup
        (fun i : Fin (p + 1) => ∑ j : Fin (p + 1), ‖M i j‖₊) : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using hleR

lemma abs_mulVec_apply_le_norm_mul_l1 {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (v : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    |(M *ᵥ v) i| ≤ ‖M‖ * (∑ j : Fin (p + 1), |v j|) := by
  calc
    |(M *ᵥ v) i| = |∑ j : Fin (p + 1), M i j * v j| := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin (p + 1), |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (p + 1), |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin (p + 1), ‖M‖ * |v j| := by
      apply Finset.sum_le_sum
      intro j _
      have hM : |M i j| ≤ ‖M‖ := by
        have hrow := Finset.single_le_sum (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)
        exact hrow.trans (row_sum_le_norm M i)
      exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    _ = ‖M‖ * (∑ j : Fin (p + 1), |v j|) := by rw [← Finset.mul_sum]

lemma transpose_mulVec_unitVec_l1_le {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hp1 : 1 < p + 1) :
    ∑ i : Fin (p + 1), |(Mᵀ *ᵥ unitVec p 1) i| ≤ ‖M‖ := by
  let i1 : Fin (p + 1) := ⟨1, hp1⟩
  have hcoord : ∀ i : Fin (p + 1), (Mᵀ *ᵥ unitVec p 1) i = M i1 i := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, unitVec]
    rw [Finset.sum_eq_single i1]
    · simp [i1]
    · intro b _ hb
      have hb1 : (b : ℕ) ≠ 1 := fun h => hb (Fin.ext h)
      simp [hb1]
    · intro hnot
      exact (hnot (Finset.mem_univ i1)).elim
  calc
    ∑ i : Fin (p + 1), |(Mᵀ *ᵥ unitVec p 1) i| = ∑ i : Fin (p + 1), |M i1 i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord i]
    _ ≤ ‖M‖ := row_sum_le_norm M i1

lemma tendstoInMeasure_zero_of_abs_integral_tendsto_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω => |X n ω|) μ)
    (hlim : Tendsto (fun n => ∫ ω, |X n ω| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hbound : ∀ᶠ n in atTop,
      μ.real {ω | ε ≤ ‖X n ω - (0 : ℝ)‖} ≤ (∫ ω, |X n ω| ∂μ) / ε := by
    filter_upwards [hint] with n hInt
    have hnn : 0 ≤ᵐ[μ] fun ω => |X n ω| := ae_of_all _ fun _ => abs_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hnn hInt ε
    have hset : {ω | ε ≤ ‖X n ω - (0 : ℝ)‖} = {ω | ε ≤ |X n ω|} := by
      ext ω
      simp [Real.norm_eq_abs, sub_zero]
    rw [hset]
    rw [le_div_iff₀ hε]
    simpa [mul_comm] using hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_nonneg) hbound
  simpa [div_eq_mul_inv] using hlim.mul_const ε⁻¹

lemma tendstoInMeasure_zero_norm {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → E} (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ‖X n ω‖) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hX ε hε

lemma integrable_abs_mul_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    Integrable (fun ω => |f ω * g ω|) μ := by
  have hbound_int : Integrable
      (fun ω => (f ω) ^ 2 / 2 + (g ω) ^ 2 / 2) μ :=
    (hf2.div_const 2).add (hg2.div_const 2)
  refine Integrable.mono' hbound_int
    (continuous_abs.comp_aestronglyMeasurable (hf_meas.mul hg_meas)) ?_
  filter_upwards with ω
  have htri : ‖|f ω * g ω|‖ = |f ω| * |g ω| := by
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
  rw [htri]
  have hgeom : 2 * (|f ω| * |g ω|) ≤ |f ω| ^ 2 + |g ω| ^ 2 := by
    nlinarith [sq_nonneg (|f ω| - |g ω|)]
  rw [sq_abs, sq_abs] at hgeom
  linarith

lemma integral_abs_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq hf_meas).mpr hf2
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq hg_meas).mpr hg2
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hpq hf_mem hg_mem
  have hf_eq : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) = ∫ ω, (f ω) ^ 2 ∂μ := by
    congr 1
    funext ω
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hg_eq : (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂μ) = ∫ ω, (g ω) ^ 2 ∂μ := by
    congr 1
    funext ω
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hleft : (fun ω => ‖f ω‖ * ‖g ω‖) = fun ω => |f ω * g ω| := by
    funext ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  rw [hleft, hf_eq, hg_eq] at hCS
  simpa [Real.sqrt_eq_rpow, one_div] using hCS

lemma tendstoInMeasure_zero_scale_L2_mul_L2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℕ → Ω → ℝ} {h : ℕ → ℝ} {C1 C2 D : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (_hD : 0 ≤ D)
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ)
    (hg_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) μ)
    (hf2 : ∀ᶠ n in atTop, Integrable (fun ω => (f n ω) ^ 2) μ)
    (hg2 : ∀ᶠ n in atTop, Integrable (fun ω => (g n ω) ^ 2) μ)
    (hF : ∀ᶠ n in atTop,
      ∫ ω, (f n ω) ^ 2 ∂μ ≤ C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2)
    (hG : ∀ᶠ n in atTop, ∫ ω, (g n ω) ^ 2 ∂μ ≤ D / (n : ℝ))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) * f n ω * g n ω)
      atTop (fun _ => 0) := by
  let Y : ℕ → Ω → ℝ := fun (n : ℕ) ω =>
    Real.sqrt ((n : ℝ) / (h n)) * f n ω * g n ω
  have hgood : ∀ᶠ (n : ℕ) in atTop,
      (0 : ℝ) < (n : ℝ) ∧ 0 < h n ∧
      AEStronglyMeasurable (f n) μ ∧ AEStronglyMeasurable (g n) μ ∧
      Integrable (fun ω => (f n ω) ^ 2) μ ∧
      Integrable (fun ω => (g n ω) ^ 2) μ ∧
      ∫ ω, (f n ω) ^ 2 ∂μ ≤ C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2 ∧
      ∫ ω, (g n ω) ^ 2 ∂μ ≤ D / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos, hf_meas, hg_meas, hf2, hg2, hF, hG]
      with n hn hhn hfm hgm hfI hgI hFn hGn
    exact ⟨Nat.cast_pos.mpr hn, hhn, hfm, hgm, hfI, hgI, hFn, hGn⟩
  have hint : ∀ᶠ (n : ℕ) in atTop, Integrable (fun ω => |Y n ω|) μ := by
    filter_upwards [hgood] with n hn
    rcases hn with ⟨hnpos, hhn, hfm, hgm, hfI, hgI, _, _⟩
    have hfg : Integrable (fun ω => |f n ω * g n ω|) μ :=
      integrable_abs_mul_of_sq_integrable hfm hgm hfI hgI
    have hscale_nonneg : 0 ≤ Real.sqrt ((n : ℝ) / h n) := Real.sqrt_nonneg _
    have h := hfg.const_mul (Real.sqrt ((n : ℝ) / h n))
    refine h.congr ?_
    filter_upwards with ω
    simp only [Y, abs_mul, abs_of_nonneg hscale_nonneg]
    ring
  have hint_le : ∀ᶠ (n : ℕ) in atTop,
      ∫ ω, |Y n ω| ∂μ ≤
        Real.sqrt ((C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n) := by
    filter_upwards [hgood] with n hn
    rcases hn with ⟨hnpos, hhn, hfm, hgm, hfI, hgI, hFn, hGn⟩
    let scale : ℝ := Real.sqrt ((n : ℝ) / h n)
    let F : ℝ := ∫ ω, (f n ω) ^ 2 ∂μ
    let G : ℝ := ∫ ω, (g n ω) ^ 2 ∂μ
    have hscale_nonneg : 0 ≤ scale := Real.sqrt_nonneg _
    have hF0 : 0 ≤ F := integral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
    have hG0 : 0 ≤ G := integral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
    have hYeq : (fun ω => |Y n ω|) =
        fun ω => scale * |f n ω * g n ω| := by
      funext ω
      simp only [Y, scale, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [hYeq, integral_const_mul]
    have hCS := integral_abs_mul_le_sqrt_sq hfm hgm hfI hgI
    have hstep : scale * ∫ ω, |f n ω * g n ω| ∂μ ≤ scale * (Real.sqrt F * Real.sqrt G) :=
      mul_le_mul_of_nonneg_left hCS hscale_nonneg
    have hscale_sq : scale ^ 2 = (n : ℝ) / h n := by
      dsimp [scale]
      exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hhn.le)
    have hprod_eq : scale * Real.sqrt F * Real.sqrt G =
        Real.sqrt (scale ^ 2 * F * G) := by
      have hF0' : 0 ≤ scale ^ 2 * F := mul_nonneg (sq_nonneg scale) hF0
      calc
        scale * Real.sqrt F * Real.sqrt G = Real.sqrt (scale ^ 2) * Real.sqrt F * Real.sqrt G := by
          rw [Real.sqrt_sq hscale_nonneg]
        _ = Real.sqrt (scale ^ 2 * F) * Real.sqrt G := by
          rw [Real.sqrt_mul (sq_nonneg scale) F]
        _ = Real.sqrt (scale ^ 2 * F * G) := by
          rw [Real.sqrt_mul hF0' G]
    have hFG_le : scale ^ 2 * F * G ≤
        ((n : ℝ) / h n) * (C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2) * (D / (n : ℝ)) := by
      rw [hscale_sq]
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfrac_nonneg : 0 ≤ (n : ℝ) / h n := div_nonneg hn_nonneg hhn.le
      have hG_le : G ≤ D / (n : ℝ) := by simpa [G] using hGn
      have hF_le : F ≤ C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2 := by simpa [F] using hFn
      have hB0 : 0 ≤ C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2 :=
        add_nonneg (div_nonneg hC1 (mul_nonneg hn_nonneg hhn.le))
          (mul_nonneg hC2 (sq_nonneg _))
      have h1 : (n : ℝ) / h n * F ≤
          (n : ℝ) / h n * (C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2) :=
        mul_le_mul_of_nonneg_left hF_le hfrac_nonneg
      have h2 : (n : ℝ) / h n * F * G ≤
          (n : ℝ) / h n * (C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2) * G :=
        mul_le_mul_of_nonneg_right h1 hG0
      exact le_trans h2 (mul_le_mul_of_nonneg_left hG_le (mul_nonneg hfrac_nonneg hB0))
    have hE_eq : ((n : ℝ) / h n) * (C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2) * (D / (n : ℝ)) =
        (C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n := by
      have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
      have hh_ne : h n ≠ 0 := hhn.ne'
      field_simp [hn_ne, hh_ne]
    have hFG_le' : scale ^ 2 * F * G ≤
        (C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n := by
      rw [← hE_eq]
      exact hFG_le
    have hsqrt_le : Real.sqrt (scale ^ 2 * F * G) ≤
        Real.sqrt ((C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n) :=
      Real.sqrt_le_sqrt hFG_le'
    calc
      scale * ∫ ω, |f n ω * g n ω| ∂μ
          ≤ scale * (Real.sqrt F * Real.sqrt G) := hstep
      _ = Real.sqrt (scale ^ 2 * F * G) := by rw [← mul_assoc]; exact hprod_eq
      _ ≤ Real.sqrt ((C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n) := hsqrt_le
  have hE_tend : Tendsto (fun n : ℕ =>
      (C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) * (h n) ^ 2)⁻¹) atTop (𝓝 0) :=
      hnh2.inv_tendsto_atTop
    simpa using (hinv.const_mul (C1 * D)).add (hh_zero.const_mul (C2 * D))
  have hsqrt_tend : Tendsto (fun n : ℕ =>
      Real.sqrt ((C1 * D) * ((n : ℝ) * (h n) ^ 2)⁻¹ + (C2 * D) * h n)) atTop (𝓝 0) := by
    have hcont : Continuous Real.sqrt := Real.continuous_sqrt
    simpa using (hcont.tendsto 0).comp hE_tend
  have hint_lim : Tendsto (fun n => ∫ ω, |Y n ω| ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
    · exact Eventually.of_forall fun n => integral_nonneg_of_ae
        (ae_of_all _ fun _ => abs_nonneg _)
    · exact hint_le
  simpa [Y] using tendstoInMeasure_zero_of_abs_integral_tendsto_zero hint hint_lim

lemma densityEst_good_decomp {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hhn : 0 < h n)
    (hx : x n ∈ Set.Icc d.xL d.xU) (ω : SampleSpace)
    (hG : IsUnit (gramSample p hk.K n (h n) (x n) ω)) :
    let e := unitVec p 1
    let A := d.Amat hk.K (x n) pt c
    let G := gramSample p hk.K n (h n) (x n) ω
    let w := densityWeight d hk.K (x n) pt c
    let a := d.avec hk.K (x n) pt c
    let b := (h n) ^ (p + 1) • (A⁻¹ *ᵥ a)
    let U := bsVec d hk.K (x n) n (h n) ω -
        (h n) ^ (p + 1) • a -
        (n : ℝ)⁻¹ • linVec d hk.K (x n) pt c n (h n) ω +
        liVec d hk.K (x n) n (h n) ω +
        uStatResidual d hk.K (x n) pt c n (h n) ω -
        (G - A) *ᵥ b
    let V := bsVec d hk.K (x n) n (h n) ω +
        (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
        liVec d hk.K (x n) n (h n) ω +
        uStatResidual d hk.K (x n) pt c n (h n) ω -
        G *ᵥ b
    h n * (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
        (h n) ^ p * d.biasScalar hk.K (x n) pt c) -
        w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω =
      w ⬝ᵥ U + ((G⁻¹ - A⁻¹)ᵀ *ᵥ e) ⬝ᵥ V := by
  intro e A G w a b U V
  have hp1 : 1 < p + 1 := by omega
  have hw_def : w = A⁻¹ *ᵥ e := rfl
  have hbetadot : e ⬝ᵥ betaVec d (x n) (h n) = h n * d.f (x n) := by
    calc
      e ⬝ᵥ betaVec d (x n) (h n)
          = betaVec d (x n) (h n) ⟨1, hp1⟩ := unitVec_dotProduct _ hp1
      _ = h n * d.f (x n) := by
          simp [betaVec, d.derivAt_one hx]
  have hAunit : IsUnit A := d.Amat_isUnit hk (x n) pt c hc0 hc1 hx
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hR : bsVec d hk.K (x n) n (h n) ω +
        (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
        liVec d hk.K (x n) n (h n) ω +
        uStatResidual d hk.K (x n) pt c n (h n) ω =
      V + (G - A) *ᵥ b + A *ᵥ b := by
    have hAb : A *ᵥ b = (h n) ^ (p + 1) • a := by
      dsimp [b]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mulVec]
    calc
      bsVec d hk.K (x n) n (h n) ω +
          (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
          liVec d hk.K (x n) n (h n) ω +
          uStatResidual d hk.K (x n) pt c n (h n) ω
          = (bsVec d hk.K (x n) n (h n) ω +
              (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
              liVec d hk.K (x n) n (h n) ω +
              uStatResidual d hk.K (x n) pt c n (h n) ω -
              G *ᵥ b) + (G - A) *ᵥ b + A *ᵥ b := by
                rw [Matrix.sub_mulVec]
                abel
      _ = V + (G - A) *ᵥ b + A *ᵥ b := by rfl
  have hgamma : gammaHat p hk.K n (h n) (x n) ω =
      betaVec d (x n) (h n) + G⁻¹ *ᵥ
        (bsVec d hk.K (x n) n (h n) ω +
          (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
          liVec d hk.K (x n) n (h n) ω +
          uStatResidual d hk.K (x n) pt c n (h n) ω) := by
    exact gammaHat_eq_beta_add_inv_residual d hk.K (x n) pt c hn hhn.ne' ω hG
  have hgammaV : gammaHat p hk.K n (h n) (x n) ω -
      betaVec d (x n) (h n) - b = G⁻¹ *ᵥ V := by
    rw [hgamma]
    have hGV : G⁻¹ *ᵥ (G *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mulVec]
    have hRsub : bsVec d hk.K (x n) n (h n) ω +
          (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
          liVec d hk.K (x n) n (h n) ω +
          uStatResidual d hk.K (x n) pt c n (h n) ω =
        V + G *ᵥ b := by
      rw [hR]
      have hGb : G *ᵥ b = A *ᵥ b + (G - A) *ᵥ b := by
        rw [← Matrix.add_mulVec]
        congr 1
        abel
      rw [hGb]
      abel
    rw [hRsub]
    change betaVec d (x n) (h n) + G⁻¹ *ᵥ (V + G *ᵥ b) -
        betaVec d (x n) (h n) - b = G⁻¹ *ᵥ V
    rw [Matrix.mulVec_add]
    have hGV' : G⁻¹ *ᵥ (G *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mulVec]
    rw [hGV']
    abel
  have hdens : h n * densityEstimator p hk.K n (h n) (x n) ω =
      e ⬝ᵥ gammaHat p hk.K n (h n) (x n) ω := by
    dsimp [densityEstimator]
    change h n * ((e ⬝ᵥ gammaHat p hk.K n (h n) (x n) ω) / h n) =
      e ⬝ᵥ gammaHat p hk.K n (h n) (x n) ω
    field_simp [hhn.ne']
  have hb_smul : e ⬝ᵥ b = (h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c := by
    dsimp [b]
    rw [dotProduct_smul, smul_eq_mul]
    rfl
  have hLHS : h n * (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
      (h n) ^ p * d.biasScalar hk.K (x n) pt c) =
      e ⬝ᵥ (gammaHat p hk.K n (h n) (x n) ω - betaVec d (x n) (h n) - b) := by
    have hpow : h n * ((h n) ^ p * d.biasScalar hk.K (x n) pt c) =
        (h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c := by
      rw [← mul_assoc, ← pow_succ']
    calc
      h n * (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
          (h n) ^ p * d.biasScalar hk.K (x n) pt c)
          = h n * densityEstimator p hk.K n (h n) (x n) ω - h n * d.f (x n) -
              h n * ((h n) ^ p * d.biasScalar hk.K (x n) pt c) := by ring
      _ = e ⬝ᵥ gammaHat p hk.K n (h n) (x n) ω - h n * d.f (x n) -
              (h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c := by rw [hdens, hpow]
      _ = e ⬝ᵥ gammaHat p hk.K n (h n) (x n) ω -
              e ⬝ᵥ betaVec d (x n) (h n) - e ⬝ᵥ b := by rw [← hbetadot, ← hb_smul]
      _ = e ⬝ᵥ (gammaHat p hk.K n (h n) (x n) ω - betaVec d (x n) (h n) - b) := by
          rw [dotProduct_sub, dotProduct_sub]
  have hinv_dot : e ⬝ᵥ (G⁻¹ *ᵥ V) = ((G⁻¹)ᵀ *ᵥ e) ⬝ᵥ V :=
    dotProduct_mulVec_transpose G⁻¹ e V
  have hrow : (G⁻¹)ᵀ *ᵥ e = w + ((G⁻¹ - A⁻¹)ᵀ *ᵥ e) := by
    rw [Matrix.transpose_sub, Matrix.sub_mulVec]
    have hAinvT : (A⁻¹)ᵀ = A⁻¹ := d.amatInv_transpose hk.K (x n) pt c
    rw [hAinvT]
    rw [← hw_def]
    abel
  have hwV : w ⬝ᵥ V = w ⬝ᵥ U + w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by
    have hAb : A *ᵥ b = (h n) ^ (p + 1) • a := by
      dsimp [b]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mulVec]
    have hGb : G *ᵥ b = A *ᵥ b + (G - A) *ᵥ b := by
      rw [← Matrix.add_mulVec]
      congr 1
      abel
    have hw_Ab : w ⬝ᵥ (A *ᵥ b) =
        (h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c := by
      rw [hAb, dotProduct_smul, smul_eq_mul,
        d.biasScalar_eq_weight_dot_avec hk.K (x n) pt c]
    have hw_bs : w ⬝ᵥ ((h n) ^ (p + 1) • a) =
        (h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c := by
      rw [dotProduct_smul, smul_eq_mul,
        d.biasScalar_eq_weight_dot_avec hk.K (x n) pt c]
    have hv :
        w ⬝ᵥ V = w ⬝ᵥ bsVec d hk.K (x n) n (h n) ω +
          (1 - (n : ℝ)⁻¹) * (w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω) +
          w ⬝ᵥ liVec d hk.K (x n) n (h n) ω +
          w ⬝ᵥ uStatResidual d hk.K (x n) pt c n (h n) ω -
          ((h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c) -
          w ⬝ᵥ ((G - A) *ᵥ b) := by
      dsimp [V]
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hGb, hw_Ab]
      ring
    have hu :
        w ⬝ᵥ U = w ⬝ᵥ bsVec d hk.K (x n) n (h n) ω -
          ((h n) ^ (p + 1) * d.biasScalar hk.K (x n) pt c) -
          (n : ℝ)⁻¹ * (w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω) +
          w ⬝ᵥ liVec d hk.K (x n) n (h n) ω +
          w ⬝ᵥ uStatResidual d hk.K (x n) pt c n (h n) ω -
          w ⬝ᵥ ((G - A) *ᵥ b) := by
      dsimp [U]
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hw_bs]
    rw [hv, hu]
    ring
  calc
    h n * (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
        (h n) ^ p * d.biasScalar hk.K (x n) pt c) -
        w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω
        = e ⬝ᵥ (gammaHat p hk.K n (h n) (x n) ω - betaVec d (x n) (h n) - b) -
            w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by rw [hLHS]
    _ = e ⬝ᵥ (G⁻¹ *ᵥ V) - w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by rw [hgammaV]
    _ = ((G⁻¹)ᵀ *ᵥ e) ⬝ᵥ V - w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by rw [hinv_dot]
    _ = (w + ((G⁻¹ - A⁻¹)ᵀ *ᵥ e)) ⬝ᵥ V -
          w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by rw [hrow]
    _ = w ⬝ᵥ V + ((G⁻¹ - A⁻¹)ᵀ *ᵥ e) ⬝ᵥ V -
          w ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω := by
            rw [add_dotProduct]
    _ = w ⬝ᵥ U + ((G⁻¹ - A⁻¹)ᵀ *ᵥ e) ⬝ᵥ V := by rw [hwV]; abel

noncomputable def theorem1Alpha {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / h n) /
    Real.sqrt (d.varianceScalar K (x n) pt c)

noncomputable def theorem1H {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ)
    (ω : SampleSpace) : ℝ :=
  ‖gramSample p K n (h n) (x n) ω - d.Amat K (x n) pt c‖

noncomputable def theorem1B {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    Fin (p + 1) → ℝ :=
  (h n) ^ (p + 1) • ((d.Amat K (x n) pt c)⁻¹ *ᵥ d.avec K (x n) pt c)

noncomputable def theorem1U {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ)
    (ω : SampleSpace) : Fin (p + 1) → ℝ :=
  bsVec d K (x n) n (h n) ω -
    (h n) ^ (p + 1) • d.avec K (x n) pt c -
    (n : ℝ)⁻¹ • linVec d K (x n) pt c n (h n) ω +
    liVec d K (x n) n (h n) ω +
    uStatResidual d K (x n) pt c n (h n) ω -
    (gramSample p K n (h n) (x n) ω - d.Amat K (x n) pt c) *ᵥ
      theorem1B d K x pt c h n

noncomputable def theorem1V {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ)
    (ω : SampleSpace) : Fin (p + 1) → ℝ :=
  bsVec d K (x n) n (h n) ω +
    (1 - (n : ℝ)⁻¹) • linVec d K (x n) pt c n (h n) ω +
    liVec d K (x n) n (h n) ω +
    uStatResidual d K (x n) pt c n (h n) ω -
    gramSample p K n (h n) (x n) ω *ᵥ theorem1B d K x pt c h n

noncomputable def theorem1UTerm {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ)
    (ω : SampleSpace) : ℝ :=
  densityWeight d K (x n) pt c ⬝ᵥ theorem1U d K x pt c h n ω

noncomputable def theorem1InvTerm {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (x : ℕ → ℝ) (pt : PointType) (c : ℝ) (h : ℕ → ℝ) (n : ℕ)
    (ω : SampleSpace) : ℝ :=
  (((gramSample p K n (h n) (x n) ω)⁻¹ - (d.Amat K (x n) pt c)⁻¹)ᵀ *ᵥ
      unitVec p 1) ⬝ᵥ theorem1V d K x pt c h n ω

lemma densityEst_good_decomp_theorem1 {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hhn : 0 < h n)
    (hx : x n ∈ Set.Icc d.xL d.xU) (ω : SampleSpace)
    (hG : IsUnit (gramSample p hk.K n (h n) (x n) ω)) :
    h n * (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
        (h n) ^ p * d.biasScalar hk.K (x n) pt c) -
        densityWeight d hk.K (x n) pt c ⬝ᵥ
          linVec d hk.K (x n) pt c n (h n) ω =
      theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω := by
  simpa [theorem1UTerm, theorem1InvTerm, theorem1U, theorem1V, theorem1B]
    using densityEst_good_decomp d hk hp pt c hc0 hc1 hn hhn hx ω hG

lemma sqrt_nh_pow_eq {p : ℕ} {n : ℕ} {h : ℝ}
    (hn : 0 < (n : ℝ)) (hh : 0 < h) :
    Real.sqrt ((n : ℝ) * h ^ (2 * p + 1)) =
      Real.sqrt ((n : ℝ) / h) * h ^ (p + 1) := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  rw [mul_pow, Real.sq_sqrt (div_nonneg hn.le hh.le)]
  have hexp : (h ^ (p + 1)) ^ 2 = h * h ^ (2 * p + 1) := by
    rw [← pow_mul]
    have hnat : (p + 1) * 2 = (2 * p + 1) + 1 := by omega
    rw [hnat, pow_succ, mul_comm h]
  rw [hexp]
  field_simp [hh.ne']

lemma scale_eq_inv_denom {n : ℕ} {h V : ℝ}
    (hn : 0 < (n : ℝ)) (hh : 0 < h) (hV : 0 < V) :
    Real.sqrt ((n : ℝ) / h) / Real.sqrt V =
      1 / (h * Real.sqrt (((n : ℝ) * h)⁻¹ * V)) := by
  have harg_pos : 0 < ((n : ℝ) * h)⁻¹ * V := by positivity
  have hA_nonneg : 0 ≤ Real.sqrt ((n : ℝ) / h) / Real.sqrt V :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB_nonneg : 0 ≤ 1 / (h * Real.sqrt (((n : ℝ) * h)⁻¹ * V)) := by positivity
  refine (sq_eq_sq₀ hA_nonneg hB_nonneg).mp ?_
  rw [div_pow, one_div, inv_pow, mul_pow]
  rw [Real.sq_sqrt (div_nonneg hn.le hh.le), Real.sq_sqrt hV.le,
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (mul_nonneg hn.le hh.le)) hV.le)]
  have hVne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  have hhne : h ≠ 0 := hh.ne'
  have hprodne : (n : ℝ) * h ≠ 0 := mul_ne_zero hn.ne' hhne
  field_simp [hVne, hhne, hprodne]

lemma theorem1_normalized_sub_eq {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hhn : 0 < h n)
    (hx : x n ∈ Set.Icc d.xL d.xU)
    (hV : 0 < d.varianceScalar hk.K (x n) pt c) (ω : SampleSpace)
    (hG : IsUnit (gramSample p hk.K n (h n) (x n) ω)) :
    (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
        (h n) ^ p * d.biasScalar hk.K (x n) pt c) /
        Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c) -
      ((densityWeight d hk.K (x n) pt c ⬝ᵥ
          linVec d hk.K (x n) pt c n (h n) ω) / h n) /
        Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c) =
      theorem1Alpha d hk.K x pt c h n *
        (theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω) := by
  let A0 : ℝ := densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
    (h n) ^ p * d.biasScalar hk.K (x n) pt c
  let L : ℝ := densityWeight d hk.K (x n) pt c ⬝ᵥ
    linVec d hk.K (x n) pt c n (h n) ω
  let D : ℝ := Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c)
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have harg : 0 < ((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c :=
    mul_pos (inv_pos.mpr (mul_pos hnpos hhn)) hV
  have hDpos : 0 < D := Real.sqrt_pos.mpr harg
  have hdec : h n * A0 - L =
      theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω := by
    simpa [A0, L] using
      densityEst_good_decomp_theorem1 d hk hp pt c hc0 hc1 hn hhn hx ω hG
  have halpha : theorem1Alpha d hk.K x pt c h n = 1 / (h n * D) := by
    simpa [theorem1Alpha, D] using
      scale_eq_inv_denom (n := n) (h := h n)
        (V := d.varianceScalar hk.K (x n) pt c) hnpos hhn hV
  change A0 / D - (L / h n) / D =
    theorem1Alpha d hk.K x pt c h n *
      (theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω)
  calc
    A0 / D - (L / h n) / D = (h n * A0 - L) / (h n * D) := by
      field_simp [hDpos.ne', hhn.ne']
    _ = (theorem1UTerm d hk.K x pt c h n ω +
          theorem1InvTerm d hk.K x pt c h n ω) / (h n * D) := by rw [hdec]
    _ = theorem1Alpha d hk.K x pt c h n *
          (theorem1UTerm d hk.K x pt c h n ω +
            theorem1InvTerm d hk.K x pt c h n ω) := by
      rw [halpha]
      ring

lemma theorem1V_eq_residual_decomp {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} {n : ℕ} (hx : x n ∈ Set.Icc d.xL d.xU) (ω : SampleSpace) :
    theorem1V d hk.K x pt c h n ω =
      (bsVec d hk.K (x n) n (h n) ω -
          (h n) ^ (p + 1) • d.avec hk.K (x n) pt c) +
        (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
        liVec d hk.K (x n) n (h n) ω +
        uStatResidual d hk.K (x n) pt c n (h n) ω -
        (h n) ^ (p + 1) • ((gramSample p hk.K n (h n) (x n) ω -
          d.Amat hk.K (x n) pt c) *ᵥ
            ((d.Amat hk.K (x n) pt c)⁻¹ *ᵥ d.avec hk.K (x n) pt c)) := by
  let A := d.Amat hk.K (x n) pt c
  let G := gramSample p hk.K n (h n) (x n) ω
  let a := d.avec hk.K (x n) pt c
  let bhat := A⁻¹ *ᵥ a
  have hAunit : IsUnit A := d.Amat_isUnit hk (x n) pt c hc0 hc1 hx
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  have hAb : A *ᵥ bhat = a := by
    dsimp [bhat]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
  have hGb : G *ᵥ bhat = A *ᵥ bhat + (G - A) *ᵥ bhat := by
    rw [← Matrix.add_mulVec]
    congr 1
    abel
  change bsVec d hk.K (x n) n (h n) ω +
      (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
      liVec d hk.K (x n) n (h n) ω +
      uStatResidual d hk.K (x n) pt c n (h n) ω -
      G *ᵥ ((h n) ^ (p + 1) • bhat) =
    (bsVec d hk.K (x n) n (h n) ω -
        (h n) ^ (p + 1) • a) +
      (1 - (n : ℝ)⁻¹) • linVec d hk.K (x n) pt c n (h n) ω +
      liVec d hk.K (x n) n (h n) ω +
      uStatResidual d hk.K (x n) pt c n (h n) ω -
      (h n) ^ (p + 1) • ((G - A) *ᵥ bhat)
  rw [Matrix.mulVec_smul, hGb, hAb, smul_add]
  abel

lemma abs_mulVec_l1_le_norm_mul_l1 {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (v : Fin (p + 1) → ℝ) :
    (∑ i : Fin (p + 1), |(M *ᵥ v) i|) ≤
      ((p + 1 : ℕ) : ℝ) * ‖M‖ * (∑ j : Fin (p + 1), |v j|) := by
  calc
    (∑ i : Fin (p + 1), |(M *ᵥ v) i|)
        ≤ ∑ _i : Fin (p + 1), (‖M‖ * (∑ j : Fin (p + 1), |v j|)) := by
          apply Finset.sum_le_sum
          intro i _
          exact abs_mulVec_apply_le_norm_mul_l1 M v i
    _ = ((p + 1 : ℕ) : ℝ) * (‖M‖ * (∑ j : Fin (p + 1), |v j|)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((p + 1 : ℕ) : ℝ) * ‖M‖ * (∑ j : Fin (p + 1), |v j|) := by ring

lemma sum_abs_add_le {p : ℕ} (u v : Fin (p + 1) → ℝ) :
    (∑ j : Fin (p + 1), |(u + v) j|) ≤
      (∑ j : Fin (p + 1), |u j|) + (∑ j : Fin (p + 1), |v j|) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => by
    simpa [Pi.add_apply] using abs_add_le (u j) (v j))

lemma sum_abs_sub_le {p : ℕ} (u v : Fin (p + 1) → ℝ) :
    (∑ j : Fin (p + 1), |(u - v) j|) ≤
      (∑ j : Fin (p + 1), |u j|) + (∑ j : Fin (p + 1), |v j|) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => by
    simpa [Pi.sub_apply] using abs_sub (u j) (v j))

lemma sum_abs_smul {p : ℕ} (c : ℝ) (v : Fin (p + 1) → ℝ) :
    (∑ j : Fin (p + 1), |(c • v) j|) = |c| * (∑ j : Fin (p + 1), |v j|) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply, smul_eq_mul, abs_mul]

lemma norm_matrix_sq_le_card_mul_sum_sq {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    ‖M‖ ^ 2 ≤ (((p + 1 : ℕ) : ℝ) ^ 2) *
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (M i j) ^ 2 := by
  let N : ℝ := ((p + 1 : ℕ) : ℝ)
  have hnorm : ‖M‖ ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M i j| :=
    norm_matrix_le_sum_entries M
  have h1 : ‖M‖ ^ 2 ≤ (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M i j|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hrow : ∀ i : Fin (p + 1),
      (∑ j : Fin (p + 1), |M i j|) ^ 2 ≤ N * ∑ j : Fin (p + 1), (M i j) ^ 2 := by
    intro i
    simpa [N, sq_abs] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin (p + 1)))) (f := fun j => |M i j|)
  have htot : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M i j|) ^ 2 ≤
      N * ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |M i j|) ^ 2 := by
    simpa [N] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin (p + 1))))
      (f := fun i => ∑ j : Fin (p + 1), |M i j|)
  calc
    ‖M‖ ^ 2 ≤ (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M i j|) ^ 2 := h1
    _ ≤ N * ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |M i j|) ^ 2 := htot
    _ ≤ N * ∑ i : Fin (p + 1), (N * ∑ j : Fin (p + 1), (M i j) ^ 2) := by
          gcongr with i _
          exact hrow i
    _ = N ^ 2 * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (M i j) ^ 2 := by
          rw [← Finset.mul_sum]
          ring

lemma tendstoInMeasure_zero_congr_eventually {Ω E : Type*} [MeasurableSpace Ω] [EDist E] [Zero E]
    {μ : Measure Ω} {X Y : ℕ → Ω → E}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hEq : ∀ᶠ n : ℕ in atTop, ∀ ω, X n ω = Y n ω) :
    TendstoInMeasure μ Y atTop (fun _ => 0) := by
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl hX
  filter_upwards [hEq] with n hn
  filter_upwards with ω
  exact hn ω

lemma tendstoInMeasure_zero_of_eventually_norm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → E}
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0))
    (hle : ∀ᶠ n : ℕ in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hY ⊢
  intro ε hε
  have hYlim : Tendsto (fun n => μ.real {ω | ε ≤ ‖Y n ω - (0 : E)‖})
      atTop (𝓝 0) := by
    simpa using hY ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hYlim
  filter_upwards [hle] with n hn
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
  exact le_trans hω (hn ω)

lemma tendstoInMeasure_zero_mul_abs_norm_of_alpha {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {α : ℕ → ℝ} {H X : ℕ → Ω → ℝ}
    (hα0 : ∀ n, 0 ≤ α n)
    (hH : TendstoInMeasure μ H atTop (fun _ => 0))
    (hαX : TendstoInMeasure μ (fun n ω => α n * X n ω) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => α n * H n ω * |X n ω|) atTop (fun _ => 0) := by
  have hαXabs := tendstoInMeasure_zero_abs hαX
  have hprod := tendstoInMeasure_zero_mul_zero hH hαXabs
  refine tendstoInMeasure_zero_congr_eventually hprod (Eventually.of_forall ?_)
  intro n ω
  rw [abs_mul, abs_of_nonneg (hα0 n)]
  ring

lemma tendstoInMeasure_zero_of_eventually_eq_on_good {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : ℕ → Ω → Prop}
    {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hbad : Tendsto (fun n => μ.real {ω | ¬ P n ω}) atTop (𝓝 0))
    (heq : ∀ᶠ n : ℕ in atTop, ∀ ω, P n ω → Y n ω = X n ω) :
    TendstoInMeasure μ Y atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  have hXlim : Tendsto (fun n => μ.real {ω | ε ≤ ‖X n ω - (0 : ℝ)‖})
      atTop (𝓝 0) := by
    simpa using hX ε hε
  have hsum : Tendsto (fun n => μ.real {ω | ¬ P n ω} +
      μ.real {ω | ε ≤ ‖X n ω - (0 : ℝ)‖}) atTop (𝓝 0) := by
    simpa using hbad.add hXlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [heq] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
  have hP : P n ω := by simpa using hnot.1
  have hYX : Y n ω = X n ω := hn ω hP
  simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω
  rw [hYX] at hω
  exact hnot.2 (by simpa [Real.norm_eq_abs] using hω)

lemma tendstoInMeasure_zero_of_good_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : ℕ → Ω → Prop}
    {X Y : ℕ → Ω → ℝ}
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0))
    (hbad : Tendsto (fun n => μ.real {ω | ¬ P n ω}) atTop (𝓝 0))
    (hle : ∀ᶠ n : ℕ in atTop, ∀ ω, P n ω → |X n ω| ≤ |Y n ω|) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  classical
  let X' : ℕ → Ω → ℝ := fun n ω => if P n ω then X n ω else 0
  have hX' : TendstoInMeasure μ X' atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_of_eventually_norm_le hY ?_
    filter_upwards [hle] with n hn
    intro ω
    by_cases hP : P n ω
    · have hle' : |X n ω| ≤ |Y n ω| := hn ω hP
      simpa [X', hP, Real.norm_eq_abs] using hle'
    · simp [X', hP, Real.norm_eq_abs]
  refine tendstoInMeasure_zero_of_eventually_eq_on_good hX' hbad (Eventually.of_forall ?_)
  intro n ω hP
  simp [X', hP]

lemma tendstoInMeasure_zero_of_good_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : ℕ → Ω → Prop}
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hblim : Tendsto b atTop (𝓝 0))
    (hbad : Tendsto (fun n => μ.real {ω | ¬ P n ω}) atTop (𝓝 0))
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ ω, P n ω → |X n ω| ≤ b n) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hb_lt : ∀ᶠ n : ℕ in atTop, b n < ε :=
    hblim.eventually (Iio_mem_nhds hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [hb_lt, hbound] with n hbn hbd
  refine measureReal_mono ?_
  intro ω hω
  by_contra hnot
  have hP : P n ω := by simpa using hnot
  simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω
  have := hbd ω hP
  linarith

lemma tendstoInMeasure_zero_inv_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {V : ℕ → ℝ} {X : ℕ → Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hV : ∀ᶠ n : ℕ in atTop, m ≤ V n)
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => (Real.sqrt (V n))⁻¹ * X n ω) atTop (fun _ => 0) := by
  have hC0 : 0 ≤ (Real.sqrt m)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg m)
  refine tendstoInMeasure_zero_mul_bounded hC0 hX ?_
  filter_upwards [hV] with n hn
  have hVpos : 0 < V n := lt_of_lt_of_le hm hn
  have hsqrtVpos : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr hVpos
  have hsqrtmpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  rw [abs_of_pos (inv_pos.mpr hsqrtVpos)]
  exact inv_anti₀ hsqrtmpos (Real.sqrt_le_sqrt hn)

lemma tendstoInMeasure_zero_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι)
    {w : ℕ → ι → ℝ} {X : ι → ℕ → Ω → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hw : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, |w n i| ≤ B)
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, w n i * X i n ω) atTop (fun _ => 0) := by
  apply tendstoInMeasure_sum_zero s
  intro i hi
  exact tendstoInMeasure_zero_mul_bounded hB0 (hX i hi)
    (hw.mono fun n hn => hn i hi)

lemma DGP.exists_avec_l1_bound {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ Ca ≥ (0 : ℝ), ∀ x : ℝ,
      (∑ k : Fin (p + 1), |d.avec hk.K x pt c k|) ≤ Ca := by
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨Md, hMd0, hMd⟩ := d.exists_derivAt_abs_bound (p + 1) le_rfl
  have hfactpos : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
  let Ck : ℝ := MK * Mf * Md / ((p + 1).factorial : ℝ)
  have hCk0 : 0 ≤ Ck := by positivity
  let Ca : ℝ := ((p + 1 : ℕ) : ℝ) * (2 * Ck)
  have hCa0 : 0 ≤ Ca := by positivity
  refine ⟨Ca, hCa0, ?_⟩
  intro x
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hwidth : b - a ≤ 2 := by
    simpa [a, b] using DGP.intervalBounds_sub_le_two pt c hc0 hc1
  by_cases hx : x ∈ Set.Icc d.xL d.xU
  · have hcoord : ∀ k : Fin (p + 1), |d.avec hk.K x pt c k| ≤ 2 * Ck := by
      intro k
      rw [d.avec_eq_region_integral hk x pt c k]
      let G : ℝ → ℝ := fun u =>
        hk.K u * (d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)) *
          polyVec p u k
      have hKmeas : Measurable hk.K := hk.measurable
      have hpowu : Measurable (fun u : ℝ => u ^ (p + 1)) := measurable_id.pow_const _
      have hpoly : Measurable (fun u : ℝ => polyVec p u k) := by
        simpa [polyVec] using (measurable_id.pow_const (k : ℕ))
      have hmeas : Measurable G := by
        dsimp [G]
        exact (hKmeas.mul (measurable_const.mul hpowu)).mul hpoly
      have hbound : ∀ u ∈ Set.Icc a b, |G u| ≤ Ck := by
        intro u hu
        have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
          mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
        have hubs : |u| ≤ 1 := abs_le.mpr hu'
        have hupow : |u ^ (p + 1)| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg u) hubs
        have hpoly_le : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
        have hA_le : |d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)| ≤
            Mf * Md / ((p + 1).factorial : ℝ) := by
          rw [abs_div, abs_mul, abs_of_pos hfactpos]
          exact div_le_div_of_nonneg_right
            (mul_le_mul (hMf x) (hMd x hx) (abs_nonneg _) hMf0) hfactpos.le
        have hA0 : 0 ≤ |d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)| := abs_nonneg _
        calc
          |G u| = |hk.K u| *
              |d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)| *
              |u ^ (p + 1)| * |polyVec p u k| := by
                dsimp [G]
                simp only [abs_mul]
                ring
          _ ≤ MK * (Mf * Md / ((p + 1).factorial : ℝ)) * 1 * 1 := by
                have hM_nonneg : 0 ≤ Mf * Md / ((p + 1).factorial : ℝ) := by positivity
                have hstep1 : |hk.K u| *
                    |d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)| ≤
                    MK * (Mf * Md / ((p + 1).factorial : ℝ)) :=
                  mul_le_mul (hMK u) hA_le (abs_nonneg _) hMK0
                have hstep2 : |hk.K u| *
                    |d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)| *
                    |u ^ (p + 1)| ≤ MK * (Mf * Md / ((p + 1).factorial : ℝ)) * 1 :=
                  mul_le_mul hstep1 hupow (abs_nonneg _) (mul_nonneg hMK0 hM_nonneg)
                exact mul_le_mul hstep2 hpoly_le (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hMK0 hM_nonneg) zero_le_one)
          _ = Ck := by dsimp [Ck]; ring
      have hint := abs_intervalIntegral_le_of_measurable_bound hab hmeas hCk0 hbound
      calc
        |∫ u in a..b, G u| ≤ Ck * (b - a) := hint
        _ ≤ Ck * 2 := mul_le_mul_of_nonneg_left hwidth hCk0
        _ = 2 * Ck := by ring
    calc
      (∑ k : Fin (p + 1), |d.avec hk.K x pt c k|)
          ≤ ∑ _k : Fin (p + 1), (2 * Ck) := Finset.sum_le_sum (fun k _ => hcoord k)
      _ = Ca := by
            dsimp [Ca]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have hfzero : d.f x = 0 := by
      apply d.hf_support
      have hnot : ¬ (d.xL ≤ x ∧ x ≤ d.xU) := by simpa [Set.Icc] using hx
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    have hkzero : ∀ k : Fin (p + 1), d.avec hk.K x pt c k = 0 := by
      intro k
      rw [d.avec_eq_region_integral hk x pt c k]
      simp [hfzero]
    simpa [hkzero] using hCa0

lemma DGP.integrable_norm_gramSample_sub_Amat_sq {p : ℕ} (d : DGP p) (hk : Kernel)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M)
    {ns : ℕ → ℕ} (hns_pos : ∀ n, 0 < ns n)
    {h x : ℕ → ℝ} (pt : PointType) (c : ℝ) (n : ℕ) (hhn : 0 < h n) :
    Integrable
      (fun ω => ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ ^ 2)
      (sampleMeasure (densityMeasure d.f)) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  let C : ℝ := ((p + 1 : ℕ) : ℝ) ^ 2
  have hC0 : 0 ≤ C := sq_nonneg _
  have hall := d.integrable_sum_sq_gramSample_sub_Amat hk hM0 hM hns_pos (x := x) pt c n hhn
  have hsub_meas : Measurable (fun ω => gramSample p hk.K (ns n) (h n) (x n) ω -
      d.Amat hk.K (x n) pt c) :=
    (measurable_gramSample_matrix hk (ns n) (h n) (x n)).sub measurable_const
  have hnorm_meas : Measurable (fun ω => ‖gramSample p hk.K (ns n) (h n) (x n) ω -
      d.Amat hk.K (x n) pt c‖) :=
    continuous_norm.measurable.comp hsub_meas
  have hsq_meas : Measurable (fun ω => ‖gramSample p hk.K (ns n) (h n) (x n) ω -
      d.Amat hk.K (x n) pt c‖ ^ 2) := hnorm_meas.pow_const 2
  refine Integrable.mono' (hall.const_mul C) hsq_meas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [C] using norm_matrix_sq_le_card_mul_sum_sq
    (gramSample p hk.K (ns n) (h n) (x n) ω - d.Amat hk.K (x n) pt c)

lemma DGP.integrable_linVec_sq {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) (_hn : 0 < n) (x h : ℝ) (k : Fin (p + 1)) :
    Integrable (fun ω => (linVec d hk.K x pt c n h ω k) ^ 2)
      (sampleMeasure (densityMeasure d.f)) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨Clin, hClin0, hClin⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  let g : ℝ → ℝ := fun t => linInfluence d hk.K x pt c h k t
  have hg_meas : Measurable g := d.linInfluence_measurable_coord hk x pt c h k
  have hg_bound : ∀ t, |g t| ≤ Clin := fun t => hClin x h k t
  have hg_Lp : MemLp g 2 μ := CLT.integrable_comp_of_measurable_bound hg_meas hg_bound
  have hlin_eq : (fun ω => linVec d hk.K x pt c n h ω k) = sampleMean n g := by
    funext ω
    simp [linVec, sampleMean, g]
  have hsample_Lp : MemLp (sampleMean n g) 2 (sampleMeasure μ) := by
    have hsum_Lp : ∀ i : Fin n,
        MemLp (fun ω => g (obs (i : ℕ) ω)) 2 (sampleMeasure μ) :=
      fun i => hg_Lp.comp_measurePreserving (obs_measurePreserving μ (i : ℕ))
    have hsum : MemLp (fun ω => ∑ i : Fin n, g (obs (i : ℕ) ω)) 2 (sampleMeasure μ) := by
      simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
        (fun i _ => hsum_Lp i)
    exact hsum.const_mul (n : ℝ)⁻¹
  have hsq_eq : (fun ω => (linVec d hk.K x pt c n h ω k) ^ 2) =
      fun ω => (sampleMean n g ω) ^ 2 := by
    funext ω
    rw [congrFun hlin_eq ω]
  rw [hsq_eq]
  exact (memLp_two_iff_integrable_sq hsample_Lp.1).mp hsample_Lp

lemma DGP.measurable_linVec_coord {p : ℕ} (d : DGP p) (hk : Kernel)
    (x : ℝ) (pt : PointType) (c : ℝ) (n : ℕ) (h : ℝ) (k : Fin (p + 1)) :
    Measurable (fun ω : SampleSpace => linVec d hk.K x pt c n h ω k) := by
  simp only [linVec]
  refine measurable_const.mul (Finset.measurable_sum _ ?_)
  intro j _
  exact (d.linInfluence_measurable_coord hk x pt c h k).comp (measurable_obs (j : ℕ))

lemma DGP.alpha_mul_hpow_mul_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb)
    {g : ℕ → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hg : ∀ᶠ n : ℕ in atTop, |g n| ≤ A)
    {H : ℕ → SampleSpace → ℝ}
    (hH : TendstoInMeasure (sampleMeasure (densityMeasure d.f)) H atTop (fun _ => 0)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω =>
        (Real.sqrt ((n : ℝ) / (h n)) /
            Real.sqrt (d.varianceScalar hk.K (x n) pt c)) *
          H n ω * (h n) ^ (p + 1) * g n)
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (sampleMeasure (densityMeasure d.f)) :=
    sampleMeasure_isProbability (densityMeasure d.f)
  obtain ⟨Cb0, hbias⟩ := hbias_order
  let Cb : ℝ := max Cb0 0
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  have hbias' : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb :=
    hbias.mono (fun n hn => hn.trans (le_max_left _ _))
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  let Cconst : ℝ := (Real.sqrt Cb / Real.sqrt mv) * A
  have hCconst0 : 0 ≤ Cconst :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hA0
  let α : ℕ → ℝ := fun n =>
    Real.sqrt ((n : ℝ) / (h n)) /
      Real.sqrt (d.varianceScalar hk.K (x n) pt c)
  let cseq : ℕ → ℝ := fun n => α n * (h n) ^ (p + 1) * g n
  have hc_bound : ∀ᶠ n : ℕ in atTop, |cseq n| ≤ Cconst := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos, hbias', hx_ev, hg] with
      n hn hhn hbn hx hgn
    let Vn := d.varianceScalar hk.K (x n) pt c
    have hVlb : mv ≤ Vn := hmv (x n) hx
    have hVpos : 0 < Vn := lt_of_lt_of_le hmvpos hVlb
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hαh : α n * (h n) ^ (p + 1) =
        Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) / Real.sqrt Vn := by
      dsimp [α, Vn]
      rw [div_mul_eq_mul_div, sqrt_nh_pow_eq (p := p) (n := n) (h := h n) hnR hhn]
    have hαh_nonneg : 0 ≤ α n * (h n) ^ (p + 1) :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (pow_nonneg hhn.le _)
    have hsqrt_bd : Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) ≤ Real.sqrt Cb :=
      Real.sqrt_le_sqrt hbn
    have hinv_bd : (Real.sqrt Vn)⁻¹ ≤ (Real.sqrt mv)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hmvpos) (Real.sqrt_le_sqrt hVlb)
    have hratio_le : Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) / Real.sqrt Vn ≤
        Real.sqrt Cb / Real.sqrt mv := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hsqrt_bd hinv_bd
        (inv_nonneg.mpr (Real.sqrt_nonneg Vn)) (Real.sqrt_nonneg Cb)
    calc
      |cseq n| = |α n * (h n) ^ (p + 1)| * |g n| := by
        dsimp [cseq]
        rw [abs_mul, abs_mul]
      _ = (α n * (h n) ^ (p + 1)) * |g n| := by rw [abs_of_nonneg hαh_nonneg]
      _ = (Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) / Real.sqrt Vn) * |g n| := by
        rw [hαh]
      _ ≤ (Real.sqrt Cb / Real.sqrt mv) * A :=
        mul_le_mul hratio_le hgn (abs_nonneg _)
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Cconst := rfl
  have hmul := tendstoInMeasure_zero_mul_bounded hCconst0 hH hc_bound
  refine tendstoInMeasure_zero_congr_eventually hmul (Eventually.of_forall ?_)
  intro n ω
  dsimp [cseq, α]
  ring

lemma DGP.sqrt_n_div_h_norm_GsubA_linVec_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) *
        ‖gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c‖ *
        linVec d hk.K (x n) pt c n (h n) ω k)
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  haveI : IsProbabilityMeasure μ := sampleMeasure_isProbability (densityMeasure d.f)
  let ns : ℕ → ℕ := fun n => if n = 0 then 1 else n
  have hns_pos : ∀ n, 0 < ns n := by
    intro n
    by_cases hn : n = 0
    · simp [ns, hn]
    · simpa [ns, hn] using Nat.pos_of_ne_zero hn
  have hns_eq : ∀ᶠ n : ℕ in atTop, ns n = n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [ns, Nat.ne_of_gt hn]
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_upper_bound
  obtain ⟨L, hL0, hL⟩ := d.lipschitz_f hp
  obtain ⟨Dlin, hDlin0, hDlin⟩ := d.exists_linVec_sq_integral_bound hk pt c hc0 hc1
  let N4 : ℝ := ((p + 1 : ℕ) : ℝ) ^ 4
  have hN40 : 0 ≤ N4 := by positivity
  let width : ℝ := (intervalBounds pt c).2 - (intervalBounds pt c).1
  let C1 : ℝ := N4 * (2 * M ^ 2 * Mf)
  let C2 : ℝ := N4 * (M * L * width) ^ 2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC1n : C1 = N4 * (2 * M ^ 2 * Mf) := rfl
  have hC2n : C2 = N4 * (M * L * width) ^ 2 := rfl
  let f : ℕ → SampleSpace → ℝ := fun n ω =>
    ‖gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c‖
  let g : ℕ → SampleSpace → ℝ := fun n ω =>
    linVec d hk.K (x n) pt c n (h n) ω k
  have hf_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (f n) μ := by
    filter_upwards with n
    have hsub : Measurable (fun ω : SampleSpace =>
        gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) :=
      (measurable_gramSample_matrix hk n (h n) (x n)).sub measurable_const
    exact (continuous_norm.measurable.comp hsub).aestronglyMeasurable
  have hg_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (g n) μ := by
    filter_upwards with n
    exact (d.measurable_linVec_coord hk (x n) pt c n (h n) k).aestronglyMeasurable
  have hf2 : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => (f n ω) ^ 2) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos, hns_eq] with n hn hhn hneq
    have hint := d.integrable_norm_gramSample_sub_Amat_sq hk hM0 hM hns_pos
      (x := x) pt c n hhn
    simpa [f, hneq] using hint
  have hg2 : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => (g n ω) ^ 2) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact d.integrable_linVec_sq hk pt c hc0 hc1 n hn (x n) (h n) k
  have hF_ns := d.integral_norm_gramSample_sub_Amat_sq_le hk hp pt c hc0 hc1
    heval hns_pos hh_pos hM0 hM hMf0 hMf hL0 hL
  have hF : ∀ᶠ n : ℕ in atTop,
      ∫ ω, (f n ω) ^ 2 ∂μ ≤ C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2 := by
    filter_upwards [hF_ns, hns_eq] with n hFn hneq
    rw [hneq] at hFn
    have hFn' : ∫ ω, (f n ω) ^ 2 ∂μ ≤
        N4 * (2 * M ^ 2 * Mf / ((n : ℝ) * h n) +
          (M * L * width * h n) ^ 2) := by
      simpa [f, width, N4] using hFn
    calc
      ∫ ω, (f n ω) ^ 2 ∂μ
          ≤ N4 * (2 * M ^ 2 * Mf / ((n : ℝ) * h n) +
              (M * L * width * h n) ^ 2) := hFn'
      _ = C1 / ((n : ℝ) * h n) + C2 * (h n) ^ 2 := by
            dsimp [C1, C2]
            ring
  have hG : ∀ᶠ n : ℕ in atTop, ∫ ω, (g n ω) ^ 2 ∂μ ≤ Dlin / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hDlin n hn (x n) (h n) k
  exact tendstoInMeasure_zero_scale_L2_mul_L2 hC10 hC20 hDlin0
    hf_meas hg_meas hf2 hg2 hF hG hh_pos hh_zero hnh2

lemma DGP.l1_amatInv_mul_avec_le {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) {x : ℝ} {Ca C0 : ℝ}
    (hCa : (∑ k : Fin (p + 1), |d.avec hk.K x pt c k|) ≤ Ca)
    (hC0 : ‖(d.Amat hk.K x pt c)⁻¹‖ ≤ C0) :
    (∑ j : Fin (p + 1), |((d.Amat hk.K x pt c)⁻¹ *ᵥ d.avec hk.K x pt c) j|) ≤
      ((p + 1 : ℕ) : ℝ) * C0 * Ca := by
  have hsum0 : 0 ≤ ∑ j : Fin (p + 1), |d.avec hk.K x pt c j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCa0 : 0 ≤ Ca := le_trans hsum0 hCa
  have hC00 : 0 ≤ C0 := le_trans (norm_nonneg _) hC0
  calc
    (∑ j : Fin (p + 1), |((d.Amat hk.K x pt c)⁻¹ *ᵥ d.avec hk.K x pt c) j|)
        ≤ ((p + 1 : ℕ) : ℝ) * ‖(d.Amat hk.K x pt c)⁻¹‖ *
            (∑ k : Fin (p + 1), |d.avec hk.K x pt c k|) :=
          abs_mulVec_l1_le_norm_mul_l1 _ _
    _ ≤ ((p + 1 : ℕ) : ℝ) * C0 * Ca := by
          have hN0 : 0 ≤ ((p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hC0 hN0)
            hCa hsum0 (mul_nonneg hN0 hC00)

lemma DGP.alpha_mul_bs_sub_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω =>
        (Real.sqrt ((n : ℝ) / (h n)) /
            Real.sqrt (d.varianceScalar hk.K (x n) pt c)) *
          (bsVec d hk.K (x n) n (h n) ω k -
            (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k))
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (sampleMeasure (densityMeasure d.f)) :=
    sampleMeasure_isProbability (densityMeasure d.f)
  let X : ℕ → SampleSpace → ℝ := fun (n : ℕ) ω =>
    Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) *
      (bsVec d hk.K (x n) n (h n) ω k / (h n) ^ (p + 1) -
        d.avec hk.K (x n) pt c k)
  have hX : TendstoInMeasure μ X atTop (fun _ => 0) :=
    d.bs_scaled_tendstoInMeasure_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
      hnh2 hbias_order k
  have hX' : TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) *
        (bsVec d hk.K (x n) n (h n) ω k -
          (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hX ?_
    filter_upwards [hh_pos, eventually_gt_atTop (0 : ℕ)] with n hhn hn
    intro ω
    dsimp [X]
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt := sqrt_nh_pow_eq (p := p) (n := n) (h := h n) hnR hhn
    have hpowpos : (h n) ^ (p + 1) ≠ 0 := pow_ne_zero _ hhn.ne'
    rw [hsqrt]
    field_simp [hpowpos]
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hVlb : ∀ᶠ n : ℕ in atTop, mv ≤ d.varianceScalar hk.K (x n) pt c :=
    hx_ev.mono (fun n hn => hmv (x n) hn)
  have hY := tendstoInMeasure_zero_inv_sqrt_mul (μ := μ) hmvpos hVlb hX'
  refine tendstoInMeasure_zero_congr_eventually hY (Eventually.of_forall ?_)
  intro n ω
  rw [div_eq_mul_inv]
  ring

lemma DGP.alpha_mul_li_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω =>
        (Real.sqrt ((n : ℝ) / (h n)) /
            Real.sqrt (d.varianceScalar hk.K (x n) pt c)) *
          liVec d hk.K (x n) n (h n) ω k)
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (sampleMeasure (densityMeasure d.f)) :=
    sampleMeasure_isProbability (densityMeasure d.f)
  have hX : TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) * liVec d hk.K (x n) n (h n) ω k)
      atTop (fun _ => 0) :=
    d.li_scaled_tendstoInMeasure_zero hk pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hVlb : ∀ᶠ n : ℕ in atTop, mv ≤ d.varianceScalar hk.K (x n) pt c :=
    hx_ev.mono (fun n hn => hmv (x n) hn)
  have hY := tendstoInMeasure_zero_inv_sqrt_mul (μ := μ) hmvpos hVlb hX
  refine tendstoInMeasure_zero_congr_eventually hY (Eventually.of_forall ?_)
  intro n ω
  rw [div_eq_mul_inv]
  ring

lemma DGP.alpha_mul_uStat_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω =>
        (Real.sqrt ((n : ℝ) / (h n)) /
            Real.sqrt (d.varianceScalar hk.K (x n) pt c)) *
          uStatResidual d hk.K (x n) pt c n (h n) ω k)
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (sampleMeasure (densityMeasure d.f)) :=
    sampleMeasure_isProbability (densityMeasure d.f)
  have hX : TendstoInMeasure μ
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) *
        uStatResidual d hk.K (x n) pt c n (h n) ω k)
      atTop (fun _ => 0) :=
    d.uStatResidual_scaled_tendstoInMeasure_zero hk pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hVlb : ∀ᶠ n : ℕ in atTop, mv ≤ d.varianceScalar hk.K (x n) pt c :=
    hx_ev.mono (fun n hn => hmv (x n) hn)
  have hY := tendstoInMeasure_zero_inv_sqrt_mul (μ := μ) hmvpos hVlb hX
  refine tendstoInMeasure_zero_congr_eventually hY (Eventually.of_forall ?_)
  intro n ω
  rw [div_eq_mul_inv]
  ring

lemma DGP.alpha_mul_linVec_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω =>
        (Real.sqrt ((n : ℝ) / (h n)) /
            Real.sqrt (d.varianceScalar hk.K (x n) pt c)) *
          ((n : ℝ)⁻¹ *
            (densityWeight d hk.K (x n) pt c ⬝ᵥ
              linVec d hk.K (x n) pt c n (h n) ω)))
      atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  haveI : IsProbabilityMeasure μ := sampleMeasure_isProbability (densityMeasure d.f)
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  obtain ⟨C, hC0, hC⟩ := d.weighted_linVec_L2_bound hk hp pt c hc0 hc1 hmvpos hmv
  have hvars : ∀ᶠ n : ℕ in atTop, 0 < d.varianceScalar hk.K (x n) pt c := by
    filter_upwards [DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1]
      with n hx
    exact lt_of_lt_of_le hmvpos (hmv (x n) hx)
  let V : ℕ → ℝ := fun n => d.varianceScalar hk.K (x n) pt c
  let Y : ℕ → SampleSpace → ℝ := fun (n : ℕ) ω =>
    (Real.sqrt ((n : ℝ) / (h n)) / Real.sqrt (V n)) *
      (densityWeight d hk.K (x n) pt c ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω)
  have hY2 : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => (Y n ω) ^ 2) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos,
      hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1,
      DGP.EvaluationSequence.eventually_region_mem_support d heval hh_pos hc0 hc1] with
      n hn hhn hhle hx hreg
    exact (hC n hn (x n) hx (h n) hhn hhle hreg).1
  have hYbound : ∃ C' ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω, (Y n ω) ^ 2 ∂μ ≤ C' := by
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos,
      hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1,
      DGP.EvaluationSequence.eventually_region_mem_support d heval hh_pos hc0 hc1] with
      n hn hhn hhle hx hreg
    exact (hC n hn (x n) hx (h n) hhn hhle hreg).2
  let X : ℕ → SampleSpace → ℝ := fun n _ => (n : ℝ)⁻¹
  have hX : TendstoInMeasure μ X atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_zero
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hprod := tendstoInMeasure_zero_mul_of_eventually_L2_bounded hX hY2 hYbound
  refine tendstoInMeasure_zero_congr_eventually hprod (Eventually.of_forall ?_)
  intro n ω
  dsimp [X, Y]
  ring

lemma DGP.alpha_mul_UTerm_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hAinv : ∀ᶠ n : ℕ in atTop, ‖amatInv d hk.K (x n) pt c‖ ≤ C0)
    (hH : TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (theorem1H d hk.K x pt c h) atTop (fun _ => 0)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun n ω => theorem1Alpha d hk.K x pt c h n *
        theorem1UTerm d hk.K x pt c h n ω) atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure μ :=
    sampleMeasure_isProbability (densityMeasure d.f)
  let α : ℕ → ℝ := theorem1Alpha d hk.K x pt c h
  let H : ℕ → SampleSpace → ℝ := theorem1H d hk.K x pt c h
  let w : ℕ → Fin (p + 1) → ℝ := fun n => densityWeight d hk.K (x n) pt c
  let a : ℕ → Fin (p + 1) → ℝ := fun n => d.avec hk.K (x n) pt c
  let bhat : ℕ → Fin (p + 1) → ℝ := fun n =>
    (d.Amat hk.K (x n) pt c)⁻¹ *ᵥ a n
  have hα0 : ∀ n, 0 ≤ α n := by
    intro n
    dsimp [α, theorem1Alpha]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨B, hB0, hB⟩ := d.exists_densityWeight_l1_bound hk pt c hc0 hc1
  obtain ⟨Ca, hCa0, hCa⟩ := DGP.exists_avec_l1_bound d hk pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hw_bd : ∀ᶠ n : ℕ in atTop, ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))),
      |w n k| ≤ B := by
    filter_upwards [hx_ev] with n hx k _hk
    have hsingle : |w n k| ≤ ∑ j : Fin (p + 1), |w n j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w n j)) (Finset.mem_univ k)
    exact hsingle.trans (hB (x n) hx)

  have hbs_k : ∀ k : Fin (p + 1), TendstoInMeasure μ
      (fun n ω => α n * (bsVec d hk.K (x n) n (h n) ω k -
        (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k)) atTop (fun _ => 0) := by
    intro k
    simpa [μ, α, theorem1Alpha] using
      d.alpha_mul_bs_sub_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
        hnh2 hbias_order k
  have hbs_weighted := tendstoInMeasure_zero_weighted_sum (μ := μ)
    (Finset.univ : Finset (Fin (p + 1))) (w := w)
    (X := fun k n ω => α n * (bsVec d hk.K (x n) n (h n) ω k -
      (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k)) hB0 hw_bd
    (fun i _ => hbs_k i)
  have hbs_dot : TendstoInMeasure μ
      (fun n ω => α n * (w n ⬝ᵥ
        (bsVec d hk.K (x n) n (h n) ω -
          (h n) ^ (p + 1) • d.avec hk.K (x n) pt c))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hbs_weighted (Eventually.of_forall ?_)
    intro n ω
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

  have hli_k : ∀ k : Fin (p + 1), TendstoInMeasure μ
      (fun n ω => α n * liVec d hk.K (x n) n (h n) ω k) atTop (fun _ => 0) := by
    intro k
    simpa [μ, α, theorem1Alpha] using
      d.alpha_mul_li_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
  have hli_weighted := tendstoInMeasure_zero_weighted_sum (μ := μ)
    (Finset.univ : Finset (Fin (p + 1))) (w := w)
    (X := fun k n ω => α n * liVec d hk.K (x n) n (h n) ω k) hB0 hw_bd
    (fun i _ => hli_k i)
  have hli_dot : TendstoInMeasure μ
      (fun n ω => α n * (w n ⬝ᵥ liVec d hk.K (x n) n (h n) ω)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hli_weighted (Eventually.of_forall ?_)
    intro n ω
    simp only [dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

  have hu_k : ∀ k : Fin (p + 1), TendstoInMeasure μ
      (fun n ω => α n * uStatResidual d hk.K (x n) pt c n (h n) ω k)
      atTop (fun _ => 0) := by
    intro k
    simpa [μ, α, theorem1Alpha] using
      d.alpha_mul_uStat_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
  have hu_weighted := tendstoInMeasure_zero_weighted_sum (μ := μ)
    (Finset.univ : Finset (Fin (p + 1))) (w := w)
    (X := fun k n ω => α n * uStatResidual d hk.K (x n) pt c n (h n) ω k)
    hB0 hw_bd (fun i _ => hu_k i)
  have hu_dot : TendstoInMeasure μ
      (fun n ω => α n * (w n ⬝ᵥ
        uStatResidual d hk.K (x n) pt c n (h n) ω)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hu_weighted (Eventually.of_forall ?_)
    intro n ω
    simp only [dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

  have hlin : TendstoInMeasure μ
      (fun n ω => α n * ((n : ℝ)⁻¹ * (w n ⬝ᵥ
        linVec d hk.K (x n) pt c n (h n) ω))) atTop (fun _ => 0) := by
    simpa [μ, α, theorem1Alpha] using
      d.alpha_mul_linVec_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
  have hlin_neg : TendstoInMeasure μ
      (fun n ω => - (α n * ((n : ℝ)⁻¹ * (w n ⬝ᵥ
        linVec d hk.K (x n) pt c n (h n) ω)))) atTop (fun _ => 0) :=
    tendstoInMeasure_neg_zero hlin

  let N : ℝ := ((p + 1 : ℕ) : ℝ)
  let Cga : ℝ := N ^ 2 * C0 * Ca
  let C : ℝ := B * Cga
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hCga0 : 0 ≤ Cga := by
    dsimp [Cga]
    positivity
  have hC_nonneg : 0 ≤ C := mul_nonneg hB0 hCga0
  have hbase : TendstoInMeasure μ
      (fun n ω => α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ))
      atTop (fun _ => 0) := by
    simpa [μ, α, H, theorem1Alpha, theorem1H] using
      d.alpha_mul_hpow_mul_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hbias_order
        (g := fun _ => 1) (A := 1) zero_le_one
        (Eventually.of_forall (fun _ => by simp))
        (by simpa [μ, H, theorem1H] using hH)
  have hYga := tendstoInMeasure_const_mul_zero (μ := μ) C hbase
  have hGAterm : TendstoInMeasure μ
      (fun n ω => α n * (w n ⬝ᵥ
        ((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
          theorem1B d hk.K x pt c h n))) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_of_eventually_norm_le hYga ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos, hx_ev, hAinv, hw_bd]
      with n hn hhn hx hAin hwB
    intro ω
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow0 : 0 ≤ (h n) ^ (p + 1) := pow_nonneg hhn.le _
    have hH0 : 0 ≤ H n ω := norm_nonneg _
    have hGAnorm : ‖gramSample p hk.K n (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ = H n ω := rfl
    have hbhat_l1 : (∑ j : Fin (p + 1), |bhat n j|) ≤ N * C0 * Ca := by
      have hCan : (∑ k : Fin (p + 1), |a n k|) ≤ Ca := hCa (x n)
      have hAinn : ‖(d.Amat hk.K (x n) pt c)⁻¹‖ ≤ C0 := by
        simpa [amatInv] using hAin
      have h := d.l1_amatInv_mul_avec_le hk pt c hCan hAinn
      simpa [bhat, a, N] using h
    have hGA_l1 :
        (∑ j : Fin (p + 1),
          |((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
            bhat n) j|) ≤ Cga * H n ω := by
      calc
        (∑ j : Fin (p + 1),
            |((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
              bhat n) j|)
            ≤ N * ‖gramSample p hk.K n (h n) (x n) ω -
                d.Amat hk.K (x n) pt c‖ * (∑ j : Fin (p + 1), |bhat n j|) :=
              abs_mulVec_l1_le_norm_mul_l1 _ _
        _ = N * H n ω * (∑ j : Fin (p + 1), |bhat n j|) := by rw [hGAnorm]
        _ ≤ N * H n ω * (N * C0 * Ca) := by
              refine mul_le_mul_of_nonneg_left hbhat_l1 ?_
              exact mul_nonneg hN0 hH0
        _ = Cga * H n ω := by
              dsimp [Cga]
              ring
    have hdot : |w n ⬝ᵥ ((gramSample p hk.K n (h n) (x n) ω -
          d.Amat hk.K (x n) pt c) *ᵥ bhat n)| ≤ C * H n ω := by
      have hw_sum : (∑ k : Fin (p + 1), |w n k|) ≤ B := hB (x n) hx
      have hGAnonneg : 0 ≤ ∑ j : Fin (p + 1),
          |((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
            bhat n) j| :=
        Finset.sum_nonneg (fun j _ => abs_nonneg _)
      calc
        |w n ⬝ᵥ ((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
            bhat n)|
            ≤ (∑ k : Fin (p + 1), |w n k|) *
                (∑ j : Fin (p + 1),
                  |((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
                    bhat n) j|) :=
              abs_dotProduct_le_l1_mul_l1 _ _
        _ ≤ B * (Cga * H n ω) := by
              exact mul_le_mul hw_sum hGA_l1 hGAnonneg hB0
        _ = C * H n ω := by
              dsimp [C]
              ring
    have hgb_eq :
        (gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
            theorem1B d hk.K x pt c h n =
          (h n) ^ (p + 1) • ((gramSample p hk.K n (h n) (x n) ω -
            d.Amat hk.K (x n) pt c) *ᵥ bhat n) := by
      change (gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
          ((h n) ^ (p + 1) • ((d.Amat hk.K (x n) pt c)⁻¹ *ᵥ
            d.avec hk.K (x n) pt c)) =
        (h n) ^ (p + 1) • ((gramSample p hk.K n (h n) (x n) ω -
          d.Amat hk.K (x n) pt c) *ᵥ bhat n)
      rw [Matrix.mulVec_smul]
    have hbound_abs :
        |α n * (w n ⬝ᵥ
          ((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
            theorem1B d hk.K x pt c h n))| ≤
        |C * (α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ))| := by
      have hR0 : 0 ≤ C * (α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ)) := by
        exact mul_nonneg hC_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (hα0 n) hH0) hpow0) zero_le_one)
      calc
        |α n * (w n ⬝ᵥ
            ((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
              theorem1B d hk.K x pt c h n))|
            = α n * ((h n) ^ (p + 1) * |w n ⬝ᵥ
                ((gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c) *ᵥ
                  bhat n)|) := by
              rw [hgb_eq, dotProduct_smul, smul_eq_mul]
              rw [abs_mul, abs_mul, abs_of_nonneg (hα0 n), abs_of_nonneg hpow0]
        _ ≤ α n * ((h n) ^ (p + 1) * (C * H n ω)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hα0 n)
              exact mul_le_mul_of_nonneg_left hdot hpow0
        _ = C * (α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ)) := by ring
        _ = |C * (α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ))| := by
              rw [abs_of_nonneg hR0]
    simpa [Real.norm_eq_abs] using hbound_abs

  have hsum := tendstoInMeasure_add_zero (tendstoInMeasure_add_zero
    (tendstoInMeasure_add_zero hbs_dot hlin_neg) hli_dot) hu_dot
  have hsum' := tendstoInMeasure_sub_zero hsum hGAterm
  refine tendstoInMeasure_zero_congr_eventually hsum' (Eventually.of_forall ?_)
  intro n ω
  dsimp [theorem1UTerm, theorem1U, w, a]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

lemma DGP.alpha_mul_invTerm_tendsto_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hAinv : ∀ᶠ n : ℕ in atTop, ‖amatInv d hk.K (x n) pt c‖ ≤ C0)
    (hH : TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (theorem1H d hk.K x pt c h) atTop (fun _ => 0))
    (hbad : Tendsto (fun n => (sampleMeasure (densityMeasure d.f)).real
      {ω | ¬ GramInvGood d hk.K (gramSample p hk.K n (h n) (x n) ω)
        (x n) pt c C0}) atTop (𝓝 0)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun n ω => theorem1Alpha d hk.K x pt c h n *
        theorem1InvTerm d hk.K x pt c h n ω) atTop (fun _ => 0) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure μ :=
    sampleMeasure_isProbability (densityMeasure d.f)
  let α : ℕ → ℝ := theorem1Alpha d hk.K x pt c h
  let H : ℕ → SampleSpace → ℝ := theorem1H d hk.K x pt c h
  let w : ℕ → Fin (p + 1) → ℝ := fun n => densityWeight d hk.K (x n) pt c
  let a : ℕ → Fin (p + 1) → ℝ := fun n => d.avec hk.K (x n) pt c
  let bhat : ℕ → Fin (p + 1) → ℝ := fun n =>
    (d.Amat hk.K (x n) pt c)⁻¹ *ᵥ a n
  have hα0 : ∀ n, 0 ≤ α n := by
    intro n
    dsimp [α, theorem1Alpha]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hH' : TendstoInMeasure μ H atTop (fun _ => 0) := by
    simpa [μ, H, theorem1H] using hH
  obtain ⟨B, hB0, hB⟩ := d.exists_densityWeight_l1_bound hk pt c hc0 hc1
  obtain ⟨Ca, hCa0, hCa⟩ := DGP.exists_avec_l1_bound d hk pt c hc0 hc1
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hVlb : ∀ᶠ n : ℕ in atTop, mv ≤ d.varianceScalar hk.K (x n) pt c :=
    hx_ev.mono (fun n hn => hmv (x n) hn)

  let N : ℝ := ((p + 1 : ℕ) : ℝ)
  let Cga : ℝ := N ^ 2 * C0 * Ca
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hCga0 : 0 ≤ Cga := by
    dsimp [Cga]
    positivity

  let Tbs : Fin (p + 1) → ℕ → SampleSpace → ℝ := fun k n ω =>
    α n * H n ω * |bsVec d hk.K (x n) n (h n) ω k -
      (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k|
  let Tlin : Fin (p + 1) → ℕ → SampleSpace → ℝ := fun k n ω =>
    α n * H n ω * |linVec d hk.K (x n) pt c n (h n) ω k|
  let Tli : Fin (p + 1) → ℕ → SampleSpace → ℝ := fun k n ω =>
    α n * H n ω * |liVec d hk.K (x n) n (h n) ω k|
  let Tu : Fin (p + 1) → ℕ → SampleSpace → ℝ := fun k n ω =>
    α n * H n ω * |uStatResidual d hk.K (x n) pt c n (h n) ω k|
  let TGA : ℕ → SampleSpace → ℝ := fun n ω =>
    Cga * |α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ)| * H n ω
  let S : ℕ → SampleSpace → ℝ := fun n ω =>
    (∑ k : Fin (p + 1),
      (Tbs k n ω + Tlin k n ω + Tli k n ω + Tu k n ω)) + TGA n ω

  have hTbs : ∀ k : Fin (p + 1), TendstoInMeasure μ (Tbs k) atTop (fun _ => 0) := by
    intro k
    have hαX : TendstoInMeasure μ
        (fun n ω => α n * (bsVec d hk.K (x n) n (h n) ω k -
          (h n) ^ (p + 1) * d.avec hk.K (x n) pt c k)) atTop (fun _ => 0) := by
      simpa [μ, α, theorem1Alpha] using
        d.alpha_mul_bs_sub_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
          hnh2 hbias_order k
    simpa [Tbs] using
      tendstoInMeasure_zero_mul_abs_norm_of_alpha (μ := μ) (α := α) (H := H)
        hα0 hH' hαX

  have hTlin : ∀ k : Fin (p + 1), TendstoInMeasure μ (Tlin k) atTop (fun _ => 0) := by
    intro k
    have hLinh : TendstoInMeasure μ
        (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) *
          ‖gramSample p hk.K n (h n) (x n) ω - d.Amat hk.K (x n) pt c‖ *
          linVec d hk.K (x n) pt c n (h n) ω k) atTop (fun _ => 0) := by
      simpa [μ, H, theorem1H] using
        d.sqrt_n_div_h_norm_GsubA_linVec_tendsto_zero hk hp pt c hc0 hc1
          heval hh_pos hh_zero hnh2 k
    have hLinhScale := tendstoInMeasure_zero_inv_sqrt_mul (μ := μ)
      hmvpos hVlb hLinh
    have hLinhAlpha : TendstoInMeasure μ
        (fun n ω => α n * H n ω * linVec d hk.K (x n) pt c n (h n) ω k)
        atTop (fun _ => 0) := by
      refine tendstoInMeasure_zero_congr_eventually hLinhScale (Eventually.of_forall ?_)
      intro n ω
      dsimp [α, theorem1Alpha, H, theorem1H]
      rw [div_eq_mul_inv]
      ring
    have hLinhAlphaAbs := tendstoInMeasure_zero_abs hLinhAlpha
    refine tendstoInMeasure_zero_congr_eventually hLinhAlphaAbs (Eventually.of_forall ?_)
    intro n ω
    have hH0 : 0 ≤ H n ω := by
      dsimp [H, theorem1H]
      exact norm_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg (hα0 n), abs_of_nonneg hH0]

  have hTli : ∀ k : Fin (p + 1), TendstoInMeasure μ (Tli k) atTop (fun _ => 0) := by
    intro k
    have hαX : TendstoInMeasure μ
        (fun n ω => α n * liVec d hk.K (x n) n (h n) ω k) atTop (fun _ => 0) := by
      simpa [μ, α, theorem1Alpha] using
        d.alpha_mul_li_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
    simpa [Tli] using
      tendstoInMeasure_zero_mul_abs_norm_of_alpha (μ := μ) (α := α) (H := H)
        hα0 hH' hαX

  have hTu : ∀ k : Fin (p + 1), TendstoInMeasure μ (Tu k) atTop (fun _ => 0) := by
    intro k
    have hαX : TendstoInMeasure μ
        (fun n ω => α n * uStatResidual d hk.K (x n) pt c n (h n) ω k)
        atTop (fun _ => 0) := by
      simpa [μ, α, theorem1Alpha] using
        d.alpha_mul_uStat_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero hnh2 k
    simpa [Tu] using
      tendstoInMeasure_zero_mul_abs_norm_of_alpha (μ := μ) (α := α) (H := H)
        hα0 hH' hαX

  have hbase : TendstoInMeasure μ
      (fun n ω => α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ))
      atTop (fun _ => 0) := by
    simpa [μ, α, H, theorem1Alpha, theorem1H] using
      d.alpha_mul_hpow_mul_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hbias_order
        (g := fun _ => 1) (A := 1) zero_le_one
        (Eventually.of_forall (fun _ => by simp)) hH
  have hTGA : TendstoInMeasure μ TGA atTop (fun _ => 0) := by
    have hbaseAbs := tendstoInMeasure_zero_abs hbase
    have hC := tendstoInMeasure_const_mul_zero (μ := μ) Cga hbaseAbs
    simpa [TGA] using tendstoInMeasure_zero_mul_zero (μ := μ) hC hH'

  have hEach : ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))),
      TendstoInMeasure μ (fun n ω =>
        Tbs k n ω + Tlin k n ω + Tli k n ω + Tu k n ω)
        atTop (fun _ => 0) := by
    intro k _hk
    exact tendstoInMeasure_add_zero
      (tendstoInMeasure_add_zero
        (tendstoInMeasure_add_zero (hTbs k) (hTlin k)) (hTli k))
      (hTu k)
  have hS : TendstoInMeasure μ S atTop (fun _ => 0) := by
    have hSum := tendstoInMeasure_sum_zero (μ := μ)
      (Finset.univ : Finset (Fin (p + 1)))
      (X := fun k n ω => Tbs k n ω + Tlin k n ω + Tli k n ω + Tu k n ω) hEach
    simpa [S] using tendstoInMeasure_add_zero (μ := μ) hSum hTGA
  have hY : TendstoInMeasure μ (fun n ω => (2 * C0 ^ 2) * S n ω)
      atTop (fun _ => 0) :=
    tendstoInMeasure_const_mul_zero (μ := μ) (2 * C0 ^ 2) hS

  refine tendstoInMeasure_zero_of_good_abs_le hY hbad ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hh_pos, hx_ev, hAinv]
    with n hn1 hhn hx hAin
  intro ω hgood
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn1)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow0 : 0 ≤ (h n) ^ (p + 1) := pow_nonneg hhn.le _
  have hinv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hinv_le_one : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnR1
  have hc_nonneg : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr hinv_le_one
  have hc_abs_le : |1 - (n : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg hc_nonneg]
    linarith
  have hH0 : 0 ≤ H n ω := norm_nonneg _
  have hαH0 : 0 ≤ α n * H n ω := mul_nonneg (hα0 n) hH0
  let A := d.Amat hk.K (x n) pt c
  let G := gramSample p hk.K n (h n) (x n) ω
  let cvec : ℝ := 1 - (n : ℝ)⁻¹
  let bsRes : Fin (p + 1) → ℝ :=
    bsVec d hk.K (x n) n (h n) ω - (h n) ^ (p + 1) • a n
  let linv : Fin (p + 1) → ℝ :=
    linVec d hk.K (x n) pt c n (h n) ω
  let liv : Fin (p + 1) → ℝ :=
    liVec d hk.K (x n) n (h n) ω
  let ustatv : Fin (p + 1) → ℝ :=
    uStatResidual d hk.K (x n) pt c n (h n) ω
  let gav : Fin (p + 1) → ℝ := (G - A) *ᵥ bhat n
  have hVdecomp : theorem1V d hk.K x pt c h n ω =
      ((bsRes + cvec • linv) + liv) + ustatv -
        (h n) ^ (p + 1) • gav := by
    simpa [bsRes, cvec, linv, liv, ustatv, gav, A, G, bhat, a] using
      theorem1V_eq_residual_decomp (d := d) (hk := hk) (pt := pt) (c := c)
        (hc0 := hc0) (hc1 := hc1) (h := h) (x := x) (n := n) hx ω
  have hMnorm : ‖G⁻¹ - A⁻¹‖ ≤ 2 * C0 ^ 2 * H n ω := by
    simpa [G, A, amatInv, H, theorem1H] using hgood.2.1
  have hp1 : 1 < p + 1 := by omega
  have hR_l1 : (∑ i : Fin (p + 1),
      |((G⁻¹ - A⁻¹)ᵀ *ᵥ unitVec p 1) i|) ≤ 2 * C0 ^ 2 * H n ω :=
    (transpose_mulVec_unitVec_l1_le (G⁻¹ - A⁻¹) hp1).trans hMnorm
  have hInv_unc : |theorem1InvTerm d hk.K x pt c h n ω| ≤
      (2 * C0 ^ 2 * H n ω) *
        (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) := by
    have hl1_nonneg : 0 ≤ ∑ j : Fin (p + 1),
        |theorem1V d hk.K x pt c h n ω j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    calc
      |theorem1InvTerm d hk.K x pt c h n ω|
          = |(((G⁻¹ - A⁻¹)ᵀ *ᵥ unitVec p 1) ⬝ᵥ
              theorem1V d hk.K x pt c h n ω)| := by
                dsimp [theorem1InvTerm, G, A]
      _ ≤ (∑ i : Fin (p + 1),
            |((G⁻¹ - A⁻¹)ᵀ *ᵥ unitVec p 1) i|) *
            (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) :=
            abs_dotProduct_le_l1_mul_l1 _ _
      _ ≤ (2 * C0 ^ 2 * H n ω) *
            (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) :=
            mul_le_mul_of_nonneg_right hR_l1 hl1_nonneg

  have hbhat_l1 : (∑ j : Fin (p + 1), |bhat n j|) ≤ N * C0 * Ca := by
    have hCan : (∑ k : Fin (p + 1), |a n k|) ≤ Ca := hCa (x n)
    have hAinn : ‖(d.Amat hk.K (x n) pt c)⁻¹‖ ≤ C0 := by
      simpa [amatInv] using hAin
    have h := d.l1_amatInv_mul_avec_le hk pt c hCan hAinn
    simpa [bhat, a, N] using h
  have hGA_le : (∑ j : Fin (p + 1), |gav j|) ≤ Cga * H n ω := by
    have hGnorm : ‖G - A‖ = H n ω := rfl
    have hNcast : N = (p : ℝ) + 1 := by
      dsimp [N]
      push_cast
      ring
    calc
      (∑ j : Fin (p + 1), |gav j|)
          ≤ N * ‖G - A‖ * (∑ j : Fin (p + 1), |bhat n j|) := by
              simpa [gav, hNcast] using abs_mulVec_l1_le_norm_mul_l1 (G - A) (bhat n)
      _ = N * H n ω * (∑ j : Fin (p + 1), |bhat n j|) := by rw [hGnorm]
      _ ≤ N * H n ω * (N * C0 * Ca) := by
            refine mul_le_mul_of_nonneg_left hbhat_l1 ?_
            exact mul_nonneg hN0 hH0
      _ = Cga * H n ω := by
            dsimp [Cga]
            ring

  have hVsum : (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) ≤
      (∑ j : Fin (p + 1), |bsRes j|) +
        |cvec| * (∑ j : Fin (p + 1), |linv j|) +
        (∑ j : Fin (p + 1), |liv j|) +
        (∑ j : Fin (p + 1), |ustatv j|) +
        (h n) ^ (p + 1) * (Cga * H n ω) := by
    have h0 : (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) ≤
        (∑ j : Fin (p + 1), |(((bsRes + cvec • linv) + liv) + ustatv) j|) +
          (∑ j : Fin (p + 1), |((h n) ^ (p + 1) • gav) j|) := by
      rw [hVdecomp]
      exact sum_abs_sub_le _ _
    have h1 : (∑ j : Fin (p + 1), |(((bsRes + cvec • linv) + liv) + ustatv) j|) ≤
        (∑ j : Fin (p + 1), |((bsRes + cvec • linv) + liv) j|) +
          (∑ j : Fin (p + 1), |ustatv j|) :=
      sum_abs_add_le _ _
    have h2 : (∑ j : Fin (p + 1), |((bsRes + cvec • linv) + liv) j|) ≤
        (∑ j : Fin (p + 1), |(bsRes + cvec • linv) j|) +
          (∑ j : Fin (p + 1), |liv j|) :=
      sum_abs_add_le _ _
    have h3 : (∑ j : Fin (p + 1), |(bsRes + cvec • linv) j|) ≤
        (∑ j : Fin (p + 1), |bsRes j|) +
          |cvec| * (∑ j : Fin (p + 1), |linv j|) := by
      calc
        (∑ j : Fin (p + 1), |(bsRes + cvec • linv) j|)
            ≤ (∑ j : Fin (p + 1), |bsRes j|) +
                (∑ j : Fin (p + 1), |(cvec • linv) j|) := sum_abs_add_le _ _
        _ = (∑ j : Fin (p + 1), |bsRes j|) +
              |cvec| * (∑ j : Fin (p + 1), |linv j|) := by rw [sum_abs_smul]
    have hpowl1 : (∑ j : Fin (p + 1), |((h n) ^ (p + 1) • gav) j|) =
        (h n) ^ (p + 1) * (∑ j : Fin (p + 1), |gav j|) := by
      rw [sum_abs_smul, abs_of_nonneg hpow0]
    have hpowGA : (h n) ^ (p + 1) * (∑ j : Fin (p + 1), |gav j|) ≤
        (h n) ^ (p + 1) * (Cga * H n ω) :=
      mul_le_mul_of_nonneg_left hGA_le hpow0
    linarith

  have hTbs_eq : α n * H n ω * (∑ j : Fin (p + 1), |bsRes j|) =
      ∑ k : Fin (p + 1), Tbs k n ω := by
    dsimp [bsRes, Tbs]
    rw [Finset.mul_sum]
  have hTlin_eq : α n * H n ω *
      (|cvec| * (∑ j : Fin (p + 1), |linv j|)) =
      |cvec| * (∑ k : Fin (p + 1), Tlin k n ω) := by
    calc
      α n * H n ω * (|cvec| * (∑ j : Fin (p + 1), |linv j|))
          = |cvec| * (α n * H n ω * (∑ j : Fin (p + 1), |linv j|)) := by ring
      _ = |cvec| * (∑ k : Fin (p + 1), Tlin k n ω) := by
            congr 1
            dsimp [Tlin]
            rw [Finset.mul_sum]
  have hTli_eq : α n * H n ω * (∑ j : Fin (p + 1), |liv j|) =
      ∑ k : Fin (p + 1), Tli k n ω := by
    dsimp [liv, Tli]
    rw [Finset.mul_sum]
  have hTu_eq : α n * H n ω * (∑ j : Fin (p + 1), |ustatv j|) =
      ∑ k : Fin (p + 1), Tu k n ω := by
    dsimp [ustatv, Tu]
    rw [Finset.mul_sum]
  have hTGA_eq : α n * H n ω *
      ((h n) ^ (p + 1) * (Cga * H n ω)) = TGA n ω := by
    have hbase_nonneg : 0 ≤ α n * H n ω * (h n) ^ (p + 1) * (1 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hα0 n) hH0) hpow0) zero_le_one
    dsimp [TGA]
    rw [abs_of_nonneg hbase_nonneg]
    ring

  have hTlin_nonneg : ∀ k : Fin (p + 1), 0 ≤ Tlin k n ω := fun k =>
    mul_nonneg (mul_nonneg (hα0 n) hH0) (abs_nonneg _)
  have hTlin_sum_nonneg : 0 ≤ ∑ k : Fin (p + 1), Tlin k n ω :=
    Finset.sum_nonneg (fun k _ => hTlin_nonneg k)
  have hTlin_le : |cvec| * (∑ k : Fin (p + 1), Tlin k n ω) ≤
      ∑ k : Fin (p + 1), Tlin k n ω := by
    simpa using mul_le_mul_of_nonneg_right hc_abs_le hTlin_sum_nonneg
  have hS_bound : α n * H n ω *
      (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|) ≤ S n ω := by
    have hVscaled := mul_le_mul_of_nonneg_left hVsum hαH0
    have hExpanded : α n * H n ω *
        ((∑ j : Fin (p + 1), |bsRes j|) +
          |cvec| * (∑ j : Fin (p + 1), |linv j|) +
          (∑ j : Fin (p + 1), |liv j|) +
          (∑ j : Fin (p + 1), |ustatv j|) +
          (h n) ^ (p + 1) * (Cga * H n ω)) =
        (∑ k : Fin (p + 1), Tbs k n ω) +
          |cvec| * (∑ k : Fin (p + 1), Tlin k n ω) +
          (∑ k : Fin (p + 1), Tli k n ω) +
          (∑ k : Fin (p + 1), Tu k n ω) + TGA n ω := by
      calc
        α n * H n ω *
            ((∑ j : Fin (p + 1), |bsRes j|) +
              |cvec| * (∑ j : Fin (p + 1), |linv j|) +
              (∑ j : Fin (p + 1), |liv j|) +
              (∑ j : Fin (p + 1), |ustatv j|) +
              (h n) ^ (p + 1) * (Cga * H n ω))
            = α n * H n ω * (∑ j : Fin (p + 1), |bsRes j|) +
              α n * H n ω * (|cvec| * (∑ j : Fin (p + 1), |linv j|)) +
              α n * H n ω * (∑ j : Fin (p + 1), |liv j|) +
              α n * H n ω * (∑ j : Fin (p + 1), |ustatv j|) +
              α n * H n ω * ((h n) ^ (p + 1) * (Cga * H n ω)) := by ring
        _ = (∑ k : Fin (p + 1), Tbs k n ω) +
              |cvec| * (∑ k : Fin (p + 1), Tlin k n ω) +
              (∑ k : Fin (p + 1), Tli k n ω) +
              (∑ k : Fin (p + 1), Tu k n ω) + TGA n ω := by
            rw [hTbs_eq, hTlin_eq, hTli_eq, hTu_eq, hTGA_eq]
    have hSeq : S n ω =
        (∑ k : Fin (p + 1), Tbs k n ω) +
          (∑ k : Fin (p + 1), Tlin k n ω) +
          (∑ k : Fin (p + 1), Tli k n ω) +
          (∑ k : Fin (p + 1), Tu k n ω) + TGA n ω := by
      dsimp [S]
      simp only [Finset.sum_add_distrib]
    rw [hExpanded] at hVscaled
    rw [hSeq]
    linarith

  have hInv_scaled : |α n * theorem1InvTerm d hk.K x pt c h n ω| ≤
      (2 * C0 ^ 2) * S n ω := by
    calc
      |α n * theorem1InvTerm d hk.K x pt c h n ω|
          = α n * |theorem1InvTerm d hk.K x pt c h n ω| := by
              rw [abs_mul, abs_of_nonneg (hα0 n)]
      _ ≤ α n * ((2 * C0 ^ 2 * H n ω) *
            (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|)) :=
            mul_le_mul_of_nonneg_left hInv_unc (hα0 n)
      _ = (2 * C0 ^ 2) * (α n * H n ω *
            (∑ j : Fin (p + 1), |theorem1V d hk.K x pt c h n ω j|)) := by ring
      _ ≤ (2 * C0 ^ 2) * S n ω :=
            mul_le_mul_of_nonneg_left hS_bound (by positivity)

  have hS_nonneg : 0 ≤ S n ω := by
    have hTbs0 : ∀ k, 0 ≤ Tbs k n ω := fun k =>
      mul_nonneg (mul_nonneg (hα0 n) hH0) (abs_nonneg _)
    have hTli0 : ∀ k, 0 ≤ Tli k n ω := fun k =>
      mul_nonneg (mul_nonneg (hα0 n) hH0) (abs_nonneg _)
    have hTu0 : ∀ k, 0 ≤ Tu k n ω := fun k =>
      mul_nonneg (mul_nonneg (hα0 n) hH0) (abs_nonneg _)
    have hSum0 : 0 ≤ ∑ k : Fin (p + 1),
        (Tbs k n ω + Tlin k n ω + Tli k n ω + Tu k n ω) :=
      Finset.sum_nonneg (fun k _ =>
        add_nonneg (add_nonneg (add_nonneg (hTbs0 k) (hTlin_nonneg k)) (hTli0 k))
          (hTu0 k))
    have hTGA0 : 0 ≤ TGA n ω :=
      mul_nonneg (mul_nonneg hCga0 (abs_nonneg _)) hH0
    simpa [S] using add_nonneg hSum0 hTGA0
  have hY_nonneg : 0 ≤ (2 * C0 ^ 2) * S n ω :=
    mul_nonneg (by positivity) hS_nonneg
  simpa [abs_of_nonneg hY_nonneg] using hInv_scaled

theorem theorem1_distributional_approximation {p : ℕ} (d : DGP p) (hk : Kernel)
    (hp : 1 ≤ p) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb) :
    TendstoInDistribution
      (fun n ω =>
        (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
          (h n) ^ p * d.biasScalar hk.K (x n) pt c) /
        Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c))
      atTop standardNormal (sampleMeasure (densityMeasure d.f)) := by
  let μ := sampleMeasure (densityMeasure d.f)
  haveI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  haveI : IsProbabilityMeasure μ :=
    sampleMeasure_isProbability (densityMeasure d.f)
  let Y : ℕ → SampleSpace → ℝ := fun (n : ℕ) ω =>
    (densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
      (h n) ^ p * d.biasScalar hk.K (x n) pt c) /
      Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c)
  let X : ℕ → SampleSpace → ℝ := fun (n : ℕ) ω =>
    ((densityWeight d hk.K (x n) pt c ⬝ᵥ
        linVec d hk.K (x n) pt c n (h n) ω) / h n) /
      Real.sqrt (((n : ℝ) * h n)⁻¹ * d.varianceScalar hk.K (x n) pt c)
  let α : ℕ → ℝ := theorem1Alpha d hk.K x pt c h

  have hclt : TendstoInDistribution X atTop standardNormal μ := by
    simpa [X, μ] using
      d.linear_influence_clt hk hp pt c hc0 hc1 heval hh_pos hh_zero hnh2

  obtain ⟨C0, hC0, hAinv⟩ :=
    d.exists_uniform_Amat_inv_norm_bound hk hp pt c hc0 hc1 heval hh_pos
  let ns : ℕ → ℕ := fun n => if n = 0 then 1 else n
  have hns_pos : ∀ n, 0 < ns n := by
    intro n
    by_cases hn : n = 0
    · simp [ns, hn]
    · simpa [ns, hn] using Nat.pos_of_ne_zero hn
  have hns_eq : ∀ᶠ n : ℕ in atTop, ns n = n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [ns, Nat.ne_of_gt hn]
  have hns_nh2 : Tendsto (fun n : ℕ => (ns n : ℝ) * (h n) ^ 2) atTop atTop := by
    refine hnh2.congr' ?_
    filter_upwards [hns_eq] with n hn
    rw [hn]

  have hGA_ns := d.gramSample_sub_Amat_tendstoInMeasure_zero hk hp pt c hc0 hc1
    heval hns_pos hh_pos hh_zero hns_nh2
  have hH_ns : TendstoInMeasure μ
      (fun n ω => ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_norm hGA_ns
  have hH : TendstoInMeasure μ (theorem1H d hk.K x pt c h) atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hH_ns ?_
    filter_upwards [hns_eq] with n hn
    intro ω
    simp [theorem1H, hn]
  have hbad_ns := d.gramSample_inv_badProb_tendsto_zero hk hp pt c hc0 hc1
    heval hns_pos hh_pos hh_zero hns_nh2 hC0 hAinv
  have hbad : Tendsto (fun n => μ.real
      {ω | ¬ GramInvGood d hk.K (gramSample p hk.K n (h n) (x n) ω)
        (x n) pt c C0}) atTop (𝓝 0) := by
    refine hbad_ns.congr' ?_
    filter_upwards [hns_eq] with n hn
    simp [μ, hn]

  have hU := d.alpha_mul_UTerm_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
    hnh2 hbias_order hC0 hAinv hH
  have hInv := d.alpha_mul_invTerm_tendsto_zero hk hp pt c hc0 hc1 heval hh_pos hh_zero
    hnh2 hbias_order hC0 hAinv hH hbad
  have hSum := tendstoInMeasure_add_zero (μ := μ) hU hInv
  have hDecomp : TendstoInMeasure μ
      (fun n ω => α n *
        (theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω))
      atTop (fun _ => 0) := by
    refine tendstoInMeasure_zero_congr_eventually hSum (Eventually.of_forall ?_)
    intro n ω
    dsimp [α]
    ring

  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  have hVpos : ∀ᶠ n : ℕ in atTop, 0 < d.varianceScalar hk.K (x n) pt c := by
    filter_upwards [hx_ev] with n hn
    exact lt_of_lt_of_le hmvpos (hmv (x n) hn)

  have hbadUnit : Tendsto (fun n => μ.real
      {ω | ¬ IsUnit (gramSample p hk.K n (h n) (x n) ω)}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
    filter_upwards with n
    refine measureReal_mono ?_
    intro ω hω hgood
    exact hω hgood.1

  have hUnitEq : ∀ᶠ n : ℕ in atTop, ∀ ω,
      IsUnit (gramSample p hk.K n (h n) (x n) ω) →
        Y n ω - X n ω = α n *
          (theorem1UTerm d hk.K x pt c h n ω + theorem1InvTerm d hk.K x pt c h n ω) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hh_pos, hx_ev, hVpos]
      with n hn hhn hx hVp
    intro ω hG
    simpa [Y, X, α] using
      theorem1_normalized_sub_eq d hk hp pt c hc0 hc1 hn hhn hx hVp ω hG

  have hDiff : TendstoInMeasure μ (fun n ω => Y n ω - X n ω)
      atTop (fun _ => 0) :=
    tendstoInMeasure_zero_of_eventually_eq_on_good hDecomp hbadUnit hUnitEq

  have hYmeas : ∀ n, AEMeasurable (Y n) μ := by
    intro n
    dsimp [Y]
    have hdens : Measurable
        (fun ω : SampleSpace => densityEstimator p hk.K n (h n) (x n) ω) :=
      measurable_densityEstimator hk n (h n) (x n)
    have hnum : Measurable (fun ω : SampleSpace =>
        densityEstimator p hk.K n (h n) (x n) ω - d.f (x n) -
          (h n) ^ p * d.biasScalar hk.K (x n) pt c) :=
      (hdens.sub measurable_const).sub measurable_const
    exact (hnum.div_const _).aemeasurable

  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub
    (X := X) (Y := Y) standardNormal hclt hDiff hYmeas

end

end LocalPolyDensity
