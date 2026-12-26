import Mathlib

set_option maxHeartbeats 3000000

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology ENNReal BigOperators Matrix.Norms.Elementwise

noncomputable section

namespace LocalPolynomialDensity

abbrev Coordinate (p : ℕ) := Fin (p + 2)
abbrev Coefficients (p : ℕ) := Coordinate p → ℝ

def basisValue {p : ℕ} (u : ℝ) : Coefficients p := fun j => u ^ (j : ℕ)

def below (t z : ℝ) : ℝ := if z ≤ t then 1 else 0

def sampleMean (n : ℕ) (g : Fin n → ℝ) : ℝ := (∑ i, g i) / n

def empiricalCDF (n : ℕ) (z : Fin n → ℝ) (t : ℝ) : ℝ :=
  sampleMean n (fun i => below t (z i))

def scaledPoint (x h t : ℝ) : ℝ := (t - x) / h

def weight (K : ℝ → ℝ) (x h t : ℝ) : ℝ := K (scaledPoint x h t) / h

def design {p : ℕ} (K : ℝ → ℝ) (x h : ℝ) {n : ℕ} (z : Fin n → ℝ) :
    Matrix (Coordinate p) (Coordinate p) ℝ :=
  fun j k => sampleMean n (fun i => weight K x h (z i) *
    basisValue (scaledPoint x h (z i)) j * basisValue (scaledPoint x h (z i)) k)

def empiricalMoment {p : ℕ} (K : ℝ → ℝ) (x h : ℝ) {n : ℕ} (z : Fin n → ℝ)
    (Y : Fin n → ℝ) : Coefficients p :=
  fun j => sampleMean n (fun i => weight K x h (z i) *
    basisValue (scaledPoint x h (z i)) j * Y i)

def scaledFit {p : ℕ} (K : ℝ → ℝ) (x h : ℝ) {n : ℕ} (z : Fin n → ℝ) :
    Coefficients p :=
  (design K x h z)⁻¹ *ᵥ empiricalMoment K x h z (fun i => empiricalCDF n z (z i))

/-- The coefficient of the first power in the original, unscaled coordinates. -/
def densityEstimate (p : ℕ) (K : ℝ → ℝ) (x h : ℝ) {n : ℕ}
    (z : Fin n → ℝ) : ℝ := scaledFit K x h z (1 : Coordinate p) / h

def objective {p n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (z : Fin n → ℝ)
    (Y : Fin n → ℝ) (b : Coefficients p) : ℝ :=
  ∑ i, weight K x h (z i) * (Y i - basisValue (scaledPoint x h (z i)) ⬝ᵥ b) ^ 2

theorem design_mulVec {p n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (z : Fin n → ℝ)
    (b : Coefficients p) :
    design K x h z *ᵥ b =
      empiricalMoment K x h z (fun i => basisValue (scaledPoint x h (z i)) ⬝ᵥ b) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, design, empiricalMoment, sampleMean,
    div_eq_mul_inv]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The fitted coefficient is an argmin on the event of an invertible design. -/
theorem fit_minimizes {p n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (z : Fin n → ℝ)
    (hK : ∀ t, 0 ≤ K t) (hh : 0 < h) (hn : 0 < n)
    (hdet : IsUnit (design (p := p) K x h z).det) (b : Coefficients p) :
    objective K x h z (fun i => empiricalCDF n z (z i)) (scaledFit (p := p) K x h z) ≤
      objective K x h z (fun i => empiricalCDF n z (z i)) b := by
  let Y := fun i => empiricalCDF n z (z i)
  let c : Coefficients p := scaledFit K x h z
  have normal : design K x h z *ᵥ c = empiricalMoment K x h z Y := by
    dsimp [c, scaledFit, Y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [design_mulVec] at normal
  let r := fun i => basisValue (p := p) (scaledPoint x h (z i))
  let w := fun i => weight K x h (z i)
  have cross (j : Coordinate p) :
      ∑ i, w i * r i j * (Y i - r i ⬝ᵥ c) = 0 := by
    have hj := congrFun normal j
    change (∑ i, w i * r i j * (r i ⬝ᵥ c)) / (n : ℝ) =
      (∑ i, w i * r i j * Y i) / (n : ℝ) at hj
    have hsum := (div_left_inj' (by exact_mod_cast (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0)).mp hj
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have cross' : ∑ i, w i * (Y i - r i ⬝ᵥ c) * (r i ⬝ᵥ (b - c)) = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, w i * r i j * (Y i - r i ⬝ᵥ c)) * (b - c) j := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun i _ => by simp only [dotProduct]; ring))
      _ = 0 := by simp [cross]
  change (∑ i, w i * (Y i - r i ⬝ᵥ c) ^ 2) ≤ ∑ i, w i * (Y i - r i ⬝ᵥ b) ^ 2
  have hd (i : Fin n) : r i ⬝ᵥ b = r i ⬝ᵥ c + r i ⬝ᵥ (b - c) := by
    rw [dotProduct_sub]
    ring
  have hidentity (i : Fin n) :
      w i * (Y i - r i ⬝ᵥ b) ^ 2 =
        w i * (Y i - r i ⬝ᵥ c) ^ 2 + w i * (r i ⬝ᵥ (b - c)) ^ 2 -
          2 * (w i * (Y i - r i ⬝ᵥ c) * (r i ⬝ᵥ (b - c))) := by
    rw [hd]
    ring
  simp_rw [hidentity, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    cross', mul_zero, sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (div_nonneg (hK _) hh.le) (sq_nonneg _)))

section Decomposition

variable {n : ℕ}

def offDiagonal (g : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j

theorem offDiagonal_projection (g : Fin n → ℝ) :
    offDiagonal (fun _ j => g j) = ((n : ℝ) - 1) * ∑ j, g j := by
  unfold offDiagonal
  calc
    _ = ∑ i : Fin n, ((∑ j, g j) - g i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eq_sub_iff_add_eq]
      exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
    _ = _ := by simp [Finset.sum_sub_distrib, sub_mul]

/-- The exact diagonal and ordered-pair decomposition of the empirical-CDF noise. -/
theorem edf_decomposition (hn : 0 < n) (z : Fin n → ℝ)
    (w : ℝ → ℝ) (F : ℝ → ℝ) (projection : ℝ → ℝ) :
    sampleMean n (fun i => w (z i) * (empiricalCDF n z (z i) - F (z i))) =
        (1 - 1 / (n : ℝ)) * sampleMean n (fun j => projection (z j)) +
        (∑ i, w (z i) * (1 - F (z i))) / (n : ℝ) ^ 2 +
        offDiagonal (fun i j =>
          w (z i) * (below (z i) (z j) - F (z i)) - projection (z j)) /
            (n : ℝ) ^ 2 := by
  let g := fun i j : Fin n => w (z i) * (below (z i) (z j) - F (z i))
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmean (i : Fin n) :
      w (z i) * (empiricalCDF n z (z i) - F (z i)) =
        (∑ j, g i j) / (n : ℝ) := by
    simp [g, empiricalCDF, sampleMean, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  have hsplit : (∑ i, ∑ j, g i j) =
      offDiagonal g + ∑ i, w (z i) * (1 - F (z i)) := by
    rw [offDiagonal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = _ + w (z i) * (1 - F (z i))
    simpa [g, below] using (Finset.sum_erase_add Finset.univ (g i) i
      (Finset.mem_univ i)).symm
  have hsub : offDiagonal (fun i j => g i j - projection (z j)) =
      offDiagonal g - offDiagonal (fun _ j => projection (z j)) := by
    simp [offDiagonal, Finset.sum_sub_distrib]
  change _ = _ + _ + offDiagonal (fun i j => g i j - projection (z j)) / _
  simp only [sampleMean, hmean, ← Finset.sum_div, hsplit, hsub, offDiagonal_projection]
  field_simp
  ring

end Decomposition


section Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {P : Measure Ω} [IsProbabilityMeasure P]

def EpsSmall (P : Measure Ω) (Z : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure P Z atTop (fun _ => 0)

def distributionConverges (P : Measure Ω) (Z : ℕ → Ω → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ y : ℝ, Tendsto (fun n => P.real {ω | Z n ω ≤ y}) atTop (𝓝 (ν.real (Iic y)))

theorem bounded_memLp (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ a, |g a| ≤ C) :
    MemLp g 2 μ :=
  (memLp_top_of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)).mono_exponent le_top

theorem small_of_secondMoment {Z : ℕ → Ω → ℝ} (hmZ : ∀ n, Measurable (Z n)) (hZ : ∀ n, MemLp (Z n) 2 P)
    (hm : Tendsto (fun n => ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    EpsSmall P Z := by
  rw [EpsSmall, tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hbound (n : ℕ) :
      P.real {ω | ε ≤ ‖Z n ω - (fun _ => (0 : ℝ)) ω‖} ≤
        (∫ ω, (Z n ω) ^ 2 ∂P) / ε ^ 2 := by
    let g := fun ω => (Z n ω) ^ 2
    let s := {ω | ε ≤ ‖Z n ω - (fun _ => (0 : ℝ)) ω‖}
    have hs : MeasurableSet s := by
      exact measurableSet_le measurable_const ((hmZ n).sub measurable_const).norm
    have hg : Integrable g P := (hZ n).integrable_sq
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    calc
      _ = ∫ _ in s, ε ^ 2 ∂P := by simp [s, Measure.real, Measure.restrict_apply, mul_comm]
      _ ≤ ∫ ω in s, g ω ∂P := by
        apply setIntegral_mono_on (integrable_const _) hg.integrableOn hs
        intro ω hω
        have hh : ε ≤ |Z n ω| := by simpa [s, Real.norm_eq_abs] using hω
        change ε ^ 2 ≤ Z n ω ^ 2
        rw [← sq_abs (Z n ω)]
        exact pow_le_pow_left₀ hε.le hh 2
      _ ≤ ∫ ω, g ω ∂P :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _)) hg
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound ?_
  simpa using hm.div_const (ε ^ 2)

theorem expectation_of_iid {X : ℕ → Ω → α} {ν : Measure α}
    (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν) (g : α → ℝ)
    (hg : Measurable g) (i : ℕ) :
    ∫ ω, g (X i ω) ∂P = ∫ a, g a ∂ν := by
  rw [← hlaw i, integral_map (hm i).aemeasurable hg.aestronglyMeasurable]

theorem mean_secondMoment {X : ℕ → Ω → α} {ν : Measure α}
    (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν)
    (hi : iIndepFun X P) (n : ℕ) (hn : 0 < n) (g : α → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : ∀ a, |g a| ≤ C) (hc : ∫ a, g a ∂ν = 0) :
    ∫ ω, (sampleMean n (fun i => g (X i ω))) ^ 2 ∂P =
      (∫ a, (g a) ^ 2 ∂ν) / n := by
  let Z : Fin n → Ω → ℝ := fun i ω => g (X i ω)
  have hZ (i : Fin n) : MemLp (Z i) 2 P :=
    bounded_memLp _ _ (hg.comp (hm _)) C (fun _ => hC _)
  have hzero (i : Fin n) : ∫ ω, Z i ω ∂P = 0 :=
    (expectation_of_iid hm hlaw g hg i).trans hc
  have hsum : ∫ ω, ∑ i, Z i ω ∂P = 0 := by
    rw [integral_finset_sum _ (fun i _ => (hZ i).integrable (by norm_num))]
    simp [hzero]
  have hind {i j : Fin n} (hij : i ≠ j) : Z i ⟂ᵢ[P] Z j :=
    (hi.indepFun (fun h => hij (Fin.ext h))).comp hg hg
  have hvar := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hZ i)
    (fun i _ j _ hij => hind hij)
  have hmsum : AEMeasurable (fun ω => ∑ i, Z i ω) P :=
    (Finset.measurable_sum (Finset.univ : Finset (Fin n))
      (fun i _ => hg.comp (hm i))).aemeasurable
  have heq : (∑ i, Z i) = fun ω => ∑ i, Z i ω := funext (fun _ => Finset.sum_apply _ _ _)
  rw [heq] at hvar
  rw [variance_eq_integral hmsum, hsum] at hvar
  have hv (i : Fin n) : Var[Z i; P] = ∫ ω, (Z i ω) ^ 2 ∂P := by
    rw [variance_eq_integral (hZ i).1.aemeasurable, hzero]
    simp
  simp_rw [sub_zero, hv] at hvar
  dsimp only [Z] at hvar
  simp_rw [expectation_of_iid hm hlaw (fun a => (g a) ^ 2) (hg.pow_const 2)] at hvar
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
  change (∫ ω, ((∑ i, Z i ω) / (n : ℝ)) ^ 2 ∂P) = _
  dsimp only [Z]
  simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
  rw [hvar]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

end Probability

section KernelMoments

def kernelWindow (L U x h : ℝ) : Set ℝ :=
  Icc (-1) 1 ∩ {u | x + h * u ∈ Icc L U}

def gram {p : ℕ} (s : Set ℝ) (K : ℝ → ℝ) (f : ℝ) :
    Matrix (Coordinate p) (Coordinate p) ℝ :=
  fun i j => f * ∫ u in s, basisValue u i * basisValue u j * K u

def biasMoment {p : ℕ} (s : Set ℝ) (K : ℝ → ℝ) (f derivative : ℝ) :
    Coefficients p :=
  fun i => f * (derivative / ((p + 2).factorial : ℝ)) *
    ∫ u in s, u ^ (p + 2) * basisValue u i * K u

def covarianceMoment {p : ℕ} (s : Set ℝ) (K : ℝ → ℝ) (f : ℝ) :
    Matrix (Coordinate p) (Coordinate p) ℝ :=
  fun i j => f ^ 3 * ∫ u in s, ∫ v in s,
    min u v * basisValue u i * basisValue v j * K u * K v

def leadingBias (p : ℕ) (s : Set ℝ) (K : ℝ → ℝ) (f derivative : ℝ) : ℝ :=
  ((gram (p := p) s K f)⁻¹ *ᵥ biasMoment s K f derivative) 1

def leadingVariance (p : ℕ) (s : Set ℝ) (K : ℝ → ℝ) (f : ℝ) : ℝ :=
  let A : Matrix (Coordinate p) (Coordinate p) ℝ := gram s K f
  let V : Matrix (Coordinate p) (Coordinate p) ℝ := A⁻¹ * covarianceMoment s K f * A⁻¹
  V 1 1

theorem gram_transpose {p : ℕ} (s : Set ℝ) (K : ℝ → ℝ) (f : ℝ) :
    (gram (p := p) s K f)ᵀ = gram s K f := by
  ext i j
  simp only [transpose_apply, gram]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun _ => by ring))

theorem kernelWindow_eventually {L U x : ℝ} (hLU : L < U)
    (hx : x ∈ Icc L U) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (ht : Tendsto h atTop (𝓝 0)) :
    ∃ l r : ℝ, l < r ∧ -1 ≤ l ∧ r ≤ 1 ∧ l ≤ 0 ∧ 0 ≤ r ∧
      (l = -1 ∨ r = 1) ∧ ∀ᶠ n in atTop, kernelWindow L U x (h n) = Icc l r := by
  obtain ⟨hL, hU⟩ := hx
  rcases hL.eq_or_lt with rfl | hL
  · refine ⟨0, 1, by norm_num, by norm_num, le_rfl, le_rfl, by norm_num, Or.inr rfl, ?_⟩
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hLU)] with n hn
    ext u
    change ((-1 ≤ u ∧ u ≤ 1) ∧ L ≤ L + h n * u ∧ L + h n * u ≤ U) ↔
      (0 ≤ u ∧ u ≤ 1)
    constructor
    · rintro ⟨⟨_, hu⟩, hf, _⟩
      exact ⟨nonneg_of_mul_nonneg_right (by linarith) (hh n), hu⟩
    · rintro ⟨hu, hu'⟩
      refine ⟨⟨by linarith, hu'⟩, ?_, ?_⟩
      · linarith [mul_nonneg (hh n).le hu]
      · linarith [mul_le_mul_of_nonneg_left hu' (hh n).le]
  rcases hU.eq_or_lt with rfl | hU
  · refine ⟨-1, 0, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl, Or.inl rfl, ?_⟩
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hL)] with n hn
    ext u
    change ((-1 ≤ u ∧ u ≤ 1) ∧ L ≤ x + h n * u ∧ x + h n * u ≤ x) ↔
      (-1 ≤ u ∧ u ≤ 0)
    constructor
    · rintro ⟨⟨hu, _⟩, _, hf⟩
      exact ⟨hu, nonpos_of_mul_nonpos_right (by linarith) (hh n)⟩
    · rintro ⟨hu, hu'⟩
      refine ⟨⟨hu, by linarith⟩, ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hu (hh n).le]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (hh n).le hu']
  · refine ⟨-1, 1, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, Or.inl rfl, ?_⟩
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hL),
      ht.eventually_lt_const (sub_pos.mpr hU)] with n hn hm
    ext u
    change ((-1 ≤ u ∧ u ≤ 1) ∧ L ≤ x + h n * u ∧ x + h n * u ≤ U) ↔
      (-1 ≤ u ∧ u ≤ 1)
    refine ⟨And.left, fun hu => ⟨hu, ?_, ?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_left hu.1 (hh n).le]
    · linarith [mul_le_mul_of_nonneg_left hu.2 (hh n).le]

end KernelMoments

section Projection

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem measurable_below : Measurable (fun z : ℝ × ℝ => below z.1 z.2) := by
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const

theorem below_abs_le (t z : ℝ) : |below t z| ≤ 1 := by
  unfold below
  split <;> simp

theorem below_expectation (t : ℝ) :
    ∫ z, below t z ∂ν = cdf ν t := by
  have h : (fun z => below t z) = (Iic t).indicator (fun _ => (1 : ℝ)) := by
    funext z
    simp [below, indicator_apply]
  rw [h, integral_indicator_const _ measurableSet_Iic, cdf_eq_real]
  simp

theorem cdf_bounds (t : ℝ) : 0 ≤ cdf ν t ∧ cdf ν t ≤ 1 := by
  rw [cdf_eq_real]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using (measureReal_mono (μ := ν) (subset_univ (Iic t)))

def orderedKernel (ν : Measure ℝ) (w : ℝ → ℝ) (t z : ℝ) : ℝ :=
  w t * (below t z - cdf ν t)

def linearProjection (ν : Measure ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ t, orderedKernel ν w t z ∂ν

def degenerateKernel (ν : Measure ℝ) (w : ℝ → ℝ) (t z : ℝ) : ℝ :=
  orderedKernel ν w t z - linearProjection ν w z

theorem measurable_orderedKernel (w : ℝ → ℝ) (hw : Measurable w) :
    Measurable (fun z : ℝ × ℝ => orderedKernel ν w z.1 z.2) :=
  (hw.comp measurable_fst).mul
    (measurable_below.sub ((cdf ν).mono.measurable.comp measurable_fst))

theorem orderedKernel_bound (w : ℝ → ℝ) (t z : ℝ) :
    |orderedKernel ν w t z| ≤ |w t| := by
  rw [orderedKernel, abs_mul]
  conv_rhs => rw [← mul_one |w t|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h₀, h₁⟩ := cdf_bounds (ν := ν) t
  unfold below
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem orderedKernel_right_mean (w : ℝ → ℝ) (t : ℝ) :
    ∫ z, orderedKernel ν w t z ∂ν = 0 := by
  have hmeas : Measurable (fun z => below t z) :=
    measurable_below.comp (measurable_const.prodMk measurable_id)
  simp_rw [orderedKernel]
  rw [integral_const_mul, integral_sub, below_expectation]
  · simp
  · exact Integrable.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ (below_abs_le t))
  · exact integrable_const _

theorem projection_zero_mean (w : ℝ → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ t, |w t| ≤ C) :
    ∫ z, linearProjection ν w z ∂ν = 0 := by
  have hm := measurable_orderedKernel (ν := ν) w hw
  have hi : Integrable (fun z : ℝ × ℝ => orderedKernel ν w z.1 z.2) (ν.prod ν) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ (fun z => (orderedKernel_bound w z.1 z.2).trans (hC _)))
  unfold linearProjection
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  simp only [orderedKernel_right_mean, integral_zero]

theorem degenerateKernel_left_mean (w : ℝ → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ t, |w t| ≤ C) (z : ℝ) :
    ∫ t, degenerateKernel ν w t z ∂ν = 0 := by
  simp_rw [degenerateKernel]
  rw [integral_sub]
  · simp [linearProjection]
  · exact Integrable.of_bound
      ((measurable_orderedKernel (ν := ν) w hw).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (ae_of_all _ (fun t => (orderedKernel_bound w t z).trans (hC t)))
  · exact integrable_const _

theorem degenerateKernel_right_mean (w : ℝ → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ t, |w t| ≤ C) (t : ℝ) :
    ∫ z, degenerateKernel ν w t z ∂ν = 0 := by
  simp_rw [degenerateKernel]
  rw [integral_sub, orderedKernel_right_mean, projection_zero_mean w hw C hC, sub_zero]
  · exact Integrable.of_bound
      ((measurable_orderedKernel (ν := ν) w hw).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ (fun z => (orderedKernel_bound w t z).trans (hC t)))
  · have hm := (measurable_orderedKernel (ν := ν) w hw).stronglyMeasurable
    have hs : StronglyMeasurable (linearProjection ν w) := hm.integral_prod_left
    apply Integrable.of_bound hs.aestronglyMeasurable C
    exact ae_of_all _ (fun z => by
      simpa [linearProjection, Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const
          (μ := ν) (f := fun t => orderedKernel ν w t z)
          (ae_of_all _ (fun t => (orderedKernel_bound w t z).trans (hC t)))))

end Projection

section IntegralUtilities

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem bounded_fubini (g : α → β → ℝ) (hm : Measurable (Function.uncurry g))
    (C : ℝ) (hC : ∀ a b, |g a b| ≤ C) :
    (∫ a, ∫ b, g a b ∂ν ∂μ) = ∫ b, ∫ a, g a b ∂μ ∂ν := by
  have hi := Integrable.of_bound (μ := μ.prod ν) hm.aestronglyMeasurable C
    (ae_of_all _ (fun z => hC z.1 z.2))
  exact (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)

theorem bounded_square_integral (g : α → β → ℝ)
    (hm : Measurable (Function.uncurry g)) (C : ℝ) (hC : ∀ a b, |g a b| ≤ C) :
    (∫ b, (∫ a, g a b ∂μ) ^ 2 ∂ν) =
      ∫ a, ∫ a', ∫ b, g a b * g a' b ∂ν ∂μ ∂μ := by
  let G : β → ℝ := fun b => ∫ a, g a b ∂μ
  have hG : Measurable G := hm.stronglyMeasurable.integral_prod_left.measurable
  have hb (b : β) : |G b| ≤ C * μ.real univ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => g a b)
        (ae_of_all _ (fun a => hC a b)))
  have hnonneg (a : α) (b : β) : 0 ≤ C := (abs_nonneg _).trans (hC a b)
  have step₁ :
      (∫ b, (G b) ^ 2 ∂ν) = ∫ a, ∫ b, g a b * G b ∂ν ∂μ := by
    calc
      _ = ∫ b, ∫ a, g a b * G b ∂μ ∂ν := by
        simp_rw [integral_mul_const, pow_two]
        rfl
      _ = _ := (bounded_fubini μ ν (fun a b => g a b * G b) (hm.mul (hG.comp measurable_snd))
        (C * (C * μ.real univ)) (fun a b => by
          rw [abs_mul]
          exact mul_le_mul (hC a b) (hb b) (abs_nonneg _) (hnonneg a b))).symm
  rw [step₁]
  apply integral_congr_ae
  refine ae_of_all _ (fun a => ?_)
  have ha : Measurable (g a) := hm.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫ b, ∫ a', g a b * g a' b ∂μ ∂ν := by
      simp_rw [integral_const_mul]
      rfl
    _ = _ := (bounded_fubini μ ν (fun a' b => g a b * g a' b) ((ha.comp measurable_snd).mul hm) (C * C)
      (fun a' b => by
        rw [abs_mul]
        exact mul_le_mul (hC a b) (hC a' b) (abs_nonneg _) (hnonneg a b))).symm

end IntegralUtilities


section DegenerateStatistic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {X : ℕ → Ω → ℝ}
variable (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν)
  (hi : iIndepFun X P)

theorem expectation_of_independent_pair {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {a : Ω → α} {b : Ω → β} (ha : Measurable a)
    (hb : Measurable b) (hab : a ⟂ᵢ[P] b) (g : α × β → ℝ) (hg : Measurable g) :
    ∫ ω, g (a ω, b ω) ∂P = ∫ z, g z ∂(P.map a).prod (P.map b) := by
  rw [← (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).mp hab]
  exact (integral_map (ha.prodMk hb).aemeasurable hg.aestronglyMeasurable).symm

include hm hlaw hi in
theorem pair_secondMoment (Q : ℝ → ℝ → ℝ) (hQ : Measurable (Function.uncurry Q))
    {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, (Q (X i ω) (X j ω)) ^ 2 ∂P = ∫ z, (Q z.1 z.2) ^ 2 ∂ν.prod ν := by
  rw [expectation_of_independent_pair (hm _) (hm _) (hi.indepFun hij)
    (fun z => (Q z.1 z.2) ^ 2) (hQ.pow_const 2), hlaw, hlaw]

include hm hlaw hi in
/-- Integrate out a sample index occurring in just one degenerate factor. -/
theorem unique_index_product_zero (Q : ℝ → ℝ → ℝ)
    (hQ : Measurable (Function.uncurry Q)) (C : ℝ) (hC : ∀ s t, |Q s t| ≤ C)
    (hz : ∀ t, ∫ s, Q s t ∂ν = 0)
    {i j k l : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ∫ ω, Q (X i ω) (X j ω) * Q (X k ω) (X l ω) ∂P = 0 := by
  classical
  let T : Finset ℕ := {j, k, l}
  let Y : Ω → (T → ℝ) := fun ω t => X t ω
  have hY : Measurable Y := measurable_pi_lambda _ (fun t => hm t)
  have hdisj : Disjoint ({i} : Finset ℕ) T := by
    simp [T, Finset.disjoint_singleton_left, hij, hik, hil]
  have h := hi.indepFun_finset {i} T hdisj hm
  have hXY : X i ⟂ᵢ[P] Y := by
    simpa [Y, Function.comp_def] using h.comp
      (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ℕ))) measurable_id
  let tj : T := ⟨j, by simp [T]⟩
  let tk : T := ⟨k, by simp [T]⟩
  let tl : T := ⟨l, by simp [T]⟩
  let G : ℝ × (T → ℝ) → ℝ := fun z => Q z.1 (z.2 tj) * Q (z.2 tk) (z.2 tl)
  have hG : Measurable G := by
    have hev (t : T) : Measurable (fun z : ℝ × (T → ℝ) => z.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    exact (hQ.comp (measurable_fst.prodMk (hev tj))).mul
      (hQ.comp ((hev tk).prodMk (hev tl)))
  change ∫ ω, G (X i ω, Y ω) ∂P = 0
  rw [expectation_of_independent_pair (hm i) hY hXY G hG, hlaw]
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hGi : Integrable G (ν.prod (P.map Y)) :=
    Integrable.of_bound hG.aestronglyMeasurable (C * C) (ae_of_all _ (fun z => by
      dsimp [G]
      rw [abs_mul]
      exact mul_le_mul (hC _ _) (hC _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0 0))))
  rw [integral_prod_symm G hGi]
  simp only [G, integral_mul_const, hz, zero_mul, integral_zero]

include hm hlaw hi in
/-- The variance bound for the symmetric, doubly centered order-two term. -/
theorem symmetric_pair_sum_secondMoment
    (Q : ℝ → ℝ → ℝ) (hQ : Measurable (Function.uncurry Q)) (C : ℝ)
    (hC : ∀ s t, |Q s t| ≤ C) (hsym : ∀ s t, Q s t = Q t s)
    (hz : ∀ t, ∫ s, Q s t ∂ν = 0) (n : ℕ) :
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)
    (∫ ω, (∑ ij ∈ S, Q (X ij.1 ω) (X ij.2 ω)) ^ 2 ∂P) =
      (S.card : ℝ) * ∫ z, (Q z.1 z.2) ^ 2 ∂ν.prod ν := by
  classical
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)
  let W : (Fin n × Fin n) → Ω → ℝ := fun ij ω => Q (X ij.1 ω) (X ij.2 ω)
  change (∫ ω, (∑ ij ∈ S, W ij ω) ^ 2 ∂P) = _
  have product_integrable (a b : Fin n × Fin n) : Integrable (fun ω => W a ω * W b ω) P := by
    have hW (k : Fin n × Fin n) : Measurable (W k) :=
      hQ.comp ((hm k.1).prodMk (hm k.2))
    apply Integrable.of_bound ((hW a).mul (hW b)).aestronglyMeasurable (C * C)
    refine ae_of_all _ (fun ω => ?_)
    dsimp [W]
    rw [abs_mul]
    exact mul_le_mul (hC _ _) (hC _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0 0))
  have hzero (a b : Fin n × Fin n) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      ∫ ω, W a ω * W b ω ∂P = 0 := by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    have ha' : a₁ < a₂ := (Finset.mem_filter.mp ha).2
    have hb' : b₁ < b₂ := (Finset.mem_filter.mp hb).2
    have hnat {a b : Fin n} (hn : a ≠ b) : a.val ≠ b.val := fun h => hn (Fin.ext h)
    by_cases h₁ : a₁ ≠ b₁ ∧ a₁ ≠ b₂
    · exact unique_index_product_zero hm hlaw hi Q hQ C hC hz
        (hnat ha'.ne) (hnat h₁.1) (hnat h₁.2)
    by_cases h₂ : a₂ ≠ b₁ ∧ a₂ ≠ b₂
    · have he : W (a₁, a₂) = W (a₂, a₁) := funext (fun _ => hsym _ _)
      rw [he]
      exact unique_index_product_zero hm hlaw hi Q hQ C hC hz
        (hnat ha'.ne.symm) (hnat h₂.1) (hnat h₂.2)
    push_neg at h₁ h₂
    exfalso
    rcases eq_or_ne a₁ b₁ with h | h
    · have h' := h₂ (by simpa [← h] using ha'.ne.symm)
      exact hab (Prod.ext h h')
    · have h' := h₁ h
      have h'' : a₂ = b₁ := by
        by_contra hn
        exact ha'.ne (h'.trans (h₂ hn).symm)
      exact (not_lt_of_ge hb'.le) (by simpa [h', h''] using ha')
  have hdiag (a : Fin n × Fin n) (ha : a ∈ S) :
      ∫ ω, W a ω * W a ω ∂P = ∫ z, (Q z.1 z.2) ^ 2 ∂ν.prod ν := by
    have ha' : a.1 < a.2 := (Finset.mem_filter.mp ha).2
    simpa only [W, pow_two] using pair_secondMoment hm hlaw hi Q hQ
      (fun h => ha'.ne (Fin.ext h))
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    product_integrable i j))]
  simp_rw [integral_finset_sum S (fun j _ => product_integrable _ j)]
  calc
    _ = ∑ _a ∈ S, ∫ z, (Q z.1 z.2) ^ 2 ∂ν.prod ν := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => hzero a b ha hb hba.symm),
        hdiag a ha]
    _ = _ := by simp [S, nsmul_eq_mul, pow_two]

end DegenerateStatistic


section LocalCalculus

theorem affine_integral (g : ℝ → ℝ) (x h : ℝ) (hh : 0 < h) :
    (∫ u, g (x + h * u)) = h⁻¹ * ∫ t, g t := by
  simp_rw [add_comm x]
  change (∫ u, (fun t => g (t + x)) (h * u)) = _
  rw [Measure.integral_comp_mul_left (fun t => g (t + x)) h, integral_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

theorem kernel_change_variables {ν : Measure ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hS : MeasurableSet S) (hf : Measurable f) (hf₀ : ∀ t ∈ S, 0 ≤ f t)
    (hν : ν = (volume.restrict S).withDensity (fun t => ENNReal.ofReal (f t)))
    (x h : ℝ) (hh : 0 < h) (g : ℝ → ℝ) (hg : ∀ u ∉ Icc (-1) 1, g u = 0) :
    (∫ t, g (scaledPoint x h t) ∂ν) =
      h * ∫ u in Icc (-1) 1 ∩ {u | x + h * u ∈ S}, g u * f (x + h * u) := by
  rw [hν, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have heq :
      (∫ t in S, (ENNReal.ofReal (f t)).toReal • g (scaledPoint x h t)) =
        ∫ t in S, f t * g (scaledPoint x h t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [ENNReal.toReal_ofReal (hf₀ t ht), smul_eq_mul]
  rw [heq, ← integral_indicator hS]
  have hscale (u : ℝ) : scaledPoint x h (x + h * u) = u := by
    unfold scaledPoint
    field_simp
    ring
  have h₁ : MeasurableSet (Icc (-1) 1 ∩ {u | x + h * u ∈ S}) :=
    measurableSet_Icc.inter (hS.preimage (by fun_prop))
  rw [← integral_indicator h₁]
  have h₂ := affine_integral (S.indicator (fun t => f t * g (scaledPoint x h t))) x h hh
  rw [mul_comm h, ← div_eq_iff hh.ne', div_eq_mul_inv, mul_comm _ h⁻¹, ← h₂]
  apply integral_congr_ae
  refine ae_of_all _ (fun u => ?_)
  dsimp only
  by_cases hs : x + h * u ∈ S
  · by_cases hu : u ∈ Icc (-1) 1
    · rw [indicator_of_mem hs, indicator_of_mem (show u ∈ Icc (-1) 1 ∩ {v | x + h * v ∈ S} from ⟨hu, hs⟩), hscale, mul_comm]
    · rw [indicator_of_mem hs, hscale, hg u hu, mul_zero]
      exact (indicator_of_notMem (fun h => hu h.1) _).symm
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs h.2)]

theorem polynomial_on_open_interval {p : ℕ} (c : Coefficients p) (hc : c ≠ 0)
    {l r : ℝ} (hlr : l < r) :
    ∃ t ∈ Ioo l r, basisValue t ⬝ᵥ c ≠ 0 := by
  classical
  let P : Polynomial ℝ := ∑ j : Coordinate p, Polynomial.monomial j.val (c j)
  have hev (t : ℝ) : P.eval t = basisValue t ⬝ᵥ c := by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_monomial, dotProduct, basisValue]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hP : P ≠ 0 := by
    intro h
    apply hc
    ext j
    have hj := congrArg (fun q : Polynomial ℝ => q.coeff j.val) h
    change P.coeff j.val = (0 : Polynomial ℝ).coeff j.val at hj
    rw [Polynomial.coeff_zero] at hj
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hij
      exact if_neg (fun h => hij (Fin.ext h))
    · simp
  by_contra! hn
  apply hP
  exact P.eq_zero_of_infinite_isRoot
    ((Ioo_infinite hlr).mono (fun t ht => (hev t).trans (hn t ht)))

theorem positive_set_integral_of_positive_point {l r t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l r)) (hg₀ : ∀ u ∈ Icc l r, 0 ≤ g u)
    (ht : t ∈ Ioo l r) (hgt : 0 < g t) : 0 < ∫ u in Icc l r, g u := by
  have hc : ContinuousAt g t :=
    (hg t ⟨ht.1.le, ht.2.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have he : {u | 0 < g u} ∩ Ioo l r ∈ 𝓝 t :=
    inter_mem (hc.eventually_const_lt hgt) (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Icc).mono hg₀)
    (hg.integrableOn_compact isCompact_Icc)).mpr
  have hsub : Ioo (t - δ) (t + δ) ⊆ Function.support g ∩ Icc l r := by
    intro u hu
    have hu' : u ∈ Metric.ball t δ := by
      rw [Real.ball_eq_Ioo]
      exact hu
    exact ⟨(hball hu').1.ne', Ioo_subset_Icc_self (hball hu').2⟩
  calc
    0 < volume (Ioo (t - δ) (t + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    _ ≤ volume (Function.support g ∩ Icc l r) := measure_mono hsub
    _ = (volume.restrict (Icc l r)) (Function.support g) :=
      (Measure.restrict_apply' measurableSet_Icc).symm

end LocalCalculus


section GramRegularity

theorem continuous_basis {p : ℕ} (i : Coordinate p) :
    Continuous (fun u => basisValue u i) := continuous_id.pow i.val

theorem continuous_polynomial {p : ℕ} (c : Coefficients p) :
    Continuous (fun u => basisValue u ⬝ᵥ c) :=
  continuous_finset_sum _ (fun i _ => (continuous_basis i).mul continuous_const)

theorem gram_positiveDefinite {p : ℕ} {l r : ℝ} {K : ℝ → ℝ} {f : ℝ}
    (hf : 0 < f) (hK : ContinuousOn K (Icc l r)) (hn : ∀ u ∈ Icc l r, 0 ≤ K u)
    (hpos : ∃ t ∈ Ioo l r, 0 < K t) :
    (gram (p := p) (Icc l r) K f).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (gram (p := p) (Icc l r) K f)ᴴ = _
    simpa [conjTranspose, transpose, RCLike.star_def] using
      gram_transpose (p := p) (Icc l r) K f
  intro c hc
  have hquad : star c ⬝ᵥ gram (Icc l r) K f *ᵥ c =
      f * ∫ u in Icc l r, K u * (basisValue u ⬝ᵥ c) ^ 2 := by
    let q : Coordinate p → Coordinate p → ℝ → ℝ :=
      fun i j u => c i * (basisValue u i * basisValue u j * K u) * c j
    have hqc (i j) : ContinuousOn (q i j) (Icc l r) := by
      unfold q
      exact (continuousOn_const.mul (((continuous_basis i).continuousOn.mul
        (continuous_basis j).continuousOn).mul hK)).mul continuousOn_const
    have hq (i j) : IntegrableOn (q i j) (Icc l r) :=
      (hqc i j).integrableOn_compact isCompact_Icc
    have heb (u : ℝ) : K u * (basisValue u ⬝ᵥ c) ^ 2 = ∑ i, ∑ j, q i j u := by
      simp_rw [pow_two, dotProduct, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [q]
      ring
    simp_rw [heb]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hq i j))]
    have hInner (i : Coordinate p) :
        (∫ u in Icc l r, ∑ j, q i j u) = ∑ j, ∫ u in Icc l r, q i j u :=
      integral_finset_sum _ (fun j _ => hq i j)
    simp_rw [hInner]
    simp only [q, integral_mul_const, integral_const_mul, Matrix.mulVec, dotProduct,
      gram, star_trivial, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨t, ht, htK⟩ := hpos
  have htc : ContinuousAt K t :=
    (hK t (Ioo_subset_Icc_self ht)).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (htc.eventually_const_lt htK) (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨u, hu, huc⟩ := polynomial_on_open_interval c hc
    (show t - δ < t + δ by linarith)
  have hu' : u ∈ Metric.ball t δ := by simpa [Real.ball_eq_Ioo] using hu
  have hu'' := hball hu'
  rw [hquad]
  exact mul_pos hf (positive_set_integral_of_positive_point
    (hK.mul ((continuous_polynomial c).continuousOn.pow 2))
    (fun v hv => mul_nonneg (hn v hv) (sq_nonneg _))
    hu''.2 (mul_pos hu''.1 (sq_pos_of_ne_zero huc)))

end GramRegularity


section RunningMeans

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {P : Measure Ω} {ν : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {X : ℕ → Ω → α} (hm : ∀ i, Measurable (X i))
  (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)

theorem sampleMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    sampleMean n (fun _ => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [sampleMean, nsmul_eq_mul, hn']

theorem sampleMean_sub {n : ℕ} (g k : Fin n → ℝ) :
    sampleMean n (fun i => g i - k i) = sampleMean n g - sampleMean n k := by
  simp [sampleMean, Finset.sum_sub_distrib, sub_div]

theorem sampleMean_mul {n : ℕ} (c : ℝ) (g : Fin n → ℝ) :
    sampleMean n (fun i => c * g i) = c * sampleMean n g := by
  simp only [sampleMean, ← Finset.mul_sum, mul_div_assoc]

include hm hlaw hi in
theorem sampleMean_centered_secondMoment (n : ℕ) (hn : 0 < n)
    (g : α → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) (s : ℝ) :
    (∫ ω, (s * (sampleMean n (fun i => g (X i ω)) - ∫ t, g t ∂ν)) ^ 2 ∂P) ≤
      (s ^ 2 / n) * ∫ t, (g t) ^ 2 ∂ν := by
  let m : ℝ := ∫ t, g t ∂ν
  let g₀ := fun t => g t - m
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hC)
  have hg₀ : Measurable g₀ := hg.sub measurable_const
  have hCg₀ (t : α) : |g₀ t| ≤ C + |m| := by
    exact (abs_sub_le (g t) 0 m).trans (by simpa using add_le_add_right (hC t) |m|)
  have hm₀ : ∫ t, g₀ t ∂ν = 0 := by
    rw [integral_sub hgi (integrable_const _)]
    simp [m]
  have he (ω : Ω) : (sampleMean n (fun i => g (X i ω)) - m) =
      sampleMean n (fun i => g₀ (X i ω)) := by
    rw [show (fun i : Fin n => g₀ (X i ω)) = (fun i : Fin n => g (X i ω) - m) from rfl,
      sampleMean_sub, sampleMean_const hn]
  have hi₂ : (∫ t, (g₀ t) ^ 2 ∂ν) ≤ ∫ t, (g t) ^ 2 ∂ν := by
    have hvar : Var[g; ν] = ∫ t, (g₀ t) ^ 2 ∂ν :=
      variance_eq_integral hg.aemeasurable
    exact hvar ▸ variance_le_expectation_sq hg.aestronglyMeasurable
  change (∫ ω, (s * (sampleMean n (fun i => g (X i ω)) - m)) ^ 2 ∂P) ≤ _
  simp_rw [he, mul_pow, integral_const_mul]
  rw [mean_secondMoment hm hlaw hi n hn g₀ hg₀ _ hCg₀ hm₀]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi₂ (Nat.cast_nonneg n))
    (sq_nonneg s)

include hm hlaw hi in
theorem sampleMean_centered_small (g : ℕ → α → ℝ) (hg : ∀ n, Measurable (g n))
    (C : ℕ → ℝ) (hC : ∀ n t, |g n t| ≤ C n) (s : ℕ → ℝ)
    (hlim : Tendsto (fun n => (s n ^ 2 / n) * ∫ t, (g n t) ^ 2 ∂ν) atTop (𝓝 0)) :
    EpsSmall P (fun n ω => s n *
      (sampleMean n (fun i => g n (X i ω)) - ∫ t, g n t ∂ν)) := by
  let Z := fun n ω => s n * (sampleMean n (fun i => g n (X i ω)) - ∫ t, g n t ∂ν)
  have hmZ (n : ℕ) : Measurable (Z n) := by
    unfold Z sampleMean
    fun_prop
  refine small_of_secondMoment hmZ (fun n => ?_) ?_
  · apply bounded_memLp _ _ (hmZ n)
      (|s n| * (((n : ℝ) * C n) / n + |∫ t, g n t ∂ν|))
    intro ω
    simp only [Z, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub_le _ 0 _).trans
    simp only [sub_zero, zero_sub, abs_neg, sampleMean, abs_div, Nat.abs_cast]
    apply add_le_add_left
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => hC n (X i ω)))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact sampleMean_centered_secondMoment hm hlaw hi n hn (g n) (hg n) (C n) (hC n) (s n)

end RunningMeans


section ProbabilityLimits

variable {Ω E G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem inMeasure_map [PseudoMetricSpace E] [PseudoMetricSpace G] {a : E}
    {Z : ℕ → Ω → E} (hZ : TendstoInMeasure P Z atTop (fun _ => a)) (g : E → G)
    (hgc : ContinuousAt g a)
    (hgm : ∀ n, AEStronglyMeasurable (fun ω => g (Z n ω)) P) :
    TendstoInMeasure P (fun n ω => g (Z n ω)) atTop (fun _ => g a) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hgm]
  intro j hj
  obtain ⟨k, hk, hae⟩ := (hZ.comp hj.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨k, hk, ?_⟩
  filter_upwards [hae] with ω hω
  exact hgc.tendsto.comp hω

theorem inMeasure_pair [PseudoMetricSpace E] [PseudoMetricSpace G] {a : E} {b : G}
    {Y : ℕ → Ω → E} {Z : ℕ → Ω → G}
    (hY : TendstoInMeasure P Y atTop (fun _ => a))
    (hZ : TendstoInMeasure P Z atTop (fun _ => b))
    (hmY : ∀ n, AEStronglyMeasurable (Y n) P) (hmZ : ∀ n, AEStronglyMeasurable (Z n) P) :
    TendstoInMeasure P (fun n ω => (Y n ω, Z n ω)) atTop (fun _ => (a, b)) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n => (hmY n).prodMk (hmZ n))]
  intro j hj
  obtain ⟨k, hk, haeY⟩ := (hY.comp hj.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨l, hl, haeZ⟩ :=
    (hZ.comp (hj.comp hk).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨k ∘ l, hk.comp hl, ?_⟩
  filter_upwards [haeY, haeZ] with ω hYω hZω
  exact (hYω.comp hl.tendsto_atTop).prodMk_nhds hZω

theorem inMeasure_of_constant [PseudoMetricSpace E] {a : E} {s : ℕ → E}
    (h : Tendsto s atTop (𝓝 a)) :
    TendstoInMeasure P (fun n _ => s n) atTop (fun _ => a) :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (ae_of_all _ (fun _ => h))

theorem inMeasure_add {Y Z : ℕ → Ω → ℝ} {a b : ℝ}
    (hmY : ∀ n, Measurable (Y n)) (hmZ : ∀ n, Measurable (Z n))
    (hY : TendstoInMeasure P Y atTop (fun _ => a))
    (hZ : TendstoInMeasure P Z atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => Y n ω + Z n ω) atTop (fun _ => a + b) :=
  inMeasure_map (a := (a, b)) (inMeasure_pair hY hZ (fun n => (hmY n).aestronglyMeasurable)
    (fun n => (hmZ n).aestronglyMeasurable)) (fun z : ℝ × ℝ => z.1 + z.2)
    (continuous_fst.add continuous_snd).continuousAt
    (fun n => ((hmY n).add (hmZ n)).aestronglyMeasurable)

theorem inMeasure_mul {Y Z : ℕ → Ω → ℝ} {a b : ℝ}
    (hmY : ∀ n, Measurable (Y n)) (hmZ : ∀ n, Measurable (Z n))
    (hY : TendstoInMeasure P Y atTop (fun _ => a))
    (hZ : TendstoInMeasure P Z atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => Y n ω * Z n ω) atTop (fun _ => a * b) :=
  inMeasure_map (a := (a, b)) (inMeasure_pair hY hZ (fun n => (hmY n).aestronglyMeasurable)
    (fun n => (hmZ n).aestronglyMeasurable)) (fun z : ℝ × ℝ => z.1 * z.2)
    (continuous_fst.mul continuous_snd).continuousAt
    (fun n => ((hmY n).mul (hmZ n)).aestronglyMeasurable)

def boundedInProbability (P : Measure Ω) (Z : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | M ≤ |Z n ω|} < ε

theorem secondMoment_tail {Z : Ω → ℝ} (hm : Measurable Z)
    (hi : Integrable (fun ω => (Z ω) ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |Z ω|} ≤ (∫ ω, (Z ω) ^ 2 ∂P) / ε ^ 2 := by
  let s := {ω | ε ≤ |Z ω|}
  have hs : MeasurableSet s := measurableSet_le measurable_const hm.abs
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  calc
    _ = ∫ _ in s, ε ^ 2 ∂P := by simp [s, Measure.real, Measure.restrict_apply, mul_comm]
    _ ≤ ∫ ω in s, (Z ω) ^ 2 ∂P := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn hs
      intro ω hω
      rw [← sq_abs (Z ω)]
      exact pow_le_pow_left₀ hε.le hω 2
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun _ => sq_nonneg _)) hi

theorem tight_of_secondMoment {Z : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (Z n))
    (hi : ∀ n, Integrable (fun ω => (Z n ω) ^ 2) P)
    (C : ℝ) (hC : ∀ᶠ n in atTop, (∫ ω, (Z n ω) ^ 2 ∂P) ≤ C) :
    boundedInProbability P Z := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (C / ε + 1))
  have h₁ : 1 < (M : ℝ) := (le_max_left _ _).trans_lt hM
  have h₂ : C / ε + 1 < (M : ℝ) := (le_max_right _ _).trans_lt hM
  have h₃ : 0 < (M : ℝ) := by linarith
  refine ⟨M, h₃, ?_⟩
  filter_upwards [hC] with n hn
  refine (secondMoment_tail (hm n) (hi n) h₃).trans_lt ?_
  rw [div_lt_iff₀ (sq_pos_of_pos h₃)]
  have hh : C < (M : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
  nlinarith [mul_nonneg hε.le (mul_nonneg h₃.le (sub_nonneg.mpr h₁.le))]

theorem small_mul_tight {Y Z : ℕ → Ω → ℝ}
    (hY : EpsSmall P Y) (hZ : boundedInProbability P Z) :
    EpsSmall P (fun n ω => Y n ω * Z n ω) := by
  simp only [EpsSmall, tendstoInMeasure_iff_measureReal_norm, sub_zero, Real.norm_eq_abs]
    at hY ⊢
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro η hη
  obtain ⟨M, hM, htail⟩ := hZ (η / 2) (by linarith)
  have hy := (hY (ε / M) (div_pos hε hM)).eventually_lt_const (show 0 < η / 2 by linarith)
  filter_upwards [htail, hy] with n hz hy
  have hsub : {ω | ε ≤ |Y n ω * Z n ω|} ⊆
      {ω | ε / M ≤ |Y n ω|} ∪ {ω | M ≤ |Z n ω|} := by
    intro ω hω
    by_contra! hf
    simp only [mem_union, mem_setOf_eq, not_or, not_le] at hf
    have ht : |Y n ω| * M < ε := (lt_div_iff₀ hM).mp hf.1
    exact (not_lt_of_ge (by simpa only [mem_setOf_eq, abs_mul] using hω))
      ((mul_le_mul_of_nonneg_left hf.2.le (abs_nonneg _)).trans_lt ht)
  exact ((measureReal_mono (μ := P) hsub).trans
    (measureReal_union_le _ _)).trans_lt (by linarith)

end ProbabilityLimits


section QuadraticRemainder

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def symmetricKernel (ν : Measure ℝ) (w : ℝ → ℝ) (s t : ℝ) : ℝ :=
  degenerateKernel ν w s t + degenerateKernel ν w t s

theorem offDiagonal_symmetric {n : ℕ} (g : Fin n → Fin n → ℝ) :
    offDiagonal g =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
        (g ij.1 ij.2 + g ij.2 ij.1) := by
  classical
  simp only [offDiagonal, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have he (i : Fin n) : ∑ j ∈ Finset.univ.erase i, g i j =
      ∑ j, if i ≠ j then g i j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [ne_comm]
  simp_rw [he]
  have hs (i j : Fin n) : (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne.symm, h.not_gt]
  have hsep (i j : Fin n) :
      (if i < j then g i j + g j i else 0) =
        (if i < j then g i j else 0) + (if i < j then g j i else 0) := by
    split <;> simp
  simp_rw [hs, hsep, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem measurable_projection {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (linearProjection ν w) :=
  (measurable_orderedKernel (ν := ν) w hw).stronglyMeasurable.integral_prod_left.measurable

theorem projection_bound {w : ℝ → ℝ} (C : ℝ) (hC : ∀ t, |w t| ≤ C) (s : ℝ) :
    |linearProjection ν w s| ≤ C := by
  simpa [linearProjection, Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => orderedKernel ν w t s)
      (ae_of_all _ (fun t => (orderedKernel_bound w t s).trans (hC t))))

theorem degenerateKernel_measurable {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry (degenerateKernel ν w)) :=
  (measurable_orderedKernel (ν := ν) w hw).sub
    ((measurable_projection (ν := ν) hw).comp measurable_snd)

theorem degenerateKernel_bound {w : ℝ → ℝ} (C : ℝ) (hC : ∀ t, |w t| ≤ C) (s t : ℝ) :
    |degenerateKernel ν w s t| ≤ C + C := by
  have h₁ : |orderedKernel ν w s t| ≤ C :=
    (orderedKernel_bound (ν := ν) w s t).trans (hC s)
  have h₂ := projection_bound (ν := ν) C hC t
  exact (abs_sub_le (orderedKernel ν w s t) 0 (linearProjection ν w t)).trans
    (by simpa using add_le_add h₁ h₂)

theorem degenerate_square_bound {w : ℝ → ℝ} (hw : Measurable w) (C : ℝ)
    (hC : ∀ t, |w t| ≤ C) :
    (∫ z, (degenerateKernel ν w z.1 z.2) ^ 2 ∂ν.prod ν) ≤ ∫ t, (w t) ^ 2 ∂ν := by
  let D := degenerateKernel ν w
  have hDm := degenerateKernel_measurable (ν := ν) hw
  have hDi : Integrable (fun z => (D z.1 z.2) ^ 2) (ν.prod ν) :=
    (bounded_memLp _ _ hDm (C + C) (fun z =>
      degenerateKernel_bound C hC z.1 z.2)).integrable_sq
  rw [integral_prod_symm _ hDi]
  have hc : (∫ t, (w t) ^ 2 ∂ν) = ∫ _ : ℝ, (∫ t, (w t) ^ 2 ∂ν) ∂ν := by simp
  rw [hc]
  apply integral_mono_ae hDi.integral_prod_right (integrable_const _)
  refine ae_of_all _ (fun t => ?_)
  let q := fun s => orderedKernel ν w s t
  have hq : Measurable q := (measurable_orderedKernel (ν := ν) w hw).comp
    (measurable_id.prodMk measurable_const)
  have hq₂ : MemLp q 2 ν := bounded_memLp _ _ hq C
    (fun s => (orderedKernel_bound w s t).trans (hC s))
  calc
    (∫ s, (D s t) ^ 2 ∂ν) = Var[q; ν] := (variance_eq_integral hq.aemeasurable).symm
    _ ≤ ∫ s, (q s) ^ 2 ∂ν := variance_le_expectation_sq hq.aestronglyMeasurable
    _ ≤ _ := integral_mono_ae hq₂.integrable_sq (bounded_memLp _ _ hw C hC).integrable_sq
      (ae_of_all _ (fun s => by
        change (q s) ^ 2 ≤ (w s) ^ 2
        rw [← sq_abs (q s), ← sq_abs (w s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (orderedKernel_bound w s t) 2))

theorem symmetric_square_bound {w : ℝ → ℝ} (hw : Measurable w) (C : ℝ)
    (hC : ∀ t, |w t| ≤ C) :
    (∫ z, (symmetricKernel ν w z.1 z.2) ^ 2 ∂ν.prod ν) ≤ 4 * ∫ t, (w t) ^ 2 ∂ν := by
  let D := degenerateKernel ν w
  let D₁ : ℝ × ℝ → ℝ := Function.uncurry D
  let D₂ : ℝ × ℝ → ℝ := D₁ ∘ Prod.swap
  have hm₁ : Measurable D₁ := degenerateKernel_measurable hw
  have hm₂ : Measurable D₂ := hm₁.comp measurable_swap
  have hC₁ (z : ℝ × ℝ) : |D₁ z| ≤ C + C := degenerateKernel_bound C hC z.1 z.2
  have hC₂ (z : ℝ × ℝ) : |D₂ z| ≤ C + C := hC₁ z.swap
  have hi₁ := (bounded_memLp (ν.prod ν) _ hm₁ _ hC₁).integrable_sq
  have hi₂ := (bounded_memLp (ν.prod ν) _ hm₂ _ hC₂).integrable_sq
  have hi := ((bounded_memLp (ν.prod ν) _ hm₁ _ hC₁).add
    (bounded_memLp (ν.prod ν) _ hm₂ _ hC₂)).integrable_sq
  have heq : (∫ z, (D₂ z) ^ 2 ∂ν.prod ν) = ∫ z, (D₁ z) ^ 2 ∂ν.prod ν :=
    (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp MeasurableEquiv.prodComm.measurableEmbedding (fun z => (D₁ z) ^ 2)
  calc
    _ ≤ ∫ z, 2 * ((D₁ z) ^ 2 + (D₂ z) ^ 2) ∂ν.prod ν := by
      exact integral_mono_ae hi ((hi₁.add hi₂).const_mul 2)
        (ae_of_all _ (fun z => by
          change (D₁ z + D₂ z) ^ 2 ≤ _
          nlinarith [sq_nonneg (D₁ z - D₂ z)]))
    _ = 4 * ∫ z, (D₁ z) ^ 2 ∂ν.prod ν := by
      rw [integral_const_mul, integral_add hi₁ hi₂, heq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (degenerate_square_bound hw C hC) (by norm_num)

end QuadraticRemainder


/-- A nonnegative, symmetric kernel with continuous restriction to its support. -/
structure Kernel (K : ℝ → ℝ) : Prop where
  nonnegative : ∀ u, 0 ≤ K u
  symmetric : ∀ u, K (-u) = K u
  continuous : ContinuousOn K (Icc (-1) 1)
  vanishes : ∀ u ∉ Icc (-1) 1, K u = 0
  normalized : ∫ u, K u = 1

theorem Kernel.measurable {K : ℝ → ℝ} (hK : Kernel K) : Measurable K := by
  have he : (Icc (-1 : ℝ) 1).piecewise K (fun _ => (0 : ℝ)) = K := by
    funext u
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · exact piecewise_eq_of_mem _ _ _ hu
    · rw [piecewise_eq_of_notMem _ _ _ hu, hK.vanishes _ hu]
  rw [← he]
  exact hK.continuous.measurable_piecewise continuousOn_const measurableSet_Icc

theorem Kernel.bounded {K : ℝ → ℝ} (hK : Kernel K) :
    ∃ C > (0 : ℝ), ∀ u, |K u| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuous
  refine ⟨max C 1, by positivity, ?_⟩
  intro u
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact (hC u hu).trans (le_max_left _ _)
  · rw [hK.vanishes u hu, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

theorem Kernel.positive_on_half {K : ℝ → ℝ} (hK : Kernel K) :
    ∃ u ∈ Ioo (0 : ℝ) 1, 0 < K u := by
  by_contra! h
  have hzero (t : ℝ) (ht₁ : t ≠ -1) (ht₀ : t ≠ 0) (ht₂ : t ≠ 1) : K t = 0 := by
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · by_cases hh : 0 < t
      · exact le_antisymm (h t ⟨hh, lt_of_le_of_ne ht.2 ht₂⟩) (hK.nonnegative _)
      · rw [← hK.symmetric t]
        exact le_antisymm (h (-t) ⟨lt_of_le_of_ne (neg_nonneg.mpr (le_of_not_gt hh))
            (by simpa [eq_comm] using ht₀), by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht₁)]⟩)
          (hK.nonnegative _)
    · exact hK.vanishes t ht
  have hae : K =ᵐ[(volume : Measure ℝ)] (fun _ => 0) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (-1),
      (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t h₁ h₀ h₂
    exact hzero t h₁ h₀ h₂
  have he := integral_congr_ae hae
  rw [hK.normalized, integral_zero] at he
  norm_num at he

theorem Kernel.positive_on_window {K : ℝ → ℝ} (hK : Kernel K) {l r : ℝ}
    (hl : l ≤ 0) (hr : 0 ≤ r) (hor : l = -1 ∨ r = 1) :
    ∃ u ∈ Ioo l r, 0 < K u := by
  obtain ⟨u, hu, hku⟩ := hK.positive_on_half
  rcases hor with rfl | rfl
  · exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, (hK.symmetric u).symm ▸ hku⟩
  · exact ⟨u, ⟨hl.trans_lt hu.1, hu.2⟩, hku⟩

/-- Assumption 1 in a neighborhood of the evaluation point. The full support can be unbounded. -/
structure LocalDGP (ν : Measure ℝ) (p : ℕ) (x : ℝ) where
  support : Set ℝ
  density : ℝ → ℝ
  measurable_support : MeasurableSet support
  measurable_density : Measurable density
  nonnegative : ∀ t ∈ support, 0 ≤ density t
  law : ν = (volume.restrict support).withDensity (fun t => ENNReal.ofReal (density t))
  left : ℝ
  right : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  interval_nonempty : left < right
  location : x ∈ Icc left right
  local_support : support ∩ Icc (x - radius) (x + radius) = Icc left right
  smooth : ContDiffOn ℝ (↑(p + 2) : WithTop ℕ∞) (cdf ν) (Icc left right)
  density_deriv : ∀ t ∈ Icc left right, density t = derivWithin (cdf ν) (Icc left right) t
  positive : 0 < density x

def scaledSupport (S : Set ℝ) (x h : ℝ) : Set ℝ :=
  Icc (-1) 1 ∩ {u | x + h * u ∈ S}

theorem LocalDGP.window_eq {ν : Measure ℝ} {p : ℕ} {x : ℝ}
    (D : LocalDGP ν p x) {h : ℝ} (hh : 0 < h) (hδ : h ≤ D.radius) :
    scaledSupport D.support x h = kernelWindow D.left D.right x h := by
  ext u
  change (_ ∧ _) ↔ (_ ∧ x + h * u ∈ Icc D.left D.right)
  rw [← D.local_support]
  constructor
  · rintro ⟨hu, hs⟩
    refine ⟨hu, hs, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hu.1 hh.le]
    · linarith [mul_le_mul_of_nonneg_left hu.2 hh.le]
  · exact fun ⟨hu, hs, _⟩ => ⟨hu, hs⟩

theorem LocalDGP.eventual_window {ν : Measure ℝ} {p : ℕ} {x : ℝ}
    (D : LocalDGP ν p x) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hs : Tendsto h atTop (𝓝 0)) :
    ∃ l r : ℝ, l < r ∧ -1 ≤ l ∧ r ≤ 1 ∧ l ≤ 0 ∧ 0 ≤ r ∧
      (l = -1 ∨ r = 1) ∧ ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
        ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right := by
  obtain ⟨l, r, hlr, hl, hr, hl', hr', hor, he⟩ :=
    kernelWindow_eventually D.interval_nonempty D.location hh hs
  refine ⟨l, r, hlr, hl, hr, hl', hr', hor, ?_⟩
  filter_upwards [he, hs.eventually_lt_const D.radius_pos] with n hn hδ
  refine ⟨(D.window_eq (hh n) hδ.le).trans hn, ?_⟩
  intro u hu
  have : u ∈ kernelWindow D.left D.right x (h n) := hn ▸ hu
  exact this.2

theorem LocalDGP.continuous_density {ν : Measure ℝ} {p : ℕ} {x : ℝ}
    (D : LocalDGP ν p x) : ContinuousOn D.density (Icc D.left D.right) :=
  (D.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc D.interval_nonempty)
    (by exact_mod_cast (show 1 ≤ p + 2 by omega))).congr D.density_deriv

structure Bandwidth (p : ℕ) (h : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < h n
  small : Tendsto h atTop (𝓝 0)
  diverging : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 2) atTop atTop
  bias_bounded : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) * h n ^ (2 * p + 3) ≤ C

theorem Bandwidth.nh {p : ℕ} {h : ℕ → ℝ} (H : Bandwidth p h) :
    Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ H.diverging
  filter_upwards [H.small.eventually_lt_const zero_lt_one] with n hn
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg (H.positive n).le (sub_nonneg.mpr hn.le)]) (Nat.cast_nonneg n)


def UniformApprox (S : Set ℝ) (g : ℕ → ℝ → ℝ) (g₀ : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ S, |g n u - g₀ u| ≤ ε

section UniformLimits

variable {S : Set ℝ} {g a : ℕ → ℝ → ℝ} {g₀ a₀ : ℝ → ℝ}

theorem UniformApprox.eventually_bounded (hg : UniformApprox S g g₀) {C : ℝ}
    (hC : ∀ u ∈ S, |g₀ u| ≤ C) :
    ∀ᶠ n in atTop, ∀ u ∈ S, |g n u| ≤ C + 1 := by
  filter_upwards [hg 1 zero_lt_one] with n hn u hu
  calc
    _ = |g₀ u + (g n u - g₀ u)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hC u hu) (hn u hu))

theorem UniformApprox.mul (hg : UniformApprox S g g₀) (ha : UniformApprox S a a₀)
    {C B : ℝ} (hC : ∀ u ∈ S, |g₀ u| ≤ C) (hB : ∀ u ∈ S, |a₀ u| ≤ B)
    (hC₀ : 0 ≤ C) (hB₀ : 0 ≤ B) :
    UniformApprox S (fun n u => g n u * a n u) (fun u => g₀ u * a₀ u) := by
  intro ε hε
  let δ := ε / (C + B + 1)
  have hden : 0 < C + B + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hg δ hδ, ha δ hδ, hg.eventually_bounded hC] with n he hf hbound u hu
  rw [show g n u * a n u - g₀ u * a₀ u =
    g n u * (a n u - a₀ u) + (g n u - g₀ u) * a₀ u by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (C + 1) * δ + δ * B := add_le_add
      (mul_le_mul (hbound u hu) (hf u hu) (abs_nonneg _) (by linarith))
      (mul_le_mul (he u hu) (hB u hu) (abs_nonneg _) hδ.le)
    _ = ε := by dsimp [δ]; field_simp; ring

theorem uniform_constant (S : Set ℝ) (a : ℝ → ℝ) :
    UniformApprox S (fun _ => a) a := by
  intro ε hε
  exact Eventually.of_forall (fun _ _ _ => by simpa using hε.le)

theorem LocalDGP.density_uniform {ν : Measure ℝ} {p : ℕ} {x l r : ℝ}
    (D : LocalDGP ν p x) {h : ℕ → ℝ} (H : Bandwidth p h)
    (hS : Icc l r ⊆ Icc (-1) 1)
    (hJ : ∀ᶠ n in atTop, ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right) :
    UniformApprox (Icc l r) (fun n u => D.density (x + h n * u)) (fun _ => D.density x) := by
  intro ε hε
  have hc := (D.continuous_density x D.location).tendsto
  have hc' := hc.eventually (Metric.ball_mem_nhds (D.density x) hε)
  obtain ⟨T, hT, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc'
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [H.small.eventually_lt_const hδ, hJ] with n hn hJn u hu
  have hu' : |u| ≤ 1 := abs_le.mpr (hS hu)
  have hb : x + h n * u ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (H.positive n)]
    exact (mul_le_of_le_one_right (H.positive n).le hu').trans_lt hn
  have hh := hsub (show x + h n * u ∈ T ∩ Icc D.left D.right from ⟨hδT hb, hJn u hu⟩)
  exact (by simpa [Metric.mem_ball, Real.dist_eq] using hh : |_ - _| < ε).le

theorem uniform_integral_limit {l r : ℝ} {g : ℕ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hg : UniformApprox (Icc l r) g g₀)
    (hi₀ : IntegrableOn g₀ (Icc l r))
    (hi : ∀ᶠ n in atTop, IntegrableOn (g n) (Icc l r)) :
    Tendsto (fun n => ∫ u in Icc l r, g n u) atTop (𝓝 (∫ u in Icc l r, g₀ u)) := by
  let μ := volume.restrict (Icc l r)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (μ.real univ + 1)
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [hi, hg δ hδ] with n hn he
  rw [Real.dist_eq, ← integral_sub hn hi₀]
  have hb : (∀ᵐ u ∂μ, ‖g n u - g₀ u‖ ≤ δ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun u hu => he u hu)
  refine (norm_integral_le_of_norm_le_const hb).trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < μ.real univ + 1)]
  nlinarith

def localWeight (x h : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := g (scaledPoint x h t) / h

theorem localWeight_expectation {ν : Measure ℝ} {p : ℕ} {x h : ℝ}
    (D : LocalDGP ν p x) (hh : 0 < h)
    (g : ℝ → ℝ) (hg : ∀ u ∉ Icc (-1) 1, g u = 0) :
    (∫ t, localWeight x h g t ∂ν) =
      ∫ u in scaledSupport D.support x h, g u * D.density (x + h * u) := by
  simp_rw [localWeight, div_eq_mul_inv, integral_mul_const]
  rw [kernel_change_variables D.measurable_support D.measurable_density D.nonnegative D.law
    x h hh g hg]
  rw [mul_comm h, mul_assoc, mul_inv_cancel₀ hh.ne', mul_one]
  rfl

theorem localWeight_square_bound {ν : Measure ℝ} {p : ℕ} {x h l r : ℝ}
    (D : LocalDGP ν p x) (hh : 0 < h)
    (hW : scaledSupport D.support x h = Icc l r)
    (g : ℝ → ℝ) (hg : ∀ u ∉ Icc (-1) 1, g u = 0)
    {C B : ℝ} (hC : ∀ u ∈ Icc l r, |g u| ≤ C)
    (hB : ∀ u ∈ Icc l r, 0 ≤ D.density (x + h * u) ∧ D.density (x + h * u) ≤ B) :
    (∫ t, (localWeight x h g t) ^ 2 ∂ν) ≤
      (C ^ 2 * B * (volume.restrict (Icc l r)).real univ) / h := by
  have he :
      (∫ t, (localWeight x h g t) ^ 2 ∂ν) =
        (∫ u in Icc l r, g u ^ 2 * D.density (x + h * u)) / h := by
    simp_rw [localWeight, div_pow, div_eq_mul_inv, integral_mul_const]
    rw [kernel_change_variables D.measurable_support D.measurable_density D.nonnegative D.law
      x h hh (fun u => g u ^ 2) (fun u hu => by simp [hg u hu])]
    change h * (∫ u in scaledSupport D.support x h, _) * (h ^ 2)⁻¹ = _
    rw [hW]
    field_simp
  rw [he]
  gcongr
  have hb : ∀ᵐ u ∂(volume.restrict (Icc l r)),
      ‖g u ^ 2 * D.density (x + h * u)‖ ≤ C ^ 2 * B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hB u hu).1)]
    have hc : 0 ≤ C := (abs_nonneg _).trans (hC u hu)
    exact mul_le_mul (by rw [← sq_abs (g u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hC u hu) 2)
      (hB u hu).2 (hB u hu).1 (sq_nonneg C)
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const hb)

end UniformLimits


section MomentLimits

variable {ν : Measure ℝ} {p : ℕ} {x l r : ℝ} {h : ℕ → ℝ}
variable (D : LocalDGP ν p x) (H : Bandwidth p h)
variable (hs : Icc l r ⊆ Icc (-1) 1)
variable (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
  ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right)

include H D hs hW in
theorem localMoment_limits (g : ℕ → ℝ → ℝ) (g₀ : ℝ → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg₀ : ContinuousOn g₀ (Icc l r))
    (hsupp : ∀ n u, u ∉ Icc (-1) 1 → g n u = 0)
    (happrox : UniformApprox (Icc l r) g g₀) :
    Tendsto (fun n => ∫ t, localWeight x (h n) (g n) t ∂ν) atTop
      (𝓝 (D.density x * ∫ u in Icc l r, g₀ u)) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      (∫ t, (localWeight x (h n) (g n) t) ^ 2 ∂ν) ≤ C / h n := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₀
  let C' := max C 0
  have hC' : ∀ u ∈ Icc l r, |g₀ u| ≤ C' :=
    fun u hu => (hC u hu).trans (le_max_left _ _)
  have hC₀ : 0 ≤ C' := le_max_right _ _
  have ha := D.density_uniform H hs (hW.mono (fun _ hn => hn.2))
  have hb := ha.eventually_bounded
    (C := D.density x) (fun _ _ => by simp [abs_of_pos D.positive])
  have hc := happrox.eventually_bounded hC'
  have huv : UniformApprox (Icc l r) (fun n u => g n u * D.density (x + h n * u))
      (fun u => g₀ u * D.density x) :=
    happrox.mul ha hC' (fun _ _ => by simp [abs_of_pos D.positive]) hC₀ D.positive.le
  constructor
  · have hi : ∀ᶠ n in atTop,
        IntegrableOn (fun u => g n u * D.density (x + h n * u)) (Icc l r) := by
      filter_upwards [hc, hb] with n hn₁ hn₂
      refine Integrable.of_bound (((hg n).mul (D.measurable_density.comp
        (by fun_prop))).aestronglyMeasurable) ((C' + 1) * (D.density x + 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hn₁ u hu) (hn₂ u hu) (abs_nonneg _) (by linarith)
    have ht := uniform_integral_limit huv
      ((hg₀.mul continuousOn_const).integrableOn_compact isCompact_Icc) hi
    rw [integral_mul_const, mul_comm _ (D.density x)] at ht
    apply ht.congr'
    filter_upwards [hW] with n hn
    rw [localWeight_expectation D (H.positive n) _ (hsupp n), hn.1]
  · let B := (C' + 1) ^ 2 * (D.density x + 1) * (volume.restrict (Icc l r)).real univ
    refine ⟨B, mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [D.positive])) ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hW, hb, hc] with n hn hn₂ hn₁
    apply localWeight_square_bound D (H.positive n) hn.1 (g n) (hsupp n) hn₁
    intro u hu
    have hmem : u ∈ scaledSupport D.support x (h n) := hn.1 ▸ hu
    exact ⟨D.nonnegative _ hmem.2, (le_abs_self _).trans (hn₂ u hu)⟩

end MomentLimits

section MatrixProbability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem inMeasure_pi {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    {Z : ℕ → Ω → ι → E} {z : ι → E}
    (h : ∀ i, TendstoInMeasure P (fun n ω => Z n ω i) atTop (fun _ => z i)) :
    TendstoInMeasure P Z atTop (fun _ => z) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let S := fun (n : ℕ) (i : ι) => {ω | ε ≤ dist (Z n ω i) (z i)}
  have he (n : ℕ) : {ω | ε ≤ dist (Z n ω) z} = ⋃ i, S n i := by
    ext ω
    simp [S, ← not_lt, dist_pi_lt_iff hε]
  simp_rw [he]
  have hlim := tendsto_finset_sum Finset.univ (fun i _ =>
    tendstoInMeasure_iff_measureReal_dist.mp (h i) ε hε)
  simp only [Finset.sum_const_zero] at hlim
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => measureReal_iUnion_fintype_le (S n)) hlim

theorem inMeasure_finset_sum {ι : Type*} (s : Finset ι) {Z : ι → ℕ → Ω → ℝ}
    {z : ι → ℝ} (hm : ∀ i ∈ s, ∀ n, Measurable (Z i n))
    (h : ∀ i ∈ s, TendstoInMeasure P (Z i) atTop (fun _ => z i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, Z i n ω) atTop (fun _ => ∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inMeasure_of_constant (P := P) (s := fun _ => (0 : ℝ)) tendsto_const_nhds)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine inMeasure_add (hm i (Finset.mem_insert_self _ _))
      (fun n => Finset.measurable_sum _ (fun j hj => hm j (Finset.mem_insert_of_mem hj) n))
      (h i (Finset.mem_insert_self _ _)) (ih
        (fun j hj => hm j (Finset.mem_insert_of_mem hj))
        (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end MatrixProbability


section TailIntegral

def tailIntegral (l r : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Icc l r, g u * below u t

theorem tailIntegral_measurable (l r : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (tailIntegral l r g) := by
  exact ((hg.comp measurable_fst).mul measurable_below).stronglyMeasurable.integral_prod_left.measurable

theorem below_product (u v t : ℝ) : below u t * below v t = below (min u v) t := by
  simp only [below, le_min_iff]
  split_ifs <;> simp_all

theorem below_le_one (t z : ℝ) : 0 ≤ below t z ∧ below t z ≤ 1 := by
  unfold below
  split <;> norm_num

theorem integral_below_window {l r v : ℝ} (hv : v ∈ Icc l r) :
    ∫ t in Icc l r, below v t = v - l := by
  have hei : (fun t => below v t) = (Iic v).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [below, indicator_apply]
  rw [hei, integral_indicator_const _ measurableSet_Iic]
  simp only [Measure.real, Measure.restrict_apply measurableSet_Iic, smul_eq_mul, mul_one]
  have he : Iic v ∩ Icc l r = Icc l v := by
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hv.2⟩⟩
  rw [he, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv.1)]

theorem tailIntegral_bounded (l r : ℝ) (g : ℝ → ℝ) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ u ∈ Icc l r, |g u| ≤ C) (t : ℝ) :
    |tailIntegral l r g t| ≤ C * (volume.restrict (Icc l r)).real univ := by
  change ‖∫ z in Icc l r, g z * below z t‖ ≤ _
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (below_le_one z t).1]
  exact (mul_le_mul_of_nonneg_right (hC z hz) (below_le_one z t).1).trans
    (mul_le_of_le_one_right hC₀ (below_le_one z t).2)

theorem tailIntegral_uniform {l r : ℝ} {g : ℕ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hg : UniformApprox (Icc l r) g g₀)
    (hm : ∀ n, Measurable (g n)) (hm₀ : Measurable g₀)
    {C : ℝ} (hC : ∀ u ∈ Icc l r, |g₀ u| ≤ C) :
    UniformApprox (Icc l r) (fun n => tailIntegral l r (g n)) (tailIntegral l r g₀) := by
  let μ := volume.restrict (Icc l r)
  intro ε hε
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  let δ := ε / (μ.real univ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [hg δ hδ, hg.eventually_bounded hC] with n hn hc t _
  have hi (g : ℝ → ℝ) (hgm : Measurable g) (B : ℝ) (hB : ∀ u ∈ Icc l r, |g u| ≤ B) :
      Integrable (fun u => g u * below u t) μ := by
    have hb : Measurable (fun u => below u t) :=
      measurable_below.comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound (hgm.mul hb).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (below_le_one u t).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (below_le_one u t).2).trans (hB u hu)
  unfold tailIntegral
  rw [← integral_sub (hi _ (hm n) _ hc) (hi _ hm₀ _ hC)]
  have hb : (∀ᵐ u ∂μ, ‖g n u * below u t - g₀ u * below u t‖ ≤ δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (below_le_one u t).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (below_le_one u t).2).trans (hn u hu)
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < μ.real univ + 1)]
  nlinarith

theorem tailIntegral_mean {l r : ℝ} {g : ℝ → ℝ} (hm : Measurable g)
    (C : ℝ) (hC : ∀ u, |g u| ≤ C) :
    (∫ t in Icc l r, tailIntegral l r g t) =
      ∫ u in Icc l r, g u * (u - l) := by
  let μ := volume.restrict (Icc l r)
  unfold tailIntegral
  rw [← bounded_fubini μ μ (fun u t => g u * below u t)
    ((hm.comp measurable_fst).mul measurable_below) C (fun u t => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (below_abs_le u t)).trans (hC u))]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => ?_))
  dsimp only
  rw [integral_const_mul, integral_below_window hu]

theorem tailIntegral_square {l r : ℝ} {g : ℝ → ℝ} (hm : Measurable g)
    (C : ℝ) (hC : ∀ u, |g u| ≤ C) :
    (∫ t in Icc l r, (tailIntegral l r g t) ^ 2) =
      ∫ u in Icc l r, ∫ v in Icc l r, g u * g v * (min u v - l) := by
  let μ := volume.restrict (Icc l r)
  unfold tailIntegral
  rw [bounded_square_integral μ μ (fun u t => g u * below u t)
    ((hm.comp measurable_fst).mul measurable_below) C (fun u t => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (below_abs_le u t)).trans (hC u))]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => ?_))
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun v hv => ?_))
  have hvu : min u v ∈ Icc l r := ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩
  calc
    _ = ∫ b in Icc l r, (g u * g v) * below (min u v) b := by
      apply integral_congr_ae
      exact ae_of_all _ (fun b => by dsimp only; rw [← below_product]; ring)
    _ = _ := by rw [integral_const_mul, integral_below_window hvu]

end TailIntegral


section ProjectedVariance

variable {p : ℕ} {l r f : ℝ} {K : ℝ → ℝ}

def equivalentKernel (p : ℕ) (s : Set ℝ) (K : ℝ → ℝ) (f : ℝ) (u : ℝ) : ℝ :=
  ∑ i : Coordinate p, (gram (p := p) s K f)⁻¹ 1 i * (basisValue u i * K u)

theorem equivalentKernel_moment (A : Matrix (Coordinate p) (Coordinate p) ℝ)
    (hA : A = gram (Icc l r) K f) (hd : IsUnit A.det) (hK : ContinuousOn K (Icc l r))
    (j : Coordinate p) :
    f * ∫ u in Icc l r, equivalentKernel p (Icc l r) K f u * basisValue u j =
      (1 : Matrix (Coordinate p) (Coordinate p) ℝ) 1 j := by
  unfold equivalentKernel
  simp_rw [← hA, Finset.sum_mul]
  have hi (i : Coordinate p) :
      IntegrableOn (fun u => A⁻¹ 1 i * (basisValue u i * K u) * basisValue u j) (Icc l r) :=
    ((continuousOn_const.mul ((continuous_basis i).continuousOn.mul hK)).mul
      (continuous_basis j).continuousOn).integrableOn_compact isCompact_Icc
  rw [integral_finset_sum _ (fun i _ => hi i), Finset.mul_sum, ← nonsing_inv_mul A hd]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hentry : A i j = f * ∫ u in Icc l r, basisValue u i * basisValue u j * K u := by
    rw [hA]
    rfl
  rw [hentry]
  have he :
      (∫ u in Icc l r, A⁻¹ 1 i * (basisValue u i * K u) * basisValue u j) =
        A⁻¹ 1 i * ∫ u in Icc l r, basisValue u i * basisValue u j * K u := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun _ => by ring))
  rw [he]
  ring

theorem equivalentKernel_projected_covariance (hK : ContinuousOn K (Icc l r)) :
    leadingVariance p (Icc l r) K f =
      f ^ 3 * ∫ u in Icc l r, ∫ v in Icc l r,
        equivalentKernel p (Icc l r) K f u * equivalentKernel p (Icc l r) K f v * min u v := by
  let A : Matrix (Coordinate p) (Coordinate p) ℝ := gram (Icc l r) K f
  let Q : Coordinate p → ℝ → ℝ := fun i u => A⁻¹ 1 i * (basisValue u i * K u)
  have hSym : (A⁻¹)ᵀ = A⁻¹ := by
    rw [transpose_nonsing_inv]
    exact congrArg Inv.inv (gram_transpose (Icc l r) K f)
  have ha (i : Coordinate p) : A⁻¹ i 1 = A⁻¹ 1 i := congrFun (congrFun hSym 1) i
  have hqc (i : Coordinate p) : ContinuousOn (Q i) (Icc l r) :=
    continuousOn_const.mul ((continuous_basis i).continuousOn.mul hK)
  let μ := volume.restrict (Icc l r)
  have hi (i j : Coordinate p) :
      Integrable (fun z : ℝ × ℝ => Q i z.1 * Q j z.2 * min z.1 z.2) (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (((hqc i).comp continuous_fst.continuousOn (fun _ hz => hz.1)).mul
      ((hqc j).comp continuous_snd.continuousOn (fun _ hz => hz.2))).mul
        (continuous_fst.min continuous_snd).continuousOn
  have he (u v : ℝ) :
      equivalentKernel p (Icc l r) K f u * equivalentKernel p (Icc l r) K f v * min u v =
        ∑ i : Coordinate p, ∑ j : Coordinate p, Q i u * Q j v * min u v := by
    change (∑ i : Coordinate p, Q i u) * (∑ j : Coordinate p, Q j v) * min u v = _
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum, Finset.sum_mul])
  simp_rw [he]
  have hj (u : ℝ) (i j : Coordinate p) :
      IntegrableOn (fun v => Q i u * Q j v * min u v) (Icc l r) :=
    ((continuousOn_const.mul (hqc j)).mul
      (continuous_const.min continuous_id).continuousOn).integrableOn_compact isCompact_Icc
  have hsplit (u : ℝ) :
      (∫ v in Icc l r, ∑ i : Coordinate p, ∑ j : Coordinate p, Q i u * Q j v * min u v) =
        ∑ i : Coordinate p, ∑ j : Coordinate p, ∫ v in Icc l r, Q i u * Q j v * min u v := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hj u i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finset_sum _ (fun j _ => hj u i j))
  simp_rw [hsplit]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (hi i j).integral_prod_left))]
  rw [Finset.mul_sum]
  change ((A⁻¹ * covarianceMoment (Icc l r) K f * A⁻¹ : Matrix (Coordinate p) (Coordinate p) ℝ)) 1 1 = _
  simp only [Matrix.mul_apply, Finset.sum_mul, ha]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum (μ := μ) Finset.univ (fun j _ => (hi i j).integral_prod_left), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hinner (u : ℝ) (v : ℝ) :
      Q i u * Q j v * min u v = (A⁻¹ 1 i * A⁻¹ 1 j) *
        (min u v * basisValue u i * basisValue v j * K u * K v) := by
    unfold Q
    ring
  simp_rw [hinner, integral_const_mul]
  unfold covarianceMoment
  ring

end ProjectedVariance


section DistributionLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Lindeberg–Feller triangular-array central limit theorem in the form
    invoked via the Lindeberg condition in Supplement §7.3. -/
axiom lindebergFeller (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (hm : ∀ n i, Measurable (Y n i))
    (hi : ∀ n, iIndepFun (Y n) P)
    (h₂ : ∀ n i, MemLp (Y n i) 2 P)
    (hz : ∀ n i, ∫ ω, Y n i ω ∂P = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ ω, (Y n i ω) ^ 2 ∂P) atTop (𝓝 1))
    (hL : ∀ ε > (0 : ℝ), Tendsto (fun n =>
      ∑ i, ∫ ω in {ω | ε ≤ |Y n i ω|}, (Y n i ω) ^ 2 ∂P) atTop (𝓝 0)) :
    distributionConverges P (fun n ω => ∑ i, Y n i ω) (gaussianReal 0 1)

theorem criterion_of_small_summands (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (hm : ∀ n i, Measurable (Y n i))
    (hi : ∀ n, iIndepFun (Y n) P)
    (h₂ : ∀ n i, MemLp (Y n i) 2 P)
    (hz : ∀ n i, ∫ ω, Y n i ω ∂P = 0)
    (hvar : Tendsto (fun n => ∑ i, ∫ ω, (Y n i ω) ^ 2 ∂P) atTop (𝓝 1))
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ω, |Y n i ω| < ε) :
    distributionConverges P (fun n ω => ∑ i, Y n i ω) (gaussianReal 0 1) :=
  lindebergFeller Y hm hi h₂ hz hvar (fun ε hε => by
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall ε hε] with n hn
    have he (i : Fin n) : {ω | ε ≤ |Y n i ω|} = ∅ := by
      ext ω
      simp [(hn i ω).not_ge]
    simp [he])

theorem cdf_continuous_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] :
    Continuous (fun y : ℝ => ν.real (Iic y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  let g := fun (t z : ℝ) => below t z
  have he (t : ℝ) : ν.real (Iic t) = ∫ z, g t z ∂ν := by
    rw [below_expectation, cdf_eq_real]
  unfold ContinuousAt
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall (fun t =>
      (measurable_below.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable))
    (Eventually.of_forall (fun t => ae_of_all _ (below_abs_le t))) (integrable_const _) ?_
  filter_upwards [ν.ae_ne y] with z hz
  rcases lt_or_gt_of_ne hz with h | h
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_nhds h] with t ht
    simp [g, below, h.le, (show z < t from ht).le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [g, below, h.not_ge, (show t < z from ht).not_ge]

theorem distribution_add_small {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν]
    {Y R : ℕ → Ω → ℝ} (hY : distributionConverges P Y ν) (hR : EpsSmall P R) :
    distributionConverges P (fun n ω => Y n ω + R n ω) ν := by
  intro y
  let F := fun t : ℝ => ν.real (Iic t)
  have hF := cdf_continuous_of_noAtoms ν
  simp only [EpsSmall, tendstoInMeasure_iff_measureReal_norm, sub_zero, Real.norm_eq_abs] at hR
  have hbounds (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
      P.real {ω | Y n ω ≤ y - ε} - P.real {ω | ε ≤ |R n ω|} ≤
       P.real {ω | Y n ω + R n ω ≤ y} ∧
      P.real {ω | Y n ω + R n ω ≤ y} ≤
       P.real {ω | Y n ω ≤ y + ε} + P.real {ω | ε ≤ |R n ω|} := by
    let S := {ω | Y n ω + R n ω ≤ y}
    let T := {ω | ε ≤ |R n ω|}
    have hL : {ω | Y n ω ≤ y - ε} ⊆ S ∪ T := by
      intro ω hω
      by_cases ht : ω ∈ T
      · exact Or.inr ht
      · left
        have ht' : |R n ω| < ε := lt_of_not_ge ht
        change Y n ω ≤ y - ε at hω
        show Y n ω + R n ω ≤ y
        linarith [le_abs_self (R n ω)]
    have hU : S ⊆ {ω | Y n ω ≤ y + ε} ∪ T := by
      intro ω hω
      by_cases ht : ω ∈ T
      · exact Or.inr ht
      · left
        have ht' : |R n ω| < ε := lt_of_not_ge ht
        change Y n ω + R n ω ≤ y at hω
        show Y n ω ≤ y + ε
        linarith [neg_abs_le (R n ω)]
    exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono (μ := P) hL).trans
      (measureReal_union_le _ _)), (measureReal_mono (μ := P) hU).trans
      (measureReal_union_le _ _)⟩
  rw [tendsto_order]
  constructor
  · intro c hc
    have hh := (hF.continuousAt (x := y)).eventually_const_lt hc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hh
    have ht : y - δ / 2 ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hε : 0 < δ / 2 := by linarith
    have hal := (hY (y - δ / 2)).sub (hR (δ / 2) hε)
    rw [sub_zero] at hal
    filter_upwards [hal.eventually_const_lt (hball ht)] with n hn
    exact hn.trans_le (hbounds _ hε n).1
  · intro c hc
    have hh := (hF.continuousAt (x := y)).eventually_lt_const hc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hh
    have ht : y + δ / 2 ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hε : 0 < δ / 2 := by linarith
    have hal := (hY (y + δ / 2)).add (hR (δ / 2) hε)
    rw [add_zero] at hal
    filter_upwards [hal.eventually_lt_const (hball ht)] with n hn
    exact (hbounds _ hε n).2.trans_lt hn

end DistributionLimits


section InfluenceTerm

variable {ν : Measure ℝ} {p : ℕ} {x l r : ℝ} {h : ℕ → ℝ}

def windowDensity (D : LocalDGP ν p x) (h : ℝ) (u : ℝ) : ℝ :=
  (Icc D.left D.right).indicator D.density (x + h * u)

def rawInfluence (D : LocalDGP ν p x) (l r h : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ioc l r).indicator (tailIntegral l r (fun u => q u * windowDensity D h u))
    (scaledPoint x h t)

theorem windowDensity_measurable (D : LocalDGP ν p x) (h : ℝ) :
    Measurable (windowDensity D h) :=
  (D.measurable_density.indicator measurableSet_Icc).comp (by fun_prop)

theorem windowDensity_bounded (D : LocalDGP ν p x) :
    ∃ B ≥ (0 : ℝ), ∀ h u, |windowDensity D h u| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn D.continuous_density
  refine ⟨max C 0, le_max_right _ _, fun h u => ?_⟩
  unfold windowDensity
  by_cases hu : x + h * u ∈ Icc D.left D.right
  · rw [indicator_of_mem hu]
    exact (hC _ hu).trans (le_max_left _ _)
  · rw [indicator_of_notMem hu, abs_zero]
    exact le_max_right _ _

theorem rawInfluence_measurable (D : LocalDGP ν p x) (l r h : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (rawInfluence D l r h q) :=
  ((tailIntegral_measurable l r (hq.mul (windowDensity_measurable D h))).indicator
    measurableSet_Ioc).comp (by unfold scaledPoint; fun_prop)

theorem rawInfluence_bounded (D : LocalDGP ν p x) (l r : ℝ) {q : ℝ → ℝ}
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ u, |q u| ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ h t, |rawInfluence D l r h q t| ≤ B := by
  obtain ⟨B, hB₀, hB⟩ := windowDensity_bounded D
  let M := (C * B) * (volume.restrict (Icc l r)).real univ
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC₀ hB₀) ENNReal.toReal_nonneg
  refine ⟨M, hM, fun h t => ?_⟩
  unfold rawInfluence
  by_cases ht : scaledPoint x h t ∈ Ioc l r
  · rw [indicator_of_mem ht]
    apply tailIntegral_bounded l r _ (mul_nonneg hC₀ hB₀)
    intro u _
    rw [abs_mul]
    exact mul_le_mul (hC u) (hB h u) (abs_nonneg _) hC₀
  · simpa [indicator_of_notMem ht] using hM

theorem rawInfluence_power_expectation (D : LocalDGP ν p x) {h : ℝ} (hh : 0 < h)
    (hs : Icc l r ⊆ Icc (-1) 1)
    (hW : scaledSupport D.support x h = Icc l r)
    (hJ : ∀ u ∈ Icc l r, x + h * u ∈ Icc D.left D.right)
    (q : ℝ → ℝ) (k : ℕ) (hk : k ≠ 0) :
    (∫ t, (rawInfluence D l r h q t) ^ k ∂ν) =
      h * ∫ u in Icc l r,
        (tailIntegral l r (fun v => q v * windowDensity D h v) u) ^ k * windowDensity D h u := by
  let g := fun u => ((Ioc l r).indicator
    (tailIntegral l r (fun v => q v * windowDensity D h v)) u) ^ k
  change (∫ t, g (scaledPoint x h t) ∂ν) = _
  have hcut (u : ℝ) (hu : u ∉ Icc (-1) 1) : g u = 0 := by
    simp [g, indicator_of_notMem (fun h => hu (hs (Ioc_subset_Icc_self h))), hk]
  rw [kernel_change_variables D.measurable_support D.measurable_density D.nonnegative D.law
    x h hh g hcut]
  change h * (∫ u in scaledSupport D.support x h, _) = _
  rw [hW]
  congr 1
  apply integral_congr_ae
  have hl : ∀ᵐ u ∂volume.restrict (Icc l r), u ≠ l :=
    ae_restrict_le (volume.ae_ne l)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hl] with u hu hlu
  have hu' : u ∈ Ioc l r := ⟨lt_of_le_of_ne hu.1 hlu.symm, hu.2⟩
  rw [show g u = (tailIntegral l r (fun v => q v * windowDensity D h v) u) ^ k by
    simp [g, indicator_of_mem hu']]
  rw [windowDensity, indicator_of_mem (hJ u hu)]

theorem rawInfluence_moments (D : LocalDGP ν p x) (H : Bandwidth p h)
    (hs : Icc l r ⊆ Icc (-1) 1)
    (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
      ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right)
    (q : ℝ → ℝ) (hm : Measurable q) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ u, |q u| ≤ C) :
    ∀ k : ℕ, k ≠ 0 →
      Tendsto (fun n => (∫ t, (rawInfluence D l r (h n) q t) ^ k ∂ν) / h n) atTop
        (𝓝 (∫ u in Icc l r,
          (tailIntegral l r (fun v => q v * D.density x) u) ^ k * D.density x)) := by
  let f := D.density x
  let g := fun n v => q v * windowDensity D (h n) v
  let g₀ := fun v => q v * f
  have ha0 : UniformApprox (Icc l r) (fun n u => windowDensity D (h n) u) (fun _ => f) := by
    intro ε hε
    filter_upwards [D.density_uniform H hs (hW.mono (fun _ hn => hn.2)) ε hε, hW]
      with n hn hn' u hu
    simpa only [windowDensity, indicator_of_mem (hn'.2 u hu)] using hn u hu
  have hgf : ∀ u, |g₀ u| ≤ C * f := by
    intro u
    rw [show g₀ u = q u * f from rfl, abs_mul, abs_of_pos D.positive]
    exact mul_le_mul_of_nonneg_right (hC u) D.positive.le
  have ha : UniformApprox (Icc l r) g g₀ :=
    (uniform_constant _ q).mul ha0 (fun u _ => hC u)
      (fun _ _ => by simp [f, abs_of_pos D.positive]) hC₀ D.positive.le
  have hg (n : ℕ) : Measurable (g n) := hm.mul (windowDensity_measurable D _)
  have hg₀ : Measurable g₀ := hm.mul measurable_const
  let G := fun n => tailIntegral l r (g n)
  let G₀ := tailIntegral l r g₀
  have hG : UniformApprox (Icc l r) G G₀ :=
    tailIntegral_uniform ha hg hg₀ (fun u _ => hgf u)
  let B := (C * f) * (volume.restrict (Icc l r)).real univ
  have hB₀ : 0 ≤ B := mul_nonneg (mul_nonneg hC₀ D.positive.le) ENNReal.toReal_nonneg
  have hB (u : ℝ) : |G₀ u| ≤ B :=
    tailIntegral_bounded _ _ _ (mul_nonneg hC₀ D.positive.le) (fun u _ => hgf u) u
  have hpw : ∀ k : ℕ, UniformApprox (Icc l r) (fun n u => (G n u) ^ k) (fun u => (G₀ u) ^ k) := by
    intro k
    induction k with
    | zero => simpa using uniform_constant (Icc l r) (fun _ => (1 : ℝ))
    | succ k hk =>
      simp only [pow_succ]
      exact hk.mul hG (fun u _ => by rw [abs_pow]; gcongr; exact hB u)
        (fun u _ => hB u) (pow_nonneg hB₀ _) hB₀
  intro k hk
  have hmul := (hpw k).mul ha0
    (C := B ^ k) (B := f)
    (fun u _ => by rw [abs_pow]; gcongr; exact hB u)
    (fun _ _ => abs_of_pos D.positive ▸ le_rfl)
    (pow_nonneg hB₀ _) D.positive.le
  have hm₀ : Measurable (fun u => G₀ u ^ k * f) :=
    ((tailIntegral_measurable l r hg₀).pow_const k).mul measurable_const
  have hb₀ (u : ℝ) : |G₀ u ^ k * f| ≤ B ^ k * f := by
    rw [abs_mul, abs_pow, abs_of_pos D.positive]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB u) _) D.positive.le
  have hI₀ : IntegrableOn (fun u => G₀ u ^ k * f) (Icc l r) :=
    Integrable.of_bound hm₀.aestronglyMeasurable _ (ae_of_all _ hb₀)
  have hI : ∀ᶠ n in atTop, IntegrableOn
      (fun u => G n u ^ k * windowDensity D (h n) u) (Icc l r) := by
    filter_upwards [hmul.eventually_bounded (fun u _ => hb₀ u)] with n hn
    have hmn : Measurable (fun u => G n u ^ k * windowDensity D (h n) u) :=
      ((tailIntegral_measurable l r (hg n)).pow_const k).mul (windowDensity_measurable D (h n))
    exact Integrable.of_bound hmn.aestronglyMeasurable _ ((ae_restrict_mem measurableSet_Icc).mono
      (fun u hu => hn u hu))
  apply (uniform_integral_limit hmul hI₀ hI).congr'
  filter_upwards [hW] with n hn
  rw [rawInfluence_power_expectation D (H.positive n) hs hn.1 hn.2 q k hk,
    mul_div_cancel_left₀ _ (H.positive n).ne']

end InfluenceTerm


section InfluenceCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
  (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)

def noiseScale (n : ℕ) (h : ℝ) : ℝ := Real.sqrt n / Real.sqrt h

theorem noiseScale_sq (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    noiseScale n h ^ 2 = (n : ℝ) / h := by
  rw [noiseScale, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hh]

theorem centered_square_expectation (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ)
    (hB : ∀ t, |g t| ≤ B) :
    (∫ t, (g t - ∫ y, g y ∂ν) ^ 2 ∂ν) =
      (∫ t, (g t) ^ 2 ∂ν) - (∫ t, g t ∂ν) ^ 2 := by
  let m := ∫ y, g y ∂ν
  have hgi := bounded_memLp ν g hg B hB
  have he := variance_eq_sub (μ := ν) hgi
  rw [variance_eq_integral hg.aemeasurable] at he
  simpa [pow_two] using he

theorem centeredInfluence_moments {p : ℕ} {x l r : ℝ} {h : ℕ → ℝ}
    (D : LocalDGP ν p x) (H : Bandwidth p h)
    (hs : Icc l r ⊆ Icc (-1) 1)
    (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
      ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right)
    (q : ℝ → ℝ) (hq : Measurable q) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ u, |q u| ≤ C) :
    let W := fun n => rawInfluence D l r (h n) q
    let Z := fun n t => W n t - ∫ y, W n y ∂ν
    Tendsto (fun n => (∫ t, (Z n t) ^ 2 ∂ν) / h n) atTop
      (𝓝 (∫ u in Icc l r, (tailIntegral l r (fun v => q v * D.density x) u) ^ 2 * D.density x)) := by
  dsimp only
  let W := fun n => rawInfluence D l r (h n) q
  let m := fun n => ∫ y, W n y ∂ν
  let V := ∫ u in Icc l r, (tailIntegral l r (fun v => q v * D.density x) u) ^ 2 * D.density x
  obtain ⟨B, _, hB⟩ := rawInfluence_bounded D l r C hC₀ hC
  have ht₁ := rawInfluence_moments D H hs hW q hq C hC₀ hC 1 (by decide)
  simp only [pow_one] at ht₁
  have ht₂ := rawInfluence_moments D H hs hW q hq C hC₀ hC 2 (by decide)
  change Tendsto (fun n => (∫ t, (W n t - m n) ^ 2 ∂ν) / h n) atTop (𝓝 V)
  have hiden (n : ℕ) :
      (∫ t, (W n t - m n) ^ 2 ∂ν) / h n =
        (∫ t, (W n t) ^ 2 ∂ν) / h n - h n * (m n / h n) ^ 2 := by
    rw [centered_square_expectation (W n) (rawInfluence_measurable D _ _ _ hq) B (hB _)]
    change ((∫ t, (W n t) ^ 2 ∂ν) - m n ^ 2) / h n = _
    field_simp [(H.positive n).ne']
  simp_rw [hiden]
  have hT := ht₂.sub (H.small.mul (ht₁.pow 2))
  simpa only [zero_mul, sub_zero] using hT

include hm hlaw hi in
theorem centered_mean_limit {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, Measurable (g n)) (B : ℝ)
    (hB : ∀ n t, |g n t| ≤ B) (hzero : ∀ n, ∫ t, g n t ∂ν = 0)
    {V : ℝ} (hV : 0 < V)
    (hlim : Tendsto (fun n => (∫ t, (g n t) ^ 2 ∂ν) / h n) atTop (𝓝 V)) :
    distributionConverges P
      (fun n ω => (noiseScale n (h n) / Real.sqrt V) *
        sampleMean n (fun i => g n (X i ω))) (gaussianReal 0 1) := by
  let a := fun n : ℕ => Real.sqrt n * Real.sqrt (h n) * Real.sqrt V
  let Y := fun n (i : Fin n) ω => g n (X i ω) / a n
  have ha (n : ℕ) (hn : 0 < n) : 0 < a n := by
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn))
      (Real.sqrt_pos.mpr (hh n))) (Real.sqrt_pos.mpr hV)
  have ha₂ (n : ℕ) : a n ^ 2 = (n : ℝ) * h n * V := by
    simp [a, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hh n).le, Real.sq_sqrt hV.le]
  have hY (n : ℕ) (i : Fin n) : Measurable (Y n i) := (hg n).comp (hm i) |>.div_const _
  have hb (n : ℕ) (i : Fin n) (ω : Ω) : |Y n i ω| ≤ B / |a n| := by
    rw [show Y n i ω = g n (X i ω) / a n from rfl, abs_div]
    exact div_le_div_of_nonneg_right (hB n _) (abs_nonneg _)
  have hind (n : ℕ) : iIndepFun (Y n) P :=
    (hi.precomp (g := fun i : Fin n => i.val) Fin.val_injective).comp
      (fun _ => fun t => g n t / a n) (fun _ => (hg n).div_const _)
  have hy0 (n : ℕ) (i : Fin n) : ∫ ω, Y n i ω ∂P = 0 := by
    simp only [Y, integral_div, expectation_of_iid hm hlaw (g n) (hg n), hzero, zero_div]
  have hvar :
      Tendsto (fun n => ∑ i : Fin n, ∫ ω, (Y n i ω) ^ 2 ∂P) atTop (𝓝 1) := by
    have ht := hlim.div_const V
    rw [div_self hV.ne'] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Y, div_pow, integral_div, expectation_of_iid hm hlaw
      (fun t => (g n t) ^ 2) ((hg n).pow_const 2), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ha₂]
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [(hh n).ne', hV.ne', hn₀]
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ω, |Y n i ω| < ε := by
    intro ε hε
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_atTop.1 hnh ((B / ε) ^ 2 / V + 1))] with n hn hbig i ω
    have h₁ : (B / ε) ^ 2 < a n ^ 2 := by
      rw [ha₂]
      have hh' := mul_le_mul_of_nonneg_right hbig hV.le
      have he : ((B / ε) ^ 2 / V + 1) * V = (B / ε) ^ 2 + V := by field_simp
      rw [he] at hh'
      linarith
    have h₂ : B / ε < a n :=
      (sq_lt_sq₀ (div_nonneg hB₀ hε.le) (ha n hn).le).mp h₁
    apply (hb n i ω).trans_lt
    rw [abs_of_pos (ha n hn), div_lt_iff₀ (ha n hn)]
    linarith [(div_lt_iff₀ hε).mp h₂]
  have hclt := criterion_of_small_summands Y hY hind
    (fun n i => bounded_memLp _ _ (hY n i) _ (hb n i)) hy0 hvar hsmall
  intro y
  apply (hclt y).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₂ : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have he : (∑ i, Y n i ω) =
      (noiseScale n (h n) / Real.sqrt V) * sampleMean n (fun i => g n (X i ω)) := by
    simp only [Y, ← Finset.sum_div, sampleMean, noiseScale, a]
    field_simp [(Real.sqrt_pos.mpr hn').ne', (Real.sqrt_pos.mpr (hh n)).ne',
      (Real.sqrt_pos.mpr hV).ne', hn'.ne']
    rw [hn₂]
  change (∑ i, Y n i ω) ≤ y ↔ _ ≤ y
  rw [he]

end InfluenceCLT


section InfluenceProjection

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℕ} {x l r : ℝ}

theorem below_affine (x h t u : ℝ) (hh : 0 < h) :
    below (x + h * u) t = below u (scaledPoint x h t) := by
  unfold below scaledPoint
  have he : (t - x) / h ≤ u ↔ t ≤ x + h * u := by
    rw [div_le_iff₀ hh]
    constructor <;> intro ht <;> linarith [mul_comm u h]
  simp only [he]

theorem rawInfluence_eq_integral (D : LocalDGP ν p x) (l r h : ℝ) (hh : 0 < h)
    (q : ℝ → ℝ) (t : ℝ) :
    rawInfluence D l r h q t =
      ∫ u in Icc l r, (q u * windowDensity D h u) *
        (below (x + h * u) t - below (x + h * l) t) := by
  unfold rawInfluence
  let w := scaledPoint x h t
  simp_rw [below_affine _ _ _ _ hh]
  by_cases hw : w ∈ Ioc l r
  · rw [indicator_of_mem hw]
    change tailIntegral l r (fun u => q u * windowDensity D h u) w =
      ∫ u in Icc l r, (q u * windowDensity D h u) * (below u w - below l w)
    unfold tailIntegral
    simp [show below l w = 0 by simp [below, hw.1.not_ge]]
  · rw [indicator_of_notMem hw]
    symm
    calc
      _ = ∫ u in Icc l r, (0 : ℝ) := by
        refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => ?_))
        change (q u * windowDensity D h u) * (below u w - below l w) = 0
        by_cases hw₀ : w ≤ l
        · simp [below, hw₀, hw₀.trans hu.1]
        · have hw₁ : r < w := lt_of_not_ge (fun h => hw ⟨lt_of_not_ge hw₀, h⟩)
          simp [below, hw₀, (hu.2.trans_lt hw₁).not_ge]
      _ = 0 := integral_zero _ _

theorem rawInfluence_mean_integral (D : LocalDGP ν p x) (l r h : ℝ) (hh : 0 < h)
    (q : ℝ → ℝ) (hq : Measurable q)
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ u, |q u| ≤ C) :
    (∫ t, rawInfluence D l r h q t ∂ν) =
      ∫ u in Icc l r, (q u * windowDensity D h u) *
        (cdf ν (x + h * u) - cdf ν (x + h * l)) := by
  let μ := volume.restrict (Icc l r)
  let g : ℝ → ℝ → ℝ := fun u t => (q u * windowDensity D h u) *
    (below (x + h * u) t - below (x + h * l) t)
  have hmt : Measurable (fun z : ℝ × ℝ => x + h * z.1) := by fun_prop
  have hgm : Measurable (Function.uncurry g) :=
    ((hq.mul (windowDensity_measurable D h)).comp measurable_fst).mul
      ((measurable_below.comp (hmt.prodMk measurable_snd)).sub
        (measurable_below.comp (measurable_const.prodMk measurable_snd)))
  obtain ⟨B, hB₀, hB⟩ := windowDensity_bounded D
  have hbg (u t : ℝ) : |g u t| ≤ C * B := by
    dsimp [g]
    rw [abs_mul, abs_mul]
    have hdiff : |below (x + h * u) t - below (x + h * l) t| ≤ 1 := by
      obtain ⟨h₁, h₂⟩ := below_le_one (x + h * u) t
      obtain ⟨h₃, h₄⟩ := below_le_one (x + h * l) t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hdiff).trans
      (mul_le_mul (hC u) (hB h u) (abs_nonneg _) hC₀)
  simp_rw [rawInfluence_eq_integral D l r h hh q]
  change (∫ t, ∫ u, g u t ∂μ ∂ν) = _
  rw [← bounded_fubini μ ν g hgm (C * B) hbg]
  apply integral_congr_ae
  refine ae_of_all _ (fun u => ?_)
  have hi (v : ℝ) : Integrable (below v) ν := by
    have hm : Measurable (below v) :=
      measurable_below.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (below_abs_le v))
  change (∫ t, (q u * windowDensity D h u) *
    (below (x + h * u) t - below (x + h * l) t) ∂ν) = _
  rw [integral_const_mul, integral_sub (hi _) (hi _), below_expectation, below_expectation]

theorem projection_split (D : LocalDGP ν p x) {h : ℝ} (hh : 0 < h)
    (hW : scaledSupport D.support x h = Icc l r)
    (hJ : ∀ u ∈ Icc l r, x + h * u ∈ Icc D.left D.right)
    (q : ℝ → ℝ) (hq : Measurable q) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ u, |q u| ≤ C)
    (hqS : ∀ u ∉ Icc (-1) 1, q u = 0) (t : ℝ) :
    linearProjection ν (localWeight x h q) t =
      (rawInfluence D l r h q t - ∫ y, rawInfluence D l r h q y ∂ν) +
        (∫ y, localWeight x h q y ∂ν) * (below (x + h * l) t - cdf ν (x + h * l)) := by
  have hscale (u : ℝ) : scaledPoint x h (x + h * u) = u := by
    unfold scaledPoint
    field_simp
    ring
  let g := fun u => q u * (below (x + h * u) t - cdf ν (x + h * u))
  have hgS (u : ℝ) (hu : u ∉ Icc (-1) 1) : g u = 0 := by simp [g, hqS u hu]
  have he : linearProjection ν (localWeight x h q) t =
      ∫ y, localWeight x h g y ∂ν := by
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    have hrec : x + h * scaledPoint x h y = y := by
      unfold scaledPoint
      field_simp
      ring
    simp only [orderedKernel, localWeight, g, hrec]
    ring
  rw [he, localWeight_expectation D hh g hgS, localWeight_expectation D hh q hqS, hW,
    rawInfluence_eq_integral D l r h hh q, rawInfluence_mean_integral D l r h hh q hq C hC₀ hC]
  let μ := volume.restrict (Icc l r)
  obtain ⟨B, hB₀, hB⟩ := windowDensity_bounded D
  let f := fun u => q u * windowDensity D h u
  have hfm : Measurable f := hq.mul (windowDensity_measurable D h)
  have hfB (u : ℝ) : |f u| ≤ C * B := by
    rw [show f u = q u * windowDensity D h u from rfl, abs_mul]
    exact mul_le_mul (hC u) (hB h u) (abs_nonneg _) hC₀
  have replace (k : ℝ → ℝ) :
      (∫ u in Icc l r, k u * D.density (x + h * u)) =
        ∫ u in Icc l r, k u * windowDensity D h u :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => by
      dsimp only
      rw [windowDensity, indicator_of_mem (hJ u hu)]))
  rw [replace g, replace q]
  let a := fun u => below (x + h * u) t
  let b := fun u => cdf ν (x + h * u)
  have h_a : Measurable a := measurable_below.comp ((show Measurable (fun u => x+h*u) by
    fun_prop).prodMk measurable_const)
  have h_b : Measurable b := (cdf ν).mono.measurable.comp (by fun_prop)
  have hi (k : ℝ → ℝ) (hk : Measurable k) (M : ℝ) (hM : ∀ u, |k u| ≤ M) :
      Integrable (fun u => f u * k u) μ := by
    apply Integrable.of_bound (hfm.mul hk).aestronglyMeasurable (C * B * M)
    refine ae_of_all _ (fun u => ?_)
    change |f u * k u| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hfB u) (hM u) (abs_nonneg _) (mul_nonneg hC₀ hB₀)
  have ha₀ := hi a h_a 1 (fun u => below_abs_le _ _)
  have hb₀ := hi b h_b 1 (fun u => by
    exact abs_le.mpr ⟨by linarith [(cdf_bounds (ν := ν) (x + h * u)).1],
      (cdf_bounds (ν := ν) (x + h * u)).2⟩)
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfB)
  have he' : (∫ u, g u * windowDensity D h u ∂μ) = ∫ u, f u * (a u - b u) ∂μ :=
    integral_congr_ae (ae_of_all _ (fun u => by simp only [g, a, b, f]; ring))
  rw [he']
  change (∫ u, f u * (a u - b u) ∂μ) =
    (∫ u, f u * (a u - a l) ∂μ) - (∫ u, f u * (b u - b l) ∂μ) +
      (∫ u, f u ∂μ) * (a l - b l)
  simp only [mul_sub]
  rw [integral_sub ha₀ hb₀, integral_sub ha₀ (hfi.mul_const _),
    integral_sub hb₀ (hfi.mul_const _), integral_mul_const, integral_mul_const]
  ring

end InfluenceProjection


section SmoothingBias

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℕ} {x l r : ℝ} {h : ℕ → ℝ}

def highestDerivative (D : LocalDGP ν p x) : ℝ :=
  iteratedDerivWithin (p + 2) (cdf ν) (Icc D.left D.right) x

def taylorCoefficients (D : LocalDGP ν p x) (h : ℝ) : Coefficients p :=
  fun j => h ^ j.val * taylorCoeffWithin (cdf ν) j.val (Icc D.left D.right) x

def normalizedTaylorError (D : LocalDGP ν p x) (h u : ℝ) : ℝ :=
  (cdf ν (x + h * u) -
    taylorWithinEval (cdf ν) (p + 1) (Icc D.left D.right) x (x + h * u)) / h ^ (p + 2)

theorem evaluation_taylorCoefficients (D : LocalDGP ν p x) {h : ℝ} (hh : 0 < h)
    (t : ℝ) :
    basisValue (scaledPoint x h t) ⬝ᵥ taylorCoefficients D h =
      taylorWithinEval (cdf ν) (p + 1) (Icc D.left D.right) x t := by
  rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [basisValue, taylorCoefficients, taylorCoeffWithin, smul_eq_mul, scaledPoint]
  rw [div_pow]
  have hne : h ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp

theorem taylorCoefficients_slope (D : LocalDGP ν p x) (h : ℝ) :
    taylorCoefficients D h (1 : Coordinate p) = h * D.density x := by
  have hone : ((1 : Coordinate p) : ℕ) = 1 := rfl
  rw [taylorCoefficients, hone, pow_one, taylorCoeffWithin, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, iteratedDerivWithin_one, D.density_deriv x D.location]

theorem normalizedTaylorError_measurable (D : LocalDGP ν p x) (h : ℝ) :
    Measurable (normalizedTaylorError D h) := by
  unfold normalizedTaylorError
  have ht : Continuous (fun u => taylorWithinEval (cdf ν) (p + 1)
      (Icc D.left D.right) x (x + h * u)) := by
    simp only [taylor_within_apply, smul_eq_mul]
    fun_prop
  exact (((cdf ν).mono.measurable.comp (by fun_prop)).sub ht.measurable).div_const _

theorem normalizedTaylorError_bounded (D : LocalDGP ν p x) (h : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc (-1) 1, |normalizedTaylorError D h u| ≤ C := by
  let g := fun u => taylorWithinEval (cdf ν) (p + 1) (Icc D.left D.right) x (x + h * u)
  have hgc : Continuous g := by
    simp only [g, taylor_within_apply, smul_eq_mul]
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hgc.continuousOn
  refine ⟨(1 + max B 0) / |h ^ (p + 2)|, by positivity, ?_⟩
  intro u hu
  unfold normalizedTaylorError
  rw [abs_div]
  gcongr
  apply (abs_sub_le (cdf ν (x + h * u)) 0 (g u)).trans
  simp only [sub_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (cdf_bounds (ν := ν) (x + h * u)).1]
  exact add_le_add (cdf_bounds (ν := ν) (x + h * u)).2
    ((hB u hu).trans (le_max_left _ _))

theorem taylorError_uniform (D : LocalDGP ν p x) (H : Bandwidth p h)
    (hS : Icc l r ⊆ Icc (-1) 1)
    (hJ : ∀ᶠ n in atTop, ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right) :
    UniformApprox (Icc l r) (fun n => normalizedTaylorError D (h n))
      (fun u => (highestDerivative D / ((p + 2).factorial : ℝ)) * u ^ (p + 2)) := by
  intro ε hε
  have hlo := taylor_isLittleO (convex_Icc D.left D.right) D.location D.smooth
  have hb := hlo.bound hε
  obtain ⟨S, hS', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS'
  filter_upwards [H.small.eventually_lt_const hδ, hJ] with n hn hJn u hu
  have hu₀ : |u| ≤ 1 := abs_le.mpr (hS hu)
  have hb' : x + h n * u ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (H.positive n)]
    exact (mul_le_of_le_one_right (H.positive n).le hu₀).trans_lt hn
  have he := hsub (show x + h n * u ∈ S ∩ Icc D.left D.right from ⟨hball hb', hJn u hu⟩)
  have heq : normalizedTaylorError D (h n) u -
      (highestDerivative D / ((p + 2).factorial : ℝ)) * u ^ (p + 2) =
      (cdf ν (x + h n * u) -
        taylorWithinEval (cdf ν) (p + 2) (Icc D.left D.right) x (x + h n * u)) /
          (h n) ^ (p + 2) := by
    unfold normalizedTaylorError highestDerivative
    rw [taylorWithinEval_succ _ (p + 1), add_sub_cancel_left, mul_pow]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    field_simp [(H.positive n).ne']
    ring
  rw [heq, abs_div, abs_of_pos (pow_pos (H.positive n) _), div_le_iff₀ (pow_pos (H.positive n) _)]
  refine he.trans ?_
  rw [Real.norm_eq_abs, add_sub_cancel_left, mul_pow, abs_mul, abs_of_pos (pow_pos (H.positive n) _),
    abs_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg u) hu₀) (pow_nonneg (H.positive n).le _))
    |> fun hle => by nlinarith [mul_le_mul_of_nonneg_left hle hε.le]

end SmoothingBias


section SampleEstimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {X : ℕ → Ω → ℝ}
variable (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)

def observations (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) : ℝ := X i ω

def weightedMean (X : ℕ → Ω → ℝ) (n : ℕ) (g : ℝ → ℝ) (ω : Ω) : ℝ :=
  sampleMean n (fun i => g (X i ω))

theorem weightedMean_measurable (hm : ∀ i, Measurable (X i))
    (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (weightedMean X n g) :=
  (Finset.measurable_sum _ (fun i _ => hg.comp (hm (i : Fin n)))).div_const _

include hm hlaw hi in
theorem scaled_mean_centered_small {p : ℕ} {h : ℕ → ℝ} (H : Bandwidth p h)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, Measurable (g n)) (C : ℕ → ℝ) (hC : ∀ n t, |g n t| ≤ C n)
    (B : ℝ) (hB : ∀ᶠ n in atTop, (∫ t, (g n t) ^ 2 ∂ν) ≤ B / h n) :
    EpsSmall P (fun n ω => (h n).sqrt⁻¹ * (weightedMean X n (g n) ω - ∫ t, g n t ∂ν)) := by
  apply sampleMean_centered_small hm hlaw hi g hg C hC
  have hlim := (tendsto_inv_atTop_zero.comp H.diverging).const_mul B
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun n => mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _)))
  · filter_upwards [hB] with n hn
    calc
      _ ≤ ((h n).sqrt⁻¹ ^ 2 / (n : ℝ)) * (B / h n) :=
        mul_le_mul_of_nonneg_left hn (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      _ = B * ((n : ℝ) * h n ^ 2)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (H.positive n).le]
        simp [div_eq_mul_inv, mul_inv]
        ring

include hm hlaw hi in
theorem mean_consistency_from_localMoments {p : ℕ} {h : ℕ → ℝ} (H : Bandwidth p h)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, Measurable (g n)) (C : ℕ → ℝ) (hC : ∀ n t, |g n t| ≤ C n)
    (B : ℝ) (hB : ∀ᶠ n in atTop, (∫ t, (g n t) ^ 2 ∂ν) ≤ B / h n)
    {m : ℝ} (hlim : Tendsto (fun n => ∫ t, g n t ∂ν) atTop (𝓝 m)) :
    TendstoInMeasure P (fun n => weightedMean X n (g n)) atTop (fun _ => m) := by
  let s := fun n => Real.sqrt (h n)
  let Z := fun n ω => (s n)⁻¹ * (weightedMean X n (g n) ω - ∫ t, g n t ∂ν)
  have hz : EpsSmall P Z := scaled_mean_centered_small hm hlaw hi H g hg C hC B hB
  have hmz (n : ℕ) : Measurable (Z n) :=
    measurable_const.mul ((weightedMean_measurable hm n (hg n)).sub measurable_const)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp H.small
  have hsmall := inMeasure_mul (P := P) (a := 0) (b := 0) (fun _ => measurable_const) hmz
    (inMeasure_of_constant (s := s) (by simpa using hs)) hz
  have hsum := inMeasure_add (P := P) (a := 0) (b := m)
    (fun n => measurable_const.mul (hmz n)) (fun _ => measurable_const)
    (show TendstoInMeasure P _ atTop (fun _ => 0) from by simpa using hsmall)
    (inMeasure_of_constant hlim)
  rw [zero_add] at hsum
  apply TendstoInMeasure.congr_left _ hsum
  intro n
  exact ae_of_all _ (fun ω => by
    have hs' : s n ≠ 0 := (Real.sqrt_pos.mpr (H.positive n)).ne'
    dsimp only [Z]
    rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul, sub_add_cancel])

include hm hlaw hi in
theorem weightedMean_scaled_tight {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, Measurable (g n)) (C : ℝ) (hC : ∀ n t, |g n t| ≤ C)
    (hzero : ∀ n, ∫ t, g n t ∂ν = 0)
    {V : ℝ} (hv : Tendsto (fun n => (∫ t, (g n t) ^ 2 ∂ν) / h n) atTop (𝓝 V)) :
    boundedInProbability P (fun n ω => noiseScale n (h n) * weightedMean X n (g n) ω) := by
  let Z := fun n ω => noiseScale n (h n) * weightedMean X n (g n) ω
  have hmZ (n : ℕ) : Measurable (Z n) :=
    measurable_const.mul (weightedMean_measurable hm n (hg n))
  refine tight_of_secondMoment hmZ ?_ (V + 1) ?_
  · intro n
    have hLp (i : Fin n) : MemLp (fun ω => g n (X i ω)) 2 P :=
      bounded_memLp _ _ ((hg n).comp (hm i)) C (fun ω => hC n (X i ω))
    have hs : MemLp (fun ω => ∑ i : Fin n, g n (X i ω)) 2 P :=
      memLp_finset_sum _ (fun i _ => hLp i)
    exact ((hs.const_mul ((n : ℝ)⁻¹)).const_mul (noiseScale n (h n))).integrable_sq.congr
      (ae_of_all _ (fun ω => by simp [Z, weightedMean, sampleMean, div_eq_mul_inv, mul_comm]))
  · filter_upwards [hv.eventually_lt_const (show V < V + 1 by linarith),
      eventually_ge_atTop 1] with n hv' hn
    change (∫ ω, (noiseScale n (h n) * sampleMean n (fun i => g n (X i ω))) ^ 2 ∂P) ≤ _
    simp_rw [mul_pow, integral_const_mul]
    rw [mean_secondMoment hm hlaw hi n hn (g n) (hg n) C (hC n) (hzero n),
      noiseScale_sq _ (hh n).le]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact le_of_eq_of_le (by field_simp [hn', (hh n).ne']) hv'.le

def quadraticRemainder (ν : Measure ℝ) (X : ℕ → Ω → ℝ) (w : ℝ → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  offDiagonal (fun i j : Fin n => degenerateKernel ν w (X i ω) (X j ω)) / (n : ℝ) ^ 2

include hm hlaw hi in
theorem quadraticRemainder_small {p : ℕ} {h : ℕ → ℝ} (H : Bandwidth p h)
    (w : ℕ → ℝ → ℝ) (hw : ∀ n, Measurable (w n)) (C : ℕ → ℝ)
    (hC : ∀ n t, |w n t| ≤ C n)
    (B : ℝ) (hB : ∀ᶠ n in atTop, (∫ t, (w n t) ^ 2 ∂ν) ≤ B / h n) :
    EpsSmall P (fun n ω => noiseScale n (h n) * quadraticRemainder ν X (w n) n ω) := by
  let Q := fun n => symmetricKernel ν (w n)
  let S := fun n => (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)
  let Z := fun n ω => noiseScale n (h n) * quadraticRemainder ν X (w n) n ω
  have hQm (n : ℕ) : Measurable (Function.uncurry (Q n)) :=
    (degenerateKernel_measurable (hw n)).add
      ((degenerateKernel_measurable (hw n)).comp measurable_swap)
  have hq (n : ℕ) (s t : ℝ) : |Q n s t| ≤ 4 * C n := by
    have h₁ := degenerateKernel_bound (ν := ν) (C n) (hC n) s t
    have h₂ := degenerateKernel_bound (ν := ν) (C n) (hC n) t s
    exact (abs_add_le _ _).trans (by linarith)
  have hdecomp (n : ℕ) (ω : Ω) :
      Z n ω = noiseScale n (h n) * (∑ ij ∈ S n, Q n (X ij.1 ω) (X ij.2 ω)) / (n : ℝ) ^ 2 := by
    unfold Z quadraticRemainder
    rw [offDiagonal_symmetric, mul_div_assoc]
    rfl
  have hZ₁ (n : ℕ) : Measurable (Z n) := by
    have he : Z n = fun ω => noiseScale n (h n) *
        (∑ ij ∈ S n, Q n (X ij.1 ω) (X ij.2 ω)) / (n : ℝ) ^ 2 := funext (hdecomp n)
    rw [he]
    have hmi (ij : Fin n × Fin n) : Measurable (fun ω => Q n (X ij.1 ω) (X ij.2 ω)) :=
      (hQm n).comp ((hm ij.1).prodMk (hm ij.2))
    exact (measurable_const.mul (Finset.measurable_sum (S n) (fun ij _ => hmi ij))).div_const _
  refine small_of_secondMoment hZ₁ (fun n => ?_) ?_
  · have hh (ij : Fin n × Fin n) : MemLp (fun ω => Q n (X ij.1 ω) (X ij.2 ω)) 2 P :=
      bounded_memLp _ _ ((hQm n).comp ((hm ij.1).prodMk (hm ij.2))) _ (fun _ => hq n _ _)
    change MemLp (Z n) 2 P
    have hsum : MemLp (fun ω => ∑ ij ∈ S n, Q n (X ij.1 ω) (X ij.2 ω)) 2 P := by
      exact memLp_finset_sum _ (fun ij _ => hh ij)
    exact MemLp.ae_eq (g := Z n) (ae_of_all _ (fun ω => by rw [hdecomp]; ring))
      (hsum.const_mul (noiseScale n (h n) * ((n : ℝ) ^ 2)⁻¹))
  · have hlim := (tendsto_inv_atTop_zero.comp H.diverging).const_mul (4 * B)
    simp only [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    · filter_upwards [hB, eventually_ge_atTop 1] with n hnB hn
      have hsym (s t : ℝ) : Q n s t = Q n t s := add_comm _ _
      have hz (t : ℝ) : ∫ s, Q n s t ∂ν = 0 := by
        have hDs (s : ℝ) : Measurable (fun t => degenerateKernel ν (w n) s t) :=
          (degenerateKernel_measurable (hw n)).comp (measurable_const.prodMk measurable_id)
        have hDt (t : ℝ) : Measurable (fun s => degenerateKernel ν (w n) s t) :=
          (degenerateKernel_measurable (hw n)).comp (measurable_id.prodMk measurable_const)
        have hb (s t : ℝ) := degenerateKernel_bound (ν := ν) (C n) (hC n) s t
        change ∫ s, degenerateKernel ν (w n) s t + degenerateKernel ν (w n) t s ∂ν = 0
        rw [integral_add (Integrable.of_bound (hDt t).aestronglyMeasurable _ (ae_of_all _ (hb · t)))
          (Integrable.of_bound (hDs t).aestronglyMeasurable _ (ae_of_all _ (hb t))),
          degenerateKernel_left_mean _ (hw n) _ (hC n), degenerateKernel_right_mean _ (hw n) _ (hC n),
          zero_add]
      have he := symmetric_pair_sum_secondMoment hm hlaw hi (Q n) (hQm n) _ (hq n) hsym hz n
      change ∫ ω, (∑ ij ∈ S n, Q n (X ij.1 ω) (X ij.2 ω)) ^ 2 ∂P = _ at he
      change (∫ ω, (Z n ω) ^ 2 ∂P) ≤ _
      simp_rw [hdecomp, div_pow, mul_pow, integral_div, integral_const_mul, noiseScale_sq _ (H.positive n).le]
      rw [he]
      have hcard : ((S n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [Fintype.card_prod, pow_two] using Finset.card_le_univ (S n))
      have hE := (symmetric_square_bound (hw n) _ (hC n)).trans
        (mul_le_mul_of_nonneg_left hnB (by norm_num))
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      calc
        _ ≤ ((n : ℝ) / h n) * ((n : ℝ) ^ 2 * (4 * (B / h n))) / ((n : ℝ) ^ 2) ^ 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hcard hE (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _))
            (div_nonneg (Nat.cast_nonneg _) (H.positive n).le)) (sq_nonneg _)
        _ = _ := by
          change _ = (4 * B) * ((n : ℝ) * h n ^ 2)⁻¹
          field_simp [hn', (H.positive n).ne']

end SampleEstimates


section RegressionComponents

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {p : ℕ} {x : ℝ} {X : ℕ → Ω → ℝ} {K : ℝ → ℝ}

def componentKernel (K : ℝ → ℝ) (i : Coordinate p) (u : ℝ) : ℝ :=
  basisValue u i * K u

theorem componentKernel_properties (hK : Kernel K) (i : Coordinate p) :
    Measurable (componentKernel K i) ∧ ContinuousOn (componentKernel K i) (Icc (-1) 1) ∧
      (∀ u ∉ Icc (-1) 1, componentKernel K i u = 0) ∧
        ∃ B ≥ (0 : ℝ), ∀ u, |componentKernel K i u| ≤ B := by
  refine ⟨(continuous_basis i).measurable.mul hK.measurable,
    (continuous_basis i).continuousOn.mul hK.continuous,
    (fun u hu => by simp [componentKernel, hK.vanishes u hu]), ?_⟩
  obtain ⟨B, hB₀, hB⟩ := hK.bounded
  refine ⟨B, hB₀.le, ?_⟩
  intro u
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · have hv : |basisValue u i| ≤ 1 := by
      simp only [basisValue, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu)
    rw [componentKernel, abs_mul]
    exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (by simpa using hB u)
  · simp [componentKernel, hK.vanishes u hu, hB₀.le]

def empiricalDesign (p : ℕ) (X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (x h : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Coordinate p) (Coordinate p) ℝ :=
  design K x h (observations X n ω)

def populationDesign (p : ℕ) (ν : Measure ℝ) (K : ℝ → ℝ) (x h : ℝ) :
    Matrix (Coordinate p) (Coordinate p) ℝ :=
  fun i j => ∫ t, localWeight x h (fun u => componentKernel K i u * basisValue u j) t ∂ν

def smoothingComponent (D : LocalDGP ν p x) (X : ℕ → Ω → ℝ) (K : ℝ → ℝ)
    (h : ℝ) (n : ℕ) (ω : Ω) (i : Coordinate p) : ℝ :=
  weightedMean X n (localWeight x h (fun u => componentKernel K i u *
    normalizedTaylorError D h u)) ω

def diagonalComponent (ν : Measure ℝ) (X : ℕ → Ω → ℝ) (K : ℝ → ℝ)
    (x h : ℝ) (n : ℕ) (ω : Ω) (i : Coordinate p) : ℝ :=
  weightedMean X n (localWeight x h (fun u => componentKernel K i u *
    (1 - cdf ν (x + h * u)))) ω / n

def influenceComponent (D : LocalDGP ν p x) (X : ℕ → Ω → ℝ) (l r : ℝ)
    (q : ℝ → ℝ) (h : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  weightedMean X n (fun t => rawInfluence D l r h q t -
    ∫ y, rawInfluence D l r h q y ∂ν) ω

theorem empiricalDesign_eq (X : ℕ → Ω → ℝ) (K : ℝ → ℝ) (x h : ℝ)
    (n : ℕ) (ω : Ω) (i j : Coordinate p) :
    empiricalDesign p X K x h n ω i j =
      weightedMean X n (localWeight x h (fun u => componentKernel K i u * basisValue u j)) ω := by
  unfold empiricalDesign design
  congr 1
  ext a
  simp only [weight, localWeight, componentKernel, observations]
  ring

theorem fit_decomposition (D : LocalDGP ν p x) (X : ℕ → Ω → ℝ)
    (hK : Kernel K) {l r h : ℝ} (hh : 0 < h)
    (hW : scaledSupport D.support x h = Icc l r)
    (hJ : ∀ u ∈ Icc l r, x + h * u ∈ Icc D.left D.right)
    (n : ℕ) (hn : 0 < n) (ω : Ω)
    (hd : IsUnit (empiricalDesign p X K x h n ω).det) :
    let A := empiricalDesign p X K x h n ω
    let Ap := populationDesign p ν K x h
    let G := empiricalCDF n (observations X n ω) (x + h * l) - cdf ν (x + h * l)
    let c := (1 - 1 / (n : ℝ))
    let b := fun i => smoothingComponent D X K h n ω i
    let d := fun i => diagonalComponent ν X K x h n ω i
    let L := fun i => influenceComponent D X l r (componentKernel K i) h n ω
    let R := fun i => quadraticRemainder ν X (localWeight x h (componentKernel K i)) n ω
    h * (densityEstimate p K x h (observations X n ω) - D.density x) =
      ∑ i : Coordinate p, A⁻¹ 1 i * (h ^ (p + 2) * b i + d i + c * L i + R i -
        c * (A i 0 - Ap i 0) * G) := by
  let z := observations X n ω
  let A := empiricalDesign p X K x h n ω
  let Ap := populationDesign p ν K x h
  let beta := taylorCoefficients D h
  let G := empiricalCDF n z (x + h * l) - cdf ν (x + h * l)
  let c := 1 - 1 / (n : ℝ)
  let b : Coefficients p := fun i => smoothingComponent D X K h n ω i
  let d : Coefficients p := fun i => diagonalComponent ν X K x h n ω i
  let L : Coefficients p := fun i => influenceComponent D X l r (componentKernel K i) h n ω
  let R : Coefficients p := fun i => quadraticRemainder ν X (localWeight x h (componentKernel K i)) n ω
  let Y := fun i => empiricalCDF n z (z i)
  have hnormal : (scaledFit K x h z : Coefficients p) - beta =
      A⁻¹ *ᵥ empiricalMoment K x h z (fun a => Y a - basisValue (scaledPoint x h (z a)) ⬝ᵥ beta) := by
    simp only [scaledFit]
    have hy :
        empiricalMoment K x h z (fun a => Y a - basisValue (scaledPoint x h (z a)) ⬝ᵥ beta) =
          empiricalMoment K x h z Y - A *ᵥ beta := by
      change _ = _ - design K x h z *ᵥ beta
      rw [design_mulVec]
      ext i
      simp only [empiricalMoment, Matrix.of_apply, Pi.sub_apply, mul_sub, sampleMean_sub]
    rw [hy, mulVec_sub, mulVec_mulVec, nonsing_inv_mul A hd, one_mulVec]
    rfl
  have hlhs : h * (densityEstimate p K x h z - D.density x) =
      ((scaledFit (p := p) K x h z - beta : Coefficients p)) (1 : Coordinate p) := by
    simp only [densityEstimate, Pi.sub_apply, beta, taylorCoefficients_slope]
    field_simp [hh.ne']
  change _ = ∑ i : Coordinate p, A⁻¹ 1 i * (h ^ (p + 2) * b i + d i + c * L i + R i -
    c * (A i 0 - Ap i 0) * G)
  rw [hlhs, hnormal]
  have hnum (i : Coordinate p) :
      empiricalMoment K x h z (fun a => Y a - basisValue (scaledPoint x h (z a)) ⬝ᵥ beta) i =
        h ^ (p + 2) * b i + d i + c * L i + R i + c * Ap i 0 * G := by
    let q := componentKernel K i
    let w := localWeight x h q
    let k := linearProjection ν w
    have he := edf_decomposition hn z w (cdf ν) k
    have hsplit : sampleMean n (fun a => k (z a)) = L i + Ap i 0 * G := by
      obtain ⟨hqm, _, hqs, B, hB₀, hB⟩ := componentKernel_properties hK i
      simp_rw [show ∀ t, k t = _ from projection_split D hh hW hJ q hqm B hB₀ hB hqs]
      have hadd (g₁ g₂ : Fin n → ℝ) :
          sampleMean n (fun a => g₁ a + g₂ a) = sampleMean n g₁ + sampleMean n g₂ := by
        simp [sampleMean, Finset.sum_add_distrib, add_div]
      have hpop : (∫ y, w y ∂ν) = Ap i 0 := by
        simp [Ap, populationDesign, w, basisValue, q]
      rw [hadd, sampleMean_mul, hpop]
      have he₁ : sampleMean n (fun a => rawInfluence D l r h q (z a) -
          ∫ y, rawInfluence D l r h q y ∂ν) = L i := rfl
      have he₂ : sampleMean n (fun a => below (x + h * l) (z a) - cdf ν (x + h * l)) = G := by
        rw [sampleMean_sub, sampleMean_const hn]
        rfl
      rw [he₁, he₂]
    rw [hsplit] at he
    have hTaylor (a : Fin n) :
        basisValue (scaledPoint x h (z a)) ⬝ᵥ beta =
          taylorWithinEval (cdf ν) (p + 1) (Icc D.left D.right) x (z a) :=
      evaluation_taylorCoefficients D hh _
    have hweight (a : Fin n) :
        weight K x h (z a) * basisValue (scaledPoint x h (z a)) i = w (z a) := by
      simp only [w, weight, localWeight, q, componentKernel]
      ring
    simp_rw [empiricalMoment, hTaylor, hweight]
    have hdiff (a : Fin n) :
        w (z a) * (Y a - taylorWithinEval (cdf ν) (p + 1) (Icc D.left D.right) x (z a)) =
          h ^ (p + 2) * localWeight x h (fun u => componentKernel K i u *
            normalizedTaylorError D h u) (z a) + w (z a) * (Y a - cdf ν (z a)) := by
      have hrec : x + h * scaledPoint x h (z a) = z a := by
        unfold scaledPoint
        field_simp
        ring
      simp only [w, localWeight, normalizedTaylorError, hrec, q]
      field_simp [hh.ne']
      ring
    simp_rw [hdiff]
    rw [show ∀ (g₁ g₂ : Fin n → ℝ), sampleMean n (fun a => g₁ a + g₂ a) =
        sampleMean n g₁ + sampleMean n g₂ from fun g₁ g₂ => by
          simp [sampleMean, Finset.sum_add_distrib, add_div], sampleMean_mul, he]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdiag : (∑ a, w (z a) * (1 - cdf ν (z a))) / (n : ℝ) ^ 2 = d i := by
      unfold d diagonalComponent weightedMean
      have hdg (a : Fin n) : w (z a) * (1 - cdf ν (z a)) =
          localWeight x h (fun u => componentKernel K i u * (1 - cdf ν (x + h * u))) (z a) := by
        have hrec : x + h * scaledPoint x h (z a) = z a := by
          unfold scaledPoint
          field_simp
          ring
        simp only [w, q, localWeight, hrec]
        ring
      simp_rw [hdg, sampleMean, div_div, pow_two]
      rfl
    rw [hdiag]
    change h ^ (p + 2) * b i + (c * (L i + Ap i 0 * G) + d i + R i) = _
    ring
  change (∑ i : Coordinate p, A⁻¹ 1 i *
    empiricalMoment K x h z (fun a => Y a - basisValue (scaledPoint x h (z a)) ⬝ᵥ beta) i) = _
  simp_rw [hnum]
  have hzero : ∑ i : Coordinate p, A⁻¹ 1 i * A i 0 = 0 := by
    have he := congrFun (congrFun (nonsing_inv_mul A hd) (1 : Coordinate p)) 0
    exact he.trans (Matrix.one_apply_ne (fun h => Nat.one_ne_zero (congrArg Fin.val h) : (1 : Coordinate p) ≠ 0))
  calc
    _ = (∑ i : Coordinate p, A⁻¹ 1 i * (h ^ (p + 2) * b i + d i + c * L i + R i -
          c * (A i 0 - Ap i 0) * G)) +
        (∑ i : Coordinate p, A⁻¹ 1 i * A i 0) * (c * G) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [hzero, zero_mul, add_zero]

end RegressionComponents


section VarianceIdentification

variable {p : ℕ} {l r f : ℝ} {K : ℝ → ℝ}

theorem equivalentKernel_measurable (hK : Kernel K) :
    Measurable (equivalentKernel p (Icc l r) K f) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (componentKernel_properties hK i).1)

theorem equivalentKernel_bounded (hK : Kernel K) :
    ∃ C ≥ (0 : ℝ), ∀ t, |equivalentKernel p (Icc l r) K f t| ≤ C := by
  classical
  let A : Matrix (Coordinate p) (Coordinate p) ℝ := gram (Icc l r) K f
  choose B hB₀ hB using fun i : Coordinate p => (componentKernel_properties hK i).2.2.2
  refine ⟨∑ i : Coordinate p, |A⁻¹ 1 i| * B i, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (abs_nonneg _) (hB₀ i)), ?_⟩
  intro u
  change |∑ i, A⁻¹ 1 i * componentKernel K i u| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun i _ => by rw [abs_mul]; gcongr; exact hB i u)

theorem variance_is_positive_tail (hK : Kernel K) (hs : Icc l r ⊆ Icc (-1) 1)
    (hf : 0 < f) (hd : IsUnit (gram (p := p) (Icc l r) K f).det) :
    leadingVariance p (Icc l r) K f =
      (∫ u in Icc l r, (tailIntegral l r (fun v => equivalentKernel p (Icc l r) K f v * f) u) ^ 2 * f) ∧
    0 < leadingVariance p (Icc l r) K f := by
  let q := equivalentKernel p (Icc l r) K f
  let g := fun u => q u * f
  let μ := volume.restrict (Icc l r)
  obtain ⟨B, hB₀, hB⟩ := equivalentKernel_bounded (p := p) (l := l) (r := r) (f := f) hK
  have hqm : Measurable q := equivalentKernel_measurable hK
  have hgm : Measurable g := hqm.mul measurable_const
  have hgB (u : ℝ) : |g u| ≤ B * f := by
    simp only [g, abs_mul, abs_of_pos hf]
    exact mul_le_mul_of_nonneg_right (hB u) hf.le
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable _ (ae_of_all _ hgB)
  have hq₀ :
      (∫ u, g u ∂μ) = 0 := by
    have he := equivalentKernel_moment _ rfl hd (hK.continuous.mono hs) (0 : Coordinate p)
    simp only [basisValue, Fin.val_zero, pow_zero, mul_one, Matrix.one_apply_ne (fun h => Nat.one_ne_zero (congrArg Fin.val h) :
      (1 : Coordinate p) ≠ 0)] at he
    change (∫ u in Icc l r, q u * f) = 0
    rw [integral_mul_const, mul_comm]
    exact he
  have hq₁ :
      (∫ u, g u * u ∂μ) = 1 := by
    have he := equivalentKernel_moment _ rfl hd (hK.continuous.mono hs) (1 : Coordinate p)
    have hval : ((1 : Coordinate p) : ℕ) = 1 := rfl
    simp only [basisValue, hval, pow_one, Matrix.one_apply_eq] at he
    calc
      _ = f * ∫ u, q u * u ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ (fun _ => by simp only [g]; ring))
      _ = 1 := he
  have hG₁ : ∫ u, tailIntegral l r g u ∂μ = 1 := by
    rw [tailIntegral_mean hgm _ hgB]
    change (∫ u, g u * (u - l) ∂μ) = 1
    have hi : Integrable (fun u => g u * u) μ := by
      refine Integrable.of_bound (hgm.mul measurable_id).aestronglyMeasurable (B * f) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hs hu))).trans (hgB u)
    simp_rw [mul_sub]
    rw [integral_sub hi (hgi.mul_const _), hq₁, integral_mul_const, hq₀, zero_mul, sub_zero]
  have hbound (t : ℝ) : |tailIntegral l r g t| ≤
      (B * f) * μ.real univ :=
    tailIntegral_bounded l r g (mul_nonneg hB₀ hf.le) (fun u _ => hgB u) t
  have hG₂ := (bounded_memLp μ _ (tailIntegral_measurable l r hgm) _ hbound).integrable_sq
  have hGpos : 0 < ∫ u, (tailIntegral l r g u) ^ 2 ∂μ := by
    by_contra! h
    obtain he : (∫ u, (tailIntegral l r g u) ^ 2 ∂μ) = 0 :=
      le_antisymm h (integral_nonneg (fun _ => sq_nonneg _))
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _)) hG₂).mp he
    have hGzero : tailIntegral l r g =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hae] with u hu
      exact pow_eq_zero (n := 2) (by simpa only [Pi.zero_apply] using hu)
    have h₀ := integral_congr_ae hGzero
    rw [hG₁, integral_zero] at h₀
    exact one_ne_zero h₀
  have he : leadingVariance p (Icc l r) K f = f * ∫ u, (tailIntegral l r g u) ^ 2 ∂μ := by
    rw [equivalentKernel_projected_covariance (hK.continuous.mono hs), tailIntegral_square hgm _ hgB]
    have hsplit (u : ℝ) (hu : u ∈ Icc l r) :
        (∫ v, g u * g v * (min u v - l) ∂μ) =
          f ^ 2 * ∫ v, q u * q v * min u v ∂μ := by
      have hi : Integrable (fun v => g u * g v * min u v) μ := by
        refine Integrable.of_bound ((measurable_const.mul hgm).mul
          (measurable_const.min measurable_id)).aestronglyMeasurable ((B*f)*(B*f)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hn : min u v ∈ Icc (-1 : ℝ) 1 :=
          ⟨le_min (hs hu).1 (hs hv).1, (min_le_left _ _).trans (hs hu).2⟩
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_le.mpr hn)).trans (mul_le_mul (hgB u) (hgB v) (abs_nonneg _) (mul_nonneg hB₀ hf.le))
      have hi' : Integrable (fun v => g u * g v * l) μ := (hgi.const_mul _).mul_const _
      change (∫ v, g u * g v * (min u v - l) ∂μ) = _
      simp_rw [mul_sub]
      rw [integral_sub hi hi', integral_mul_const, integral_const_mul, hq₀, mul_zero, zero_mul, sub_zero,
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by simp [g]; ring))
    change f ^ 3 * (∫ u, ∫ v, q u * q v * min u v ∂μ ∂μ) = _
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hsplit), integral_const_mul]
    ring
  refine ⟨?_, he ▸ mul_pos hf hGpos⟩
  rw [he, integral_mul_const, mul_comm]

end VarianceIdentification

section InfluenceLinearCombination

variable {Ω : Type*} {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℕ} {x : ℝ}

theorem influenceComponent_linear_combination (D : LocalDGP ν p x) (X : ℕ → Ω → ℝ)
    {ι : Type*} [Fintype ι] (q : ι → ℝ → ℝ) (hq : ∀ i, Measurable (q i))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hCb : ∀ i u, |q i u| ≤ C i)
    (a : ι → ℝ) (l r h : ℝ) (hh : 0 < h) (n : ℕ) (ω : Ω) :
    influenceComponent D X l r (fun u => ∑ i, a i * q i u) h n ω =
      ∑ i, a i * influenceComponent D X l r (q i) h n ω := by
  obtain ⟨B, hB₀, hB⟩ := windowDensity_bounded D
  have he (t : ℝ) : rawInfluence D l r h (fun u => ∑ i, a i * q i u) t =
      ∑ i, a i * rawInfluence D l r h (q i) t := by
    simp_rw [rawInfluence_eq_integral D l r h hh, Finset.sum_mul]
    have hprov (i : ι) :
        IntegrableOn (fun u => q i u * windowDensity D h u *
          (below (x + h * u) t - below (x + h * l) t)) (Icc l r) := by
      have hmeas : Measurable (fun u => below (x + h * u) t) :=
        measurable_below.comp ((show Measurable (fun u => x + h * u) by fun_prop).prodMk measurable_const)
      refine Integrable.of_bound (((hq i).mul (windowDensity_measurable D h)).mul
        (hmeas.sub measurable_const)).aestronglyMeasurable (C i * B * 2) ?_
      refine ae_of_all _ (fun u => ?_)
      change |q i u * windowDensity D h u * (below (x + h * u) t - below (x + h * l) t)| ≤ _
      rw [abs_mul, abs_mul]
      have hdiff := abs_sub_le (below (x + h*u) t) 0 (below (x + h*l) t)
      simp only [sub_zero, zero_sub, abs_neg] at hdiff
      exact mul_le_mul (mul_le_mul (hCb i u) (hB h u) (abs_nonneg _) (hC i))
        (hdiff.trans (show |below (x + h*u) t| + |below (x + h*l) t| ≤ 2 by
          linarith [below_abs_le (x + h*u) t, below_abs_le (x + h*l) t]))
        (abs_nonneg _) (mul_nonneg (hC i) hB₀)
    have heq (u : ℝ) (i : ι) :
        a i * q i u * windowDensity D h u * (below (x + h * u) t - below (x + h * l) t) =
          a i * (q i u * windowDensity D h u * (below (x + h * u) t - below (x + h * l) t)) := by ring
    simp_rw [heq, integral_finset_sum _ (fun i _ => (hprov i).const_mul _), integral_const_mul]
  have hI (i : ι) : Integrable (rawInfluence D l r h (q i)) ν := by
    obtain ⟨B, _, hB⟩ := rawInfluence_bounded D l r (C i) (hC i) (hCb i)
    exact Integrable.of_bound (rawInfluence_measurable D l r h (hq i)).aestronglyMeasurable _
      (ae_of_all _ (hB h))
  have hm (j : ℝ) :
      rawInfluence D l r h (fun u => ∑ i, a i * q i u) j -
        (∫ t, rawInfluence D l r h (fun u => ∑ i, a i * q i u) t ∂ν) =
      ∑ i, a i * (rawInfluence D l r h (q i) j - ∫ t, rawInfluence D l r h (q i) t ∂ν) := by
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    simp_rw [integral_const_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
  simp only [influenceComponent, weightedMean, sampleMean, hm]
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc]

end InfluenceLinearCombination


section RegressionLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {p : ℕ} {x l r : ℝ} {X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℕ → ℝ}
variable (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)
variable (D : LocalDGP ν p x) (H : Bandwidth p h)
variable (hK : Kernel K) (hs : Icc l r ⊆ Icc (-1) 1)
variable (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
  ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right)

theorem localWeight_measurable (x h : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (localWeight x h g) := (hg.comp (by unfold scaledPoint; fun_prop)).div_const _

include hm hlaw hi D H hs hW in
theorem localized_mean_limit (g : ℕ → ℝ → ℝ) (g₀ : ℝ → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg₀ : ContinuousOn g₀ (Icc l r))
    (hsupp : ∀ n u, u ∉ Icc (-1) 1 → g n u = 0)
    (hbound : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc (-1) 1, |g n u| ≤ C)
    (happrox : UniformApprox (Icc l r) g g₀) :
    let w := fun n => localWeight x (h n) (g n)
    TendstoInMeasure P (fun n => weightedMean X n (w n)) atTop
      (fun _ => D.density x * ∫ u in Icc l r, g₀ u) ∧
    EpsSmall P (fun n ω => (h n).sqrt⁻¹ *
      (weightedMean X n (w n) ω - ∫ t, w n t ∂ν)) := by
  classical
  let w := fun n => localWeight x (h n) (g n)
  have hwm (n : ℕ) : Measurable (w n) := localWeight_measurable _ _ (hg n)
  choose C hC₀ hC using hbound
  have hCb (n : ℕ) (t : ℝ) : |w n t| ≤ C n / h n := by
    rw [show w n t = g n (scaledPoint x (h n) t) / h n from rfl, abs_div,
      abs_of_pos (H.positive n)]
    apply div_le_div_of_nonneg_right _ (H.positive n).le
    by_cases hh : scaledPoint x (h n) t ∈ Icc (-1) 1
    · exact hC n _ hh
    · simp [hsupp n _ hh, hC₀ n]
  obtain ⟨hmean, B, _, hB⟩ := localMoment_limits D H hs hW g g₀ hg hg₀ hsupp happrox
  exact ⟨mean_consistency_from_localMoments hm hlaw hi H w hwm _ hCb B hB hmean,
    scaled_mean_centered_small hm hlaw hi H w hwm _ hCb B hB⟩

include hm hlaw hi D H hK hs hW in
theorem design_limits :
    TendstoInMeasure P (fun n ω => empiricalDesign p X K x (h n) n ω) atTop
        (fun _ => gram (Icc l r) K (D.density x)) ∧
    ∀ i j : Coordinate p, EpsSmall P (fun n ω => (h n).sqrt⁻¹ *
      (empiricalDesign p X K x (h n) n ω i j - populationDesign p ν K x (h n) i j)) := by
  have hEntryPair (i j : Coordinate p) :
      let g := fun u => componentKernel K i u * basisValue u j
      TendstoInMeasure P (fun n ω => empiricalDesign p X K x (h n) n ω i j) atTop
        (fun _ => D.density x * ∫ u in Icc l r, g u) ∧
      EpsSmall P (fun n ω => (h n).sqrt⁻¹ *
        (empiricalDesign p X K x (h n) n ω i j - populationDesign p ν K x (h n) i j)) := by
    let g := fun u => componentKernel K i u * basisValue u j
    obtain ⟨hqi, hqc, hqs, C, hC₀, hC⟩ := componentKernel_properties hK i
    have hb : ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc (-1) 1, |g u| ≤ B := by
      refine ⟨C, hC₀, fun u hu => ?_⟩
      have hb' : |basisValue u j| ≤ 1 := by
        simp only [basisValue, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu)
      exact (abs_mul _ _).trans_le
        ((mul_le_of_le_one_right (abs_nonneg _) hb').trans (hC u))
    have hlim := localized_mean_limit hm hlaw hi D H hs hW (fun _ => g) g
      (fun _ => hqi.mul (continuous_basis j).measurable)
      ((hqc.mono hs).mul (continuous_basis j).continuousOn)
      (fun _ u hu => by simp [g, hqs u hu]) (fun _ => hb) (uniform_constant _ _)
    have heq (n : ℕ) (ω : Ω) :
        weightedMean X n (localWeight x (h n) g) ω =
          empiricalDesign p X K x (h n) n ω i j :=
      (empiricalDesign_eq X K x (h n) n ω i j).symm
    exact ⟨TendstoInMeasure.congr_left (fun n => ae_of_all _ (heq n)) hlim.1,
      TendstoInMeasure.congr_left (fun n => ae_of_all _ (fun ω => by
        dsimp only
        rw [← heq]; rfl)) hlim.2⟩
  have hEntry (i j : Coordinate p) :
      TendstoInMeasure P (fun n ω => empiricalDesign p X K x (h n) n ω i j) atTop
        (fun _ => gram (Icc l r) K (D.density x) i j) := by
    have he : D.density x * (∫ u in Icc l r, componentKernel K i u * basisValue u j) =
        gram (Icc l r) K (D.density x) i j := by
      unfold gram
      congr 1
      exact integral_congr_ae (ae_of_all _ (fun _ => by simp only [componentKernel]; ring))
    rw [← he]
    exact (hEntryPair i j).1
  constructor
  · have hRow (i : Coordinate p) :
        TendstoInMeasure P (fun n ω j => empiricalDesign p X K x (h n) n ω i j) atTop
          (fun _ j => gram (Icc l r) K (D.density x) i j) := inMeasure_pi (hEntry i)
    have hAll :
        TendstoInMeasure P (fun n ω i j => empiricalDesign p X K x (h n) n ω i j) atTop
          (fun _ i j => gram (Icc l r) K (D.density x) i j) :=
      inMeasure_pi (E := Coordinate p → ℝ) hRow
    exact hAll
  · exact fun i j => (hEntryPair i j).2

include hm hlaw hi D H hK hs hW in
theorem smoothing_limit (i : Coordinate p) :
    TendstoInMeasure P (fun n ω => smoothingComponent D X K (h n) n ω i) atTop
      (fun _ => biasMoment (Icc l r) K (D.density x) (highestDerivative D) i) := by
  let q := componentKernel K i
  let v := fun u : ℝ => (highestDerivative D / ((p + 2).factorial : ℝ)) * u ^ (p + 2)
  let g := fun n u => q u * normalizedTaylorError D (h n) u
  let g₀ := fun u => q u * v u
  obtain ⟨hqm, hqc, hqs, C, hC₀, hC⟩ := componentKernel_properties hK i
  have hv₀ : Continuous v := by unfold v; fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc l r) hv₀.continuousOn
  have hg (n : ℕ) : Measurable (g n) := hqm.mul (normalizedTaylorError_measurable D _)
  have hg₀ : ContinuousOn g₀ (Icc l r) := (hqc.mono hs).mul hv₀.continuousOn
  have hsupp (n u) (hu : u ∉ Icc (-1) 1) : g n u = 0 := by simp [g, q, hqs u hu]
  have hh (n : ℕ) : ∃ M ≥ (0 : ℝ), ∀ u ∈ Icc (-1) 1, |g n u| ≤ M := by
    obtain ⟨Cn, hCn₀, hCn⟩ := normalizedTaylorError_bounded D (h n)
    refine ⟨C * Cn, mul_nonneg hC₀ hCn₀, fun u hu => ?_⟩
    simp only [g, abs_mul]
    exact mul_le_mul (hC u) (hCn u hu) (abs_nonneg _) hC₀
  have hconv : UniformApprox (Icc l r) g g₀ :=
    (uniform_constant _ q).mul (taylorError_uniform D H hs (hW.mono (fun _ hn => hn.2)))
      (fun u _ => hC u) (fun u hu => (hB u hu).trans (le_max_left B 0))
      hC₀ (le_max_right B 0)
  have he : D.density x * (∫ u in Icc l r, g₀ u) =
      biasMoment (Icc l r) K (D.density x) (highestDerivative D) i := by
    have hgEq : (∫ u in Icc l r, g₀ u) =
        (highestDerivative D / ((p + 2).factorial : ℝ)) *
          ∫ u in Icc l r, u ^ (p + 2) * basisValue u i * K u := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by dsimp [g₀, q, v, componentKernel]; ring))
    rw [hgEq]
    unfold biasMoment
    ring
  rw [← he]
  exact (localized_mean_limit hm hlaw hi D H hs hW g g₀ hg hg₀ hsupp hh hconv).1

include hm hlaw hi D H hK hs hW in
theorem quadratic_component_limit (i : Coordinate p) :
    EpsSmall P (fun n ω => noiseScale n (h n) *
      quadraticRemainder ν X (localWeight x (h n) (componentKernel K i)) n ω) := by
  obtain ⟨hqm, hqc, hqs, C, _, hC⟩ := componentKernel_properties hK i
  obtain ⟨_, B, _, hB⟩ := localMoment_limits D H hs hW (fun _ => componentKernel K i)
    (componentKernel K i) (fun _ => hqm) (hqc.mono hs) (fun _ => hqs) (uniform_constant _ _)
  refine quadraticRemainder_small hm hlaw hi H _ (fun _ => localWeight_measurable _ _ hqm)
    (fun n => C / h n) (fun n u => ?_) B hB
  simp only [localWeight, abs_div, abs_of_pos (H.positive n)]
  exact div_le_div_of_nonneg_right (hC _) (H.positive n).le

end RegressionLimits


section FinalEstimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {p : ℕ} {x l r : ℝ} {X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℕ → ℝ}
variable (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)
variable (D : LocalDGP ν p x) (H : Bandwidth p h)
variable (hK : Kernel K) (hs : Icc l r ⊆ Icc (-1) 1)
variable (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
  ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right)

theorem noiseScale_div_n (H : Bandwidth p h) :
    Tendsto (fun n : ℕ => noiseScale n (h n) / n) atTop (𝓝 0) := by
  have ht := Real.continuous_sqrt.continuousAt (x := 0) |>.tendsto.comp
    (tendsto_inv_atTop_zero.comp H.nh)
  rw [Real.sqrt_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.sqrt (((n : ℝ) * h n)⁻¹) = _
  rw [Real.sqrt_inv, Real.sqrt_mul hn'.le, noiseScale]
  have hsq := Real.sq_sqrt hn'.le
  field_simp [(Real.sqrt_pos.mpr hn').ne', (Real.sqrt_pos.mpr (H.positive n)).ne', hn'.ne']
  nlinarith

theorem bias_scaling_tight (H : Bandwidth p h) :
    boundedInProbability P (fun n _ => noiseScale n (h n) * h n ^ (p + 2)) := by
  intro ε hε
  obtain ⟨B, hB⟩ := H.bias_bounded
  let M := Real.sqrt (max B 0) + 1
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  filter_upwards [hB] with n hn
  have he : (noiseScale n (h n) * h n ^ (p + 2)) ^ 2 = (n : ℝ) * h n ^ (2 * p + 3) := by
    rw [mul_pow, noiseScale_sq _ (H.positive n).le, ← pow_mul]
    have he : (p + 2) * 2 = (2 * p + 3) + 1 := by omega
    rw [he, pow_succ]
    field_simp [(H.positive n).ne']
  have hM : |noiseScale n (h n) * h n ^ (p + 2)| < M := by
    have hM₀ : 0 ≤ M := by dsimp [M]; positivity
    apply (sq_lt_sq₀ (abs_nonneg (noiseScale n (h n) * h n ^ (p + 2))) hM₀).mp
    rw [sq_abs, he]
    refine hn.trans_lt ?_
    have hsq := Real.sq_sqrt (le_max_right B 0)
    have hsqrt := Real.sqrt_nonneg (max B 0)
    dsimp [M]
    nlinarith [le_max_left B 0]
  have hz : {ω : Ω | M ≤ |noiseScale n (h n) * h n ^ (p + 2)|} = ∅ := by
    ext ω
    exact iff_false_intro (fun h => hM.not_ge h)
  rw [hz, measureReal_empty]
  exact hε

theorem uniform_cdf (D : LocalDGP ν p x) (H : Bandwidth p h)
    (hs : Icc l r ⊆ Icc (-1) 1)
    (hJ : ∀ᶠ n in atTop, ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right) :
    UniformApprox (Icc l r) (fun n u => 1 - cdf ν (x + h n * u)) (fun _ => 1 - cdf ν x) := by
  intro ε hε
  have hc : ContinuousWithinAt (fun t => 1 - cdf ν t) (Icc D.left D.right) x :=
    continuousWithinAt_const.sub (D.smooth.continuousOn x D.location)
  obtain ⟨T, hT, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hc.tendsto.eventually (Metric.ball_mem_nhds (1 - cdf ν x) hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [H.small.eventually_lt_const hδ, hJ] with n hn hJn u hu
  have hb : x + h n * u ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (H.positive n)]
    exact (mul_le_of_le_one_right (H.positive n).le (abs_le.mpr (hs hu))).trans_lt hn
  have hp := hsub (show x + h n*u ∈ T ∩ Icc D.left D.right from ⟨hball hb, hJn u hu⟩)
  change dist (1 - cdf ν (x+h n*u)) (1 - cdf ν x) < ε at hp
  exact (Real.dist_eq _ _ ▸ hp).le

include hm hlaw hi D H hK hs hW in
theorem diagonal_component_limit (i : Coordinate p) :
    EpsSmall P (fun n ω => noiseScale n (h n) * diagonalComponent ν X K x (h n) n ω i) := by
  let q := componentKernel K i
  let g := fun n u => q u * (1 - cdf ν (x + h n * u))
  let g₀ := fun u => q u * (1 - cdf ν x)
  obtain ⟨hqm, hqc, hqs, C, hC₀, hC⟩ := componentKernel_properties hK i
  have hfac (t : ℝ) : |1 - cdf ν t| ≤ 1 := by
    obtain ⟨haa, hab⟩ := cdf_bounds (ν := ν) t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg (n : ℕ) : Measurable (g n) :=
    hqm.mul (measurable_const.sub ((cdf ν).mono.measurable.comp (by fun_prop)))
  have hconv : UniformApprox (Icc l r) g g₀ :=
    (uniform_constant _ q).mul (uniform_cdf D H hs (hW.mono (fun _ hn => hn.2)))
      (fun u _ => hC u) (fun _ _ => hfac x) hC₀ zero_le_one
  have hG := (localized_mean_limit hm hlaw hi D H hs hW g g₀ hg
    ((hqc.mono hs).mul continuousOn_const) (fun n u hu => by simp [g, q, hqs u hu])
    (fun n => ⟨C, hC₀, fun u _ => by
      simp only [g, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hfac _)).trans (hC u)⟩) hconv).1
  have hsmall := inMeasure_mul (P := P) (fun _ => measurable_const)
    (fun n => weightedMean_measurable hm n (localWeight_measurable _ _ (hg n)))
    (inMeasure_of_constant (noiseScale_div_n H)) hG
  apply TendstoInMeasure.congr_left _ (show EpsSmall P _ from by simpa only [zero_mul] using hsmall)
  intro n
  exact ae_of_all _ (fun ω => by simp only [diagonalComponent, g, q]; ring)

include hm hlaw hi in
theorem centered_edf_tight (v : ℕ → ℝ) :
    boundedInProbability P (fun n ω => Real.sqrt n *
      (empiricalCDF n (observations X n ω) (v n) - cdf ν (v n))) := by
  let g := fun n t => below (v n) t - cdf ν (v n)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_below.comp (measurable_const.prodMk measurable_id)).sub measurable_const
  have hC (n : ℕ) (u : ℝ) : |g n u| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := cdf_bounds (ν := ν) (v n)
    obtain ⟨h₃, h₄⟩ := below_le_one (v n) u
    exact abs_le.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hz (n : ℕ) : ∫ u, g n u ∂ν = 0 := by
    have hbelow : Measurable (below (v n)) :=
      measurable_below.comp (measurable_const.prodMk measurable_id)
    change (∫ u, below (v n) u - cdf ν (v n) ∂ν) = _
    rw [integral_sub (Integrable.of_bound hbelow.aestronglyMeasurable _ (ae_of_all _ (below_abs_le _)))
      (integrable_const _), below_expectation]
    simp
  let Z := fun (n : ℕ) ω => Real.sqrt (n : ℝ) * weightedMean X n (g n) ω
  let Y := fun (n : ℕ) ω => Real.sqrt (n : ℝ) *
      (empiricalCDF n (observations X n ω) (v n) - cdf ν (v n))
  have he : ∀ᶠ n in atTop, Z n = Y n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    simp only [Z, Y, weightedMean, g, empiricalCDF, observations, sampleMean_sub, sampleMean_const hn]
  have hmZ (n : ℕ) : Measurable (Z n) :=
    measurable_const.mul (weightedMean_measurable hm n (hg n))
  have ht : boundedInProbability P Z := by
    refine tight_of_secondMoment hmZ ?_ 1 ?_
    · intro n
      have hLp (i : Fin n) : MemLp (fun ω => g n (X i ω)) 2 P :=
        bounded_memLp _ _ ((hg n).comp (hm i)) 1 (fun _ => hC n _)
      have hs : MemLp (fun ω => ∑ i : Fin n, g n (X i ω)) 2 P :=
        memLp_finset_sum _ (fun i _ => hLp i)
      exact ((hs.const_mul ((n : ℝ)⁻¹)).const_mul (Real.sqrt n)).integrable_sq.congr
        (ae_of_all _ (fun ω => by simp only [Z, weightedMean, sampleMean, div_eq_mul_inv]; ring))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      change (∫ ω, (Real.sqrt (n : ℝ) * sampleMean n (fun i => g n (X i ω))) ^ 2 ∂P) ≤ _
      simp_rw [mul_pow, integral_const_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [mean_secondMoment hm hlaw hi n hn (g n) (hg n) 1 (hC n) (hz n)]
      rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))]
      have hle : (∫ u, (g n u) ^ 2 ∂ν) ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
        integral_mono_ae (bounded_memLp _ _ (hg n) 1 (hC n)).integrable_sq
          (integrable_const _) (ae_of_all _ (fun u => by
            change (g n u) ^ 2 ≤ (1 : ℝ)
            rw [← sq_abs (g n u)]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hC n u) 2).trans_eq (by norm_num)))
      simpa using hle
  intro ε hε
  obtain ⟨B, hB, htail⟩ := ht ε hε
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, htail] with n hn htn
  simpa only [hn] using htn

end FinalEstimates


section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {p : ℕ} {x l r : ℝ} {X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℕ → ℝ}

theorem small_off_vanishing_event {R S : ℕ → Ω → ℝ} (hS : EpsSmall P S)
    {T : ℕ → Set Ω} (hT : Tendsto (fun n => P.real (T n)) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ ω ∉ T n, R n ω = S n ω) :
    EpsSmall P R := by
  simp only [EpsSmall, tendstoInMeasure_iff_measureReal_norm, sub_zero, Real.norm_eq_abs] at hS ⊢
  intro ε hε
  have ht := (hS ε hε).add hT
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  · filter_upwards [he] with n hn
    have hsub : {ω | ε ≤ |R n ω|} ⊆ {ω | ε ≤ |S n ω|} ∪ T n := by
      intro ω hω
      by_cases hωT : ω ∈ T n
      · exact Or.inr hωT
      · left
        change ε ≤ |R n ω| at hω
        change ε ≤ |S n ω|
        exact hn ω hωT ▸ hω
    exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)

local instance matrixMeasurableSpace : MeasurableSpace (Matrix (Coordinate p) (Coordinate p) ℝ) :=
  inferInstanceAs (MeasurableSpace (Coordinate p → Coordinate p → ℝ))

local instance matrixBorelSpace : BorelSpace (Matrix (Coordinate p) (Coordinate p) ℝ) :=
  inferInstanceAs (BorelSpace (Coordinate p → Coordinate p → ℝ))

theorem matrix_inv_measurable :
    Measurable (Inv.inv : Matrix (Coordinate p) (Coordinate p) ℝ →
      Matrix (Coordinate p) (Coordinate p) ℝ) := by
  change Measurable (fun M : Matrix (Coordinate p) (Coordinate p) ℝ => M⁻¹)
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

theorem sample_design_measurable (hm : ∀ i, Measurable (X i)) (hK : Kernel K)
    (h x : ℝ) (n : ℕ) :
    Measurable (empiricalDesign p X K x h n) := by
  refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
  simp_rw [empiricalDesign_eq]
  exact weightedMean_measurable hm n (localWeight_measurable _ _
    ((componentKernel_properties hK i).1.mul (continuous_basis j).measurable))

theorem design_singular_probability
    {Aₙ : ℕ → Ω → Matrix (Coordinate p) (Coordinate p) ℝ} {A : Matrix (Coordinate p) (Coordinate p) ℝ}
    (hm : ∀ n, Measurable (Aₙ n)) (hA : TendstoInMeasure P Aₙ atTop (fun _ => A))
    (hd : 0 < A.det) :
    Tendsto (fun n => P.real {ω | ¬IsUnit (Aₙ n ω).det}) atTop (𝓝 0) := by
  have hdet := inMeasure_map hA Matrix.det continuous_id.matrix_det.continuousAt
    (fun n => (continuous_id.matrix_det.measurable.comp (hm n)).aestronglyMeasurable)
  have htail := tendstoInMeasure_iff_measureReal_norm.mp hdet A.det hd
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) htail
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have he : (Aₙ n ω).det = 0 := by
    by_contra hn
    exact hω (isUnit_iff_ne_zero.mpr hn)
  change A.det ≤ ‖(Aₙ n ω).det - A.det‖
  rw [he, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hd]

theorem quadraticRemainder_measurable (hm : ∀ i, Measurable (X i))
    {w : ℝ → ℝ} (hw : Measurable w) (n : ℕ) :
    Measurable (quadraticRemainder ν X w n) := by
  have hk (a b : Fin n) :
      Measurable (fun ω => degenerateKernel ν w (X a ω) (X b ω)) :=
    (degenerateKernel_measurable hw).comp ((hm a).prodMk (hm b))
  unfold quadraticRemainder offDiagonal
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun a _ =>
    Finset.measurable_sum (Finset.univ.erase a) (fun b _ => hk a b))).div_const _

theorem regression_linear_approximation (hm : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)
    (D : LocalDGP ν p x) (H : Bandwidth p h) (hK : Kernel K)
    (hs : Icc l r ⊆ Icc (-1) 1) (hl : l ≤ 0) (hr : 0 ≤ r) (hor : l = -1 ∨ r = 1)
    (hW : ∀ᶠ n in atTop, scaledSupport D.support x (h n) = Icc l r ∧
      ∀ u ∈ Icc l r, x + h n * u ∈ Icc D.left D.right) :
    let B := leadingBias p (Icc l r) K (D.density x) (highestDerivative D)
    let q := equivalentKernel p (Icc l r) K (D.density x)
    EpsSmall P (fun n ω =>
      noiseScale n (h n) *
        (h n * (densityEstimate p K x (h n) (observations X n ω) - D.density x) -
          h n ^ (p + 2) * B) -
      noiseScale n (h n) * influenceComponent D X l r q (h n) n ω) := by
  let f := D.density x
  let A : Matrix (Coordinate p) (Coordinate p) ℝ := gram (Icc l r) K f
  let Aₙ := fun n => empiricalDesign p X K x (h n) n
  let A₀ := fun n => populationDesign p ν K x (h n)
  let a := fun (i : Coordinate p) n ω => (Aₙ n ω)⁻¹ 1 i
  let a₀ := fun i => A⁻¹ 1 i
  let B₀ : Coefficients p := biasMoment (Icc l r) K f (highestDerivative D)
  let Bₙ := fun i n ω => smoothingComponent D X K (h n) n ω i
  let q := equivalentKernel p (Icc l r) K f
  let scale := fun n => noiseScale n (h n)
  let c := fun n : ℕ => 1 - 1 / (n : ℝ)
  let L := fun (i : Coordinate p) n ω => scale n * influenceComponent D X l r (componentKernel K i) (h n) n ω
  let R := fun (i : Coordinate p) n ω => scale n *
    quadraticRemainder ν X (localWeight x (h n) (componentKernel K i)) n ω
  let J := fun (i : Coordinate p) n ω => scale n * diagonalComponent ν X K x (h n) n ω i
  let E := fun i n ω => (h n).sqrt⁻¹ * (Aₙ n ω i 0 - A₀ n i 0)
  let G := fun (n : ℕ) ω => Real.sqrt (n : ℝ) *
    (empiricalCDF n (observations X n ω) (x + h n * l) - cdf ν (x + h n * l))
  let b := fun n => scale n * h n ^ (p + 2)
  let S := fun i n ω =>
    b n * (a i n ω * Bₙ i n ω - a₀ i * B₀ i) +
      (c n * a i n ω - a₀ i) * L i n ω +
      a i n ω * (J i n ω + R i n ω - c n * (E i n ω * G n ω))
  have hApos : 0 < A.det :=
    (gram_positiveDefinite D.positive (hK.continuous.mono hs)
      (fun u _ => hK.nonnegative u) (hK.positive_on_window hl hr hor)).det_pos
  obtain ⟨hA, hE⟩ := design_limits hm hlaw hi D H hK hs hW
  have hmA (n : ℕ) : Measurable (Aₙ n) := sample_design_measurable hm hK _ _ n
  have hsing := design_singular_probability hmA hA hApos
  have hAinv : ContinuousAt (Inv.inv : Matrix (Coordinate p) (Coordinate p) ℝ → _) A :=
    continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hApos.ne')
  have hma (i : Coordinate p) (n : ℕ) : Measurable (a i n) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (1 : Coordinate p)).comp
      ((matrix_inv_measurable (p := p)).comp (hmA n)))
  have ha (i : Coordinate p) :
      TendstoInMeasure P (a i) atTop (fun _ => a₀ i) :=
    inMeasure_map (a := A) hA (fun M : Matrix (Coordinate p) (Coordinate p) ℝ => M⁻¹ 1 i)
      ((continuous_apply i).continuousAt.comp ((continuous_apply (1 : Coordinate p)).continuousAt.comp
        hAinv)) (fun n => (hma i n).aestronglyMeasurable)
  have hG : boundedInProbability P G :=
    centered_edf_tight hm hlaw hi (fun n => x + h n * l)
  have hct : Tendsto c atTop (𝓝 1) := by
    have hn_inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [c, one_div] using hone.sub hn_inv
  have hmt (n : ℕ) : Measurable (G n) := by
    unfold G empiricalCDF sampleMean observations
    have hbelow (i : Fin n) : Measurable (fun ω => below (x + h n * l) (X i ω)) :=
      measurable_below.comp (measurable_const.prodMk (hm i))
    have hmean : Measurable (fun ω => (∑ i : Fin n, below (x + h n * l) (X i ω)) / (n : ℝ)) :=
      (Finset.measurable_sum Finset.univ (fun i _ => hbelow i)).div_const _
    exact measurable_const.mul (hmean.sub measurable_const)
  have hS (i : Coordinate p) : EpsSmall P (S i) := by
    obtain ⟨hqi, _, _, C, hC₀, hC⟩ := componentKernel_properties hK i
    have hB := smoothing_limit hm hlaw hi D H hK hs hW i
    have hmB (n : ℕ) : Measurable (Bₙ i n) :=
      weightedMean_measurable hm n (localWeight_measurable _ _
        (hqi.mul (normalizedTaylorError_measurable D _)))
    have hb := inMeasure_mul (hma i) hmB (ha i) hB
    have hb' : EpsSmall P (fun n ω => a i n ω * Bₙ i n ω - a₀ i * B₀ i) :=
      inMeasure_map (a := a₀ i * B₀ i) hb (fun z => z - a₀ i * B₀ i)
        (continuous_id.sub continuous_const).continuousAt
        (fun n => (((hma i n).mul (hmB n)).sub measurable_const).aestronglyMeasurable) |>.congr_right
          (ae_of_all _ (fun _ => sub_self _))
    have hbsmall : EpsSmall P (fun n ω => b n * (a i n ω * Bₙ i n ω - a₀ i * B₀ i)) := by
      simpa only [mul_comm] using small_mul_tight hb' (bias_scaling_tight (P := P) H)
    have hca := inMeasure_mul (fun _ => measurable_const) (hma i) (inMeasure_of_constant hct) (ha i)
    simp only [one_mul] at hca
    have hca' : EpsSmall P (fun n ω => c n * a i n ω - a₀ i) :=
      inMeasure_map (a := a₀ i) hca (fun z => z - a₀ i)
        (continuous_id.sub continuous_const).continuousAt
        (fun n => ((measurable_const.mul (hma i n)).sub measurable_const).aestronglyMeasurable)
      |>.congr_right (ae_of_all _ (fun _ => sub_self _))
    let w := fun n => rawInfluence D l r (h n) (componentKernel K i)
    let g := fun n t => w n t - ∫ y, w n y ∂ν
    obtain ⟨C', hC'₀, hC'⟩ := rawInfluence_bounded D l r C hC₀ hC
    have hgm (n : ℕ) : Measurable (g n) :=
      (rawInfluence_measurable D l r (h n) hqi).sub measurable_const
    have hgb (n : ℕ) (t : ℝ) : |g n t| ≤ C' + C' := by
      have hb₀ : |∫ y, w n y ∂ν| ≤ C' := by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (μ := ν) (f := w n) (ae_of_all _ (hC' (h n))))
      exact (abs_sub_le (w n t) 0 (∫ y, w n y ∂ν)).trans
        (by simpa using add_le_add (hC' (h n) t) hb₀)
    have hgz (n : ℕ) : ∫ t, g n t ∂ν = 0 := by
      simp only [g]
      have hI : Integrable (w n) ν := Integrable.of_bound
        (rawInfluence_measurable D l r (h n) hqi).aestronglyMeasurable C' (ae_of_all _ (hC' (h n)))
      rw [integral_sub hI (integrable_const _)]
      simp
    have htight : boundedInProbability P (L i) :=
      weightedMean_scaled_tight hm hlaw hi H.positive g hgm _ hgb hgz
        (centeredInfluence_moments D H hs hW _ hqi C hC₀ hC)
    have hLsmall := small_mul_tight hca' htight
    have hEsmall := small_mul_tight (hE i 0) hG
    have hmE (n : ℕ) : Measurable (E i n) :=
      measurable_const.mul (((measurable_pi_apply (0 : Coordinate p)).comp
        ((measurable_pi_apply i).comp (hmA n))).sub measurable_const)
    have hEG := inMeasure_mul (P := P) (a := 1) (b := 0)
      (fun _ => measurable_const) (fun n => (hmE n).mul (hmt n))
      (inMeasure_of_constant hct) hEsmall
    simp only [mul_zero] at hEG
    have hmJ (n : ℕ) : Measurable (J i n) :=
      measurable_const.mul ((weightedMean_measurable hm n (localWeight_measurable _ _
        (hqi.mul (measurable_const.sub ((cdf ν).mono.measurable.comp (by fun_prop)))))).div_const _)
    have hmR (n : ℕ) : Measurable (R i n) :=
      measurable_const.mul (quadraticRemainder_measurable hm
        (localWeight_measurable _ _ hqi) n)
    have hJR := inMeasure_add (hmJ) (hmR)
      (diagonal_component_limit hm hlaw hi D H hK hs hW i)
      (quadratic_component_limit hm hlaw hi D H hK hs hW i)
    simp only [zero_add] at hJR
    have hmJR (n : ℕ) : Measurable (fun ω => J i n ω + R i n ω) := (hmJ n).add (hmR n)
    have hmEG (n : ℕ) : Measurable (fun ω => c n * (E i n ω * G n ω)) :=
      measurable_const.mul ((hmE n).mul (hmt n))
    have hminus : EpsSmall P (fun n ω => -(c n * (E i n ω * G n ω))) :=
      inMeasure_map (a := 0) hEG Neg.neg continuous_neg.continuousAt
        (fun n => (hmEG n).neg.aestronglyMeasurable) |>.congr_right
          (ae_of_all _ (fun _ => neg_zero))
    have hQ := inMeasure_add hmJR (fun n => (hmEG n).neg) hJR hminus
    simp only [zero_add] at hQ
    have hQ' := inMeasure_mul (hma i) (fun n => (hmJR n).add (hmEG n).neg) (ha i) hQ
    simp only [mul_zero] at hQ'
    have hmBias (n : ℕ) : Measurable (fun ω => b n * (a i n ω * Bₙ i n ω - a₀ i * B₀ i)) :=
      measurable_const.mul (((hma i n).mul (hmB n)).sub measurable_const)
    have hmL (n : ℕ) : Measurable (L i n) :=
      measurable_const.mul (weightedMean_measurable hm n (hgm n))
    have hmLin (n : ℕ) : Measurable (fun ω => (c n * a i n ω - a₀ i) * L i n ω) :=
      ((measurable_const.mul (hma i n)).sub measurable_const).mul (hmL n)
    have hsum₁ := inMeasure_add hmBias hmLin hbsmall hLsmall
    simp only [zero_add] at hsum₁
    have hsum := inMeasure_add (fun n => (hmBias n).add (hmLin n))
      (fun n => (hma i n).mul ((hmJR n).add (hmEG n).neg)) hsum₁ hQ'
    simpa only [S, sub_eq_add_neg, zero_add] using hsum
  have hmS (i : Coordinate p) (n : ℕ) : Measurable (S i n) := by
    obtain ⟨hqi, _, _, _, _, _⟩ := componentKernel_properties hK i
    have hB : Measurable (Bₙ i n) :=
      weightedMean_measurable hm n (localWeight_measurable _ _
        (hqi.mul (normalizedTaylorError_measurable D _)))
    have hL : Measurable (L i n) := measurable_const.mul (weightedMean_measurable hm n
      ((rawInfluence_measurable D l r (h n) hqi).sub measurable_const))
    have hJ : Measurable (J i n) :=
      measurable_const.mul ((weightedMean_measurable hm n (localWeight_measurable _ _
        (hqi.mul (measurable_const.sub ((cdf ν).mono.measurable.comp (by fun_prop)))))).div_const _)
    have hR : Measurable (R i n) :=
      measurable_const.mul (quadraticRemainder_measurable hm
        (localWeight_measurable _ _ hqi) n)
    have hE : Measurable (E i n) :=
      measurable_const.mul (((measurable_pi_apply (0 : Coordinate p)).comp
        ((measurable_pi_apply i).comp (hmA n))).sub measurable_const)
    exact ((measurable_const.mul (((hma i n).mul hB).sub measurable_const)).add
      (((measurable_const.mul (hma i n)).sub measurable_const).mul hL)).add
      ((hma i n).mul ((hJ.add hR).sub (measurable_const.mul (hE.mul (hmt n)))))
  have hsmall : EpsSmall P (fun n ω => ∑ i, S i n ω) := by
    simpa only [Finset.sum_const_zero] using
      inMeasure_finset_sum Finset.univ (fun i _ => hmS i) (fun i _ => hS i)
  apply small_off_vanishing_event hsmall hsing
  filter_upwards [hW, eventually_ge_atTop 1] with n hn hn' ω hω
  have hu : IsUnit (Aₙ n ω).det := not_not.mp hω
  have hfit := fit_decomposition D X hK (H.positive n) hn.1 hn.2 n hn' ω hu
  dsimp only at hfit
  choose C hC₀ hC using fun i : Coordinate p => (componentKernel_properties hK i).2.2.2
  have hlin :
      influenceComponent D X l r q (h n) n ω =
        ∑ i : Coordinate p, a₀ i * influenceComponent D X l r (componentKernel K i) (h n) n ω :=
    influenceComponent_linear_combination D X (componentKernel K)
      (fun i => (componentKernel_properties hK i).1) C hC₀ hC a₀ l r (h n) (H.positive n) n ω
  have hB : leadingBias p (Icc l r) K f (highestDerivative D) = ∑ i, a₀ i * B₀ i := rfl
  have hEG (i : Coordinate p) :
      E i n ω * G n ω = scale n *
        ((Aₙ n ω i 0 - A₀ n i 0) *
          (empiricalCDF n (observations X n ω) (x + h n * l) - cdf ν (x + h n * l))) := by
    dsimp only [E, G, scale, noiseScale]
    ring
  change scale n * (h n * (densityEstimate p K x (h n) (observations X n ω) - f) -
      h n ^ (p + 2) * leadingBias p (Icc l r) K f (highestDerivative D)) -
      scale n * influenceComponent D X l r q (h n) n ω = ∑ i, S i n ω
  rw [hB, hlin, hfit]
  simp only [S, hEG, a, Bₙ, Aₙ, A₀, c, R, L, b, J, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Assembly


/-- Main paper, Theorem 1 (Distributional Approximation).
    The polynomial degree is `p + 1`, so it is at least one. -/
theorem distributional_approximation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {p : ℕ} {x : ℝ} {X : ℕ → Ω → ℝ} {K : ℝ → ℝ} {h : ℕ → ℝ}
    (hm : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = ν) (hi : iIndepFun X P)
    (D : LocalDGP ν p x) (hK : Kernel K) (H : Bandwidth p h) :
    distributionConverges P (fun n ω =>
      let s := scaledSupport D.support x (h n)
      let B := leadingBias p s K (D.density x) (highestDerivative D)
      let V := leadingVariance p s K (D.density x)
      (densityEstimate p K x (h n) (observations X n ω) - D.density x -
        h n ^ (p + 1) * B) / Real.sqrt (V / ((n : ℝ) * h n))) (gaussianReal 0 1) := by
  obtain ⟨l, r, hlr, hL, hR, hl, hr, hor, hW⟩ := D.eventual_window H.positive H.small
  have hs : Icc l r ⊆ Icc (-1) 1 := fun u hu => ⟨hL.trans hu.1, hu.2.trans hR⟩
  let q := equivalentKernel p (Icc l r) K (D.density x)
  let V := leadingVariance p (Icc l r) K (D.density x)
  let B := leadingBias p (Icc l r) K (D.density x) (highestDerivative D)
  have hA := (gram_positiveDefinite (p := p) D.positive (hK.continuous.mono hs)
    (fun u _ => hK.nonnegative u) (hK.positive_on_window hl hr hor)).det_pos
  obtain ⟨hVform, hV⟩ := variance_is_positive_tail (p := p) hK hs D.positive
    (isUnit_iff_ne_zero.mpr hA.ne')
  obtain ⟨C, hC₀, hC⟩ := equivalentKernel_bounded (p := p) (l := l) (r := r)
    (f := D.density x) hK
  have hqm : Measurable q := equivalentKernel_measurable hK
  let w := fun n => rawInfluence D l r (h n) q
  let g := fun n t => w n t - ∫ y, w n y ∂ν
  have hgm (n : ℕ) : Measurable (g n) :=
    (rawInfluence_measurable D l r (h n) hqm).sub measurable_const
  obtain ⟨C', _, hC'⟩ := rawInfluence_bounded D l r C hC₀ hC
  have hCmean (n : ℕ) : |∫ y, w n y ∂ν| ≤ C' := by
    have hb := norm_integral_le_of_norm_le_const (μ := ν) (f := w n) (ae_of_all _ (hC' (h n)))
    simpa using hb
  have hgb (n : ℕ) (t : ℝ) : |g n t| ≤ C' + C' := by
    exact (abs_sub_le (w n t) 0 (∫ y, w n y ∂ν)).trans
      (by simpa using add_le_add (hC' (h n) t) (hCmean n))
  have hgz (n : ℕ) : ∫ t, g n t ∂ν = 0 := by
    change (∫ t, w n t - ∫ y, w n y ∂ν ∂ν) = 0
    have hI : Integrable (w n) ν := Integrable.of_bound
      (rawInfluence_measurable D l r (h n) hqm).aestronglyMeasurable _ (ae_of_all _ (hC' (h n)))
    rw [integral_sub hI (integrable_const _)]
    simp
  have hlim : Tendsto (fun n => (∫ t, (g n t) ^ 2 ∂ν) / h n) atTop (𝓝 V) := by
    rw [show V = _ from hVform]
    exact centeredInfluence_moments D H hs hW q hqm C hC₀ hC
  have hCLT := centered_mean_limit hm hlaw hi H.positive H.nh g hgm _ hgb hgz hV hlim
  let Z := fun n ω => noiseScale n (h n) / V.sqrt * weightedMean X n (g n) ω
  let Y := fun n ω => noiseScale n (h n) *
    (h n * (densityEstimate p K x (h n) (observations X n ω) - D.density x) -
      h n ^ (p + 2) * B)
  let R := fun n ω => Y n ω - noiseScale n (h n) * weightedMean X n (g n) ω
  have hRsmall : EpsSmall P R :=
    regression_linear_approximation hm hlaw hi D H hK hs hl hr hor hW
  have hRS : EpsSmall P (fun n ω => R n ω / V.sqrt) := by
    rw [EpsSmall, tendstoInMeasure_iff_measureReal_norm] at hRsmall ⊢
    intro ε hε
    have hv : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
    simpa only [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hv, le_div_iff₀ hv] using
      hRsmall (ε * V.sqrt) (mul_pos hε hv)
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have hfinal := distribution_add_small (Y := Z) hCLT hRS
  intro y
  apply (hfinal y).congr'
  filter_upwards [hW, eventually_ge_atTop 1] with n hn hn'
  congr 1
  ext ω
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hv₀ : 0 < V := hV
  have hh₀ := H.positive n
  have he : Z n ω + R n ω / Real.sqrt V =
      (densityEstimate p K x (h n) (observations X n ω) - D.density x -
        h n ^ (p + 1) * B) / Real.sqrt (V / ((n : ℝ) * h n)) := by
    calc
      _ = Y n ω / Real.sqrt V := by simp only [Z, R]; ring
      _ = _ := by
        rw [Real.sqrt_div hv₀.le, Real.sqrt_mul hn₀.le]
        simp only [Y, noiseScale, show p + 2 = p + 1 + 1 by omega, pow_succ' (h n) (p + 1)]
        field_simp [(Real.sqrt_pos.mpr hV).ne', (Real.sqrt_pos.mpr hn₀).ne',
          (Real.sqrt_pos.mpr hh₀).ne']
        simp only [pow_two, Real.mul_self_sqrt hh₀.le]
  change (Z n ω + R n ω / Real.sqrt V ≤ y) ↔ _
  rw [he]
  simp only [hn.1, B, V, mem_setOf_eq]

end LocalPolynomialDensity

#print axioms LocalPolynomialDensity.distributional_approximation
