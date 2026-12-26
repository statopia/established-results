import Mathlib

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Matrix NNReal ENNReal

noncomputable section

namespace NingLiu

abbrev Nuisance (k : ℕ) := Fin k → ℝ
abbrev Parameter (k : ℕ) := Option (Fin k) → ℝ

def nullParameter {k : ℕ} (g : Nuisance k) : Parameter k
  | none => 0
  | some j => g j

def l1 {k : ℕ} (a : Nuisance k) : ℝ := ∑ j, |a j|

def basis {k : ℕ} (i : Option (Fin k)) : Parameter k := Pi.single i 1

def gradient {k : ℕ} (loss : Parameter k → ℝ) (b : Parameter k) : Parameter k :=
  fun i => fderiv ℝ loss b (basis i)

def hessian {k : ℕ} (loss : Parameter k → ℝ) (b : Parameter k) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ loss) b (basis j) (basis i)

def score {k : ℕ} (loss : Parameter k → ℝ) (w g : Nuisance k) : ℝ :=
  gradient loss (nullParameter g) none - w ⬝ᵥ (fun j => gradient loss (nullParameter g) (some j))

def segmentPoint {k : ℕ} (truth estimate : Nuisance k) (v : ℝ) : Nuisance k :=
  fun j => truth j + v * (estimate j - truth j)

def residualRow {k : ℕ} (loss : Parameter k → ℝ) (w g : Nuisance k) : Nuisance k :=
  fun j => hessian loss (nullParameter g) none (some j) -
    w ⬝ᵥ (fun i => hessian loss (nullParameter g) (some i) (some j))

lemma hessian_comm {k : ℕ} {loss : Parameter k → ℝ}
    (h₁ : Differentiable ℝ loss) (h₂ : Differentiable ℝ (fderiv ℝ loss))
    (b : Parameter k) (i j : Option (Fin k)) :
    hessian loss b i j = hessian loss b j i :=
  second_derivative_symmetric (fun p => (h₁ p).hasFDerivAt) (h₂ b).hasFDerivAt _ _

private lemma abs_dot_le {k : ℕ} (a b : Nuisance k) :
    |a ⬝ᵥ b| ≤ l1 a * ‖b‖ := by
  calc
    |a ⬝ᵥ b| ≤ ∑ j, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |a j| * ‖b‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm b j)
        (abs_nonneg _)
    _ = _ := by rw [l1, Finset.sum_mul]

private lemma l1_nonneg {k : ℕ} (a : Nuisance k) : 0 ≤ l1 a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1_sub_comm {k : ℕ} (a b : Nuisance k) : l1 (a - b) = l1 (b - a) := by
  unfold l1
  congr 1
  ext j
  exact abs_sub_comm (a j) (b j)

private def scoreFunctional {k : ℕ} (w : Nuisance k) :
    (Parameter k →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (basis none) -
  ∑ j, w j • ContinuousLinearMap.apply ℝ ℝ (basis (some j))

private lemma nullParameter_sum {k : ℕ} (d : Nuisance k) :
    nullParameter d = ∑ j, d j • basis (some j) := by
  classical
  funext i
  cases i with
  | none => simp [nullParameter, basis]
  | some i => simp [nullParameter, basis, Pi.single_apply]

private lemma score_segment_hasDerivAt {k : ℕ} {loss : Parameter k → ℝ}
    (h₂ : Differentiable ℝ (fderiv ℝ loss)) (w g ghat : Nuisance k) (v : ℝ) :
    HasDerivAt (fun x => score loss w (segmentPoint g ghat x))
      ((ghat - g) ⬝ᵥ residualRow loss w (segmentPoint g ghat v)) v := by
  have hp : HasDerivAt (fun x : ℝ => nullParameter g + x • nullParameter (ghat - g))
      (nullParameter (ghat - g)) v := by
    change HasDerivAt ((fun _ : ℝ => nullParameter g) + fun x => x • nullParameter (ghat - g)) _ _
    simpa only [one_smul, zero_add] using (hasDerivAt_const v (nullParameter g)).add
      ((hasDerivAt_id v).smul_const (nullParameter (ghat - g)))
  have he : (fun x : ℝ => nullParameter g + x • nullParameter (ghat - g)) =
      fun x => nullParameter (segmentPoint g ghat x) := by
    funext x i
    cases i <;> simp [nullParameter, segmentPoint, smul_eq_mul]
  rw [he] at hp
  have hv := ((h₂ (nullParameter (segmentPoint g ghat v))).hasFDerivAt.comp_hasDerivAt v hp)
  have hs := (scoreFunctional w).hasFDerivAt.comp_hasDerivAt v hv
  convert hs using 1
  · funext x
    simp [scoreFunctional, score, gradient, dotProduct, Finset.sum_apply]
  · let L := (scoreFunctional w).comp
        (fderiv ℝ (fderiv ℝ loss) (nullParameter (segmentPoint g ghat v)))
    change (ghat - g) ⬝ᵥ _ = L (nullParameter (ghat - g))
    rw [nullParameter_sum, map_sum]
    simp [L, dotProduct, scoreFunctional, residualRow, hessian, Finset.sum_apply]

/-- The scalar mean value expansion used in (3.3) and Appendix G.1. -/
lemma score_expansion {k : ℕ} {loss : Parameter k → ℝ}
    (h₂ : Differentiable ℝ (fderiv ℝ loss)) (w what g ghat : Nuisance k) :
    ∃ v ∈ Ioo (0 : ℝ) 1,
      score loss what ghat - score loss w g =
        (w - what) ⬝ᵥ (fun j => gradient loss (nullParameter g) (some j)) +
        (ghat - g) ⬝ᵥ residualRow loss what (segmentPoint g ghat v) := by
  have hd := score_segment_hasDerivAt h₂ what g ghat
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  have hz : segmentPoint g ghat 0 = g := by ext j; simp [segmentPoint]
  have ho : segmentPoint g ghat 1 = ghat := by ext j; simp [segmentPoint]
  rw [hz, ho, sub_zero, div_one] at he
  refine ⟨v, hv, ?_⟩
  rw [he, sub_dotProduct]
  simp only [score]
  ring

/-- The pointwise score bound of Appendix G.1, on the intersection of the four events. -/
lemma score_error {k : ℕ} {loss : Parameter k → ℝ}
    (h₂ : Differentiable ℝ (fderiv ℝ loss)) {w what g ghat : Nuisance k}
    {r₁ r₂ r₃ r₄ : ℝ} (h₁ : l1 (ghat - g) ≤ r₁) (hw : l1 (what - w) ≤ r₂)
    (hg : ‖fun j => gradient loss (nullParameter g) (some j)‖ ≤ r₃)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, ‖residualRow loss what (segmentPoint g ghat v)‖ ≤ r₄) :
    |score loss what ghat - score loss w g| ≤ r₂ * r₃ + r₁ * r₄ := by
  obtain ⟨v, hv, he⟩ := score_expansion h₂ w what g ghat
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_dot_le _ _).trans ?_
    rw [l1_sub_comm w what]
    exact mul_le_mul hw hg (norm_nonneg _) ((l1_nonneg _).trans hw)
  · exact (abs_dot_le _ _).trans (mul_le_mul h₁ (hs v (Ioo_subset_Icc_self hv))
      (norm_nonneg _) ((l1_nonneg _).trans h₁))

def nuisanceBlock {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun i j => I (some i) (some j)

def column {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) :
    Nuisance k := fun j => I (some j) none

def row {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) :
    Nuisance k := fun j => I none (some j)

def weight {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) : Nuisance k :=
  (nuisanceBlock I)⁻¹ *ᵥ column I

def partialInformation {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ)
    (w : Nuisance k) : ℝ := I none none - w ⬝ᵥ column I

def direction {k : ℕ} (w : Nuisance k) : Parameter k
  | none => 1
  | some j => -w j

/-- The row convention for the population weight in (2.4) equals the column convention
in Assumption 3.1 for a symmetric information matrix. -/
lemma weight_eq_row_mul_inverse {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ)
    (hSymm : ∀ i j, I i j = I j i) :
    weight I = row I ᵥ* (nuisanceBlock I)⁻¹ := by
  have hblock : (nuisanceBlock I)ᵀ = nuisanceBlock I := by
    ext i j
    exact hSymm (some j) (some i)
  have hcol : column I = row I := funext (fun j => hSymm (some j) none)
  rw [weight, hcol, ← vecMul_transpose, transpose_nonsing_inv, hblock]

lemma partialInformation_eq_schur {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ)
    (hSymm : ∀ i j, I i j = I j i) :
    partialInformation I (weight I) =
      I none none - (row I ᵥ* (nuisanceBlock I)⁻¹) ⬝ᵥ column I := by
  rw [partialInformation, weight_eq_row_mul_inverse I hSymm]

lemma direction_score {k : ℕ} (loss : Parameter k → ℝ) (w g : Nuisance k) :
    direction w ⬝ᵥ gradient loss (nullParameter g) = score loss w g := by
  simp [dotProduct, Fintype.sum_option, direction, score, ← Finset.sum_neg_distrib, sub_eq_add_neg]

lemma direction_information {k : ℕ} (I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ)
    (hInv : IsUnit (nuisanceBlock I).det)
    (hSymm : ∀ i j, I i j = I j i) :
    direction (weight I) ⬝ᵥ (I *ᵥ direction (weight I)) = partialInformation I (weight I) := by
  have hBlock : nuisanceBlock I *ᵥ weight I = column I := by
    rw [weight, mulVec_mulVec, mul_nonsing_inv _ hInv, one_mulVec]
  have hZero (j : Fin k) : (I *ᵥ direction (weight I)) (some j) = 0 := by
    have hj := congrFun hBlock j
    simp only [mulVec, dotProduct, nuisanceBlock] at hj
    simp only [mulVec, dotProduct, Fintype.sum_option, direction, mul_one, mul_neg,
      Finset.sum_neg_distrib, hj, column, add_neg_cancel]
  have hHead : (I *ᵥ direction (weight I)) none = partialInformation I (weight I) := by
    simp only [mulVec, dotProduct, Fintype.sum_option, direction, mul_one, mul_neg,
      Finset.sum_neg_distrib, partialInformation, column, sub_eq_add_neg]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [hSymm none (some j), mul_comm]
  simp [dotProduct, Fintype.sum_option, direction, hZero, hHead]

/-- The full right side of (A.3), including the terms of order η₅ and η₂η₅. -/
lemma information_error {k : ℕ}
    (H I : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) (w what : Nuisance k)
    {r₂ r₅ : ℝ} (hw : l1 (what - w) ≤ r₂) (h₅ : ∀ i j, |H i j - I i j| ≤ r₅)
    (hSymm : ∀ i j, I i j = I j i) :
    |partialInformation H what - partialInformation I w| ≤
      r₅ * (1 + l1 w) + r₂ * (‖row I‖ + r₅) := by
  have h₅₀ := (abs_nonneg _).trans (h₅ none none)
  have hCol : ‖column H - column I‖ ≤ r₅ := by
    rw [pi_norm_le_iff_of_nonneg h₅₀]
    intro j
    simpa [column, Real.norm_eq_abs] using h₅ (some j) none
  have hRow : column I = row I := funext (fun j => hSymm (some j) none)
  have hHat : ‖column H‖ ≤ ‖row I‖ + r₅ := by
    rw [← hRow, add_comm]
    exact (norm_le_norm_sub_add (column H) (column I)).trans (add_le_add hCol le_rfl)
  have hDecomp :
      partialInformation H what - partialInformation I w =
        (H none none - I none none) -
          w ⬝ᵥ (column H - column I) - (what - w) ⬝ᵥ column H := by
    simp only [partialInformation, dotProduct_sub, sub_dotProduct]
    ring
  rw [hDecomp, show r₅ * (1 + l1 w) = r₅ + l1 w * r₅ by ring]
  have habs (x y : ℝ) : |x - y| ≤ |x| + |y| := by simpa using abs_sub_le x 0 y
  refine (habs _ _).trans (add_le_add ((habs _ _).trans (add_le_add (h₅ _ _) ?_)) ?_)
  · exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hCol (l1_nonneg _))
  · exact (abs_dot_le _ _).trans (mul_le_mul hw hHat (norm_nonneg _) ((l1_nonneg _).trans hw))

def Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

def gaussianDensityBound : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma gaussianDensityBound_nonneg : 0 ≤ gaussianDensityBound := by
  unfold gaussianDensityBound
  positivity

private lemma gaussian_realMass (E : Set ℝ) :
    (gaussianReal 0 1).real E = ∫ x in E, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

lemma gaussian_cdf_modulus {a b : ℝ} (hab : a ≤ b) :
    Φ b - Φ a ≤ gaussianDensityBound * (b - a) := by
  let μ := gaussianReal 0 1
  have hd : Disjoint (Iic a) (Ioc a b) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => (not_lt_of_ge hx) hy.1
  have hu : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hadd := measureReal_union (μ := μ) hd measurableSet_Ioc
  rw [hu] at hadd
  have hBound : ∀ x, ‖gaussianPDFReal 0 1 x‖ ≤ gaussianDensityBound := by
    intro x
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, gaussianDensityBound]
    conv_rhs => rw [← mul_one (Real.sqrt (2 * Real.pi))⁻¹]
    have hex : Real.exp (-(x ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact mul_le_mul_of_nonneg_left hex gaussianDensityBound_nonneg
  have hint := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Ioc a b) (f := gaussianPDFReal 0 1)
    (by simp [Real.volume_Ioc]) (fun x _ => hBound x)
  have hdiff : Φ b - Φ a = μ.real (Ioc a b) := by
    simp only [Φ, cdf_eq_real]
    change μ.real (Iic b) - μ.real (Iic a) = _
    linarith
  rw [hdiff, gaussian_realMass]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, max_eq_left (sub_nonneg.mpr hab)] using hint)


section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def distribution (X : Ω → ℝ) (t : ℝ) : ℝ := μ.real {x | X x ≤ t}

private lemma distribution_bounds (X : Ω → ℝ) (t : ℝ) :
    0 ≤ distribution μ X t ∧ distribution μ X t ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

/-- The upper shifted-CDF comparison in Appendix G.1 and Appendix A.2. -/
lemma distribution_shift_upper {X Y : Ω → ℝ} {E : Set Ω} {q : ℝ}
    (h : ∀ x ∈ E, |X x - Y x| ≤ q) (t : ℝ) :
    distribution μ X t ≤ distribution μ Y (t + q) + μ.real Eᶜ := by
  apply le_trans (measureReal_mono (s₂ := {x | Y x ≤ t + q} ∪ Eᶜ) ?_)
    (measureReal_union_le _ _)
  intro x hx
  by_cases he : x ∈ E
  · have hb := (abs_le.mp (h x he)).1
    exact Or.inl (by change X x ≤ t at hx; change Y x ≤ t + q; linarith)
  · exact Or.inr he

/-- The two shifted-CDF comparisons, with the Gaussian modulus of continuity. -/
lemma distribution_shift_error {X Y : Ω → ℝ} {E : Set Ω} {q D : ℝ} (hq : 0 ≤ q)
    (hclose : ∀ x ∈ E, |X x - Y x| ≤ q)
    (hY : ∀ t, |distribution μ Y t - Φ t| ≤ D) (t : ℝ) :
    |distribution μ X t - Φ t| ≤ D + gaussianDensityBound * q + μ.real Eᶜ := by
  have hu := distribution_shift_upper μ hclose t
  have hl := distribution_shift_upper μ
    (X := Y) (Y := X) (fun x hx => by rw [abs_sub_comm]; exact hclose x hx) (t - q)
  rw [sub_add_cancel] at hl
  have hgu := gaussian_cdf_modulus (a := t) (b := t + q) (by linarith)
  have hgl := gaussian_cdf_modulus (a := t - q) (b := t) (by linarith)
  have h₁ : t + q - t = q := by ring
  have h₂ : t - (t - q) = q := by ring
  rw [h₁] at hgu
  rw [h₂] at hgl
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hY (t - q))).1],
    by linarith [(abs_le.mp (hY (t + q))).2]⟩

lemma normal_tail_bound {Y : Ω → ℝ} {D : ℝ}
    (hY : Measurable Y) (h : ∀ t, |distribution μ Y t - Φ t| ≤ D) (M : ℝ) :
    μ.real {x | M < |Y x|} ≤ Φ (-M) + (1 - Φ M) + 2 * D := by
  calc
    _ ≤ μ.real ({x | Y x ≤ -M} ∪ {x | Y x ≤ M}ᶜ) :=
      measureReal_mono (by
        intro x hx
        change M < |Y x| at hx
        by_cases hy : Y x ≤ M
        · exact Or.inl (by change Y x ≤ -M; rw [abs_eq_max_neg] at hx; rcases lt_max_iff.mp hx with hh | hh <;> linarith)
        · exact Or.inr hy)
    _ ≤ μ.real {x | Y x ≤ -M} + μ.real {x | Y x ≤ M}ᶜ := measureReal_union_le _ _
    _ = distribution μ Y (-M) + (1 - distribution μ Y M) := by
      rw [probReal_compl_eq_one_sub (measurableSet_le hY measurable_const)]
      rfl
    _ ≤ _ := by linarith [(abs_le.mp (h (-M))).2, (abs_le.mp (h M)).1]

/-- The product-event split in (A.4). -/
lemma studentized_tail_split (U R : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {x | δ < |U x * R x - U x|} ≤
      μ.real {x | δ⁻¹ < |U x|} + μ.real {x | δ ^ 2 < |1 - R x|} := by
  refine (measureReal_mono (s₂ := {x | δ⁻¹ < |U x|} ∪ {x | δ ^ 2 < |1 - R x|}) ?_).trans
    (measureReal_union_le _ _)
  intro x hx
  change δ < |U x * R x - U x| at hx
  by_contra hbad
  have h₁ : |U x| ≤ δ⁻¹ := le_of_not_gt (fun h => hbad (Or.inl h))
  have h₂ : |1 - R x| ≤ δ ^ 2 := le_of_not_gt (fun h => hbad (Or.inr h))
  have heq : U x * R x - U x = -(U x * (1 - R x)) := by ring
  have hb := mul_le_mul h₁ h₂ (abs_nonneg _) (inv_nonneg.mpr hδ.le)
  rw [heq, abs_neg, abs_mul] at hx
  have hprod : δ⁻¹ * δ ^ 2 = δ := by field_simp
  rw [hprod] at hb
  exact (not_lt_of_ge hb) hx

end Probability

lemma gaussian_cdf_tail_symmetry (a : ℝ) : Φ (-a) = 1 - Φ a := by
  have heven (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal]
  have hcompl : (gaussianReal 0 1).real (Ioi a) = 1 - Φ a := by
    rw [Φ, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [← hcompl, Φ, cdf_eq_real, gaussian_realMass, gaussian_realMass]
  calc
    (∫ x in Iic (-a), gaussianPDFReal 0 1 x) =
        ∫ x in Iic (-a), gaussianPDFReal 0 1 (-x) := by simp only [heven]
    _ = _ := by rw [integral_comp_neg_Iic, neg_neg]

/-- The one-sided Gaussian tail estimate used for the first term in (A.4). -/
lemma gaussian_mills_bound {a : ℝ} (ha : 0 < a) :
    1 - Φ a ≤ (gaussianDensityBound / a) * Real.exp (-(a ^ 2) / 2) := by
  let g (x : ℝ) : ℝ := -Real.exp (-(x ^ 2) / 2)
  let gp (x : ℝ) : ℝ := x * Real.exp (-(x ^ 2) / 2)
  have hd (x : ℝ) : HasDerivAt g (gp x) x := by
    convert ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).neg using 1
    simp only [gp, Nat.cast_ofNat, Pi.neg_apply]
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
      convert (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_mul_atTop_of_neg
        (show (-1 / 2 : ℝ) < 0 by norm_num) using 1
      funext x
      ring
    simpa only [g, neg_zero] using (Real.tendsto_exp_atBot.comp hh).neg
  have hg₀ (x : ℝ) (hx : x ∈ Ioi a) : 0 ≤ gp x :=
    mul_nonneg (ha.trans hx).le (Real.exp_nonneg _)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x (_ : x ∈ Ici a) => hd x) hg₀ hlim
  have hfi := integrableOn_Ioi_deriv_of_nonneg' (fun x (_ : x ∈ Ici a) => hd x) hg₀ hlim
  have hdom (x : ℝ) (hx : x ∈ Ioi a) :
      gaussianPDFReal 0 1 x ≤ (gaussianDensityBound / a) * gp x := by
    have hax : 1 ≤ x / a := (le_div_iff₀ ha).mpr (by simpa using (show a ≤ x from le_of_lt hx))
    have hpdf : gaussianPDFReal 0 1 x = gaussianDensityBound * Real.exp (-(x ^ 2) / 2) := by
      simp [gaussianPDFReal, gaussianDensityBound]
    rw [hpdf]
    have hm := mul_le_mul_of_nonneg_right hax
      (mul_nonneg gaussianDensityBound_nonneg (Real.exp_nonneg (-(x ^ 2) / 2)))
    convert hm using 1 <;> dsimp [gp] <;> ring
  have hle := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (hfi.const_mul (gaussianDensityBound / a)) measurableSet_Ioi hdom
  have hcompl : 1 - Φ a = (gaussianReal 0 1).real (Ioi a) := by
    rw [Φ, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [hcompl, gaussian_realMass]
  convert hle using 1
  rw [integral_const_mul, hint]
  simp [g]

lemma normal_tails_vanish (ε : ℝ) (hε : 0 < ε) :
    ∃ M ≥ (1 : ℝ), ∀ x ≥ M, Φ (-x) < ε ∧ 1 - Φ x < ε := by
  let M := 1 + gaussianDensityBound / ε
  have hM : 1 ≤ M := le_add_of_nonneg_right (div_nonneg gaussianDensityBound_nonneg hε.le)
  refine ⟨M, hM, fun x hx => ?_⟩
  have hxp : 0 < x := zero_lt_one.trans_le (hM.trans hx)
  have hxa : gaussianDensityBound / ε < x := by dsimp [M] at hx; linarith
  have hdiv : gaussianDensityBound / x < ε := by
    have hh := (div_lt_iff₀ hε).mp hxa
    exact (div_lt_iff₀ hxp).mpr (by simpa [mul_comm] using hh)
  have hex : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hb := (gaussian_mills_bound hxp).trans
    (mul_le_of_le_one_right (div_nonneg gaussianDensityBound_nonneg hxp.le) hex)
  rw [gaussian_cdf_tail_symmetry]
  exact ⟨hb.trans_lt hdiv, hb.trans_lt hdiv⟩

/-- Rationalization of the ratio of inverse square root normalizers. -/
lemma inverse_sqrt_ratio_bound {i ihat c : ℝ} (hc : 0 < c) (hi : c ≤ i)
    (hhat : c / 2 ≤ ihat) :
    |1 - Real.sqrt i / Real.sqrt ihat| ≤ |ihat - i| / (c / 2) := by
  have hp : 0 < Real.sqrt ihat := Real.sqrt_pos.2 (by linarith)
  have hsum : 0 < Real.sqrt ihat + Real.sqrt i := add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)
  have hrat :
      1 - Real.sqrt i / Real.sqrt ihat =
        (ihat - i) / ((Real.sqrt ihat + Real.sqrt i) * Real.sqrt ihat) := by
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ ihat by linarith), Real.sq_sqrt (show 0 ≤ i by linarith)]
  have hden : c / 2 ≤ (Real.sqrt ihat + Real.sqrt i) * Real.sqrt ihat := by
    nlinarith [Real.sq_sqrt (show 0 ≤ ihat by linarith),
      mul_nonneg (Real.sqrt_nonneg i) (Real.sqrt_nonneg ihat)]
  rw [hrat, abs_div, abs_of_pos (mul_pos hsum hp)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hden


/-- The null parameter space, encoded by its nuisance coordinates. The target coordinate is zero. -/
def SparseNull (k s : ℕ) :=
  { g : Nuisance k // (Finset.univ.filter (fun j => g j ≠ 0)).card ≤ s }

instance (k s : ℕ) : Nonempty (SparseNull k s) :=
  ⟨⟨0, by simp⟩⟩

/-- The correctly specified experiment with its sample negative log-likelihood and estimators. -/
structure Model (k s : ℕ → ℕ) (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] where
  law : ∀ n, SparseNull (k n) (s n) → Measure (Ω n)
  isProbability : ∀ n b, IsProbabilityMeasure (law n b)
  loss : ∀ n, Ω n → Parameter (k n) → ℝ
  lossMeasurable : ∀ n, Measurable (fun p : Ω n × Parameter (k n) => loss n p.1 p.2)
  differentiableLoss : ∀ n x, Differentiable ℝ (loss n x)
  differentiableGradient : ∀ n x, Differentiable ℝ (fderiv ℝ (loss n x))
  betaHat : ∀ n, Ω n → Parameter (k n)
  betaHatMeasurable : ∀ n, Measurable (betaHat n)
  weightHat : ∀ n, Ω n → Nuisance (k n)
  weightHatMeasurable : ∀ n, Measurable (weightHat n)

section ModelDefinitions

variable {k s : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (M : Model k s Ω) (n : ℕ) (b : SparseNull (k n) (s n))

instance : IsProbabilityMeasure (M.law n b) := M.isProbability n b

def gammaHat (x : Ω n) : Nuisance (k n) := fun j => M.betaHat n x (some j)

def trueInformation : Matrix (Option (Fin (k n))) (Option (Fin (k n))) ℝ :=
  fun i j => ∫ x, hessian (M.loss n x) (nullParameter b.val) i j ∂M.law n b

lemma trueInformation_comm (i j : Option (Fin (k n))) :
    trueInformation M n b i j = trueInformation M n b j i := by
  simp only [trueInformation]
  exact integral_congr_ae (Eventually.of_forall (fun x =>
    hessian_comm (M.differentiableLoss n x) (M.differentiableGradient n x) _ _ _))

def trueWeight : Nuisance (k n) := weight (trueInformation M n b)

def truePartial : ℝ := partialInformation (trueInformation M n b) (trueWeight M n b)

def estimatedPartial (x : Ω n) : ℝ :=
  partialInformation (hessian (M.loss n x) (M.betaHat n x)) (M.weightHat n x)

def estimatedScore (x : Ω n) : ℝ :=
  score (M.loss n x) (M.weightHat n x) (gammaHat M n x)

def oracleScore (x : Ω n) : ℝ :=
  score (M.loss n x) (trueWeight M n b) b.val

/-- The standardized score exactly as it occurs in Assumption 3.12. -/
def cltStatistic (x : Ω n) : ℝ :=
  let I := trueInformation M n b
  let v := direction (trueWeight M n b)
  Real.sqrt n * (v ⬝ᵥ gradient (M.loss n x) (nullParameter b.val)) /
    Real.sqrt (v ⬝ᵥ (I *ᵥ v))

def oracleStatistic (x : Ω n) : ℝ :=
  Real.sqrt n * oracleScore M n b x / Real.sqrt (truePartial M n b)

def trueNormalized (x : Ω n) : ℝ :=
  Real.sqrt n * estimatedScore M n x / Real.sqrt (truePartial M n b)

/-- The statistic (3.5). A real-valued extension outside the positive-information event. -/
def scoreStatistic (x : Ω n) : ℝ :=
  Real.sqrt n * estimatedScore M n x / Real.sqrt (estimatedPartial M n x)

lemma cltStatistic_eq_oracle (hInv : IsUnit (nuisanceBlock (trueInformation M n b)).det) :
    cltStatistic M n b = oracleStatistic M n b := by
  funext x
  simp only [cltStatistic, oracleStatistic, oracleScore, trueWeight, truePartial]
  rw [direction_score, direction_information _ hInv (trueInformation_comm M n b)]

end ModelDefinitions

private lemma measurable_directional {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {f : Ω → Parameter k → ℝ}
    (hm : Measurable (fun p : Ω × Parameter k => f p.1 p.2))
    (hd : ∀ x, Differentiable ℝ (f x)) (d : Parameter k) :
    Measurable (fun p : Ω × Parameter k => fderiv ℝ (f p.1) p.2 d) := by
  let a (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  let Q (m : ℕ) (p : Ω × Parameter k) :=
    (f p.1 (p.2 + a m • d) - f p.1 p.2) / a m
  have hQ (m : ℕ) : Measurable (Q m) := by
    have hshift : Measurable (fun p : Ω × Parameter k => (p.1, p.2 + a m • d)) := by
      fun_prop
    exact ((hm.comp hshift).sub hm).div_const _
  have ha : Tendsto a atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall (fun m => by change a m ≠ 0; dsimp [a]; positivity)⟩
  refine measurable_of_tendsto_metrizable (f := Q) (by intro m; exact hQ m) ?_
  apply tendsto_pi_nhds.mpr
  intro p
  have hline : HasDerivAt (fun t : ℝ => p.2 + t • d) d 0 := by
    change HasDerivAt ((fun _ : ℝ => p.2) + fun t => t • d) d 0
    simpa only [one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) p.2).add ((hasDerivAt_id (0 : ℝ)).smul_const d)
  have hderiv : HasFDerivAt (f p.1) (fderiv ℝ (f p.1) p.2) (p.2 + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using (hd p.1 p.2).hasFDerivAt
  have h := (hderiv.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero.comp ha
  simpa only [Q, zero_smul, add_zero, zero_add, Function.comp_apply, smul_eq_mul, div_eq_inv_mul] using h

section ModelMeasurability

variable {k s : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (M : Model k s Ω) (n : ℕ)

lemma measurable_gradient (i : Option (Fin (k n))) :
    Measurable (fun p : Ω n × Parameter (k n) => gradient (M.loss n p.1) p.2 i) :=
  measurable_directional (M.lossMeasurable n) (M.differentiableLoss n) (basis i)

lemma measurable_hessian (i j : Option (Fin (k n))) :
    Measurable (fun p : Ω n × Parameter (k n) => hessian (M.loss n p.1) p.2 i j) := by
  have hd (x : Ω n) (p : Parameter (k n)) :
      HasFDerivAt (fun q => gradient (M.loss n x) q i)
        ((ContinuousLinearMap.apply ℝ ℝ (basis i)).comp (fderiv ℝ (fderiv ℝ (M.loss n x)) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).hasFDerivAt.comp p
      ((M.differentiableGradient n x p).hasFDerivAt)
  convert measurable_directional (measurable_gradient M n i)
    (fun x p => (hd x p).differentiableAt) (basis j) using 1
  funext p
  rw [(hd p.1 p.2).fderiv]
  rfl

lemma measurable_gammaHat : Measurable (gammaHat M n) :=
  measurable_pi_iff.mpr (fun j => (measurable_pi_apply (some j)).comp (M.betaHatMeasurable n))

lemma measurable_nullParameter : Measurable (nullParameter (k := k n)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | none => exact measurable_const
  | some j => exact measurable_pi_apply j

lemma measurable_score_of {w g : Ω n → Nuisance (k n)}
    (hw : Measurable w) (hg : Measurable g) :
    Measurable (fun x => score (M.loss n x) (w x) (g x)) := by
  have hp : Measurable (fun x : Ω n => (x, nullParameter (g x))) :=
    measurable_id.prodMk ((measurable_nullParameter n).comp hg)
  have hcoord (i : Option (Fin (k n))) := (measurable_gradient M n i).comp hp
  apply (hcoord none).sub
  exact Finset.measurable_sum _ (fun j _ =>
    ((measurable_pi_apply j).comp hw).mul (hcoord (some j)))

lemma measurable_estimatedScore : Measurable (estimatedScore M n) :=
  measurable_score_of M n (M.weightHatMeasurable n) (measurable_gammaHat M n)

lemma measurable_estimatedPartial : Measurable (estimatedPartial M n) := by
  have hp := measurable_id.prodMk (M.betaHatMeasurable n)
  have h (i j : Option (Fin (k n))) := (measurable_hessian M n i j).comp hp
  apply (h none none).sub
  exact Finset.measurable_sum _ (fun j _ =>
    ((measurable_pi_apply j).comp (M.weightHatMeasurable n)).mul (h (some j) none))

lemma measurable_scoreStatistic : Measurable (scoreStatistic M n) :=
  ((measurable_estimatedScore M n).const_mul _).div
    (Real.continuous_sqrt.measurable.comp (measurable_estimatedPartial M n))

lemma measurable_trueNormalized (b : SparseNull (k n) (s n)) :
    Measurable (trueNormalized M n b) :=
  ((measurable_estimatedScore M n).const_mul _).div_const _

end ModelMeasurability


section UniformLimits

variable {B Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (P : ∀ n, B n → Measure (Ω n)) [∀ n b, IsProbabilityMeasure (P n b)]

/-- The epsilon formulation of uniform little-o for a nonnegative quantity. -/
def UniformSmall (f : ∀ n, B n → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ b, f n b < ε

lemma UniformSmall.mono {f g : ∀ n, B n → ℝ} (h : UniformSmall g)
    (hle : ∀ n b, f n b ≤ g n b) : UniformSmall f :=
  fun ε hε => (h ε hε).mono (fun n hn b => (hle n b).trans_lt (hn b))

lemma UniformSmall.add {f g : ∀ n, B n → ℝ} (hf : UniformSmall f) (hg : UniformSmall g) :
    UniformSmall (fun n b => f n b + g n b) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity), hg (ε / 2) (by positivity)] with n hf' hg' b
  linarith [hf' b, hg' b]

lemma UniformSmall.const_mul {f : ∀ n, B n → ℝ} (hf : UniformSmall f)
    {C : ℝ} (hC : 0 ≤ C) : UniformSmall (fun n b => C * f n b) := by
  intro ε hε
  rcases eq_or_lt_of_le hC with rfl | hC
  · exact Eventually.of_forall (by simp [hε])
  · exact (hf (ε / C) (div_pos hε hC)).mono (fun n hn b =>
      (lt_div_iff₀ hC).mp (hn b) |>.trans_eq' (mul_comm _ _))

lemma uniformSmall_of_tendsto {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    UniformSmall (fun n (_ : B n) => f n) :=
  fun ε hε => ((tendsto_order.mp h).2 ε hε).mono (fun _ hn _ => hn)

/-- The epsilon formulation of convergence in (3.8), uniformly in both indices. -/
def UniformNormal (X : ∀ n, B n → Ω n → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ b t, |distribution (P n b) (X n b) t - Φ t| < ε

def uniformCDFError (X : ∀ n, B n → Ω n → ℝ) (n : ℕ) : ℝ :=
  ⨆ b, ⨆ t : ℝ, |distribution (P n b) (X n b) t - Φ t|

lemma uniformNormal_iff [∀ n, Nonempty (B n)] (X : ∀ n, B n → Ω n → ℝ) :
    UniformNormal P X ↔ Tendsto (uniformCDFError P X) atTop (𝓝 0) := by
  have hb (n : ℕ) (b : B n) (t : ℝ) :
      |distribution (P n b) (X n b) t - Φ t| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := distribution_bounds (P n b) (X n b) t
    have h₃ : 0 ≤ Φ t := cdf_nonneg _ _
    have h₄ : Φ t ≤ 1 := cdf_le_one _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsup (n : ℕ) (b : B n) (t : ℝ) :
      |distribution (P n b) (X n b) t - Φ t| ≤ uniformCDFError P X n :=
    by
      have hinner (β : B n) : BddAbove (range (fun u : ℝ => |distribution (P n β) (X n β) u - Φ u|)) :=
        ⟨1, by rintro _ ⟨u, rfl⟩; exact hb n β u⟩
      have houter : BddAbove (range (fun β : B n => ⨆ u : ℝ, |distribution (P n β) (X n β) u - Φ u|)) :=
        ⟨1, by rintro _ ⟨β, rfl⟩; exact ciSup_le (hb n β)⟩
      exact (le_ciSup (hinner b) t).trans (le_ciSup houter b)
  constructor
  · intro h
    apply tendsto_order.mpr
    refine ⟨fun ε hε => Eventually.of_forall (fun n => ?_), fun ε hε => ?_⟩
    · let b : B n := Classical.choice (inferInstance : Nonempty (B n))
      exact hε.trans_le ((abs_nonneg _).trans (hsup n b 0))
    · filter_upwards [h (ε / 2) (by positivity)] with n hn
      exact (ciSup_le (fun b => ciSup_le (fun t => (hn b t).le))).trans_lt (by linarith)
  · intro h ε hε
    exact ((tendsto_order.mp h).2 ε hε).mono (fun n hn b t => (hsup n b t).trans_lt hn)

/-- The uniform high-probability condition in Assumptions 3.9–3.11 and 3.13. -/
def UniformHigh (E : ∀ n, B n → Set (Ω n)) : Prop :=
  Tendsto (fun n => ⨅ b, (P n b).real (E n b)) atTop (𝓝 1)

lemma uniformHigh_iff_bad [∀ n, Nonempty (B n)] (E : ∀ n, B n → Set (Ω n))
    (hE : ∀ n b, NullMeasurableSet (E n b) (P n b)) :
    UniformHigh P E ↔ UniformSmall (fun n b => (P n b).real (E n b)ᶜ) := by
  have hb (n : ℕ) (b : B n) : (P n b).real (E n b) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hinf (n : ℕ) (b : B n) : (⨅ v, (P n v).real (E n v)) ≤ (P n b).real (E n b) :=
    ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact measureReal_nonneg⟩ b
  constructor
  · intro h ε hε
    have hlarge := (tendsto_order.mp h).1 (1 - ε) (by linarith)
    filter_upwards [hlarge] with n hn b
    rw [probReal_compl_eq_one_sub₀ (hE n b)]
    linarith [hinf n b]
  · intro h
    refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => Eventually.of_forall fun n => ?_⟩
    · filter_upwards [h ((1 - y) / 2) (by linarith)] with n hn
      have hlow : 1 - (1 - y) / 2 ≤ ⨅ v, (P n v).real (E n v) := by
        apply le_ciInf
        intro b
        have := hn b
        rw [probReal_compl_eq_one_sub₀ (hE n b)] at this
        linarith
      exact (show y < 1 - (1 - y) / 2 by linarith).trans_le hlow
    · let b : B n := Classical.choice (inferInstance : Nonempty (B n))
      exact ((hinf n b).trans (hb n b)).trans_lt hy

omit [∀ n b, IsProbabilityMeasure (P n b)] in
lemma bad_inter {E F : ∀ n, B n → Set (Ω n)}
    (hE : UniformSmall (fun n b => (P n b).real (E n b)ᶜ))
    (hF : UniformSmall (fun n b => (P n b).real (F n b)ᶜ)) :
    UniformSmall (fun n b => (P n b).real (E n b ∩ F n b)ᶜ) := by
  apply (hE.add hF).mono
  intro n b
  rw [compl_inter]
  exact measureReal_union_le _ _

/-- Uniform CDF transfer by the shifted bounds. -/
lemma uniformNormal_of_close {X Y : ∀ n, B n → Ω n → ℝ} (hY : UniformNormal P Y)
    (hclose : ∀ q > 0, UniformSmall (fun n b => (P n b).real {x | q < |X n b x - Y n b x|})) :
    UniformNormal P X := by
  intro ε hε
  let q := ε / (4 * (gaussianDensityBound + 1))
  have hK := gaussianDensityBound_nonneg
  have hq : 0 < q := by dsimp [q]; positivity
  have hKq : gaussianDensityBound * q ≤ ε / 4 := by
    have heq : q * (4 * (gaussianDensityBound + 1)) = ε := by
      dsimp [q]
      field_simp
    nlinarith
  filter_upwards [hY (ε / 4) (by positivity), hclose q hq (ε / 4) (by positivity)] with n hy hc b t
  let E : Set (Ω n) := {x | |X n b x - Y n b x| ≤ q}
  have hE : Eᶜ = {x | q < |X n b x - Y n b x|} := by ext x; simp [E]
  have hd := distribution_shift_error (P n b) hq.le
    (E := E) (fun x hx => hx) (fun t => (hy b t).le) t
  rw [hE] at hd
  linarith [hc b]

end UniformLimits


/-- Deterministic nonnegative rates η₁,…,η₅ (indexed from zero) and the common uniform
constant in the paper's ≲ notation. The maximum of five individual constants also works. -/
structure Rates where
  η : Fin 5 → ℕ → ℝ≥0
  factor : ℝ≥0

def Rates.raw (r : Rates) (j : Fin 5) (n : ℕ) : ℝ := r.η j n

def Rates.bound (r : Rates) (j : Fin 5) (n : ℕ) : ℝ := (r.factor : ℝ) * r.raw j n

def Rates.scoreRate (r : Rates) (n : ℕ) : ℝ :=
  r.bound 1 n * r.bound 2 n + r.bound 0 n * r.bound 3 n

lemma Rates.raw_nonneg (r : Rates) (j : Fin 5) (n : ℕ) : 0 ≤ r.raw j n :=
  NNReal.coe_nonneg _

lemma Rates.bound_nonneg (r : Rates) (j : Fin 5) (n : ℕ) : 0 ≤ r.bound j n :=
  mul_nonneg (NNReal.coe_nonneg _) (r.raw_nonneg j n)

lemma Rates.scoreRate_nonneg (r : Rates) (n : ℕ) : 0 ≤ r.scoreRate n :=
  add_nonneg (mul_nonneg (r.bound_nonneg _ _) (r.bound_nonneg _ _))
    (mul_nonneg (r.bound_nonneg _ _) (r.bound_nonneg _ _))

section Assumptions

variable {k s : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (M : Model k s Ω) (r : Rates) (n : ℕ) (b : SparseNull (k n) (s n))

def F1 : Set (Ω n) := {x | l1 (gammaHat M n x - b.val) ≤ r.bound 0 n}

def F2 : Set (Ω n) := {x | l1 (M.weightHat n x - trueWeight M n b) ≤ r.bound 1 n}

def F3 : Set (Ω n) :=
  {x | ‖fun j => gradient (M.loss n x) (nullParameter b.val) (some j)‖ ≤ r.bound 2 n}

def F4 : Set (Ω n) :=
  {x | ∀ v ∈ Icc (0 : ℝ) 1,
    ‖residualRow (M.loss n x) (M.weightHat n x) (segmentPoint b.val (gammaHat M n x) v)‖
      ≤ r.bound 3 n}

def F5 : Set (Ω n) :=
  {x | ∀ i j, |hessian (M.loss n x) (M.betaHat n x) i j - trueInformation M n b i j|
    ≤ r.bound 4 n}

def F1234 : Set (Ω n) := ((F1 M r n b ∩ F2 M r n b) ∩ F3 M r n b) ∩ F4 M r n b

def F12345 : Set (Ω n) := F1234 M r n b ∩ F5 M r n b

def scoreGood : Set (Ω n) :=
  {x | |estimatedScore M n x - oracleScore M n b x| ≤ r.scoreRate n}

private lemma measurable_l1 {k : ℕ} : Measurable (l1 (k := k)) :=
  Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).abs)

lemma measurable_F1 : MeasurableSet (F1 M r n b) :=
  measurableSet_le (measurable_l1.comp ((measurable_gammaHat M n).sub_const _)) measurable_const

lemma measurable_F2 : MeasurableSet (F2 M r n b) :=
  measurableSet_le (measurable_l1.comp ((M.weightHatMeasurable n).sub_const _)) measurable_const

lemma measurable_F3 : MeasurableSet (F3 M r n b) := by
  apply measurableSet_le _ measurable_const
  apply Measurable.norm
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_gradient M n (some j)).comp (measurable_id.prodMk measurable_const)

lemma measurable_F5 : MeasurableSet (F5 M r n b) := by
  unfold F5
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_le _ measurable_const
  exact (((measurable_hessian M n i j).comp
    (measurable_id.prodMk (M.betaHatMeasurable n))).sub_const _).abs

lemma measurable_scoreGood : MeasurableSet (scoreGood M r n b) := by
  have hOracle : Measurable (oracleScore M n b) :=
    measurable_score_of M n measurable_const measurable_const
  exact measurableSet_le ((measurable_estimatedScore M n).sub hOracle).abs measurable_const

/-- The five uniform assumptions of Theorem 3.14. -/
structure UniformAssumptions where
  rates_zero : ∀ j, Tendsto (r.raw j) atTop (𝓝 0)
  estimationGamma : UniformHigh M.law (F1 M r)
  estimationWeight : UniformHigh M.law (F2 M r)
  noise : UniformHigh M.law (F3 M r)
  stabilityEvent : ∀ n b, NullMeasurableSet (F4 M r n b) (M.law n b)
  stability : UniformHigh M.law (F4 M r)
  clt : Tendsto (uniformCDFError M.law (cltStatistic M)) atTop (𝓝 0)
  lower : ℝ
  lower_pos : 0 < lower
  partial_lower : ∀ n b, 0 < n → lower ≤ truePartial M n b
  hessianConvergence : UniformHigh M.law (F5 M r)

/-- The three additional little-o conditions in Theorem 3.14. -/
structure RateConditions : Prop where
  weightTimesHessian : UniformSmall (fun n b => l1 (trueWeight M n b) * r.raw 4 n)
  weightErrorTimesInformation :
    UniformSmall (fun n b => r.raw 1 n * ‖row (trueInformation M n b)‖)
  score : Tendsto
    (fun n : ℕ => Real.sqrt n * (r.raw 1 n * r.raw 2 n + r.raw 0 n * r.raw 3 n)) atTop (𝓝 0)

/-- From the event intersection to the bound in (A.1). -/
lemma scoreGood_of_F1234 {x : Ω n} (h : x ∈ F1234 M r n b) : x ∈ scoreGood M r n b :=
  score_error (M.differentiableGradient n x) h.1.1.1 h.1.1.2 h.1.2 h.2

lemma F1234_bad_small (h : UniformAssumptions M r) :
    UniformSmall (fun n b => (M.law n b).real (F1234 M r n b)ᶜ) := by
  have h₁ := (uniformHigh_iff_bad M.law (F1 M r)
    (fun n b => (measurable_F1 M r n b).nullMeasurableSet)).mp h.estimationGamma
  have h₂ := (uniformHigh_iff_bad M.law (F2 M r)
    (fun n b => (measurable_F2 M r n b).nullMeasurableSet)).mp h.estimationWeight
  have h₃ := (uniformHigh_iff_bad M.law (F3 M r)
    (fun n b => (measurable_F3 M r n b).nullMeasurableSet)).mp h.noise
  have h₄ := (uniformHigh_iff_bad M.law (F4 M r) h.stabilityEvent).mp h.stability
  exact bad_inter M.law (bad_inter M.law (bad_inter M.law h₁ h₂) h₃) h₄

lemma F12345_bad_small (h : UniformAssumptions M r) :
    UniformSmall (fun n b => (M.law n b).real (F12345 M r n b)ᶜ) :=
  bad_inter M.law (F1234_bad_small M r h) ((uniformHigh_iff_bad M.law (F5 M r)
    (fun n b => (measurable_F5 M r n b).nullMeasurableSet)).mp h.hessianConvergence)

/-- Lemma A.1, equation (A.1). -/
lemma lemmaA1_score (h : UniformAssumptions M r) : UniformHigh M.law (scoreGood M r) := by
  apply (uniformHigh_iff_bad M.law (scoreGood M r)
    (fun n b => (measurable_scoreGood M r n b).nullMeasurableSet)).mpr
  refine (F1234_bad_small M r h).mono (fun n b => measureReal_mono (compl_subset_compl.mpr ?_))
  exact fun x hx => scoreGood_of_F1234 M r n b hx

def informationEnvelope : ℝ :=
  r.bound 4 n * (1 + l1 (trueWeight M n b)) +
    r.bound 1 n * (‖row (trueInformation M n b)‖ + r.bound 4 n)

/-- Equation (A.3) holds on F₅ ∩ F₂, hence also on F₁ ∩ ⋯ ∩ F₅. -/
lemma information_error_on_events {x : Ω n} (h₂ : x ∈ F2 M r n b) (h₅ : x ∈ F5 M r n b) :
    |estimatedPartial M n x - truePartial M n b| ≤ informationEnvelope M r n b :=
  information_error _ _ _ _ h₂ h₅ (trueInformation_comm M n b)

lemma informationEnvelope_small (h : UniformAssumptions M r) (hr : RateConditions M r) :
    UniformSmall (informationEnvelope M r) := by
  have hc : 0 ≤ (r.factor : ℝ) := NNReal.coe_nonneg _
  have h₂ : Tendsto (r.bound 1) atTop (𝓝 0) := by simpa [Rates.bound] using (h.rates_zero 1).const_mul (r.factor : ℝ)
  have h₅ : Tendsto (r.bound 4) atTop (𝓝 0) := by simpa [Rates.bound] using (h.rates_zero 4).const_mul (r.factor : ℝ)
  have h₂₅ : Tendsto (fun n => r.bound 1 n * r.bound 4 n) atTop (𝓝 0) := by
    simpa using h₂.mul h₅
  have hsum := (((uniformSmall_of_tendsto (B := fun n => SparseNull (k n) (s n)) h₅).add
    (hr.weightTimesHessian.const_mul hc)).add (hr.weightErrorTimesInformation.const_mul hc)).add
    (uniformSmall_of_tendsto h₂₅)
  apply hsum.mono
  intro n b
  unfold informationEnvelope Rates.bound
  ring_nf
  exact le_rfl

end Assumptions


section UniformProof

variable {k s : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (M : Model k s Ω) (r : Rates)

lemma normalized_score_error (h : UniformAssumptions M r) {n : ℕ}
    {b : SparseNull (k n) (s n)} {x : Ω n} (hn : 0 < n) (hx : x ∈ scoreGood M r n b) :
    |trueNormalized M n b x - oracleStatistic M n b x| ≤
      Real.sqrt n * r.scoreRate n / Real.sqrt h.lower := by
  have hlo : 0 < Real.sqrt h.lower := Real.sqrt_pos.mpr h.lower_pos
  have hpos : 0 ≤ Real.sqrt (truePartial M n b) := Real.sqrt_nonneg _
  have hmono := Real.sqrt_le_sqrt (h.partial_lower n b hn)
  have hx' : |estimatedScore M n x - oracleScore M n b x| ≤ r.scoreRate n := hx
  simp only [trueNormalized, oracleStatistic, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), abs_of_nonneg hpos]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (Real.sqrt_nonneg _)) hpos).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (r.scoreRate_nonneg n)) hlo hmono)

/-- Lemma A.1, equation (A.2). The shift is the scaled score error on the event (A.1). -/
lemma lemmaA1_normal (h : UniformAssumptions M r) (hr : RateConditions M r)
    (hInv : ∀ n b, 0 < n → IsUnit (nuisanceBlock (trueInformation M n b)).det) :
    UniformNormal M.law (trueNormalized M) := by
  have horacle : UniformNormal M.law (oracleStatistic M) := by
    have hh := (uniformNormal_iff M.law (cltStatistic M)).mpr h.clt
    have he : cltStatistic M = oracleStatistic M := by
      funext n b x
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [cltStatistic, oracleStatistic]
      · exact congrFun (cltStatistic_eq_oracle M n b (hInv n b hn)) x
    rwa [he] at hh
  have hGood := (uniformHigh_iff_bad M.law (scoreGood M r) (fun n b =>
    (measurable_scoreGood M r n b).nullMeasurableSet)).1 (lemmaA1_score M r h)
  have hq : Tendsto (fun n : ℕ => Real.sqrt n * r.scoreRate n / Real.sqrt h.lower) atTop (𝓝 0) := by
    convert (hr.score.const_mul ((r.factor : ℝ) ^ 2 / Real.sqrt h.lower)) using 1
    · funext n
      dsimp [Rates.scoreRate, Rates.bound]
      ring
    · simp
  apply uniformNormal_of_close M.law horacle
  intro q hqpos ε hε
  filter_upwards [hGood ε hε, (tendsto_order.mp hq).2 q hqpos, eventually_gt_atTop (0 : ℕ)]
    with n hg hq' hn b
  refine (measureReal_mono (s₂ := (scoreGood M r n b)ᶜ) ?_).trans_lt (hg b)
  intro x hx he
  exact (not_lt_of_ge ((normalized_score_error M r h hn he).trans hq'.le)) hx

def informationRatio (n : ℕ) (b : SparseNull (k n) (s n)) (x : Ω n) : ℝ :=
  Real.sqrt (truePartial M n b) / Real.sqrt (estimatedPartial M n x)

lemma scoreStatistic_eq_mul (h : UniformAssumptions M r)
    (n : ℕ) (b : SparseNull (k n) (s n)) (x : Ω n) (hn : 0 < n) :
    scoreStatistic M n x = trueNormalized M n b x * informationRatio M n b x := by
  have hp : Real.sqrt (truePartial M n b) ≠ 0 :=
    (Real.sqrt_pos.mpr (h.lower_pos.trans_le (h.partial_lower n b hn))).ne'
  unfold scoreStatistic trueNormalized informationRatio
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]

/-- The second term of (A.4) is bounded by the exceptional-event probability. -/
lemma informationRatio_small (h : UniformAssumptions M r) (hr : RateConditions M r)
    (δ : ℝ) (hδ : 0 < δ) :
    UniformSmall (fun n b => (M.law n b).real {x | δ ^ 2 < |1 - informationRatio M n b x|}) := by
  have hb := F12345_bad_small M r h
  let q := min (h.lower / 2) ((h.lower / 2) * δ ^ 2)
  have hLower := h.lower_pos
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  intro ε hε
  filter_upwards [hb ε hε, informationEnvelope_small M r h hr q hq, eventually_gt_atTop (0 : ℕ)]
    with n hbad hen hn b
  refine (measureReal_mono (s₂ := (F12345 M r n b)ᶜ) ?_).trans_lt (hbad b)
  intro x hx hg
  have hbnd := (information_error_on_events M r n b hg.1.1.1.2 hg.2).trans_lt (hen b)
  have hi := h.partial_lower n b hn
  have hhat : h.lower / 2 ≤ estimatedPartial M n x := by
    have hh := ((abs_lt.mp hbnd).1).le
    have hq' : q ≤ h.lower / 2 := min_le_left _ _
    linarith
  have hrat := inverse_sqrt_ratio_bound hLower hi hhat
  have hc : 0 < h.lower / 2 := by positivity
  have hdiv : |estimatedPartial M n x - truePartial M n b| / (h.lower / 2) ≤ δ ^ 2 := by
    apply (div_le_iff₀ hc).mpr
    exact hbnd.le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  exact (not_lt_of_ge (hrat.trans hdiv)) hx

/-- The (A.4) perturbation probability tends to zero uniformly. -/
lemma studentized_close (h : UniformAssumptions M r) (hr : RateConditions M r)
    (hU : UniformNormal M.law (trueNormalized M)) (q : ℝ) (hq : 0 < q) :
    UniformSmall (fun n b => (M.law n b).real {x | q < |scoreStatistic M n x - trueNormalized M n b x|}) := by
  intro ε hε
  obtain ⟨L, hL, htail⟩ := normal_tails_vanish (ε / 8) (by positivity)
  let δ := min q (L + 1)⁻¹
  have hLpos : 0 < L + 1 := by linarith
  have hδ : 0 < δ := lt_min hq (inv_pos.mpr hLpos)
  have hδq : δ ≤ q := min_le_left _ _
  have hLδ : L ≤ δ⁻¹ := by
    have hle : L + 1 ≤ δ⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hδ (show δ ≤ (L + 1)⁻¹ from min_le_right _ _)
    linarith
  obtain ⟨hleft, hright⟩ := htail δ⁻¹ hLδ
  filter_upwards [hU (ε / 8) (by positivity),
    informationRatio_small M r h hr δ hδ (ε / 2) (by positivity), eventually_gt_atTop (0 : ℕ)]
    with n hUn hRn hn b
  let U := trueNormalized M n b
  let R := informationRatio M n b
  have hsplit := studentized_tail_split (M.law n b) U R hδ
  have hlarge := normal_tail_bound (M.law n b) (measurable_trueNormalized M n b)
    (fun t => (hUn b t).le) δ⁻¹
  have hincl : {x | q < |scoreStatistic M n x - U x|} ⊆ {x | δ < |U x * R x - U x|} := by
    intro x hx
    change δ < |U x * R x - U x|
    rw [← scoreStatistic_eq_mul M r h n b x hn]
    exact hδq.trans_lt hx
  have hprob := (measureReal_mono (μ := M.law n b) hincl).trans hsplit
  have hRn' := hRn b
  change (M.law n b).real {x | δ ^ 2 < |1 - R x|} < ε / 2 at hRn'
  linarith

/-- The uniform studentized score limit for the sample likelihood and its law. -/
theorem theorem314_of_model (h : UniformAssumptions M r) (hr : RateConditions M r)
    (hInv : ∀ n b, 0 < n → IsUnit (nuisanceBlock (trueInformation M n b)).det) :
    Tendsto (fun n => ⨆ b : SparseNull (k n) (s n), ⨆ t : ℝ,
      |distribution (M.law n b) (scoreStatistic M n) t - Φ t|) atTop (𝓝 0) := by
  have hU := lemmaA1_normal M r h hr hInv
  exact (uniformNormal_iff M.law (fun n _ => scoreStatistic M n)).mp
    (uniformNormal_of_close M.law hU (studentized_close M r h hr hU))

end UniformProof


section PaperExperiment

variable {k : ℕ → ℕ} {Observation : Type*} [MeasurableSpace Observation]

/-- Section 2.1. At each sample size the observations have a common density
with respect to a reference measure. -/
structure IIDLikelihood (k : ℕ → ℕ) (Observation : Type*) [MeasurableSpace Observation] where
  reference : Measure Observation
  density : ∀ n, Parameter (k n) → Observation → ℝ≥0∞
  densityMeasurable : ∀ n,
    Measurable (fun p : Observation × Parameter (k n) => density n p.2 p.1)
  densityIntegral : ∀ n β, ∫⁻ x, density n β x ∂reference = 1

def IIDLikelihood.singleLaw (D : IIDLikelihood k Observation) (n : ℕ)
    (β : Parameter (k n)) : Measure Observation :=
  D.reference.withDensity (D.density n β)

instance IIDLikelihood.singleLaw_probability (D : IIDLikelihood k Observation) (n : ℕ)
    (β : Parameter (k n)) : IsProbabilityMeasure (D.singleLaw n β) := by
  constructor
  unfold IIDLikelihood.singleLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact D.densityIntegral n β

def IIDLikelihood.sampleLaw (D : IIDLikelihood k Observation) (n : ℕ)
    (β : Parameter (k n)) : Measure (Fin n → Observation) :=
  Measure.pi (fun _ : Fin n => D.singleLaw n β)

instance IIDLikelihood.sampleLaw_probability (D : IIDLikelihood k Observation) (n : ℕ)
    (β : Parameter (k n)) : IsProbabilityMeasure (D.sampleLaw n β) := by
  unfold IIDLikelihood.sampleLaw
  infer_instance

/-- The sample average of the negative log-likelihood contributions in (2.1). -/
def IIDLikelihood.loss (D : IIDLikelihood k Observation) (n : ℕ) (x : Fin n → Observation)
    (β : Parameter (k n)) : ℝ :=
  (∑ i, -Real.log (D.density n β (x i)).toReal) / n

lemma IIDLikelihood.measurable_loss (D : IIDLikelihood k Observation) (n : ℕ) :
    Measurable (fun p : (Fin n → Observation) × Parameter (k n) => D.loss n p.1 p.2) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have hcoord : Measurable (fun p : (Fin n → Observation) × Parameter (k n) => (p.1 i, p.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact ((D.densityMeasurable n).comp hcoord).ennreal_toReal.log.neg

/-- The sample likelihood of Section 2.1 and the estimators to which the uniform
bounds in Section 3.2 apply. -/
structure PaperExperiment (k : ℕ → ℕ) (Observation : Type*) [MeasurableSpace Observation]
    extends IIDLikelihood k Observation where
  differentiableLoss : ∀ n x, Differentiable ℝ (toIIDLikelihood.loss n x)
  differentiableGradient : ∀ n x, Differentiable ℝ (fderiv ℝ (toIIDLikelihood.loss n x))
  betaHat : ∀ n, (Fin n → Observation) → Parameter (k n)
  betaHatMeasurable : ∀ n, Measurable (betaHat n)
  weightHat : ∀ n, (Fin n → Observation) → Nuisance (k n)
  weightHatMeasurable : ∀ n, Measurable (weightHat n)

def PaperExperiment.model (D : PaperExperiment k Observation) (s : ℕ → ℕ) :
    Model k s (fun n => Fin n → Observation) where
  law n b := D.toIIDLikelihood.sampleLaw n (nullParameter b.val)
  isProbability _ _ := inferInstance
  loss := D.toIIDLikelihood.loss
  lossMeasurable := D.toIIDLikelihood.measurable_loss
  differentiableLoss := D.differentiableLoss
  differentiableGradient := D.differentiableGradient
  betaHat := D.betaHat
  betaHatMeasurable := D.betaHatMeasurable
  weightHat := D.weightHat
  weightHatMeasurable := D.weightHatMeasurable

/-- The sparsity bound s* in Section 3.2, with s* ≪ n. -/
structure SparsityBound where
  size : ℕ → ℕ
  sublinear : Tendsto (fun n : ℕ => (size n : ℝ) / n) atTop (𝓝 0)

/-- Ning and Liu, Theorem 3.14, equation (3.8), for the i.i.d. likelihood (2.1). -/
theorem theorem314 (D : PaperExperiment k Observation) (s : SparsityBound) (r : Rates)
    (h : UniformAssumptions (D.model s.size) r) (hr : RateConditions (D.model s.size) r)
    (hInv : ∀ n b, 0 < n → IsUnit (nuisanceBlock (trueInformation (D.model s.size) n b)).det) :
    Tendsto (fun n => ⨆ b : SparseNull (k n) (s.size n), ⨆ t : ℝ,
      |distribution ((D.model s.size).law n b) (scoreStatistic (D.model s.size) n) t - Φ t|)
      atTop (𝓝 0) :=
  theorem314_of_model (D.model s.size) r h hr hInv

end PaperExperiment

end NingLiu

#print axioms NingLiu.theorem314
