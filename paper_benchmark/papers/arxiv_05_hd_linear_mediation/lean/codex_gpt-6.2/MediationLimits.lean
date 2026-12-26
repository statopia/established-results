import MediationMatrix
import MediationProb

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

def f1 (κ c : ℝ) : ℝ :=
  (-(1-c+κ) + Real.sqrt ((1-c+κ)^2 + 4*c*κ)) / (2*c*κ)

def f2 (κ c : ℝ) : ℝ := f1 κ c + κ * deriv (fun k => f1 k c) κ

def g1 (z c : ℝ) : ℝ := c * f1 (-z) c

def g2 (z c : ℝ) : ℝ := -z⁻¹ * (f1 (-z) c)⁻¹ - 1

def dKernel (z c : ℝ) : ℝ :=
  (z^2)⁻¹ * (g1 z c / deriv (fun s => g1 s c) z + z) *
    (g2 z c / deriv (fun s => g2 s c) z + z)

def h1 (z c : ℝ) : ℝ :=
  c / (z^4 * (1-dKernel z c)) *
    (g2 z c / deriv (fun s => g1 s c) z +
      z * deriv (fun s => g2 s c) z / deriv (fun s => g1 s c) z)

lemma f1_pos {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) : 0 < f1 κ c := by
  unfold f1
  apply div_pos _ (by positivity)
  have hd : 0 ≤ (1-c+κ)^2 + 4*c*κ := by positivity
  have hs := Real.sq_sqrt hd
  have hsq := Real.sqrt_nonneg ((1-c+κ)^2 + 4*c*κ)
  have hp : 0 < 4*c*κ := by positivity
  nlinarith

lemma f1_mul_lt_one {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) : κ * f1 κ c < 1 := by
  have hd : 0 ≤ (1-c+κ)^2 + 4*c*κ := by positivity
  have hs := Real.sq_sqrt hd
  have hs' := Real.sqrt_nonneg ((1-c+κ)^2 + 4*c*κ)
  have hab : Real.sqrt ((1-c+κ)^2 + 4*c*κ) < 1+c+κ := by
    by_contra! h
    have he := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ Real.sqrt ((1-c+κ)^2+4*c*κ) + (1+c+κ))
    nlinarith
  unfold f1
  rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2*c*κ)]
  nlinarith [mul_pos hk (sub_pos.mpr hab)]

lemma f1_differentiable {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    DifferentiableAt ℝ (fun k => f1 k c) κ := by
  unfold f1
  have hrad : (1-c+κ)^2 + 4*c*κ ≠ 0 := by positivity
  have hden : 2*c*κ ≠ 0 := by positivity
  apply DifferentiableAt.div
  · apply DifferentiableAt.add
    · fun_prop
    · exact DifferentiableAt.sqrt (by fun_prop) hrad
  · fun_prop
  · exact hden

def biasLimit (κ c : ℝ) : ℝ := (1-κ*f1 κ c)⁻¹

def aspect {r p : ℕ → ℕ} (n : ℕ) : ℝ := (p n : ℝ) / (r n : ℝ)

def wishartMeasure (r p : ℕ → ℕ) (n : ℕ) := stdMatrix (r n) (p n)

/-- External result: Theorem 2.4 of [21], stated in A.1 of the paper.
    Its Gaussian, real-negative-resolvent specialization, with the trace test I
    and a bounded deterministic vector sequence. -/
axiom marchenkoPastur_resolvent (r p : ℕ → ℕ) (c κ : ℝ)
    (hr : Tendsto r atTop atTop) (hp : ∀ n, 0 < p n)
    (hc : 0 < c) (hk : 0 < κ)
    (ha : Tendsto (fun n => (p n : ℝ)/(r n : ℝ)) atTop (𝓝 c)) :
    PConv (wishartMeasure r p)
      (fun n E => (resolvent (sampleGram E) κ).trace / (p n : ℝ)) (f1 κ c) ∧
    ∀ (x : ∀ n, Vec (p n)), (∃ C : ℝ, ∀ n, sqnorm (x n) ≤ C) →
      PConv (wishartMeasure r p)
        (fun n E => bil (x n) (resolvent (sampleGram E) κ) (x n) -
          f1 κ c * sqnorm (x n)) 0

def bilLinear {p : ℕ} (x : Vec p) : Mat p p →ₗ[ℝ] ℝ where
  toFun A := bil x A x
  map_add' A B := bil_add x x A B
  map_smul' a A := by simp [bil_smul]

def normTraceLinear (p : ℕ) : Mat p p →ₗ[ℝ] ℝ :=
  (p : ℝ)⁻¹ • Matrix.traceLinearMap (n := Fin p) (R := ℝ) ℝ

lemma traceLinear_positive {p : ℕ} (A : Mat p p) (hA : A.PosSemidef) :
    0 ≤ normTraceLinear p A := by
  change 0 ≤ (p : ℝ)⁻¹ * A.trace
  exact mul_nonneg (by positivity) hA.trace_nonneg

lemma bounded_of_tendsto {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, x n ≤ C := by
  obtain ⟨C,hC⟩ := h.bddAbove_range
  exact ⟨C, fun n => hC ⟨n,rfl⟩⟩

lemma quadratic_resolvent_limit (r p : ℕ → ℕ) (c κ : ℝ)
    (hr : Tendsto r atTop atTop) (hp : ∀ n, 0 < p n)
    (hc : 0 < c) (hk : 0 < κ)
    (ha : Tendsto (fun n => (p n : ℝ)/(r n : ℝ)) atTop (𝓝 c))
    (x : ∀ n, Vec (p n)) {b : ℝ}
    (hb : Tendsto (fun n => sqnorm (x n)) atTop (𝓝 b)) :
    PConv (wishartMeasure r p)
      (fun n E => bil (x n) (resolvent (sampleGram E) κ) (x n)) (f1 κ c * b) := by
  have h := (marchenkoPastur_resolvent r p c κ hr hp hc hk ha).2 x (bounded_of_tendsto hb)
  have hd := pconv_deterministic (wishartMeasure r p) (hb.const_mul (f1 κ c))
  convert pconv_add h hd using 1
  · funext n E
    ring
  · ring

lemma square_sandwich {p : ℕ} (T : Mat p p →ₗ[ℝ] ℝ) (hT : ∀ A, A.PosSemidef → 0 ≤ T A)
    {S : Mat p p} (hS : S.PosSemidef) {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hdκ : δ < κ) :
    (T (resolvent S κ) - T (resolvent S (κ+δ))) / δ ≤
      T (resolvent S κ * resolvent S κ) ∧
    T (resolvent S κ * resolvent S κ) ≤
      (T (resolvent S (κ-δ)) - T (resolvent S κ)) / δ := by
  have h1 := (resolvent_square_bounds hS hk (by linarith : 0 < κ+δ) (by linarith : κ ≤ κ+δ)).1
  have h2 := (resolvent_square_bounds hS (by linarith : 0 < κ-δ) hk (by linarith : κ-δ ≤ κ)).2
  have hl := hT _ h1
  have hu := hT _ h2
  rw [map_sub] at hl hu
  have heq1 := congrArg T (resolvent_difference hS hk (by linarith : 0 < κ+δ))
  have heq2 := congrArg T (resolvent_difference hS (by linarith : 0 < κ-δ) hk)
  simp only [map_sub, map_smul, smul_eq_mul] at heq1 heq2
  constructor
  · apply (div_le_iff₀ hd).mpr
    linarith [mul_nonneg (sub_nonneg.mpr (sub_nonneg.mp hl)) hd.le]
  · apply (le_div_iff₀ hd).mpr
    linarith [mul_nonneg (sub_nonneg.mpr (sub_nonneg.mp hu)) hd.le]

/-- Specialized functional-calculus step in D.5. The squared resolvent is squeezed
    by its backward and forward difference quotients. -/
lemma resolvent_square_limit (r p : ℕ → ℕ) {κ c b : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (T : ∀ n, Mat (p n) (p n) →ₗ[ℝ] ℝ)
    (hT : ∀ n A, A.PosSemidef → 0 ≤ T n A)
    (h : ∀ k > 0, PConv (wishartMeasure r p)
      (fun n E => T n (resolvent (sampleGram E) k)) (f1 k c * b)) :
    PConv (wishartMeasure r p)
      (fun n E => T n (resolvent (sampleGram E) κ * resolvent (sampleGram E) κ))
      (-(deriv (fun k => f1 k c) κ) * b) := by
  apply pconv_squeeze_approx
  intro ε hε
  let F := fun k => f1 k c * b
  have hder : HasDerivAt F (deriv (fun k => f1 k c) κ * b) κ :=
    (f1_differentiable hk hc).hasDerivAt.mul_const b
  have hs := hder.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hs
  obtain ⟨η,hη,hh⟩ := hs (ε/2) (by positivity)
  let δ := min (κ/2) (η/2)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hdκ : δ < κ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdη : δ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hf := hh (show δ ∈ ({0}ᶜ : Set ℝ) by simpa using hd.ne') (by simpa [Real.dist_eq, abs_of_pos hd] using hdη)
  have hb := hh (show -δ ∈ ({0}ᶜ : Set ℝ) by simp [hd.ne']) (by simpa [Real.dist_eq, abs_of_pos hd] using hdη)
  have hκp : 0 < κ+δ := by linarith
  have hκm : 0 < κ-δ := by linarith
  refine ⟨fun n E => (T n (resolvent (sampleGram E) κ) - T n (resolvent (sampleGram E) (κ+δ))) / δ,
    fun n E => (T n (resolvent (sampleGram E) (κ-δ)) - T n (resolvent (sampleGram E) κ)) / δ,
    (F κ - F (κ+δ))/δ, (F (κ-δ)-F κ)/δ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.dist_eq, smul_eq_mul] at hf
    convert hf using 1
    rw [← abs_neg]
    congr 1
    field_simp
    ring
  · rw [Real.dist_eq, smul_eq_mul] at hb
    convert hb using 1
    rw [← abs_neg]
    congr 1
    field_simp
    ring
  · have hc' := pconv_mul (pconv_sub (h κ hk) (h (κ+δ) hκp))
      (pconv_const (wishartMeasure r p) (a := δ⁻¹))
    simpa [F, div_eq_mul_inv] using hc'
  · have hc' := pconv_mul (pconv_sub (h (κ-δ) hκm) (h κ hk))
      (pconv_const (wishartMeasure r p) (a := δ⁻¹))
    simpa [F, div_eq_mul_inv] using hc'
  · intro n E
    exact square_sandwich (T n) (hT n) (sampleGram_psd E) hk hd hdκ

lemma ridgeVar_limit (r p : ℕ → ℕ) {κ c b : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (T : ∀ n, Mat (p n) (p n) →ₗ[ℝ] ℝ)
    (hT : ∀ n A, A.PosSemidef → 0 ≤ T n A)
    (h : ∀ k > 0, PConv (wishartMeasure r p)
      (fun n E => T n (resolvent (sampleGram E) k)) (f1 k c * b)) :
    PConv (wishartMeasure r p) (fun n E => T n (ridgeVar (sampleGram E) κ)) (f2 κ c * b) := by
  have hs := resolvent_square_limit r p hk hc T hT h
  have hh := pconv_sub (h κ hk) (pconv_mul (pconv_const (wishartMeasure r p) (a := κ)) hs)
  convert hh using 1
  · funext n E
    rw [ridgeVar_eq (sampleGram_psd E) hk, map_sub, map_smul, smul_eq_mul]
  · unfold f2
    ring

end Mediation
