import Mathlib

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

namespace HKCramerRao

/-- Euclidean parameter or sample vectors. -/
abbrev Vec (m : ℕ) := Fin m → ℝ

/-- Coordinatewise sum of products. -/
def dot {m : ℕ} (u v : Vec m) : ℝ := ∑ i, u i * v i

/-- Squared Euclidean norm written without square roots. -/
def sqNorm {m : ℕ} (u : Vec m) : ℝ := ∑ i, (u i) ^ 2

lemma sqNorm_nonneg {m : ℕ} (u : Vec m) : 0 ≤ sqNorm u := by
  unfold sqNorm
  positivity

lemma sqNorm_add_smul {m : ℕ} (u v : Vec m) (t : ℝ) :
    sqNorm (u + t • v) = sqNorm u + 2 * t * dot u v + t ^ 2 * sqNorm v := by
  unfold sqNorm dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i, (u i + t * v i) ^ 2)
        = ∑ i, (u i ^ 2 + (2 * t) * (u i * v i) + t ^ 2 * v i ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = (∑ i, u i ^ 2 + ∑ i, (2 * t) * (u i * v i)) + ∑ i, t ^ 2 * v i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i, u i ^ 2 + (2 * t) * ∑ i, u i * v i) + t ^ 2 * ∑ i, v i ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]

lemma dot_comm {m : ℕ} (u v : Vec m) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

lemma cauchy_schwarz_vec {m : ℕ} (u v : Vec m) :
    (dot u v) ^ 2 ≤ sqNorm u * sqNorm v := by
  simpa [dot, sqNorm] using cauchy_schwarz_finset (Finset.univ : Finset (Fin m)) u v

lemma integral_sq_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    0 ≤ ∫ x, f x ^ 2 ∂μ :=
  integral_nonneg (fun x => sq_nonneg (f x))

/-- Cauchy--Schwarz for real integrals of square-integrable functions. -/
lemma integral_mul_sq_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x * g x ∂μ
  let B : ℝ := ∫ x, f x ^ 2 ∂μ
  let C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hf2 : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := by
    change Integrable (f * g) μ
    exact hf.integrable_mul hg
  have hB : 0 ≤ B := integral_sq_nonneg hf2
  have hC : 0 ≤ C := integral_sq_nonneg hg2
  have hquad : ∀ t : ℝ, 0 ≤ B + 2 * t * A + t ^ 2 * C := by
    intro t
    have h1 : Integrable (fun x => f x ^ 2) μ := hf2
    have h2 : Integrable (fun x => (2 * t) * (f x * g x)) μ :=
      hfg.const_mul (2 * t)
    have h3 : Integrable (fun x => (t ^ 2) * (g x ^ 2)) μ :=
      hg2.const_mul (t ^ 2)
    have hsum : Integrable
        (fun x => f x ^ 2 + (2 * t) * (f x * g x) + (t ^ 2) * (g x ^ 2)) μ :=
      (h1.add h2).add h3
    have hnonneg : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ := by
      have h0 : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_const 0
      have hfun : Integrable (fun x => (f x + t * g x) ^ 2) μ := by
        refine hsum.congr ?_
        filter_upwards with x
        ring
      have hle : (fun _ : Ω => (0 : ℝ)) ≤ fun x => (f x + t * g x) ^ 2 := by
        intro x
        exact sq_nonneg _
      simpa using integral_mono h0 hfun hle
    have heq : ∫ x, (f x + t * g x) ^ 2 ∂μ = B + 2 * t * A + t ^ 2 * C := by
      calc
        ∫ x, (f x + t * g x) ^ 2 ∂μ
            = ∫ x, (f x ^ 2 + (2 * t) * (f x * g x) + (t ^ 2) * (g x ^ 2)) ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards with x
                ring
        _ = ∫ x, (f x ^ 2 + (2 * t) * (f x * g x)) ∂μ +
              ∫ x, (t ^ 2) * (g x ^ 2) ∂μ := by
                exact integral_add (h1.add h2) h3
        _ = (∫ x, f x ^ 2 ∂μ + ∫ x, (2 * t) * (f x * g x) ∂μ) +
              ∫ x, (t ^ 2) * (g x ^ 2) ∂μ := by
                rw [integral_add h1 h2]
        _ = B + 2 * t * A + t ^ 2 * C := by
                simp only [B, A, C, integral_const_mul]
    rw [← heq]
    exact hnonneg
  by_cases hC0 : C = 0
  · have hgzero_int : ∫ x, g x ^ 2 ∂μ = 0 := hC0
    have hg_ae : (fun x => g x ^ 2) =ᶠ[ae μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x => sq_nonneg (g x))) hg2).mp
        hgzero_int
    have hfg_ae : (fun x => f x * g x) =ᶠ[ae μ] 0 := by
      filter_upwards [hg_ae] with x hx
      have : g x = 0 := by
        have := sq_eq_zero_iff.mp hx
        exact this
      simp [this]
    have hA0 : A = 0 := by
      apply integral_eq_zero_of_ae
      exact hfg_ae
    simp [A, B, C, hA0, hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let t : ℝ := -A / C
    have ht := hquad t
    have hmul : 0 ≤ C * (B + 2 * t * A + t ^ 2 * C) := mul_nonneg hCpos.le ht
    have hcalc : C * (B + 2 * t * A + t ^ 2 * C) = C * B - A ^ 2 := by
      simp only [t]
      field_simp [ne_of_gt hCpos]
      ring
    have : A ^ 2 ≤ B * C := by
      rw [hcalc] at hmul
      nlinarith [hmul, mul_comm B C]
    simpa [A, B, C, mul_comm] using this

/-- Finite sums of locally Lipschitz real-valued functions are locally Lipschitz. -/
lemma LocallyLipschitz.finset_sum {α : Type*} [PseudoEMetricSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LocallyLipschitz.const (0 : ℝ) : LocallyLipschitz (fun _ : α => (0 : ℝ)))
  | insert a s ha ih =>
      have ha' : LocallyLipschitz (f a) := hf a (Finset.mem_insert_self a s)
      have hs' : LocallyLipschitz (fun x => ∑ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h := ha'.add hs'
      simpa [Finset.sum_insert ha] using h

/-- Continuity on an open set of a matrix quadratic form. -/
lemma continuousOn_quadForm {p : ℕ} {Θ : Set (Vec p)}
    {f : Vec p → Matrix (Fin p) (Fin p) ℝ} (hf : ContinuousOn f Θ) (a : Vec p) :
    ContinuousOn (fun θ => a ⬝ᵥ (f θ *ᵥ a)) Θ := by
  have hf' : Continuous (Θ.restrict f) := hf.restrict
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_const.dotProduct (hf'.matrix_mulVec continuous_const)

/-- Every point of an open set has a short line segment in a given direction inside
the set, starting from that point. -/
lemma exists_pos_path_in_open {p : ℕ} {Θ : Set (Vec p)} (hΘ : IsOpen Θ)
    {θ : Vec p} (hθ : θ ∈ Θ) (b : Vec p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, θ + t • b ∈ Θ := by
  have hcont : Continuous (fun t : ℝ => θ + t • b) := by fun_prop
  have hnhds : (fun t : ℝ => θ + t • b) ⁻¹' Θ ∈ 𝓝 (0 : ℝ) := by
    have ht : Tendsto (fun t : ℝ => θ + t • b) (𝓝 (0 : ℝ)) (𝓝 (θ + (0 : ℝ) • b)) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hmem : Θ ∈ 𝓝 (θ + (0 : ℝ) • b) := by
      simpa using hΘ.mem_nhds hθ
    exact ht hmem
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδpos, hδsub⟩ := hnhds
  refine ⟨δ / 2, by linarith, ?_⟩
  intro t ht
  apply hδsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2]

/-- A linear combination of two matrix quadratic forms. -/
lemma dotProduct_linComb_mulVec {p : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ)
    (c₁ c₂ : ℝ) (a : Vec p) :
    a ⬝ᵥ ((c₁ • M₁ + c₂ • M₂) *ᵥ a) =
      c₁ * (a ⬝ᵥ (M₁ *ᵥ a)) + c₂ * (a ⬝ᵥ (M₂ *ᵥ a)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp [smul_eq_mul]

/-- Weighted Cauchy--Schwarz in the form used in the paper. -/
lemma weighted_cauchy_algebra {lam a c A B C D : ℝ}
    (hlam0 : 0 ≤ lam) (hmu0 : 0 ≤ 1 - lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : a ^ 2 ≤ A * B) (hc : c ^ 2 ≤ C * D) :
    (lam * a + (1 - lam) * c) ^ 2 ≤
      (lam * A + (1 - lam) * C) * (lam * B + (1 - lam) * D) := by
  by_cases hab : 0 ≤ a * c
  · have hprod : a ^ 2 * c ^ 2 ≤ (A * B) * (C * D) := by
      exact mul_le_mul ha hc (sq_nonneg c) (mul_nonneg hA hB)
    have hsquare : (4 : ℝ) * (a ^ 2 * c ^ 2) ≤ (A * D + C * B) ^ 2 := by
      have hdiff : 0 ≤ (A * D - C * B) ^ 2 := sq_nonneg _
      have hexp : (A * D + C * B) ^ 2 - (A * D - C * B) ^ 2 = 4 * (A * B) * (C * D) := by
        ring
      have h1 : 4 * (A * B * (C * D)) ≤ (A * D + C * B) ^ 2 := by
        nlinarith
      have h2 : 4 * (a ^ 2 * c ^ 2) ≤ 4 * (A * B * (C * D)) := by
        nlinarith
      nlinarith
    have hsum_nonneg : 0 ≤ A * D + C * B := by positivity
    have h2ac : 2 * a * c ≤ A * D + C * B := by
      have hab2 : 0 ≤ 2 * a * c := by nlinarith
      have hsq : (2 * a * c) ^ 2 ≤ (A * D + C * B) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ (A * D + C * B) - 2 * a * c := by
        have hfac : (A * D + C * B) ^ 2 - (2 * a * c) ^ 2 =
            (A * D + C * B - 2 * a * c) * (A * D + C * B + 2 * a * c) := by ring
        have hprodnonneg : 0 ≤ (A * D + C * B - 2 * a * c) *
            (A * D + C * B + 2 * a * c) := by nlinarith
        have hsecond : 0 ≤ A * D + C * B + 2 * a * c := by positivity
        by_cases hsecond0 : A * D + C * B + 2 * a * c = 0
        · have hzero : 2 * a * c = 0 := by nlinarith
          nlinarith
        · have hsecondpos : 0 < A * D + C * B + 2 * a * c :=
            lt_of_le_of_ne hsecond (Ne.symm hsecond0)
          have hprod' : 0 ≤ (A * D + C * B + 2 * a * c) *
              (A * D + C * B - 2 * a * c) := by
            rwa [mul_comm] at hprodnonneg
          exact nonneg_of_mul_nonneg_right hprod' hsecondpos
      nlinarith
    have hAB : (lam * a) ^ 2 ≤ (lam ^ 2) * (A * B) := by
      have := mul_le_mul_of_nonneg_left ha (sq_nonneg lam)
      nlinarith
    have hCD : ((1 - lam) * c) ^ 2 ≤ ((1 - lam) ^ 2) * (C * D) := by
      have := mul_le_mul_of_nonneg_left hc (sq_nonneg (1 - lam))
      nlinarith
    have hcross : 2 * (lam * a) * ((1 - lam) * c) ≤
        lam * (1 - lam) * (A * D + C * B) := by
      have hlam_prod : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0 hmu0
      have := mul_le_mul_of_nonneg_left h2ac hlam_prod
      nlinarith
    nlinarith
  · have hac : a * c < 0 := lt_of_not_ge hab
    have hlam_prod : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0 hmu0
    have hsum_nonneg : 0 ≤ A * D + C * B := by positivity
    have hcross : 2 * (lam * a) * ((1 - lam) * c) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hlam_prod hac.le
      nlinarith
    have hAB : (lam * a) ^ 2 ≤ (lam ^ 2) * (A * B) := by
      have := mul_le_mul_of_nonneg_left ha (sq_nonneg lam)
      nlinarith
    have hCD : ((1 - lam) * c) ^ 2 ≤ ((1 - lam) ^ 2) * (C * D) := by
      have := mul_le_mul_of_nonneg_left hc (sq_nonneg (1 - lam))
      nlinarith
    have hnoncross : 2 * (lam * a) * ((1 - lam) * c) = 2 * lam * (1 - lam) * (a * c) := by ring
    nlinarith [mul_nonneg hlam_prod hsum_nonneg]

lemma hermitian_transpose_eq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) : Mᵀ = M := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq

lemma dotProduct_mulVec_symm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (u v : Vec p) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have htranspose : Mᵀ = M := hermitian_transpose_eq hM
  calc
    u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (M *ᵥ u) ⬝ᵥ v := by rw [htranspose]
    _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _

lemma quad_add {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (v c : Vec p) (t : ℝ) :
    (v + t • c) ⬝ᵥ (M *ᵥ (v + t • c)) =
      v ⬝ᵥ (M *ᵥ v) + 2 * t * (v ⬝ᵥ (M *ᵥ c)) + t ^ 2 * (c ⬝ᵥ (M *ᵥ c)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsymm : c ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ c) := by
    exact dotProduct_mulVec_symm hM c v
  rw [hsymm]
  ring

/-- For a real positive semidefinite matrix, a zero value of the quadratic form forces
the matrix-vector product to vanish. -/
lemma psd_mulVec_eq_zero_of_dot_eq_zero {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) {v : Vec p} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  have hquad : ∀ x : Vec p, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
    intro x
    simpa using hM.dotProduct_mulVec_nonneg x
  have hcross_zero : ∀ c : Vec p, c ⬝ᵥ (M *ᵥ v) = 0 := by
    intro c
    by_contra hne
    let u : ℝ := c ⬝ᵥ (M *ᵥ v)
    let w : ℝ := c ⬝ᵥ (M *ᵥ c)
    have hw : 0 ≤ w := hquad c
    let t : ℝ := -u / (2 * (w + 1))
    have hden : 0 < w + 1 := by linarith
    have hnonneg := hquad (v + t • c)
    rw [quad_add hM.isHermitian] at hnonneg
    have hsymm : v ⬝ᵥ (M *ᵥ c) = u := by
      simpa [u] using (dotProduct_mulVec_symm hM.isHermitian v c)
    rw [hv, hsymm] at hnonneg
    have hneg : 2 * t * u + t ^ 2 * w < 0 := by
      simp only [t]
      have hwpos : 0 < w + 1 := by linarith
      have hformula : 2 * (-u / (2 * (w + 1))) * u +
          (-u / (2 * (w + 1))) ^ 2 * w =
          -((u ^ 2) * (3 * w + 4) / (4 * (w + 1) ^ 2)) := by
        field_simp [ne_of_gt hwpos]
        ring
      rw [hformula]
      have hu2 : 0 < u ^ 2 := by
        exact sq_pos_of_ne_zero (by simpa [u] using hne)
      have hnum : 0 < u ^ 2 * (3 * w + 4) := mul_pos hu2 (by linarith)
      have hden2 : 0 < 4 * (w + 1) ^ 2 := by positivity
      have : 0 < (u ^ 2 * (3 * w + 4)) / (4 * (w + 1) ^ 2) := div_pos hnum hden2
      nlinarith
    linarith
  ext a
  let c : Vec p := Pi.single a 1
  have h := hcross_zero c
  simpa [c, dot, Pi.single_apply, Matrix.mulVec] using h

lemma psd_inv_dot_pos {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (hdet : IsUnit M.det) {a : Vec p} (ha : a ≠ 0) :
    0 < a ⬝ᵥ (M⁻¹ *ᵥ a) := by
  have hMinv : M⁻¹.PosSemidef := Matrix.PosSemidef.inv hM
  have hq_nonneg : 0 ≤ a ⬝ᵥ (M⁻¹ *ᵥ a) := by
    simpa using hMinv.dotProduct_mulVec_nonneg a
  have hq_ne : a ⬝ᵥ (M⁻¹ *ᵥ a) ≠ 0 := by
    intro hq
    have hzero : M⁻¹ *ᵥ a = 0 := psd_mulVec_eq_zero_of_dot_eq_zero hMinv hq
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
    have hazero : a = 0 := by
      calc
        a = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ a := (Matrix.one_mulVec a).symm
        _ = (M * M⁻¹) *ᵥ a := by rw [hmul]
        _ = M *ᵥ (M⁻¹ *ᵥ a) := (Matrix.mulVec_mulVec a M M⁻¹).symm
        _ = M *ᵥ 0 := by rw [hzero]
        _ = 0 := Matrix.mulVec_zero M
    exact ha hazero
  exact lt_of_le_of_ne hq_nonneg (Ne.symm hq_ne)

lemma inv_quad_form_eq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (hdet : IsUnit M.det) (a : Vec p) :
    a ⬝ᵥ (M⁻¹ *ᵥ a) = (M⁻¹ *ᵥ a) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ a)) := by
  have hsymm : a ⬝ᵥ (M⁻¹ *ᵥ a) = (M⁻¹ *ᵥ a) ⬝ᵥ a := dotProduct_comm _ _
  have hmul : M *ᵥ (M⁻¹ *ᵥ a) = a := by
    calc
      M *ᵥ (M⁻¹ *ᵥ a) = (M * M⁻¹) *ᵥ a := (Matrix.mulVec_mulVec a M M⁻¹)
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ a := by rw [Matrix.mul_nonsing_inv M hdet]
      _ = a := Matrix.one_mulVec a
  rw [hmul, hsymm]

lemma exists_seq_ae_Ioo {ε : ℝ} (hε : 0 < ε) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)), P t) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ k, 0 < t k ∧ t k < ε ∧ P (t k) := by
  have hN : volume.restrict (Set.Ioo (0 : ℝ) ε) {t : ℝ | ¬P t} = 0 := ae_iff.mp h
  let m : ℕ → ℝ := fun k => min ε (1 / ((k : ℝ) + 1))
  have hm_pos : ∀ k, 0 < m k := by
    intro k
    refine lt_min hε ?_
    positivity
  have hex : ∀ k, ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (m k) ∧ P t := by
    intro k
    by_contra hno
    push_neg at hno
    have hsubset : Set.Ioo (0 : ℝ) (m k) ⊆ {t : ℝ | ¬P t} := by
      intro t ht
      exact hno t ht
    have hsubset_eps : Set.Ioo (0 : ℝ) (m k) ⊆ Set.Ioo (0 : ℝ) ε :=
      Set.Ioo_subset_Ioo_right (min_le_left _ _)
    have hrestrict_eq : volume.restrict (Set.Ioo (0 : ℝ) ε) (Set.Ioo (0 : ℝ) (m k)) =
        volume (Set.Ioo (0 : ℝ) (m k)) := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hset : Set.Ioo (0 : ℝ) (m k) ∩ Set.Ioo (0 : ℝ) ε = Set.Ioo (0 : ℝ) (m k) := by
        ext t
        constructor
        · intro ht
          exact ht.1
        · intro ht
          exact ⟨ht, hsubset_eps ht⟩
      rw [hset]
    have hle : volume.restrict (Set.Ioo (0 : ℝ) ε) (Set.Ioo (0 : ℝ) (m k)) ≤
        volume.restrict (Set.Ioo (0 : ℝ) ε) {t : ℝ | ¬P t} := measure_mono hsubset
    rw [hrestrict_eq, hN] at hle
    have hzero : volume (Set.Ioo (0 : ℝ) (m k)) = 0 :=
      le_antisymm (by simpa using hle) (zero_le _)
    have hpos_vol : 0 < volume (Set.Ioo (0 : ℝ) (m k)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hm_pos k))
    exact (hzero.not_gt hpos_vol)
  let t : ℕ → ℝ := fun k => Classical.choose (hex k)
  have ht : ∀ k, 0 < t k ∧ t k < ε ∧ P (t k) := by
    intro k
    have hspec := Classical.choose_spec (hex k)
    refine ⟨hspec.1.1, ?_, hspec.2⟩
    exact lt_of_lt_of_le hspec.1.2 (min_le_left _ _)
  have htend : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (ht k).1.le) (fun k => ?_)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hspec := Classical.choose_spec (hex k)
    have hle : t k ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      have h1 : t k < m k := (Classical.choose_spec (hex k)).1.2
      have h2 : m k ≤ (1 : ℝ) / ((k : ℝ) + 1) := min_le_right _ _
      exact (lt_of_lt_of_le h1 h2).le
    simpa [one_div] using hle
  exact ⟨t, htend, ht⟩

lemma psd_quad_nonneg_and_hermitian_of_gram {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (F : Fin p → Ω → ℝ) (μ : Measure Ω)
    (hF : ∀ j, MemLp (F j) 2 μ) :
    Matrix.PosSemidef (Matrix.of fun j k : Fin p => ∫ x, F j x * F k x ∂μ) := by
  let G : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun j k => ∫ x, F j x * F k x ∂μ
  change G.PosSemidef
  have hherm : G.IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro j k
    simp only [G, Matrix.of_apply, star_trivial]
    refine integral_congr_ae ?_
    filter_upwards with x
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm ?_
  intro a
  let S : Ω → ℝ := fun x => ∑ j, a j * F j x
  have hS : MemLp S 2 μ := by
    simpa [S] using
      (memLp_finset_sum (μ := μ) (p := 2) (s := (Finset.univ : Finset (Fin p)))
        (f := fun j x => a j * F j x)
        (fun j _ => (hF j).const_mul (a j)))
  have hSsq : Integrable (fun x => S x ^ 2) μ := hS.integrable_sq
  have hnonneg : 0 ≤ ∫ x, S x ^ 2 ∂μ := integral_sq_nonneg hSsq
  have heq : a ⬝ᵥ (G *ᵥ a) =
      ∫ x, S x ^ 2 ∂μ := by
    have hprod_int : ∀ j k, Integrable (fun x => F j x * F k x) μ := by
      intro j k
      change Integrable (F j * F k) μ
      exact (hF j).integrable_mul (hF k)
    have hrewrite : a ⬝ᵥ (G *ᵥ a) =
        ∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [G, Matrix.of_apply]
      ring
    rw [hrewrite]
    have hsumInt : (∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ)) =
        ∫ x, ∑ j, ∑ k, a j * (a k * (F j x * F k x)) ∂μ := by
      have hterm : ∀ j k,
          a j * (a k * ∫ x, F j x * F k x ∂μ) =
            ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
        intro j k
        calc
          a j * (a k * ∫ x, F j x * F k x ∂μ)
              = a j * ∫ x, a k * (F j x * F k x) ∂μ := by
                  rw [integral_const_mul]
          _ = ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
                  exact (integral_const_mul (a j) (fun x => a k * (F j x * F k x))).symm
      have hinnerInt : ∀ j,
          (∑ k, ∫ x, a j * (a k * (F j x * F k x)) ∂μ) =
            ∫ x, (∑ k, a j * (a k * (F j x * F k x))) ∂μ := by
        intro j
        exact (integral_finset_sum (Finset.univ : Finset (Fin p))
          (f := fun k x => a j * (a k * (F j x * F k x)))
          (fun k _ => ((hprod_int j k).const_mul (a k)).const_mul (a j))).symm
      calc
        (∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ))
            = ∑ j, ∑ k, ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
                refine Finset.sum_congr rfl ?_
                intro j _
                refine Finset.sum_congr rfl ?_
                intro k _
                exact hterm j k
        _ = ∑ j, ∫ x, (∑ k, a j * (a k * (F j x * F k x))) ∂μ := by
                refine Finset.sum_congr rfl ?_
                intro j _
                exact hinnerInt j
        _ = ∫ x, ∑ j, ∑ k, a j * (a k * (F j x * F k x)) ∂μ := by
                refine (integral_finset_sum (Finset.univ : Finset (Fin p))
                  (f := fun j x => ∑ k, a j * (a k * (F j x * F k x)))
                  ?_).symm
                intro j _
                refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
                intro k _
                exact ((hprod_int j k).const_mul (a k)).const_mul (a j)
    rw [hsumInt]
    refine integral_congr_ae ?_
    filter_upwards with x
    simp only [S]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hstar : star a = a := by simp
  rw [hstar, heq]
  exact hnonneg

lemma dotProduct_mulVec_gram_eq_integral {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (F : Fin p → Ω → ℝ) (μ : Measure Ω)
    (hF : ∀ j, MemLp (F j) 2 μ) (a : Vec p) :
    a ⬝ᵥ ((Matrix.of fun j k : Fin p => ∫ x, F j x * F k x ∂μ) *ᵥ a) =
      ∫ x, (∑ j, a j * F j x) ^ 2 ∂μ := by
  let G : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun j k => ∫ x, F j x * F k x ∂μ
  have hprod_int : ∀ j k, Integrable (fun x => F j x * F k x) μ := by
    intro j k
    change Integrable (F j * F k) μ
    exact (hF j).integrable_mul (hF k)
  have hrewrite : a ⬝ᵥ (G *ᵥ a) =
      ∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [G, Matrix.of_apply]
    ring
  have hterm : ∀ j k,
      a j * (a k * ∫ x, F j x * F k x ∂μ) =
        ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
    intro j k
    calc
      a j * (a k * ∫ x, F j x * F k x ∂μ)
          = a j * ∫ x, a k * (F j x * F k x) ∂μ := by
              rw [integral_const_mul]
      _ = ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
              exact (integral_const_mul (a j) (fun x => a k * (F j x * F k x))).symm
  have hinnerInt : ∀ j,
      (∑ k, ∫ x, a j * (a k * (F j x * F k x)) ∂μ) =
        ∫ x, (∑ k, a j * (a k * (F j x * F k x))) ∂μ := by
    intro j
    exact (integral_finset_sum (Finset.univ : Finset (Fin p))
      (f := fun k x => a j * (a k * (F j x * F k x)))
      (fun k _ => ((hprod_int j k).const_mul (a k)).const_mul (a j))).symm
  have hsumInt : (∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ)) =
      ∫ x, ∑ j, ∑ k, a j * (a k * (F j x * F k x)) ∂μ := by
    calc
      (∑ j, ∑ k, a j * (a k * ∫ x, F j x * F k x ∂μ))
          = ∑ j, ∑ k, ∫ x, a j * (a k * (F j x * F k x)) ∂μ := by
              refine Finset.sum_congr rfl ?_
              intro j _
              refine Finset.sum_congr rfl ?_
              intro k _
              exact hterm j k
      _ = ∑ j, ∫ x, (∑ k, a j * (a k * (F j x * F k x))) ∂μ := by
              refine Finset.sum_congr rfl ?_
              intro j _
              exact hinnerInt j
      _ = ∫ x, ∑ j, ∑ k, a j * (a k * (F j x * F k x)) ∂μ := by
              refine (integral_finset_sum (Finset.univ : Finset (Fin p))
                (f := fun j x => ∑ k, a j * (a k * (F j x * F k x)))
                ?_).symm
              intro j _
              refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
              intro k _
              exact ((hprod_int j k).const_mul (a k)).const_mul (a j)
  rw [hrewrite, hsumInt]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

/-- Cauchy--Schwarz for integrals of inner products of finite-dimensional vector-valued maps. -/
lemma integral_dot_sq_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : ℕ} {G H : Ω → Vec m}
    (hG : ∀ a, MemLp (fun x => G x a) 2 μ)
    (hH : ∀ a, MemLp (fun x => H x a) 2 μ) :
    (∫ x, dot (G x) (H x) ∂μ) ^ 2 ≤
      (∫ x, sqNorm (G x) ∂μ) * (∫ x, sqNorm (H x) ∂μ) := by
  let A : ℝ := ∫ x, dot (G x) (H x) ∂μ
  let B : ℝ := ∫ x, sqNorm (G x) ∂μ
  let C : ℝ := ∫ x, sqNorm (H x) ∂μ
  have hsqG_int : Integrable (fun x => sqNorm (G x)) μ := by
    unfold sqNorm
    refine integrable_finset_sum (Finset.univ : Finset (Fin m)) ?_
    intro a _
    simpa using (hG a).integrable_sq
  have hsqH_int : Integrable (fun x => sqNorm (H x)) μ := by
    unfold sqNorm
    refine integrable_finset_sum (Finset.univ : Finset (Fin m)) ?_
    intro a _
    simpa using (hH a).integrable_sq
  have hdot_int : Integrable (fun x => dot (G x) (H x)) μ := by
    unfold dot
    refine integrable_finset_sum (Finset.univ : Finset (Fin m)) ?_
    intro a _
    exact (hG a).integrable_mul (hH a)
  have hB : 0 ≤ B := integral_nonneg (fun x => sqNorm_nonneg (G x))
  have hC : 0 ≤ C := integral_nonneg (fun x => sqNorm_nonneg (H x))
  have hlinear : ∀ t : ℝ,
      (∫ x, sqNorm (G x + t • H x) ∂μ) = B + 2 * t * A + t ^ 2 * C := by
    intro t
    have h1 : Integrable (fun x => sqNorm (G x)) μ := hsqG_int
    have h2 : Integrable (fun x => (2 * t) * dot (G x) (H x)) μ := hdot_int.const_mul (2 * t)
    have h3 : Integrable (fun x => (t ^ 2) * sqNorm (H x)) μ := hsqH_int.const_mul (t ^ 2)
    calc
      (∫ x, sqNorm (G x + t • H x) ∂μ)
          = ∫ x, (sqNorm (G x) + (2 * t) * dot (G x) (H x) + (t ^ 2) * sqNorm (H x)) ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards with x
              exact sqNorm_add_smul (G x) (H x) t
      _ = ∫ x, (sqNorm (G x) + (2 * t) * dot (G x) (H x)) ∂μ +
            ∫ x, (t ^ 2) * sqNorm (H x) ∂μ := by
              exact integral_add (h1.add h2) h3
      _ = (∫ x, sqNorm (G x) ∂μ + ∫ x, (2 * t) * dot (G x) (H x) ∂μ) +
            ∫ x, (t ^ 2) * sqNorm (H x) ∂μ := by
              rw [integral_add h1 h2]
      _ = B + 2 * t * A + t ^ 2 * C := by
              simp only [B, A, C, integral_const_mul]
  have hquad : ∀ t : ℝ, 0 ≤ B + 2 * t * A + t ^ 2 * C := by
    intro t
    rw [← hlinear t]
    exact integral_nonneg (fun x => sqNorm_nonneg (G x + t • H x))
  by_cases hC0 : C = 0
  · have hH_ae_zero : (fun x => sqNorm (H x)) =ᶠ[ae μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall (fun x => sqNorm_nonneg (H x))) hsqH_int).mp hC0
    have hdot_ae : (fun x => dot (G x) (H x)) =ᶠ[ae μ] 0 := by
      filter_upwards [hH_ae_zero] with x hx
      have hHx : H x = 0 := by
        have hsum : ∑ a, (H x a) ^ 2 = 0 := by simpa [sqNorm] using hx
        ext a
        have hterm : (H x a) ^ 2 = 0 := by
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (H x i))).mp hsum a
            (Finset.mem_univ a)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hterm
      simp [dot, hHx]
    have hA0 : A = 0 := integral_eq_zero_of_ae hdot_ae
    simp [A, B, C, hA0, hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let t : ℝ := -A / C
    have ht := hquad t
    have hmul : 0 ≤ C * (B + 2 * t * A + t ^ 2 * C) := mul_nonneg hCpos.le ht
    have hcalc : C * (B + 2 * t * A + t ^ 2 * C) = C * B - A ^ 2 := by
      simp only [t]
      field_simp [ne_of_gt hCpos]
      ring
    have : A ^ 2 ≤ B * C := by
      rw [hcalc] at hmul
      nlinarith [hmul, mul_comm B C]
    simpa [A, B, C, mul_comm] using this

/-- Cauchy--Schwarz for integrals of inner products of families of finite-dimensional
vectors (indexed by a sample coordinate). -/
lemma integral_pair_dot_sq_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n d : ℕ} {G H : Ω → Fin n → Vec d}
    (hG : ∀ i a, MemLp (fun x => G x i a) 2 μ)
    (hH : ∀ i a, MemLp (fun x => H x i a) 2 μ) :
    (∫ x, (∑ i, dot (G x i) (H x i)) ∂μ) ^ 2 ≤
      (∫ x, (∑ i, sqNorm (G x i)) ∂μ) * (∫ x, (∑ i, sqNorm (H x i)) ∂μ) := by
  let e := finProdFinEquiv (m := n) (n := d)
  let G' : Ω → Vec (n * d) := fun x k => G x (e.symm k).1 (e.symm k).2
  let H' : Ω → Vec (n * d) := fun x k => H x (e.symm k).1 (e.symm k).2
  have hG' : ∀ k, MemLp (fun x => G' x k) 2 μ := by
    intro k
    simpa [G'] using hG (e.symm k).1 (e.symm k).2
  have hH' : ∀ k, MemLp (fun x => H' x k) 2 μ := by
    intro k
    simpa [H'] using hH (e.symm k).1 (e.symm k).2
  have hdot : ∀ x : Ω, dot (G' x) (H' x) = ∑ i, dot (G x i) (H x i) := by
    intro x
    simp only [dot, G', H']
    rw [Equiv.sum_comp e.symm (fun p : Fin n × Fin d => G x p.1 p.2 * H x p.1 p.2)]
    rw [Fintype.sum_prod_type]
  have hsqG : ∀ x : Ω, sqNorm (G' x) = ∑ i, sqNorm (G x i) := by
    intro x
    simp only [sqNorm, G']
    rw [Equiv.sum_comp e.symm (fun p : Fin n × Fin d => (G x p.1 p.2) ^ 2)]
    rw [Fintype.sum_prod_type]
  have hsqH : ∀ x : Ω, sqNorm (H' x) = ∑ i, sqNorm (H x i) := by
    intro x
    simp only [sqNorm, H']
    rw [Equiv.sum_comp e.symm (fun p : Fin n × Fin d => (H x p.1 p.2) ^ 2)]
    rw [Fintype.sum_prod_type]
  have h := integral_dot_sq_le_sq hG' hH'
  have h1 : (∫ x, dot (G' x) (H' x) ∂μ) = ∫ x, (∑ i, dot (G x i) (H x i)) ∂μ :=
    integral_congr_ae (Eventually.of_forall hdot)
  have h2 : (∫ x, sqNorm (G' x) ∂μ) = ∫ x, (∑ i, sqNorm (G x i)) ∂μ :=
    integral_congr_ae (Eventually.of_forall hsqG)
  have h3 : (∫ x, sqNorm (H' x) ∂μ) = ∫ x, (∑ i, sqNorm (H x i)) ∂μ :=
    integral_congr_ae (Eventually.of_forall hsqH)
  rw [h1, h2, h3] at h
  exact h

section ProductMeasure

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

private lemma integral_const_pi (c : ℝ) :
    ∫ _ : Fin n → X, c ∂(Measure.pi (fun _ : Fin n => μ)) = c := by
  rw [integral_const]
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)) := by infer_instance
  rw [Measure.real_def, hpi.measure_univ]
  simp

lemma integral_eval_pi (i : Fin n) (g : X → ℝ) :
    ∫ x : Fin n → X, g (x i) ∂(Measure.pi (fun _ : Fin n => μ)) = ∫ y, g y ∂μ := by
  have hprod := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
    (f := fun k y => if k = i then g y else (1 : ℝ))
  have hleft : (fun x : Fin n → X => ∏ k : Fin n, (if k = i then g (x k) else (1 : ℝ))) =
      fun x => g (x i) := by
    funext x
    simpa using (Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => if k = i then g (x k) else (1 : ℝ)) i
      (by intro k _ hk; simp only [if_neg hk]) (by intro hi; exact (hi (Finset.mem_univ i)).elim))
  have hright : (∏ k : Fin n, ∫ y, (if k = i then g y else (1 : ℝ)) ∂μ) =
      ∫ y, g y ∂μ := by
    have hfactor : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (∫ y, (if k = i then g y else (1 : ℝ)) ∂μ) = if k = i then ∫ y, g y ∂μ else 1 := by
      intro k _
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, integral_const, Measure.real_def, measure_univ]
    rw [Finset.prod_congr rfl hfactor]
    simpa using (Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => if k = i then ∫ y, g y ∂μ else (1 : ℝ)) i
      (by intro k _ hk; simp only [if_neg hk]) (by intro hi; exact (hi (Finset.mem_univ i)).elim))
  have h := hprod
  rw [hleft, hright] at h
  exact h

lemma integral_eval_mul_pi (i k : Fin n) (g h : X → ℝ) :
    ∫ x : Fin n → X, g (x i) * h (x k) ∂(Measure.pi (fun _ : Fin n => μ)) =
      if i = k then ∫ y, g y * h y ∂μ else (∫ y, g y ∂μ) * (∫ y, h y ∂μ) := by
  by_cases hik : i = k
  · subst hik
    have hprod := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
      (f := fun m y => if m = i then g y * h y else (1 : ℝ))
    have hleft : (fun x : Fin n → X => ∏ m : Fin n, (if m = i then g (x m) * h (x m) else (1 : ℝ))) =
        fun x => g (x i) * h (x i) := by
      funext x
      simpa using (Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n)))
        (f := fun m => if m = i then g (x m) * h (x m) else (1 : ℝ)) i
        (by intro m _ hm; simp only [if_neg hm])
        (by intro hi; exact (hi (Finset.mem_univ i)).elim))
    have hright : (∏ m : Fin n, ∫ y, (if m = i then g y * h y else (1 : ℝ)) ∂μ) =
        ∫ y, g y * h y ∂μ := by
      have hfactor : ∀ m ∈ (Finset.univ : Finset (Fin n)),
          (∫ y, (if m = i then g y * h y else (1 : ℝ)) ∂μ) =
            if m = i then ∫ y, g y * h y ∂μ else 1 := by
        intro m _
        by_cases hm : m = i
        · simp [hm]
        · simp [hm, integral_const, Measure.real_def, measure_univ]
      rw [Finset.prod_congr rfl hfactor]
      simpa using (Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n)))
        (f := fun m => if m = i then ∫ y, g y * h y ∂μ else (1 : ℝ)) i
        (by intro m _ hm; simp only [if_neg hm])
        (by intro hi; exact (hi (Finset.mem_univ i)).elim))
    rw [hleft, hright] at hprod
    simpa using hprod
  · have hprod := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
      (f := fun m y => if m = i then g y else if m = k then h y else (1 : ℝ))
    have hleft : (fun x : Fin n → X => ∏ m : Fin n,
        (if m = i then g (x m) else if m = k then h (x m) else (1 : ℝ))) =
        fun x => g (x i) * h (x k) := by
      funext x
      have hprod' : (∏ m : Fin n,
          (if m = i then g (x m) else if m = k then h (x m) else (1 : ℝ))) =
          (if i = i then g (x i) else if i = k then h (x i) else (1 : ℝ)) *
          (∏ m ∈ (Finset.univ.erase i),
            (if m = i then g (x m) else if m = k then h (x m) else (1 : ℝ))) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [hprod']
      have herase : (∏ m ∈ (Finset.univ.erase i),
          (if m = i then g (x m) else if m = k then h (x m) else (1 : ℝ))) = h (x k) := by
        rw [Finset.prod_eq_single (s := (Finset.univ.erase i))
          (f := fun m => if m = i then g (x m) else if m = k then h (x m) else (1 : ℝ)) k]
        · have hki : k ≠ i := Ne.symm hik
          simp [hki]
        · intro m hm hmk
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp only [if_neg hmi, if_neg hmk]
        · intro hk
          exact (hk (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)).elim
      simp [herase]
    have hright : (∏ m : Fin n, ∫ y,
        (if m = i then g y else if m = k then h y else (1 : ℝ)) ∂μ) =
        (∫ y, g y ∂μ) * (∫ y, h y ∂μ) := by
      have hfactor : ∀ m ∈ (Finset.univ : Finset (Fin n)),
          (∫ y, (if m = i then g y else if m = k then h y else (1 : ℝ)) ∂μ) =
            if m = i then ∫ y, g y ∂μ else if m = k then ∫ y, h y ∂μ else 1 := by
        intro m _
        by_cases hmi : m = i
        · simp [hmi]
        · by_cases hmk : m = k
          · simp [hmk, Ne.symm hik]
          · simp [hmi, hmk, integral_const, Measure.real_def, measure_univ]
      rw [Finset.prod_congr rfl hfactor]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hfirst : (if i = i then ∫ y, g y ∂μ else if i = k then ∫ y, h y ∂μ else (1 : ℝ)) =
          ∫ y, g y ∂μ := by simp
      rw [hfirst]
      have herase : (∏ m ∈ (Finset.univ.erase i),
          (if m = i then ∫ y, g y ∂μ else if m = k then ∫ y, h y ∂μ else (1 : ℝ))) =
          ∫ y, h y ∂μ := by
        rw [Finset.prod_eq_single (s := (Finset.univ.erase i))
          (f := fun m => if m = i then ∫ y, g y ∂μ else if m = k then ∫ y, h y ∂μ else (1 : ℝ)) k]
        · have hki : k ≠ i := Ne.symm hik
          simp [hki]
        · intro m hm hmk
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp only [if_neg hmi, if_neg hmk]
        · intro hk
          exact (hk (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)).elim
      rw [herase]
    rw [hleft, hright] at hprod
    simpa [hik] using hprod

lemma integral_const_pi_prob (c : ℝ) :
    ∫ _ : Fin n → X, c ∂(Measure.pi (fun _ : Fin n => μ)) = c :=
  integral_const_pi c

lemma memLp_eval_pi (i : Fin n) {g : X → ℝ} (hg : MemLp g 2 μ) :
    MemLp (fun x : Fin n → X => g (x i)) 2 (Measure.pi (fun _ : Fin n => μ)) := by
  have hmeas : MeasurePreserving (Function.eval i) (Measure.pi (fun _ : Fin n => μ)) μ :=
    measurePreserving_eval (fun _ : Fin n => μ) i
  simpa [Function.comp] using hg.comp_measurePreserving hmeas

end ProductMeasure

/-- The score along an infinitesimal parameter direction `b`. -/
def scoreDirection {d p : ℕ}
    (φ : Vec p → Fin p → Vec d → ℝ) (b : Vec p) (θ : Vec p) (x : Vec d) : ℝ :=
  ∑ j, b j * φ θ j x

/-- The spatial gradient of the score along an infinitesimal parameter direction `b`. -/
def directionalScoreGradient {d p : ℕ}
    (Dφ : Vec p → Fin p → Vec d → Vec d) (b : Vec p) (θ : Vec p) (x : Vec d) : Vec d :=
  fun a => ∑ j, b j * Dφ θ j x a

/-- Almost-everywhere partial derivatives of a scalar function on an `n`-fold sample. -/
def basisVec {d : ℕ} (a : Fin d) : Vec d := fun i => if i = a then (1 : ℝ) else 0

def HasPartialGrads {n d : ℕ} (F : (Fin n → Vec d) → ℝ)
    (G : (Fin n → Vec d) → Fin n → Vec d) (μ : Measure (Fin n → Vec d)) : Prop :=
  ∀ᵐ x ∂μ, ∀ i a, HasDerivAt
    (fun s : ℝ => F (Function.update x i (x i + s • basisVec a)))
    (G x i a) 0

/-- A formal interface for the HKλ-regularity assumptions of Definition 3.1 together with the
locally-Lipschitz weak formulation of Theorem 2.8 and its top-product tensorization. -/
structure HKRegularModel (d p : ℕ) (lam : ℝ) where
  Θ : Set (Vec p)
  hΘ : IsOpen Θ
  hlam0 : 0 ≤ lam
  hlam1 : lam ≤ 1
  μ : Vec p → Measure (Vec d)
  prob : ∀ θ, IsProbabilityMeasure (μ θ)
  φ : Vec p → Fin p → Vec d → ℝ
  Dφ : Vec p → Fin p → Vec d → Vec d
  phi_memLp : ∀ θ ∈ Θ, ∀ j, MemLp (fun x => φ θ j x) 2 (μ θ)
  Dphi_memLp : ∀ θ ∈ Θ, ∀ j a, MemLp (fun x => Dφ θ j x a) 2 (μ θ)
  score_centered : ∀ θ ∈ Θ, ∀ j, ∫ x, φ θ j x ∂(μ θ) = 0
  path_identity :
    ∀ (n : ℕ), 0 < n → ∀ θ ∈ Θ, ∀ b : Vec p, ∀ ε : ℝ, 0 < ε →
      (∀ t ∈ Set.Icc (0 : ℝ) ε, θ + t • b ∈ Θ) →
      ∀ (F : (Fin n → Vec d) → ℝ) (G : (Fin n → Vec d) → Fin n → Vec d),
        LocallyLipschitz F →
        (∀ t ∈ Set.Icc (0 : ℝ) ε,
          HasPartialGrads F G (Measure.pi fun _ : Fin n => μ (θ + t • b))) →
        (∀ t ∈ Set.Icc (0 : ℝ) ε,
          MemLp F 2 (Measure.pi fun _ : Fin n => μ (θ + t • b))) →
        (∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ i a,
          MemLp (fun x : Fin n → Vec d => G x i a) 2
            (Measure.pi fun _ : Fin n => μ (θ + t • b))) →
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)),
          HasDerivAt (fun s : ℝ =>
              ∫ x : Fin n → Vec d, F x ∂(Measure.pi fun _ : Fin n => μ (θ + s • b)))
            ((1 - lam) *
                ∫ x : Fin n → Vec d,
                  (∑ i, dot (G x i) (directionalScoreGradient Dφ b (θ + t • b) (x i)))
                  ∂(Measure.pi fun _ : Fin n => μ (θ + t • b)) +
              lam *
                ∫ x : Fin n → Vec d,
                  F x * (∑ i, scoreDirection φ b (θ + t • b) (x i))
                  ∂(Measure.pi fun _ : Fin n => μ (θ + t • b))) t

namespace HKRegularModel

variable {d p : ℕ} {lam : ℝ} (M : HKRegularModel d p lam)

/-- Product law of `n` i.i.d. observations. -/
def prodLaw (n : ℕ) (θ : Vec p) : Measure (Fin n → Vec d) :=
  Measure.pi (fun _ : Fin n => M.μ θ)

instance prodLaw_prob (n : ℕ) (θ : Vec p) : IsProbabilityMeasure (M.prodLaw n θ) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  refine ⟨?_⟩
  unfold prodLaw
  rw [Measure.pi_univ]
  exact Finset.prod_eq_one (fun _ _ => measure_univ)

def phiGram (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => ∫ x, M.φ θ j x * M.φ θ k x ∂(M.μ θ)

def jacGram (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ a : Fin d, Matrix.of fun j k =>
    ∫ x, M.Dφ θ j x a * M.Dφ θ k x a ∂(M.μ θ)

def information (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  lam • M.phiGram θ + (1 - lam) • M.jacGram θ

def V (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  (M.information θ)⁻¹ * M.phiGram θ * (M.information θ)⁻¹

def S (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  (M.information θ)⁻¹ * M.jacGram θ * (M.information θ)⁻¹

lemma phiGram_posSemidef {θ : Vec p} (hθ : θ ∈ M.Θ) : (M.phiGram θ).PosSemidef := by
  simpa [phiGram] using psd_quad_nonneg_and_hermitian_of_gram (fun j => M.φ θ j) (M.μ θ)
    (M.phi_memLp θ hθ)

lemma jacGram_posSemidef {θ : Vec p} (hθ : θ ∈ M.Θ) : (M.jacGram θ).PosSemidef := by
  unfold jacGram
  refine Matrix.posSemidef_sum (Finset.univ : Finset (Fin d)) ?_
  intro a _
  simpa using psd_quad_nonneg_and_hermitian_of_gram
    (fun j x => M.Dφ θ j x a) (M.μ θ) (M.Dphi_memLp θ hθ · a)

lemma information_posSemidef {θ : Vec p} (hθ : θ ∈ M.Θ) : (M.information θ).PosSemidef := by
  unfold information
  exact (M.phiGram_posSemidef hθ).smul M.hlam0 |>.add
    ((M.jacGram_posSemidef hθ).smul (by linarith [M.hlam1]))

lemma information_mul_inv {θ : Vec p} (hdet : IsUnit (M.information θ).det) :
    M.information θ * (M.information θ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ hdet

lemma inv_mul_information {θ : Vec p} (hdet : IsUnit (M.information θ).det) :
    (M.information θ)⁻¹ * M.information θ = 1 :=
  Matrix.nonsing_inv_mul _ hdet

lemma weighted_V_S (θ : Vec p) (hdet : IsUnit (M.information θ).det) :
    lam • M.V θ + (1 - lam) • M.S θ = (M.information θ)⁻¹ := by
  unfold V S
  have hI : (M.information θ)⁻¹ * M.information θ = 1 := M.inv_mul_information hdet
  calc
    lam • ((M.information θ)⁻¹ * M.phiGram θ * (M.information θ)⁻¹) +
        (1 - lam) • ((M.information θ)⁻¹ * M.jacGram θ * (M.information θ)⁻¹)
        = (M.information θ)⁻¹ *
            (lam • M.phiGram θ + (1 - lam) • M.jacGram θ) * (M.information θ)⁻¹ := by
              simp [mul_add, add_mul]
    _ = (M.information θ)⁻¹ * (M.information θ) * (M.information θ)⁻¹ := by rfl
    _ = 1 * (M.information θ)⁻¹ := by rw [hI]
    _ = (M.information θ)⁻¹ := by simp

lemma scoreDirection_memLp {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    MemLp (scoreDirection M.φ b θ) 2 (M.μ θ) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  have hsum := memLp_finset_sum (μ := M.μ θ) (p := 2)
    (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => b j * M.φ θ j x)
    (fun j _ => (M.phi_memLp θ hθ j).const_mul (b j))
  simpa [scoreDirection] using hsum

lemma integral_scoreDirection {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    ∫ y, scoreDirection M.φ b θ y ∂(M.μ θ) = 0 := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      Integrable (fun y => b j * M.φ θ j y) (M.μ θ) := by
    intro j _
    exact ((M.phi_memLp θ hθ j).integrable (by norm_num)).const_mul (b j)
  unfold scoreDirection
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero ?_
    intro j _
    rw [integral_const_mul, M.score_centered θ hθ j, mul_zero]
  · exact hint

lemma directionalScoreGradient_memLp {θ : Vec p} (hθ : θ ∈ M.Θ)
    (b : Vec p) (a : Fin d) :
    MemLp (fun x => directionalScoreGradient M.Dφ b θ x a) 2 (M.μ θ) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  have hsum := memLp_finset_sum (μ := M.μ θ) (p := 2)
    (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => b j * M.Dφ θ j x a)
    (fun j _ => (M.Dphi_memLp θ hθ j a).const_mul (b j))
  simpa [directionalScoreGradient] using hsum

def scoreSumProd (n : ℕ) (b : Vec p) (θ : Vec p) (x : Fin n → Vec d) : ℝ :=
  ∑ i, scoreDirection M.φ b θ (x i)

def directionalScoreSqProd (n : ℕ) (b : Vec p) (θ : Vec p)
    (x : Fin n → Vec d) : ℝ :=
  ∑ i, ∑ a, (directionalScoreGradient M.Dφ b θ (x i) a) ^ 2

lemma scoreSumProd_memLp {n : ℕ} {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    MemLp (M.scoreSumProd n b θ) 2 (M.prodLaw n θ) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MemLp (fun x : Fin n → Vec d => scoreDirection M.φ b θ (x i)) 2 (M.prodLaw n θ) := by
    intro i _
    exact memLp_eval_pi i (M.scoreDirection_memLp hθ b)
  have hsum := memLp_finset_sum (μ := M.prodLaw n θ) (p := 2)
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i x => scoreDirection M.φ b θ (x i)) hcoord
  simpa [scoreSumProd] using hsum

lemma integral_scoreSumProd {n : ℕ} {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    ∫ x, M.scoreSumProd n b θ x ∂(M.prodLaw n θ) = 0 := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  have hcoord_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : Fin n → Vec d => scoreDirection M.φ b θ (x i)) (M.prodLaw n θ) := by
    intro i _
    exact (memLp_eval_pi i (M.scoreDirection_memLp hθ b)).integrable (by norm_num)
  unfold scoreSumProd
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero ?_
    intro i _
    have hpi : M.prodLaw n θ = Measure.pi (fun _ : Fin n => M.μ θ) := rfl
    rw [hpi, integral_eval_pi]
    exact M.integral_scoreDirection hθ b
  · exact hcoord_int

lemma integral_scoreSumProd_sq {n : ℕ} {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    ∫ x, (M.scoreSumProd n b θ x) ^ 2 ∂(M.prodLaw n θ) =
      (n : ℝ) * (b ⬝ᵥ (M.phiGram θ *ᵥ b)) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  let Y : Vec d → ℝ := scoreDirection M.φ b θ
  have hY : MemLp Y 2 (M.μ θ) := M.scoreDirection_memLp hθ b
  have hYcoord : ∀ i, MemLp (fun x : Fin n → Vec d => Y (x i)) 2 (M.prodLaw n θ) :=
    fun i => memLp_eval_pi i hY
  have hY_int : Integrable Y (M.μ θ) := hY.integrable (by norm_num)
  have hYsq : Integrable (fun y => Y y ^ 2) (M.μ θ) := hY.integrable_sq
  have hcoord_int : ∀ i, Integrable (fun x : Fin n → Vec d => Y (x i)) (M.prodLaw n θ) :=
    fun i => (hYcoord i).integrable (by norm_num)
  have hcoord_prod : ∀ i k,
      Integrable (fun x : Fin n → Vec d => Y (x i) * Y (x k)) (M.prodLaw n θ) := by
    intro i k
    exact (hYcoord i).integrable_mul (hYcoord k)
  have hsq_point : ∀ x : Fin n → Vec d,
      (M.scoreSumProd n b θ x) ^ 2 =
        ∑ i, ∑ k, Y (x i) * Y (x k) := by
    intro x
    rw [scoreSumProd, sq, Finset.sum_mul_sum]
  calc
    ∫ x, (M.scoreSumProd n b θ x) ^ 2 ∂(M.prodLaw n θ)
        = ∫ x, (∑ i, ∑ k, Y (x i) * Y (x k)) ∂(M.prodLaw n θ) := by
            refine integral_congr_ae ?_
            filter_upwards with x
            exact hsq_point x
    _ = ∑ i, ∑ k, ∫ x, Y (x i) * Y (x k) ∂(M.prodLaw n θ) := by
            rw [integral_finset_sum]
            · refine Finset.sum_congr rfl ?_
              intro i _
              rw [integral_finset_sum]
              intro k _
              exact hcoord_prod i k
            · intro i _
              refine integrable_finset_sum (Finset.univ : Finset (Fin n)) ?_
              intro k _
              exact hcoord_prod i k
    _ = ∑ i, ∑ k, (if i = k then ∫ y, Y y * Y y ∂(M.μ θ) else (∫ y, Y y ∂(M.μ θ)) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro k _
            have hpi : M.prodLaw n θ = Measure.pi (fun _ : Fin n => M.μ θ) := rfl
            simpa [hpi, pow_two] using
              (integral_eval_mul_pi (μ := M.μ θ) i k Y Y)
    _ = ∑ i, ∫ y, Y y * Y y ∂(M.μ θ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            have hYint : ∫ y, Y y ∂(M.μ θ) = 0 := M.integral_scoreDirection hθ b
            simp [hYint]
    _ = (n : ℝ) * ∫ y, Y y * Y y ∂(M.μ θ) := by
            simp [Finset.sum_const, Fintype.card_fin]
    _ = (n : ℝ) * (b ⬝ᵥ (M.phiGram θ *ᵥ b)) := by
            congr 1
            have hgram := dotProduct_mulVec_gram_eq_integral
              (fun j x => M.φ θ j x) (M.μ θ) (M.phi_memLp θ hθ) b
            simpa [Y, scoreDirection, phiGram, pow_two] using hgram.symm

lemma integral_directionalScoreSq_single {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    ∫ y, (∑ a, (directionalScoreGradient M.Dφ b θ y a) ^ 2) ∂(M.μ θ) =
      b ⬝ᵥ (M.jacGram θ *ᵥ b) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  let G : Fin d → Matrix (Fin p) (Fin p) ℝ := fun a =>
    Matrix.of fun j k => ∫ y, M.Dφ θ j y a * M.Dφ θ k y a ∂(M.μ θ)
  have hdist : b ⬝ᵥ (M.jacGram θ *ᵥ b) = ∑ a, b ⬝ᵥ (G a *ᵥ b) := by
    simp only [jacGram, G, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ a, b ⬝ᵥ (G a *ᵥ b) =
      ∫ y, (directionalScoreGradient M.Dφ b θ y a) ^ 2 ∂(M.μ θ) := by
    intro a
    have hgram := dotProduct_mulVec_gram_eq_integral
      (fun j y => M.Dφ θ j y a) (M.μ θ) (fun j => M.Dphi_memLp θ hθ j a) b
    simpa [G, directionalScoreGradient, pow_two] using hgram
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun y => (directionalScoreGradient M.Dφ b θ y a) ^ 2) (M.μ θ) := by
    intro a _
    exact (M.directionalScoreGradient_memLp hθ b a).integrable_sq
  calc
    ∫ y, (∑ a, (directionalScoreGradient M.Dφ b θ y a) ^ 2) ∂(M.μ θ)
        = ∑ a, ∫ y, (directionalScoreGradient M.Dφ b θ y a) ^ 2 ∂(M.μ θ) := by
            exact (integral_finset_sum (Finset.univ : Finset (Fin d))
              (f := fun a y => (directionalScoreGradient M.Dφ b θ y a) ^ 2) hint)
    _ = ∑ a, b ⬝ᵥ (G a *ᵥ b) := by
            refine Finset.sum_congr rfl ?_
            intro a _
            exact (hterm a).symm
    _ = b ⬝ᵥ (M.jacGram θ *ᵥ b) := hdist.symm

lemma integral_directionalScoreSqProd {n : ℕ} {θ : Vec p} (hθ : θ ∈ M.Θ) (b : Vec p) :
    ∫ x, M.directionalScoreSqProd n b θ x ∂(M.prodLaw n θ) =
      (n : ℝ) * (b ⬝ᵥ (M.jacGram θ *ᵥ b)) := by
  haveI : IsProbabilityMeasure (M.μ θ) := M.prob θ
  let Y : Vec d → ℝ := fun y => ∑ a, (directionalScoreGradient M.Dφ b θ y a) ^ 2
  have hY_int : Integrable Y (M.μ θ) := by
    refine integrable_finset_sum (Finset.univ : Finset (Fin d)) ?_
    intro a _
    exact (M.directionalScoreGradient_memLp hθ b a).integrable_sq
  have hcoord_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : Fin n → Vec d => Y (x i)) (M.prodLaw n θ) := by
    intro i _
    have hmeas : MeasurePreserving (Function.eval i) (M.prodLaw n θ) (M.μ θ) := by
      unfold prodLaw
      exact measurePreserving_eval (fun _ : Fin n => M.μ θ) i
    exact (hmeas.integrable_comp hY_int.aestronglyMeasurable).mpr hY_int
  have hpi : M.prodLaw n θ = Measure.pi (fun _ : Fin n => M.μ θ) := rfl
  calc
    ∫ x, M.directionalScoreSqProd n b θ x ∂(M.prodLaw n θ)
        = ∫ x, (∑ i, Y (x i)) ∂(M.prodLaw n θ) := by rfl
    _ = ∑ i, ∫ x, Y (x i) ∂(M.prodLaw n θ) := by
            rw [integral_finset_sum]
            exact hcoord_int
    _ = ∑ i, ∫ y, Y y ∂(M.μ θ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simpa [hpi] using (integral_eval_pi (μ := M.μ θ) i Y)
    _ = (n : ℝ) * ∫ y, Y y ∂(M.μ θ) := by
            simp [Finset.sum_const, Fintype.card_fin]
    _ = (n : ℝ) * (b ⬝ᵥ (M.jacGram θ *ᵥ b)) := by
            congr 1
            simpa [Y] using M.integral_directionalScoreSq_single hθ b

end HKRegularModel

namespace HKRegularEstimator

variable {d p n : ℕ} {lam : ℝ} (M : HKRegularModel d p lam)

def varianceMatrix (T : (Fin n → Vec d) → Vec p) (θ : Vec p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k =>
    ∫ x, (T x j - θ j) * (T x k - θ k) ∂(M.prodLaw n θ)

def sensitivityMatrix (DT : (Fin n → Vec d) → Fin n → Matrix (Fin p) (Fin d) ℝ)
    (θ : Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n, ∑ a : Fin d, Matrix.of fun j k =>
    ∫ x, DT x i j a * DT x i k a ∂(M.prodLaw n θ)

lemma varianceMatrix_posSemidef (T : (Fin n → Vec d) → Vec p)
    (hT : ∀ θ ∈ M.Θ, ∀ j, MemLp (fun x => T x j) 2 (M.prodLaw n θ))
    {θ : Vec p} (hθ : θ ∈ M.Θ) : (varianceMatrix M T θ).PosSemidef := by
  have hmem : ∀ j, MemLp (fun x => T x j - θ j) 2 (M.prodLaw n θ) := by
    intro j
    exact (hT θ hθ j).sub (memLp_const (θ j))
  simpa [varianceMatrix] using psd_quad_nonneg_and_hermitian_of_gram
    (fun j x => T x j - θ j) (M.prodLaw n θ) hmem

lemma sensitivityMatrix_posSemidef
    (DT : (Fin n → Vec d) → Fin n → Matrix (Fin p) (Fin d) ℝ)
    (hDT : ∀ θ ∈ M.Θ, ∀ i j a, MemLp (fun x => DT x i j a) 2 (M.prodLaw n θ))
    {θ : Vec p} (hθ : θ ∈ M.Θ) : (sensitivityMatrix M DT θ).PosSemidef := by
  unfold sensitivityMatrix
  refine Matrix.posSemidef_sum (Finset.univ : Finset (Fin n)) ?_
  intro i _
  refine Matrix.posSemidef_sum (Finset.univ : Finset (Fin d)) ?_
  intro a _
  simpa using psd_quad_nonneg_and_hermitian_of_gram
    (fun j x => DT x i j a) (M.prodLaw n θ) (fun j => hDT θ hθ i j a)

lemma variance_quad_eq_integral (T : (Fin n → Vec d) → Vec p)
    (hT : ∀ θ ∈ M.Θ, ∀ j, MemLp (fun x => T x j) 2 (M.prodLaw n θ))
    {θ : Vec p} (hθ : θ ∈ M.Θ) (a : Vec p) :
    a ⬝ᵥ (varianceMatrix M T θ *ᵥ a) =
      ∫ x, (∑ j, a j * (T x j - θ j)) ^ 2 ∂(M.prodLaw n θ) := by
  have hmem : ∀ j, MemLp (fun x => T x j - θ j) 2 (M.prodLaw n θ) := by
    intro j
    exact (hT θ hθ j).sub (memLp_const (θ j))
  have hgram := dotProduct_mulVec_gram_eq_integral
    (fun j x => T x j - θ j) (M.prodLaw n θ) hmem a
  simpa [varianceMatrix] using hgram

lemma sensitivity_quad_eq_integral
    (DT : (Fin n → Vec d) → Fin n → Matrix (Fin p) (Fin d) ℝ)
    (hDT : ∀ θ ∈ M.Θ, ∀ i j a, MemLp (fun x => DT x i j a) 2 (M.prodLaw n θ))
    {θ : Vec p} (hθ : θ ∈ M.Θ) (a : Vec p) :
    a ⬝ᵥ (sensitivityMatrix M DT θ *ᵥ a) =
      ∫ x, (∑ i, ∑ c, (∑ j, a j * DT x i j c) ^ 2) ∂(M.prodLaw n θ) := by
  let G : Fin n → Fin d → Matrix (Fin p) (Fin p) ℝ := fun i c =>
    Matrix.of fun j k => ∫ x, DT x i j c * DT x i k c ∂(M.prodLaw n θ)
  have hdist : a ⬝ᵥ (sensitivityMatrix M DT θ *ᵥ a) =
      ∑ i, ∑ c, a ⬝ᵥ (G i c *ᵥ a) := by
    simp only [sensitivityMatrix, G, Matrix.sum_mulVec, dotProduct_sum]
  have hmem_lin : ∀ i c, MemLp (fun x => ∑ j, a j * DT x i j c) 2 (M.prodLaw n θ) := by
    intro i c
    have hsum := memLp_finset_sum (μ := M.prodLaw n θ) (p := 2)
      (s := (Finset.univ : Finset (Fin p)))
      (f := fun j x => a j * DT x i j c)
      (fun j _ => (hDT θ hθ i j c).const_mul (a j))
    simpa using hsum
  have hterm : ∀ i c, a ⬝ᵥ (G i c *ᵥ a) =
      ∫ x, (∑ j, a j * DT x i j c) ^ 2 ∂(M.prodLaw n θ) := by
    intro i c
    have hgram := dotProduct_mulVec_gram_eq_integral
      (fun j x => DT x i j c) (M.prodLaw n θ) (fun j => hDT θ hθ i j c) a
    simpa [G] using hgram
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ c ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x => (∑ j, a j * DT x i j c) ^ 2) (M.prodLaw n θ) := by
    intro i _ c _
    exact (hmem_lin i c).integrable_sq
  rw [hdist]
  calc
    (∑ i, ∑ c, a ⬝ᵥ (G i c *ᵥ a))
        = ∑ i, ∑ c, ∫ x, (∑ j, a j * DT x i j c) ^ 2 ∂(M.prodLaw n θ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro c _
            exact hterm i c
    _ = ∑ i, ∫ x, (∑ c, (∑ j, a j * DT x i j c) ^ 2) ∂(M.prodLaw n θ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact (integral_finset_sum (Finset.univ : Finset (Fin d))
              (f := fun c x => (∑ j, a j * DT x i j c) ^ 2)
              (fun c hc => hint i (Finset.mem_univ i) c hc)).symm
    _ = ∫ x, (∑ i, ∑ c, (∑ j, a j * DT x i j c) ^ 2) ∂(M.prodLaw n θ) := by
            exact (integral_finset_sum (Finset.univ : Finset (Fin n))
              (f := fun i x => ∑ c, (∑ j, a j * DT x i j c) ^ 2)
              (by
                intro i _
                refine integrable_finset_sum (Finset.univ : Finset (Fin d)) ?_
                intro c hc
                exact hint i (Finset.mem_univ i) c hc)).symm

end HKRegularEstimator

structure HKRegularEstimator {d p : ℕ} {lam : ℝ} (M : HKRegularModel d p lam) (n : ℕ) where
  T : (Fin n → Vec d) → Vec p
  DT : (Fin n → Vec d) → Fin n → Matrix (Fin p) (Fin d) ℝ
  locallyLipschitz : LocallyLipschitz T
  has_grad : ∀ θ ∈ M.Θ, ∀ᵐ x ∂(M.prodLaw n θ), ∀ i a j, HasDerivAt
    (fun s : ℝ => T (Function.update x i (x i + s • basisVec a)) j)
    (DT x i j a) 0
  unbiased : ∀ θ ∈ M.Θ, ∀ j, ∫ x, T x j ∂(M.prodLaw n θ) = θ j
  T_memLp : ∀ θ ∈ M.Θ, ∀ j, MemLp (fun x => T x j) 2 (M.prodLaw n θ)
  DT_memLp : ∀ θ ∈ M.Θ, ∀ i j a, MemLp (fun x => DT x i j a) 2 (M.prodLaw n θ)
  var_continuous : ContinuousOn (fun θ => HKRegularEstimator.varianceMatrix M T θ) M.Θ
  sen_continuous : ContinuousOn (fun θ => HKRegularEstimator.sensitivityMatrix M DT θ) M.Θ

namespace HKRegularEstimator

section Combo

variable {d p n : ℕ} {lam : ℝ} {M : HKRegularModel d p lam}

/-- The scalar test function `aᵀ T`. -/
def combo (E : HKRegularEstimator M n) (a : Vec p) : (Fin n → Vec d) → ℝ :=
  fun x => ∑ j, a j * E.T x j

/-- The partial gradient of `aᵀ T` with respect to the sample coordinates. -/
def comboGrad (E : HKRegularEstimator M n) (a : Vec p) :
    (Fin n → Vec d) → Fin n → Vec d :=
  fun x i c => ∑ j, a j * E.DT x i j c

lemma combo_memLp (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p} (hθ : θ ∈ M.Θ) :
    MemLp (combo E a) 2 (M.prodLaw n θ) := by
  have hsum := memLp_finset_sum (μ := M.prodLaw n θ) (p := 2)
    (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => a j * E.T x j)
    (fun j _ => (E.T_memLp θ hθ j).const_mul (a j))
  simpa [combo] using hsum

lemma comboGrad_memLp (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p}
    (hθ : θ ∈ M.Θ) (i : Fin n) (c : Fin d) :
    MemLp (fun x => comboGrad E a x i c) 2 (M.prodLaw n θ) := by
  have hsum := memLp_finset_sum (μ := M.prodLaw n θ) (p := 2)
    (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => a j * E.DT x i j c)
    (fun j _ => (E.DT_memLp θ hθ i j c).const_mul (a j))
  simpa [comboGrad] using hsum

lemma combo_locallyLipschitz (E : HKRegularEstimator M n) (a : Vec p) :
    LocallyLipschitz (combo E a) := by
  have hterm : ∀ j : Fin p,
      LocallyLipschitz (fun x : Fin n → Vec d => a j * E.T x j) := by
    intro j
    have hproj : LocallyLipschitz (fun x : Fin n → Vec d => E.T x j) :=
      (LipschitzWith.eval j).locallyLipschitz.comp E.locallyLipschitz
    have hsmul : LipschitzWith ‖a j‖₊ (fun y : ℝ => a j * y) := by
      have h : LipschitzWith ‖a j‖₊ (fun y : ℝ => (a j) • y) := lipschitzWith_smul (a j)
      simpa [smul_eq_mul] using h
    exact hsmul.locallyLipschitz.comp hproj
  have hsum := LocallyLipschitz.finset_sum (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => a j * E.T x j) (fun j _ => hterm j)
  simpa [combo] using hsum

lemma combo_hasPartialGrads (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p}
    (hθ : θ ∈ M.Θ) :
    HasPartialGrads (combo E a) (comboGrad E a) (M.prodLaw n θ) := by
  have hgrad := E.has_grad θ hθ
  filter_upwards [hgrad] with x hx i c
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ j, a j * E.T (Function.update x i (x i + s • basisVec c)) j)
      (∑ j, a j * E.DT x i j c) 0 := by
    refine HasDerivAt.fun_sum ?_
    intro j _
    exact (hx i c j).const_mul (a j)
  simpa [combo, comboGrad] using hsum

lemma integral_combo (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p} (hθ : θ ∈ M.Θ) :
    ∫ x, combo E a x ∂(M.prodLaw n θ) = a ⬝ᵥ θ := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      Integrable (fun x => a j * E.T x j) (M.prodLaw n θ) := by
    intro j _
    exact ((E.T_memLp θ hθ j).integrable (by norm_num)).const_mul (a j)
  simp only [combo, dotProduct]
  rw [integral_finset_sum _ hint]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [integral_const_mul, E.unbiased θ hθ j]

lemma centered_combo_memLp (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p}
    (hθ : θ ∈ M.Θ) :
    MemLp (fun x => ∑ j, a j * (E.T x j - θ j)) 2 (M.prodLaw n θ) := by
  have hsum := memLp_finset_sum (μ := M.prodLaw n θ) (p := 2)
    (s := (Finset.univ : Finset (Fin p)))
    (f := fun j x => a j * (E.T x j - θ j))
    (fun j _ => ((E.T_memLp θ hθ j).sub (memLp_const (θ j))).const_mul (a j))
  simpa using hsum

lemma integral_combo_mul_scoreSumProd (E : HKRegularEstimator M n) (a b : Vec p)
    {θ : Vec p} (hθ : θ ∈ M.Θ) :
    ∫ x, combo E a x * M.scoreSumProd n b θ x ∂(M.prodLaw n θ) =
      ∫ x, (∑ j, a j * (E.T x j - θ j)) * M.scoreSumProd n b θ x ∂(M.prodLaw n θ) := by
  let S : (Fin n → Vec d) → ℝ := M.scoreSumProd n b θ
  let Fc : (Fin n → Vec d) → ℝ := fun x => ∑ j, a j * (E.T x j - θ j)
  have hS_mem : MemLp S 2 (M.prodLaw n θ) := M.scoreSumProd_memLp hθ b
  have hS_int : Integrable S (M.prodLaw n θ) := hS_mem.integrable (by norm_num)
  have hFc_mem : MemLp Fc 2 (M.prodLaw n θ) := centered_combo_memLp E a hθ
  have hFcS_int : Integrable (fun x => Fc x * S x) (M.prodLaw n θ) :=
    hFc_mem.integrable_mul hS_mem
  have hcS_int : Integrable (fun x => (a ⬝ᵥ θ) * S x) (M.prodLaw n θ) :=
    hS_int.const_mul (a ⬝ᵥ θ)
  have hcomb : ∀ x, combo E a x = Fc x + a ⬝ᵥ θ := by
    intro x
    calc
      combo E a x = ∑ j, a j * E.T x j := rfl
      _ = ∑ j, (a j * (E.T x j - θ j) + a j * θ j) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
      _ = (∑ j, a j * (E.T x j - θ j)) + ∑ j, a j * θ j := Finset.sum_add_distrib
      _ = Fc x + a ⬝ᵥ θ := rfl
  have hpoint : ∀ x, combo E a x * S x = Fc x * S x + (a ⬝ᵥ θ) * S x := by
    intro x
    rw [hcomb x]
    ring
  calc
    ∫ x, combo E a x * S x ∂(M.prodLaw n θ)
        = ∫ x, (Fc x * S x + (a ⬝ᵥ θ) * S x) ∂(M.prodLaw n θ) :=
            integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ x, Fc x * S x ∂(M.prodLaw n θ) + ∫ x, (a ⬝ᵥ θ) * S x ∂(M.prodLaw n θ) :=
            integral_add hFcS_int hcS_int
    _ = ∫ x, Fc x * S x ∂(M.prodLaw n θ) + (a ⬝ᵥ θ) * ∫ x, S x ∂(M.prodLaw n θ) := by
            rw [integral_const_mul]
    _ = ∫ x, Fc x * S x ∂(M.prodLaw n θ) := by
            rw [show ∫ x, S x ∂(M.prodLaw n θ) = 0 from M.integral_scoreSumProd hθ b,
              mul_zero, add_zero]

lemma comboGrad_sq_integral (E : HKRegularEstimator M n) (a : Vec p) {θ : Vec p}
    (hθ : θ ∈ M.Θ) :
    ∫ x, (∑ i, sqNorm (comboGrad E a x i)) ∂(M.prodLaw n θ) =
      a ⬝ᵥ (sensitivityMatrix M E.DT θ *ᵥ a) := by
  have h := sensitivity_quad_eq_integral M E.DT E.DT_memLp hθ a
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [sqNorm, comboGrad]

end Combo

end HKRegularEstimator

/-- The key quadratic inequality obtained in the proof of Theorem 3.13 for fixed
directions `a` and `b`. -/
theorem key_inequality {d p n : ℕ} {lam : ℝ}
    (M : HKRegularModel d p lam)
    (hphi_cont : ContinuousOn M.phiGram M.Θ)
    (hjac_cont : ContinuousOn M.jacGram M.Θ)
    (hn : 0 < n)
    (E : HKRegularEstimator M n)
    {θ : Vec p} (hθ : θ ∈ M.Θ)
    (a b : Vec p) :
    (a ⬝ᵥ b) ^ 2 ≤
      (a ⬝ᵥ ((lam • HKRegularEstimator.varianceMatrix M E.T θ +
          (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT θ) *ᵥ a)) *
        ((n : ℝ) * (b ⬝ᵥ (M.information θ *ᵥ b))) := by
  obtain ⟨ε, hεpos, hpath⟩ := exists_pos_path_in_open M.hΘ hθ b
  let F : (Fin n → Vec d) → ℝ := HKRegularEstimator.combo E a
  let G : (Fin n → Vec d) → Fin n → Vec d := HKRegularEstimator.comboGrad E a
  have hF_lip : LocallyLipschitz F := HKRegularEstimator.combo_locallyLipschitz E a
  have hF_grad : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasPartialGrads F G
      (Measure.pi fun _ : Fin n => M.μ (θ + t • b)) := by
    intro t ht
    simpa [F, G, HKRegularModel.prodLaw] using
      HKRegularEstimator.combo_hasPartialGrads E a (hpath t ht)
  have hF_memLp : ∀ t ∈ Set.Icc (0 : ℝ) ε, MemLp F 2
      (Measure.pi fun _ : Fin n => M.μ (θ + t • b)) := by
    intro t ht
    simpa [F, HKRegularModel.prodLaw] using
      HKRegularEstimator.combo_memLp E a (hpath t ht)
  have hG_memLp : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ i c,
      MemLp (fun x => G x i c) 2 (Measure.pi fun _ : Fin n => M.μ (θ + t • b)) := by
    intro t ht i c
    simpa [G, HKRegularModel.prodLaw] using
      HKRegularEstimator.comboGrad_memLp E a (hpath t ht) i c
  have hae_deriv :=
    M.path_identity n hn θ hθ b ε hεpos hpath F G hF_lip hF_grad hF_memLp hG_memLp
  have hderiv_all : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ => ∫ x : Fin n → Vec d, F x
          ∂(Measure.pi fun _ : Fin n => M.μ (θ + s • b))) (a ⬝ᵥ b) t := by
    intro t ht
    have hevent : (fun s : ℝ => ∫ x : Fin n → Vec d, F x
          ∂(Measure.pi fun _ : Fin n => M.μ (θ + s • b)))
        =ᶠ[𝓝 t] (fun s : ℝ => a ⬝ᵥ (θ + s • b)) := by
      have hmem : Set.Ioo (0 : ℝ) ε ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      filter_upwards [hmem] with s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) ε := ⟨hs.1.le, hs.2.le⟩
      have hθs : θ + s • b ∈ M.Θ := hpath s hsIcc
      have h := HKRegularEstimator.integral_combo E a hθs
      simpa [F, HKRegularModel.prodLaw] using h
    have hlin : HasDerivAt (fun s : ℝ => a ⬝ᵥ (θ + s • b)) (a ⬝ᵥ b) t := by
      have hrewrite : (fun s : ℝ => a ⬝ᵥ (θ + s • b)) =
          fun s : ℝ => (a ⬝ᵥ θ) + (a ⬝ᵥ b) * s := by
        funext s
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ j, a j * (θ j + s * b j) = ∑ j, (a j * θ j + (a j * b j) * s) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
          _ = (∑ j, a j * θ j) + ∑ j, (a j * b j) * s := Finset.sum_add_distrib
          _ = (∑ j, a j * θ j) + (∑ j, a j * b j) * s := by rw [Finset.sum_mul]
      rw [hrewrite]
      exact (hasDerivAt_const_mul (a ⬝ᵥ b)).const_add (a ⬝ᵥ θ)
    exact hlin.congr_of_eventuallyEq hevent
  have h_ae_identity :
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)),
        a ⬝ᵥ b = (1 - lam) * (∫ x, (∑ i, dot (G x i)
            (directionalScoreGradient M.Dφ b (θ + t • b) (x i)))
            ∂(M.prodLaw n (θ + t • b))) +
          lam * (∫ x, F x * (M.scoreSumProd n b (θ + t • b) x)
            ∂(M.prodLaw n (θ + t • b))) := by
    have hmem_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)),
        t ∈ Set.Ioo (0 : ℝ) ε :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_deriv, hmem_ae] with t hderiv ht
    have h1 := hderiv.unique (hderiv_all t ht)
    simpa [HKRegularModel.prodLaw, HKRegularModel.scoreSumProd] using h1.symm
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      ((1 - lam) * (∫ x, (∑ i, dot (G x i)
            (directionalScoreGradient M.Dφ b (θ + t • b) (x i)))
            ∂(M.prodLaw n (θ + t • b))) +
          lam * (∫ x, F x * (M.scoreSumProd n b (θ + t • b) x)
            ∂(M.prodLaw n (θ + t • b)))) ^ 2 ≤
        (a ⬝ᵥ ((lam • HKRegularEstimator.varianceMatrix M E.T (θ + t • b) +
            (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT (θ + t • b)) *ᵥ a)) *
          ((n : ℝ) * (b ⬝ᵥ (M.information (θ + t • b) *ᵥ b))) := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) ε := ⟨ht.1.le, ht.2.le⟩
    have hθt : θ + t • b ∈ M.Θ := hpath t htIcc
    let θt := θ + t • b
    let Xgrad : ℝ := ∫ x, (∑ i, dot (G x i)
        (directionalScoreGradient M.Dφ b θt (x i))) ∂(M.prodLaw n θt)
    let Yfun : ℝ := ∫ x, F x * (M.scoreSumProd n b θt x) ∂(M.prodLaw n θt)
    have hY : Yfun ^ 2 ≤
        (a ⬝ᵥ (HKRegularEstimator.varianceMatrix M E.T θt *ᵥ a)) *
          ((n : ℝ) * (b ⬝ᵥ (M.phiGram θt *ᵥ b))) := by
      have hY_eq : Yfun = ∫ x, (∑ j, a j * (E.T x j - θt j)) *
          M.scoreSumProd n b θt x ∂(M.prodLaw n θt) := by
        simpa [Yfun, F, HKRegularEstimator.combo] using
          HKRegularEstimator.integral_combo_mul_scoreSumProd E a b hθt
      rw [hY_eq]
      have hFc_mem : MemLp (fun x : Fin n → Vec d =>
          ∑ j, a j * (E.T x j - θt j)) 2 (M.prodLaw n θt) :=
        HKRegularEstimator.centered_combo_memLp E a hθt
      have hS_mem : MemLp (M.scoreSumProd n b θt) 2 (M.prodLaw n θt) :=
        M.scoreSumProd_memLp (n := n) hθt b
      have hcs := integral_mul_sq_le_sq hFc_mem hS_mem
      have hvar := HKRegularEstimator.variance_quad_eq_integral M E.T E.T_memLp hθt a
      have hsc := M.integral_scoreSumProd_sq (n := n) hθt b
      dsimp only [θt] at hcs ⊢
      rw [hvar, ← hsc]
      exact hcs
    have hX : Xgrad ^ 2 ≤
        (a ⬝ᵥ (HKRegularEstimator.sensitivityMatrix M E.DT θt *ᵥ a)) *
          ((n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b))) := by
      haveI : IsProbabilityMeasure (M.μ θt) := M.prob θt
      let H : (Fin n → Vec d) → Fin n → Vec d :=
        fun x i => directionalScoreGradient M.Dφ b θt (x i)
      have hG_mem : ∀ i c, MemLp (fun x => G x i c) 2 (M.prodLaw n θt) :=
        fun i c => HKRegularEstimator.comboGrad_memLp E a hθt i c
      have hH_mem : ∀ i c, MemLp (fun x => H x i c) 2 (M.prodLaw n θt) := by
        intro i c
        exact memLp_eval_pi i (M.directionalScoreGradient_memLp hθt b c)
      have hcs := integral_pair_dot_sq_le_sq hG_mem hH_mem
      have hfac1 : (∫ x, (∑ i, sqNorm (G x i)) ∂(M.prodLaw n θt)) =
          a ⬝ᵥ (HKRegularEstimator.sensitivityMatrix M E.DT θt *ᵥ a) :=
        HKRegularEstimator.comboGrad_sq_integral E a hθt
      have hfac2 : (∫ x, (∑ i, sqNorm (H x i)) ∂(M.prodLaw n θt)) =
          (n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b)) := by
        have hfun : (fun x : Fin n → Vec d => ∑ i, sqNorm (H x i)) =
            M.directionalScoreSqProd n b θt := by
          funext x
          simp only [H, sqNorm, HKRegularModel.directionalScoreSqProd]
        rw [hfun]
        exact M.integral_directionalScoreSqProd (n := n) hθt b
      rw [hfac1, hfac2] at hcs
      simpa [Xgrad, H] using hcs
    have hVar_nonneg : 0 ≤ a ⬝ᵥ (HKRegularEstimator.varianceMatrix M E.T θt *ᵥ a) := by
      have hstar : star a = a := by simp
      have h := (HKRegularEstimator.varianceMatrix_posSemidef M E.T E.T_memLp hθt).dotProduct_mulVec_nonneg a
      rw [hstar] at h
      exact h
    have hSen_nonneg : 0 ≤ a ⬝ᵥ (HKRegularEstimator.sensitivityMatrix M E.DT θt *ᵥ a) := by
      have hstar : star a = a := by simp
      have h := (HKRegularEstimator.sensitivityMatrix_posSemidef M E.DT E.DT_memLp hθt).dotProduct_mulVec_nonneg a
      rw [hstar] at h
      exact h
    have hPhi_nonneg : 0 ≤ b ⬝ᵥ (M.phiGram θt *ᵥ b) := by
      have hstar : star b = b := by simp
      have h := (M.phiGram_posSemidef hθt).dotProduct_mulVec_nonneg b
      rw [hstar] at h
      exact h
    have hJac_nonneg : 0 ≤ b ⬝ᵥ (M.jacGram θt *ᵥ b) := by
      have hstar : star b = b := by simp
      have h := (M.jacGram_posSemidef hθt).dotProduct_mulVec_nonneg b
      rw [hstar] at h
      exact h
    have hB_nonneg : 0 ≤ (n : ℝ) * (b ⬝ᵥ (M.phiGram θt *ᵥ b)) :=
      mul_nonneg (Nat.cast_nonneg n) hPhi_nonneg
    have hD_nonneg : 0 ≤ (n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b)) :=
      mul_nonneg (Nat.cast_nonneg n) hJac_nonneg
    have hw := weighted_cauchy_algebra (lam := lam) (a := Yfun) (c := Xgrad)
      (A := a ⬝ᵥ (HKRegularEstimator.varianceMatrix M E.T θt *ᵥ a))
      (B := (n : ℝ) * (b ⬝ᵥ (M.phiGram θt *ᵥ b)))
      (C := a ⬝ᵥ (HKRegularEstimator.sensitivityMatrix M E.DT θt *ᵥ a))
      (D := (n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b)))
      M.hlam0 (by linarith [M.hlam1]) hVar_nonneg hB_nonneg hSen_nonneg hD_nonneg hY hX
    have hleft : lam * Yfun + (1 - lam) * Xgrad =
        (1 - lam) * Xgrad + lam * Yfun := by ring
    have hright1 : lam * (a ⬝ᵥ (HKRegularEstimator.varianceMatrix M E.T θt *ᵥ a)) +
          (1 - lam) * (a ⬝ᵥ (HKRegularEstimator.sensitivityMatrix M E.DT θt *ᵥ a)) =
        a ⬝ᵥ ((lam • HKRegularEstimator.varianceMatrix M E.T θt +
          (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT θt) *ᵥ a) := by
      rw [dotProduct_linComb_mulVec]
    have hright2 : lam * ((n : ℝ) * (b ⬝ᵥ (M.phiGram θt *ᵥ b))) +
          (1 - lam) * ((n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b))) =
        (n : ℝ) * (b ⬝ᵥ (M.information θt *ᵥ b)) := by
      have hjoin : lam * (b ⬝ᵥ (M.phiGram θt *ᵥ b)) +
          (1 - lam) * (b ⬝ᵥ (M.jacGram θt *ᵥ b)) =
          b ⬝ᵥ (M.information θt *ᵥ b) := by
        rw [← dotProduct_linComb_mulVec]
        rfl
      calc
        lam * ((n : ℝ) * (b ⬝ᵥ (M.phiGram θt *ᵥ b))) +
            (1 - lam) * ((n : ℝ) * (b ⬝ᵥ (M.jacGram θt *ᵥ b)))
            = (n : ℝ) * (lam * (b ⬝ᵥ (M.phiGram θt *ᵥ b)) +
                (1 - lam) * (b ⬝ᵥ (M.jacGram θt *ᵥ b))) := by ring
        _ = (n : ℝ) * (b ⬝ᵥ (M.information θt *ᵥ b)) := by rw [hjoin]
    have hw' := hw
    rw [hleft, hright1, hright2] at hw'
    simpa [Xgrad, Yfun, θt] using hw'
  have h_ae_ineq : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)),
      (a ⬝ᵥ b) ^ 2 ≤
        (a ⬝ᵥ ((lam • HKRegularEstimator.varianceMatrix M E.T (θ + t • b) +
            (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT (θ + t • b)) *ᵥ a)) *
          ((n : ℝ) * (b ⬝ᵥ (M.information (θ + t • b) *ᵥ b))) := by
    have hmem_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ε)),
        t ∈ Set.Ioo (0 : ℝ) ε :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [h_ae_identity, hmem_ae] with t hid ht
    rw [hid]
    exact hpointwise t ht
  obtain ⟨tseq, htend, htspec⟩ := exists_seq_ae_Ioo hεpos h_ae_ineq
  let fVarSen : Vec p → ℝ := fun θ' =>
    a ⬝ᵥ ((lam • HKRegularEstimator.varianceMatrix M E.T θ' +
      (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT θ') *ᵥ a)
  let fInfo : Vec p → ℝ := fun θ' =>
    (n : ℝ) * (b ⬝ᵥ (M.information θ' *ᵥ b))
  have hVarSen_cont : ContinuousOn (fun θ' => lam • HKRegularEstimator.varianceMatrix M E.T θ' +
      (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT θ') M.Θ :=
    (continuousOn_const.smul E.var_continuous).add (continuousOn_const.smul E.sen_continuous)
  have hfVarSen_cont : ContinuousOn fVarSen M.Θ := continuousOn_quadForm hVarSen_cont a
  have hInfo_cont : ContinuousOn M.information M.Θ := by
    unfold HKRegularModel.information
    exact (continuousOn_const.smul hphi_cont).add (continuousOn_const.smul hjac_cont)
  have hfInfo_cont : ContinuousOn fInfo M.Θ :=
    continuousOn_const.mul (continuousOn_quadForm hInfo_cont b)
  have hθseq_tend : Tendsto (fun k => θ + tseq k • b) atTop (𝓝 θ) := by
    have hcont : Continuous (fun s : ℝ => θ + s • b) := by fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have := ht.comp htend
    simpa using this
  have hfVarSen_tend : Tendsto (fun k => fVarSen (θ + tseq k • b)) atTop (𝓝 (fVarSen θ)) :=
    (hfVarSen_cont.continuousAt (M.hΘ.mem_nhds hθ)).tendsto.comp hθseq_tend
  have hfInfo_tend : Tendsto (fun k => fInfo (θ + tseq k • b)) atTop (𝓝 (fInfo θ)) :=
    (hfInfo_cont.continuousAt (M.hΘ.mem_nhds hθ)).tendsto.comp hθseq_tend
  have hprod_tend : Tendsto (fun k => fVarSen (θ + tseq k • b) * fInfo (θ + tseq k • b))
      atTop (𝓝 (fVarSen θ * fInfo θ)) := hfVarSen_tend.mul hfInfo_tend
  have hconst_tend : Tendsto (fun _ : ℕ => (a ⬝ᵥ b) ^ 2) atTop (𝓝 ((a ⬝ᵥ b) ^ 2)) :=
    tendsto_const_nhds
  have hle_all : ∀ k, (a ⬝ᵥ b) ^ 2 ≤
      fVarSen (θ + tseq k • b) * fInfo (θ + tseq k • b) := by
    intro k
    exact (htspec k).2.2
  have hfinal := le_of_tendsto_of_tendsto hconst_tend hprod_tend (Eventually.of_forall hle_all)
  simpa [fVarSen, fInfo] using hfinal

/-- Theorem 3.13 (Hellinger--Kantorovich Cramér--Rao lower bound). -/
theorem theorem_3_13 {d p : ℕ} {lam : ℝ}
    (M : HKRegularModel d p lam)
    (hphi_cont : ContinuousOn M.phiGram M.Θ)
    (hjac_cont : ContinuousOn M.jacGram M.Θ)
    {n : ℕ} (hn : 0 < n)
    (E : HKRegularEstimator M n)
    {θ : Vec p} (hθ : θ ∈ M.Θ) (hdet : IsUnit (M.information θ).det) :
    (lam • HKRegularEstimator.varianceMatrix M E.T θ +
        (1 - lam) • HKRegularEstimator.sensitivityMatrix M E.DT θ -
        (1 / (n : ℝ)) • (M.information θ)⁻¹).PosSemidef ∧
    (0 < lam → lam < 1 →
      ((1 / (n : ℝ)) • M.V θ -
          HKRegularEstimator.varianceMatrix M E.T θ).PosSemidef →
        (HKRegularEstimator.sensitivityMatrix M E.DT θ -
          (1 / (n : ℝ)) • M.S θ).PosSemidef) ∧
    (0 < lam → lam < 1 →
      ((1 / (n : ℝ)) • M.S θ -
          HKRegularEstimator.sensitivityMatrix M E.DT θ).PosSemidef →
        (HKRegularEstimator.varianceMatrix M E.T θ -
          (1 / (n : ℝ)) • M.V θ).PosSemidef) := by
  let Var := HKRegularEstimator.varianceMatrix M E.T θ
  let Sen := HKRegularEstimator.sensitivityMatrix M E.DT θ
  let Iinv := (M.information θ)⁻¹
  let c : ℝ := 1 / (n : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_nonneg : 0 ≤ c := by positivity
  have hquad : ∀ a : Vec p,
      c * (a ⬝ᵥ (Iinv *ᵥ a)) ≤ a ⬝ᵥ ((lam • Var + (1 - lam) • Sen) *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp
    · let b := Iinv *ᵥ a
      have hkey := key_inequality M hphi_cont hjac_cont hn E hθ a b
      have hmul : M.information θ *ᵥ b = a := by
        calc
          M.information θ *ᵥ b = (M.information θ * Iinv) *ᵥ a := by
                unfold b
                rw [Matrix.mulVec_mulVec]
          _ = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ a := by
                rw [Matrix.mul_nonsing_inv _ hdet]
          _ = a := Matrix.one_mulVec a
      have hq_eq : b ⬝ᵥ (M.information θ *ᵥ b) = a ⬝ᵥ (Iinv *ᵥ a) := by
        rw [hmul, dotProduct_comm]
      have hab_eq : a ⬝ᵥ b = a ⬝ᵥ (Iinv *ᵥ a) := rfl
      rw [hq_eq, hab_eq] at hkey
      set q : ℝ := a ⬝ᵥ (Iinv *ᵥ a) with hq_def
      have hqpos : 0 < q := by
        have := psd_inv_dot_pos (M.information_posSemidef hθ) hdet ha
        simpa [q] using this
      have hle' : q ≤ (n : ℝ) * (a ⬝ᵥ ((lam • Var + (1 - lam) • Sen) *ᵥ a)) := by
        have h' : q * q ≤ ((n : ℝ) * (a ⬝ᵥ ((lam • Var + (1 - lam) • Sen) *ᵥ a))) * q := by
          nlinarith [hkey]
        exact le_of_mul_le_mul_right h' hqpos
      have hcq : c * q = q / (n : ℝ) := by
        simp [c, div_eq_inv_mul]
      rw [hcq, div_le_iff₀ hnpos]
      simpa [mul_comm, q] using hle'
  have hmainPSD : (lam • Var + (1 - lam) • Sen - c • Iinv).PosSemidef := by
    have hVarPSD : Var.PosSemidef :=
      HKRegularEstimator.varianceMatrix_posSemidef M E.T E.T_memLp hθ
    have hSenPSD : Sen.PosSemidef :=
      HKRegularEstimator.sensitivityMatrix_posSemidef M E.DT E.DT_memLp hθ
    have hIinvPSD : Iinv.PosSemidef := Matrix.PosSemidef.inv (M.information_posSemidef hθ)
    have hA_herm : (lam • Var + (1 - lam) • Sen).IsHermitian :=
      ((hVarPSD.smul M.hlam0).add (hSenPSD.smul (by linarith [M.hlam1]))).1
    have hcIinv_herm : (c • Iinv).IsHermitian := (hIinvPSD.smul hc_nonneg).1
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA_herm.sub hcIinv_herm) ?_
    intro a
    have hstar : star a = a := by simp
    rw [hstar]
    have hdiff : a ⬝ᵥ ((lam • Var + (1 - lam) • Sen - c • Iinv) *ᵥ a) =
        a ⬝ᵥ ((lam • Var + (1 - lam) • Sen) *ᵥ a) - c * (a ⬝ᵥ (Iinv *ᵥ a)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      simp [smul_eq_mul]
    rw [hdiff]
    linarith [hquad a]
  have himp1 : 0 < lam → lam < 1 →
      ((1 / (n : ℝ)) • M.V θ - Var).PosSemidef → (Sen - (1 / (n : ℝ)) • M.S θ).PosSemidef := by
    intro hlam0 hlam1 hVarVS
    let R := Var - c • M.V θ
    let T := Sen - c • M.S θ
    have hEq : lam • R + (1 - lam) • T = lam • Var + (1 - lam) • Sen - c • Iinv := by
      dsimp only [R, T, Iinv]
      rw [← M.weighted_V_S θ hdet]
      module
    have hmain' : (lam • R + (1 - lam) • T).PosSemidef := by
      rw [hEq]
      exact hmainPSD
    have hnegR : (-R).PosSemidef := by
      simpa [R, c, neg_sub] using hVarVS
    have hsum : ((lam • R + (1 - lam) • T) + lam • (-R)).PosSemidef :=
      hmain'.add (hnegR.smul hlam0.le)
    have hsum_eq : ((lam • R + (1 - lam) • T) + lam • (-R)) = (1 - lam) • T := by
      simp only [smul_neg]
      abel
    rw [hsum_eq] at hsum
    have hpos : 0 < 1 - lam := by linarith
    have hT_eq : T = (1 - lam)⁻¹ • ((1 - lam) • T) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
    change T.PosSemidef
    rw [hT_eq]
    exact hsum.smul (inv_nonneg.mpr hpos.le)
  have himp2 : 0 < lam → lam < 1 →
      ((1 / (n : ℝ)) • M.S θ - Sen).PosSemidef → (Var - (1 / (n : ℝ)) • M.V θ).PosSemidef := by
    intro hlam0 hlam1 hSenVS
    let R := Var - c • M.V θ
    let T := Sen - c • M.S θ
    have hEq : lam • R + (1 - lam) • T = lam • Var + (1 - lam) • Sen - c • Iinv := by
      dsimp only [R, T, Iinv]
      rw [← M.weighted_V_S θ hdet]
      module
    have hmain' : (lam • R + (1 - lam) • T).PosSemidef := by
      rw [hEq]
      exact hmainPSD
    have hnegT : (-T).PosSemidef := by
      simpa [T, c, neg_sub] using hSenVS
    have hsum : ((lam • R + (1 - lam) • T) + (1 - lam) • (-T)).PosSemidef :=
      hmain'.add (hnegT.smul (by linarith : 0 ≤ 1 - lam))
    have hsum_eq : ((lam • R + (1 - lam) • T) + (1 - lam) • (-T)) = lam • R := by
      simp only [smul_neg]
      abel
    rw [hsum_eq] at hsum
    have hR_eq : R = lam⁻¹ • (lam • R) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hlam0), one_smul]
    change R.PosSemidef
    rw [hR_eq]
    exact hsum.smul (inv_nonneg.mpr hlam0.le)
  exact ⟨by simpa [Var, Sen, Iinv, c] using hmainPSD,
    fun h0 h1 => by simpa [Var, Sen, c] using himp1 h0 h1,
    fun h0 h1 => by simpa [Var, Sen, c] using himp2 h0 h1⟩

end HKCramerRao

#print axioms HKCramerRao.theorem_3_13
