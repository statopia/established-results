import MediationMatrix
import MediationProb

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix InnerProductSpace

noncomputable section
namespace Mediation

/-- An isotropic linear image of a standard Gaussian vector has independent normal coordinates.
    The proof uses the joint characteristic function, not a conditional-law assumption. -/
lemma gaussian_rows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) {s : ℝ} (hs : 0 ≤ s) (hA : A * Aᵀ = s • 1) :
    (stdGaussian ι).map (fun x => A *ᵥ x) =
      Measure.pi (fun _ : κ => gaussianReal 0 s.toNNReal) := by
  have hm : Measurable (fun x : ι → ℝ => A *ᵥ x) := by
    apply measurable_pi_lambda
    intro k
    simp only [mulVec, dotProduct]
    fun_prop
  let ν := (stdGaussian ι).map (fun x => A *ᵥ x)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply (charFun_eq_pi_iff (ν := ν)).mp
  intro t
  change charFun (Measure.map (⇑(MeasurableEquiv.toLp 2 (κ → ℝ))) ((stdGaussian ι).map (fun x => A *ᵥ x))) t = _
  rw [Measure.map_map (MeasurableEquiv.toLp 2 _).measurable hm, charFun_apply]
  rw [integral_map ((MeasurableEquiv.toLp 2 _).measurable.comp hm).aemeasurable (by fun_prop)]
  have hcf : (∫ x, Complex.exp (⟪(MeasurableEquiv.toLp 2 (κ → ℝ)) (A *ᵥ x), t⟫_ℝ * Complex.I) ∂stdGaussian ι) =
      cf (stdGaussian ι) (fun x => ∑ i, (WithLp.ofLp t ᵥ* A) i * x i) 1 := by
    apply integral_congr_ae
    filter_upwards with x
    unfold cexpR
    simp only [one_mul, PiLp.inner_apply, MeasurableEquiv.coe_toLp, WithLp.toLp_ofLp]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [mul_comm (t.ofLp _) ((A *ᵥ x) _)]
    exact_mod_cast (show (∑ j, (A *ᵥ x) j * t j) = ∑ i, (WithLp.ofLp t ᵥ* A) i * x i by
      change (A *ᵥ x) ⬝ᵥ WithLp.ofLp t = (WithLp.ofLp t ᵥ* A) ⬝ᵥ x
      rw [dotProduct_comm, dotProduct_mulVec])
  simp only [Function.comp_apply]
  rw [hcf, cf_linear_stdGaussian]
  have hsq : (∑ i, ((WithLp.ofLp t ᵥ* A) i)^2) = s * ∑ j, (t j)^2 := by
    simp_rw [pow_two]
    change (WithLp.ofLp t ᵥ* A) ⬝ᵥ (WithLp.ofLp t ᵥ* A) = s * (WithLp.ofLp t ⬝ᵥ WithLp.ofLp t)
    have hh := vecMul_transpose Aᵀ (WithLp.ofLp t)
    rw [transpose_transpose] at hh
    nth_rw 2 [hh]
    rw [dotProduct_mulVec, vecMul_vecMul, hA, vecMul_smul, vecMul_one, smul_dotProduct]
    rfl
  rw [hsq]
  simp only [charFun_gaussianReal, normalCF, Real.toNNReal_of_nonneg hs, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, one_pow, neg_mul, one_mul]
  rw [Finset.mul_sum, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

lemma gaussian_rows_scaled {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) {s : ℝ} (hs : 0 ≤ s) (hA : A * Aᵀ = s • 1) :
    (stdGaussian ι).map (fun x => A *ᵥ x) =
      (stdGaussian κ).map (fun x => Real.sqrt s • x) := by
  rw [gaussian_rows A hs hA]
  let D : Matrix κ κ ℝ := Real.sqrt s • 1
  have hD : D * Dᵀ = s • 1 := by
    simp [D, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs]
  have h := gaussian_rows D hs hD
  simpa [D, smul_mulVec] using h.symm

lemma gaussian_map_matrix {r n p : ℕ} (U : Mat n r) (hU : Uᵀ * U = 1) :
    (stdMatrix n p).map (fun E => Uᵀ * E) = stdMatrix r p := by
  let A : Matrix (Fin r × Fin p) (Fin n × Fin p) ℝ :=
    fun j i => if j.2 = i.2 then U i.1 j.1 else 0
  have hA : A * Aᵀ = 1 := by
    ext ⟨j,k⟩ ⟨j',k'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Fintype.sum_prod_type]
    by_cases h : k = k'
    · subst k'
      simp only [← ite_mul, zero_mul, mul_ite, mul_zero, ite_self]
      have hh := congrFun (congrFun hU j) j'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq] using hh
    · have hzero (i : Fin n) :
          (∑ l : Fin p, (if k = l then U i j else 0) *
            (if k' = l then U i j' else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases hkl : k = l
        · have h' : k' ≠ l := by intro h'; exact h (hkl.trans h'.symm)
          simp [hkl,h']
        · simp [hkl]
      simp [hzero, Matrix.one_apply, h]
  have hmap := gaussian_rows A (s := 1) (by norm_num) (by simpa using hA)
  have hcurr (a b : ℕ) : Measurable (fun x : Fin a × Fin b → ℝ => (fun i j => x (i,j)) : _ → Mat a b) :=
    measurable_mat_mk (fun i j => measurable_pi_apply (i,j))
  have hmul : Measurable (fun E : Mat n p => Uᵀ * E) :=
    measurable_mat_mul.comp (measurable_const.prodMk measurable_id)
  have hAmeas : Measurable (fun x : Fin n × Fin p → ℝ => A *ᵥ x) := by
    apply measurable_pi_lambda
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hmap' : (stdGaussian (Fin n × Fin p)).map (fun x => A *ᵥ x) =
      stdGaussian (Fin r × Fin p) := by simpa [stdGaussian] using hmap
  unfold stdMatrix
  rw [Measure.map_map hmul (hcurr _ _), ← hmap', Measure.map_map (hcurr _ _) hAmeas]
  congr 1
  funext x i j
  simp [Function.comp_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, A, Fintype.sum_prod_type]

/-- Projection of a Gaussian vector along a unit orthonormal frame. -/
lemma gaussian_project_vec {r n : ℕ} (U : Mat n r) (hU : Uᵀ * U = 1) :
    (stdGaussian (Fin n)).map (fun d => Uᵀ *ᵥ d) = stdGaussian (Fin r) := by
  simpa [stdGaussian] using gaussian_rows Uᵀ (s := 1) (by norm_num) (by simpa using hU)

/-- Conditional OLS noise is an isotropic Gaussian vector. -/
lemma gaussian_ols_noise {n p : ℕ} (w : Vec n) :
    (stdMatrix n p).map (fun E => Eᵀ *ᵥ w) =
      (stdGaussian (Fin p)).map (fun x => Real.sqrt (sqnorm w) • x) := by
  let A : Matrix (Fin p) (Fin n × Fin p) ℝ := fun j i => if j = i.2 then w i.1 else 0
  have hA : A * Aᵀ = sqnorm w • 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Fintype.sum_prod_type]
    by_cases h : i = j
    · subst j
      simp [sqnorm, dotProduct, Matrix.one_apply]
    · have hzero (k : Fin n) :
          (∑ l : Fin p, (if i = l then w k else 0) *
            (if j = l then w k else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases hi : i = l
        · have hj : j ≠ l := by intro hj; exact h (hi.trans hj.symm)
          simp [hi,hj]
        · simp [hi]
      simp [hzero, Matrix.one_apply, h]
  have hl := gaussian_rows_scaled A (sqnorm_nonneg w) hA
  unfold stdMatrix
  rw [Measure.map_map]
  · convert hl using 2
    funext x j
    simp [Function.comp_def, Matrix.mulVec, dotProduct, A, Fintype.sum_prod_type, mul_comm]
  · exact measurable_mulVec.comp (measurable_mat_transpose.prodMk measurable_const)
  · exact measurable_mat_mk (fun i j => measurable_pi_apply (i,j))

end Mediation
