import MediationBase

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

lemma measurable_mat_apply {n p : ℕ} (i : Fin n) (j : Fin p) :
    Measurable (fun A : Mat n p => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_mat_mk {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {A : Ω → Mat n p} (h : ∀ i j, Measurable (fun x => A x i j)) : Measurable A :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i j

@[fun_prop] lemma measurable_mat_mul {n p q : ℕ} :
    Measurable (fun z : Mat n p × Mat p q => z.1 * z.2) := by
  apply measurable_mat_mk
  intro i j
  simp only [Matrix.mul_apply]
  fun_prop

@[fun_prop] lemma measurable_mat_transpose {n p : ℕ} :
    Measurable (fun A : Mat n p => Aᵀ) := by
  apply measurable_mat_mk
  intro i j
  exact measurable_mat_apply j i

@[fun_prop] lemma measurable_mat_smul {n p : ℕ} :
    Measurable (fun z : ℝ × Mat n p => z.1 • z.2) := by
  apply measurable_mat_mk
  intro i j
  change Measurable (fun z : ℝ × Mat n p => z.1 * z.2 i j)
  fun_prop

@[fun_prop] lemma measurable_mat_add {n p : ℕ} :
    Measurable (fun z : Mat n p × Mat n p => z.1 + z.2) := by
  apply measurable_mat_mk
  intro i j
  change Measurable (fun z : Mat n p × Mat n p => z.1 i j + z.2 i j)
  fun_prop

@[fun_prop] lemma measurable_mat_sub {n p : ℕ} :
    Measurable (fun z : Mat n p × Mat n p => z.1 - z.2) := by
  apply measurable_mat_mk
  intro i j
  change Measurable (fun z : Mat n p × Mat n p => z.1 i j - z.2 i j)
  fun_prop

@[fun_prop] lemma measurable_mat_inv {p : ℕ} : Measurable (fun A : Mat p p => A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact measurable_mat_smul.comp ((continuous_id.matrix_det.measurable.inv).prodMk
    continuous_id.matrix_adjugate.measurable)

@[fun_prop] lemma measurable_mulVec {n p : ℕ} :
    Measurable (fun z : Mat n p × Vec p => z.1 *ᵥ z.2) := by
  apply measurable_pi_lambda
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

@[fun_prop] lemma measurable_dotProduct {p : ℕ} :
    Measurable (fun z : Vec p × Vec p => z.1 ⬝ᵥ z.2) := by
  simp only [dotProduct]
  fun_prop

@[fun_prop] lemma measurable_trace {p : ℕ} :
    Measurable (fun A : Mat p p => A.trace) := by
  simp only [Matrix.trace, Matrix.diag]
  fun_prop

@[fun_prop] lemma measurable_gram {n p : ℕ} : Measurable (gram : Mat n p → _) := by
  unfold gram
  exact measurable_mat_mul.comp (measurable_mat_transpose.prodMk measurable_id)

@[fun_prop] lemma measurable_sampleGram {n p : ℕ} : Measurable (sampleGram : Mat n p → _) := by
  unfold sampleGram
  exact measurable_mat_smul.comp (measurable_const.prodMk measurable_gram)

@[fun_prop] lemma measurable_resolvent {p : ℕ} (κ : ℝ) :
    Measurable (fun S : Mat p p => resolvent S κ) := by
  unfold resolvent
  exact measurable_mat_inv.comp (measurable_mat_add.comp (measurable_id.prodMk measurable_const))

@[fun_prop] lemma measurable_ridgeVar {p : ℕ} (κ : ℝ) :
    Measurable (fun S : Mat p p => ridgeVar S κ) := by
  unfold ridgeVar
  exact measurable_mat_mul.comp ((measurable_mat_mul.comp
    ((measurable_resolvent κ).prodMk measurable_id)).prodMk (measurable_resolvent κ))

@[fun_prop] lemma measurable_bil {p : ℕ} :
    Measurable (fun z : Vec p × (Mat p p × Vec p) => bil z.1 z.2.1 z.2.2) := by
  unfold bil
  exact measurable_dotProduct.comp (measurable_fst.prodMk (measurable_mulVec.comp measurable_snd))

@[fun_prop] lemma measurable_sqnorm {p : ℕ} : Measurable (sqnorm : Vec p → ℝ) := by
  unfold sqnorm
  exact measurable_dotProduct.comp (measurable_id.prodMk measurable_id)

lemma bil_add {p : ℕ} (x y : Vec p) (A B : Mat p p) :
    bil x (A+B) y = bil x A y + bil x B y := by
  simp [bil, add_mulVec, dotProduct_add]

lemma bil_sub {p : ℕ} (x y : Vec p) (A B : Mat p p) :
    bil x (A-B) y = bil x A y - bil x B y := by
  simp [bil, sub_mulVec, dotProduct_sub]

lemma bil_smul {p : ℕ} (x y : Vec p) (A : Mat p p) (a : ℝ) :
    bil x (a • A) y = a * bil x A y := by
  simp [bil, smul_mulVec, dotProduct_smul]

lemma bil_one {p : ℕ} (x : Vec p) : bil x 1 x = sqnorm x := by simp [bil, sqnorm]

lemma bil_nonneg {p : ℕ} {A : Mat p p} (hA : A.PosSemidef) (x : Vec p) :
    0 ≤ bil x A x := by
  simpa [bil] using hA.dotProduct_mulVec_nonneg x

lemma bil_symm {p : ℕ} {A : Mat p p} (hA : Aᵀ = A) (x y : Vec p) :
    bil x A y = bil y A x := by
  unfold bil
  rw [dotProduct_comm x, ← vecMul_transpose, hA]
  exact (dotProduct_mulVec y A x).symm

lemma sqnorm_mulVec {m p : ℕ} (A : Mat m p) (x : Vec p) :
    sqnorm (A *ᵥ x) = bil x (Aᵀ * A) x := by
  unfold sqnorm bil
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

lemma bil_add_vec {p : ℕ} (A : Mat p p) (u v x y : Vec p) :
    bil (u+v) A (x+y) = bil u A x + bil u A y + bil v A x + bil v A y := by
  simp [bil, mulVec_add, add_dotProduct, dotProduct_add]
  ring

lemma bil_smul_vec {p : ℕ} (A : Mat p p) (a b : ℝ) (x y : Vec p) :
    bil (a • x) A (b • y) = a*b*bil x A y := by
  simp [bil, mulVec_smul, smul_dotProduct, dotProduct_smul]
  ring

lemma bil_congr_transpose {p : ℕ} (A : Mat p p) (x y : Vec p) :
    bil x Aᵀ y = bil y A x := by
  rw [bil, bil, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma real_hermitian_symm {p : ℕ} {A : Mat p p} (h : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

lemma resolvent_comm {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : Commute (resolvent S a) (resolvent S b) := by
  have hc : Commute (S + a • 1) (S + b • 1) := by
    change (S + a • 1) * (S + b • 1) = (S + b • 1) * (S + a • 1)
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, smul_smul]
    rw [mul_comm a b]
    abel
  simpa [resolvent, Matrix.nonsing_inv_eq_ringInverse] using hc.ringInverse_ringInverse

lemma resolvent_difference {p : ℕ} {S : Mat p p} (hS : S.PosSemidef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    resolvent S a - resolvent S b = (b-a) • (resolvent S a * resolvent S b) := by
  calc
    _ = resolvent S a * ((S+b • 1) - (S+a • 1)) * resolvent S b := by
      rw [mul_sub, sub_mul, mul_assoc, base_mul_resolvent hS hb, mul_one,
        resolvent_mul_base hS ha, one_mul]
    _ = _ := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul]

lemma resolvent_product_psd {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (resolvent S a * resolvent S b).PosSemidef :=
  (Matrix.PosSemidef.commute_iff (resolvent_psd hS ha) (resolvent_psd hS hb)).mp
    (resolvent_comm hS ha hb)

lemma resolvent_diff_psd {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (resolvent S a - resolvent S b).PosSemidef := by
  rw [resolvent_difference hS ha hb]
  exact (resolvent_product_psd hS ha hb).smul (sub_nonneg.mpr hab)

lemma resolvent_square_bounds {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (resolvent S a * resolvent S a - resolvent S a * resolvent S b).PosSemidef ∧
    (resolvent S a * resolvent S b - resolvent S b * resolvent S b).PosSemidef := by
  have hc := resolvent_comm hS ha hb
  have hd := resolvent_diff_psd hS ha hb hab
  constructor
  · rw [← mul_sub]
    apply (Matrix.PosSemidef.commute_iff (resolvent_psd hS ha) hd).mp
    exact (Commute.refl _).sub_right hc
  · rw [← sub_mul]
    apply (Matrix.PosSemidef.commute_iff hd (resolvent_psd hS hb)).mp
    exact hc.sub_left (Commute.refl _)

lemma ridgeVar_psd {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (ridgeVar S κ).PosSemidef := by
  unfold ridgeVar
  have hh := (resolvent_psd hS hκ).isHermitian.eq
  have h := hS.conjTranspose_mul_mul_same (resolvent S κ)
  rw [hh] at h
  exact h

lemma ridgeVar_bound {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    ((1 / (4*κ) : ℝ) • (1 : Mat p p) - ridgeVar S κ).PosSemidef := by
  let G := resolvent S κ
  let A := G - (1/(2*κ) : ℝ) • (1 : Mat p p)
  have hs : Aᴴ = A := by
    simp [A, G, resolvent_symm hS hκ]
  have h := (Matrix.posSemidef_conjTranspose_mul_self A).smul hκ.le
  rw [hs] at h
  rw [ridgeVar_eq hS hκ]
  change ((1 / (4*κ) : ℝ) • (1 : Mat p p) - (G - κ • (G*G))).PosSemidef
  convert h using 1
  unfold A
  simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul, smul_sub]
  have h1 : κ * (1/(2*κ)) = (1/2 : ℝ) := by field_simp
  have h2 : κ * (1/(2*κ) * (1/(2*κ))) = 1/(4*κ) := by field_simp <;> ring
  rw [h1, h2]
  module

lemma psd_square_bound {p : ℕ} {A : Mat p p} {C : ℝ}
    (hA : A.PosSemidef) (hC : (C • (1 : Mat p p) - A).PosSemidef) (hCpos : 0 ≤ C) :
    ((C^2) • (1 : Mat p p) - A*A).PosSemidef := by
  have hc : Commute A (C • (1 : Mat p p) - A) := by
    apply Commute.sub_right
    · change A * (C • 1) = (C • 1) * A
      simp [Matrix.mul_smul, Matrix.smul_mul]
    · exact Commute.refl _
  have h := (Matrix.PosSemidef.commute_iff hA hC).mp hc
  have h' := hC.smul hCpos
  have he := h.add h'
  simp only [mul_sub, Matrix.mul_smul, mul_one, smul_sub, smul_smul] at he
  convert he using 1 <;> rw [pow_two] <;> abel

lemma psd_bound_sqnorm {p : ℕ} {A : Mat p p} {C : ℝ}
    (hA : A.PosSemidef) (hC : (C • (1 : Mat p p) - A).PosSemidef) (hCpos : 0 ≤ C)
    (x : Vec p) : sqnorm (A *ᵥ x) ≤ C^2 * sqnorm x := by
  have h := bil_nonneg (psd_square_bound hA hC hCpos) x
  rw [bil_sub, bil_smul, bil_one] at h
  rw [sqnorm_mulVec, real_hermitian_symm hA.isHermitian]
  linarith

lemma psd_bound_trace {p : ℕ} {A : Mat p p} {C : ℝ}
    (hA : A.PosSemidef) (hC : (C • (1 : Mat p p) - A).PosSemidef) (hCpos : 0 ≤ C) :
    (A * Aᵀ).trace ≤ C^2 * p := by
  have h := (psd_square_bound hA hC hCpos).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h
  rw [real_hermitian_symm hA.isHermitian]
  simpa using sub_nonneg.mp h

end Mediation
