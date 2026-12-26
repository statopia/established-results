import Mathlib

open MeasureTheory Filter Complex ProbabilityTheory
open scoped Topology BigOperators Matrix InnerProductSpace
open scoped ENNReal
open Classical

namespace HDLinearMediation

/-!
# High-dimensional linear mediation models

This file formalizes the model, estimator, technical decomposition, and Theorem 3.1
of Lahiry--Mukherjee--Sur, *Inference in High-Dimensional Linear Mediation Models*.

The convergence-in-distribution statements are represented by convergence of
characteristic functions, the standard Levy characterization of weak convergence
to a Gaussian limit.
-/

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

instance {m n : ℕ} : MeasurableSpace (Mat m n) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin n → ℝ))

abbrev dot {m : ℕ} (x y : Vec m) : ℝ := x ⬝ᵥ y

noncomputable def nrm2 {m : ℕ} (x : Vec m) : ℝ := dot x x

def evec {m : ℕ} (i : Fin m) : Vec m := Pi.single i 1

abbrev transp {m n : ℕ} (M : Mat m n) : Mat n m := M.transpose

abbrev mv {m n : ℕ} (M : Mat m n) (v : Vec n) : Vec m := M.mulVec v

noncomputable def matInv {m : ℕ} (M : Mat m m) : Mat m m :=
  if M.det = 0 then 0 else M⁻¹

noncomputable def matTrace {m : ℕ} (M : Mat m m) : ℝ := ∑ i, M i i

abbrev Iden (m : ℕ) : Mat m m := 1

noncomputable def rankFull {m n : ℕ} (M : Mat m n) : Prop := (transp M * M).det ≠ 0

namespace Basic

lemma dot_comm {m : ℕ} (x y : Vec m) : dot x y = dot y x := by
  exact dotProduct_comm x y

@[simp] lemma dot_zero_left {m : ℕ} (x : Vec m) : dot 0 x = 0 := by
  simp

@[simp] lemma dot_zero_right {m : ℕ} (x : Vec m) : dot x 0 = 0 := by
  simp

lemma dot_add_left {m : ℕ} (x y z : Vec m) : dot (x + y) z = dot x z + dot y z := by
  simp [dotProduct, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {m : ℕ} (x y z : Vec m) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm, dot_comm x z]

lemma dot_sub_left {m : ℕ} (x y z : Vec m) : dot (x - y) z = dot x z - dot y z := by
  simp [dotProduct, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {m : ℕ} (x y z : Vec m) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm, dot_comm x z]

lemma dot_smul_left {m : ℕ} (a : ℝ) (x y : Vec m) : dot (a • x) y = a * dot x y := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {m : ℕ} (a : ℝ) (x y : Vec m) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec m) (y : Vec m) :
    dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, dot_add_left, ih]

lemma nrm2_nonneg {m : ℕ} (x : Vec m) : 0 ≤ nrm2 x := by
  unfold nrm2
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma nrm2_eq_zero_iff {m : ℕ} (x : Vec m) : nrm2 x = 0 ↔ x = 0 := by
  simpa [nrm2, dot] using (dotProduct_self_eq_zero (v := x))

lemma dot_self_eq_nrm2 {m : ℕ} (x : Vec m) : dot x x = nrm2 x := rfl

lemma evec_dot {m : ℕ} (i : Fin m) (x : Vec m) : dot (evec i) x = x i := by
  simpa [dot, evec] using single_dotProduct x (1 : ℝ) i

lemma dot_evec {m : ℕ} (x : Vec m) (i : Fin m) : dot x (evec i) = x i := by
  rw [dot_comm, evec_dot]

lemma dot_mv {m n : ℕ} (x : Vec m) (A : Mat m n) (y : Vec n) :
    dot x (mv A y) = dot (mv (transp A) x) y := by
  rw [dot, Matrix.dotProduct_mulVec]
  rw [dot]
  congr 1
  simpa [transp] using (Matrix.vecMul_transpose (transp A) x)

lemma dot_mv_mul {m n o : ℕ} (x : Vec m) (A : Mat m n) (B : Mat n o) (y : Vec o) :
    dot x (mv (A * B) y) = dot (mv (transp A) x) (mv B y) := by
  change dot x ((A * B) *ᵥ y) = dot (transp A *ᵥ x) (B *ᵥ y)
  rw [← Matrix.mulVec_mulVec]
  exact dot_mv x A (mv B y)

lemma mv_transp_mul_assoc {m n : ℕ} (A : Mat m n) (x : Vec m) :
    dot (mv (transp A) x) (mv (transp A) x) = dot x (mv (A * transp A) x) := by
  rw [← dot_mv x A (mv (transp A) x)]
  congr 1
  change A *ᵥ ((transp A) *ᵥ x) = (A * transp A) *ᵥ x
  rw [Matrix.mulVec_mulVec]

lemma matInv_eq_inv {n : ℕ} (A : Mat n n) (h : A.det ≠ 0) : matInv A = A⁻¹ := by
  simp [matInv, h]

lemma e1_rank_inv_r {m n : ℕ} (A : Mat m n) (h : rankFull A) :
    (transp A * A) * matInv (transp A * A) = 1 := by
  have hu : IsUnit (transp A * A).det := isUnit_iff_ne_zero.mpr h
  rw [matInv_eq_inv _ h]
  exact Matrix.mul_nonsing_inv _ hu

lemma e1_rank_inv_l {m n : ℕ} (A : Mat m n) (h : rankFull A) :
    matInv (transp A * A) * (transp A * A) = 1 := by
  have hu : IsUnit (transp A * A).det := isUnit_iff_ne_zero.mpr h
  rw [matInv_eq_inv _ h]
  exact Matrix.nonsing_inv_mul _ hu

lemma matInv_mulVec_cancel {n : ℕ} (A : Mat n n) (h : A.det ≠ 0) (x : Vec n) :
    matInv A *ᵥ (A *ᵥ x) = x := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  rw [Matrix.mulVec_mulVec, matInv_eq_inv A h, Matrix.nonsing_inv_mul _ hu]
  simp

lemma gram_add_smul_I_posDef {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam) :
    (transp A * A + lam • Iden n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change (transp A * A + lam • Iden n)ᵀ = transp A * A + lam • Iden n
    simp only [transp, Iden]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  · intro x hx
    have hxx0 : 0 < x ⬝ᵥ x := by
      have hne : x ⬝ᵥ x ≠ 0 := by
        intro h
        exact hx ((dotProduct_self_eq_zero).mp h)
      exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i)))
        (Ne.symm hne)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [Iden, Matrix.one_mulVec, star_trivial]
    rw [dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]
    have hAx : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg ((A *ᵥ x) i))
    have hxA : x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec]
      simp [Matrix.vecMul_transpose]
    have hmul : (transp A * A) *ᵥ x = transp A *ᵥ (A *ᵥ x) := by
      simpa [transp] using (Matrix.mulVec_mulVec x (transp A) A).symm
    rw [hmul, hxA]
    positivity

lemma gram_add_smul_I_det_ne_zero {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam) :
    (transp A * A + lam • Iden n).det ≠ 0 := by
  have hu : IsUnit (transp A * A + lam • Iden n) :=
    (gram_add_smul_I_posDef A hlam).isUnit
  have hud : IsUnit (transp A * A + lam • Iden n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact isUnit_iff_ne_zero.mp hud

lemma matInv_gram_add_smul_I_mul {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam) :
    matInv (transp A * A + lam • Iden n) * (transp A * A + lam • Iden n) = 1 := by
  have hdet := gram_add_smul_I_det_ne_zero A hlam
  have hu : IsUnit (transp A * A + lam • Iden n).det := isUnit_iff_ne_zero.mpr hdet
  rw [matInv_eq_inv _ hdet]
  exact Matrix.nonsing_inv_mul _ hu

lemma gram_add_smul_I_matInv_mul {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam) :
    (transp A * A + lam • Iden n) * matInv (transp A * A + lam • Iden n) = 1 := by
  have hdet := gram_add_smul_I_det_ne_zero A hlam
  have hu : IsUnit (transp A * A + lam • Iden n).det := isUnit_iff_ne_zero.mpr hdet
  rw [matInv_eq_inv _ hdet]
  exact Matrix.mul_nonsing_inv _ hu

lemma matInv_gram_add_smul_I_mulVec {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam)
    (x : Vec n) :
    matInv (transp A * A + lam • Iden n) *ᵥ ((transp A * A + lam • Iden n) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, matInv_gram_add_smul_I_mul A hlam]
  simp

lemma gram_add_smul_I_matInv_mulVec {m n : ℕ} (A : Mat m n) {lam : ℝ} (hlam : 0 < lam)
    (x : Vec n) :
    (transp A * A + lam • Iden n) *ᵥ (matInv (transp A * A + lam • Iden n) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, gram_add_smul_I_matInv_mul A hlam]
  simp


end Basic

namespace MeasurableAux

lemma measurable_det {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : Ω → Mat m m}
    (hA : Measurable A) : Measurable (fun ω => (A ω).det) := by
  simp_rw [Matrix.det_apply']
  measurability

lemma measurable_adjugate_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : Ω → Mat m m}
    (hA : Measurable A) (i j : Fin m) :
    Measurable (fun ω => (A ω).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply measurable_det
  apply measurable_pi_lambda
  intro row
  apply measurable_pi_lambda
  intro col
  by_cases hr : row = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hr]
    exact (measurable_pi_apply col).comp ((measurable_pi_apply row).comp hA)

lemma measurable_matInv {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : Ω → Mat m m}
    (hA : Measurable A) : Measurable (fun ω => matInv (A ω)) := by
  unfold matInv
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_det hA) (measurableSet_singleton 0)
  · have hring : (Ring.inverse : ℝ → ℝ) = fun x => if x = 0 then 0 else x⁻¹ := by
      funext x
      by_cases hx : x = 0
      · subst hx
        simp [Ring.inverse]
      · have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
        rw [Ring.inverse, dif_pos hu]
        simp
    have hrinv_meas : Measurable (Ring.inverse : ℝ → ℝ) := by
      rw [hring]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_inv
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    simp_rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hrinv_meas.comp (measurable_det hA)).mul (measurable_adjugate_apply hA i j)

lemma measurable_transp {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {A : Ω → Mat m n}
    (hA : Measurable A) : Measurable (fun ω => transp (A ω)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [transp, Matrix.transpose_apply]
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)

lemma measurable_mul {Ω : Type*} [MeasurableSpace Ω] {m n o : ℕ}
    {A : Ω → Mat m n} {B : Ω → Mat n o}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω => A ω * B ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mul_apply]
  measurability

lemma measurable_add {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A B : Ω → Mat m n} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω => A ω + B ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.add_apply]
  measurability

lemma measurable_sub {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A B : Ω → Mat m n} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω => A ω - B ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.sub_apply]
  measurability

lemma measurable_smul {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {a : Ω → ℝ} {A : Ω → Mat m n} (ha : Measurable a) (hA : Measurable A) :
    Measurable (fun ω => a ω • A ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.smul_apply, smul_eq_mul]
  measurability

lemma measurable_mv {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {A : Ω → Mat m n} {v : Ω → Vec n}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun ω => mv (A ω) (v ω)) := by
  apply measurable_pi_lambda
  intro i
  simp only [mv, Matrix.mulVec, dotProduct]
  measurability

lemma measurable_dot {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {v w : Ω → Vec m}
    (hv : Measurable v) (hw : Measurable w) : Measurable (fun ω => dot (v ω) (w ω)) := by
  simp only [dot, dotProduct]
  measurability

lemma measurable_vec_add {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v w : Ω → Vec m} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun ω => v ω + w ω) := by
  apply measurable_pi_lambda
  intro i
  simp only [Pi.add_apply]
  measurability

lemma measurable_vec_sub {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v w : Ω → Vec m} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun ω => v ω - w ω) := by
  apply measurable_pi_lambda
  intro i
  simp only [Pi.sub_apply]
  measurability

lemma measurable_vec_smul {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {a : Ω → ℝ} {v : Ω → Vec m} (ha : Measurable a) (hv : Measurable v) :
    Measurable (fun ω => a ω • v ω) := by
  apply measurable_pi_lambda
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  measurability

lemma measurable_nrm2 {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {v : Ω → Vec m}
    (hv : Measurable v) : Measurable (fun ω => nrm2 (v ω)) := by
  simp only [nrm2, dot, dotProduct]
  measurability

lemma measurable_set_rankFull {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Mat m n} (hA : Measurable A) :
    MeasurableSet {ω | rankFull (A ω)} := by
  unfold rankFull
  have hgram : Measurable (fun ω => transp (A ω) * A ω) :=
    measurable_mul (measurable_transp hA) hA
  exact (measurable_det hgram) (measurableSet_singleton (0 : ℝ)).compl

end MeasurableAux

/-! ## Deterministic equivalents and variance formulas -/

noncomputable def stdNormal : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdNormal := by
  rw [stdNormal]
  infer_instance

instance : SigmaFinite stdNormal := by
  rw [stdNormal]
  infer_instance

noncomputable def stdNormalVec (m : ℕ) : Measure (Vec m) :=
  Measure.pi (fun _ : Fin m => stdNormal)

instance (m : ℕ) : IsProbabilityMeasure (stdNormalVec m) := by
  rw [stdNormalVec]
  infer_instance

instance (m : ℕ) : SigmaFinite (stdNormalVec m) := by
  rw [stdNormalVec]
  infer_instance

noncomputable def stdNormalMatrix (m n : ℕ) : Measure (Fin m → Vec n) :=
  Measure.pi (fun _ : Fin m => stdNormalVec n)

instance (m n : ℕ) : IsProbabilityMeasure (stdNormalMatrix m n) := by
  rw [stdNormalMatrix]
  infer_instance

instance (m n : ℕ) : SigmaFinite (stdNormalMatrix m n) := by
  rw [stdNormalMatrix]
  infer_instance

namespace GaussianIntegrals

open Basic

lemma integral_stdNormal_cexp (c : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) ∂stdNormal) =
      Complex.exp (-((c : ℂ) ^ 2) / 2) := by
  have h := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) c
  change charFun (gaussianReal 0 1) c = _ at h
  have hfun : charFun stdNormal c =
      ∫ x : ℝ, Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) ∂stdNormal := by
    simp only [charFun, stdNormal]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    change Complex.exp ((inner ℝ x c : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))
    have hinner : (inner ℝ x c : ℂ) = (c : ℂ) * (x : ℂ) := by
      rw [RCLike.inner_apply, Complex.ofReal_mul]
      have hstar : ((starRingEnd ℝ) x : ℝ) = x := by simp
      rw [hstar]
    rw [hinner]
    ring
  rw [← hfun]
  rw [show stdNormal = gaussianReal 0 1 from rfl, h]
  apply congrArg Complex.exp
  norm_num
  ring

lemma integral_stdNormalVec_dot {m : ℕ} (a : Vec m) (t : ℝ) :
    (∫ x : Vec m, Complex.exp (Complex.I * (t : ℂ) * ((dot x a : ℝ) : ℂ))
      ∂stdNormalVec m) =
      Complex.exp (-((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ) / 2)) := by
  let f : Fin m → ℝ → ℂ := fun i x =>
    Complex.exp (Complex.I * (t : ℂ) * (((x * a i : ℝ) : ℂ)))
  have hprod : (fun x : Vec m =>
      Complex.exp (Complex.I * (t : ℂ) * ((dot x a : ℝ) : ℂ))) =
      fun x => ∏ i, f i (x i) := by
    ext x
    simp only [f, dot, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [show Complex.I * (t : ℂ) * (∑ i, (x i : ℂ) * (a i : ℂ)) =
        ∑ i, Complex.I * (t : ℂ) * ((x i : ℂ) * (a i : ℂ)) by
      rw [Finset.mul_sum]]
    rw [Complex.exp_sum]
  rw [hprod]
  change (∫ x : Vec m, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin m => stdNormal)) = _
  rw [integral_fintype_prod_eq_prod]
  have hi : ∀ i : Fin m,
      (∫ x : ℝ, f i x ∂stdNormal) = Complex.exp (-((t : ℂ) * (a i : ℂ)) ^ 2 / 2) := by
    intro i
    have hc := integral_stdNormal_cexp (t * a i)
    calc
      (∫ x : ℝ, f i x ∂stdNormal) = ∫ x : ℝ, Complex.exp
          (Complex.I * ((t * a i : ℝ) : ℂ) * (x : ℂ)) ∂stdNormal := by
        congr 1
        ext x
        simp only [f, Complex.ofReal_mul]
        ring
      _ = Complex.exp (-(((t * a i : ℝ) : ℂ)) ^ 2 / 2) := hc
      _ = Complex.exp (-((t : ℂ) * (a i : ℂ)) ^ 2 / 2) := by
        congr 2
        simp [Complex.ofReal_mul]
  simp_rw [hi]
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  have hnum : (∑ i, -((t : ℂ) * (a i : ℂ)) ^ 2) =
      -((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ)) := by
    calc
      (∑ i, -((t : ℂ) * (a i : ℂ)) ^ 2)
          = ∑ i, -((t : ℂ) ^ 2 * (a i : ℂ) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      _ = -∑ i, ((t : ℂ) ^ 2 * (a i : ℂ) ^ 2) := by
              rw [Finset.sum_neg_distrib]
      _ = -((t : ℂ) ^ 2 * ∑ i, (a i : ℂ) ^ 2) := by
              rw [Finset.mul_sum]
      _ = -((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ)) := by
              have hdot : (∑ i, (a i : ℂ) ^ 2) = ((dot a a : ℝ) : ℂ) := by
                simp only [dot, dotProduct, Complex.ofReal_sum]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [Complex.ofReal_mul]
                ring
              rw [hdot]
  rw [← Finset.sum_div, hnum]
  ring

lemma integral_stdNormalMatrix_cexp_dot {n p : ℕ} (z : Vec n) (θ : Vec p) (t : ℝ) :
    (∫ A : Fin n → Vec p,
        Complex.exp (Complex.I * (t : ℂ) *
          ((dot z (fun i => dot (A i) θ) : ℝ) : ℂ)) ∂stdNormalMatrix n p) =
      Complex.exp (-((t : ℂ) ^ 2 * (((dot z z) * (dot θ θ) : ℝ) : ℂ) / 2)) := by
  let f : Fin n → Vec p → ℂ := fun i row =>
    Complex.exp (Complex.I * (t : ℂ) * (((z i * dot row θ : ℝ) : ℂ)))
  have hprod : (fun A : Fin n → Vec p =>
      Complex.exp (Complex.I * (t : ℂ) *
        ((dot z (fun i => dot (A i) θ) : ℝ) : ℂ))) =
      fun A => ∏ i, f i (A i) := by
    ext A
    simp only [f, dot, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [show Complex.I * (t : ℂ) *
          (∑ i, (z i : ℂ) * ∑ j, (A i j : ℂ) * (θ j : ℂ)) =
        ∑ i, Complex.I * (t : ℂ) *
          ((z i : ℂ) * ∑ j, (A i j : ℂ) * (θ j : ℂ)) by
      rw [Finset.mul_sum]]
    rw [Complex.exp_sum]
  rw [hprod]
  change (∫ A : Fin n → Vec p, ∏ i, f i (A i) ∂
    Measure.pi (fun _ : Fin n => stdNormalVec p)) = _
  rw [integral_fintype_prod_eq_prod]
  have hi : ∀ i : Fin n,
      (∫ row : Vec p, f i row ∂stdNormalVec p) =
        Complex.exp (-((t : ℂ) ^ 2 * (z i : ℂ) ^ 2 *
          ((dot θ θ : ℝ) : ℂ) / 2)) := by
    intro i
    have hc := integral_stdNormalVec_dot θ (t * z i)
    calc
      (∫ row : Vec p, f i row ∂stdNormalVec p) = ∫ row : Vec p,
          Complex.exp (Complex.I * ((t * z i : ℝ) : ℂ) *
            ((dot row θ : ℝ) : ℂ)) ∂stdNormalVec p := by
        congr 1
        ext row
        simp only [f, Complex.ofReal_mul]
        ring
      _ = Complex.exp (-(((t * z i : ℝ) : ℂ) ^ 2 *
            ((dot θ θ : ℝ) : ℂ) / 2)) := hc
      _ = Complex.exp (-((t : ℂ) ^ 2 * (z i : ℂ) ^ 2 *
            ((dot θ θ : ℝ) : ℂ) / 2)) := by
        apply congrArg Complex.exp
        rw [Complex.ofReal_mul]
        ring
  simp_rw [hi]
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  have hnum : (∑ i, -((t : ℂ) ^ 2 * (z i : ℂ) ^ 2 *
        ((dot θ θ : ℝ) : ℂ) / 2)) =
      -((t : ℂ) ^ 2 * (((dot z z) * (dot θ θ) : ℝ) : ℂ) / 2) := by
    calc
      (∑ i, -((t : ℂ) ^ 2 * (z i : ℂ) ^ 2 * ((dot θ θ : ℝ) : ℂ) / 2))
          = -(∑ i, ((t : ℂ) ^ 2 * (z i : ℂ) ^ 2 *
              ((dot θ θ : ℝ) : ℂ) / 2)) := by
              rw [Finset.sum_neg_distrib]
      _ = -((t : ℂ) ^ 2 * ((dot θ θ : ℝ) : ℂ) / 2 *
              ∑ i, (z i : ℂ) ^ 2) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      _ = -((t : ℂ) ^ 2 * (((dot z z) * (dot θ θ) : ℝ) : ℂ) / 2) := by
              have hdot : (∑ i, (z i : ℂ) ^ 2) = ((dot z z : ℝ) : ℂ) := by
                simp only [dot, dotProduct, Complex.ofReal_sum]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [Complex.ofReal_mul]
                ring
              rw [hdot]
              simp only [Complex.ofReal_mul]
              ring
  rw [hnum]

end GaussianIntegrals

namespace WishartTools

open Basic

noncomputable def matrixDot {m n : ℕ} (A E : Fin m → Vec n) : ℝ :=
  ∑ i, dot (A i) (E i)

lemma integral_stdNormal_cexp (c : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) ∂stdNormal) =
      Complex.exp (-((c : ℂ) ^ 2) / 2) := by
  have h := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) c
  change charFun (gaussianReal 0 1) c = _ at h
  have hfun : charFun stdNormal c =
      ∫ x : ℝ, Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) ∂stdNormal := by
    simp only [charFun, stdNormal]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    change Complex.exp ((inner ℝ x c : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))
    have hinner : (inner ℝ x c : ℂ) = (c : ℂ) * (x : ℂ) := by
      rw [RCLike.inner_apply, Complex.ofReal_mul]
      have hstar : ((starRingEnd ℝ) x : ℝ) = x := by simp
      rw [hstar]
    rw [hinner]
    ring
  rw [← hfun]
  rw [show stdNormal = gaussianReal 0 1 from rfl, h]
  apply congrArg Complex.exp
  norm_num
  ring

lemma integral_stdNormalVec_dot {m : ℕ} (a : Vec m) (t : ℝ) :
    (∫ x : Vec m, Complex.exp (Complex.I * (t : ℂ) * ((dot x a : ℝ) : ℂ))
      ∂stdNormalVec m) =
      Complex.exp (-((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ) / 2)) := by
  let f : Fin m → ℝ → ℂ := fun i x =>
    Complex.exp (Complex.I * (t : ℂ) * (((x * a i : ℝ) : ℂ)))
  have hprod : (fun x : Vec m =>
      Complex.exp (Complex.I * (t : ℂ) * ((dot x a : ℝ) : ℂ))) =
      fun x => ∏ i, f i (x i) := by
    ext x
    simp only [f, dot, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [show Complex.I * (t : ℂ) * (∑ i, (x i : ℂ) * (a i : ℂ)) =
        ∑ i, Complex.I * (t : ℂ) * ((x i : ℂ) * (a i : ℂ)) by
      rw [Finset.mul_sum]]
    rw [Complex.exp_sum]
  rw [hprod]
  change (∫ x : Vec m, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin m => stdNormal)) = _
  rw [integral_fintype_prod_eq_prod]
  have hi : ∀ i : Fin m,
      (∫ x : ℝ, f i x ∂stdNormal) = Complex.exp (-((t : ℂ) * (a i : ℂ)) ^ 2 / 2) := by
    intro i
    have hc := integral_stdNormal_cexp (t * a i)
    calc
      (∫ x : ℝ, f i x ∂stdNormal) = ∫ x : ℝ, Complex.exp
          (Complex.I * ((t * a i : ℝ) : ℂ) * (x : ℂ)) ∂stdNormal := by
        congr 1
        ext x
        simp only [f, Complex.ofReal_mul]
        ring
      _ = Complex.exp (-(((t * a i : ℝ) : ℂ)) ^ 2 / 2) := hc
      _ = Complex.exp (-((t : ℂ) * (a i : ℂ)) ^ 2 / 2) := by
        congr 2
        simp [Complex.ofReal_mul]
  simp_rw [hi]
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  have hnum : (∑ i, -((t : ℂ) * (a i : ℂ)) ^ 2) =
      -((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ)) := by
    calc
      (∑ i, -((t : ℂ) * (a i : ℂ)) ^ 2)
          = ∑ i, -((t : ℂ) ^ 2 * (a i : ℂ) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      _ = -∑ i, ((t : ℂ) ^ 2 * (a i : ℂ) ^ 2) := by
              rw [Finset.sum_neg_distrib]
      _ = -((t : ℂ) ^ 2 * ∑ i, (a i : ℂ) ^ 2) := by
              rw [Finset.mul_sum]
      _ = -((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ)) := by
              have hdot : (∑ i, (a i : ℂ) ^ 2) = ((dot a a : ℝ) : ℂ) := by
                simp only [dot, dotProduct, Complex.ofReal_sum]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [Complex.ofReal_mul]
                ring
              rw [hdot]
  rw [← Finset.sum_div, hnum]
  ring

lemma integral_stdNormalVec_dot_left {m : ℕ} (a : Vec m) (t : ℝ) :
    (∫ x : Vec m, Complex.exp (Complex.I * (t : ℂ) * ((dot a x : ℝ) : ℂ))
      ∂stdNormalVec m) =
      Complex.exp (-((t : ℂ) ^ 2 * ((dot a a : ℝ) : ℂ) / 2)) := by
  simpa only [dotProduct_comm] using integral_stdNormalVec_dot a t

lemma integral_stdNormalMatrix_cexp_matrixDot {m n : ℕ}
    (A : Fin m → Vec n) :
    (∫ E : Fin m → Vec n,
      Complex.exp (Complex.I * ((matrixDot A E : ℝ) : ℂ))
      ∂stdNormalMatrix m n) =
    Complex.exp (-((matrixDot A A : ℝ) : ℂ) / 2) := by
  let f : (i : Fin m) → Vec n → ℂ := fun i x =>
    Complex.exp (Complex.I * ((dot (A i) x : ℝ) : ℂ))
  have hfun : (fun E : Fin m → Vec n =>
      Complex.exp (Complex.I * ((matrixDot A E : ℝ) : ℂ))) =
      fun E => ∏ i, f i (E i) := by
    ext E
    simp only [matrixDot, f, Complex.ofReal_sum]
    rw [show Complex.I * (∑ i, (dot (A i) (E i) : ℂ)) =
        ∑ i, Complex.I * (dot (A i) (E i) : ℂ) by rw [Finset.mul_sum]]
    rw [Complex.exp_sum]
  rw [hfun]
  change (∫ E : Fin m → Vec n, ∏ i, f i (E i)
      ∂Measure.pi (fun _ : Fin m => stdNormalVec n)) = _
  rw [integral_fintype_prod_eq_prod]
  have hi : ∀ i : Fin m, (∫ x : Vec n, f i x ∂stdNormalVec n) =
      Complex.exp (-(((dot (A i) (A i) : ℝ) : ℂ) / 2)) := by
    intro i
    simpa [f] using integral_stdNormalVec_dot_left (A i) 1
  simp_rw [hi]
  rw [← Complex.exp_sum]
  congr 1
  have hdot : (∑ i : Fin m, -(((dot (A i) (A i) : ℝ) : ℂ) / 2)) =
      -((matrixDot A A : ℝ) : ℂ) / 2 := by
    simp only [matrixDot, Complex.ofReal_sum]
    have hsum : (∑ i : Fin m, -(((dot (A i) (A i) : ℝ) : ℂ) / 2)) =
        -(1 / 2 : ℂ) * ∑ i : Fin m, ((dot (A i) (A i) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  exact hdot

lemma clm_eq_matrixDot {m n : ℕ}
    (L : StrongDual ℝ (Fin m → Vec n)) (E : Fin m → Vec n) :
    L E = matrixDot (fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))) E := by
  let A : Fin m → Vec n := fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))
  have hbasis : E = ∑ i : Fin m, ∑ j : Fin n,
      (E i j) • (Pi.single i (Pi.single j (1 : ℝ)) : Fin m → Vec n) := by
    ext i' j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp [Pi.single_apply]
      · intro b _ hbj
        simp [Pi.single_apply, hbj]
      · intro hj
        simp at hj
    · intro b _ hbi
      simp [Pi.single_apply, hbi]
    · intro hi
      simp at hi
  calc
    L E = L (∑ i : Fin m, ∑ j : Fin n,
        (E i j) • (Pi.single i (Pi.single j (1 : ℝ)) : Fin m → Vec n)) := by
          exact congrArg L hbasis
    _ = ∑ i : Fin m, ∑ j : Fin n,
        (E i j) * L (Pi.single i (Pi.single j (1 : ℝ))) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          simpa using L.map_smul (E i j)
            (Pi.single i (Pi.single j (1 : ℝ)))
    _ = matrixDot A E := by
          rw [matrixDot]
          apply Finset.sum_congr rfl
          intro i _
          have hdot_i : dot (A i) (E i) = ∑ j : Fin n, A i j * E i j := by
            simp [dot, dotProduct, A, mul_comm]
          rw [hdot_i]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [A]
          ring

lemma matrixDot_transpose_mul_mul {m n : ℕ} (A B : Mat m n) :
    matrixDot A B = matTrace (transp A * B) := by
  unfold matrixDot dot dotProduct matTrace transp
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma matrixDot_self_eq_trace {m n : ℕ} (A : Mat m n) :
    matrixDot A A = matTrace (transp A * A) := by
  simpa [transp] using matrixDot_transpose_mul_mul A A

lemma orth_mul_left {n : ℕ} {Q : Mat n n} (hQ : transp Q * Q = 1) :
    Q * transp Q = 1 := by
  simpa [transp] using (mul_eq_one_comm (a := transp Q) (b := Q)).mp (by simpa [transp] using hQ)

lemma matrixDot_orth_coeff {m n : ℕ} (Q : Mat m m) (O : Mat n n)
    (A E : Mat m n) :
    matrixDot A (Q * E * O) = matrixDot (transp Q * A * transp O) E := by
  classical
  let C : Mat m n := transp Q * A * transp O
  have hC : transp C = O * transp A * Q := by
    dsimp [C, transp]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 := matrixDot_transpose_mul_mul A (Q * E * O)
  have h2 := matrixDot_transpose_mul_mul C E
  rw [h1, h2, hC]
  calc
    matTrace (transp A * (Q * E * O))
        = matTrace ((Q * E * O) * transp A) := by
            exact Matrix.trace_mul_comm (transp A) (Q * E * O)
    _ = matTrace (Q * (E * (O * transp A))) := by
            congr 1
            simp only [Matrix.mul_assoc]
    _ = matTrace ((E * (O * transp A)) * Q) := by
            exact Matrix.trace_mul_comm Q (E * (O * transp A))
    _ = matTrace (E * (O * transp A * Q)) := by
            congr 1
            simp only [Matrix.mul_assoc]
    _ = matTrace ((O * transp A * Q) * E) := by
            exact Matrix.trace_mul_comm E (O * transp A * Q)

lemma matrixDot_single {m n : ℕ} (X : Mat m n) (i : Fin m) (j : Fin n) :
    matrixDot X (Pi.single i (Pi.single j (1 : ℝ)) : Mat m n) = X i j := by
  simp [matrixDot, dot, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [hbj]
    · intro hj; simp at hj
  · intro a _ hai
    simp [hai]
  · intro hi; simp at hi

lemma orth_frob_invariant {m n : ℕ} (Q : Mat m m) (O : Mat n n)
    (hQ : transp Q * Q = 1) (hO : transp O * O = 1) (A : Mat m n) :
    matrixDot (transp Q * A * transp O) (transp Q * A * transp O) = matrixDot A A := by
  have hQr : Q * transp Q = 1 := orth_mul_left hQ
  have hOr : O * transp O = 1 := orth_mul_left hO
  let C : Mat m n := transp Q * A * transp O
  have hC : transp C = O * transp A * Q := by
    dsimp [C, transp]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [matrixDot_self_eq_trace, matrixDot_self_eq_trace, hC]
  have hmul : (O * transp A * Q) * (transp Q * A * transp O) =
      O * (transp A * A) * transp O := by
    calc
      (O * transp A * Q) * (transp Q * A * transp O)
          = O * transp A * (Q * transp Q) * A * transp O := by
              simp only [Matrix.mul_assoc]
      _ = O * (transp A * A) * transp O := by
              rw [hQr]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul]
  let X : Mat n n := transp A * A
  calc
    matTrace (O * X * transp O)
        = matTrace (transp O * (O * X)) := by
            exact Matrix.trace_mul_comm (O * X) (transp O)
    _ = matTrace ((transp O * O) * X) := by
            congr 1
            simp only [Matrix.mul_assoc]
    _ = matTrace X := by rw [hO]; simp

lemma charFunDual_stdNormalMatrix {m n : ℕ}
    (L : StrongDual ℝ (Fin m → Vec n)) :
    charFunDual (stdNormalMatrix m n) L =
      Complex.exp (-((matrixDot (fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))) 
        (fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))) : ℝ) : ℂ) / 2) := by
  let A : Mat m n := fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))
  have hchar : charFunDual (stdNormalMatrix m n) L =
      ∫ E : Fin m → Vec n,
        Complex.exp (Complex.I * ((matrixDot A E : ℝ) : ℂ)) ∂stdNormalMatrix m n := by
    rw [charFunDual_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro E
    change Complex.exp (((L E : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((matrixDot A E : ℝ) : ℂ))
    rw [clm_eq_matrixDot L E]
    congr 1
    ring
  rw [hchar]
  exact integral_stdNormalMatrix_cexp_matrixDot A

noncomputable def matrixOrthLin (Q : Mat m m) (O : Mat n n) :
    (Fin m → Vec n) →ₗ[ℝ] (Fin m → Vec n) where
  toFun E := Matrix.of.symm (Q * Matrix.of E * O)
  map_add' E F := by
    change Matrix.of.symm (Q * Matrix.of (E + F) * O) =
      Matrix.of.symm (Q * Matrix.of E * O) + Matrix.of.symm (Q * Matrix.of F * O)
    have hEadd : Matrix.of (E + F) = Matrix.of E + Matrix.of F := by ext i j; rfl
    change Matrix.of.symm (Q * Matrix.of (E + F) * O) =
      Matrix.of.symm ((Q * Matrix.of E * O) + (Q * Matrix.of F * O))
    rw [hEadd, Matrix.mul_add, Matrix.add_mul]
  map_smul' c E := by
    change Matrix.of.symm (Q * Matrix.of (c • E) * O) =
      c • Matrix.of.symm (Q * Matrix.of E * O)
    have hEsmul : Matrix.of (c • E) = c • Matrix.of E := by ext i j; rfl
    change Matrix.of.symm (Q * Matrix.of (c • E) * O) =
      Matrix.of.symm (c • (Q * Matrix.of E * O))
    rw [hEsmul, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def matrixOrthCLM (Q : Mat m m) (O : Mat n n) :
    (Fin m → Vec n) →L[ℝ] (Fin m → Vec n) :=
  LinearMap.toContinuousLinearMap (matrixOrthLin Q O)

lemma stdNormalMatrix_orth_invariant {m n : ℕ} (Q : Mat m m) (O : Mat n n)
    (hQ : transp Q * Q = 1) (hO : transp O * O = 1) :
    (stdNormalMatrix m n).map (matrixOrthCLM Q O) = stdNormalMatrix m n := by
  let T := matrixOrthCLM Q O
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_map T L]
  rw [charFunDual_stdNormalMatrix, charFunDual_stdNormalMatrix]
  let A : Mat m n := fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))
  let C : Mat m n := transp Q * A * transp O
  have hcoeff : (fun i j => (L.comp T) (Pi.single i (Pi.single j (1 : ℝ)))) = C := by
    ext a b
    let Eb : Fin m → Vec n := Pi.single a (Pi.single b (1 : ℝ))
    have hEbMat : Matrix.of Eb = (Pi.single a (Pi.single b (1 : ℝ)) : Mat m n) := by
      ext i j
      simp [Eb, Pi.single_apply]
    have hTE : T Eb = Matrix.of.symm (Q * Matrix.of Eb * O) := rfl
    calc
      (L.comp T) Eb = L (T Eb) := rfl
      _ = matrixDot A (T Eb) := by rw [clm_eq_matrixDot L (T Eb)]
      _ = matrixDot A (Q * Matrix.of Eb * O) := by
            rw [hTE]
            rfl
      _ = matrixDot C (Matrix.of Eb) := by
            simpa [C, transp] using matrixDot_orth_coeff Q O A (Matrix.of Eb)
      _ = matrixDot C Eb := rfl
      _ = C a b := matrixDot_single C a b
  rw [show (fun i j => (L.comp T) (Pi.single i (Pi.single j (1 : ℝ)))) = C from hcoeff]
  rw [orth_frob_invariant Q O hQ hO A]

lemma clm_eq_dot {p : ℕ} (L : StrongDual ℝ (Vec p)) (x : Vec p) :
    L x = dot (fun j => L (evec j)) x := by
  let A : Vec p := fun j => L (evec j)
  have hbasis : x = ∑ j : Fin p, (x j) • evec j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evec, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Ne.symm hbi]
    · intro hi; simp at hi
  calc
    L x = L (∑ j : Fin p, (x j) • evec j) := congrArg L hbasis
    _ = ∑ j : Fin p, (x j) * L (evec j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl ?_; intro j _
          simpa using L.map_smul (x j) (evec j)
    _ = dot A x := by
          simp [dot, dotProduct, A, mul_comm]

lemma charFunDual_stdNormalVec {p : ℕ} (L : StrongDual ℝ (Vec p)) :
    charFunDual (stdNormalVec p) L =
      Complex.exp (-(((dot (fun j => L (evec j)) (fun j => L (evec j)) : ℝ)) : ℂ) / 2) := by
  let A : Vec p := fun j => L (evec j)
  have hchar : charFunDual (stdNormalVec p) L =
      ∫ x : Vec p,
        Complex.exp (Complex.I * ((dot A x : ℝ) : ℂ)) ∂stdNormalVec p := by
    rw [charFunDual_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    change Complex.exp (((L x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((dot A x : ℝ) : ℂ))
    rw [clm_eq_dot L x]
    congr 1
    ring
  rw [hchar]
  calc
    (∫ x : Vec p, Complex.exp (Complex.I * ((dot A x : ℝ) : ℂ)) ∂stdNormalVec p)
        = ∫ x : Vec p, Complex.exp (Complex.I * (1 : ℂ) * ((dot x A : ℝ) : ℂ))
            ∂stdNormalVec p := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro x
          have hcomm : dot A x = dot x A := dotProduct_comm A x
          change Complex.exp (Complex.I * ((dot A x : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (1 : ℂ) * ((dot x A : ℝ) : ℂ))
          rw [hcomm]
          ring
    _ = Complex.exp (-((1 : ℂ) ^ 2 * ((dot A A : ℝ) : ℂ) / 2)) :=
          integral_stdNormalVec_dot A 1
    _ = Complex.exp (-((dot A A : ℝ) : ℂ) / 2) := by
          congr 1
          ring

noncomputable def vecMulLin (O : Mat p p) : Vec p →ₗ[ℝ] Vec p where
  toFun x := mv O x
  map_add' x y := by simp [mv, Matrix.mulVec_add]
  map_smul' c x := by simp [mv, Matrix.mulVec_smul]

noncomputable def vecOrthCLM (O : Mat p p) : Vec p →L[ℝ] Vec p :=
  LinearMap.toContinuousLinearMap (vecMulLin O)

lemma nrm2_mv_transp_mul {p : ℕ} {O : Mat p p} (hO : transp O * O = 1) (a : Vec p) :
    dot (mv (transp O) a) (mv (transp O) a) = dot a a := by
  have hOr : O * transp O = 1 := orth_mul_left hO
  let b := mv (transp O) a
  have hOb : mv O b = a := by
    dsimp [b, mv]
    rw [Matrix.mulVec_mulVec]
    change (O * transp O) *ᵥ a = a
    rw [hOr]
    simp
  calc
    dot b b = dot (mv O b) (mv O b) := by
      symm
      rw [dot_mv (mv O b) O b]
      have hcancel : mv (transp O) (mv O b) = b := by
        simp only [mv, Matrix.mulVec_mulVec]
        change (transp O * O) *ᵥ b = b
        rw [hO]
        simp
      rw [hcancel]
    _ = dot a a := by rw [hOb]

lemma stdNormalVec_orth_invariant {p : ℕ} (O : Mat p p) (hO : transp O * O = 1) :
    (stdNormalVec p).map (vecOrthCLM O) = stdNormalVec p := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_map (vecOrthCLM O) L]
  rw [charFunDual_stdNormalVec, charFunDual_stdNormalVec]
  let A : Vec p := fun j => L (evec j)
  let A' : Vec p := fun j => (L.comp (vecOrthCLM O)) (evec j)
  have hA' : A' = mv (transp O) A := by
    ext j
    change L (vecOrthCLM O (evec j)) = (mv (transp O) A) j
    change L (O *ᵥ evec j) = (transp O *ᵥ A) j
    calc
      L (O *ᵥ evec j) = dot A (O *ᵥ evec j) := by rw [clm_eq_dot L]
      _ = dot (transp O *ᵥ A) (evec j) := by
            exact dot_mv A O (evec j)
      _ = (transp O *ᵥ A) j := by
            rw [dot, dotProduct_comm]
            simp [evec]
  rw [show (fun j => (L.comp (vecOrthCLM O)) (evec j)) = A' from rfl, hA']
  rw [nrm2_mv_transp_mul hO A]

lemma nrm2_nonneg {m : ℕ} (x : Vec m) : 0 ≤ dot x x := by
  simp only [dot, dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma nrm2_eq_zero_iff {m : ℕ} (x : Vec m) : dot x x = 0 ↔ x = 0 := by
  simpa [dot] using (dotProduct_self_eq_zero (v := x))

lemma dot_mv_orth_self {p : ℕ} {O : Mat p p} (hO : transp O * O = 1) (x : Vec p) :
    dot (mv O x) (mv O x) = dot x x := by
  rw [dot_mv (mv O x) O x]
  have hc : mv (transp O) (mv O x) = x := by
    simp only [mv, Matrix.mulVec_mulVec]
    change (transp O * O) *ᵥ x = x
    rw [hO]
    simp
  rw [hc]

noncomputable def sphereVec (p : ℕ) (g : Vec p) : Vec p :=
  (Real.sqrt (dot g g))⁻¹ • g

lemma measurable_sphereVec (p : ℕ) : Measurable (sphereVec p) := by
  have hdot : Measurable (fun g : Vec p => dot g g) := by
    simp only [dot, dotProduct]
    measurability
  have hsqrt : Measurable (fun g : Vec p => Real.sqrt (dot g g)) :=
    Real.continuous_sqrt.measurable.comp hdot
  have hinv : Measurable (fun g : Vec p => (Real.sqrt (dot g g))⁻¹) :=
    measurable_inv.comp hsqrt
  exact (hinv.smul measurable_id)

lemma sphereVec_mv_orth {p : ℕ} (O : Mat p p) (hO : transp O * O = 1) (g : Vec p) :
    sphereVec p (mv O g) = mv O (sphereVec p g) := by
  unfold sphereVec
  rw [dot_mv_orth_self hO g]
  simp [mv, Matrix.mulVec_smul]

lemma sphereVec_eq_zero_iff {p : ℕ} (g : Vec p) :
    sphereVec p g = 0 ↔ g = 0 := by
  unfold sphereVec
  by_cases hg : g = 0
  · subst hg
    simp
  · constructor
    · intro h
      have hpos : 0 < dot g g := lt_of_le_of_ne (nrm2_nonneg g) (by
        intro h0
        exact hg ((nrm2_eq_zero_iff g).mp h0.symm))
      have hscale : (Real.sqrt (dot g g))⁻¹ ≠ 0 :=
        inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hpos))
      have hg0 : ((Real.sqrt (dot g g))⁻¹ • g) = 0 := h
      rcases (smul_eq_zero.mp hg0) with hscale0 | hg0'
      · exact (hscale hscale0).elim
      · exact (hg hg0').elim
    · intro h
      exact absurd h hg

lemma dot_sphereVec_self {p : ℕ} {g : Vec p} (hg : g ≠ 0) :
    dot (sphereVec p g) (sphereVec p g) = 1 := by
  have hpos : 0 < dot g g := lt_of_le_of_ne (nrm2_nonneg g) (by
    intro h0
    exact hg ((nrm2_eq_zero_iff g).mp h0.symm))
  have hsq : (Real.sqrt (dot g g)) ^ 2 = dot g g := Real.sq_sqrt hpos.le
  unfold sphereVec
  simp only [dot, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  calc
    (∑ i, (Real.sqrt (dot g g))⁻¹ * g i * ((Real.sqrt (dot g g))⁻¹ * g i))
        = (Real.sqrt (dot g g))⁻¹ ^ 2 * ∑ i, g i * g i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_; intro i _
            ring
    _ = 1 := by
          have hinvsq : (Real.sqrt (dot g g))⁻¹ ^ 2 = (dot g g)⁻¹ := by
            rw [inv_pow, hsq]
          rw [hinvsq]
          change (dot g g)⁻¹ * dot g g = 1
          exact inv_mul_cancel₀ (ne_of_gt hpos)

noncomputable def sphereMeasure (p : ℕ) : Measure (Vec p) :=
  (stdNormalVec p).map (sphereVec p)

instance (p : ℕ) : IsProbabilityMeasure (sphereMeasure p) := by
  rw [sphereMeasure]
  exact Measure.isProbabilityMeasure_map (measurable_sphereVec p).aemeasurable

instance (p : ℕ) : SigmaFinite (sphereMeasure p) := by
  rw [sphereMeasure]
  infer_instance

lemma sphereMeasure_orth_invariant {p : ℕ} (O : Mat p p) (hO : transp O * O = 1) :
    (sphereMeasure p).map (vecOrthCLM O) = sphereMeasure p := by
  unfold sphereMeasure
  rw [Measure.map_map]
  · have hfun : (vecOrthCLM O ∘ sphereVec p) = (sphereVec p ∘ fun g => mv O g) := by
      funext g
      exact (sphereVec_mv_orth O hO g).symm
    rw [hfun, ← Measure.map_map]
    · rw [show (fun g : Vec p => mv O g) = vecOrthCLM O from rfl,
        stdNormalVec_orth_invariant O hO]
    · exact measurable_sphereVec p
    · exact (vecOrthCLM O).measurable
  · exact (vecOrthCLM O).measurable
  · exact measurable_sphereVec p

lemma sphereMeasure_eq_zero_zero {p : ℕ} (hp : 0 < p) : sphereMeasure p {0} = 0 := by
  unfold sphereMeasure
  have hpre : sphereVec p ⁻¹' ({0} : Set (Vec p)) = ({0} : Set (Vec p)) := by
    ext g
    simp [sphereVec_eq_zero_iff]
  rw [Measure.map_apply (measurable_sphereVec p) (measurableSet_singleton 0), hpre]
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  haveI : NoAtoms (stdNormalVec p) := by
    rw [stdNormalVec]
    haveI : NoAtoms stdNormal := by
      rw [stdNormal]
      exact ProbabilityTheory.noAtoms_gaussianReal (by norm_num)
    exact Measure.pi_noAtoms ⟨0, hp⟩
  exact measure_singleton 0

noncomputable def planeRot (p : ℕ) (i j : Fin p) (r : ℝ) : Mat p p :=
  (1 : Mat p p) + (r - 1) • (Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)) +
    r • Matrix.single i j (1 : ℝ) - r • Matrix.single j i (1 : ℝ)

lemma planeRot_transpose {p : ℕ} (i j : Fin p) (r : ℝ) :
    transp (planeRot p i j r) =
      (1 : Mat p p) + (r - 1) • (Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)) -
        r • Matrix.single i j (1 : ℝ) + r • Matrix.single j i (1 : ℝ) := by
  simp [planeRot, transp, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_single]
  abel

noncomputable def signFlip (p : ℕ) (k : Fin p) : Mat p p :=
  Matrix.diagonal (fun a => if a = k then (-1 : ℝ) else 1)

lemma signFlip_transpose {p : ℕ} (k : Fin p) :
    transp (signFlip p k) = signFlip p k := by
  simpa [signFlip, transp] using
    (Matrix.diagonal_transpose (fun a : Fin p => if a = k then (-1 : ℝ) else 1))

lemma signFlip_orthogonal {p : ℕ} (k : Fin p) :
    transp (signFlip p k) * signFlip p k = 1 := by
  rw [signFlip_transpose, signFlip, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases ha : a = k <;> simp [Matrix.diagonal, ha]
  · simp [Matrix.diagonal, hab]

lemma mv_signFlip {p : ℕ} (k : Fin p) (x : Vec p) (a : Fin p) :
    mv (signFlip p k) x a = if a = k then -x k else x a := by
  rw [signFlip]
  change (Matrix.diagonal (fun i : Fin p => if i = k then (-1 : ℝ) else 1) *ᵥ x) a = _
  rw [Matrix.mulVec_diagonal]
  by_cases ha : a = k
  · subst a
    simp
  · simp [ha]

lemma mv_planeRot_self {p : ℕ} {i j : Fin p} (hij : i ≠ j) (r : ℝ) (x : Vec p) :
    mv (planeRot p i j r) x i = r * x i + r * x j := by
  rw [planeRot]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec]
  simp [hij, hij.symm]
  ring

lemma mv_planeRot_other {p : ℕ} {i j : Fin p} (hij : i ≠ j) (r : ℝ) (x : Vec p) :
    mv (planeRot p i j r) x j = r * x j - r * x i := by
  rw [planeRot]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec]
  simp [hij, hij.symm]
  ring

lemma mv_planeRot_off {p : ℕ} {i j a : Fin p} (hi : a ≠ i) (hj : a ≠ j)
    (r : ℝ) (x : Vec p) :
    mv (planeRot p i j r) x a = x a := by
  rw [planeRot]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec]
  simp [hi, hj]

lemma planeRot_dot {p : ℕ} {i j : Fin p} (hij : i ≠ j) {r : ℝ}
    (hr : r ^ 2 + r ^ 2 = 1) (x y : Vec p) :
    dot (mv (planeRot p i j r) x) (mv (planeRot p i j r) y) = dot x y := by
  let R := planeRot p i j r
  let d : Fin p → ℝ := fun k => (mv R x k) * (mv R y k) - x k * y k
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin p)) \ ({i, j} : Finset (Fin p)), d k = 0 := by
    intro k hk
    have hki : k ≠ i := by
      intro h
      subst h
      simp at hk
    have hkj : k ≠ j := by
      intro h
      subst h
      simp at hk
    have hxoff := mv_planeRot_off (i := i) (j := j) hki hkj r x
    have hyoff := mv_planeRot_off (i := i) (j := j) hki hkj r y
    change mv (planeRot p i j r) x k * mv (planeRot p i j r) y k - x k * y k = 0
    rw [hxoff, hyoff]
    ring
  have hsum_pair : (∑ k ∈ ({i, j} : Finset (Fin p)), d k) = d i + d j := by
    rw [Finset.sum_pair hij]
  have hsum_diff : dot (mv R x) (mv R y) - dot x y = ∑ k : Fin p, d k := by
    simp only [dot, dotProduct, d, Finset.sum_sub_distrib]
  have hsum_restrict : (∑ k : Fin p, d k) = ∑ k ∈ ({i, j} : Finset (Fin p)), d k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k hk hnot
    have hk' : k ∈ (Finset.univ : Finset (Fin p)) \ ({i, j} : Finset (Fin p)) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hnot
    exact hzero k hk'
  have hdi : d i = (r * x i + r * x j) * (r * y i + r * y j) - x i * y i := by
    change mv (planeRot p i j r) x i * mv (planeRot p i j r) y i - x i * y i = _
    rw [mv_planeRot_self hij, mv_planeRot_self hij]
  have hdj : d j = (r * x j - r * x i) * (r * y j - r * y i) - x j * y j := by
    change mv (planeRot p i j r) x j * mv (planeRot p i j r) y j - x j * y j = _
    rw [mv_planeRot_other hij, mv_planeRot_other hij]
  have hpair_zero : d i + d j = 0 := by
    rw [hdi, hdj]
    have h2 : 2 * r ^ 2 - 1 = 0 := by linarith
    calc
      (r * x i + r * x j) * (r * y i + r * y j) - x i * y i +
          ((r * x j - r * x i) * (r * y j - r * y i) - x j * y j)
          = (2 * r ^ 2 - 1) * (x i * y i + x j * y j) := by ring
      _ = 0 := by rw [h2]; ring
  have : dot (mv R x) (mv R y) - dot x y = 0 := by
    rw [hsum_diff, hsum_restrict, hsum_pair, hpair_zero]
  linarith

lemma planeRot_orthogonal {p : ℕ} {i j : Fin p} (hij : i ≠ j) {r : ℝ}
    (hr : r ^ 2 + r ^ 2 = 1) :
    transp (planeRot p i j r) * planeRot p i j r = 1 := by
  let R := planeRot p i j r
  let M := transp R * R
  have hM_symm : transp M = M := by
    simp [M, R, transp, Matrix.transpose_mul, Matrix.mul_assoc]
  ext a b
  have hdot := planeRot_dot (i := i) (j := j) hij hr (evec a) (evec b)
  have hM := dot_mv (mv R (evec a)) R (evec b)
  have hM' : dot (mv R (evec a)) (mv R (evec b)) = M b a := by
    rw [hM]
    have hmv : mv (transp R) (mv R (evec a)) = mv M (evec a) := by
      simp only [M, transp, mv]
      rw [Matrix.mulVec_mulVec]
    rw [hmv]
    simp [dot, evec, mv, Matrix.mulVec]
  have hba : M b a = M a b := by
    have h := congr_fun (congr_fun hM_symm a) b
    simpa [transp, M] using h
  have he : dot (evec a) (evec b) = (1 : Mat p p) a b := by
    by_cases hab : a = b
    · subst b
      simp [dot, evec, Matrix.one_apply]
    · simp [dot, evec, Matrix.one_apply, hab]
  change M a b = (1 : Mat p p) a b
  calc
    M a b = M b a := hba.symm
    _ = dot (mv R (evec a)) (mv R (evec b)) := hM'.symm
    _ = dot (evec a) (evec b) := hdot
    _ = (1 : Mat p p) a b := he

lemma stdNormalVec_noAtoms {p : ℕ} (hp : 0 < p) : NoAtoms (stdNormalVec p) := by
  rw [stdNormalVec]
  haveI : NoAtoms stdNormal := by
    rw [stdNormal]
    exact ProbabilityTheory.noAtoms_gaussianReal (by norm_num)
  exact Measure.pi_noAtoms ⟨0, hp⟩

lemma sphereMeasure_ae_dot {p : ℕ} (hp : 0 < p) :
    ∀ᵐ u ∂sphereMeasure p, dot u u = 1 := by
  have hmeas : MeasurableSet {u : Vec p | dot u u = 1} := by
    have hdot : Measurable (fun u : Vec p => dot u u) := by
      simp only [dot, dotProduct]
      measurability
    exact hdot (measurableSet_singleton 1)
  have hne : ∀ᵐ g ∂stdNormalVec p, g ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    haveI := stdNormalVec_noAtoms hp
    exact measure_singleton (0 : Vec p)
  have hmap : ∀ᵐ u ∂(stdNormalVec p).map (sphereVec p), dot u u = 1 := by
    rw [ae_map_iff (measurable_sphereVec p).aemeasurable hmeas]
    filter_upwards [hne] with g hg
    exact dot_sphereVec_self hg
  simpa [sphereMeasure] using hmap

lemma sphereMeasure_ae_abs_coord_le_one {p : ℕ} (hp : 0 < p) (i : Fin p) :
    ∀ᵐ u ∂sphereMeasure p, |u i| ≤ 1 := by
  filter_upwards [sphereMeasure_ae_dot hp] with u hu
  have hsum : (∑ k : Fin p, u k ^ 2) = 1 := by
    simpa [dot, dotProduct, sq] using hu
  have hle : u i ^ 2 ≤ 1 := by
    have := Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
    simpa [hsum] using this
  exact (sq_le_one_iff_abs_le_one (u i)).mp hle

lemma integral_sphere_comp_orth {p : ℕ} (O : Mat p p) (hO : transp O * O = 1)
    {f : Vec p → ℝ} (hf : Integrable f (sphereMeasure p)) :
    (∫ u, f (mv O u) ∂sphereMeasure p) = ∫ u, f u ∂sphereMeasure p := by
  have hmap := sphereMeasure_orth_invariant O hO
  have hg : AEMeasurable (vecOrthCLM O) (sphereMeasure p) :=
    (vecOrthCLM O).measurable.aemeasurable
  have hfm : AEStronglyMeasurable f ((sphereMeasure p).map (vecOrthCLM O)) := by
    simpa [hmap] using hf.aestronglyMeasurable
  have hchange : (∫ y, f y ∂(sphereMeasure p).map (vecOrthCLM O)) =
      ∫ u, f (vecOrthCLM O u) ∂sphereMeasure p := integral_map hg hfm
  calc
    (∫ u, f (mv O u) ∂sphereMeasure p)
        = ∫ u, f (vecOrthCLM O u) ∂sphereMeasure p := rfl
    _ = ∫ y, f y ∂(sphereMeasure p).map (vecOrthCLM O) := hchange.symm
    _ = ∫ y, f y ∂sphereMeasure p := by rw [hmap]

lemma mv_signFlip_self {p : ℕ} (i : Fin p) (x : Vec p) :
    mv (signFlip p i) x i = -x i := by
  rw [mv_signFlip]
  simp

lemma mv_signFlip_ne {p : ℕ} {i j : Fin p} (hij : j ≠ i) (x : Vec p) :
    mv (signFlip p i) x j = x j := by
  rw [mv_signFlip]
  simp [hij]

lemma integral_odd_coord_eq_zero {p : ℕ} (i : Fin p) {f : Vec p → ℝ}
    (hf : Integrable f (sphereMeasure p))
    (hodd : ∀ u, f (mv (signFlip p i) u) = -f u) :
    (∫ u, f u ∂sphereMeasure p) = 0 := by
  have hinv := integral_sphere_comp_orth (signFlip p i) (signFlip_orthogonal i) hf
  have hneg : (∫ u, f (mv (signFlip p i) u) ∂sphereMeasure p) =
      -∫ u, f u ∂sphereMeasure p := by
    rw [show (fun u => f (mv (signFlip p i) u)) = fun u => -f u from funext hodd,
      integral_neg]
  linarith

lemma sphere_ae_integrable_sq (p : ℕ) (hp : 0 < p) (i : Fin p) :
    Integrable (fun u : Vec p => u i ^ 2) (sphereMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : Vec p => u i ^ 2) (sphereMeasure p) := by
    have hcoord : Measurable (fun u : Vec p => u i) := measurable_pi_apply i
    simpa [sq] using (hcoord.mul hcoord).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [sphereMeasure_ae_abs_coord_le_one hp i] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u i))]
  have hsq : |u i| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (u i)]
  simpa [sq_abs] using hsq

lemma sphere_ae_integrable_prod2 (p : ℕ) (hp : 0 < p) (i j : Fin p) :
    Integrable (fun u : Vec p => u i * u j) (sphereMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : Vec p => u i * u j) (sphereMeasure p) := by
    exact ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [sphereMeasure_ae_abs_coord_le_one hp i,
    sphereMeasure_ae_abs_coord_le_one hp j] with u hi hj
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ hi (abs_nonneg _) hj

lemma sphere_ae_integrable_coord_pow (p : ℕ) (hp : 0 < p) (i : Fin p) (n : ℕ) :
    Integrable (fun u : Vec p => u i ^ n) (sphereMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : Vec p => u i ^ n) (sphereMeasure p) := by
    exact ((measurable_pi_apply i).pow_const n).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [sphereMeasure_ae_abs_coord_le_one hp i] with u hu
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hu

lemma sphere_ae_integrable_cube_mul (p : ℕ) (hp : 0 < p) (i j : Fin p) :
    Integrable (fun u : Vec p => u i ^ 3 * u j) (sphereMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : Vec p => u i ^ 3 * u j) (sphereMeasure p) := by
    exact (((measurable_pi_apply i).pow_const 3).mul (measurable_pi_apply j)).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [sphereMeasure_ae_abs_coord_le_one hp i,
    sphereMeasure_ae_abs_coord_le_one hp j] with u hi hj
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hi) (abs_nonneg _) hj

lemma sphere_ae_integrable_sq_mul_sq (p : ℕ) (hp : 0 < p) (i j : Fin p) :
    Integrable (fun u : Vec p => u i ^ 2 * u j ^ 2) (sphereMeasure p) := by
  have hmeas : AEStronglyMeasurable (fun u : Vec p => u i ^ 2 * u j ^ 2) (sphereMeasure p) := by
    exact (((measurable_pi_apply i).pow_const 2).mul
      ((measurable_pi_apply j).pow_const 2)).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [sphereMeasure_ae_abs_coord_le_one hp i,
    sphereMeasure_ae_abs_coord_le_one hp j] with u hi hj
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hi) (sq_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hj)

lemma integral_sphere_coord_sq_eq_swap {p : ℕ} (i j : Fin p) :
    (∫ u : Vec p, u i ^ 2 ∂sphereMeasure p) =
      ∫ u : Vec p, u j ^ 2 ∂sphereMeasure p := by
  let S : Mat p p := Matrix.swap ℝ i j
  have hS : transp S * S = 1 := by
    simp [S, transp, Matrix.transpose_swap, Matrix.swap_mul_self]
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hf : Integrable (fun u : Vec p => u j ^ 2) (sphereMeasure p) :=
    sphere_ae_integrable_coord_pow p hp j 2
  have h := integral_sphere_comp_orth S hS hf
  have hfun : (fun u : Vec p => (mv S u) j ^ 2) = fun u => u i ^ 2 := by
    funext u
    rw [show mv S u = Matrix.swap ℝ i j *ᵥ u from rfl]
    simp [Matrix.swap, Matrix.permMatrix_mulVec, Equiv.swap_apply_right]
  rw [hfun] at h
  exact h

lemma integral_sphere_coord_four_eq_swap {p : ℕ} (hp : 0 < p) (i j : Fin p) :
    (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) =
      ∫ u : Vec p, u j ^ 4 ∂sphereMeasure p := by
  let S : Mat p p := Matrix.swap ℝ i j
  have hS : transp S * S = 1 := by
    simp [S, transp, Matrix.transpose_swap, Matrix.swap_mul_self]
  have hf : Integrable (fun u : Vec p => u j ^ 4) (sphereMeasure p) :=
    sphere_ae_integrable_coord_pow p hp j 4
  have h := integral_sphere_comp_orth S hS hf
  have hfun : (fun u : Vec p => (mv S u) j ^ 4) = fun u => u i ^ 4 := by
    funext u
    rw [show mv S u = Matrix.swap ℝ i j *ᵥ u from rfl]
    simp [Matrix.swap, Matrix.permMatrix_mulVec, Equiv.swap_apply_right]
  rw [hfun] at h
  exact h

lemma integral_sphere_cube_mul_eq_zero {p : ℕ} (hp : 0 < p) {i j : Fin p} (hij : i ≠ j) :
    (∫ u : Vec p, u i ^ 3 * u j ∂sphereMeasure p) = 0 := by
  refine integral_odd_coord_eq_zero i (sphere_ae_integrable_cube_mul p hp i j) ?_
  intro u
  rw [show mv (signFlip p i) u = signFlip p i *ᵥ u from rfl]
  simp only [mv_signFlip]
  simp [hij.symm]
  ring

lemma integral_sphere_mul_cube_eq_zero {p : ℕ} (hp : 0 < p) {i j : Fin p} (hij : i ≠ j) :
    (∫ u : Vec p, u i * u j ^ 3 ∂sphereMeasure p) = 0 := by
  have hint : Integrable (fun u : Vec p => u i * u j ^ 3) (sphereMeasure p) := by
    simpa [mul_comm] using sphere_ae_integrable_cube_mul p hp j i
  refine integral_odd_coord_eq_zero (f := fun u : Vec p => u i * u j ^ 3) j hint ?_
  intro u
  rw [show mv (signFlip p j) u = signFlip p j *ᵥ u from rfl]
  simp only [mv_signFlip]
  simp [hij]
  ring

lemma integral_sphere_coord_sq {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (∫ u : Vec p, u i ^ 2 ∂sphereMeasure p) = 1 / (p : ℝ) := by
  let c := ∫ u : Vec p, u i ^ 2 ∂sphereMeasure p
  have hconst : ∀ j : Fin p,
      c = ∫ u : Vec p, u j ^ 2 ∂sphereMeasure p := by
    intro j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact integral_sphere_coord_sq_eq_swap i j
  have hsum_int : (∫ u : Vec p, ∑ j : Fin p, u j ^ 2 ∂sphereMeasure p) =
      ∑ j : Fin p, ∫ u : Vec p, u j ^ 2 ∂sphereMeasure p := by
    exact integral_finset_sum Finset.univ (fun j _ => sphere_ae_integrable_coord_pow p hp j 2)
  have hdot : (∫ u : Vec p, ∑ j : Fin p, u j ^ 2 ∂sphereMeasure p) = 1 := by
    have hcongr : (fun u : Vec p => ∑ j : Fin p, u j ^ 2) = fun u => dot u u := by
      funext u; simp [dot, dotProduct, sq]
    rw [hcongr]
    have h1 : (fun u : Vec p => dot u u) =ᵐ[sphereMeasure p] fun _ => (1 : ℝ) := by
      filter_upwards [sphereMeasure_ae_dot hp] with u hu
      simpa using hu
    rw [integral_congr_ae h1, integral_const]
    simp
  have hsum : (∑ j : Fin p, ∫ u : Vec p, u j ^ 2 ∂sphereMeasure p) = (p : ℝ) * c := by
    calc
      (∑ j : Fin p, ∫ u : Vec p, u j ^ 2 ∂sphereMeasure p)
          = ∑ j : Fin p, c := by
              refine Finset.sum_congr rfl ?_; intro j _
              exact (hconst j).symm
      _ = (p : ℝ) * c := by simp
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hmul : (p : ℝ) * c = 1 := by simpa [hsum] using (hsum_int.symm.trans hdot)
  rw [mul_comm] at hmul
  dsimp [c] at hmul ⊢
  exact eq_div_of_mul_eq hpR hmul

noncomputable def halfSqrt2Inv : ℝ := Real.sqrt (1 / 2 : ℝ)

lemma halfSqrt2Inv_sq : halfSqrt2Inv ^ 2 = 1 / 2 := by
  unfold halfSqrt2Inv
  rw [Real.sq_sqrt]
  norm_num

lemma halfSqrt2Inv_norm : halfSqrt2Inv ^ 2 + halfSqrt2Inv ^ 2 = 1 := by
  rw [halfSqrt2Inv_sq]
  norm_num

lemma integral_sphere_four_relation {p : ℕ} (hp : 0 < p) {i j : Fin p} (hij : i ≠ j) :
    (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) =
      3 * ∫ u : Vec p, u i ^ 2 * u j ^ 2 ∂sphereMeasure p := by
  let r := halfSqrt2Inv
  let R := planeRot p i j r
  have hR : transp R * R = 1 := planeRot_orthogonal hij halfSqrt2Inv_norm
  let f : Vec p → ℝ := fun u => u i ^ 4
  have hf : Integrable f (sphereMeasure p) := sphere_ae_integrable_coord_pow p hp i 4
  have hinv := integral_sphere_comp_orth R hR hf
  have hleft : (∫ u : Vec p, f (mv R u) ∂sphereMeasure p) =
      (1 / 4 : ℝ) * ∫ u : Vec p, (u i + u j) ^ 4 ∂sphereMeasure p := by
    have hfun : (fun u : Vec p => f (mv R u)) =
        fun u => (1 / 4 : ℝ) * (u i + u j) ^ 4 := by
      funext u
      dsimp [f, R]
      rw [mv_planeRot_self hij]
      have hr4 : r ^ 4 = (1 / 2 : ℝ) ^ 2 := by
        rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, halfSqrt2Inv_sq]
      calc
        (r * u i + r * u j) ^ 4 = (r * (u i + u j)) ^ 4 := by ring
        _ = r ^ 4 * (u i + u j) ^ 4 := by ring
        _ = (1 / 4 : ℝ) * (u i + u j) ^ 4 := by rw [hr4]; ring
    rw [hfun, integral_const_mul]
  have hplus : (∫ u : Vec p, (u i + u j) ^ 4 ∂sphereMeasure p) =
      (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) +
        4 * (∫ u : Vec p, u i ^ 3 * u j ∂sphereMeasure p) +
        6 * (∫ u : Vec p, u i ^ 2 * u j ^ 2 ∂sphereMeasure p) +
        4 * (∫ u : Vec p, u i * u j ^ 3 ∂sphereMeasure p) +
        (∫ u : Vec p, u j ^ 4 ∂sphereMeasure p) := by
    have expand : ∀ u : Vec p, (u i + u j) ^ 4 =
        u i ^ 4 + 4 * (u i ^ 3 * u j) + 6 * (u i ^ 2 * u j ^ 2) +
          4 * (u i * u j ^ 3) + u j ^ 4 := by intro u; ring
    simp_rw [expand]
    have hi4 := sphere_ae_integrable_coord_pow p hp i 4
    have hj4 := sphere_ae_integrable_coord_pow p hp j 4
    have h31 := sphere_ae_integrable_cube_mul p hp i j
    have h13 := sphere_ae_integrable_cube_mul p hp j i
    have h22 := sphere_ae_integrable_sq_mul_sq p hp i j
    have h13' : Integrable (fun u : Vec p => 4 * (u i * u j ^ 3)) (sphereMeasure p) := by
      simpa [mul_comm] using h13.const_mul 4
    let f1 : Vec p → ℝ := fun u => u i ^ 4
    let f2 : Vec p → ℝ := fun u => 4 * (u i ^ 3 * u j)
    let f3 : Vec p → ℝ := fun u => 6 * (u i ^ 2 * u j ^ 2)
    let f4 : Vec p → ℝ := fun u => 4 * (u i * u j ^ 3)
    let f5 : Vec p → ℝ := fun u => u j ^ 4
    have I1 : Integrable f1 (sphereMeasure p) := hi4
    have I2 : Integrable f2 (sphereMeasure p) := h31.const_mul 4
    have I3 : Integrable f3 (sphereMeasure p) := h22.const_mul 6
    have I4 : Integrable f4 (sphereMeasure p) := h13'
    have I5 : Integrable f5 (sphereMeasure p) := hj4
    have hreassoc : (fun u : Vec p => u i ^ 4 + 4 * (u i ^ 3 * u j) +
          6 * (u i ^ 2 * u j ^ 2) + 4 * (u i * u j ^ 3) + u j ^ 4) =
        fun u => (f1 u + f2 u) + (f3 u + (f4 u + f5 u)) := by
      funext u
      dsimp [f1, f2, f3, f4, f5]
      ring
    rw [hreassoc]
    have h12 : (∫ u, (f1 u + f2 u) ∂sphereMeasure p) =
        (∫ u, f1 u ∂sphereMeasure p) + (∫ u, f2 u ∂sphereMeasure p) :=
      integral_add I1 I2
    have h45 : (∫ u, (f4 u + f5 u) ∂sphereMeasure p) =
        (∫ u, f4 u ∂sphereMeasure p) + (∫ u, f5 u ∂sphereMeasure p) :=
      integral_add I4 I5
    have h345 : (∫ u, (f3 u + (f4 u + f5 u)) ∂sphereMeasure p) =
        (∫ u, f3 u ∂sphereMeasure p) +
          ((∫ u, f4 u ∂sphereMeasure p) + (∫ u, f5 u ∂sphereMeasure p)) := by
      have h := integral_add I3 (I4.add I5)
      simpa [Pi.add_apply, h45] using h
    calc
      (∫ u, ((f1 u + f2 u) + (f3 u + (f4 u + f5 u))) ∂sphereMeasure p)
          = (∫ u, (f1 u + f2 u) ∂sphereMeasure p) +
            (∫ u, (f3 u + (f4 u + f5 u)) ∂sphereMeasure p) := by
              exact integral_add (I1.add I2) (I3.add (I4.add I5))
      _ = ((∫ u, f1 u ∂sphereMeasure p) + (∫ u, f2 u ∂sphereMeasure p)) +
            ((∫ u, f3 u ∂sphereMeasure p) +
              ((∫ u, f4 u ∂sphereMeasure p) + (∫ u, f5 u ∂sphereMeasure p))) := by
              rw [h12, h345]
      _ = (∫ u, u i ^ 4 ∂sphereMeasure p) +
            4 * (∫ u, u i ^ 3 * u j ∂sphereMeasure p) +
            6 * (∫ u, u i ^ 2 * u j ^ 2 ∂sphereMeasure p) +
            4 * (∫ u, u i * u j ^ 3 ∂sphereMeasure p) +
            (∫ u, u j ^ 4 ∂sphereMeasure p) := by
              simp only [f1, f2, f3, f4, f5, integral_const_mul]
              ring
  rw [hleft, hplus, integral_sphere_cube_mul_eq_zero hp hij,
    integral_sphere_mul_cube_eq_zero hp hij, integral_sphere_coord_four_eq_swap hp i j] at hinv
  have hui := integral_sphere_coord_four_eq_swap hp i j
  linarith

lemma integral_sphere_coord_four {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) =
      3 / ((p : ℝ) * ((p : ℝ) + 2)) := by
  let A := ∫ u : Vec p, u i ^ 4 ∂sphereMeasure p
  have hAconst : ∀ j : Fin p, (∫ u : Vec p, u j ^ 4 ∂sphereMeasure p) = A := by
    intro j
    exact integral_sphere_coord_four_eq_swap hp j i
  have hB : ∀ j l : Fin p, j ≠ l →
      (∫ u : Vec p, u j ^ 2 * u l ^ 2 ∂sphereMeasure p) = A / 3 := by
    intro j l hjl
    have hrel := integral_sphere_four_relation hp (i := j) (j := l) hjl
    rw [hAconst j] at hrel
    linarith
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hnorm2 : (∫ u : Vec p, (∑ j : Fin p, u j ^ 2) ^ 2 ∂sphereMeasure p) = 1 := by
    have hcongr : (fun u : Vec p => (∑ j : Fin p, u j ^ 2) ^ 2) =
        fun u => (dot u u) ^ 2 := by
      funext u; simp [dot, dotProduct, sq]
    rw [hcongr]
    have h1 : (fun u : Vec p => (dot u u) ^ 2) =ᵐ[sphereMeasure p] fun _ => (1 : ℝ) := by
      filter_upwards [sphereMeasure_ae_dot hp] with u hu
      simp [hu]
    rw [integral_congr_ae h1, integral_const]
    simp
  have hsq_expand : (∫ u : Vec p, (∑ j : Fin p, u j ^ 2) ^ 2 ∂sphereMeasure p) =
      ∑ j : Fin p, ∑ l : Fin p,
        ∫ u : Vec p, u j ^ 2 * u l ^ 2 ∂sphereMeasure p := by
    have hfun : (fun u : Vec p => (∑ j : Fin p, u j ^ 2) ^ 2) =
        fun u => ∑ j : Fin p, ∑ l : Fin p, u j ^ 2 * u l ^ 2 := by
      funext u
      rw [sq, Finset.sum_mul_sum]
    rw [hfun]
    have hint2 : ∀ j l : Fin p,
        Integrable (fun u : Vec p => u j ^ 2 * u l ^ 2) (sphereMeasure p) :=
      fun j l => sphere_ae_integrable_sq_mul_sq p hp j l
    rw [integral_finset_sum Finset.univ (fun j _ =>
      integrable_finset_sum Finset.univ (fun l _ => hint2 j l))]
    refine Finset.sum_congr rfl ?_; intro j _
    exact integral_finset_sum Finset.univ (fun l _ => hint2 j l)
  have hdiag : ∀ j : Fin p,
      (∫ u : Vec p, u j ^ 2 * u j ^ 2 ∂sphereMeasure p) = A := by
    intro j
    have hfun : (fun u : Vec p => u j ^ 2 * u j ^ 2) = fun u => u j ^ 4 := by
      funext u; ring
    rw [hfun, hAconst j]
  have hinner : ∀ j : Fin p,
      (∑ l : Fin p, ∫ u : Vec p, u j ^ 2 * u l ^ 2 ∂sphereMeasure p) =
        A + ((p : ℝ) - 1) * (A / 3) := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag j]
    congr 1
    calc
      (∑ l ∈ Finset.univ.erase j,
          ∫ u : Vec p, u j ^ 2 * u l ^ 2 ∂sphereMeasure p)
          = ∑ l ∈ Finset.univ.erase j, (A / 3) := by
              refine Finset.sum_congr rfl ?_
              intro l hl
              exact hB j l (Ne.symm (Finset.ne_of_mem_erase hl))
      _ = ((Finset.univ.erase j).card : ℝ) * (A / 3) := by simp
      _ = ((p : ℝ) - 1) * (A / 3) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
            rw [Finset.card_univ, Fintype.card_fin]
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.succ_le_of_lt hp)]
              simp
            rw [hcast]
  have htotal : ((p : ℝ) * ((p : ℝ) + 2) / 3) * A = 1 := by
    rw [← hnorm2, hsq_expand]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hp2 : (p : ℝ) * ((p : ℝ) + 2) ≠ 0 :=
    mul_ne_zero hpR (by positivity)
  have hmul : ((p : ℝ) * ((p : ℝ) + 2)) * A = 3 := by
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    field_simp [h3] at htotal
    simpa [mul_assoc] using htotal
  rw [eq_div_iff hp2]
  calc
    (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) * ((p : ℝ) * ((p : ℝ) + 2))
        = ((p : ℝ) * ((p : ℝ) + 2)) *
            (∫ u : Vec p, u i ^ 4 ∂sphereMeasure p) := by ring
    _ = 3 := by simpa [A] using hmul

lemma integral_sphere_sq_mul_sq {p : ℕ} (hp : 0 < p) {i j : Fin p} (hij : i ≠ j) :
    (∫ u : Vec p, u i ^ 2 * u j ^ 2 ∂sphereMeasure p) =
      1 / ((p : ℝ) * ((p : ℝ) + 2)) := by
  have hrel := integral_sphere_four_relation hp hij
  rw [integral_sphere_coord_four hp i] at hrel
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hp2 : (p : ℝ) * ((p : ℝ) + 2) ≠ 0 :=
    mul_ne_zero hpR (by positivity)
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  field_simp [hpR, hp2, h3] at hrel ⊢
  linarith
end WishartTools

noncomputable def finiteTp (p : ℕ) (x : Vec p) : ℝ :=
  nrm2 x / Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))

noncomputable def finitePhi (c f t : ℝ) : ℝ := f * t / (1 + c * f * t)

noncomputable def finiteCenterEq (p : ℕ) (κ c f : ℝ) : ℝ :=
  κ * f +
    (∫ x : Vec p, finitePhi c f (finiteTp p x) ∂stdNormalVec p) - 1

noncomputable def finiteCenter (p : ℕ) (κ c : ℝ) : ℝ :=
  if h : ∃ f : ℝ, 0 ≤ f ∧ finiteCenterEq p κ c f = 0 then Classical.choose h else 0

noncomputable def f1 (κ c : ℝ) : ℝ :=
  (-(1 - c + κ) + Real.sqrt ((1 - c + κ) ^ 2 + 4 * c * κ)) / (2 * c * κ)

namespace FiniteCenterInternal

lemma stdNormal_integral_sq :
    (∫ x : ℝ, x ^ 2 ∂stdNormal) = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply, id_eq] at h
  change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1
  simpa using h.symm

lemma stdNormal_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) stdNormal := by
  rw [stdNormal]
  exact integrable_pow_of_mem_interior_integrableExpSet (by simp) n

lemma deriv_exp_half (t : ℝ) :
    deriv (fun s : ℝ => Real.exp (s ^ 2 / 2)) t =
      t * Real.exp (t ^ 2 / 2) := by
  have hd : HasDerivAt (fun (u : ℝ) => u ^ 2 / 2) t t := by
    have h := (hasDerivAt_pow 2 t).div_const 2
    convert h using 1
    norm_num
  have h := hd.exp
  have h' : HasDerivAt (fun (s : ℝ) => Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    convert h using 1
    ring
  exact h'.deriv

lemma deriv2_exp_half (t : ℝ) :
    deriv (fun s : ℝ => deriv (fun u : ℝ => Real.exp (u ^ 2 / 2)) s) t =
      (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => deriv (fun u : ℝ => Real.exp (u ^ 2 / 2)) s) =
      fun s => s * Real.exp (s ^ 2 / 2) := by
    ext s; rw [deriv_exp_half]
  rw [hfun]
  have hd1 : HasDerivAt (fun (s : ℝ) => s) 1 t := hasDerivAt_id t
  have hd2 : HasDerivAt (fun (s : ℝ) => Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    have hd : HasDerivAt (fun (u : ℝ) => u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1
      norm_num
    have h := hd.exp
    convert h using 1
    ring
  have h := hd1.mul hd2
  have h' : HasDerivAt (fun (s : ℝ) => s * Real.exp (s ^ 2 / 2))
      ((1 + t ^ 2) * Real.exp (t ^ 2 / 2)) t := by
    convert h using 1
    ring
  exact h'.deriv

lemma deriv3_exp_half (t : ℝ) :
    deriv (fun s : ℝ => deriv (fun u : ℝ => deriv (fun v : ℝ => Real.exp (v ^ 2 / 2)) u) s) t =
      (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => deriv (fun u : ℝ => deriv (fun v : ℝ => Real.exp (v ^ 2 / 2)) u) s) =
      fun s => (1 + s ^ 2) * Real.exp (s ^ 2 / 2) := by
    ext s; rw [deriv2_exp_half]
  rw [hfun]
  have hd1 : HasDerivAt (fun (s : ℝ) => 1 + s ^ 2) (2 * t) t := by
    have h1 : HasDerivAt (fun (s : ℝ) => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa using h1.const_add 1
  have hd2 : HasDerivAt (fun (s : ℝ) => Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    have hd : HasDerivAt (fun (u : ℝ) => u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1
      norm_num
    have h := hd.exp
    convert h using 1
    ring
  have h := hd1.mul hd2
  have h' : HasDerivAt (fun (s : ℝ) => (1 + s ^ 2) * Real.exp (s ^ 2 / 2))
      ((3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) t := by
    convert h using 1
    ring
  exact h'.deriv

lemma deriv4_exp_half (t : ℝ) :
    deriv (fun s : ℝ => deriv (fun u : ℝ => deriv (fun v : ℝ => deriv (fun w : ℝ => Real.exp (w ^ 2 / 2)) v) u) s) t =
      (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => deriv (fun u : ℝ => deriv (fun v : ℝ => deriv (fun w : ℝ => Real.exp (w ^ 2 / 2)) v) u) s) =
      fun s => (3 * s + s ^ 3) * Real.exp (s ^ 2 / 2) := by
    ext s; rw [deriv3_exp_half]
  rw [hfun]
  have hd1 : HasDerivAt (fun (s : ℝ) => 3 * s + s ^ 3) (3 + 3 * t ^ 2) t := by
    have h1 : HasDerivAt (fun (s : ℝ) => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun (s : ℝ) => s ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t)
    have h3 : HasDerivAt (fun (s : ℝ) => 3 * s) (3 * 1) t := h1.const_mul 3
    convert h3.add h2 using 1
    ring
  have hd2 : HasDerivAt (fun (s : ℝ) => Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    have hd : HasDerivAt (fun (u : ℝ) => u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1
      norm_num
    have h := hd.exp
    convert h using 1
    ring
  have h := hd1.mul hd2
  have h' : HasDerivAt (fun (s : ℝ) => (3 * s + s ^ 3) * Real.exp (s ^ 2 / 2))
      ((3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2)) t := by
    convert h using 1
    ring
  exact h'.deriv

lemma stdNormal_integral_fourth :
    (∫ x : ℝ, x ^ 4 ∂stdNormal) = 3 := by
  change (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by simp
  have h := iteratedDeriv_mgf_zero h0 4
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
    simpa using mgf_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [hmgf] at h
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have h4 : iteratedDeriv 4 f = deriv (iteratedDeriv 3 f) := by
    simpa using iteratedDeriv_succ (n := 3) (f := f)
  have h3 : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := by
    simpa using iteratedDeriv_succ (n := 2) (f := f)
  have h2 : iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) := by
    simpa using iteratedDeriv_succ (n := 1) (f := f)
  have h1 : iteratedDeriv 1 f = deriv (iteratedDeriv 0 f) := by
    simpa using iteratedDeriv_succ (n := 0) (f := f)
  have hiter : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 =
      deriv (fun s : ℝ => deriv (fun u : ℝ => deriv (fun v : ℝ =>
        deriv (fun w : ℝ => Real.exp (w ^ 2 / 2)) v) u) s) 0 := by
    dsimp [f]
    rw [h4, h3, h2, h1]
    simp only [iteratedDeriv_zero]
    rfl
  rw [hiter, deriv4_exp_half] at h
  simp only [Pi.pow_apply] at h
  norm_num at h
  simpa using h.symm

lemma integrable_coord_sq {p : ℕ} (i : Fin p) :
    Integrable (fun x : Fin p → ℝ => (x i) ^ 2) (Measure.pi (fun _ : Fin p => stdNormal)) := by
  have h1 : Integrable (fun x : ℝ => x ^ 2) stdNormal := stdNormal_integrable_pow 2
  let h : Fin p → ℝ → ℝ := fun k => if k = i then (fun y => y ^ 2) else (fun _ => 1)
  have hfun : (fun x : Fin p → ℝ => (x i) ^ 2) = fun x => ∏ k, h k (x k) := by
    ext x
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro k _ hk; simp [h, hk]
    · intro hi; simp at hi
  rw [hfun]
  apply Integrable.fintype_prod
  intro k
  by_cases hk : k = i
  · subst hk; simpa [h] using h1
  · simp [h, hk]

lemma integral_coord_sq {p : ℕ} (i : Fin p) :
    (∫ x : Fin p → ℝ, (x i) ^ 2 ∂Measure.pi (fun _ : Fin p => stdNormal)) = 1 := by
  let h : Fin p → ℝ → ℝ := fun k => if k = i then (fun y => y ^ 2) else (fun _ => 1)
  have hfun : (fun x : Fin p → ℝ => (x i) ^ 2) = fun x => ∏ k, h k (x k) := by
    ext x
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro k _ hk; simp [h, hk]
    · intro hi; simp at hi
  rw [hfun, integral_fintype_prod_eq_prod]
  have hprod : (∏ k, ∫ y : ℝ, h k y ∂stdNormal) = 1 := by
    rw [Finset.prod_eq_single i]
    · simp [h, stdNormal_integral_sq]
    · intro k _ hk
      simp [h, hk]
    · intro hi; simp at hi
  simpa using hprod

lemma integrable_coord_sq_mul {p : ℕ} (i j : Fin p) :
    Integrable (fun x : Fin p → ℝ => (x i) ^ 2 * (x j) ^ 2)
      (Measure.pi (fun _ : Fin p => stdNormal)) := by
  by_cases hij : i = j
  · subst hij
    let h : Fin p → ℝ → ℝ := fun k => if k = i then (fun y => y ^ 4) else (fun _ => 1)
    have hfun : (fun x : Fin p → ℝ => (x i) ^ 2 * (x i) ^ 2) = fun x => ∏ k, h k (x k) := by
      ext x
      rw [Finset.prod_eq_single i]
      · simp [h]; ring
      · intro k _ hk; simp [h, hk]
      · intro hi; simp at hi
    rw [hfun]
    apply Integrable.fintype_prod
    intro k
    by_cases hk : k = i
    · subst hk; simpa [h] using (stdNormal_integrable_pow 4)
    · simp [h, hk]
  · let h : Fin p → ℝ → ℝ := fun k =>
        if k = i then (fun y => y ^ 2) else if k = j then (fun y => y ^ 2) else (fun _ => 1)
    have hfun : (fun x : Fin p → ℝ => (x i) ^ 2 * (x j) ^ 2) = fun x => ∏ k, h k (x k) := by
      ext x
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun k => h k (x k))]
      have hjmem : j ∈ Finset.univ \ {i} := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simpa using (Ne.symm hij)⟩
      rw [Finset.prod_eq_single_of_mem j hjmem]
      · simp [h, Ne.symm hij]
      · intro b hb hbj
        have hbi : b ≠ i := by simpa using hb
        simp [h, hbi, hbj]
    rw [hfun]
    apply Integrable.fintype_prod
    intro k
    have h1 : Integrable (fun x : ℝ => x ^ 2) stdNormal := stdNormal_integrable_pow 2
    by_cases hki : k = i
    · subst hki; simpa [h] using h1
    · by_cases hkj : k = j
      · subst hkj; simpa [h, hki] using h1
      · simp [h, hki, hkj]

lemma integral_coord_sq_mul {p : ℕ} (i j : Fin p) :
    (∫ x : Fin p → ℝ, (x i) ^ 2 * (x j) ^ 2
      ∂Measure.pi (fun _ : Fin p => stdNormal)) = if i = j then 3 else 1 := by
  split_ifs with hij
  · subst hij
    let h : Fin p → ℝ → ℝ := fun k => if k = i then (fun y => y ^ 4) else (fun _ => 1)
    have hfun : (fun x : Fin p → ℝ => (x i) ^ 2 * (x i) ^ 2) = fun x => ∏ k, h k (x k) := by
      ext x
      rw [Finset.prod_eq_single i]
      · simp [h]; ring
      · intro k _ hk; simp [h, hk]
      · intro hi; simp at hi
    rw [hfun, integral_fintype_prod_eq_prod]
    have hprod : (∏ k, ∫ y : ℝ, h k y ∂stdNormal) = 3 := by
      rw [Finset.prod_eq_single i]
      · simp [h, stdNormal_integral_fourth]
      · intro k _ hk; simp [h, hk]
      · intro hi; simp at hi
    simpa using hprod
  · let h : Fin p → ℝ → ℝ := fun k =>
        if k = i then (fun y => y ^ 2) else if k = j then (fun y => y ^ 2) else (fun _ => 1)
    have hfun : (fun x : Fin p → ℝ => (x i) ^ 2 * (x j) ^ 2) = fun x => ∏ k, h k (x k) := by
      ext x
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun k => h k (x k))]
      have hjmem : j ∈ Finset.univ \ {i} := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simpa using (Ne.symm hij)⟩
      rw [Finset.prod_eq_single_of_mem j hjmem]
      · simp [h, Ne.symm hij]
      · intro b hb hbj
        have hbi : b ≠ i := by simpa using hb
        simp [h, hbi, hbj]
    rw [hfun, integral_fintype_prod_eq_prod]
    have hprod : (∏ k, ∫ y : ℝ, h k y ∂stdNormal) = 1 := by
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun k => ∫ y, h k y ∂stdNormal)]
      have hjmem : j ∈ Finset.univ \ {i} := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, by simpa using (Ne.symm hij)⟩
      rw [Finset.prod_eq_single_of_mem j hjmem]
      · simp [h, Ne.symm hij, stdNormal_integral_sq]
      · intro b hb hbj
        have hbi : b ≠ i := by simpa using hb
        simp [h, hbi, hbj]
    simpa using hprod

lemma nrm2_eq_sum {p : ℕ} (x : Fin p → ℝ) :
    nrm2 x = ∑ i, (x i) ^ 2 := by
  simp [nrm2, dot, dotProduct, sq]

lemma nrm2_nonneg {p : ℕ} (x : Fin p → ℝ) : 0 ≤ nrm2 x := by
  rw [nrm2_eq_sum]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma nrm2_sq_eq_sum {p : ℕ} (x : Fin p → ℝ) :
    (nrm2 x) ^ 2 = ∑ i, ∑ j, (x i) ^ 2 * (x j) ^ 2 := by
  rw [nrm2_eq_sum, sq, Finset.sum_mul_sum]

lemma integral_nrm2 {p : ℕ} :
    (∫ x : Fin p → ℝ, nrm2 x ∂stdNormalVec p) = p := by
  have hfun : (fun x : Fin p → ℝ => nrm2 x) = fun x => ∑ i, (x i) ^ 2 := by
    ext x; exact nrm2_eq_sum x
  calc
    (∫ x : Fin p → ℝ, nrm2 x ∂stdNormalVec p)
        = ∫ x : Fin p → ℝ, ∑ i, (x i) ^ 2 ∂stdNormalVec p := by rw [hfun]
    _ = ∑ i : Fin p, ∫ x : Fin p → ℝ, (x i) ^ 2 ∂stdNormalVec p :=
        integral_finset_sum Finset.univ (fun i _ => integrable_coord_sq i)
    _ = ∑ i : Fin p, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact integral_coord_sq i
    _ = (p : ℝ) := by simp

lemma integral_nrm2_sq {p : ℕ} :
    (∫ x : Fin p → ℝ, (nrm2 x) ^ 2 ∂stdNormalVec p) = (p : ℝ) ^ 2 + 2 * p := by
  have hfun : (fun x : Fin p → ℝ => (nrm2 x) ^ 2) =
      fun x => ∑ i, ∑ j, (x i) ^ 2 * (x j) ^ 2 := by
    ext x; exact nrm2_sq_eq_sum x
  have hsumj : ∀ i : Fin p, (∑ j : Fin p, (if i = j then (3 : ℝ) else 1)) = (p : ℝ) + 2 := by
    intro i
    have h0 : (∑ j : Fin p, (if i = j then (3 : ℝ) else 1)) =
        (∑ j : Fin p, (1 : ℝ)) + (∑ j : Fin p, (if i = j then (2 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      split_ifs <;> ring
    rw [h0]
    simp [Finset.sum_ite_eq]
  calc
    (∫ x : Fin p → ℝ, (nrm2 x) ^ 2 ∂stdNormalVec p)
        = ∫ x : Fin p → ℝ, ∑ i, ∑ j, (x i) ^ 2 * (x j) ^ 2 ∂stdNormalVec p := by
          rw [hfun]
    _ = ∑ i : Fin p, ∫ x : Fin p → ℝ, ∑ j, (x i) ^ 2 * (x j) ^ 2 ∂stdNormalVec p := by
        exact integral_finset_sum Finset.univ (fun i _ =>
          integrable_finset_sum Finset.univ (fun j _ => integrable_coord_sq_mul i j))
    _ = ∑ i : Fin p, ∑ j : Fin p, ∫ x : Fin p → ℝ, (x i) ^ 2 * (x j) ^ 2 ∂stdNormalVec p := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact integral_finset_sum Finset.univ (fun j _ => integrable_coord_sq_mul i j)
    _ = ∑ i : Fin p, ∑ j : Fin p, (if i = j then (3 : ℝ) else 1) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        exact integral_coord_sq_mul i j
    _ = ∑ i : Fin p, ((p : ℝ) + 2) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact hsumj i
    _ = (p : ℝ) ^ 2 + 2 * p := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring


lemma integrable_nrm2 {p : ℕ} :
    Integrable (fun x : Fin p → ℝ => nrm2 x) (stdNormalVec p) := by
  have hfun : (fun x : Fin p → ℝ => nrm2 x) = fun x => ∑ i, (x i) ^ 2 := by
    ext x; exact nrm2_eq_sum x
  rw [hfun]
  exact integrable_finset_sum Finset.univ (fun i _ => integrable_coord_sq i)

lemma integrable_nrm2_sq {p : ℕ} :
    Integrable (fun x : Fin p → ℝ => (nrm2 x) ^ 2) (stdNormalVec p) := by
  have hfun : (fun x : Fin p → ℝ => (nrm2 x) ^ 2) =
      fun x => ∑ i, ∑ j, (x i) ^ 2 * (x j) ^ 2 := by
    ext x; exact nrm2_sq_eq_sum x
  rw [hfun]
  exact integrable_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => integrable_coord_sq_mul i j))

lemma finiteTp_denom_pos {p : ℕ} (hp : 0 < p) :
    0 < Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)) := by
  apply Real.sqrt_pos.mpr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith

lemma finiteTp_denom_sq {p : ℕ} (hp : 0 < p) :
    (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))) ^ 2 = (p : ℝ) ^ 2 + 2 * (p : ℝ) := by
  rw [Real.sq_sqrt]
  positivity

lemma finiteTp_nonneg {p : ℕ} (x : Fin p → ℝ) : 0 ≤ finiteTp p x := by
  unfold finiteTp
  exact div_nonneg (nrm2_nonneg x) (Real.sqrt_nonneg _)

lemma integrable_finiteTp_sq {p : ℕ} (hp : 0 < p) :
    Integrable (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) (stdNormalVec p) := by
  let d : ℝ := Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))
  have hd0 : d ≠ 0 := ne_of_gt (finiteTp_denom_pos hp)
  have hfun : (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) =
      fun x => (nrm2 x) ^ 2 * (d ^ 2)⁻¹ := by
    ext x
    unfold finiteTp
    dsimp [d]
    rw [div_pow, div_eq_mul_inv]
  rw [show (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) =
      fun x => (nrm2 x) ^ 2 * (d ^ 2)⁻¹ from hfun]
  exact integrable_nrm2_sq.mul_const _

lemma integrable_finiteTp {p : ℕ} (hp : 0 < p) :
    Integrable (fun x : Fin p → ℝ => finiteTp p x) (stdNormalVec p) := by
  have hm : AEStronglyMeasurable (fun x : Fin p → ℝ => finiteTp p x) (stdNormalVec p) := by
    have hfun : (fun x : Fin p → ℝ => finiteTp p x) =
        fun x => nrm2 x * (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)))⁻¹ := by
      ext x; unfold finiteTp; rw [div_eq_mul_inv]
    rw [hfun]
    exact (integrable_nrm2.mul_const _).aestronglyMeasurable
  have h1 : Integrable (fun x : Fin p → ℝ => (1 : ℝ) + (finiteTp p x) ^ 2)
      (stdNormalVec p) := by
    exact (integrable_const (1 : ℝ)).add (integrable_finiteTp_sq hp)
  refine Integrable.mono' h1 hm ?_
  filter_upwards with x
  have hx := finiteTp_nonneg (p := p) x
  have hbound : finiteTp p x ≤ 1 + (finiteTp p x) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg hx]
  exact hbound

lemma integral_finiteTp_sq {p : ℕ} (hp : 0 < p) :
    (∫ x : Fin p → ℝ, (finiteTp p x) ^ 2 ∂stdNormalVec p) = 1 := by
  let d : ℝ := Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))
  have hd0 : d ≠ 0 := ne_of_gt (finiteTp_denom_pos hp)
  have hfun : (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) =
      fun x => (nrm2 x) ^ 2 * (d ^ 2)⁻¹ := by
    ext x
    unfold finiteTp
    dsimp [d]
    rw [div_pow, div_eq_mul_inv]
  rw [hfun, integral_mul_const]
  rw [integral_nrm2_sq]
  have hdsq : d ^ 2 = (p : ℝ) ^ 2 + 2 * (p : ℝ) := finiteTp_denom_sq hp
  rw [hdsq]
  field_simp

lemma integral_finiteTp {p : ℕ} (hp : 0 < p) :
    (∫ x : Fin p → ℝ, finiteTp p x ∂stdNormalVec p) =
      (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)) := by
  let d : ℝ := Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))
  have hfun : (fun x : Fin p → ℝ => finiteTp p x) = fun x => nrm2 x * d⁻¹ := by
    ext x
    unfold finiteTp
    dsimp [d]
    rw [div_eq_mul_inv]
  rw [hfun, integral_mul_const]
  rw [integral_nrm2]
  simp [d, div_eq_mul_inv]

lemma continuous_nrm2 {p : ℕ} : Continuous (fun x : Fin p → ℝ => nrm2 x) := by
  have hfun : (fun x : Fin p → ℝ => nrm2 x) = fun x => ∑ i, (x i) ^ 2 := by
    ext x; exact nrm2_eq_sum x
  rw [hfun]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)

lemma continuous_finiteTp (p : ℕ) : Continuous (fun x : Fin p → ℝ => finiteTp p x) := by
  unfold finiteTp
  exact (continuous_nrm2).div_const _

lemma finitePhi_nonneg {c f t : ℝ} (hc : 0 < c) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    0 ≤ finitePhi c f t := by
  unfold finitePhi
  have hden : 0 < 1 + c * f * t := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht
    linarith
  exact div_nonneg (mul_nonneg hf ht) hden.le

lemma finitePhi_le_inv {c f t : ℝ} (hc : 0 < c) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    finitePhi c f t ≤ c⁻¹ := by
  unfold finitePhi
  have hden : 0 < 1 + c * f * t := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht
    linarith
  rw [div_le_iff₀ hden]
  have hcalc : c⁻¹ * (1 + c * f * t) = c⁻¹ + f * t := by
    field_simp [hc.ne']
  rw [hcalc]
  have hcp : 0 < c⁻¹ := inv_pos.mpr hc
  linarith

lemma finitePhi_sub_formula {c f g t : ℝ} (hc : 0 < c) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ht : 0 ≤ t) :
    finitePhi c g t - finitePhi c f t =
      (g - f) * t / ((1 + c * g * t) * (1 + c * f * t)) := by
  unfold finitePhi
  have hdenf : 1 + c * f * t ≠ 0 := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht
    nlinarith
  have hdeng : 1 + c * g * t ≠ 0 := by
    have : 0 ≤ c * g * t := mul_nonneg (mul_nonneg hc.le hg) ht
    nlinarith
  field_simp [hdenf, hdeng]
  ring

lemma finitePhi_mono {c f g t : ℝ} (hc : 0 < c) (hf : 0 ≤ f) (hfg : f ≤ g) (ht : 0 ≤ t) :
    finitePhi c f t ≤ finitePhi c g t := by
  have hg : 0 ≤ g := le_trans hf hfg
  have hden : 0 ≤ (1 + c * g * t) * (1 + c * f * t) := by
    have h1 : 0 < 1 + c * f * t := by
      have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht; linarith
    have h2 : 0 < 1 + c * g * t := by
      have : 0 ≤ c * g * t := mul_nonneg (mul_nonneg hc.le hg) ht; linarith
    exact (mul_pos h2 h1).le
  have hsub := finitePhi_sub_formula (c := c) (f := f) (g := g) (t := t) hc hf hg ht
  have hdiff : 0 ≤ finitePhi c g t - finitePhi c f t := by
    rw [hsub]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hfg) ht) hden
  linarith

lemma measurable_finitePhi {p : ℕ} (c f : ℝ) :
    Measurable (fun x : Fin p → ℝ => finitePhi c f (finiteTp p x)) := by
  unfold finitePhi
  have h1 : Measurable (fun x : Fin p → ℝ => finiteTp p x) :=
    (continuous_finiteTp p).measurable
  have hnum : Measurable (fun x : Fin p → ℝ => f * finiteTp p x) :=
    (measurable_const : Measurable (fun _ : Fin p → ℝ => f)).mul h1
  have hden : Measurable (fun x : Fin p → ℝ => 1 + c * f * finiteTp p x) := by
    have hcf : Measurable (fun x : Fin p → ℝ => (c * f) * finiteTp p x) :=
      (measurable_const : Measurable (fun _ : Fin p → ℝ => c * f)).mul h1
    exact (measurable_const : Measurable (fun _ : Fin p → ℝ => (1 : ℝ))).add hcf
  exact hnum.div hden

lemma integrable_finitePhi {p : ℕ} (hp : 0 < p) {c f : ℝ} (hc : 0 < c) (hf : 0 ≤ f) :
    Integrable (fun x : Fin p → ℝ => finitePhi c f (finiteTp p x)) (stdNormalVec p) := by
  have hmeas : AEStronglyMeasurable (fun x : Fin p → ℝ => finitePhi c f (finiteTp p x))
      (stdNormalVec p) :=
    (measurable_finitePhi c f).aestronglyMeasurable
  refine Integrable.of_bound hmeas c⁻¹ ?_
  filter_upwards with x
  have ht := finiteTp_nonneg (p := p) x
  have hnn := finitePhi_nonneg (c := c) (f := f) (t := finiteTp p x) hc hf ht
  have hle := finitePhi_le_inv (c := c) (f := f) (t := finiteTp p x) hc hf ht
  rw [Real.norm_of_nonneg hnn]
  exact hle

lemma finiteCenterEq_continuousOn {p : ℕ} (hp : 0 < p) {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) :
    ContinuousOn (fun f : ℝ => finiteCenterEq p κ c f) (Set.Icc 0 κ⁻¹) := by
  have hcont_int : ContinuousOn
      (fun f : ℝ => ∫ x : Fin p → ℝ, finitePhi c f (finiteTp p x) ∂stdNormalVec p)
      (Set.Icc 0 κ⁻¹) := by
    refine continuousOn_of_dominated (μ := stdNormalVec p) (s := Set.Icc 0 κ⁻¹)
      (F := fun f x => finitePhi c f (finiteTp p x)) (bound := fun _ => c⁻¹) ?_ ?_ ?_ ?_
    · intro f hf
      exact (measurable_finitePhi c f).aestronglyMeasurable
    · intro f hf
      have hf0 : 0 ≤ f := hf.1
      filter_upwards with x
      have ht := finiteTp_nonneg (p := p) x
      have hnn := finitePhi_nonneg (c := c) (f := f) (t := finiteTp p x) hc hf0 ht
      have hle := finitePhi_le_inv (c := c) (f := f) (t := finiteTp p x) hc hf0 ht
      rw [Real.norm_of_nonneg hnn]
      exact hle
    · exact integrable_const c⁻¹
    · filter_upwards with x
      have ht := finiteTp_nonneg (p := p) x
      have hnum : ContinuousOn (fun f : ℝ => f * finiteTp p x) (Set.Icc 0 κ⁻¹) :=
        continuousOn_id.mul continuousOn_const
      have hden : ContinuousOn (fun f : ℝ => 1 + c * f * finiteTp p x) (Set.Icc 0 κ⁻¹) := by
        exact continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      have hne : ∀ f ∈ Set.Icc 0 κ⁻¹, 1 + c * f * finiteTp p x ≠ 0 := by
        intro f hf
        have hf0 : 0 ≤ f := hf.1
        have : 0 ≤ c * f * finiteTp p x :=
          mul_nonneg (mul_nonneg hc.le hf0) ht
        nlinarith
      exact hnum.div hden hne
  have hlin : ContinuousOn (fun f : ℝ => κ * f) (Set.Icc 0 κ⁻¹) :=
    continuousOn_const.mul continuousOn_id
  exact (hlin.add hcont_int).sub continuousOn_const

lemma finiteCenterEq_zero {p : ℕ} (κ c : ℝ) :
    finiteCenterEq p κ c 0 = -1 := by
  unfold finiteCenterEq finitePhi
  simp

lemma finiteCenterEq_mono {p : ℕ} (hp : 0 < p) {κ c f g : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hf : 0 ≤ f) (hfg : f ≤ g) :
    finiteCenterEq p κ c f ≤ finiteCenterEq p κ c g := by
  have hg : 0 ≤ g := le_trans hf hfg
  unfold finiteCenterEq
  have hfint := integrable_finitePhi (p := p) hp hc hf
  have hgint := integrable_finitePhi (p := p) hp hc hg
  have hint_le : (∫ x : Fin p → ℝ, finitePhi c f (finiteTp p x) ∂stdNormalVec p) ≤
      ∫ x : Fin p → ℝ, finitePhi c g (finiteTp p x) ∂stdNormalVec p := by
    refine integral_mono hfint hgint ?_
    intro x
    exact finitePhi_mono hc hf hfg (finiteTp_nonneg x)
  have hlin : κ * f ≤ κ * g := mul_le_mul_of_nonneg_left hfg hκ.le
  linarith

lemma finiteCenterEq_strictMono {p : ℕ} (hp : 0 < p) {κ c f g : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hf : 0 ≤ f) (hfg : f < g) :
    finiteCenterEq p κ c f < finiteCenterEq p κ c g := by
  have hg : 0 ≤ g := le_trans hf hfg.le
  unfold finiteCenterEq
  have hfint := integrable_finitePhi (p := p) hp hc hf
  have hgint := integrable_finitePhi (p := p) hp hc hg
  have hint_le : (∫ x : Fin p → ℝ, finitePhi c f (finiteTp p x) ∂stdNormalVec p) ≤
      ∫ x : Fin p → ℝ, finitePhi c g (finiteTp p x) ∂stdNormalVec p := by
    refine integral_mono hfint hgint ?_
    intro x
    exact finitePhi_mono hc hf hfg.le (finiteTp_nonneg x)
  have hlin : κ * f < κ * g := mul_lt_mul_of_pos_left hfg hκ
  linarith

lemma finiteCenterEq_slope {p : ℕ} (hp : 0 < p) {κ c f g : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hf : 0 ≤ f) (hfg : f ≤ g) :
    κ * (g - f) ≤ finiteCenterEq p κ c g - finiteCenterEq p κ c f := by
  have hg : 0 ≤ g := le_trans hf hfg
  have hfint := integrable_finitePhi (p := p) hp hc hf
  have hgint := integrable_finitePhi (p := p) hp hc hg
  have hint_le : (∫ x : Fin p → ℝ, finitePhi c f (finiteTp p x) ∂stdNormalVec p) ≤
      ∫ x : Fin p → ℝ, finitePhi c g (finiteTp p x) ∂stdNormalVec p := by
    refine integral_mono hfint hgint ?_
    intro x
    exact finitePhi_mono hc hf hfg (finiteTp_nonneg x)
  have hdiff : finiteCenterEq p κ c g - finiteCenterEq p κ c f =
      κ * (g - f) +
        ((∫ x : Fin p → ℝ, finitePhi c g (finiteTp p x) ∂stdNormalVec p) -
         (∫ x : Fin p → ℝ, finitePhi c f (finiteTp p x) ∂stdNormalVec p)) := by
    unfold finiteCenterEq
    ring
  rw [hdiff]
  linarith

lemma nrm2_eq_zero_iff {p : ℕ} (x : Fin p → ℝ) : nrm2 x = 0 ↔ x = 0 := by
  rw [nrm2_eq_sum]
  constructor
  · intro h
    funext i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h
    have hi := hsum i (Finset.mem_univ i)
    have : (x i) ^ 2 = 0 := by simpa using hi
    simpa using this
  · intro h
    subst h
    simp

instance : NoAtoms stdNormal := by
  rw [stdNormal]
  exact noAtoms_gaussianReal (by norm_num)

lemma measure_singleton_zero_vec {p : ℕ} (hp : 0 < p) :
    stdNormalVec p ({0} : Set (Fin p → ℝ)) = 0 := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  haveI : NoAtoms (stdNormalVec p) := by
    rw [stdNormalVec]
    infer_instance
  exact measure_singleton 0

lemma finiteTp_pos_iff {p : ℕ} (hp : 0 < p) (x : Fin p → ℝ) :
    0 < finiteTp p x ↔ x ≠ 0 := by
  unfold finiteTp
  have hd : 0 < Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)) := finiteTp_denom_pos hp
  constructor
  · intro h hx
    subst hx
    simp [nrm2_eq_sum] at h
  · intro hx
    have hnn : nrm2 x ≠ 0 := by
      intro h0
      exact hx ((nrm2_eq_zero_iff x).mp h0)
    have hpos : 0 < nrm2 x := lt_of_le_of_ne (nrm2_nonneg x) (Ne.symm hnn)
    exact div_pos hpos hd

lemma finitePhi_pos_iff {c f t : ℝ} (hc : 0 < c) (hf : 0 < f) (ht : 0 ≤ t) :
    0 < finitePhi c f t ↔ 0 < t := by
  unfold finitePhi
  have hden : 0 < 1 + c * f * t := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf.le) ht
    linarith
  constructor
  · intro h
    by_contra hnt
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hnt) ht
    subst ht0
    simp at h
  · intro h
    exact div_pos (mul_pos hf h) hden

lemma integral_finitePhi_inv_pos {p : ℕ} (hp : 0 < p) {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) :
    0 < (∫ x : Fin p → ℝ, finitePhi c κ⁻¹ (finiteTp p x) ∂stdNormalVec p) := by
  let g : (Fin p → ℝ) → ℝ := fun x => finitePhi c κ⁻¹ (finiteTp p x)
  have hfpos : 0 < κ⁻¹ := inv_pos.mpr hκ
  have hnonneg : ∀ x, 0 ≤ g x := fun x =>
    finitePhi_nonneg hc hfpos.le (finiteTp_nonneg x)
  have hint : Integrable g (stdNormalVec p) := integrable_finitePhi hp hc hfpos.le
  rw [integral_pos_iff_support_of_nonneg hnonneg hint]
  have hsupp : Function.support g = ({0} : Set (Fin p → ℝ))ᶜ := by
    ext x
    have hgx : g x ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h hx0
        subst hx0
        apply h
        simp [g, finitePhi, finiteTp, nrm2_eq_sum]
      · intro hx
        have htp : 0 < finiteTp p x := (finiteTp_pos_iff hp x).mpr hx
        have hphi : 0 < finitePhi c κ⁻¹ (finiteTp p x) :=
          (finitePhi_pos_iff hc hfpos (finiteTp_nonneg x)).mpr htp
        exact ne_of_gt hphi
    simpa [Function.mem_support, hgx] using hgx x
  rw [hsupp]
  have hmeas0 : MeasurableSet ({0} : Set (Fin p → ℝ)) := measurableSet_singleton 0
  have hcomp : stdNormalVec p ({0} : Set (Fin p → ℝ))ᶜ = 1 := by
    rw [measure_compl hmeas0 (measure_ne_top _ _)]
    rw [measure_singleton_zero_vec hp]
    simp
  rw [hcomp]
  norm_num

lemma finiteCenterEq_inv_pos {p : ℕ} (hp : 0 < p) {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) :
    0 < finiteCenterEq p κ c κ⁻¹ := by
  have hκne : κ ≠ 0 := hκ.ne'
  have hmul : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκne
  have hpos := integral_finitePhi_inv_pos (p := p) hp hκ hc
  unfold finiteCenterEq
  rw [hmul]
  linarith

lemma finiteCenter_exists {p : ℕ} {κ c : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ f : ℝ, 0 ≤ f ∧ finiteCenterEq p κ c f = 0 := by
  have hcont := finiteCenterEq_continuousOn (p := p) hp (κ := κ) (c := c) hκ hc
  have hle : (0 : ℝ) ≤ κ⁻¹ := (inv_pos.mpr hκ).le
  have hH0 : finiteCenterEq p κ c 0 = -1 := by
    unfold finiteCenterEq finitePhi
    simp
  have hHinv : 0 < finiteCenterEq p κ c κ⁻¹ := finiteCenterEq_inv_pos hp hκ hc
  have hmem : (0 : ℝ) ∈ Set.Icc (finiteCenterEq p κ c 0) (finiteCenterEq p κ c κ⁻¹) := by
    constructor
    · rw [hH0]; norm_num
    · exact hHinv.le
  have hrange := intermediate_value_Icc hle hcont
  obtain ⟨f, hfIcc, hfroot⟩ := hrange hmem
  exact ⟨f, hfIcc.1, hfroot⟩

lemma finiteCenter_unique {p : ℕ} {κ c f g : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (hc : 0 < c)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfroot : finiteCenterEq p κ c f = 0) (hgroot : finiteCenterEq p κ c g = 0) :
    f = g := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := finiteCenterEq_strictMono (p := p) hp (κ := κ) (c := c) hκ hc hf hlt
    linarith
  · have h := finiteCenterEq_strictMono (p := p) hp (κ := κ) (c := c) hκ hc hg hgt
    linarith

lemma finiteCenter_spec {p : ℕ} {κ c : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hc : 0 < c) :
    0 < finiteCenter p κ c ∧ finiteCenter p κ c < κ⁻¹ ∧
      finiteCenterEq p κ c (finiteCenter p κ c) = 0 := by
  have hex := finiteCenter_exists (p := p) hp hκ hc
  have hspec : 0 ≤ finiteCenter p κ c ∧
      finiteCenterEq p κ c (finiteCenter p κ c) = 0 := by
    unfold finiteCenter
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hf0 : 0 < finiteCenter p κ c := by
    rcases lt_or_eq_of_le hspec.1 with hlt | heq
    · exact hlt
    · exfalso
      have hroot := hspec.2
      rw [← heq, finiteCenterEq_zero] at hroot
      norm_num at hroot
  have hflt : finiteCenter p κ c < κ⁻¹ := by
    by_contra hnot
    have hge : κ⁻¹ ≤ finiteCenter p κ c := le_of_not_gt hnot
    have hmono := finiteCenterEq_mono (p := p) hp (κ := κ) (c := c) hκ hc
      (inv_pos.mpr hκ).le hge
    have hpos := finiteCenterEq_inv_pos (p := p) hp hκ hc
    linarith [hspec.2]
  exact ⟨hf0, hflt, hspec.2⟩

lemma integral_finiteTp_sub_one_sq {p : ℕ} (hp : 0 < p) :
    (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p) =
      2 * (1 - (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ))) := by
  have h1 : Integrable (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) (stdNormalVec p) :=
    integrable_finiteTp_sq hp
  have h2 : Integrable (fun x : Fin p → ℝ => (-2) * finiteTp p x) (stdNormalVec p) :=
    (integrable_finiteTp hp).const_mul (-2)
  have h3 : Integrable (fun _ : Fin p → ℝ => (1 : ℝ)) (stdNormalVec p) :=
    integrable_const 1
  have h23 : Integrable (fun x : Fin p → ℝ => (-2) * finiteTp p x + 1) (stdNormalVec p) :=
    h2.add h3
  have hfun : (fun x : Fin p → ℝ => (finiteTp p x - 1) ^ 2) =
      fun x => (finiteTp p x) ^ 2 + ((-2) * finiteTp p x + 1) := by
    ext x; ring
  rw [hfun, integral_add h1 h23, integral_add h2 h3,
    integral_const_mul, integral_const]
  rw [integral_finiteTp_sq hp, integral_finiteTp hp]
  simp
  ring

lemma tendsto_finiteTp_ratio :
    Tendsto (fun p : ℕ => (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)))
      atTop (𝓝 1) := by
  have hbase : Tendsto (fun p : ℕ => (1 : ℝ) + 2 * (1 / (p : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℕ => 1 / (p : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun p : ℕ => 2 * (1 / (p : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul 2
    simpa using (tendsto_const_nhds.add h2 : Tendsto
      (fun p : ℕ => (1 : ℝ) + 2 * (1 / (p : ℝ))) atTop (𝓝 (1 + 0)))
  have hsqrt : Tendsto (fun p : ℕ => Real.sqrt (1 + 2 * (1 / (p : ℝ)))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hbase
    simpa using h
  have hinv : Tendsto (fun p : ℕ => (Real.sqrt (1 + 2 * (1 / (p : ℝ))))⁻¹)
      atTop (𝓝 1) := by
    have h := hsqrt.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using h
  have heq : ∀ᶠ p : ℕ in atTop,
      (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ)) =
        (Real.sqrt (1 + 2 * (1 / (p : ℝ))))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
    have hA : (p : ℝ) ^ 2 + 2 * (p : ℝ) =
        (p : ℝ) ^ 2 * (1 + 2 * (1 / (p : ℝ))) := by
      field_simp [hpR.ne']
    rw [hA, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpR.le]
    field_simp [hpR.ne']
  exact hinv.congr' (heq.mono fun p hp => hp.symm)

lemma f1_spec {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    0 < f1 κ c ∧ f1 κ c < κ⁻¹ ∧ κ * f1 κ c + f1 κ c / (1 + c * f1 κ c) = 1 := by
  let b : ℝ := 1 - c + κ
  let D : ℝ := b ^ 2 + 4 * c * κ
  let s : ℝ := Real.sqrt D
  let f : ℝ := f1 κ c
  have h2cκ : 0 < 2 * c * κ := by positivity
  have h4cκ : 0 < 4 * c * κ := by positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hDpos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg b]
  have hs_eq : s ^ 2 = D := by
    dsimp [s]
    exact Real.sq_sqrt hD0
  have hf_eq : 2 * c * κ * f + b = s := by
    dsimp [f, f1, b, s, D]
    field_simp [h2cκ.ne']
    ring
  have hsq : (2 * c * κ * f + b) ^ 2 = D := by
    rw [hf_eq, hs_eq]
  have hfour : 4 * (c * κ) * (c * κ * f ^ 2 + b * f - 1) = 0 := by
    dsimp [D] at hsq
    nlinarith [hsq]
  have hquad : c * κ * f ^ 2 + b * f - 1 = 0 := by
    have h4ne : 4 * (c * κ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hfour).resolve_left h4ne
  have hb_lt_s : |b| < s := by
    have hb2_lt : b ^ 2 < D := by dsimp [D]; linarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg b) hb2_lt
    simpa [s, Real.sqrt_sq_eq_abs] using h
  have hnumpos : 0 < -b + s := by
    have hbs : b < s := (abs_lt.mp hb_lt_s).2
    linarith
  have hfpos : 0 < f := by
    dsimp [f, f1]
    exact div_pos (by simpa [b, s, D] using hnumpos) h2cκ
  have hden : 0 < 1 + c * f := by
    have : 0 ≤ c * f := mul_nonneg hc.le hfpos.le
    linarith
  have hquad' : κ * c * f ^ 2 + (1 - c + κ) * f = 1 := by
    dsimp [b] at hquad
    nlinarith [hquad]
  have hroot : κ * f + f / (1 + c * f) = 1 := by
    field_simp [hden.ne']
    nlinarith [hquad']
  have hflt : f < κ⁻¹ := by
    have hfrac : 0 < f / (1 + c * f) := div_pos hfpos hden
    have hkf : κ * f < 1 := by nlinarith [hroot, hfrac]
    rw [show κ⁻¹ = 1 / κ by rw [one_div]]
    rw [lt_div_iff₀ hκ]
    nlinarith [hkf]
  exact ⟨by simpa [f] using hfpos, by simpa [f] using hflt, by simpa [f] using hroot⟩

lemma f1_continuousAt {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ContinuousAt (fun c : ℝ => f1 κ c) c₀ := by
  have hb : Continuous (fun c : ℝ => 1 - c + κ) := by fun_prop
  have hD : Continuous (fun c : ℝ => (1 - c + κ) ^ 2 + 4 * c * κ) := by fun_prop
  have hnum : Continuous (fun c : ℝ => -(1 - c + κ) + Real.sqrt ((1 - c + κ) ^ 2 + 4 * c * κ)) :=
    hb.neg.add (Real.continuous_sqrt.comp hD)
  have hden : Continuous (fun c : ℝ => 2 * c * κ) := by fun_prop
  have hdenne : 2 * c₀ * κ ≠ 0 := by positivity
  unfold f1
  exact (hnum.continuousAt).div (hden.continuousAt) hdenne

lemma f1_tendsto {κ : ℝ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun k => f1 κ (c k)) atTop (𝓝 (f1 κ c₀)) :=
  (f1_continuousAt hκ hc₀).tendsto.comp hc

lemma tendsto_finiteTp_l2_error {p : ℕ → ℕ}
    (hpinf : Tendsto p atTop atTop) :
    Tendsto (fun k => ∫ x : Fin (p k) → ℝ,
      (finiteTp (p k) x - 1) ^ 2 ∂stdNormalVec (p k)) atTop (𝓝 0) := by
  have hp_pos : ∀ᶠ k in atTop, 0 < p k := hpinf.eventually (eventually_gt_atTop 0)
  have hratio : Tendsto (fun k => (p k : ℝ) /
      Real.sqrt ((p k : ℝ) ^ 2 + 2 * (p k : ℝ))) atTop (𝓝 1) :=
    tendsto_finiteTp_ratio.comp hpinf
  have hR : Tendsto (fun k => 2 * (1 - (p k : ℝ) /
      Real.sqrt ((p k : ℝ) ^ 2 + 2 * (p k : ℝ)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k => (1 : ℝ) - (p k : ℝ) /
        Real.sqrt ((p k : ℝ) ^ 2 + 2 * (p k : ℝ))) atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
    have h := hsub.const_mul 2
    simpa using h
  have heq : ∀ᶠ k in atTop,
      2 * (1 - (p k : ℝ) / Real.sqrt ((p k : ℝ) ^ 2 + 2 * (p k : ℝ))) =
        ∫ x : Fin (p k) → ℝ, (finiteTp (p k) x - 1) ^ 2 ∂stdNormalVec (p k) := by
    filter_upwards [hp_pos] with k hk
    exact (integral_finiteTp_sub_one_sq hk).symm
  exact hR.congr' heq

lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ}
    (hX : Integrable X μ) (hX2 : Integrable (fun x => (X x) ^ 2) μ) :
    (∫ x, |X x| ∂μ) ≤ Real.sqrt (∫ x, (X x) ^ 2 ∂μ) := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
    exact (show Even 2 by norm_num).convexOn_pow
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2) Set.univ :=
    (continuous_pow 2).continuousOn
  have hJ : (∫ x, |X x| ∂μ) ^ 2 ≤ ∫ x, (X x) ^ 2 ∂μ := by
    have hfun : (fun x => (fun t : ℝ => t ^ 2) (|X x|)) = fun x => |X x| ^ 2 := rfl
    have hcomp : Integrable ((fun t : ℝ => t ^ 2) ∘ fun x => |X x|) μ := by
      have h := hX2
      refine h.congr ?_
      filter_upwards with x
      simp [sq_abs]
    have h := hconv.map_integral_le hcont isClosed_univ (Eventually.of_forall (fun x => Set.mem_univ _))
      hX.abs hcomp
    simpa [sq_abs] using h
  have hnonneg : 0 ≤ ∫ x, |X x| ∂μ := integral_nonneg (fun x => abs_nonneg _)
  calc
    (∫ x, |X x| ∂μ) = Real.sqrt ((∫ x, |X x| ∂μ) ^ 2) := by
      rw [Real.sqrt_sq hnonneg]
    _ ≤ Real.sqrt (∫ x, (X x) ^ 2 ∂μ) := Real.sqrt_le_sqrt hJ

lemma finitePhi_sub_one_bound {c f t : ℝ} (hc : 0 < c) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    |finitePhi c f t - finitePhi c f 1| ≤ f * |t - 1| := by
  have hden1 : 0 < 1 + c * f * t := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht
    linarith
  have hden2 : 0 < 1 + c * f * 1 := by
    have : 0 ≤ c * f * 1 := mul_nonneg (mul_nonneg hc.le hf) zero_le_one
    linarith
  have hformula : finitePhi c f t - finitePhi c f 1 =
      f * (t - 1) / ((1 + c * f * t) * (1 + c * f * 1)) := by
    unfold finitePhi
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hformula]
  have hdenpos : 0 < (1 + c * f * t) * (1 + c * f * 1) := mul_pos hden1 hden2
  have ha : 1 ≤ 1 + c * f * t := by
    have : 0 ≤ c * f * t := mul_nonneg (mul_nonneg hc.le hf) ht
    linarith
  have hb : 1 ≤ 1 + c * f * 1 := by
    have : 0 ≤ c * f * 1 := mul_nonneg (mul_nonneg hc.le hf) zero_le_one
    linarith
  have hden1le : 1 ≤ (1 + c * f * t) * (1 + c * f * 1) := by
    have hA : 0 ≤ 1 + c * f * t := hden1.le
    have hAmul : 1 + c * f * t ≤ (1 + c * f * t) * (1 + c * f * 1) :=
      le_mul_of_one_le_right hA hb
    exact le_trans ha hAmul
  rw [abs_div, abs_mul, abs_of_nonneg hf, abs_of_pos hdenpos]
  have hnum_nonneg : 0 ≤ f * |t - 1| := mul_nonneg hf (abs_nonneg _)
  rw [div_le_iff₀ hdenpos]
  nlinarith [mul_nonneg hnum_nonneg (sub_nonneg.mpr hden1le)]

lemma finiteCenterEq_radial_error {p : ℕ} (hp : 0 < p) {κ c f : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hf0 : 0 ≤ f) (hfκ : f ≤ κ⁻¹) :
    |finiteCenterEq p κ c f - (κ * f + finitePhi c f 1 - 1)| ≤
      κ⁻¹ * (∫ x : Fin p → ℝ, |finiteTp p x - 1| ∂stdNormalVec p) := by
  let g : (Fin p → ℝ) → ℝ := fun x => finitePhi c f (finiteTp p x) - finitePhi c f 1
  have hint_phi := integrable_finitePhi (p := p) hp hc hf0
  have hint_g : Integrable g (stdNormalVec p) := hint_phi.sub (integrable_const _)
  have hconst : (∫ _ : Fin p → ℝ, finitePhi c f 1 ∂stdNormalVec p) = finitePhi c f 1 := by
    rw [integral_const]
    simp
  have hdiff : finiteCenterEq p κ c f - (κ * f + finitePhi c f 1 - 1) =
      ∫ x : Fin p → ℝ, g x ∂stdNormalVec p := by
    unfold finiteCenterEq
    rw [integral_sub hint_phi (integrable_const _), hconst]
    ring
  rw [hdiff]
  have hint_absTp : Integrable (fun x : Fin p → ℝ => |finiteTp p x - 1|) (stdNormalVec p) :=
    ((integrable_finiteTp hp).sub (integrable_const 1)).abs
  have hint_bound : Integrable (fun x : Fin p → ℝ => κ⁻¹ * |finiteTp p x - 1|) (stdNormalVec p) :=
    hint_absTp.const_mul _
  refine le_trans (abs_integral_le_integral_abs) ?_
  calc
    (∫ x : Fin p → ℝ, |g x| ∂stdNormalVec p)
        ≤ ∫ x : Fin p → ℝ, κ⁻¹ * |finiteTp p x - 1| ∂stdNormalVec p := by
          refine integral_mono hint_g.abs hint_bound ?_
          intro x
          have ht := finiteTp_nonneg (p := p) x
          have hbound := finitePhi_sub_one_bound (c := c) (f := f) (t := finiteTp p x) hc hf0 ht
          have hf_le : f * |finiteTp p x - 1| ≤ κ⁻¹ * |finiteTp p x - 1| :=
            mul_le_mul_of_nonneg_right hfκ (abs_nonneg _)
          exact le_trans hbound hf_le
    _ = κ⁻¹ * (∫ x : Fin p → ℝ, |finiteTp p x - 1| ∂stdNormalVec p) :=
          integral_const_mul _ _

lemma finiteCenter_close_f1 {p : ℕ} {κ c : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (hc : 0 < c) :
    |finiteCenter p κ c - f1 κ c| ≤
      (κ⁻¹) ^ 2 * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p) := by
  have hspec := finiteCenter_spec (p := p) (κ := κ) (c := c) hp hκ hc
  have hf1spec := f1_spec (κ := κ) (c := c) hκ hc
  let fn := finiteCenter p κ c
  let fs := f1 κ c
  have hfs_nonneg : 0 ≤ fs := hf1spec.1.le
  have hfs_lt : fs < κ⁻¹ := hf1spec.2.1
  have hfinitePhi_one : finitePhi c fs 1 = fs / (1 + c * fs) := by
    unfold finitePhi
    ring_nf
  have hHinf_zero : κ * fs + finitePhi c fs 1 - 1 = 0 := by
    rw [hfinitePhi_one]
    linarith [hf1spec.2.2]
  have hrad := finiteCenterEq_radial_error (p := p) hp (κ := κ) (c := c) (f := fs)
    hκ hc hfs_nonneg hfs_lt.le
  have hHstar_abs : |finiteCenterEq p κ c fs| ≤
      κ⁻¹ * (∫ x : Fin p → ℝ, |finiteTp p x - 1| ∂stdNormalVec p) := by
    simpa [hHinf_zero] using hrad
  have hsub_int : Integrable (fun x : Fin p → ℝ => finiteTp p x - 1) (stdNormalVec p) :=
    (integrable_finiteTp hp).sub (integrable_const 1)
  have hsub_sq_int : Integrable (fun x : Fin p → ℝ => (finiteTp p x - 1) ^ 2) (stdNormalVec p) := by
    have h1 : Integrable (fun x : Fin p → ℝ => (finiteTp p x) ^ 2) (stdNormalVec p) :=
      integrable_finiteTp_sq hp
    have h2 : Integrable (fun x : Fin p → ℝ => (2 : ℝ) * finiteTp p x) (stdNormalVec p) :=
      (integrable_finiteTp hp).const_mul 2
    have h3 : Integrable (fun _ : Fin p → ℝ => (1 : ℝ)) (stdNormalVec p) := integrable_const 1
    have hfun : (fun x : Fin p → ℝ => (finiteTp p x - 1) ^ 2) =
        fun x => (finiteTp p x) ^ 2 + (-((2 : ℝ) * finiteTp p x) + 1) := by
      ext x; ring
    rw [hfun]
    have h2' : Integrable (fun x : Fin p → ℝ => -((2 : ℝ) * finiteTp p x)) (stdNormalVec p) :=
      h2.neg
    exact h1.add (h2'.add h3)
  have hJ := integral_abs_le_sqrt_integral_sq (μ := stdNormalVec p) hsub_int hsub_sq_int
  have hHstar_le : |finiteCenterEq p κ c fs| ≤
      κ⁻¹ * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p) := by
    have hmul := mul_le_mul_of_nonneg_left hJ (inv_pos.mpr hκ).le
    exact le_trans hHstar_abs hmul
  have hslope : κ * |fn - fs| ≤ |finiteCenterEq p κ c fs| := by
    rcases le_total fn fs with hle | hle
    · have hs := finiteCenterEq_slope (p := p) hp (κ := κ) (c := c)
        (f := fn) (g := fs) hκ hc hspec.1.le hle
      have hfn0 : finiteCenterEq p κ c fn = 0 := hspec.2.2
      have habs : |fn - fs| = fs - fn := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [habs]
      rw [hfn0] at hs
      linarith [le_abs_self (finiteCenterEq p κ c fs)]
    · have hs := finiteCenterEq_slope (p := p) hp (κ := κ) (c := c)
        (f := fs) (g := fn) hκ hc hfs_nonneg hle
      have hfn0 : finiteCenterEq p κ c fn = 0 := hspec.2.2
      have habs : |fn - fs| = fn - fs := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [habs]
      rw [hfn0] at hs
      have hneg : -finiteCenterEq p κ c fs ≤ |finiteCenterEq p κ c fs| := by
        simpa using neg_le_abs (finiteCenterEq p κ c fs)
      linarith
  have hmain : κ * |fn - fs| ≤
      κ⁻¹ * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p) :=
    le_trans hslope hHstar_le
  have hdiv : |fn - fs| ≤
      (κ⁻¹ * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p)) / κ := by
    exact (le_div_iff₀ hκ).mpr (by nlinarith [hmain])
  have hrewrite : (κ⁻¹ * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p)) / κ =
      (κ⁻¹) ^ 2 * Real.sqrt (∫ x : Fin p → ℝ, (finiteTp p x - 1) ^ 2 ∂stdNormalVec p) := by
    field_simp [hκ.ne']
  rw [hrewrite] at hdiv
  simpa [fn, fs] using hdiv

lemma finiteCenter_tendsto {p : ℕ → ℕ} {c : ℕ → ℝ} {κ c₀ : ℝ}
    (hp : Tendsto p atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    Tendsto (fun k => finiteCenter (p k) κ (c k)) atTop (𝓝 (f1 κ c₀)) := by
  have hp_pos : ∀ᶠ k in atTop, 0 < p k := hp.eventually (eventually_gt_atTop 0)
  have hc_pos : ∀ᶠ k in atTop, 0 < c k := hc.eventually (Ioi_mem_nhds hc₀)
  have hL2 := tendsto_finiteTp_l2_error hp
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x : Fin (p k) → ℝ,
      (finiteTp (p k) x - 1) ^ 2 ∂stdNormalVec (p k))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hL2
    simpa using h
  have hbound0 : Tendsto (fun k => (κ⁻¹) ^ 2 * Real.sqrt (∫ x : Fin (p k) → ℝ,
      (finiteTp (p k) x - 1) ^ 2 ∂stdNormalVec (p k))) atTop (𝓝 0) := by
    have h := hsqrt.const_mul ((κ⁻¹) ^ 2)
    simpa using h
  have hclose : Tendsto (fun k => |finiteCenter (p k) κ (c k) - f1 κ (c k)|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun k => abs_nonneg _)) ?_ hbound0
    filter_upwards [hp_pos, hc_pos] with k hpk hck
    exact finiteCenter_close_f1 (p := p k) hpk hκ hck
  have hdiff0 : Tendsto (fun k => finiteCenter (p k) κ (c k) - f1 κ (c k))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using hclose
  have hf1 : Tendsto (fun k => f1 κ (c k)) atTop (𝓝 (f1 κ c₀)) :=
    f1_tendsto hκ hc₀ hc
  have hadd := hdiff0.add hf1
  simpa using hadd
end FiniteCenterInternal

lemma finiteCenter_spec {p : ℕ} {κ c : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hc : 0 < c) :
    0 < finiteCenter p κ c ∧ finiteCenter p κ c < κ⁻¹ ∧
      finiteCenterEq p κ c (finiteCenter p κ c) = 0 :=
  FiniteCenterInternal.finiteCenter_spec hp hκ hc

lemma finiteCenter_tendsto {p : ℕ → ℕ} {c : ℕ → ℝ} {κ c₀ : ℝ}
    (hp : Tendsto p atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    Tendsto (fun k => finiteCenter (p k) κ (c k)) atTop (𝓝 (f1 κ c₀)) :=
  FiniteCenterInternal.finiteCenter_tendsto hp hc hκ hc₀


noncomputable def f2 (κ c : ℝ) : ℝ := f1 κ c + κ * deriv (fun z => f1 z c) κ

noncomputable def g1 (z c : ℝ) : ℝ := c * f1 ((-z)) c

noncomputable def g2 (z c : ℝ) : ℝ := ((-z * f1 (-z) c)⁻¹) - 1

noncomputable def dAux (z c : ℝ) : ℝ :=
  (1 / z ^ 2) * ((g1 z c / deriv (g1 · c) z) + z) *
    ((g2 z c / deriv (g2 · c) z) + z)

noncomputable def h1 (z c : ℝ) : ℝ :=
  (c / z) * (g2 z c / ((1 - dAux z c) * deriv (g1 · c) z)) +
    (z * deriv (g2 · c) z) / deriv (g1 · c) z

noncomputable def phi1 (κ c1 c2 : ℝ) : ℝ :=
  (1 - κ * f1 κ c1) ^ (-2 : ℤ) * f2 κ c1 * c1

noncomputable def phi2 (κ c1 c2 : ℝ) : ℝ :=
  (1 - κ * f1 κ c1) ^ (-2 : ℤ) * f2 κ c1 / (1 - c2)

noncomputable def phi3 (κ c1 c2 : ℝ) : ℝ :=
  (1 - κ * f1 κ c1) ^ (-2 : ℤ) *
    (1 - 2 * κ * f1 κ c1 - κ ^ 2 * deriv (fun z => f1 z c1) κ)

noncomputable def phi4 (κ c1 c2 : ℝ) : ℝ :=
  (1 - κ * f1 κ c1) ^ (-2 : ℤ) * κ ^ 2 *
    (((f1 κ c1 * κ) ^ 4) / (c1 * (1 - c2))) * h1 (-κ) c1

noncomputable def sigmaSq (κ c1 c2 f5SigmaB bA tM g : ℝ) : ℝ :=
  phi1 κ c1 c2 * f5SigmaB + phi2 κ c1 c2 * bA +
    phi3 κ c1 c2 * f5SigmaB * tM + phi4 κ c1 c2 * (bA * tM + g ^ 2)

/-! ## Data generating model -/

structure Params where
  n : ℕ → ℕ
  p : ℕ → ℕ
  d : ℕ → ℕ
  βA : ∀ k, Vec (p k)
  θM : ∀ k, Vec (p k)
  βC : ∀ k, Fin (p k) → Fin (d k) → ℝ
  θC : ∀ k, Vec (d k)
  θA : ℕ → ℝ
  κ1 : ℝ

@[simp] noncomputable def rn (P : Params) (k : ℕ) : ℕ := P.n k - P.d k - 1

@[simp] noncomputable def lambda1 (P : Params) (k : ℕ) : ℝ := P.κ1 * (rn P k : ℝ)

@[simp] noncomputable def c1n (P : Params) (k : ℕ) : ℝ := (P.p k : ℝ) / (rn P k : ℝ)

@[simp] noncomputable def c2n (P : Params) (k : ℕ) : ℝ := ((P.d k + 1 : ℕ) : ℝ) / (P.n k : ℝ)

noncomputable def f1n (P : Params) (k : ℕ) : ℝ :=
  finiteCenter (P.p k) P.κ1 (c1n P k)

noncomputable def biasN (P : Params) (k : ℕ) : ℝ := (1 - P.κ1 * f1n P k)⁻¹

noncomputable def biasLim (P : Params) (c1lim : ℝ) : ℝ :=
  (1 - P.κ1 * f1 P.κ1 c1lim)⁻¹

abbrev BRow (d : ℕ) := Fin (d + 1) → ℝ
abbrev BData (n d : ℕ) := (Fin n → BRow d) × (Fin n → BRow d)
abbrev EData (n p : ℕ) := (Fin n → Vec p) × (Fin n → Vec p)
abbrev DData (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
abbrev RawData (n p d : ℕ) := BData n d × EData n p × DData n

def foldB {n d : ℕ} (s : Fin 2) (B : BData n d) : Mat n (d + 1) :=
  if s = 0 then B.1 else B.2

def foldE {n p : ℕ} (s : Fin 2) (E : EData n p) : Mat n p :=
  if s = 0 then E.1 else E.2

def foldD {n : ℕ} (s : Fin 2) (D : DData n) : Vec n :=
  if s = 0 then D.1 else D.2

noncomputable def rho (P : Params) (k : ℕ) : Mat (P.p k) (P.d k + 1) :=
  fun j col => if h : col.val = 0 then P.βA k j else P.βC k j (Fin.pred col (by simpa using h))

noncomputable def thetaAC (P : Params) (k : ℕ) : Vec (P.d k + 1) :=
  Fin.cons (P.θA k) (fun l => P.θC k l)

noncomputable def Ma (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : Mat (P.n k) (P.p k) :=
  foldB 0 B * transp (rho P k) + foldE 0 E

noncomputable def Mb (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : Mat (P.n k) (P.p k) :=
  foldB 1 B * transp (rho P k) + foldE 1 E

noncomputable def Ya (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (D : DData (P.n k)) : Vec (P.n k) :=
  foldB 0 B *ᵥ thetaAC P k + Ma P k B E *ᵥ P.θM k + foldD 0 D

noncomputable def ProjPerp {n d : ℕ} (B : Mat n (d + 1)) : Mat n n :=
  Iden n - B * matInv (transp B * B) * transp B

namespace Basic

lemma projPerp_mul_eq_zero {n d : ℕ} (B : Mat n (d + 1)) (h : rankFull B) :
    ProjPerp B * B = 0 := by
  have h2 : matInv (transp B * B) * (transp B * B) = 1 := e1_rank_inv_l B h
  rw [ProjPerp, Iden, Matrix.sub_mul, Matrix.one_mul]
  calc
    B - B * matInv (transp B * B) * transp B * B
        = B - B * (matInv (transp B * B) * (transp B * B)) := by
          simp only [Matrix.mul_assoc]
    _ = B - B * (1 : Mat (d + 1) (d + 1)) := by rw [h2]
    _ = 0 := by simp

lemma projPerp_mul_self {n d : ℕ} (B : Mat n (d + 1)) (h : rankFull B) :
    ProjPerp B * ProjPerp B = ProjPerp B := by
  have h2 : matInv (transp B * B) * (transp B * B) = 1 := e1_rank_inv_l B h
  let P : Mat n n := B * matInv (transp B * B) * transp B
  have hmid : matInv (transp B * B) * (transp B * B) * matInv (transp B * B) =
      matInv (transp B * B) := by
    rw [h2]
    simp
  have hP : P * P = P := by
    change (B * matInv (transp B * B) * transp B) *
      (B * matInv (transp B * B) * transp B) =
      B * matInv (transp B * B) * transp B
    calc
      (B * matInv (transp B * B) * transp B) *
          (B * matInv (transp B * B) * transp B)
          = B * (matInv (transp B * B) * (transp B * B) *
              matInv (transp B * B)) * transp B := by
            simp only [Matrix.mul_assoc]
      _ = B * matInv (transp B * B) * transp B := by
            rw [hmid]
  have h4 : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP]
      _ = 1 - P := by
            rw [sub_add_cancel]
  simpa [ProjPerp, Iden, P] using h4

lemma projPerp_symm {n d : ℕ} (B : Mat n (d + 1)) (h : rankFull B) :
    transp (ProjPerp B) = ProjPerp B := by
  have hsymm : (transp B * B).transpose = transp B * B := by simp [transp, Matrix.transpose_mul]
  have hinv : ((transp B * B)⁻¹).transpose = (transp B * B)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  rw [ProjPerp, Iden]
  simp only [transp, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [matInv_eq_inv _ h, hinv]
  simp only [Matrix.mul_assoc]

end Basic

noncomputable def Ebar {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p) : Mat n p :=
  ProjPerp B * E

noncomputable def HlamMat {n p d : ℕ} (P : Params) (k : ℕ) (B : Mat n (d + 1))
    (E : Mat n p) : Mat p p :=
  let eb := Ebar B E
  transp eb * eb + (lambda1 P k) • Iden p

noncomputable def HlamInv {n p d : ℕ} (P : Params) (k : ℕ) (B : Mat n (d + 1))
    (E : Mat n p) : Mat p p :=
  matInv (HlamMat P k B E)

noncomputable def HkapMat {n p d : ℕ} (P : Params) (k : ℕ) (B : Mat n (d + 1))
    (E : Mat n p) : Mat p p :=
  let eb := Ebar B E
  ((rn P k : ℝ)⁻¹) • (transp eb * eb) + P.κ1 • Iden p

noncomputable def HkapInv {n p d : ℕ} (P : Params) (k : ℕ) (B : Mat n (d + 1))
    (E : Mat n p) : Mat p p :=
  matInv (HkapMat P k B E)

noncomputable def e1InvMat {n d : ℕ} (B : Mat n (d + 1)) : ℝ :=
  let e := evec (0 : Fin (d + 1))
  dot e (mv (matInv (transp B * B)) e)

noncomputable def betaHatA (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : Vec (P.p k) :=
  let Bb := foldB 1 B
  let Eb := foldE 1 E
  if rankFull Bb then
    P.βA k + transp Eb *ᵥ (Bb *ᵥ (matInv (transp Bb * Bb) *ᵥ evec (0 : Fin (P.d k + 1))))
  else 0

noncomputable def thetaTilde (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k))
    (D : DData (P.n k)) : Vec (P.p k) :=
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  if rankFull Ba then
    P.θM k - (lambda1 P k) • (HlamInv P k Ba Ea *ᵥ P.θM k) +
    HlamInv P k Ba Ea *ᵥ (transp (Ebar Ba Ea) *ᵥ foldD 0 D)
  else 0

namespace Estimator

open Basic

lemma projPerp_mul_Ebar {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (h : rankFull B) :
    ProjPerp B * Ebar B E = Ebar B E := by
  rw [Ebar, ← Matrix.mul_assoc, projPerp_mul_self B h]

lemma Ebar_transp_mul_B {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (h : rankFull B) :
    transp (Ebar B E) * B = 0 := by
  rw [Ebar, transp, Matrix.transpose_mul]
  rw [show (ProjPerp B).transpose = ProjPerp B from projPerp_symm B h]
  rw [Matrix.mul_assoc, projPerp_mul_eq_zero B h, Matrix.mul_zero]

lemma Ebar_transp_mul_P {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (h : rankFull B) :
    transp (Ebar B E) * ProjPerp B = transp (Ebar B E) := by
  rw [Ebar, transp, Matrix.transpose_mul]
  rw [show (ProjPerp B).transpose = ProjPerp B from projPerp_symm B h]
  rw [Matrix.mul_assoc, projPerp_mul_self B h]

lemma Ebar_transp_mul_Ebar {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (h : rankFull B) :
    transp (Ebar B E) * Ebar B E = transp (Ebar B E) * E := by
  calc
    transp (Ebar B E) * Ebar B E
        = transp (Ebar B E) * (ProjPerp B * E) := rfl
    _ = (transp (Ebar B E) * ProjPerp B) * E := by rw [Matrix.mul_assoc]
    _ = transp (Ebar B E) * E := by rw [Ebar_transp_mul_P B E h]

lemma Ebar_transp_mulVec_proj {n p d : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (h : rankFull B) (x : Vec n) :
    transp (Ebar B E) *ᵥ (ProjPerp B *ᵥ x) = transp (Ebar B E) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, Ebar_transp_mul_P B E h]

lemma projPerp_mul_Ma (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k))
    (h : rankFull (foldB 0 B)) :
    ProjPerp (foldB 0 B) * Ma P k B E = Ebar (foldB 0 B) (foldE 0 E) := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  rw [Ma, Matrix.mul_add, ← Matrix.mul_assoc, projPerp_mul_eq_zero Ba h, Matrix.zero_mul,
    zero_add, Ebar]

lemma transp_Ma_mul_projPerp (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k))
    (h : rankFull (foldB 0 B)) :
    transp (Ma P k B E) * ProjPerp (foldB 0 B) = transp (Ebar (foldB 0 B) (foldE 0 E)) := by
  have hm := projPerp_mul_Ma P k B E h
  have htr := congrArg transp hm
  dsimp [transp] at htr
  rw [Matrix.transpose_mul,
    show (ProjPerp (foldB 0 B)).transpose = ProjPerp (foldB 0 B) from projPerp_symm _ h] at htr
  simpa [transp] using htr

lemma Ma_gram_eq_Ebar_gram (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k))
    (h : rankFull (foldB 0 B)) :
    transp (Ma P k B E) * ProjPerp (foldB 0 B) * Ma P k B E =
      transp (Ebar (foldB 0 B) (foldE 0 E)) * Ebar (foldB 0 B) (foldE 0 E) := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  calc
    transp (Ma P k B E) * ProjPerp Ba * Ma P k B E
        = (transp (Ma P k B E) * ProjPerp Ba) * Ma P k B E := by rw [Matrix.mul_assoc]
    _ = transp (Ebar Ba Ea) * Ma P k B E := by rw [transp_Ma_mul_projPerp P k B E h]
    _ = transp (Ebar Ba Ea) * (Ba * transp (rho P k) + Ea) := rfl
    _ = (transp (Ebar Ba Ea) * Ba) * transp (rho P k) +
          transp (Ebar Ba Ea) * Ea := by rw [Matrix.mul_add, Matrix.mul_assoc]
    _ = transp (Ebar Ba Ea) * Ea := by rw [Ebar_transp_mul_B Ba Ea h, Matrix.zero_mul, zero_add]
    _ = transp (Ebar Ba Ea) * Ebar Ba Ea := by rw [Ebar_transp_mul_Ebar Ba Ea h]

lemma projPerp_mulVec_Ya (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) (D : DData (P.n k))
    (h : rankFull (foldB 0 B)) :
    ProjPerp (foldB 0 B) *ᵥ Ya P k B E D =
      Ebar (foldB 0 B) (foldE 0 E) *ᵥ P.θM k +
        ProjPerp (foldB 0 B) *ᵥ foldD 0 D := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  rw [Ya, Matrix.mulVec_add, Matrix.mulVec_add]
  have h1 : ProjPerp Ba *ᵥ (Ba *ᵥ thetaAC P k) = 0 := by
    rw [Matrix.mulVec_mulVec, projPerp_mul_eq_zero Ba h, Matrix.zero_mulVec]
  have h2 : ProjPerp Ba *ᵥ (Ma P k B E *ᵥ P.θM k) =
      Ebar Ba Ea *ᵥ P.θM k := by
    rw [Matrix.mulVec_mulVec, projPerp_mul_Ma P k B E h]
  rw [h1, h2]
  dsimp [Ba, Ea]
  simp only [zero_add]

lemma Ma_transp_mulVec_proj_Ya (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) (D : DData (P.n k))
    (h : rankFull (foldB 0 B)) :
    transp (Ma P k B E) *ᵥ (ProjPerp (foldB 0 B) *ᵥ Ya P k B E D) =
      (transp (Ebar (foldB 0 B) (foldE 0 E)) * Ebar (foldB 0 B) (foldE 0 E)) *ᵥ P.θM k +
        transp (Ebar (foldB 0 B) (foldE 0 E)) *ᵥ foldD 0 D := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  have hleft : transp (Ma P k B E) *ᵥ (ProjPerp Ba *ᵥ Ya P k B E D) =
      transp (Ebar Ba Ea) *ᵥ Ya P k B E D := by
    rw [Matrix.mulVec_mulVec, transp_Ma_mul_projPerp P k B E h]
  have hflip : transp (Ebar Ba Ea) *ᵥ Ya P k B E D =
      transp (Ebar Ba Ea) *ᵥ (ProjPerp Ba *ᵥ Ya P k B E D) := by
    calc
      transp (Ebar Ba Ea) *ᵥ Ya P k B E D
          = (transp (Ebar Ba Ea) * ProjPerp Ba) *ᵥ Ya P k B E D := by
              rw [Ebar_transp_mul_P Ba Ea h]
      _ = transp (Ebar Ba Ea) *ᵥ (ProjPerp Ba *ᵥ Ya P k B E D) := by
              rw [← Matrix.mulVec_mulVec]
  dsimp [Ba, Ea] at hleft hflip
  rw [hleft, hflip, projPerp_mulVec_Ya P k B E D h, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  congr 1
  rw [Ebar_transp_mulVec_proj (foldB 0 B) (foldE 0 E) h]

lemma thetaTilde_eq_partialRidge (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) (D : DData (P.n k))
    (h : rankFull (foldB 0 B)) (hlam : 0 < lambda1 P k) :
    thetaTilde P k B E D =
      matInv (transp (Ma P k B E) * ProjPerp (foldB 0 B) * Ma P k B E +
          (lambda1 P k) • Iden (P.p k)) *ᵥ
        (transp (Ma P k B E) *ᵥ (ProjPerp (foldB 0 B) *ᵥ Ya P k B E D)) := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  let eb := Ebar Ba Ea
  let H := HlamMat P k Ba Ea
  have hmat : transp (Ma P k B E) * ProjPerp Ba * Ma P k B E +
        (lambda1 P k) • Iden (P.p k) = H := by
    dsimp [H, HlamMat]
    rw [Ma_gram_eq_Ebar_gram P k B E h]
  have hvec : transp (Ma P k B E) *ᵥ (ProjPerp Ba *ᵥ Ya P k B E D) =
      H *ᵥ P.θM k - (lambda1 P k) • P.θM k + transp eb *ᵥ foldD 0 D := by
    rw [Ma_transp_mulVec_proj_Ya P k B E D h]
    simp only [H, HlamMat, Matrix.add_mulVec, Matrix.smul_mulVec, Iden, Matrix.one_mulVec]
    abel
  have hHdet : H.det ≠ 0 := by
    dsimp [H]
    exact gram_add_smul_I_det_ne_zero eb hlam
  have hc1 : matInv H *ᵥ (H *ᵥ P.θM k) = P.θM k := by
    exact matInv_mulVec_cancel H hHdet (P.θM k)
  have hc2 : matInv H *ᵥ ((lambda1 P k) • P.θM k) =
      (lambda1 P k) • (matInv H *ᵥ P.θM k) := by
    rw [Matrix.mulVec_smul]
  unfold thetaTilde
  dsimp only
  rw [if_pos h]
  rw [hmat, hvec]
  change P.θM k - (lambda1 P k) • ((matInv (HlamMat P k Ba Ea)) *ᵥ P.θM k) +
      (matInv (HlamMat P k Ba Ea)) *ᵥ (transp eb *ᵥ foldD 0 D) =
    matInv H *ᵥ (H *ᵥ P.θM k - (lambda1 P k) • P.θM k + transp eb *ᵥ foldD 0 D)
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, hc1, hc2]

end Estimator

noncomputable def thetaHat (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k))
    (D : DData (P.n k)) : Vec (P.p k) :=
  (biasN P k) • thetaTilde P k B E D

noncomputable def gammaHat (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k))
    (D : DData (P.n k)) : ℝ :=
  dot (betaHatA P k B E) (thetaHat P k B E D)

noncomputable def gamma (P : Params) (k : ℕ) : ℝ := dot (P.βA k) (P.θM k)

noncomputable def olsNoise (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : Vec (P.p k) :=
  let Bb := foldB 1 B
  let Eb := foldE 1 E
  transp Eb *ᵥ (Bb *ᵥ (matInv (transp Bb * Bb) *ᵥ evec (0 : Fin (P.d k + 1))))

noncomputable def thetaBase (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : Vec (P.p k) :=
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  P.θM k - (lambda1 P k) • (HlamInv P k Ba Ea *ᵥ P.θM k)

noncomputable def thetaNoise (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (D : DData (P.n k)) : Vec (P.p k) :=
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  HlamInv P k Ba Ea *ᵥ (transp (Ebar Ba Ea) *ᵥ foldD 0 D)

noncomputable def olsCoef {n d : ℕ} (Bb : Mat n (d + 1)) : Vec n :=
  let e := evec (0 : Fin (d + 1))
  mv Bb (mv (matInv (transp Bb * Bb)) e)

noncomputable def delta1Coeff (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) : Vec (P.n k) :=
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  mv (Ebar Ba Ea) (mv (HlamInv P k Ba Ea) (betaHatA P k B E))

noncomputable def W2Data (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) : ℝ :=
  (P.n k : ℝ) * nrm2 (thetaBase P k B E) * (biasN P k) ^ 2 *
    e1InvMat (foldB 1 B)

noncomputable def V1Data (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) : ℝ :=
  (P.n k : ℝ) * (biasN P k) ^ 2 *
    nrm2 (delta1Coeff P k B E)

noncomputable def delta1 (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (D : DData (P.n k)) : ℝ :=
  Real.sqrt (P.n k : ℝ) * biasN P k *
    dot (betaHatA P k B E) (thetaNoise P k B E D)

noncomputable def delta2 (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : ℝ :=
  Real.sqrt (P.n k : ℝ) * biasN P k * dot (olsNoise P k B E) (thetaBase P k B E)

noncomputable def delta3 (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) : ℝ :=
  Real.sqrt (P.n k : ℝ) *
    (biasN P k * dot (P.βA k) (thetaBase P k B E) - dot (P.βA k) (P.θM k))

namespace Decomposition

open Basic

lemma betaHatA_eq_of_rank (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (hB : rankFull (foldB 1 B)) :
    betaHatA P k B E = P.βA k + olsNoise P k B E := by
  unfold betaHatA olsNoise
  rw [if_pos hB]

lemma thetaHat_eq_of_rank (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (D : DData (P.n k))
    (hA : rankFull (foldB 0 B)) :
    thetaHat P k B E D =
      (biasN P k) • (thetaBase P k B E + thetaNoise P k B E D) := by
  unfold thetaHat thetaTilde thetaBase thetaNoise
  rw [if_pos hA]

lemma decomposition_B1 (P : Params) (k : ℕ) (B : BData (P.n k) (P.d k))
    (E : EData (P.n k) (P.p k)) (D : DData (P.n k))
    (hA : rankFull (foldB 0 B)) (hB : rankFull (foldB 1 B)) :
    Real.sqrt (P.n k : ℝ) * (gammaHat P k B E D - gamma P k) =
      delta1 P k B E D + delta2 P k B E + delta3 P k B E := by
  have hbeta := betaHatA_eq_of_rank P k B E hB
  have htheta := thetaHat_eq_of_rank P k B E D hA
  unfold delta1 delta2 delta3 gammaHat gamma
  rw [hbeta, htheta]
  simp only [dot_smul_right, dot_add_right, dot_add_left]
  ring

end Decomposition

namespace GaussianAlgebra

open Basic

lemma HlamMat_transpose (P : Params) (k : ℕ) (B : Mat (P.n k) (P.d k + 1))
    (E : Mat (P.n k) (P.p k)) :
    transp (HlamMat P k B E) = HlamMat P k B E := by
  unfold HlamMat transp
  simp [Matrix.transpose_add, Matrix.transpose_mul]

lemma HlamInv_transpose (P : Params) (k : ℕ) (B : Mat (P.n k) (P.d k + 1))
    (E : Mat (P.n k) (P.p k)) :
    transp (HlamInv P k B E) = HlamInv P k B E := by
  unfold HlamInv
  by_cases hdet : (HlamMat P k B E).det = 0
  · simp [matInv, hdet]
  · rw [matInv_eq_inv _ hdet]
    change (HlamMat P k B E)⁻¹.transpose = (HlamMat P k B E)⁻¹
    have hH : (HlamMat P k B E).transpose = HlamMat P k B E := by
      simpa [transp] using HlamMat_transpose P k B E
    rw [Matrix.transpose_nonsing_inv, hH, ← matInv_eq_inv _ hdet]

lemma delta1_eq_dot_coeff (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k))
    (D : DData (P.n k)) :
    delta1 P k B E D =
      Real.sqrt (P.n k : ℝ) * biasN P k *
        dot (foldD 0 D) (delta1Coeff P k B E) := by
  let Ba := foldB 0 B
  let Ea := foldE 0 E
  let eb := Ebar Ba Ea
  let H := HlamInv P k Ba Ea
  let beta := betaHatA P k B E
  let da := foldD 0 D
  have h1 : dot beta (mv H (mv (transp eb) da)) =
      dot (mv (transp H) beta) (mv (transp eb) da) := by
    exact dot_mv beta H (mv (transp eb) da)
  have h2 : dot (mv (transp H) beta) (mv (transp eb) da) =
      dot (mv (transp (transp eb)) (mv (transp H) beta)) da := by
    exact dot_mv (mv (transp H) beta) (transp eb) da
  have h3 : mv (transp (transp eb)) (mv (transp H) beta) =
      mv eb (mv H beta) := by
    rw [show transp (transp eb) = eb by simp [transp]]
    change mv eb (mv (transp (HlamInv P k Ba Ea)) beta) =
      mv eb (mv (HlamInv P k Ba Ea) beta)
    rw [HlamInv_transpose]
  calc
    delta1 P k B E D = Real.sqrt (P.n k : ℝ) * biasN P k *
        dot beta (mv H (mv (transp eb) da)) := rfl
    _ = Real.sqrt (P.n k : ℝ) * biasN P k *
        dot (mv eb (mv H beta)) da := by rw [h1, h2, h3]
    _ = Real.sqrt (P.n k : ℝ) * biasN P k *
        dot da (mv eb (mv H beta)) := by rw [dot_comm]
    _ = Real.sqrt (P.n k : ℝ) * biasN P k *
        dot da (delta1Coeff P k B E) := rfl

lemma olsNoise_eq_transp_mulVec (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) :
    olsNoise P k B E = transp (foldE 1 E) *ᵥ olsCoef (foldB 1 B) := by
  rfl

lemma olsCoef_nrm2 {n d : ℕ} (Bb : Mat n (d + 1)) :
    nrm2 (olsCoef Bb) = e1InvMat Bb := by
  let e := evec (0 : Fin (d + 1))
  let G := transp Bb * Bb
  by_cases hdet : G.det = 0
  · simp [olsCoef, e1InvMat, e, G, matInv, hdet, nrm2, dot]
  · let v := mv (matInv G) e
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
    have hmat : G * matInv G = 1 := by
      rw [matInv_eq_inv _ hdet]
      exact Matrix.mul_nonsing_inv _ hu
    have hGv : mv G v = e := by
      dsimp [v]
      simp only [mv]
      rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
    have hinner : mv (transp Bb) (mv Bb v) = e := by
      simp only [mv] at hGv ⊢
      rw [Matrix.mulVec_mulVec]
      simpa [G] using hGv
    calc
      nrm2 (olsCoef Bb) = dot (mv Bb v) (mv Bb v) := rfl
      _ = dot v (mv (transp Bb) (mv Bb v)) := by
        simpa [olsCoef, v] using (dot_mv v (transp Bb) (mv Bb v)).symm
      _ = dot v e := by rw [hinner]
      _ = dot e v := dot_comm v e
      _ = e1InvMat Bb := rfl

lemma e1InvMat_nonneg {n d : ℕ} (Bb : Mat n (d + 1)) : 0 ≤ e1InvMat Bb := by
  let e := evec (0 : Fin (d + 1))
  let G := transp Bb * Bb
  by_cases hdet : G.det = 0
  · simp [e1InvMat, e, G, matInv, hdet]
  · let v := mv (matInv G) e
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
    have hmat : G * matInv G = 1 := by
      rw [matInv_eq_inv _ hdet]
      exact Matrix.mul_nonsing_inv _ hu
    have hGv : mv G v = e := by
      dsimp [v]
      simp only [mv]
      rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
    have hinner : mv (transp Bb) (mv Bb v) = e := by
      simp only [mv] at hGv ⊢
      rw [Matrix.mulVec_mulVec]
      simpa [G] using hGv
    have hdot : dot e v = dot (mv (transp Bb) (mv Bb v)) v := by rw [hinner]
    calc
      e1InvMat Bb = dot e v := rfl
      _ = dot (mv (transp Bb) (mv Bb v)) v := hdot
      _ = dot (mv Bb v) (mv Bb v) := (dot_mv (mv Bb v) Bb v).symm
      _ = nrm2 (mv Bb v) := rfl
      _ ≥ 0 := nrm2_nonneg _

lemma W2Data_nonneg (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) :
    0 ≤ W2Data P k B E := by
  unfold W2Data
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (nrm2_nonneg _)) (sq_nonneg _))
    (e1InvMat_nonneg _)

lemma V1Data_nonneg (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) :
    0 ≤ V1Data P k B E := by
  unfold V1Data
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (nrm2_nonneg _)

lemma delta2_eq_dot (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) :
    delta2 P k B E =
      Real.sqrt (P.n k : ℝ) * biasN P k *
        dot (olsCoef (foldB 1 B))
          (fun i => dot (foldE 1 E i) (thetaBase P k B E)) := by
  unfold delta2
  rw [olsNoise_eq_transp_mulVec]
  have hdot := (dot_mv (olsCoef (foldB 1 B)) (foldE 1 E) (thetaBase P k B E)).symm
  rw [hdot]
  congr 2

end GaussianAlgebra

namespace DataMeasurable

open MeasurableAux

lemma measurable_foldB {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (s : Fin 2)
    {B : Ω → BData n d} (hB : Measurable B) :
    Measurable (fun ω => foldB s (B ω)) := by
  by_cases hs : s = 0
  · subst hs
    simpa [foldB] using
      (measurable_fst : Measurable (Prod.fst : BData n d → Mat n (d + 1))).comp hB
  · simp only [foldB, if_neg hs]
    simpa using
      (measurable_snd : Measurable (Prod.snd : BData n d → Mat n (d + 1))).comp hB

lemma measurable_foldE {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (s : Fin 2)
    {E : Ω → EData n p} (hE : Measurable E) :
    Measurable (fun ω => foldE s (E ω)) := by
  by_cases hs : s = 0
  · subst hs
    simpa [foldE] using
      (measurable_fst : Measurable (Prod.fst : EData n p → Mat n p)).comp hE
  · simp only [foldE, if_neg hs]
    simpa using
      (measurable_snd : Measurable (Prod.snd : EData n p → Mat n p)).comp hE

lemma measurable_foldD {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (s : Fin 2)
    {D : Ω → DData n} (hD : Measurable D) :
    Measurable (fun ω => foldD s (D ω)) := by
  by_cases hs : s = 0
  · subst hs
    simpa [foldD] using
      (measurable_fst : Measurable (Prod.fst : DData n → Vec n)).comp hD
  · simp only [foldD, if_neg hs]
    simpa using
      (measurable_snd : Measurable (Prod.snd : DData n → Vec n)).comp hD

lemma measurable_e1InvMat {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {B : Ω → Mat n (d + 1)} (hB : Measurable B) :
    Measurable (fun ω => e1InvMat (B ω)) := by
  let e : Vec (d + 1) := evec 0
  have he : Measurable (fun _ : Ω => e) := measurable_const
  have hgram : Measurable (fun ω => transp (B ω) * B ω) :=
    measurable_mul (measurable_transp hB) hB
  have hinv : Measurable (fun ω => matInv (transp (B ω) * B ω)) :=
    measurable_matInv hgram
  have hvec : Measurable (fun ω => mv (matInv (transp (B ω) * B ω)) e) :=
    measurable_mv hinv he
  simpa [e1InvMat, e] using measurable_dot he hvec

lemma measurable_olsNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Params) (k : ℕ) {B : Ω → BData (P.n k) (P.d k)}
    {E : Ω → EData (P.n k) (P.p k)} (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => olsNoise P k (B ω) (E ω)) := by
  let e : Vec (P.d k + 1) := evec 0
  have he : Measurable (fun _ : Ω => e) := measurable_const
  have hBb : Measurable (fun ω => foldB 1 (B ω)) := measurable_foldB 1 hB
  have hEb : Measurable (fun ω => foldE 1 (E ω)) := measurable_foldE 1 hE
  have hgram : Measurable (fun ω => transp (foldB 1 (B ω)) * foldB 1 (B ω)) :=
    measurable_mul (measurable_transp hBb) hBb
  have hinv : Measurable (fun ω => matInv (transp (foldB 1 (B ω)) * foldB 1 (B ω))) :=
    measurable_matInv hgram
  have hv : Measurable (fun ω => mv (matInv (transp (foldB 1 (B ω)) *
      foldB 1 (B ω))) e) := measurable_mv hinv he
  have hu : Measurable (fun ω => mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
      foldB 1 (B ω))) e)) := measurable_mv hBb hv
  have hout : Measurable (fun ω => mv (transp (foldE 1 (E ω)))
      (mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
        foldB 1 (B ω))) e))) := measurable_mv (measurable_transp hEb) hu
  simpa [olsNoise, e, mv] using hout

lemma measurable_betaHatA {Ω : Type*} [MeasurableSpace Ω]
    (P : Params) (k : ℕ) {B : Ω → BData (P.n k) (P.d k)}
    {E : Ω → EData (P.n k) (P.p k)} (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => betaHatA P k (B ω) (E ω)) := by
  classical
  let e : Vec (P.d k + 1) := evec 0
  let beta : Vec (P.p k) := P.βA k
  have he : Measurable (fun _ : Ω => e) := measurable_const
  have hbeta : Measurable (fun _ : Ω => beta) := measurable_const
  have hBb : Measurable (fun ω => foldB 1 (B ω)) := measurable_foldB 1 hB
  have hEb : Measurable (fun ω => foldE 1 (E ω)) := measurable_foldE 1 hE
  have hgram : Measurable (fun ω => transp (foldB 1 (B ω)) * foldB 1 (B ω)) :=
    measurable_mul (measurable_transp hBb) hBb
  have hinv : Measurable (fun ω => matInv (transp (foldB 1 (B ω)) * foldB 1 (B ω))) :=
    measurable_matInv hgram
  have hv : Measurable (fun ω => mv (matInv (transp (foldB 1 (B ω)) *
      foldB 1 (B ω))) e) := measurable_mv hinv he
  have hu : Measurable (fun ω => mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
      foldB 1 (B ω))) e)) := measurable_mv hBb hv
  have hnoise : Measurable (fun ω => mv (transp (foldE 1 (E ω)))
      (mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
        foldB 1 (B ω))) e))) := measurable_mv (measurable_transp hEb) hu
  have htrue : Measurable (fun ω => beta + mv (transp (foldE 1 (E ω)))
      (mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
        foldB 1 (B ω))) e))) := measurable_vec_add hbeta hnoise
  let good : Ω → Vec (P.p k) := fun ω => beta + mv (transp (foldE 1 (E ω)))
      (mv (foldB 1 (B ω)) (mv (matInv (transp (foldB 1 (B ω)) *
        foldB 1 (B ω))) e))
  let bad : Ω → Vec (P.p k) := fun _ => 0
  let cond : Ω → Prop := fun ω => rankFull (foldB 1 (B ω))
  have hgood : Measurable good := htrue
  have hbad : Measurable bad := measurable_const
  have hcond : MeasurableSet {ω | cond ω} := measurable_set_rankFull hBb
  have hite : Measurable (fun ω => if cond ω then good ω else bad ω) :=
    @Measurable.ite Ω (Vec (P.p k)) good bad _ _ cond (Classical.decPred cond) hcond hgood hbad
  simpa [betaHatA, e, beta, mv, good, bad, cond] using hite

lemma measurable_Ebar {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {B : Ω → Mat n (d + 1)} {E : Ω → Mat n p}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => Ebar (B ω) (E ω)) := by
  have hgram : Measurable (fun ω => transp (B ω) * B ω) :=
    measurable_mul (measurable_transp hB) hB
  have hinv : Measurable (fun ω => matInv (transp (B ω) * B ω)) :=
    measurable_matInv hgram
  have hP : Measurable (fun ω => B ω * matInv (transp (B ω) * B ω) * transp (B ω)) :=
    measurable_mul (measurable_mul hB hinv) (measurable_transp hB)
  have hproj : Measurable (fun ω => Iden n - B ω * matInv (transp (B ω) * B ω) *
      transp (B ω)) :=
    measurable_sub (measurable_const : Measurable (fun _ : Ω => Iden n)) hP
  have hPE : Measurable (fun ω => (Iden n - B ω * matInv (transp (B ω) * B ω) *
      transp (B ω)) * E ω) := measurable_mul hproj hE
  simpa [Ebar, ProjPerp, Iden] using hPE

lemma measurable_HlamMat (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Mat (P.n k) (P.d k + 1)} {E : Ω → Mat (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => HlamMat P k (B ω) (E ω)) := by
  have heb : Measurable (fun ω => Ebar (B ω) (E ω)) := measurable_Ebar hB hE
  have hgram : Measurable (fun ω => transp (Ebar (B ω) (E ω)) *
      Ebar (B ω) (E ω)) := measurable_mul (measurable_transp heb) heb
  have hsmul : Measurable (fun _ : Ω => (lambda1 P k) • Iden (P.p k)) := measurable_const
  simpa [HlamMat] using measurable_add hgram hsmul

lemma measurable_HlamInv (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Mat (P.n k) (P.d k + 1)} {E : Ω → Mat (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => HlamInv P k (B ω) (E ω)) := by
  simpa [HlamInv] using measurable_matInv (measurable_HlamMat P k hB hE)

lemma measurable_thetaBase (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => thetaBase P k (B ω) (E ω)) := by
  have hBa : Measurable (fun ω => foldB 0 (B ω)) := measurable_foldB 0 hB
  have hEa : Measurable (fun ω => foldE 0 (E ω)) := measurable_foldE 0 hE
  have hH : Measurable (fun ω => HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω))) :=
    measurable_HlamInv P k hBa hEa
  have htheta : Measurable (fun _ : Ω => P.θM k) := measurable_const
  have hmv : Measurable (fun ω => mv (HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω)))
      (P.θM k)) := measurable_mv hH htheta
  have hsmul : Measurable (fun ω => (lambda1 P k) •
      mv (HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω))) (P.θM k)) :=
    measurable_vec_smul measurable_const hmv
  simpa [thetaBase] using measurable_vec_sub htheta hsmul

lemma measurable_thetaNoise (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    {D : Ω → DData (P.n k)} (hB : Measurable B) (hE : Measurable E) (hD : Measurable D) :
    Measurable (fun ω => thetaNoise P k (B ω) (E ω) (D ω)) := by
  have hBa : Measurable (fun ω => foldB 0 (B ω)) := measurable_foldB 0 hB
  have hEa : Measurable (fun ω => foldE 0 (E ω)) := measurable_foldE 0 hE
  have hDa : Measurable (fun ω => foldD 0 (D ω)) := measurable_foldD 0 hD
  have hH : Measurable (fun ω => HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω))) :=
    measurable_HlamInv P k hBa hEa
  have heb : Measurable (fun ω => Ebar (foldB 0 (B ω)) (foldE 0 (E ω))) :=
    measurable_Ebar hBa hEa
  have hvec : Measurable (fun ω => mv (transp (Ebar (foldB 0 (B ω)) (foldE 0 (E ω))))
      (foldD 0 (D ω))) := measurable_mv (measurable_transp heb) hDa
  simpa [thetaNoise] using measurable_mv hH hvec

lemma measurable_delta1 (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    {D : Ω → DData (P.n k)} (hB : Measurable B) (hE : Measurable E) (hD : Measurable D) :
    Measurable (fun ω => delta1 P k (B ω) (E ω) (D ω)) := by
  have hbeta := measurable_betaHatA P k hB hE
  have hnoise := measurable_thetaNoise P k hB hE hD
  have hdot := measurable_dot hbeta hnoise
  have hc : Measurable (fun _ : Ω => Real.sqrt (P.n k : ℝ) * biasN P k) := measurable_const
  simpa [delta1] using hc.mul hdot

lemma measurable_delta2 (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => delta2 P k (B ω) (E ω)) := by
  have hols := measurable_olsNoise P k hB hE
  have htheta := measurable_thetaBase P k hB hE
  have hdot := measurable_dot hols htheta
  have hc : Measurable (fun _ : Ω => Real.sqrt (P.n k : ℝ) * biasN P k) := measurable_const
  simpa [delta2] using hc.mul hdot

lemma measurable_delta3 (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => delta3 P k (B ω) (E ω)) := by
  have htheta := measurable_thetaBase P k hB hE
  have hbeta : Measurable (fun _ : Ω => P.βA k) := measurable_const
  have hthetaM : Measurable (fun _ : Ω => P.θM k) := measurable_const
  have hdot1 := measurable_dot hbeta htheta
  have hdot2 := measurable_dot hbeta hthetaM
  have hinner : Measurable (fun ω => biasN P k * dot (P.βA k) (thetaBase P k (B ω) (E ω)) -
      dot (P.βA k) (P.θM k)) :=
    (measurable_const.mul hdot1).sub hdot2
  have hsqrt : Measurable (fun _ : Ω => Real.sqrt (P.n k : ℝ)) := measurable_const
  simpa [delta3] using hsqrt.mul hinner

lemma measurable_W2Data (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => W2Data P k (B ω) (E ω)) := by
  have htheta := measurable_thetaBase P k hB hE
  have hnrm := measurable_nrm2 htheta
  have hBb : Measurable (fun ω => foldB 1 (B ω)) := measurable_foldB 1 hB
  have he1 := measurable_e1InvMat hBb
  have h1 : Measurable (fun ω => (P.n k : ℝ) * nrm2 (thetaBase P k (B ω) (E ω))) :=
    measurable_const.mul hnrm
  have h2 := h1.mul (measurable_const : Measurable (fun _ : Ω => (biasN P k) ^ 2))
  simpa [W2Data] using h2.mul he1

lemma measurable_V1Data (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → BData (P.n k) (P.d k)} {E : Ω → EData (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => V1Data P k (B ω) (E ω)) := by
  have hBa : Measurable (fun ω => foldB 0 (B ω)) := measurable_foldB 0 hB
  have hEa : Measurable (fun ω => foldE 0 (E ω)) := measurable_foldE 0 hE
  have heb : Measurable (fun ω => Ebar (foldB 0 (B ω)) (foldE 0 (E ω))) :=
    measurable_Ebar hBa hEa
  have hH : Measurable (fun ω => HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω))) :=
    measurable_HlamInv P k hBa hEa
  have hbetaHat := measurable_betaHatA P k hB hE
  have hin : Measurable (fun ω => mv (HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω)))
      (betaHatA P k (B ω) (E ω))) := measurable_mv hH hbetaHat
  have hout : Measurable (fun ω => mv (Ebar (foldB 0 (B ω)) (foldE 0 (E ω)))
      (mv (HlamInv P k (foldB 0 (B ω)) (foldE 0 (E ω)))
        (betaHatA P k (B ω) (E ω)))) := measurable_mv heb hin
  have hnrm := measurable_nrm2 hout
  have hc : Measurable (fun _ : Ω => (P.n k : ℝ) * (biasN P k) ^ 2) := measurable_const
  simpa [V1Data, delta1Coeff] using hc.mul hnrm

end DataMeasurable

namespace ResolventAlgebra

open Basic

lemma inv_add_smul_I_symm {n : ℕ} (S : Mat n n) (hS : transp S = S)
    {κ : ℝ} (hdet : (S + κ • Iden n).det ≠ 0) :
    transp (matInv (S + κ • Iden n)) = matInv (S + κ • Iden n) := by
  let A := S + κ • Iden n
  have hA : transp A = A := by
    dsimp [A]
    simp [transp, Iden, Matrix.transpose_add, Matrix.transpose_smul, hS]
  rw [matInv_eq_inv _ hdet]
  change A⁻¹.transpose = A⁻¹
  have hA' : A.transpose = A := by simpa [transp] using hA
  rw [Matrix.transpose_nonsing_inv, hA']

lemma transpose_mul_self_of_symm {n : ℕ} {A : Mat n n} (hA : transp A = A) :
    transp A = A := hA

lemma symm_quad_cauchy {n : ℕ} {A : Mat n n} (hA : transp A = A)
    (hnonneg : ∀ x : Vec n, 0 ≤ dot x (mv A x))
    (u v : Vec n) :
    (dot u (mv A v)) ^ 2 ≤ dot u (mv A u) * dot v (mv A v) := by
  have hexpand : ∀ lam : ℝ,
      dot (u + lam • v) (mv A (u + lam • v)) =
        dot u (mv A u) + 2 * lam * dot u (mv A v) + lam ^ 2 * dot v (mv A v) := by
    intro lam
    have hmv : mv A (u + lam • v) = mv A u + lam • mv A v := by
      simp [mv, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmv]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, smul_eq_mul]
    have hsymm : dot v (mv A u) = dot u (mv A v) := by
      calc
        dot v (mv A u) = dot (mv (transp A) v) u := Basic.dot_mv v A u
        _ = dot (mv A v) u := by rw [hA]
        _ = dot u (mv A v) := Basic.dot_comm _ _
    rw [hsymm]
    ring
  let a := dot u (mv A u)
  let b := dot u (mv A v)
  let c := dot v (mv A v)
  have ha : 0 ≤ a := hnonneg u
  have hc : 0 ≤ c := hnonneg v
  have hpoly : ∀ lam : ℝ, 0 ≤ a + 2 * lam * b + lam ^ 2 * c := by
    intro lam
    have h := hnonneg (u + lam • v)
    rw [hexpand lam] at h
    simpa [a, b, c] using h
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hbne
      let lam : ℝ := -(a + 1) / (2 * b)
      have hneg : a + 2 * lam * b + lam ^ 2 * c < 0 := by
        dsimp [lam]
        rw [hc0]
        have hterm : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
          field_simp [hbne]
        have hval : a + 2 * (-(a + 1) / (2 * b)) * b +
            (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
          rw [hterm]
          ring
        rw [hval]
        norm_num
      linarith [hpoly lam]
    simp [b, c, hb0, hc0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let lam : ℝ := -b / c
    have hlam := hpoly lam
    have hcalc : a + 2 * lam * b + lam ^ 2 * c = a - b ^ 2 / c := by
      dsimp [lam]
      field_simp [ne_of_gt hcpos]
      ring
    rw [hcalc] at hlam
    have hdiv : b ^ 2 / c ≤ a := by linarith
    exact (div_le_iff₀ hcpos).mp hdiv

lemma symm_quad_op_sq_le {n : ℕ} {A : Mat n n} (hA : transp A = A)
    (hnonneg : ∀ x : Vec n, 0 ≤ dot x (mv A x))
    {c : ℝ} (hc : 0 ≤ c)
    (hupper : ∀ x : Vec n, dot x (mv A x) ≤ c * dot x x)
    (x : Vec n) :
    dot (mv A x) (mv A x) ≤ c ^ 2 * dot x x := by
  let y := mv A x
  let X := dot x x
  let Y := dot y y
  have hX : 0 ≤ X := by simpa [X, dot_self_eq_nrm2] using nrm2_nonneg x
  have hY : 0 ≤ Y := by simpa [Y, dot_self_eq_nrm2] using nrm2_nonneg y
  have hdotxy : dot x (mv A y) = Y := by
    have h1 := Basic.dot_mv x A y
    rw [h1, hA]
  have hcs := symm_quad_cauchy hA hnonneg x y
  have hxle : dot x (mv A x) ≤ c * X := by simpa [X] using hupper x
  have hyle : dot y (mv A y) ≤ c * Y := by simpa [Y] using hupper y
  have hprod : (dot x (mv A y)) ^ 2 ≤ (c * X) * (c * Y) := by
    exact hcs.trans (mul_le_mul hxle hyle (hnonneg y) (mul_nonneg hc hX))
  have hYZ : Y ^ 2 ≤ (c ^ 2 * X) * Y := by
    rw [hdotxy] at hprod
    nlinarith [hprod]
  have hgoal : Y ≤ c ^ 2 * X := by
    by_cases hY0 : Y = 0
    · rw [hY0]
      positivity
    · have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
      have hYZ' : Y * Y ≤ c ^ 2 * X * Y := by simpa [sq] using hYZ
      exact (mul_le_mul_iff_left₀ hYpos).mp hYZ'
  simpa [y, Y, X] using hgoal

lemma inv_add_smul_I_det_ne_zero {n : ℕ} (S : Mat n n) (hS : transp S = S)
    (hSnonneg : ∀ x : Vec n, 0 ≤ dot x (mv S x)) {κ : ℝ} (hκ : 0 < κ) :
    (S + κ • Iden n).det ≠ 0 := by
  have hsymm : (S + κ • Iden n)ᵀ = S + κ • Iden n := by
    simp [transp, Iden, Matrix.transpose_add, Matrix.transpose_smul, hS]
  have hpd : (S + κ • Iden n).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm ?_
    intro x hx
    have hxx0 : 0 < x ⬝ᵥ x := by
      have hne : x ⬝ᵥ x ≠ 0 := by
        intro h
        exact hx ((dotProduct_self_eq_zero).mp h)
      exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i)))
        (Ne.symm hne)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [Iden, Matrix.one_mulVec, star_trivial]
    rw [dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]
    have hSx : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
      simpa [dot, dotProduct] using hSnonneg x
    nlinarith [mul_pos hκ hxx0]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit |> isUnit_iff_ne_zero.mp

lemma inv_add_smul_I_KSK_bounds {n : ℕ} (S : Mat n n) (hS : transp S = S)
    (hSnonneg : ∀ x : Vec n, 0 ≤ dot x (mv S x)) {κ : ℝ} (hκ : 0 < κ) :
    let K := matInv (S + κ • Iden n)
    let A := K * S * K
    transp K = K ∧ transp A = A ∧
      (∀ x : Vec n, 0 ≤ dot x (mv A x)) ∧
      (∀ x : Vec n, dot x (mv A x) ≤ κ⁻¹ * dot x x) ∧
      (∀ x : Vec n, dot (mv A x) (mv A x) ≤ (κ⁻¹) ^ 2 * dot x x) := by
  intro K A
  let Mmat : Mat n n := S + κ • Iden n
  have hdet : Mmat.det ≠ 0 := inv_add_smul_I_det_ne_zero S hS hSnonneg hκ
  have hK : transp K = K := by
    simpa [K, Mmat] using inv_add_smul_I_symm S hS (κ := κ) hdet
  have hA : transp A = A := by
    dsimp [A]
    simp [transp, Matrix.transpose_mul, hK, hS, Matrix.mul_assoc]
  have hu : IsUnit Mmat.det := isUnit_iff_ne_zero.mpr hdet
  have hMK : Mmat * K = 1 := by
    dsimp [K, Mmat]
    rw [matInv_eq_inv _ hdet]
    exact Matrix.mul_nonsing_inv _ hu
  have hKM : K * Mmat = 1 := by
    dsimp [K, Mmat]
    rw [matInv_eq_inv _ hdet]
    exact Matrix.nonsing_inv_mul _ hu
  have hc0 : 0 ≤ κ⁻¹ := (inv_pos.mpr hκ).le
  have hAquad : ∀ x : Vec n, 0 ≤ dot x (mv A x) := by
    intro x
    let y := mv K x
    have hAy : mv A x = mv K (mv S y) := by
      dsimp [A, y]
      change (K * S * K) *ᵥ x = K *ᵥ (S *ᵥ (K *ᵥ x))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hKx : dot x (mv A x) = dot y (mv S y) := by
      rw [hAy]
      calc
        dot x (mv K (mv S y)) = dot (mv (transp K) x) (mv S y) :=
          Basic.dot_mv x K (mv S y)
        _ = dot y (mv S y) := by rw [hK]
    simpa [hKx] using hSnonneg y
  have hupper : ∀ x : Vec n, dot x (mv A x) ≤ κ⁻¹ * dot x x := by
    intro x
    let y := mv K x
    have hMx : mv Mmat y = x := by
      dsimp [y]
      change Mmat *ᵥ (K *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hMK]
      simp
    have hmvM : mv Mmat y = mv S y + κ • y := by
      dsimp [Mmat]
      simp [mv, Matrix.add_mulVec, Matrix.smul_mulVec, Iden]
    have hx' : x = mv S y + κ • y := by
      rw [← hMx, hmvM]
    have hAy : dot x (mv A x) = dot y (mv S y) := by
      have hmul : mv A x = mv K (mv S y) := by
        dsimp [A, y]
        change (K * S * K) *ᵥ x = K *ᵥ (S *ᵥ (K *ᵥ x))
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hmul]
      calc
        dot x (mv K (mv S y)) = dot (mv (transp K) x) (mv S y) :=
          Basic.dot_mv x K (mv S y)
        _ = dot y (mv S y) := by rw [hK]
    have hS_le : dot y (mv S y) ≤ dot y (mv Mmat y) := by
      rw [hmvM, Basic.dot_add_right, Basic.dot_smul_right]
      have hyy : 0 ≤ dot y y := by
        simpa [dot_self_eq_nrm2] using nrm2_nonneg y
      nlinarith
    have hMxdot : dot y (mv Mmat y) = dot y x := by rw [hMx]
    have hdiff : dot x x - κ * dot y x =
        dot (mv S y) (mv S y) + κ * dot y (mv S y) := by
      have hxx : dot x x = dot (mv S y) (mv S y) + 2 * κ * dot y (mv S y) +
          κ ^ 2 * dot y y := by
        rw [hx']
        simp only [Basic.dot_add_left, Basic.dot_add_right,
          Basic.dot_smul_left, Basic.dot_smul_right]
        have hsym : dot (mv S y) y = dot y (mv S y) := Basic.dot_comm _ _
        rw [hsym]
        ring
      have hdot : dot y x = dot y (mv S y) + κ * dot y y := by
        rw [hx', Basic.dot_add_right, Basic.dot_smul_right]
      rw [hxx, hdot]
      ring
    have hSsq : 0 ≤ dot (mv S y) (mv S y) := by
      simpa [dot_self_eq_nrm2] using nrm2_nonneg (mv S y)
    have hSy : 0 ≤ dot y (mv S y) := hSnonneg y
    have hκy : κ * dot y x ≤ dot x x := by
      have hnonneg : 0 ≤ dot (mv S y) (mv S y) + κ * dot y (mv S y) := by
        exact add_nonneg hSsq (mul_nonneg hκ.le hSy)
      linarith
    have hKbound : dot y x ≤ κ⁻¹ * dot x x := by
      have hmul := mul_le_mul_of_nonneg_left hκy (inv_pos.mpr hκ).le
      have hcancel : κ⁻¹ * (κ * dot y x) = dot y x := by
        field_simp [hκ.ne']
      rw [hcancel] at hmul
      exact hmul
    have hS_le' : dot y (mv S y) ≤ dot y x := by
      rwa [hMxdot] at hS_le
    rw [hAy]
    exact le_trans hS_le' hKbound
  have hnorm : ∀ x : Vec n, dot (mv A x) (mv A x) ≤ (κ⁻¹) ^ 2 * dot x x := by
    intro x
    exact symm_quad_op_sq_le hA hAquad hc0 hupper x
  exact ⟨hK, hA, hAquad, hupper, hnorm⟩

lemma HlamMat_eq_smul_HkapMat (P : Params) (k : ℕ)
    (B : Mat (P.n k) (P.d k + 1)) (E : Mat (P.n k) (P.p k))
    (hrn : (rn P k : ℝ) ≠ 0) :
    HlamMat P k B E = (rn P k : ℝ) • HkapMat P k B E := by
  ext i j
  simp [HlamMat, HkapMat, lambda1, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [mul_add, Finset.mul_sum]
  have hrn' : (((P.n k - P.d k - 1 : ℕ) : ℝ)) ≠ 0 := by
    simpa [rn] using hrn
  have hsum : (∑ x : Fin (P.n k),
      (((P.n k - P.d k - 1 : ℕ) : ℝ)) *
        ((((P.n k - P.d k - 1 : ℕ) : ℝ))⁻¹ *
        (Ebar B E x i * Ebar B E x j))) =
      ∑ x : Fin (P.n k), Ebar B E x i * Ebar B E x j := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [← mul_assoc, mul_inv_cancel₀ hrn', one_mul]
  rw [hsum]
  ring

lemma HkapMat_eq_smul_HlamMat (P : Params) (k : ℕ)
    (B : Mat (P.n k) (P.d k + 1)) (E : Mat (P.n k) (P.p k))
    (hrn : (rn P k : ℝ) ≠ 0) :
    HkapMat P k B E = (rn P k : ℝ)⁻¹ • HlamMat P k B E := by
  rw [HlamMat_eq_smul_HkapMat P k B E hrn, smul_smul, inv_mul_cancel₀ hrn,
    one_smul]

lemma HlamMat_det_ne_zero (P : Params) (k : ℕ)
    (B : Mat (P.n k) (P.d k + 1)) (E : Mat (P.n k) (P.p k))
    (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    (HlamMat P k B E).det ≠ 0 := by
  have hlam : 0 < lambda1 P k := by
    unfold lambda1
    exact mul_pos hκ (Nat.cast_pos.mpr hrn)
  simpa [HlamMat] using gram_add_smul_I_det_ne_zero (lam := lambda1 P k) (Ebar B E) hlam

lemma HkapMat_det_ne_zero (P : Params) (k : ℕ)
    (B : Mat (P.n k) (P.d k + 1)) (E : Mat (P.n k) (P.p k))
    (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    (HkapMat P k B E).det ≠ 0 := by
  have hrn_ne : (rn P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  rw [HkapMat_eq_smul_HlamMat P k B E hrn_ne, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hrn_ne))
    (HlamMat_det_ne_zero P k B E hrn hκ)

lemma HlamInv_eq_smul_HkapInv (P : Params) (k : ℕ)
    (B : Mat (P.n k) (P.d k + 1)) (E : Mat (P.n k) (P.p k))
    (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    HlamInv P k B E = (rn P k : ℝ)⁻¹ • HkapInv P k B E := by
  have hrn_ne : (rn P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have hHK := HkapMat_det_ne_zero P k B E hrn hκ
  have hHL := HlamMat_det_ne_zero P k B E hrn hκ
  rw [HlamInv, HkapInv, matInv_eq_inv _ hHL, matInv_eq_inv _ hHK,
    HlamMat_eq_smul_HkapMat P k B E hrn_ne]
  letI : Invertible (rn P k : ℝ) := invertibleOfNonzero hrn_ne
  rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hHK)]
  simp

lemma thetaBase_eq_of_rn_pos (P : Params) (k : ℕ) (hrn : 0 < rn P k)
    (hκ : 0 < P.κ1) (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k)) :
    thetaBase P k B E =
      P.θM k - P.κ1 • (HkapInv P k (foldB 0 B) (foldE 0 E) *ᵥ P.θM k) := by
  have hrn_ne : (rn P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have hinv := HlamInv_eq_smul_HkapInv P k (foldB 0 B) (foldE 0 E) hrn hκ
  dsimp [thetaBase]
  rw [hinv, Matrix.smul_mulVec, smul_smul]
  congr 2
  change P.κ1 * (rn P k : ℝ) * (rn P k : ℝ)⁻¹ = P.κ1
  rw [mul_assoc, mul_inv_cancel₀ hrn_ne, mul_one]

end ResolventAlgebra

/-! ## Probability-space model and assumptions -/

structure Model (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  μ_prob : IsProbabilityMeasure μ
  P : Params
  data : ∀ k, Ω → RawData (P.n k) (P.p k) (P.d k)
  data_meas : ∀ k, Measurable (data k)
  SigmaB : ∀ k, Mat (P.d k + 1) (P.d k + 1)
  rowLaw : ∀ k, ProbabilityMeasure (BRow (P.d k))
  c1lim : ℝ
  c2lim : ℝ
  alpha : ℝ
  bA : ℝ
  tM : ℝ
  g : ℝ
  tau : ℝ
  sigmaMin : ℝ
  sigmaMax : ℝ
  aK : ℝ
  bK : ℝ

variable {Ω : Type} [MeasurableSpace Ω]

instance (M : Model Ω) : IsProbabilityMeasure M.μ := M.μ_prob

noncomputable def Model.B (M : Model Ω) (k : ℕ) : Ω → BData (M.P.n k) (M.P.d k) :=
  fun ω => (M.data k ω).1

noncomputable def Model.E (M : Model Ω) (k : ℕ) : Ω → EData (M.P.n k) (M.P.p k) :=
  fun ω => (M.data k ω).2.1

noncomputable def Model.D (M : Model Ω) (k : ℕ) : Ω → DData (M.P.n k) :=
  fun ω => (M.data k ω).2.2

noncomputable def Model.Ba (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.n k) (M.P.d k + 1) :=
  foldB 0 (M.B k ω)

noncomputable def Model.Bb (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.n k) (M.P.d k + 1) :=
  foldB 1 (M.B k ω)

noncomputable def Model.Ea (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.n k) (M.P.p k) :=
  foldE 0 (M.E k ω)

noncomputable def Model.Eb (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.n k) (M.P.p k) :=
  foldE 1 (M.E k ω)

noncomputable def Model.Da (M : Model Ω) (k : ℕ) (ω : Ω) : Vec (M.P.n k) :=
  foldD 0 (M.D k ω)

noncomputable def Model.Db (M : Model Ω) (k : ℕ) (ω : Ω) : Vec (M.P.n k) :=
  foldD 1 (M.D k ω)

noncomputable def Model.BLaw (M : Model Ω) (k : ℕ) : Measure (BData (M.P.n k) (M.P.d k)) :=
  (Measure.pi (fun _ : Fin (M.P.n k) => (M.rowLaw k : Measure (BRow (M.P.d k))))).prod
    (Measure.pi (fun _ : Fin (M.P.n k) => (M.rowLaw k : Measure (BRow (M.P.d k)))))

noncomputable def Model.ELaw (M : Model Ω) (k : ℕ) : Measure (EData (M.P.n k) (M.P.p k)) :=
  (Measure.pi (fun _ : Fin (M.P.n k) => stdNormalVec (M.P.p k))).prod
    (Measure.pi (fun _ : Fin (M.P.n k) => stdNormalVec (M.P.p k)))

noncomputable def Model.DLaw (M : Model Ω) (k : ℕ) : Measure (DData (M.P.n k)) :=
  (Measure.pi (fun _ : Fin (M.P.n k) => stdNormal)).prod
    (Measure.pi (fun _ : Fin (M.P.n k) => stdNormal))

instance (M : Model Ω) (k : ℕ) : IsProbabilityMeasure (M.BLaw k) := by
  rw [Model.BLaw]
  infer_instance

instance (M : Model Ω) (k : ℕ) : IsProbabilityMeasure (M.ELaw k) := by
  rw [Model.ELaw]
  infer_instance

instance (M : Model Ω) (k : ℕ) : IsProbabilityMeasure (M.DLaw k) := by
  rw [Model.DLaw]
  infer_instance

noncomputable def Model.spectralBound (M : Model Ω) (k : ℕ) : Prop :=
  ∀ x : Vec (M.P.d k + 1),
    0 ≤ nrm2 x ∧
      M.sigmaMin * nrm2 x ≤ nrm2 (mv (M.SigmaB k) x) ∧
        nrm2 (mv (M.SigmaB k) x) ≤ M.sigmaMax * nrm2 x

noncomputable def Model.rankBaProb (M : Model Ω) (k : ℕ) : ℝ :=
  M.μ.real {ω | rankFull (M.Ba k ω)}

noncomputable def Model.rankBbProb (M : Model Ω) (k : ℕ) : ℝ :=
  M.μ.real {ω | rankFull (M.Bb k ω)}

noncomputable def Model.e1Inv (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  e1InvMat (M.Ba k ω)

noncomputable def Model.e1InvB (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  e1InvMat (M.Bb k ω)

noncomputable def Model.e1SigmaInv (M : Model Ω) (k : ℕ) : ℝ :=
  dot (evec (0 : Fin (M.P.d k + 1)))
    (mv (matInv (M.SigmaB k)) (evec (0 : Fin (M.P.d k + 1))))

noncomputable def Model.f5SigmaB (M : Model Ω) : ℝ :=
  M.tau / (1 - M.c2lim)

noncomputable def Model.f1lim (M : Model Ω) : ℝ :=
  f1 M.P.κ1 M.c1lim

noncomputable def Model.f2lim (M : Model Ω) : ℝ :=
  f2 M.P.κ1 M.c1lim

noncomputable def Model.biasLim (M : Model Ω) : ℝ :=
  (1 - M.P.κ1 * M.f1lim)⁻¹

noncomputable def Model.alphaN (M : Model Ω) (k : ℕ) : ℝ :=
  (M.P.n k : ℝ) / (rn M.P k : ℝ)

noncomputable def Model.Sres (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.p k) (M.P.p k) :=
  let eb := Ebar (M.Ba k ω) (M.Ea k ω)
  ((rn M.P k : ℝ)⁻¹) • (transp eb * eb)

noncomputable def Model.Kres (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.p k) (M.P.p k) :=
  HkapInv M.P k (M.Ba k ω) (M.Ea k ω)

noncomputable def Model.KSK (M : Model Ω) (k : ℕ) (ω : Ω) : Mat (M.P.p k) (M.P.p k) :=
  M.Kres k ω * M.Sres k ω * M.Kres k ω

noncomputable def Model.e1InvScaledB (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  let e := evec (0 : Fin (M.P.d k + 1))
  let Bb := M.Bb k ω
  dot e (mv (matInv (((M.P.n k : ℝ)⁻¹) • (transp Bb * Bb))) e)

noncomputable def Model.Delta1 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  delta1 M.P k (M.B k ω) (M.E k ω) (M.D k ω)

noncomputable def Model.Delta2 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  delta2 M.P k (M.B k ω) (M.E k ω)

noncomputable def Model.Delta3 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  delta3 M.P k (M.B k ω) (M.E k ω)

noncomputable def Model.V1 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  let Ba := M.Ba k ω
  let Ea := M.Ea k ω
  let betaRank := betaHatA M.P k (M.B k ω) (M.E k ω)
  (M.P.n k : ℝ) * (biasN M.P k) ^ 2 *
    nrm2 (mv (Ebar Ba Ea) (mv (HlamInv M.P k Ba Ea) betaRank))

noncomputable def Model.V2 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  let nR := (M.P.n k : ℝ)
  let cBias := M.biasLim
  nR⁻¹ * M.alpha * cBias ^ 2 * M.e1InvScaledB k ω * matTrace (M.KSK k ω) +
    M.alpha * cBias ^ 2 * dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))

noncomputable def Model.V3 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  let nR := (M.P.n k : ℝ)
  let cBias := M.biasLim
  nR⁻¹ * M.alpha * cBias ^ 2 * M.f5SigmaB * matTrace (M.KSK k ω) +
    M.alpha * cBias ^ 2 * dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))

noncomputable def Model.V4 (M : Model Ω) : ℝ :=
  M.c1lim * M.biasLim ^ 2 * M.f5SigmaB * M.f2lim +
    M.alpha * M.biasLim ^ 2 * M.f2lim * M.bA

noncomputable def Model.W2 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (M.P.n k : ℝ) * nrm2 (thetaBase M.P k (M.B k ω) (M.E k ω)) *
    (biasN M.P k) ^ 2 * M.e1InvB k ω

noncomputable def Model.W3 (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  let κ := M.P.κ1
  (M.P.n k : ℝ) * M.biasLim ^ 2 *
    (1 - 2 * κ * M.f1lim - κ ^ 2 * deriv (fun z => f1 z M.c1lim) κ) *
      nrm2 (M.P.θM k) * M.e1InvB k ω

noncomputable def Model.W4 (M : Model Ω) : ℝ :=
  let κ := M.P.κ1
  M.biasLim ^ 2 *
    (1 - 2 * κ * M.f1lim - κ ^ 2 * deriv (fun z => f1 z M.c1lim) κ) *
      M.f5SigmaB * M.tM

noncomputable def Model.Vlim (M : Model Ω) : ℝ :=
  let κ := M.P.κ1
  κ ^ 2 * M.biasLim ^ 2 *
    (((M.f1lim * κ) ^ 4) / (M.c1lim * (1 - M.c2lim))) *
      h1 (-κ) M.c1lim * (M.g ^ 2 + M.bA * M.tM)

noncomputable def Model.rankA (M : Model Ω) (k : ℕ) (ω : Ω) : Prop :=
  rankFull (M.Ba k ω)

noncomputable def Model.rankB (M : Model Ω) (k : ℕ) (ω : Ω) : Prop :=
  rankFull (M.Bb k ω)

/-! ## Elementary convergence notions -/

noncomputable def LittleOp (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure μ X atTop (fun _ => (0 : ℝ))

noncomputable def TendstoProb (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  LittleOp μ (fun k ω => X k ω - c)

noncomputable def TendstoGaussian (μ : Measure Ω) (X : ℕ → Ω → ℝ) (v : ℝ) : Prop :=
  ∀ t : ℝ,
    Tendsto
      (fun k => ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ)) ∂μ)
      atTop
      (𝓝 (Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2)))

noncomputable def CondGaussianZeroSeq {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (μ : Measure Ω) (Z : ∀ k, Ω → α k) (X : ℕ → Ω → ℝ) (f : ℕ → Ω → ℝ) : Prop :=
  ∀ (k : ℕ) (t : ℝ) (G : α k → ℂ), Measurable G → (∀ z, ‖G z‖ ≤ 1) →
    (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ)) * G (Z k ω) ∂μ) =
      (∫ ω, Complex.exp (-((t : ℂ) ^ 2 * (f k ω : ℂ) / 2)) * G (Z k ω) ∂μ)

def OpBounded (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    μ.real {ω | C < |X k ω|} < ε

namespace ProbabilityLemmas

lemma tendstoInMeasure_const (μ : Measure Ω) {l : Filter ℕ} (c : ℝ) :
    TendstoInMeasure μ (fun _ _ => c) l (fun _ => c) := by
  intro ε hε
  have hzero : (fun _ : ℕ => μ {ω | ε ≤ edist (c : ℝ) c}) = fun _ => 0 := by
    ext k
    simp [edist_self, not_le_of_gt hε]
  rw [hzero]
  exact tendsto_const_nhds

lemma integral_tendsto_zero_of_bounded
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℂ} {C : ℝ}
    (hmeas : ∀ k, AEStronglyMeasurable (F k) μ)
    (hbound : ∀ k, ∀ᵐ ω ∂μ, ‖F k ω‖ ≤ C)
    (hconv : TendstoInMeasure μ F atTop (fun _ => 0)) :
    Tendsto (fun k => ∫ ω, F k ω ∂μ) atTop (𝓝 0) := by
  classical
  refine tendsto_of_subseq_tendsto ?_
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hmeas_sub : ∀ i, AEStronglyMeasurable (fun ω => F (ns (ms i)) ω) μ :=
    fun i => hmeas (ns (ms i))
  have hbound_sub : ∀ i, ∀ᵐ ω ∂μ, ‖F (ns (ms i)) ω‖ ≤ C :=
    fun i => hbound (ns (ms i))
  have hlim_sub : ∀ᵐ ω ∂μ, Tendsto (fun i => F (ns (ms i)) ω) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [hae] with ω hω
    simpa using hω
  have hInt := tendsto_integral_of_dominated_convergence
    (F := fun i ω => F (ns (ms i)) ω) (f := fun _ => (0 : ℂ))
    (fun _ => C) hmeas_sub (integrable_const C) hbound_sub hlim_sub
  simpa [integral_zero] using hInt

lemma tendstoInMeasure_comp_continuous
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : ℕ → Ω → ℝ} {g : Ω → ℝ} {φ : ℝ → ℂ}
    (hF_meas : ∀ k, AEStronglyMeasurable (F k) μ)
    (hφ : Continuous φ) (hF : TendstoInMeasure μ F atTop g) :
    TendstoInMeasure μ (fun k ω => φ (F k ω)) atTop (fun ω => φ (g ω)) := by
  rw [MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff]
  · intro ns hns
    obtain ⟨ms, hms, hae⟩ := (hF.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hae] with ω hω
    exact hφ.continuousAt.tendsto.comp hω
  · intro k
    exact hφ.measurable.comp_aemeasurable (hF_meas k).aemeasurable |>.aestronglyMeasurable

lemma tendstoProb_const (μ : Measure Ω) (c : ℝ) :
    TendstoProb μ (fun _ _ => c) c := by
  unfold TendstoProb LittleOp
  have hfun : (fun (_k : ℕ) (_ω : Ω) => c - c) = fun _ _ => (0 : ℝ) := by
    ext k ω
    ring
  rw [hfun]
  exact tendstoInMeasure_const μ 0

lemma LittleOp.const_mul (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) {X : ℕ → Ω → ℝ}
    (hX : LittleOp μ X) : LittleOp μ (fun k ω => c * X k ω) := by
  unfold LittleOp at hX ⊢
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hzero : ∀ k : ℕ, μ.real {ω | ε ≤ ‖(0 : ℝ) * X k ω - 0‖} = 0 := by
      intro k
      have hempty : {ω : Ω | ε ≤ ‖(0 : ℝ) * X k ω - 0‖} = ∅ := by
        ext ω
        simp [not_le_of_gt hε]
      rw [hempty]
      simp
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hmem := (hX (ε / |c|) (div_pos hε hcpos)).eventually (Iio_mem_nhds (half_pos hδ))
    filter_upwards [hmem] with k hk
    have hm : {ω | ε ≤ ‖c * X k ω - 0‖} ⊆ {ω | ε / |c| ≤ ‖X k ω - 0‖} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, sub_zero, norm_mul] at hω ⊢
      rw [div_le_iff₀ hcpos]
      simpa [Real.norm_eq_abs, mul_comm] using hω
    have hle := measureReal_mono hm (measure_ne_top μ _)
    have hdist : dist (μ.real {ω | ε ≤ ‖c * X k ω - 0‖}) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      linarith
    exact hdist

lemma LittleOp.neg (μ : Measure Ω) [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (hX : LittleOp μ X) :
    LittleOp μ (fun k ω => -X k ω) := by
  simpa [neg_one_mul] using ProbabilityLemmas.LittleOp.const_mul μ (-1) hX

lemma LittleOp.add (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : LittleOp μ X) (hY : LittleOp μ Y) :
    LittleOp μ (fun k ω => X k ω + Y k ω) := by
  unfold LittleOp at hX hY ⊢
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hx := (hX (ε / 2) (half_pos hε)).eventually (Iio_mem_nhds (half_pos hδ))
  have hy := (hY (ε / 2) (half_pos hε)).eventually (Iio_mem_nhds (half_pos hδ))
  filter_upwards [hx, hy] with k hkx hky
  have hsub : {ω | ε ≤ ‖(X k ω + Y k ω) - 0‖} ⊆
      {ω | ε / 2 ≤ ‖X k ω - 0‖} ∪ {ω | ε / 2 ≤ ‖Y k ω - 0‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero] at hω
    by_contra hmem
    rw [Set.mem_union, not_or] at hmem
    simp only [Set.mem_setOf_eq, sub_zero] at hmem
    have hxlt : ‖X k ω‖ < ε / 2 := lt_of_not_ge hmem.1
    have hylt : ‖Y k ω‖ < ε / 2 := lt_of_not_ge hmem.2
    have htri : ‖X k ω + Y k ω‖ ≤ ‖X k ω‖ + ‖Y k ω‖ := norm_add_le _ _
    linarith
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hdist : dist (μ.real {ω | ε ≤ ‖(X k ω + Y k ω) - 0‖}) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  exact hdist

lemma LittleOp.sub (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : LittleOp μ X) (hY : LittleOp μ Y) :
    LittleOp μ (fun k ω => X k ω - Y k ω) := by
  have h := ProbabilityLemmas.LittleOp.add μ hX (ProbabilityLemmas.LittleOp.neg μ hY)
  simpa [sub_eq_add_neg] using h

lemma tendstoProb_add_little (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ}
    {Y : ℕ → Ω → ℝ} (hX : TendstoProb μ X c) (hY : LittleOp μ Y) :
    TendstoProb μ (fun k ω => X k ω + Y k ω) c := by
  unfold TendstoProb at hX ⊢
  have h := ProbabilityLemmas.LittleOp.add μ hX hY
  have hfun : (fun k ω => (X k ω + Y k ω) - c) =
      fun k ω => (X k ω - c) + Y k ω := by
    ext k ω
    ring
  rw [hfun]
  exact h

lemma OpBounded.of_tendstoProb (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ} (hX : TendstoProb μ X c) :
    OpBounded μ X := by
  refine ⟨|c| + 1, by positivity, ?_⟩
  intro ε hε
  have hL : TendstoInMeasure μ (fun k ω => X k ω - c) atTop (fun _ => 0) := hX
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hL
  have hev := (hL 1 (by norm_num)).eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with k hk
  simp only [sub_zero] at hk
  have hsub : {ω | |c| + 1 < |X k ω|} ⊆
      {ω | (1 : ℝ) ≤ ‖X k ω - c‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hreal : |X k ω - c| = ‖X k ω - c‖ := by simp [Real.norm_eq_abs]
    rw [← hreal]
    have hrev : |X k ω| ≤ |X k ω - c| + |c| := by
      have := abs_add_le (X k ω - c) c
      simpa [sub_eq_add_neg, add_comm] using this
    linarith
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans_lt hk

lemma TendstoProb.const_mul (μ : Measure Ω) [IsFiniteMeasure μ] (d : ℝ)
    {X : ℕ → Ω → ℝ} {c : ℝ} (hX : TendstoProb μ X c) :
    TendstoProb μ (fun k ω => d * X k ω) (d * c) := by
  unfold TendstoProb at hX ⊢
  have h := ProbabilityLemmas.LittleOp.const_mul μ d hX
  have hfun : (fun k ω => d * X k ω - d * c) =
      fun k ω => d * (X k ω - c) := by
    ext k ω
    ring
  simpa [hfun] using h

lemma TendstoProb.add (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {c d : ℝ}
    (hX : TendstoProb μ X c) (hY : TendstoProb μ Y d) :
    TendstoProb μ (fun k ω => X k ω + Y k ω) (c + d) := by
  unfold TendstoProb at hX hY ⊢
  have h := ProbabilityLemmas.LittleOp.add μ hX hY
  have hfun : (fun k ω => X k ω + Y k ω - (c + d)) =
      fun k ω => (X k ω - c) + (Y k ω - d) := by
    ext k ω
    ring
  simpa [hfun] using h

lemma TendstoProb.neg (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ} (hX : TendstoProb μ X c) :
    TendstoProb μ (fun k ω => -X k ω) (-c) := by
  simpa using ProbabilityLemmas.TendstoProb.const_mul μ (-1) hX

lemma TendstoProb.sub (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {c d : ℝ}
    (hX : TendstoProb μ X c) (hY : TendstoProb μ Y d) :
    TendstoProb μ (fun k ω => X k ω - Y k ω) (c - d) := by
  have h := ProbabilityLemmas.TendstoProb.add μ hX (ProbabilityLemmas.TendstoProb.neg μ hY)
  simpa [sub_eq_add_neg] using h

lemma OpBounded.of_pathwise (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ω, |X k ω| ≤ C) : OpBounded μ X := by
  refine ⟨C, hC, ?_⟩
  intro ε hε
  filter_upwards with k
  have hset : {ω : Ω | C < |X k ω|} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (h k ω)
  rw [hset]
  simpa using hε

lemma OpBounded.mul_littleOp (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hX : OpBounded μ X) (hY : LittleOp μ Y) :
    LittleOp μ (fun k ω => X k ω * Y k ω) := by
  obtain ⟨C, hC, hCb⟩ := hX
  let M : ℝ := max C 1
  have hMpos : 0 < M := by
    have h1 : (0 : ℝ) < 1 := by norm_num
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  unfold LittleOp at hY ⊢
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hY ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsmall := (hY (ε / M) (div_pos hε hMpos)).eventually
    (Iio_mem_nhds (half_pos hδ))
  have hlarge := hCb (δ / 2) (half_pos hδ)
  filter_upwards [hlarge, hsmall] with k hkl hks
  have hsub : {ω | ε ≤ ‖X k ω * Y k ω - 0‖} ⊆
      {ω | C < |X k ω|} ∪ {ω | ε / M ≤ ‖Y k ω - 0‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero, norm_mul] at hω
    by_contra hmem
    rw [Set.mem_union, not_or] at hmem
    have hx : |X k ω| ≤ C := le_of_not_gt hmem.1
    have hy : ‖Y k ω‖ < ε / M := by
      simp only [sub_zero] at hmem
      exact lt_of_not_ge hmem.2
    have hxM : |X k ω| ≤ M := le_trans hx (le_max_left _ _)
    have hxM' : ‖X k ω‖ ≤ M := by simpa [Real.norm_eq_abs] using hxM
    have hprod : ‖X k ω‖ * ‖Y k ω‖ ≤ M * ‖Y k ω‖ :=
      mul_le_mul_of_nonneg_right hxM' (norm_nonneg _)
    have hMlt : M * ‖Y k ω‖ < M * (ε / M) :=
      mul_lt_mul_of_pos_left hy hMpos
    have hMeq : M * (ε / M) = ε := by field_simp [ne_of_gt hMpos]
    linarith
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hdist : dist (μ.real {ω | ε ≤ ‖X k ω * Y k ω - 0‖}) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  exact hdist

lemma TendstoProb.mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {c d : ℝ}
    (hX : TendstoProb μ X c) (hY : TendstoProb μ Y d) :
    TendstoProb μ (fun k ω => X k ω * Y k ω) (c * d) := by
  have hXb : OpBounded μ X := ProbabilityLemmas.OpBounded.of_tendstoProb μ hX
  have hYdiff : LittleOp μ (fun k ω => Y k ω - d) := hY
  have hprod : LittleOp μ (fun k ω => X k ω * (Y k ω - d)) :=
    ProbabilityLemmas.OpBounded.mul_littleOp μ hXb hYdiff
  have hdx : LittleOp μ (fun k ω => d * (X k ω - c)) :=
    ProbabilityLemmas.LittleOp.const_mul μ d hX
  have hsum := ProbabilityLemmas.LittleOp.add μ hprod hdx
  have hfun : (fun k ω => X k ω * (Y k ω - d) + d * (X k ω - c)) =
      fun k ω => X k ω * Y k ω - c * d := by
    ext k ω
    ring
  unfold TendstoProb
  simpa [hfun] using hsum

lemma LittleOp.congr (μ : Measure Ω) {X Y : ℕ → Ω → ℝ}
    (hX : LittleOp μ X) (hXY : ∀ᶠ k in atTop, X k =ᵐ[μ] Y k) :
    LittleOp μ Y := by
  unfold LittleOp at hX ⊢
  exact TendstoInMeasure.congr' hXY (Filter.Eventually.of_forall (fun _ => rfl)) hX

lemma TendstoProb.congr (μ : Measure Ω) {X Y : ℕ → Ω → ℝ} {c : ℝ}
    (hX : TendstoProb μ X c) (hXY : ∀ᶠ k in atTop, X k =ᵐ[μ] Y k) :
    TendstoProb μ Y c := by
  unfold TendstoProb at hX ⊢
  refine ProbabilityLemmas.LittleOp.congr μ hX ?_
  filter_upwards [hXY] with k hk
  filter_upwards [hk] with ω hω
  simp [hω]

lemma OpBounded.const {μ : Measure Ω} (c : ℝ) :
    OpBounded μ (fun _ _ => c) := by
  refine ⟨|c|, abs_nonneg c, ?_⟩
  intro ε hε
  have hempty : ∀ k : ℕ, μ.real {ω : Ω | |c| < |c|} = 0 := by
    intro k
    have hset : {ω : Ω | |c| < |c|} = ∅ := by
      ext ω
      simp
    rw [hset]
    simp
  filter_upwards with k
  rw [hempty k]
  exact hε

lemma OpBounded.add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hX : OpBounded μ X) (hY : OpBounded μ Y) :
    OpBounded μ (fun k ω => X k ω + Y k ω) := by
  obtain ⟨C, hC, hXb⟩ := hX
  obtain ⟨D, hD, hYb⟩ := hY
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro ε hε
  have hx := hXb (ε / 2) (half_pos hε)
  have hy := hYb (ε / 2) (half_pos hε)
  filter_upwards [hx, hy] with k hkx hky
  have hsub : {ω | C + D < |X k ω + Y k ω|} ⊆
      {ω | C < |X k ω|} ∪ {ω | D < |Y k ω|} := by
    intro ω hω
    by_contra hmem
    rw [Set.mem_union, not_or] at hmem
    simp only [Set.mem_setOf_eq] at hω hmem
    have hxle : |X k ω| ≤ C := le_of_not_gt hmem.1
    have hyle : |Y k ω| ≤ D := le_of_not_gt hmem.2
    have htri : |X k ω + Y k ω| ≤ |X k ω| + |Y k ω| := abs_add_le _ _
    linarith
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_union_le _ _)
  linarith

lemma OpBounded.const_mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) {X : ℕ → Ω → ℝ} (hX : OpBounded μ X) :
    OpBounded μ (fun k ω => c * X k ω) := by
  obtain ⟨C, hC, hXb⟩ := hX
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hzero : ∀ k, μ.real {ω : Ω | |(0 : ℝ)| * C < |(0 : ℝ) * X k ω|} = 0 := by
      intro k
      have hset : {ω : Ω | |(0 : ℝ)| * C < |(0 : ℝ) * X k ω|} = ∅ := by
        ext ω
        norm_num
      rw [hset]
      simp
    filter_upwards with k
    rw [hzero k]
    exact hε
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    filter_upwards [hXb ε hε] with k hk
    have hsub : {ω | |c| * C < |c * X k ω|} ⊆ {ω | C < |X k ω|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, abs_mul] at hω ⊢
      exact (mul_lt_mul_iff_right₀ hcpos).mp hω
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans_lt hk

lemma OpBounded.mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hX : OpBounded μ X) (hY : OpBounded μ Y) :
    OpBounded μ (fun k ω => X k ω * Y k ω) := by
  obtain ⟨C, hC, hXb⟩ := hX
  obtain ⟨D, hD, hYb⟩ := hY
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro ε hε
  have hx := hXb (ε / 2) (half_pos hε)
  have hy := hYb (ε / 2) (half_pos hε)
  filter_upwards [hx, hy] with k hkx hky
  have hsub : {ω | C * D < |X k ω * Y k ω|} ⊆
      {ω | C < |X k ω|} ∪ {ω | D < |Y k ω|} := by
    intro ω hω
    by_contra hmem
    rw [Set.mem_union, not_or] at hmem
    simp only [Set.mem_setOf_eq] at hω hmem
    have hxle : |X k ω| ≤ C := le_of_not_gt hmem.1
    have hyle : |Y k ω| ≤ D := le_of_not_gt hmem.2
    have hprod : |X k ω * Y k ω| = |X k ω| * |Y k ω| := abs_mul _ _
    have hle : |X k ω| * |Y k ω| ≤ C * D :=
      mul_le_mul hxle hyle (abs_nonneg _) hC
    linarith
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_union_le _ _)
  linarith

lemma norm_exp_variance_le (t f : ℝ) (hf : 0 ≤ f) :
    ‖Complex.exp (-((t : ℂ) ^ 2 * (f : ℂ) / 2))‖ ≤ 1 := by
  have hcast : -((t : ℂ) ^ 2 * (f : ℂ) / 2) = ((-(t ^ 2 * f / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp_ofReal]
  have hx : -(t ^ 2 * f / 2) ≤ 0 := by
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  simpa using (Real.exp_le_exp.mpr hx : Real.exp (-(t ^ 2 * f / 2)) ≤ Real.exp 0)

lemma norm_characteristic_factor (t y : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (y : ℂ) =
      Complex.I * ((t * y : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (t * y)

theorem lemma_D6
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {Z : ∀ k, Ω → α k} {h : ∀ k, α k → ℝ}
    {X Y : ℕ → Ω → ℝ} {f : ℕ → Ω → ℝ}
    {σ1sq σ2sq : ℝ} (hσ1 : 0 ≤ σ1sq) (hσ2 : 0 ≤ σ2sq)
    (hZ : ∀ k, Measurable (Z k)) (hh : ∀ k, Measurable (h k))
    (hY : ∀ k, Y k = h k ∘ Z k)
    (hf_meas : ∀ k, Measurable (f k)) (hf_nonneg : ∀ k ω, 0 ≤ f k ω)
    (hcond : CondGaussianZeroSeq μ Z X f)
    (hf : TendstoProb μ f σ1sq)
    (hYdist : TendstoGaussian μ Y σ2sq) :
    TendstoGaussian μ (fun k ω => X k ω + Y k ω) (σ1sq + σ2sq) := by
  intro t
  let A : ℕ → Ω → ℂ := fun k ω =>
    Complex.exp (Complex.I * (t : ℂ) * (Y k ω : ℂ))
  let E : ℕ → Ω → ℂ := fun k ω =>
    Complex.exp (-((t : ℂ) ^ 2 * (f k ω : ℂ) / 2))
  let E0 : ℂ := Complex.exp (-((t : ℂ) ^ 2 * (σ1sq : ℂ) / 2))
  let L : ℂ := Complex.exp (-(σ2sq : ℂ) * (t : ℂ) ^ 2 / 2)
  have hYmeas : ∀ k, Measurable (Y k) := by
    intro k
    rw [hY k]
    exact (hh k).comp (hZ k)
  have hφA : Continuous (fun y : ℝ =>
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) := by fun_prop
  have hφE : Continuous (fun x : ℝ =>
      Complex.exp (-((t : ℂ) ^ 2 * (x : ℂ) / 2))) := by fun_prop
  have hAmeas : ∀ k, Measurable (A k) := by
    intro k
    exact hφA.measurable.comp (hYmeas k)
  have hEmeas : ∀ k, Measurable (E k) := by
    intro k
    exact hφE.measurable.comp (hf_meas k)
  have hAnorm : ∀ k ω, ‖A k ω‖ = 1 := by
    intro k ω
    dsimp [A]
    exact norm_characteristic_factor t (Y k ω)
  have hEnorm : ∀ k ω, ‖E k ω‖ ≤ 1 := by
    intro k ω
    dsimp [E]
    exact norm_exp_variance_le t (f k ω) (hf_nonneg k ω)
  have hE0norm : ‖E0‖ ≤ 1 := by
    dsimp [E0]
    exact norm_exp_variance_le t σ1sq hσ1
  have hf_tm : TendstoInMeasure μ f atTop (fun _ => σ1sq) := by
    unfold TendstoProb LittleOp at hf
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hf ⊢
    intro ε hε
    simpa [sub_zero] using hf ε hε
  have hf_meas_ae : ∀ k, AEStronglyMeasurable (f k) μ :=
    fun k => (hf_meas k).aestronglyMeasurable
  have hEconv : TendstoInMeasure μ E atTop (fun _ => E0) := by
    have h := ProbabilityLemmas.tendstoInMeasure_comp_continuous μ
      hf_meas_ae hφE hf_tm
    simpa [E, E0] using h
  have hEdiff : TendstoInMeasure μ (fun k ω => E k ω - E0) atTop (fun _ => 0) := by
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hEconv ⊢
    intro ε hε
    simpa [sub_zero] using hEconv ε hε
  let G : ℕ → Ω → ℂ := fun k ω => A k ω * E k ω - E0 * A k ω
  have hGmeas : ∀ k, AEStronglyMeasurable (G k) μ := by
    intro k
    exact ((hAmeas k).mul (hEmeas k)).sub (measurable_const.mul (hAmeas k)) |>.aestronglyMeasurable
  have hGconv : TendstoInMeasure μ G atTop (fun _ => 0) := by
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hEdiff ⊢
    intro ε hε
    have hset : ∀ k, {ω | ε ≤ ‖G k ω - 0‖} =
        {ω | ε ≤ ‖E k ω - E0 - 0‖} := by
      intro k
      ext ω
      simp only [G, Set.mem_setOf_eq, sub_zero]
      have hnorm : ‖A k ω * E k ω - E0 * A k ω‖ = ‖E k ω - E0‖ := by
        rw [show A k ω * E k ω - E0 * A k ω = A k ω * (E k ω - E0) by ring]
        rw [norm_mul, hAnorm, one_mul]
      rw [hnorm]
    simp_rw [hset]
    exact hEdiff ε hε
  have hGbound : ∀ k, ∀ᵐ ω ∂μ, ‖G k ω‖ ≤ 2 := by
    intro k
    refine Filter.Eventually.of_forall ?_
    intro ω
    have h1 : ‖A k ω * E k ω‖ ≤ 1 := by
      rw [norm_mul, hAnorm, one_mul]
      exact hEnorm k ω
    have h2 : ‖E0 * A k ω‖ ≤ 1 := by
      rw [norm_mul, hAnorm, mul_one]
      exact hE0norm
    calc
      ‖G k ω‖ = ‖A k ω * E k ω - E0 * A k ω‖ := rfl
      _ ≤ ‖A k ω * E k ω‖ + ‖E0 * A k ω‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hGint := ProbabilityLemmas.integral_tendsto_zero_of_bounded μ hGmeas hGbound hGconv
  have hAE_int : ∀ k, Integrable (fun ω => A k ω * E k ω) μ := by
    intro k
    refine Integrable.of_bound ((hAmeas k).mul (hEmeas k)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [norm_mul, hAnorm, one_mul]
    exact hEnorm k ω
  have hE0A_int : ∀ k, Integrable (fun ω => E0 * A k ω) μ := by
    intro k
    refine Integrable.of_bound (measurable_const.mul (hAmeas k)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [norm_mul, hAnorm, mul_one]
    exact hE0norm
  have hsplit : ∀ k, (∫ ω, G k ω ∂μ) =
      (∫ ω, A k ω * E k ω ∂μ) - E0 * (∫ ω, A k ω ∂μ) := by
    intro k
    have hsub := integral_sub (hAE_int k) (hE0A_int k)
    calc
      (∫ ω, G k ω ∂μ) = ∫ ω, (A k ω * E k ω - E0 * A k ω) ∂μ := rfl
      _ = (∫ ω, A k ω * E k ω ∂μ) - (∫ ω, E0 * A k ω ∂μ) := hsub
      _ = (∫ ω, A k ω * E k ω ∂μ) - E0 * (∫ ω, A k ω ∂μ) := by
            rw [integral_const_mul]
  have hAint : Tendsto (fun k => ∫ ω, A k ω ∂μ) atTop (𝓝 L) := by
    simpa [A, L] using hYdist t
  have hsum := hGint.add (hAint.const_mul E0)
  have hAEint : Tendsto (fun k => ∫ ω, A k ω * E k ω ∂μ) atTop (𝓝 (E0 * L)) := by
    have hfun : (fun k => (∫ ω, G k ω ∂μ) + E0 * (∫ ω, A k ω ∂μ)) =
        fun k => ∫ ω, A k ω * E k ω ∂μ := by
      ext k
      rw [hsplit k]
      ring
    rw [hfun] at hsum
    simpa [zero_add] using hsum
  have hcond_int : ∀ k, (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((X k ω + Y k ω : ℝ) : ℂ)) ∂μ) = ∫ ω, A k ω * E k ω ∂μ := by
    intro k
    let Gz : α k → ℂ := fun z => Complex.exp (Complex.I * (t : ℂ) * (h k z : ℂ))
    have hGzmeas : Measurable Gz := by
      exact hφA.measurable.comp (hh k)
    have hGzbound : ∀ z, ‖Gz z‖ ≤ 1 := by
      intro z
      dsimp [Gz]
      rw [norm_characteristic_factor]
    have hc := hcond k t Gz hGzmeas hGzbound
    have hleft : (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
          ((X k ω + Y k ω : ℝ) : ℂ)) ∂μ) =
        ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ)) * Gz (Z k ω) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro ω
      dsimp [Gz]
      rw [hY k, Function.comp_apply]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hleft, hc]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ω
    dsimp [A, E, Gz]
    rw [hY k]
    simp only [Function.comp_apply]
    ring
  have hlim_eq : E0 * L = Complex.exp (-((σ1sq + σ2sq : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    dsimp [E0, L]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hAEint' : Tendsto (fun k => ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((X k ω + Y k ω : ℝ) : ℂ)) ∂μ) atTop
      (𝓝 (Complex.exp (-((σ1sq + σ2sq : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    rw [← hlim_eq]
    have hfun : (fun k => ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
          ((X k ω + Y k ω : ℝ) : ℂ)) ∂μ) =
        fun k => ∫ ω, A k ω * E k ω ∂μ := by
      ext k
      exact hcond_int k
    rw [hfun]
    exact hAEint
  exact hAEint'

end ProbabilityLemmas

namespace SpectralTools

open Basic

noncomputable def conjMat {p : ℕ} (Q A : Mat p p) : Mat p p := transp Q * A * Q

lemma measurable_conjMat {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (Q : Mat p p) {A : Ω → Mat p p} (hA : Measurable A) :
    Measurable (fun ω => conjMat Q (A ω)) := by
  have hQt : Measurable (fun _ : Ω => transp Q) := measurable_const
  have hQ : Measurable (fun _ : Ω => Q) := measurable_const
  exact MeasurableAux.measurable_mul
    (MeasurableAux.measurable_mul hQt hA) hQ

lemma quad_conjMat {p : ℕ} (Q A : Mat p p) (w : Vec p) :
    dot w (mv (conjMat Q A) w) =
      dot (mv Q w) (mv A (mv Q w)) := by
  dsimp [conjMat, mv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h := dot_mv w (transp Q) (A *ᵥ (Q *ᵥ w))
  simpa [transp, mv] using h

lemma matTrace_add {p : ℕ} (A B : Mat p p) :
    matTrace (A + B) = matTrace A + matTrace B := by
  simp [matTrace, Finset.sum_add_distrib]

lemma matTrace_sub {p : ℕ} (A B : Mat p p) :
    matTrace (A - B) = matTrace A - matTrace B := by
  simp [matTrace, Finset.sum_sub_distrib]

lemma matTrace_smul {p : ℕ} (c : ℝ) (A : Mat p p) :
    matTrace (c • A) = c * matTrace A := by
  simp [matTrace, Finset.mul_sum]

lemma matTrace_one (p : ℕ) : matTrace (1 : Mat p p) = (p : ℝ) := by
  simp [matTrace]

lemma matTrace_conjMat {p : ℕ} {Q : Mat p p} (hQ : transp Q * Q = 1)
    (A : Mat p p) :
    matTrace (conjMat Q A) = matTrace A := by
  have hQr : Q * transp Q = 1 := WishartTools.orth_mul_left hQ
  change Matrix.trace (transp Q * A * Q) = Matrix.trace A
  calc
    Matrix.trace (transp Q * A * Q)
        = Matrix.trace ((transp Q * A) * Q) := rfl
    _ = Matrix.trace (Q * (transp Q * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Q * transp Q) * A) := by
          congr 1
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace A := by rw [hQr]; simp

lemma conjMat_orth_mul_one {p : ℕ} {Q : Mat p p} (hQ : transp Q * Q = 1)
    (c : ℝ) (A : Mat p p) :
    conjMat Q (A - c • (1 : Mat p p)) = conjMat Q A - c • (1 : Mat p p) := by
  dsimp [conjMat]
  have hmul : transp Q * (c • (1 : Mat p p)) * Q = c • (1 : Mat p p) := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_one, hQ]
  rw [Matrix.mul_sub, Matrix.sub_mul, hmul]

lemma matTrace_conj_sub {p : ℕ} {Q : Mat p p} (hQ : transp Q * Q = 1)
    (c : ℝ) (A : Mat p p) :
    matTrace (conjMat Q A - c • (1 : Mat p p)) =
      matTrace A - c * (p : ℝ) := by
  rw [matTrace_sub, matTrace_conjMat hQ, matTrace_smul, matTrace_one]

noncomputable def vecOuter {p : ℕ} (v : Vec p) : Mat p p := Matrix.vecMulVec v v

@[simp] lemma transp_vecOuter {p : ℕ} (v : Vec p) :
    transp (vecOuter v) = vecOuter v := by
  ext i j
  simp [vecOuter, transp, Matrix.vecMulVec, mul_comm]

lemma vecOuter_mulVec {p : ℕ} (v w : Vec p) :
    mv (vecOuter v) w = (dot v w) • v := by
  ext i
  simp only [vecOuter, mv, Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, dot, dotProduct, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma vecOuter_mul_self {p : ℕ} (v : Vec p) :
    vecOuter v * vecOuter v = (dot v v) • vecOuter v := by
  ext i j
  simp only [vecOuter, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, dot, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

noncomputable def houseMat {p : ℕ} (v : Vec p) : Mat p p :=
  (1 : Mat p p) - (2 / dot v v) • vecOuter v

lemma transp_houseMat {p : ℕ} (v : Vec p) :
    transp (houseMat v) = houseMat v := by
  simp [houseMat, transp, Matrix.transpose_sub, Matrix.transpose_smul, transp_vecOuter]

lemma houseMat_mul_self {p : ℕ} (v : Vec p) (hv : dot v v ≠ 0) :
    transp (houseMat v) * houseMat v = 1 := by
  rw [transp_houseMat]
  set c : ℝ := 2 / dot v v
  set V : Mat p p := vecOuter v
  have hV : V * V = dot v v • V := by
    simpa [V] using vecOuter_mul_self v
  change ((1 : Mat p p) - c • V) * ((1 : Mat p p) - c • V) = 1
  have hquad : (c • V) * (c • V) = (2 * c) • V := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul]
    congr 1
    dsimp [c]
    field_simp [hv]
  have hsum : c • V + c • V = (2 * c) • V := by
    rw [show 2 * c = c + c by ring, add_smul]
  calc
    ((1 : Mat p p) - c • V) * ((1 : Mat p p) - c • V)
        = (1 : Mat p p) * (1 - c • V) - (c • V) * (1 - c • V) := by
            rw [Matrix.sub_mul]
    _ = (1 * 1 - 1 * (c • V)) - ((c • V) * 1 - (c • V) * (c • V)) := by
            rw [Matrix.mul_sub, Matrix.mul_sub]
    _ = 1 - c • V - (c • V - (c • V) * (c • V)) := by
            simp [Matrix.one_mul, Matrix.mul_one]
    _ = 1 - c • V - c • V + (c • V) * (c • V) := by abel
    _ = 1 - c • V - c • V + (2 * c) • V := by rw [hquad]
    _ = 1 := by
          rw [← hsum]
          abel

lemma houseMat_mulVec {p : ℕ} (v w : Vec p) :
    mv (houseMat v) w = w - (2 / dot v v) • ((dot v w) • v) := by
  change (((1 : Mat p p) - (2 / dot v v) • vecOuter v) *ᵥ w) =
    w - (2 / dot v v) • ((dot v w) • v)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change w - (2 / dot v v) • (vecOuter v *ᵥ w) = _
  rw [show vecOuter v *ᵥ w = (dot v w) • v from vecOuter_mulVec v w]

lemma houseMat_maps_to_e0 {p : ℕ} (hp : 0 < p) (w : Vec p)
    (hv : w - Real.sqrt (dot w w) • evec (⟨0, hp⟩ : Fin p) ≠ 0) :
    let z : Fin p := ⟨0, hp⟩
    let s := Real.sqrt (dot w w)
    let v := w - s • evec z
    mv (houseMat v) w = s • evec z := by
  intro z s v
  let e : Vec p := evec z
  have hs2 : s ^ 2 = dot w w := Real.sq_sqrt (nrm2_nonneg w)
  have hvv_ne : dot v v ≠ 0 := by
    intro h0
    exact hv ((nrm2_eq_zero_iff v).mp (by simpa [nrm2] using h0))
  have hd_eq : dot v v = 2 * dot v w := by
    have hee : dot (evec z) (evec z) = 1 := by simp [evec]
    have hew : dot (evec z) w = w z := evec_dot z w
    have hwe : dot w (evec z) = w z := dot_evec w z
    dsimp [v, e]
    rw [dot_sub_left, dot_sub_left, dot_sub_right, dot_sub_right,
      dot_smul_left, dot_smul_left, dot_smul_right, dot_smul_right,
      hee, hew, hwe, ← hs2]
    ring
  have hvw : dot v w = dot v v / 2 := by linarith
  rw [houseMat_mulVec]
  have hcoef : (2 / dot v v) * (dot v w) = 1 := by
    rw [hvw]
    field_simp [hvv_ne]
  rw [smul_smul, hcoef, one_smul]
  change w - v = s • evec z
  dsimp [v]
  abel

lemma conjInvariant_conj_sub {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} {A : Ω → Mat p p}
    (hA : Measurable A)
    (hConj : ∀ Q, transp Q * Q = 1 →
      (μ.map A).map (fun X => conjMat Q X) = μ.map A)
    (Q : Mat p p) (hQ : transp Q * Q = 1) :
    (μ.map (fun ω => A ω - (matTrace (A ω) / (p : ℝ)) • (1 : Mat p p))).map
        (fun X => conjMat Q X) =
      μ.map (fun ω => A ω - (matTrace (A ω) / (p : ℝ)) • (1 : Mat p p)) := by
  let G : Mat p p → Mat p p := fun X => X - (matTrace X / (p : ℝ)) • (1 : Mat p p)
  change (μ.map (fun ω => G (A ω))).map (fun X => conjMat Q X) =
    μ.map (fun ω => G (A ω))
  have hG : Measurable G := by
    have hm : Measurable (fun X : Mat p p => matTrace X) := by
      simp only [matTrace]
      exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i |>.comp (measurable_pi_apply i))
    exact MeasurableAux.measurable_sub measurable_id
      (MeasurableAux.measurable_smul (hm.div_const _) measurable_const)
  have hconj_meas : Measurable (fun X : Mat p p => conjMat Q X) :=
    measurable_conjMat Q measurable_id
  have hGconj : ∀ X : Mat p p, G (conjMat Q X) = conjMat Q (G X) := by
    intro X
    dsimp [G]
    rw [conjMat_orth_mul_one hQ, matTrace_conjMat hQ]
  have hA' : Measurable (fun ω => G (A ω)) := hG.comp hA
  have hAconj : Measurable (fun ω => conjMat Q (A ω)) :=
    measurable_conjMat Q hA
  have h_left : (μ.map (fun ω => G (A ω))).map (fun X => conjMat Q X) =
      μ.map (fun ω => conjMat Q (G (A ω))) := by
    simpa [Function.comp_def] using Measure.map_map hconj_meas hA'
  have h_swap : (fun ω => conjMat Q (G (A ω))) =
      fun ω => G (conjMat Q (A ω)) := by
    funext ω
    exact (hGconj (A ω)).symm
  have h_right : μ.map (fun ω => G (conjMat Q (A ω))) =
      (μ.map (fun ω => conjMat Q (A ω))).map G := by
    simpa [Function.comp_def] using (Measure.map_map hG hAconj).symm
  have h_conjlaw : μ.map (fun ω => conjMat Q (A ω)) =
      (μ.map A).map (fun X => conjMat Q X) := by
    simpa [Function.comp_def] using (Measure.map_map hconj_meas hA).symm
  have h_final : (μ.map A).map G = μ.map (fun ω => G (A ω)) := by
    simpa [Function.comp_def] using Measure.map_map hG hA
  calc
    (μ.map (fun ω => G (A ω))).map (fun X => conjMat Q X)
        = μ.map (fun ω => conjMat Q (G (A ω))) := h_left
    _ = μ.map (fun ω => G (conjMat Q (A ω))) := by rw [h_swap]
    _ = (μ.map (fun ω => conjMat Q (A ω))).map G := h_right
    _ = ((μ.map A).map (fun X => conjMat Q X)).map G := by rw [h_conjlaw]
    _ = (μ.map A).map G := by rw [hConj Q hQ]
    _ = μ.map (fun ω => G (A ω)) := h_final

lemma integral_quad_conj_invariant {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat p p}
    (hA : Measurable A)
    (hConj : ∀ Q, transp Q * Q = 1 →
      (μ.map A).map (fun X => conjMat Q X) = μ.map A)
    (Q : Mat p p) (hQ : transp Q * Q = 1) (w : Vec p) :
    (∫ ω, dot w (mv (A ω) w) ∂μ) =
      ∫ ω, dot (mv Q w) (mv (A ω) (mv Q w)) ∂μ := by
  let F : Mat p p → ℝ := fun X => dot w (mv X w)
  have hF : Measurable F := by
    have hmv : Measurable (fun X : Mat p p => mv X w) :=
      MeasurableAux.measurable_mv measurable_id measurable_const
    exact MeasurableAux.measurable_dot measurable_const hmv
  have hconj_meas : Measurable (fun X : Mat p p => conjMat Q X) :=
    measurable_conjMat Q measurable_id
  have hmapint := integral_map
    (μ := μ.map A) (φ := fun X => conjMat Q X) (f := F)
    hconj_meas.aemeasurable hF.aestronglyMeasurable
  rw [hConj Q hQ] at hmapint
  have hleft := integral_map
    (μ := μ) (φ := A) (f := F) hA.aemeasurable hF.aestronglyMeasurable
  have hFconj : Measurable (fun X : Mat p p => F (conjMat Q X)) :=
    hF.comp hconj_meas
  have hright := integral_map
    (μ := μ) (φ := A) (f := fun X => F (conjMat Q X))
    hA.aemeasurable hFconj.aestronglyMeasurable
  calc
    (∫ ω, dot w (mv (A ω) w) ∂μ)
        = ∫ X, F X ∂(μ.map A) := hleft.symm
    _ = ∫ X, F (conjMat Q X) ∂(μ.map A) := hmapint
    _ = ∫ ω, F (conjMat Q (A ω)) ∂μ := hright
    _ = ∫ ω, dot (mv Q w) (mv (A ω) (mv Q w)) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro ω
          exact quad_conjMat Q (A ω) w

lemma integral_sq_quad_conj_invariant {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat p p}
    (hA : Measurable A)
    (hConj : ∀ Q, transp Q * Q = 1 →
      (μ.map A).map (fun X => conjMat Q X) = μ.map A)
    (Q : Mat p p) (hQ : transp Q * Q = 1) (w : Vec p) :
    (∫ ω, (dot w (mv (A ω) w)) ^ 2 ∂μ) =
      ∫ ω, (dot (mv Q w) (mv (A ω) (mv Q w))) ^ 2 ∂μ := by
  let F : Mat p p → ℝ := fun X => (dot w (mv X w)) ^ 2
  have hq : Measurable (fun X : Mat p p => dot w (mv X w)) := by
    have hmv : Measurable (fun X : Mat p p => mv X w) :=
      MeasurableAux.measurable_mv measurable_id measurable_const
    exact MeasurableAux.measurable_dot measurable_const hmv
  have hF : Measurable F := by simpa [F] using hq.pow_const 2
  have hconj_meas : Measurable (fun X : Mat p p => conjMat Q X) :=
    measurable_conjMat Q measurable_id
  have hmapint := integral_map
    (μ := μ.map A) (φ := fun X => conjMat Q X) (f := F)
    hconj_meas.aemeasurable hF.aestronglyMeasurable
  rw [hConj Q hQ] at hmapint
  have hleft := integral_map
    (μ := μ) (φ := A) (f := F) hA.aemeasurable hF.aestronglyMeasurable
  have hFconj : Measurable (fun X : Mat p p => F (conjMat Q X)) :=
    hF.comp hconj_meas
  have hright := integral_map
    (μ := μ) (φ := A) (f := fun X => F (conjMat Q X))
    hA.aemeasurable hFconj.aestronglyMeasurable
  calc
    (∫ ω, (dot w (mv (A ω) w)) ^ 2 ∂μ)
        = ∫ X, F X ∂(μ.map A) := hleft.symm
    _ = ∫ X, F (conjMat Q X) ∂(μ.map A) := hmapint
    _ = ∫ ω, F (conjMat Q (A ω)) ∂μ := hright
    _ = ∫ ω, (dot (mv Q w) (mv (A ω) (mv Q w))) ^ 2 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro ω
          simp [F, quad_conjMat]

lemma quad_scalar_hom {p : ℕ} {A : Mat p p} (a : ℝ) (w : Vec p) :
    dot (a • w) (mv A (a • w)) = a ^ 2 * dot w (mv A w) := by
  rw [show a • w = a • w from rfl]
  simp only [Matrix.mulVec_smul, dot_smul_left, dot_smul_right]
  ring

lemma quad_sq_scalar_hom {p : ℕ} {A : Mat p p} (a : ℝ) (w : Vec p) :
    (dot (a • w) (mv A (a • w))) ^ 2 = a ^ 4 * (dot w (mv A w)) ^ 2 := by
  rw [quad_scalar_hom]
  ring

lemma swap_orth {p : ℕ} (i j : Fin p) :
    transp (Matrix.swap ℝ i j) * Matrix.swap ℝ i j = 1 := by
  simp [transp, Matrix.transpose_swap, Matrix.swap_mul_self]

lemma mv_swap_evec {p : ℕ} (i j : Fin p) :
    mv (Matrix.swap ℝ i j) (evec i) = evec j := by
  ext k
  rw [mv, Matrix.swap_mulVec]
  change evec i (Equiv.swap i j k) = evec j k
  by_cases hk : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    simp [evec]
  · by_cases hki : k = i
    · subst k
      have hij : i ≠ j := by
        intro h
        subst j
        exact hk rfl
      rw [Equiv.swap_apply_left]
      simp [evec, hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hk]
      simp [evec, hk, hki]

lemma invariant_quad_eq_e0 {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 0 < p)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat p p}
    (hA : Measurable A)
    (hConj : ∀ Q, transp Q * Q = 1 →
      (μ.map A).map (fun X => conjMat Q X) = μ.map A) (w : Vec p) :
    let z : Fin p := ⟨0, hp⟩
    (∫ ω, dot w (mv (A ω) w) ∂μ) =
      (dot w w) * ∫ ω, dot (evec z) (mv (A ω) (evec z)) ∂μ := by
  intro z
  let g : Vec p → ℝ := fun x => ∫ ω, dot x (mv (A ω) x) ∂μ
  have hgorth : ∀ Q : Mat p p, transp Q * Q = 1 → ∀ x,
      g x = g (mv Q x) := by
    intro Q hQ x
    exact integral_quad_conj_invariant hA hConj Q hQ x
  have hghom : ∀ a x, g (a • x) = a ^ 2 * g x := by
    intro a x
    dsimp [g]
    rw [show (∫ ω, dot (a • x) (mv (A ω) (a • x)) ∂μ) =
        ∫ ω, a ^ 2 * dot x (mv (A ω) x) ∂μ by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro ω
      exact quad_scalar_hom a x]
    exact integral_const_mul _ _
  have hgzero : g 0 = 0 := by
    have h0 := hghom 0 0
    norm_num at h0
    exact h0
  let s := Real.sqrt (dot w w)
  let v := w - s • evec z
  have hw : g w = (dot w w) * g (evec z) := by
    by_cases hv0 : v = 0
    · have hweq : w = s • evec z := by
        dsimp [v] at hv0
        exact sub_eq_zero.mp hv0
      have hs2 : s ^ 2 = dot w w := Real.sq_sqrt (nrm2_nonneg w)
      calc
        g w = g (s • evec z) := by rw [hweq]
        _ = s ^ 2 * g (evec z) := hghom s (evec z)
        _ = dot w w * g (evec z) := by rw [hs2]
    · let H := houseMat v
      have hHorth : transp H * H = 1 := by
        dsimp [H]
        apply houseMat_mul_self
        intro hzero
        exact hv0 ((nrm2_eq_zero_iff v).mp (by simpa [nrm2] using hzero))
      have hHw := houseMat_maps_to_e0 hp w hv0
      have hHw' : mv (houseMat v) w = s • evec z := by
        simpa [z, s, v] using hHw
      rw [hgorth H hHorth w, hHw', hghom]
      have hs2 : s ^ 2 = dot w w := Real.sq_sqrt (nrm2_nonneg w)
      rw [hs2]
  exact hw

lemma invariant_quad_sq_eq_e0 {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 0 < p)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat p p}
    (hA : Measurable A)
    (hConj : ∀ Q, transp Q * Q = 1 →
      (μ.map A).map (fun X => conjMat Q X) = μ.map A) (w : Vec p) :
    let z : Fin p := ⟨0, hp⟩
    (∫ ω, (dot w (mv (A ω) w)) ^ 2 ∂μ) =
      (dot w w) ^ 2 * ∫ ω, (dot (evec z) (mv (A ω) (evec z))) ^ 2 ∂μ := by
  intro z
  let f : Vec p → ℝ := fun x => ∫ ω, (dot x (mv (A ω) x)) ^ 2 ∂μ
  have hforth : ∀ Q : Mat p p, transp Q * Q = 1 → ∀ x,
      f x = f (mv Q x) := by
    intro Q hQ x
    exact integral_sq_quad_conj_invariant hA hConj Q hQ x
  have hfhom : ∀ a x, f (a • x) = a ^ 4 * f x := by
    intro a x
    dsimp [f]
    rw [show (∫ ω, (dot (a • x) (mv (A ω) (a • x))) ^ 2 ∂μ) =
        ∫ ω, a ^ 4 * (dot x (mv (A ω) x)) ^ 2 ∂μ by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro ω
      exact quad_sq_scalar_hom a x]
    exact integral_const_mul _ _
  have hfzero : f 0 = 0 := by
    have h0 := hfhom 0 0
    norm_num at h0
    exact h0
  let s := Real.sqrt (dot w w)
  let v := w - s • evec z
  have hw : f w = (dot w w) ^ 2 * f (evec z) := by
    by_cases hv0 : v = 0
    · have hweq : w = s • evec z := by
        dsimp [v] at hv0
        exact sub_eq_zero.mp hv0
      have hs2 : s ^ 2 = dot w w := Real.sq_sqrt (nrm2_nonneg w)
      have hs4 : s ^ 4 = (dot w w) ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (dot w w) ^ 2 := by rw [hs2]
      calc
        f w = f (s • evec z) := by rw [hweq]
        _ = s ^ 4 * f (evec z) := hfhom s (evec z)
        _ = (dot w w) ^ 2 * f (evec z) := by rw [hs4]
    · let H := houseMat v
      have hHorth : transp H * H = 1 := by
        dsimp [H]
        apply houseMat_mul_self
        intro hzero
        exact hv0 ((nrm2_eq_zero_iff v).mp (by simpa [nrm2] using hzero))
      have hHw := houseMat_maps_to_e0 hp w hv0
      have hHw' : mv (houseMat v) w = s • evec z := by
        simpa [z, s, v] using hHw
      rw [hforth H hHorth w, hHw', hfhom]
      have hs2 : s ^ 2 = dot w w := Real.sq_sqrt (nrm2_nonneg w)
      have hs4 : s ^ 4 = (dot w w) ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (dot w w) ^ 2 := by rw [hs2]
      rw [hs4]
  exact hw

end SpectralTools

/-! ## The four paper assumptions -/

structure PaperAssumptions (M : Model Ω) : Prop where
  data_law : ∀ k, M.μ.map (M.data k) = (M.BLaw k).prod ((M.ELaw k).prod (M.DLaw k))
  row_mean : ∀ k j, (∫ x, x j ∂(M.rowLaw k : Measure (BRow (M.P.d k)))) = 0
  row_cov : ∀ k j l,
    (∫ x, x j * x l ∂(M.rowLaw k : Measure (BRow (M.P.d k)))) = M.SigmaB k j l
  sigma_pos : 0 < M.sigmaMin
  sigma_le : M.sigmaMin ≤ M.sigmaMax
  spectral : ∀ k, M.spectralBound k
  e1_identity :
    TendstoInMeasure M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1Inv k ω - M.e1SigmaInv k / (1 - M.c2lim))
      atTop (fun _ => (0 : ℝ))
  e1_limit : Tendsto (fun k => M.e1SigmaInv k) atTop (𝓝 M.tau)
  tau_pos : 0 < M.tau
  rank_a : Tendsto M.rankBaProb atTop (𝓝 1)
  rank_b : Tendsto M.rankBbProb atTop (𝓝 1)
  signal_b : Tendsto (fun k => nrm2 (M.P.βA k)) atTop (𝓝 M.bA)
  signal_t : Tendsto (fun k => nrm2 (M.P.θM k)) atTop (𝓝 M.tM)
  signal_g : Tendsto (fun k => dot (M.P.βA k) (M.P.θM k)) atTop (𝓝 M.g)
  bA_pos : 0 < M.bA
  tM_pos : 0 < M.tM
  c1_pos : 0 < M.c1lim
  c2_pos : 0 < M.c2lim
  c2_lt_one : M.c2lim < 1
  alpha_eq : M.alpha = (1 - M.c2lim)⁻¹
  c1_limit : Tendsto (fun k => c1n M.P k) atTop (𝓝 M.c1lim)
  c2_limit : Tendsto (fun k => c2n M.P k) atTop (𝓝 M.c2lim)
  kappa_pos : 0 < M.aK
  kappa_order : M.aK ≤ M.bK
  kappa_mem : M.aK ≤ M.P.κ1 ∧ M.P.κ1 ≤ M.bK
  nd_lt_n : ∀ᶠ k in atTop, M.P.d k + 1 < M.P.n k
  n_pos : ∀ᶠ k in atTop, 0 < M.P.n k
  n_tendsto : Tendsto M.P.n atTop atTop

namespace DimensionLimits

lemma eventually_rn_pos (M : Model Ω) (hM : PaperAssumptions M) :
    ∀ᶠ k in atTop, 0 < rn M.P k := by
  filter_upwards [hM.nd_lt_n] with k hk
  unfold rn
  omega

lemma cast_rn_eq {n d : ℕ} (h : d + 1 ≤ n) :
    ((n - d - 1 : ℕ) : ℝ) = (n : ℝ) - ((d + 1 : ℕ) : ℝ) := by
  have hsub : n - d - 1 = n - (d + 1) := by omega
  rw [hsub, Nat.cast_sub h]

lemma rn_div_n_eq (M : Model Ω) (k : ℕ)
    (hnd : M.P.d k + 1 ≤ M.P.n k) (hn : 0 < M.P.n k) :
    (rn M.P k : ℝ) / (M.P.n k : ℝ) = 1 - c2n M.P k := by
  have hn_ne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  change (((M.P.n k - M.P.d k - 1 : ℕ) : ℝ)) / (M.P.n k : ℝ) = 1 - c2n M.P k
  rw [cast_rn_eq hnd]
  unfold c2n
  field_simp [hn_ne]

lemma tendsto_rn_div_n (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => (rn M.P k : ℝ) / (M.P.n k : ℝ)) atTop
      (𝓝 (1 - M.c2lim)) := by
  have hlim : Tendsto (fun k => (1 : ℝ) - c2n M.P k) atTop
      (𝓝 (1 - M.c2lim)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hM.c2_limit
  refine hlim.congr' ?_
  filter_upwards [hM.nd_lt_n, hM.n_pos] with k hnd hn
  exact (rn_div_n_eq M k (le_of_lt hnd) hn).symm

lemma tendsto_rn_atTop (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => rn M.P k) atTop atTop := by
  have hnR : Tendsto (fun k => (M.P.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM.n_tendsto
  have hpos : 0 < 1 - M.c2lim := sub_pos.mpr hM.c2_lt_one
  have hmul : Tendsto (fun k => (M.P.n k : ℝ) *
      ((rn M.P k : ℝ) / (M.P.n k : ℝ))) atTop atTop :=
    hnR.atTop_mul_pos hpos (tendsto_rn_div_n M hM)
  have heq : ∀ᶠ k in atTop, (rn M.P k : ℝ) =
      (M.P.n k : ℝ) * ((rn M.P k : ℝ) / (M.P.n k : ℝ)) := by
    filter_upwards [hM.nd_lt_n, hM.n_pos] with k hnd hn
    have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    field_simp [hnne]
  have hrReal : Tendsto (fun k => (rn M.P k : ℝ)) atTop atTop :=
    hmul.congr' (heq.mono fun _ h => h.symm)
  exact tendsto_natCast_atTop_iff.mp hrReal

lemma tendsto_p_atTop (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto M.P.p atTop atTop := by
  have hrR : Tendsto (fun k => (rn M.P k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_rn_atTop M hM)
  have hmul : Tendsto (fun k => (rn M.P k : ℝ) * c1n M.P k) atTop atTop :=
    hrR.atTop_mul_pos hM.c1_pos hM.c1_limit
  have heq : ∀ᶠ k in atTop, (M.P.p k : ℝ) =
      (rn M.P k : ℝ) * c1n M.P k := by
    filter_upwards [eventually_rn_pos M hM] with k hr
    have hrne : (rn M.P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
    unfold c1n
    field_simp [hrne]
  have hpReal : Tendsto (fun k => (M.P.p k : ℝ)) atTop atTop :=
    hmul.congr' (heq.mono fun _ h => h.symm)
  exact tendsto_natCast_atTop_iff.mp hpReal

lemma eventually_p_pos (M : Model Ω) (hM : PaperAssumptions M) :
    ∀ᶠ k in atTop, 0 < M.P.p k :=
  (tendsto_p_atTop M hM).eventually (eventually_gt_atTop 0)

lemma eventually_c1n_pos (M : Model Ω) (hM : PaperAssumptions M) :
    ∀ᶠ k in atTop, 0 < c1n M.P k :=
  hM.c1_limit.eventually (Ioi_mem_nhds hM.c1_pos)

lemma tendsto_alphaN (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto M.alphaN atTop (𝓝 M.alpha) := by
  have hinv : Tendsto (fun k => (1 - c2n M.P k)⁻¹) atTop
      (𝓝 ((1 - M.c2lim)⁻¹)) := by
    exact (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hM.c2_limit).inv₀
      (ne_of_gt (sub_pos.mpr hM.c2_lt_one))
  have heq : ∀ᶠ k in atTop, M.alphaN k = (1 - c2n M.P k)⁻¹ := by
    filter_upwards [hM.nd_lt_n, hM.n_pos] with k hnd hn
    have hr := rn_div_n_eq M k (le_of_lt hnd) hn
    unfold Model.alphaN
    rw [← hr, inv_div]
  rw [hM.alpha_eq]
  exact hinv.congr' (heq.mono fun _ h => h.symm)

lemma one_sub_kappa_f1_pos {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    0 < 1 - κ * f1 κ c := by
  have hspec := FiniteCenterInternal.f1_spec hκ hc
  have hf0 : 0 < f1 κ c := hspec.1
  have hden : 0 < 1 + c * f1 κ c := by positivity
  have hfrac : 0 < f1 κ c / (1 + c * f1 κ c) := div_pos hf0 hden
  have hkf : κ * f1 κ c < 1 := by linarith [hspec.2.2, hfrac]
  linarith

lemma tendsto_f1n (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (f1n M.P) atTop (𝓝 M.f1lim) := by
  have hκ : 0 < M.P.κ1 := lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1
  have hc := finiteCenter_tendsto (p := M.P.p) (c := fun k => c1n M.P k)
    (κ := M.P.κ1) (c₀ := M.c1lim)
    (tendsto_p_atTop M hM) hM.c1_limit hκ hM.c1_pos
  simpa [f1n, Model.f1lim] using hc

lemma tendsto_biasN (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => biasN M.P k) atTop (𝓝 M.biasLim) := by
  have hκ : 0 < M.P.κ1 := lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1
  have hf := (tendsto_f1n M hM).const_mul M.P.κ1
  have hden : Tendsto (fun k => 1 - M.P.κ1 * f1n M.P k) atTop
      (𝓝 (1 - M.P.κ1 * M.f1lim)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  have hne : (1 - M.P.κ1 * M.f1lim) ≠ 0 :=
    ne_of_gt (one_sub_kappa_f1_pos hκ hM.c1_pos)
  have hinv := hden.inv₀ hne
  simpa [biasN, Model.biasLim] using hinv

end DimensionLimits

namespace DataIntegral

open MeasurableAux

lemma integral_prod_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℂ} (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ 1) :
    (∫ p, F p ∂(μ.prod ν)) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ := by
  apply MeasureTheory.integral_prod
  exact Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hFb)

lemma data_law_BE (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ) :
    M.μ.map (fun ω => (M.B k ω, M.E k ω)) = (M.BLaw k).prod (M.ELaw k) := by
  let proj : RawData (M.P.n k) (M.P.p k) (M.P.d k) →
      BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) :=
    fun x => (x.1, x.2.1)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hcomp : (fun ω => (M.B k ω, M.E k ω)) =
      proj ∘ M.data k := by
    funext ω
    rfl
  rw [hcomp, ← Measure.map_map hproj (M.data_meas k), hM.data_law k]
  have hproj_eq : proj = Prod.map (id : BData (M.P.n k) (M.P.d k) →
      BData (M.P.n k) (M.P.d k)) (Prod.fst : EData (M.P.n k) (M.P.p k) ×
      DData (M.P.n k) → EData (M.P.n k) (M.P.p k)) := by
    ext x <;> rfl
  rw [hproj_eq]
  rw [← Measure.map_prod_map (M.BLaw k) ((M.ELaw k).prod (M.DLaw k)) measurable_id measurable_fst]
  simp [Measure.map_fst_prod]

lemma data_law_B (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ) :
    M.μ.map (M.B k) = M.BLaw k := by
  have hcomp : M.B k = (Prod.fst : RawData (M.P.n k) (M.P.p k) (M.P.d k) →
      BData (M.P.n k) (M.P.d k)) ∘ M.data k := by
    funext ω
    rfl
  rw [hcomp, ← Measure.map_map measurable_fst (M.data_meas k), hM.data_law k]
  simp [Measure.map_fst_prod]

lemma measure_fold_swap (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (S : Set (Mat (M.P.n k) (M.P.d k + 1))) (hS : MeasurableSet S) :
    M.μ.real {ω | foldB 1 (M.B k ω) ∈ S} =
      M.μ.real {ω | foldB 0 (M.B k ω) ∈ S} := by
  let T0 : Set (BData (M.P.n k) (M.P.d k)) :=
    {b | foldB 0 b ∈ S}
  let T1 : Set (BData (M.P.n k) (M.P.d k)) :=
    {b | foldB 1 b ∈ S}
  have hfold0 : Measurable (fun b : BData (M.P.n k) (M.P.d k) => foldB 0 b) := by
    simpa [foldB] using (measurable_fst : Measurable
      (Prod.fst : BData (M.P.n k) (M.P.d k) → Mat (M.P.n k) (M.P.d k + 1)))
  have hfold1 : Measurable (fun b : BData (M.P.n k) (M.P.d k) => foldB 1 b) := by
    simpa [foldB] using (measurable_snd : Measurable
      (Prod.snd : BData (M.P.n k) (M.P.d k) → Mat (M.P.n k) (M.P.d k + 1)))
  have hT0 : MeasurableSet T0 := hS.preimage hfold0
  have hT1 : MeasurableSet T1 := hS.preimage hfold1
  have hBmeas : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hm0 : M.μ {ω | foldB 0 (M.B k ω) ∈ S} = (M.BLaw k) T0 := by
    have := Measure.map_apply hBmeas hT0 (μ := M.μ)
    rw [data_law_B M hM k] at this
    exact this.symm
  have hm1 : M.μ {ω | foldB 1 (M.B k ω) ∈ S} = (M.BLaw k) T1 := by
    have := Measure.map_apply hBmeas hT1 (μ := M.μ)
    rw [data_law_B M hM k] at this
    exact this.symm
  have hswap : T1 = Prod.swap ⁻¹' T0 := by
    ext b
    simp [T0, T1, foldB]
  have hpres : (M.BLaw k).map Prod.swap = M.BLaw k := by
    let ν : Measure (Fin (M.P.n k) → BRow (M.P.d k)) :=
      Measure.pi (fun _ : Fin (M.P.n k) => (M.rowLaw k : Measure (BRow (M.P.d k))))
    have hν := Measure.prod_swap (μ := ν) (ν := ν)
    simpa [Model.BLaw, BData, ν] using hν
  have hpre : (M.BLaw k) T1 = (M.BLaw k) T0 := by
    calc
      (M.BLaw k) T1 = (M.BLaw k) (Prod.swap ⁻¹' T0) := by rw [hswap]
      _ = ((M.BLaw k).map Prod.swap) T0 :=
        (Measure.map_apply measurable_swap hT0).symm
      _ = (M.BLaw k) T0 := by rw [hpres]
  have hmeasure : M.μ {ω | foldB 1 (M.B k ω) ∈ S} =
      M.μ {ω | foldB 0 (M.B k ω) ∈ S} := by
    rw [hm1, hm0, hpre]
  simpa [Measure.real] using congrArg ENNReal.toReal hmeasure

lemma littleOp_of_tendsto_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    LittleOp μ (fun k _ => d k) := by
  unfold LittleOp
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hev := (Metric.tendsto_nhds.mp hd) ε hε
  filter_upwards [hev] with k hk
  have hk' : |d k| < ε := by
    simpa [dist_zero_right, Real.norm_eq_abs] using hk
  have hempty : {ω : Ω | ε ≤ ‖d k - 0‖} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, sub_zero, Set.mem_empty_iff_false, iff_false, not_le]
    simpa [Real.norm_eq_abs] using hk'
  rw [hempty]
  simpa using hδ

lemma tendstoProb_of_tendsto (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ → ℝ} {c : ℝ} (hd : Tendsto d atTop (𝓝 c)) :
    TendstoProb μ (fun k _ => d k) c := by
  unfold TendstoProb
  have hzero : Tendsto (fun k => d k - c) atTop (𝓝 0) := by
    simpa using (hd.sub (tendsto_const_nhds (x := c)))
  simpa using littleOp_of_tendsto_zero μ hzero

lemma tendstoProb_n_e1Inv (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ (fun k ω => (M.P.n k : ℝ) * M.e1Inv k ω) M.f5SigmaB := by
  have h1 : LittleOp M.μ (fun k ω => (M.P.n k : ℝ) * M.e1Inv k ω -
      M.e1SigmaInv k / (1 - M.c2lim)) := hM.e1_identity
  have hc : Tendsto (fun k => M.e1SigmaInv k / (1 - M.c2lim)) atTop
      (𝓝 (M.tau / (1 - M.c2lim))) :=
    hM.e1_limit.div_const (1 - M.c2lim)
  have h2 : TendstoProb M.μ
      (fun k _ => M.e1SigmaInv k / (1 - M.c2lim)) (M.tau / (1 - M.c2lim)) :=
    tendstoProb_of_tendsto M.μ hc
  have hsum := ProbabilityLemmas.tendstoProb_add_little M.μ h2 h1
  have htarget : M.tau / (1 - M.c2lim) = M.f5SigmaB := rfl
  rw [htarget] at hsum
  refine ProbabilityLemmas.TendstoProb.congr M.μ hsum ?_
  filter_upwards with k
  filter_upwards with ω
  ring

lemma tendstoProb_n_e1InvB (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) M.f5SigmaB := by
  have hA : TendstoProb M.μ (fun k ω => (M.P.n k : ℝ) * M.e1Inv k ω) M.f5SigmaB :=
    tendstoProb_n_e1Inv M hM
  unfold TendstoProb LittleOp at hA
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hA
  unfold TendstoProb LittleOp
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine (hA ε hε).congr' ?_
  filter_upwards with k
  let e1B : Mat (M.P.n k) (M.P.d k + 1) → ℝ := e1InvMat
  have he1B : Measurable e1B := DataMeasurable.measurable_e1InvMat measurable_id
  let g : Mat (M.P.n k) (M.P.d k + 1) → ℝ :=
    fun B => (M.P.n k : ℝ) * e1InvMat B - M.f5SigmaB
  have hg : Measurable g :=
    (measurable_const.mul he1B).sub measurable_const
  let S : Set (Mat (M.P.n k) (M.P.d k + 1)) := {B | ε ≤ ‖g B - 0‖}
  have hS : MeasurableSet S := by
    have hnorm : Measurable (fun B : Mat (M.P.n k) (M.P.d k + 1) => ‖g B - 0‖) :=
      (hg.sub measurable_const).norm
    exact (measurableSet_le measurable_const hnorm)
  have hswap := measure_fold_swap M hM k S hS
  simpa [S, g, e1B, Model.e1InvB, Model.e1Inv, Model.B, setOf] using hswap.symm

lemma integral_raw_BE (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    {F : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) → ℂ}
    (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ 1) :
    (∫ ω, F (M.B k ω, M.E k ω) ∂M.μ) =
      ∫ b, ∫ ea, ∫ eb, F (b, (ea, eb))
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hpair : Measurable (fun ω => (M.B k ω, M.E k ω)) := hB.prodMk hE
  calc
    (∫ ω, F (M.B k ω, M.E k ω) ∂M.μ)
        = ∫ p, F p ∂(M.μ.map (fun ω => (M.B k ω, M.E k ω))) := by
          exact (MeasureTheory.integral_map hpair.aemeasurable
            hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((M.BLaw k).prod (M.ELaw k)) := by rw [data_law_BE M hM k]
    _ = ∫ b, ∫ e, F (b, e) ∂(M.ELaw k) ∂(M.BLaw k) :=
          integral_prod_bounded hF hFb
    _ = ∫ b, ∫ ea, ∫ eb, F (b, (ea, eb))
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂(M.BLaw k) := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro b
          have hFsec : Measurable (fun e : EData (M.P.n k) (M.P.p k) => F (b, e)) :=
            hF.comp (measurable_const.prodMk measurable_id)
          have hFsecb : ∀ e, ‖F (b, e)‖ ≤ 1 := fun e => hFb (b, e)
          simpa [Model.ELaw, stdNormalMatrix] using
            integral_prod_bounded (μ := stdNormalMatrix (M.P.n k) (M.P.p k))
              (ν := stdNormalMatrix (M.P.n k) (M.P.p k)) hFsec hFsecb

lemma integral_DLaw_bounded (M : Model Ω) (k : ℕ)
    {F : DData (M.P.n k) → ℂ} (hF : Measurable F) (hFb : ∀ d, ‖F d‖ ≤ 1) :
    (∫ d, F d ∂M.DLaw k) =
      ∫ da : Vec (M.P.n k), ∫ db : Vec (M.P.n k), F (da, db)
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k) := by
  simpa [Model.DLaw, DData, stdNormalVec] using
    (integral_prod_bounded (μ := stdNormalVec (M.P.n k))
      (ν := stdNormalVec (M.P.n k)) hF hFb)

lemma integral_raw_BED (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    {F : RawData (M.P.n k) (M.P.p k) (M.P.d k) → ℂ}
    (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ 1) :
    (∫ ω, F (M.data k ω) ∂M.μ) =
      ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        F (b, (ea, eb), (da, db))
        ∂stdNormalVec (M.P.n k)
        ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
  have hraw : (∫ ω, F (M.data k ω) ∂M.μ) =
      ∫ p, F p ∂(M.μ.map (M.data k)) := by
    exact (MeasureTheory.integral_map (M.data_meas k).aemeasurable
      hF.aestronglyMeasurable).symm
  have hlaw : (∫ p, F p ∂(M.μ.map (M.data k))) =
      ∫ b, ∫ ed, F (b, ed)
        ∂((M.ELaw k).prod (M.DLaw k)) ∂(M.BLaw k) := by
    rw [hM.data_law k]
    exact integral_prod_bounded hF hFb
  have hsplitED : (∫ b, ∫ ed, F (b, ed)
        ∂((M.ELaw k).prod (M.DLaw k)) ∂(M.BLaw k)) =
      ∫ b, ∫ e, ∫ d, F (b, (e, d))
        ∂(M.DLaw k) ∂(M.ELaw k) ∂(M.BLaw k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    exact integral_prod_bounded
      (μ := M.ELaw k) (ν := M.DLaw k)
      (hF.comp (measurable_const.prodMk measurable_id))
      (fun ed => hFb (b, ed))
  have hsplitE : (∫ b, ∫ e, ∫ d, F (b, (e, d))
        ∂(M.DLaw k) ∂(M.ELaw k) ∂(M.BLaw k)) =
      ∫ b, ∫ ea, ∫ eb, ∫ d, F (b, ((ea, eb), d))
        ∂(M.DLaw k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    let G : EData (M.P.n k) (M.P.p k) → ℂ :=
      fun e => ∫ d, F (b, (e, d)) ∂(M.DLaw k)
    have hK : Measurable (fun p : EData (M.P.n k) (M.P.p k) ×
        DData (M.P.n k) => F (b, p)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hGmeas : Measurable G :=
      hK.stronglyMeasurable.integral_prod_right'.measurable
    have hGbound : ∀ e, ‖G e‖ ≤ 1 := by
      intro e
      have hnorm_meas : Measurable (fun d : DData (M.P.n k) => ‖F (b, (e, d))‖) := by
        exact (hF.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).norm
      have hnorm_int : Integrable (fun d : DData (M.P.n k) => ‖F (b, (e, d))‖)
          (M.DLaw k) :=
        Integrable.of_bound hnorm_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall (fun d => by simpa using hFb (b, (e, d))))
      calc
        ‖G e‖ ≤ ∫ d, ‖F (b, (e, d))‖ ∂(M.DLaw k) := by
          exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : DData (M.P.n k), (1 : ℝ) ∂(M.DLaw k) := by
          refine integral_mono_ae hnorm_int (integrable_const 1)
            (Filter.Eventually.of_forall ?_)
          intro d
          exact hFb (b, (e, d))
        _ = 1 := by simp
    simpa [Model.ELaw, stdNormalMatrix] using
      (integral_prod_bounded
        (μ := stdNormalMatrix (M.P.n k) (M.P.p k))
        (ν := stdNormalMatrix (M.P.n k) (M.P.p k)) hGmeas hGbound)
  have hsplitD : (∫ b, ∫ ea, ∫ eb, ∫ d, F (b, ((ea, eb), d))
        ∂(M.DLaw k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k)) =
      ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        F (b, ((ea, eb), (da, db)))
        ∂stdNormalVec (M.P.n k)
        ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro eb
    have hFd : Measurable (fun d : DData (M.P.n k) =>
        F (b, ((ea, eb), d))) :=
      hF.comp
        ((measurable_const : Measurable (fun _ : DData (M.P.n k) =>
            b)).prodMk
          ((measurable_const : Measurable (fun _ : DData (M.P.n k) =>
            (ea, eb))).prodMk measurable_id))
    have hFdb : ∀ d : DData (M.P.n k), ‖F (b, ((ea, eb), d))‖ ≤ 1 :=
      fun d => hFb (b, ((ea, eb), d))
    exact integral_DLaw_bounded M k hFd hFdb
  calc
    (∫ ω, F (M.data k ω) ∂M.μ)
        = ∫ b, ∫ ed, F (b, ed)
            ∂((M.ELaw k).prod (M.DLaw k)) ∂(M.BLaw k) := hraw.trans hlaw
    _ = ∫ b, ∫ e, ∫ d, F (b, (e, d))
            ∂(M.DLaw k) ∂(M.ELaw k) ∂(M.BLaw k) := hsplitED
    _ = ∫ b, ∫ ea, ∫ eb, ∫ d, F (b, ((ea, eb), d))
            ∂(M.DLaw k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂(M.BLaw k) := hsplitE
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
            F (b, ((ea, eb), (da, db)))
            ∂stdNormalVec (M.P.n k)
            ∂stdNormalVec (M.P.n k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂(M.BLaw k) := hsplitD

end DataIntegral

namespace ConditionalGaussian

open Basic GaussianIntegrals GaussianAlgebra

lemma measurable_cexp_char {α : Type*} [MeasurableSpace α]
    {X : α → ℝ} (hX : Measurable X) (t : ℝ) :
    Measurable (fun x => Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ))) := by
  have hcont : Continuous (fun y : ℝ =>
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) := by fun_prop
  exact hcont.measurable.comp hX

lemma measurable_cexp_var {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun x => Complex.exp (-((t : ℂ) ^ 2 * (f x : ℂ) / 2))) := by
  have hcont : Continuous (fun y : ℝ =>
      Complex.exp (-((t : ℂ) ^ 2 * (y : ℂ) / 2))) := by fun_prop
  exact hcont.measurable.comp hf

lemma integral_delta1_inner (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (t : ℝ) (b : BData (M.P.n k) (M.P.d k))
    (ea eb : Mat (M.P.n k) (M.P.p k)) (Gval : ℂ) :
    (∫ da : Vec (M.P.n k), ∫ db : Vec (M.P.n k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((delta1 M.P k b (ea, eb) (da, db) : ℝ) : ℂ)) * Gval
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)) =
      Complex.exp (-((t : ℂ) ^ 2 *
          ((V1Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) * Gval := by
  let coeff := delta1Coeff M.P k b (ea, eb)
  let c : ℝ := Real.sqrt (M.P.n k : ℝ) * biasN M.P k
  have hdb : ∀ da : Vec (M.P.n k),
      (∫ db : Vec (M.P.n k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((delta1 M.P k b (ea, eb) (da, db) : ℝ) : ℂ)) * Gval
        ∂stdNormalVec (M.P.n k)) =
      Complex.exp (Complex.I * (t : ℂ) *
        ((delta1 M.P k b (ea, eb) (da, 0) : ℝ) : ℂ)) * Gval := by
    intro da
    have hfun : (fun db : Vec (M.P.n k) =>
        Complex.exp (Complex.I * (t : ℂ) *
          ((delta1 M.P k b (ea, eb) (da, db) : ℝ) : ℂ)) * Gval) =
        fun _ => Complex.exp (Complex.I * (t : ℂ) *
          ((delta1 M.P k b (ea, eb) (da, 0) : ℝ) : ℂ)) * Gval := by
      ext db
      simp [delta1, thetaNoise, foldD]
    rw [hfun]
    simp
  simp_rw [hdb]
  have hdelta : ∀ da : Vec (M.P.n k),
      Complex.exp (Complex.I * (t : ℂ) *
        ((delta1 M.P k b (ea, eb) (da, 0) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * c : ℝ) : ℂ) *
        ((dot da coeff : ℝ) : ℂ)) := by
    intro da
    rw [delta1_eq_dot_coeff]
    simp only [foldD, if_true]
    unfold c coeff
    apply congrArg Complex.exp
    push_cast
    ring
  simp_rw [hdelta]
  rw [integral_mul_const]
  rw [integral_stdNormalVec_dot]
  congr 2
  have hsquare : (Real.sqrt (M.P.n k : ℝ)) ^ 2 = (M.P.n k : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hreal : (t * c) ^ 2 * nrm2 coeff = t ^ 2 * V1Data M.P k b (ea, eb) := by
    unfold c V1Data
    calc
      (t * (Real.sqrt (M.P.n k : ℝ) * biasN M.P k)) ^ 2 * nrm2 coeff
          = t ^ 2 * (Real.sqrt (M.P.n k : ℝ)) ^ 2 *
              (biasN M.P k) ^ 2 * nrm2 coeff := by ring
      _ = t ^ 2 * (M.P.n k : ℝ) * (biasN M.P k) ^ 2 * nrm2 coeff := by
            rw [hsquare]
      _ = t ^ 2 * ((M.P.n k : ℝ) * (biasN M.P k) ^ 2 * nrm2 coeff) := by ring
  have hcast : ((t * c : ℝ) : ℂ) ^ 2 * ((dot coeff coeff : ℝ) : ℂ) =
      (t : ℂ) ^ 2 * ((V1Data M.P k b (ea, eb) : ℝ) : ℂ) := by
    have hreal' : (t * c) ^ 2 * dot coeff coeff =
        t ^ 2 * V1Data M.P k b (ea, eb) := by
      change (t * c) ^ 2 * nrm2 coeff = t ^ 2 * V1Data M.P k b (ea, eb)
      exact hreal
    calc
      ((t * c : ℝ) : ℂ) ^ 2 * ((dot coeff coeff : ℝ) : ℂ)
          = (((t * c) ^ 2 * dot coeff coeff : ℝ) : ℂ) := by push_cast; ring
      _ = ((t ^ 2 * V1Data M.P k b (ea, eb) : ℝ) : ℂ) := by
            exact_mod_cast hreal'
      _ = (t : ℂ) ^ 2 * ((V1Data M.P k b (ea, eb) : ℝ) : ℂ) := by
            push_cast; ring
  rw [hcast]

lemma W2Data_second_fold_indep (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (Ea Eb Eb' : Mat (P.n k) (P.p k)) :
    W2Data P k B (Ea, Eb') = W2Data P k B (Ea, Eb) := by
  simp [W2Data, thetaBase, foldE]

lemma integral_delta2_inner (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (t : ℝ) (b : BData (M.P.n k) (M.P.d k))
    (ea eb : Mat (M.P.n k) (M.P.p k)) (Gval : ℂ) :
    (∫ eb' : Mat (M.P.n k) (M.P.p k),
        ∫ da : Vec (M.P.n k), ∫ db : Vec (M.P.n k),
          Complex.exp (Complex.I * (t : ℂ) *
            ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) * Gval
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
      Complex.exp (-((t : ℂ) ^ 2 *
          ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) * Gval := by
  let z := olsCoef (foldB 1 b)
  let theta : Vec (M.P.p k) := thetaBase M.P k b (ea, eb)
  let c : ℝ := Real.sqrt (M.P.n k : ℝ) * biasN M.P k
  have hD : ∀ eb' : Mat (M.P.n k) (M.P.p k),
      (∫ da : Vec (M.P.n k), ∫ db : Vec (M.P.n k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) * Gval
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)) =
      Complex.exp (Complex.I * (t : ℂ) *
        ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) * Gval := by
    intro eb'
    have hfun : (fun da : Vec (M.P.n k) => ∫ db : Vec (M.P.n k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) * Gval
        ∂stdNormalVec (M.P.n k)) =
        fun _ => Complex.exp (Complex.I * (t : ℂ) *
          ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) * Gval := by
      ext da
      simp
    rw [hfun]
    simp
  simp_rw [hD]
  have harg : ∀ eb' : Fin (M.P.n k) → Vec (M.P.p k),
      Complex.exp (Complex.I * (t : ℂ) *
        ((delta2 M.P k b (ea, eb') : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * c : ℝ) : ℂ) *
        ((dot z (fun i => dot (eb' i) theta) : ℝ) : ℂ)) := by
    intro eb'
    rw [delta2_eq_dot]
    simp only [foldE]
    have htheta : thetaBase M.P k b (ea, eb') = theta := by
      simp [theta, thetaBase, foldE]
    rw [htheta]
    unfold z c
    apply congrArg Complex.exp
    push_cast
    ring
  simp_rw [harg]
  change (∫ eb' : Fin (M.P.n k) → Vec (M.P.p k),
      Complex.exp (Complex.I * ((t * c : ℝ) : ℂ) *
        ((dot z (fun i => dot (eb' i) theta) : ℝ) : ℂ)) * Gval
      ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
    Complex.exp (-((t : ℂ) ^ 2 *
      ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) * Gval
  rw [integral_mul_const Gval (fun eb' : Fin (M.P.n k) → Vec (M.P.p k) =>
    Complex.exp (Complex.I * ((t * c : ℝ) : ℂ) *
      ((dot z (fun i => dot (eb' i) theta) : ℝ) : ℂ)))]
  rw [integral_stdNormalMatrix_cexp_dot]
  congr 2
  have hsquare : (Real.sqrt (M.P.n k : ℝ)) ^ 2 = (M.P.n k : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hz : dot z z = e1InvMat (foldB 1 b) := by
    dsimp [z]
    exact olsCoef_nrm2 (foldB 1 b)
  have htheta_nrm : dot theta theta = nrm2 (thetaBase M.P k b (ea, eb)) := by
    dsimp [theta]
    rfl
  have hreal : (t * c) ^ 2 * (dot z z * dot theta theta) =
      t ^ 2 * W2Data M.P k b (ea, eb) := by
    unfold c W2Data
    rw [hz, htheta_nrm]
    calc
      (t * (Real.sqrt (M.P.n k : ℝ) * biasN M.P k)) ^ 2 *
          (e1InvMat (foldB 1 b) *
            nrm2 (thetaBase M.P k b (ea, eb)))
          = t ^ 2 * (Real.sqrt (M.P.n k : ℝ)) ^ 2 *
              (biasN M.P k) ^ 2 *
                (e1InvMat (foldB 1 b) *
                  nrm2 (thetaBase M.P k b (ea, eb))) := by ring
      _ = t ^ 2 * (M.P.n k : ℝ) * (biasN M.P k) ^ 2 *
                (e1InvMat (foldB 1 b) *
                  nrm2 (thetaBase M.P k b (ea, eb))) := by
            rw [hsquare]
      _ = t ^ 2 * ((M.P.n k : ℝ) *
          nrm2 (thetaBase M.P k b (ea, eb)) *
            (biasN M.P k) ^ 2 * e1InvMat (foldB 1 b)) := by ring
  have hcast : ((t * c : ℝ) : ℂ) ^ 2 *
        (((dot z z) * (dot theta theta) : ℝ) : ℂ) =
      (t : ℂ) ^ 2 * ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) := by
    calc
      ((t * c : ℝ) : ℂ) ^ 2 *
          (((dot z z) * (dot theta theta) : ℝ) : ℂ)
          = (((t * c) ^ 2 * (dot z z * dot theta theta) : ℝ) : ℂ) := by
              push_cast; ring
      _ = ((t ^ 2 * W2Data M.P k b (ea, eb) : ℝ) : ℂ) := by
              exact_mod_cast hreal
      _ = (t : ℂ) ^ 2 * ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) := by
              push_cast; ring
  rw [hcast]

theorem delta1_condGaussian (M : Model Ω) (hM : PaperAssumptions M) :
    CondGaussianZeroSeq M.μ
      (fun k ω => (M.B k ω, M.E k ω))
      M.Delta1 (fun k ω => M.V1 k ω) := by
  intro k t G hGmeas hGbound
  let FL : RawData (M.P.n k) (M.P.p k) (M.P.d k) → ℂ := fun r =>
    Complex.exp (Complex.I * (t : ℂ) *
      ((delta1 M.P k r.1 r.2.1 r.2.2 : ℝ) : ℂ)) * G (r.1, r.2.1)
  let FR : RawData (M.P.n k) (M.P.p k) (M.P.d k) → ℂ := fun r =>
    Complex.exp (-((t : ℂ) ^ 2 *
      ((V1Data M.P k r.1 r.2.1 : ℝ) : ℂ) / 2)) * G (r.1, r.2.1)
  have hBraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      r.1) := measurable_fst
  have hEraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      r.2.1) := measurable_fst.comp measurable_snd
  have hDraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      r.2.2) := measurable_snd.comp measurable_snd
  have hDelta : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      delta1 M.P k r.1 r.2.1 r.2.2) :=
    DataMeasurable.measurable_delta1 M.P k hBraw hEraw hDraw
  have hGraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      G (r.1, r.2.1)) :=
    hGmeas.comp (hBraw.prodMk hEraw)
  have hFLmeas : Measurable FL := (measurable_cexp_char hDelta t).mul hGraw
  have hFLbound : ∀ r, ‖FL r‖ ≤ 1 := by
    intro r
    dsimp [FL]
    rw [norm_mul, ProbabilityLemmas.norm_characteristic_factor, one_mul]
    exact hGbound (r.1, r.2.1)
  have hVraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      V1Data M.P k r.1 r.2.1) :=
    DataMeasurable.measurable_V1Data M.P k hBraw hEraw
  have hFRmeas : Measurable FR := (measurable_cexp_var hVraw t).mul hGraw
  have hFRbound : ∀ r, ‖FR r‖ ≤ 1 := by
    intro r
    dsimp [FR]
    rw [norm_mul]
    have h1 : ‖Complex.exp (-((t : ℂ) ^ 2 *
        ((V1Data M.P k r.1 r.2.1 : ℝ) : ℂ) / 2))‖ ≤ 1 :=
      ProbabilityLemmas.norm_exp_variance_le t (V1Data M.P k r.1 r.2.1)
        (V1Data_nonneg M.P k r.1 r.2.1)
    have h2 : ‖G (r.1, r.2.1)‖ ≤ 1 := hGbound (r.1, r.2.1)
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have horigL : (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((M.Delta1 k ω : ℝ) : ℂ)) * G (M.B k ω, M.E k ω) ∂M.μ) =
      ∫ ω, FL (M.data k ω) ∂M.μ := by
    rfl
  have horigR : (∫ ω, Complex.exp (-((t : ℂ) ^ 2 *
        ((M.V1 k ω : ℝ) : ℂ) / 2)) * G (M.B k ω, M.E k ω) ∂M.μ) =
      ∫ ω, FR (M.data k ω) ∂M.μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ω
    simp [FR, Model.V1, V1Data, delta1Coeff, Model.Delta1, Model.Ba, Model.Ea,
      Model.B, Model.E, Model.data]
  have hL := DataIntegral.integral_raw_BED M hM k hFLmeas hFLbound
  have hR := DataIntegral.integral_raw_BED M hM k hFRmeas hFRbound
  let common : ℂ :=
    ∫ b, ∫ ea, ∫ eb, Complex.exp (-((t : ℂ) ^ 2 *
      ((V1Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) * G (b, (ea, eb))
      ∂stdNormalMatrix (M.P.n k) (M.P.p k)
      ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)
  have hLnested : (∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        FL (b, (ea, eb), (da, db))
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)) = common := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro eb
    exact integral_delta1_inner M hM k t b ea eb (G (b, (ea, eb)))
  have hRnested : (∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        FR (b, (ea, eb), (da, db))
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)) = common := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro eb
    simp [FR]
  calc
    (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((M.Delta1 k ω : ℝ) : ℂ)) * G (M.B k ω, M.E k ω) ∂M.μ)
        = ∫ ω, FL (M.data k ω) ∂M.μ := horigL
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
          FL (b, (ea, eb), (da, db))
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k) := hL
    _ = common := hLnested
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
          FR (b, (ea, eb), (da, db))
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k) := hRnested.symm
    _ = ∫ ω, FR (M.data k ω) ∂M.μ := hR.symm
    _ = ∫ ω, Complex.exp (-((t : ℂ) ^ 2 *
          ((M.V1 k ω : ℝ) : ℂ) / 2)) * G (M.B k ω, M.E k ω) ∂M.μ := horigR.symm

theorem delta2_condGaussian (M : Model Ω) (hM : PaperAssumptions M) :
    CondGaussianZeroSeq M.μ
      (fun k ω => (M.Ba k ω, M.Ea k ω, M.Bb k ω))
      M.Delta2 (fun k ω => M.W2 k ω) := by
  intro k t G hGmeas hGbound
  let FL : RawData (M.P.n k) (M.P.p k) (M.P.d k) → ℂ := fun r =>
    Complex.exp (Complex.I * (t : ℂ) *
      ((delta2 M.P k r.1 r.2.1 : ℝ) : ℂ)) *
      G (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)
  let FR : RawData (M.P.n k) (M.P.p k) (M.P.d k) → ℂ := fun r =>
    Complex.exp (-((t : ℂ) ^ 2 *
      ((W2Data M.P k r.1 r.2.1 : ℝ) : ℂ) / 2)) *
      G (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)
  have hBraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      r.1) := measurable_fst
  have hEraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      r.2.1) := measurable_fst.comp measurable_snd
  have hBaRaw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      foldB 0 r.1) := DataMeasurable.measurable_foldB 0 hBraw
  have hEaRaw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      foldE 0 r.2.1) := DataMeasurable.measurable_foldE 0 hEraw
  have hBbRaw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      foldB 1 r.1) := DataMeasurable.measurable_foldB 1 hBraw
  have hDelta : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      delta2 M.P k r.1 r.2.1) :=
    DataMeasurable.measurable_delta2 M.P k hBraw hEraw
  have hGraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      G (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)) :=
    hGmeas.comp (hBaRaw.prodMk (hEaRaw.prodMk hBbRaw))
  have hFLmeas : Measurable FL := (measurable_cexp_char hDelta t).mul hGraw
  have hFLbound : ∀ r, ‖FL r‖ ≤ 1 := by
    intro r
    dsimp [FL]
    rw [norm_mul, ProbabilityLemmas.norm_characteristic_factor, one_mul]
    exact hGbound (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)
  have hWraw : Measurable (fun r : RawData (M.P.n k) (M.P.p k) (M.P.d k) =>
      W2Data M.P k r.1 r.2.1) :=
    DataMeasurable.measurable_W2Data M.P k hBraw hEraw
  have hFRmeas : Measurable FR := (measurable_cexp_var hWraw t).mul hGraw
  have hFRbound : ∀ r, ‖FR r‖ ≤ 1 := by
    intro r
    dsimp [FR]
    rw [norm_mul]
    have h1 : ‖Complex.exp (-((t : ℂ) ^ 2 *
        ((W2Data M.P k r.1 r.2.1 : ℝ) : ℂ) / 2))‖ ≤ 1 :=
      ProbabilityLemmas.norm_exp_variance_le t (W2Data M.P k r.1 r.2.1)
        (W2Data_nonneg M.P k r.1 r.2.1)
    have h2 : ‖G (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)‖ ≤ 1 :=
      hGbound (foldB 0 r.1, foldE 0 r.2.1, foldB 1 r.1)
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have horigL : (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((M.Delta2 k ω : ℝ) : ℂ)) *
          G (M.Ba k ω, M.Ea k ω, M.Bb k ω) ∂M.μ) =
      ∫ ω, FL (M.data k ω) ∂M.μ := by
    rfl
  have horigR : (∫ ω, Complex.exp (-((t : ℂ) ^ 2 *
        ((M.W2 k ω : ℝ) : ℂ) / 2)) *
          G (M.Ba k ω, M.Ea k ω, M.Bb k ω) ∂M.μ) =
      ∫ ω, FR (M.data k ω) ∂M.μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ω
    simp [FR, Model.W2, W2Data, Model.Delta2, Model.Ba, Model.Ea, Model.Bb,
      Model.e1InvB, Model.B, Model.E, Model.data]
  have hL := DataIntegral.integral_raw_BED M hM k hFLmeas hFLbound
  have hR := DataIntegral.integral_raw_BED M hM k hFRmeas hFRbound
  let common : ℂ :=
    ∫ b, ∫ ea, ∫ eb, Complex.exp (-((t : ℂ) ^ 2 *
      ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) *
        G (foldB 0 b, ea, foldB 1 b)
      ∂stdNormalMatrix (M.P.n k) (M.P.p k)
      ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)
  have hLnested : (∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        FL (b, (ea, eb), (da, db))
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)) = common := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    let Gval : ℂ := G (foldB 0 b, ea, foldB 1 b)
    have hleft : (∫ eb, ∫ da, ∫ db,
          FL (b, (ea, eb), (da, db))
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
        Complex.exp (-((t : ℂ) ^ 2 *
          ((W2Data M.P k b (ea, 0) : ℝ) : ℂ) / 2)) * Gval := by
      simpa [FL, foldE, Gval] using
        integral_delta2_inner M hM k t b ea (0 : Mat (M.P.n k) (M.P.p k)) Gval
    have hright : (∫ eb, Complex.exp (-((t : ℂ) ^ 2 *
          ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) *
            G (foldB 0 b, ea, foldB 1 b)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
        Complex.exp (-((t : ℂ) ^ 2 *
          ((W2Data M.P k b (ea, 0) : ℝ) : ℂ) / 2)) * Gval := by
      have hfun : (fun eb : Fin (M.P.n k) → Vec (M.P.p k) =>
          Complex.exp (-((t : ℂ) ^ 2 *
            ((W2Data M.P k b (ea, eb) : ℝ) : ℂ) / 2)) *
              G (foldB 0 b, ea, foldB 1 b)) =
          fun _ => Complex.exp (-((t : ℂ) ^ 2 *
            ((W2Data M.P k b (ea, 0) : ℝ) : ℂ) / 2)) * Gval := by
        ext eb
        have hW := W2Data_second_fold_indep M.P k b ea
          (0 : Mat (M.P.n k) (M.P.p k)) eb
        simp [Gval, hW]
      rw [hfun]
      simp
    exact hleft.trans hright.symm
  have hRnested : (∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        FR (b, (ea, eb), (da, db))
        ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k)) = common := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro eb
    simp [FR, foldE]
  calc
    (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((M.Delta2 k ω : ℝ) : ℂ)) *
          G (M.Ba k ω, M.Ea k ω, M.Bb k ω) ∂M.μ)
        = ∫ ω, FL (M.data k ω) ∂M.μ := horigL
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
          FL (b, (ea, eb), (da, db))
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k) := hL
    _ = common := hLnested
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
          FR (b, (ea, eb), (da, db))
          ∂stdNormalVec (M.P.n k) ∂stdNormalVec (M.P.n k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k) ∂(M.BLaw k) := hRnested.symm
    _ = ∫ ω, FR (M.data k ω) ∂M.μ := hR.symm
    _ = ∫ ω, Complex.exp (-((t : ℂ) ^ 2 *
          ((M.W2 k ω : ℝ) : ℂ) / 2)) *
          G (M.Ba k ω, M.Ea k ω, M.Bb k ω) ∂M.μ := horigR.symm

end ConditionalGaussian

noncomputable def biasLimM (M : Model Ω) : ℝ := biasLim M.P M.c1lim

noncomputable def sigmaSqM (M : Model Ω) : ℝ :=
  sigmaSq M.P.κ1 M.c1lim M.c2lim M.f5SigmaB M.bA M.tM M.g

namespace WishartMoments

open Basic SpectralTools WishartTools

lemma transp_eq_of_isHermitian {n : ℕ} {A : Mat n n} (hA : A.IsHermitian) :
    transp A = A := by
  simpa [transp] using hA

lemma isHermitian_of_transp {n : ℕ} {A : Mat n n} (hA : transp A = A) :
    A.IsHermitian := by
  simpa [transp] using hA

lemma eigenvectorUnitary_orth {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) :
    let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hA
    transp Q * Q = 1 := by
  intro Q
  have h := Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hA)
  have hstar : star (Q : Mat n n) = transp Q := by
    ext i j
    simp [Matrix.star_apply, transp]
  rw [hstar] at h
  exact h

lemma eigenvectorUnitary_right_orth {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) :
    let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hA
    Q * transp Q = 1 := by
  intro Q
  exact WishartTools.orth_mul_left (eigenvectorUnitary_orth A hA)

lemma spectral_eq {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) :
    let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hA
    A = Q * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hA) * transp Q := by
  intro Q
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hstar : star (Q : Mat n n) = transp Q := by
    ext i j
    simp [Matrix.star_apply, transp]
  rw [hstar] at h
  simpa [Q, RCLike.ofReal] using h

lemma matTrace_spectral {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) :
    matTrace A = ∑ i, hA.eigenvalues i := by
  let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hA
  let D : Mat n n := Matrix.diagonal (hA.eigenvalues)
  have hspec : A = conjMat (transp Q) D := by
    dsimp [Q, D, conjMat]
    simpa [transp] using spectral_eq A hA
  have hQt : transp (transp Q) * transp Q = 1 := by
    simpa [transp] using eigenvectorUnitary_right_orth A hA
  calc
    matTrace A = matTrace (conjMat (transp Q) D) := congrArg matTrace hspec
    _ = matTrace D := matTrace_conjMat hQt D
    _ = ∑ i, hA.eigenvalues i := by
      simp [D, matTrace, Matrix.diagonal]

lemma matTrace_sq_spectral {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) :
    matTrace (A * A) = ∑ i, (hA.eigenvalues i) ^ 2 := by
  let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hA
  let D : Mat n n := Matrix.diagonal (hA.eigenvalues)
  have hQ : transp Q * Q = 1 := eigenvectorUnitary_orth A hA
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hA
  have hspec : A = conjMat (transp Q) D := by
    dsimp [Q, D, conjMat]
    simpa [transp] using spectral_eq A hA
  have hsub : A * A = conjMat (transp Q) (D * D) := by
    rw [hspec]
    dsimp [conjMat]
    calc
      (transp (transp Q) * D * transp Q) * (transp (transp Q) * D * transp Q)
          = Q * D * (transp Q * Q) * D * transp Q := by
              simp only [transp, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * (D * D) * transp Q := by
              rw [hQ]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hQt : transp (transp Q) * transp Q = 1 := by
    simpa [transp] using hQr
  calc
    matTrace (A * A) = matTrace (conjMat (transp Q) (D * D)) := congrArg matTrace hsub
    _ = matTrace (D * D) := matTrace_conjMat hQt (D * D)
    _ = ∑ i, (hA.eigenvalues i) ^ 2 := by
      have hsq : D * D = Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [D, Matrix.diagonal, Matrix.mul_apply, sq]
        · simp [D, Matrix.diagonal, Matrix.mul_apply, hij]
      rw [hsq]
      simp [D, matTrace, Matrix.diagonal]

lemma integral_sphere_prod2 {p : ℕ} (hp : 0 < p) (i j : Fin p) :
    (∫ u : Vec p, u i * u j ∂sphereMeasure p) =
      if i = j then 1 / (p : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun u : Vec p => u i * u i) = fun u => u i ^ 2 := by
      funext u; ring
    rw [if_pos rfl, hfun]
    exact integral_sphere_coord_sq hp i
  · rw [if_neg hij]
    apply integral_odd_coord_eq_zero (i := i)
    · exact sphere_ae_integrable_prod2 p hp i j
    · intro u
      rw [mv_signFlip_self, mv_signFlip_ne (Ne.symm hij)]
      ring

lemma sphere_ae_integrable_quad {p : ℕ} (hp : 0 < p) (A : Mat p p) :
    Integrable (fun u : Vec p => dot u (mv A u)) (sphereMeasure p) := by
  have hfun : (fun u : Vec p => dot u (mv A u)) =
      fun u => ∑ i : Fin p, ∑ j : Fin p, A i j * (u i * u j) := by
    funext u
    simp only [dot, dotProduct, mv, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hfun]
  exact integrable_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ =>
      (sphere_ae_integrable_prod2 p hp i j).const_mul (A i j)))

lemma integral_sphere_quad {p : ℕ} (hp : 0 < p) (A : Mat p p) :
    (∫ u : Vec p, dot u (mv A u) ∂sphereMeasure p) =
      matTrace A / (p : ℝ) := by
  have hfun : (fun u : Vec p => dot u (mv A u)) =
      fun u => ∑ i : Fin p, ∑ j : Fin p, A i j * (u i * u j) := by
    funext u
    simp only [dot, dotProduct, mv, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hfun]
  have hint : ∀ i j : Fin p, Integrable
      (fun u : Vec p => A i j * (u i * u j)) (sphereMeasure p) :=
    fun i j => (sphere_ae_integrable_prod2 p hp i j).const_mul (A i j)
  rw [integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hint i j))]
  calc
    (∑ i : Fin p, ∫ u, ∑ j : Fin p, A i j * (u i * u j) ∂sphereMeasure p)
        = ∑ i : Fin p, ∑ j : Fin p,
            ∫ u, A i j * (u i * u j) ∂sphereMeasure p := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact integral_finset_sum Finset.univ (fun j _ => hint i j)
    _ = ∑ i : Fin p, ∑ j : Fin p,
          A i j * (if i = j then 1 / (p : ℝ) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [integral_const_mul, integral_sphere_prod2 hp i j]
    _ = matTrace A / (p : ℝ) := by
              simp only [matTrace]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.sum_eq_single i]
              · simp [div_eq_mul_inv]
              · intro j _ hji
                have hij : i ≠ j := Ne.symm hji
                simp [hij]
              · intro hi; simp at hi

lemma sphere_ae_integrable_quad_sq {p : ℕ} (hp : 0 < p) (A : Mat p p) :
    Integrable (fun u : Vec p => (dot u (mv A u)) ^ 2) (sphereMeasure p) := by
  have hquad_exp : (fun u : Vec p => dot u (mv A u)) =
      fun u => ∑ i : Fin p, ∑ j : Fin p, A i j * (u i * u j) := by
    funext u
    simp only [dot, dotProduct, mv, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  let B : ℝ := ∑ i : Fin p, ∑ j : Fin p, |A i j|
  have hqmeas : Measurable (fun u : Vec p => dot u (mv A u)) := by
    rw [hquad_exp]
    fun_prop
  have hmeas : AEStronglyMeasurable (fun u : Vec p => (dot u (mv A u)) ^ 2)
      (sphereMeasure p) := (hqmeas.pow_const 2).aestronglyMeasurable
  refine Integrable.of_bound hmeas (B ^ 2) ?_
  have hu_all : ∀ᵐ u ∂sphereMeasure p, ∀ i : Fin p, |u i| ≤ 1 :=
    Filter.eventually_all.mpr (fun i => sphereMeasure_ae_abs_coord_le_one hp i)
  filter_upwards [hu_all] with u hu
  have hqbound : |dot u (mv A u)| ≤ B := by
    have hqeq : dot u (mv A u) = ∑ i : Fin p, ∑ j : Fin p, A i j * (u i * u j) :=
      congr_fun hquad_exp u
    rw [hqeq]
    calc
      |∑ i : Fin p, ∑ j : Fin p, A i j * (u i * u j)|
          ≤ ∑ i : Fin p, |∑ j : Fin p, A i j * (u i * u j)| :=
              Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin p, ∑ j : Fin p, |A i j * (u i * u j)| := by
              refine Finset.sum_le_sum ?_
              intro i _
              exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin p, ∑ j : Fin p, |A i j| := by
              refine Finset.sum_le_sum ?_
              intro i _
              refine Finset.sum_le_sum ?_
              intro j _
              rw [abs_mul, abs_mul]
              have h1 : |u i| * |u j| ≤ 1 :=
                mul_le_one₀ (hu i) (abs_nonneg _) (hu j)
              have h2 : 0 ≤ |A i j| := abs_nonneg _
              calc
                |A i j| * (|u i| * |u j|) ≤ |A i j| * 1 :=
                  mul_le_mul_of_nonneg_left h1 h2
                _ = |A i j| := mul_one _
      _ = B := rfl
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hqbound 2
  simpa [sq_abs] using hpow

lemma integral_sphere_quad_sq {p : ℕ} (hp : 0 < p) (A : Mat p p)
    (hA : transp A = A) :
    (∫ u : Vec p, (dot u (mv A u)) ^ 2 ∂sphereMeasure p) =
      (((matTrace A) ^ 2 + 2 * matTrace (A * A)) /
        ((p : ℝ) * ((p : ℝ) + 2))) := by
  have hHerm : A.IsHermitian := isHermitian_of_transp hA
  let Q : Mat p p := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let l : Fin p → ℝ := hHerm.eigenvalues
  let D : Mat p p := Matrix.diagonal l
  have hQ : transp Q * Q = 1 := eigenvectorUnitary_orth A hHerm
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hHerm
  have hspec : A = conjMat (transp Q) D := by
    dsimp [Q, D, l, conjMat]
    simpa [transp] using spectral_eq A hHerm
  have hQt : transp (transp Q) * transp Q = 1 := by
    simpa [transp] using hQr
  let O : Mat p p := transp Q
  have hO : transp O * O = 1 := hQt
  have hchange : (∫ u : Vec p, (dot u (mv A u)) ^ 2 ∂sphereMeasure p) =
      ∫ u : Vec p, (dot (mv O u) (mv D (mv O u))) ^ 2 ∂sphereMeasure p := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro u
    rw [hspec]
    exact congrArg (fun x => x ^ 2) (quad_conjMat O D u)
  rw [hchange]
  have hint_old : Integrable (fun u : Vec p => (dot u (mv D u)) ^ 2) (sphereMeasure p) :=
    sphere_ae_integrable_quad_sq hp D
  have hinv := integral_sphere_comp_orth O hO hint_old
  rw [hinv]
  have hdiag : (fun u : Vec p => dot u (mv D u)) = fun u => ∑ i : Fin p, l i * (u i) ^ 2 := by
    funext u
    simp only [dot, dotProduct, mv, Matrix.mulVec, D, Matrix.diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [hij]
    · intro hi; simp at hi
  have hsquare : (fun u : Vec p => (dot u (mv D u)) ^ 2) =
      fun u => ∑ i : Fin p, ∑ j : Fin p, l i * l j * (u i ^ 2 * u j ^ 2) := by
    funext u
    have hdiag_u : dot u (mv D u) = ∑ i : Fin p, l i * (u i) ^ 2 := congr_fun hdiag u
    rw [hdiag_u]
    simp only [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hsquare]
  have hint : ∀ i j : Fin p, Integrable
      (fun u : Vec p => l i * l j * (u i ^ 2 * u j ^ 2)) (sphereMeasure p) :=
    fun i j => (sphere_ae_integrable_sq_mul_sq p hp i j).const_mul (l i * l j)
  rw [integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hint i j))]
  have hinner_int : ∀ i : Fin p,
      (∫ u : Vec p, ∑ j : Fin p, l i * l j * (u i ^ 2 * u j ^ 2) ∂sphereMeasure p) =
        ∑ j : Fin p, l i * l j * (if i = j then 3 / ((p : ℝ) * ((p : ℝ) + 2))
          else 1 / ((p : ℝ) * ((p : ℝ) + 2))) := by
    intro i
    rw [integral_finset_sum Finset.univ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hfun : (fun u : Vec p => u i ^ 2 * u i ^ 2) = fun u => u i ^ 4 := by
        funext u; ring
      rw [hfun, integral_sphere_coord_four hp i]
    · rw [if_neg hij]
      exact congrArg (fun x => l i * l j * x) (integral_sphere_sq_mul_sq hp hij)
  simp_rw [hinner_int]
  let S1 : ℝ := ∑ i : Fin p, l i
  let S2 : ℝ := ∑ i : Fin p, (l i) ^ 2
  have hpden : ((p : ℝ) * ((p : ℝ) + 2)) ≠ 0 := by
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    positivity
  have hsum : (∑ i : Fin p, ∑ j : Fin p,
      l i * l j * (if i = j then 3 / ((p : ℝ) * ((p : ℝ) + 2))
        else 1 / ((p : ℝ) * ((p : ℝ) + 2)))) =
      (S1 ^ 2 + 2 * S2) / ((p : ℝ) * ((p : ℝ) + 2)) := by
    have hsplit : ∀ i j : Fin p,
        l i * l j * (if i = j then 3 / ((p : ℝ) * ((p : ℝ) + 2))
          else 1 / ((p : ℝ) * ((p : ℝ) + 2))) =
        l i * l j / ((p : ℝ) * ((p : ℝ) + 2)) +
          (if i = j then 2 * (l i * l j) / ((p : ℝ) * ((p : ℝ) + 2)) else 0) := by
      intro i j
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin p, ∑ j : Fin p,
        l i * l j / ((p : ℝ) * ((p : ℝ) + 2))) =
        S1 ^ 2 / ((p : ℝ) * ((p : ℝ) + 2)) := by
      calc
        (∑ i : Fin p, ∑ j : Fin p, l i * l j / ((p : ℝ) * ((p : ℝ) + 2)))
            = (∑ i : Fin p, ∑ j : Fin p, l i * l j) /
                ((p : ℝ) * ((p : ℝ) + 2)) := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  rw [Finset.sum_div]
        _ = S1 ^ 2 / ((p : ℝ) * ((p : ℝ) + 2)) := by
                  dsimp [S1]; rw [sq, Finset.sum_mul_sum]
    have h2i : ∀ i : Fin p,
        (∑ j : Fin p, (if i = j then 2 * (l i * l j) / ((p : ℝ) * ((p : ℝ) + 2)) else 0)) =
          2 * (l i) ^ 2 / ((p : ℝ) * ((p : ℝ) + 2)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
      · intro hi; simp at hi
    have h2 : (∑ i : Fin p, ∑ j : Fin p,
        (if i = j then 2 * (l i * l j) / ((p : ℝ) * ((p : ℝ) + 2)) else 0)) =
        2 * S2 / ((p : ℝ) * ((p : ℝ) + 2)) := by
      simp_rw [h2i]
      rw [← Finset.sum_div]
      congr 1
      dsimp [S2]
      rw [Finset.mul_sum]
    rw [h1, h2]
    ring
  rw [hsum]
  dsimp [l, S1, S2]
  rw [matTrace_spectral A hHerm, matTrace_sq_spectral A hHerm]

open Basic SpectralTools WishartTools

noncomputable def transposeMulVecLin {m n : ℕ} (q : Vec m) :
    (Fin m → Vec n) →ₗ[ℝ] Vec n where
  toFun E := fun j => ∑ i : Fin m, E i j * q i
  map_add' E F := by
    ext j
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_mul]
  map_smul' c E := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

noncomputable def transposeMulVecCLM {m n : ℕ} (q : Vec m) :
    (Fin m → Vec n) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap (transposeMulVecLin q)

lemma transposeMulVecCLM_apply {m n : ℕ} (q : Vec m) (E : Fin m → Vec n) :
    transposeMulVecCLM q E = mv (transp E) q := by
  ext j
  simp [transposeMulVecCLM, transposeMulVecLin, mv, transp, Matrix.mulVec, dot, dotProduct]

noncomputable def scaleVecCLM (n : ℕ) (s : ℝ) : Vec n →L[ℝ] Vec n :=
  s • ContinuousLinearMap.id ℝ (Vec n)

@[simp] lemma scaleVecCLM_apply (n : ℕ) (s : ℝ) (x : Vec n) :
    scaleVecCLM n s x = s • x := rfl

lemma matrixDot_vecMulVec_self {m n : ℕ} (q : Vec m) (s : Vec n) :
    matrixDot (Matrix.vecMulVec q s) (Matrix.vecMulVec q s) = dot q q * dot s s := by
  simp only [matrixDot, Matrix.vecMulVec, dot, dotProduct]
  calc
    (∑ i : Fin m, ∑ j : Fin n, (q i * s j) * (q i * s j))
        = ∑ i : Fin m, ∑ j : Fin n, (q i ^ 2) * (s j ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
    _ = (∑ i : Fin m, q i ^ 2) * (∑ j : Fin n, s j ^ 2) := by
            rw [Finset.sum_mul_sum]
    _ = (∑ i : Fin m, q i * q i) * (∑ j : Fin n, s j * s j) := by
            congr 1 <;> refine Finset.sum_congr rfl ?_ <;> intro x _ <;> ring

lemma integral_stdNormalMatrix_cexp_transpose_mulVec {m n : ℕ}
    (q : Vec m) (L : StrongDual ℝ (Vec n)) :
    (∫ E : Fin m → Vec n,
      Complex.exp (Complex.I * ((L (mv (transp E) q) : ℝ) : ℂ)) ∂stdNormalMatrix m n) =
      Complex.exp (-(((dot q q * dot (fun j => L (evec j)) (fun j => L (evec j)) : ℝ) : ℂ)) / 2) := by
  let s : Vec n := fun j => L (evec j)
  let A : Mat m n := Matrix.vecMulVec q s
  have hfun : (fun E : Fin m → Vec n =>
      Complex.exp (Complex.I * ((L (mv (transp E) q) : ℝ) : ℂ))) =
      fun E => Complex.exp (Complex.I * ((matrixDot A E : ℝ) : ℂ)) := by
    funext E
    congr 2
    have hLv : L (mv (transp E) q) = matrixDot A E := by
      have hbasis : mv (transp E) q = ∑ j : Fin n, (mv (transp E) q j) • evec j := by
        ext j
        simp [evec, Finset.sum_apply, Pi.single_apply]
      calc
        L (mv (transp E) q)
            = L (∑ j : Fin n, (mv (transp E) q j) • evec j) := congrArg L hbasis
        _ = ∑ j : Fin n, (mv (transp E) q j) * L (evec j) := by
            rw [map_sum]
            refine Finset.sum_congr rfl ?_
            intro j _
            simpa using L.map_smul (mv (transp E) q j) (evec j)
        _ = ∑ j : Fin n, (∑ i : Fin m, E i j * q i) * s j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [mv, transp, Matrix.mulVec]
            rfl
        _ = ∑ j : Fin n, ∑ i : Fin m, (q i * s j) * E i j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
        _ = ∑ i : Fin m, ∑ j : Fin n, (q i * s j) * E i j := by
            rw [Finset.sum_comm]
        _ = matrixDot A E := by
            rfl
    exact congrArg (fun x : ℝ => (x : ℂ)) hLv
  rw [hfun, integral_stdNormalMatrix_cexp_matrixDot A]
  have hAA : matrixDot A A = dot q q * dot s s := by
    simpa [A] using matrixDot_vecMulVec_self q s
  rw [hAA]

lemma stdNormalMatrix_transpose_mulVec_law {m n : ℕ} (q : Vec m) :
    (stdNormalMatrix m n).map (transposeMulVecCLM q) =
      (stdNormalVec n).map (scaleVecCLM n (Real.sqrt (dot q q))) := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_map, charFunDual_map]
  change (∫ E : Fin m → Vec n,
      Complex.exp (((L (transposeMulVecCLM q E) : ℝ) : ℂ) * Complex.I) ∂stdNormalMatrix m n) =
    ∫ x : Vec n,
      Complex.exp (((L (scaleVecCLM n (Real.sqrt (dot q q)) x) : ℝ) : ℂ) * Complex.I)
        ∂stdNormalVec n
  have hleft : (∫ E : Fin m → Vec n,
      Complex.exp (((L (transposeMulVecCLM q E) : ℝ) : ℂ) * Complex.I) ∂stdNormalMatrix m n) =
      Complex.exp (-(((dot q q * dot (fun j => L (evec j)) (fun j => L (evec j)) : ℝ) : ℂ)) / 2) := by
    have hfun : (fun E : Fin m → Vec n =>
        Complex.exp (((L (transposeMulVecCLM q E) : ℝ) : ℂ) * Complex.I)) =
        fun E => Complex.exp (Complex.I * ((L (mv (transp E) q) : ℝ) : ℂ)) := by
      funext E
      rw [transposeMulVecCLM_apply]
      congr 1
      ring
    rw [hfun]
    exact integral_stdNormalMatrix_cexp_transpose_mulVec q L
  have hright : (∫ x : Vec n,
      Complex.exp (((L (scaleVecCLM n (Real.sqrt (dot q q)) x) : ℝ) : ℂ) * Complex.I)
        ∂stdNormalVec n) =
      Complex.exp (-(((dot q q * dot (fun j => L (evec j)) (fun j => L (evec j)) : ℝ) : ℂ)) / 2) := by
    have hchar : (∫ x : Vec n,
        Complex.exp (((L (scaleVecCLM n (Real.sqrt (dot q q)) x) : ℝ) : ℂ) * Complex.I)
          ∂stdNormalVec n) =
        charFunDual (stdNormalVec n) (L.comp (scaleVecCLM n (Real.sqrt (dot q q)))) := by
      rw [charFunDual_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro x
      rfl
    rw [hchar, charFunDual_stdNormalVec]
    congr 2
    have hcomp : L.comp (scaleVecCLM n (Real.sqrt (dot q q))) =
        (Real.sqrt (dot q q)) • L := by
      ext x
      simp [scaleVecCLM]
    have hdot : dot (fun j => (L.comp (scaleVecCLM n (Real.sqrt (dot q q)))) (evec j))
        (fun j => (L.comp (scaleVecCLM n (Real.sqrt (dot q q)))) (evec j)) =
        dot q q * dot (fun j => L (evec j)) (fun j => L (evec j)) := by
      rw [hcomp]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt (dot q q) ^ 2 = dot q q :=
        Real.sq_sqrt (WishartTools.nrm2_nonneg q)
      calc
        dot (fun j : Fin n => Real.sqrt (dot q q) * L (evec j))
            (fun j : Fin n => Real.sqrt (dot q q) * L (evec j))
            = ∑ j : Fin n,
                (Real.sqrt (dot q q) * L (evec j)) *
                  (Real.sqrt (dot q q) * L (evec j)) := rfl
        _ = (Real.sqrt (dot q q) ^ 2) *
              ∑ j : Fin n, L (evec j) * L (evec j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j _
                ring
        _ = dot q q * ∑ j : Fin n, L (evec j) * L (evec j) := by rw [hsq]
        _ = dot q q * dot (fun j : Fin n => L (evec j))
              (fun j : Fin n => L (evec j)) := rfl
    rw [hdot]
  rw [hleft, hright]

open Basic SpectralTools WishartTools

lemma integral_stdNormalVec_comp_orth {p : ℕ} (O : Mat p p) (hO : transp O * O = 1)
    {f : Vec p → ℝ} (hf : Measurable f) :
    (∫ x, f (mv O x) ∂stdNormalVec p) = ∫ x, f x ∂stdNormalVec p := by
  have hmap := stdNormalVec_orth_invariant O hO
  have hg : AEMeasurable (vecOrthCLM O) (stdNormalVec p) :=
    (vecOrthCLM O).measurable.aemeasurable
  have hfm : AEStronglyMeasurable f ((stdNormalVec p).map (vecOrthCLM O)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable
  have hchange := integral_map hg hfm
  calc
    (∫ x, f (mv O x) ∂stdNormalVec p)
        = ∫ x, f (vecOrthCLM O x) ∂stdNormalVec p := rfl
    _ = ∫ y, f y ∂(stdNormalVec p).map (vecOrthCLM O) := hchange.symm
    _ = ∫ y, f y ∂stdNormalVec p := by rw [hmap]

lemma integrable_diag_quad {p : ℕ} (l : Fin p → ℝ) :
    Integrable (fun x : Vec p => dot x (mv (Matrix.diagonal l) x)) (stdNormalVec p) := by
  have hfun : (fun x : Vec p => dot x (mv (Matrix.diagonal l) x)) =
      fun x => ∑ i : Fin p, l i * (x i) ^ 2 := by
    funext x
    simp only [dot, dotProduct, mv, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [hij]
    · intro hi; simp at hi
  rw [hfun]
  exact integrable_finset_sum Finset.univ (fun i _ =>
    (FiniteCenterInternal.integrable_coord_sq i).const_mul (l i))

lemma integrable_stdNormalVec_quad {p : ℕ} (A : Mat p p) (hA : transp A = A) :
    Integrable (fun x : Vec p => dot x (mv A x)) (stdNormalVec p) := by
  have hHerm : A.IsHermitian := isHermitian_of_transp hA
  let Q : Mat p p := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let D : Mat p p := Matrix.diagonal (hHerm.eigenvalues)
  let O : Mat p p := transp Q
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hHerm
  have hO : transp O * O = 1 := by simpa [O, transp] using hQr
  have hspec : A = conjMat O D := by
    dsimp [O, D, Q, conjMat]
    simpa [transp] using spectral_eq A hHerm
  have hdiag : Integrable (fun x : Vec p => dot x (mv D x)) (stdNormalVec p) := by
    simpa [D] using integrable_diag_quad hHerm.eigenvalues
  have hcomp : Integrable (fun x : Vec p => dot (mv O x) (mv D (mv O x))) (stdNormalVec p) := by
    have hmap_int : Integrable (fun x : Vec p => dot x (mv D x))
        ((stdNormalVec p).map (vecOrthCLM O)) := by
      rw [stdNormalVec_orth_invariant O hO]
      exact hdiag
    have h := hmap_int.comp_measurable (vecOrthCLM O).measurable
    have hfun : (fun x : Vec p => dot ((vecOrthCLM O) x) (mv D ((vecOrthCLM O) x))) =
        fun x : Vec p => dot (mv O x) (mv D (mv O x)) := by
      funext x
      rfl
    rw [← hfun]
    exact h
  refine hcomp.congr (Filter.Eventually.of_forall ?_)
  intro x
  rw [hspec]
  exact (quad_conjMat O D x).symm

lemma integral_stdNormalVec_quad {p : ℕ} (A : Mat p p) (hA : transp A = A) :
    (∫ x : Vec p, dot x (mv A x) ∂stdNormalVec p) = matTrace A := by
  have hHerm : A.IsHermitian := isHermitian_of_transp hA
  let Q : Mat p p := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let l : Fin p → ℝ := hHerm.eigenvalues
  let D : Mat p p := Matrix.diagonal l
  let O : Mat p p := transp Q
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hHerm
  have hO : transp O * O = 1 := by simpa [O, transp] using hQr
  have hspec : A = conjMat O D := by
    dsimp [O, D, l, Q, conjMat]
    simpa [transp] using spectral_eq A hHerm
  have hdiag_meas : Measurable (fun x : Vec p => dot x (mv D x)) := by
    have hfun : (fun x : Vec p => dot x (mv D x)) = fun x => ∑ i : Fin p, l i * (x i) ^ 2 := by
      funext x
      simp only [dot, dotProduct, mv, Matrix.mulVec, D, Matrix.diagonal, Matrix.of_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
      · intro hi; simp at hi
    rw [hfun]
    fun_prop
  have hchange : (∫ x : Vec p, dot x (mv A x) ∂stdNormalVec p) =
      ∫ x : Vec p, dot x (mv D x) ∂stdNormalVec p := by
    have hcongr : (fun x : Vec p => dot x (mv A x)) =
        fun x => dot (mv O x) (mv D (mv O x)) := by
      funext x
      rw [hspec]
      exact quad_conjMat O D x
    rw [hcongr]
    exact integral_stdNormalVec_comp_orth O hO hdiag_meas
  rw [hchange]
  have hdiag : (fun x : Vec p => dot x (mv D x)) = fun x => ∑ i : Fin p, l i * (x i) ^ 2 := by
    funext x
    simp only [dot, dotProduct, mv, Matrix.mulVec, D, Matrix.diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [hij]
    · intro hi; simp at hi
  rw [hdiag]
  have hint : ∀ i : Fin p, Integrable (fun x : Vec p => l i * (x i) ^ 2) (stdNormalVec p) :=
    fun i => (FiniteCenterInternal.integrable_coord_sq i).const_mul (l i)
  rw [integral_finset_sum Finset.univ (fun i _ => hint i)]
  simp_rw [integral_const_mul]
  have hcoord : ∀ i : Fin p, (∫ x : Vec p, (x i) ^ 2 ∂stdNormalVec p) = 1 := by
    intro i
    simpa [stdNormalVec] using FiniteCenterInternal.integral_coord_sq i
  simp_rw [hcoord]
  simp [l]
  exact (matTrace_spectral A hHerm).symm

lemma integral_stdNormalVec_quad_sq {p : ℕ} (A : Mat p p) (hA : transp A = A) :
    (∫ x : Vec p, (dot x (mv A x)) ^ 2 ∂stdNormalVec p) =
      (matTrace A) ^ 2 + 2 * matTrace (A * A) := by
  have hHerm : A.IsHermitian := isHermitian_of_transp hA
  let Q : Mat p p := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let l : Fin p → ℝ := hHerm.eigenvalues
  let D : Mat p p := Matrix.diagonal l
  let O : Mat p p := transp Q
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hHerm
  have hO : transp O * O = 1 := by simpa [O, transp] using hQr
  have hspec : A = conjMat O D := by
    dsimp [O, D, l, Q, conjMat]
    simpa [transp] using spectral_eq A hHerm
  have hdiag : (fun x : Vec p => dot x (mv D x)) = fun x => ∑ i : Fin p, l i * (x i) ^ 2 := by
    funext x
    simp only [dot, dotProduct, mv, Matrix.mulVec, D, Matrix.diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [hij]
    · intro hi; simp at hi
  have hdiag_meas : Measurable (fun x : Vec p => (dot x (mv D x)) ^ 2) := by
    have hfun : (fun x : Vec p => (dot x (mv D x)) ^ 2) =
        fun x => (∑ i : Fin p, l i * (x i) ^ 2) ^ 2 := by
      funext x; rw [congr_fun hdiag x]
    rw [hfun]
    fun_prop
  have hchange : (∫ x : Vec p, (dot x (mv A x)) ^ 2 ∂stdNormalVec p) =
      ∫ x : Vec p, (dot x (mv D x)) ^ 2 ∂stdNormalVec p := by
    have hcongr : (fun x : Vec p => (dot x (mv A x)) ^ 2) =
        fun x => (dot (mv O x) (mv D (mv O x))) ^ 2 := by
      funext x
      rw [hspec]
      exact congrArg (fun t => t ^ 2) (quad_conjMat O D x)
    rw [hcongr]
    exact integral_stdNormalVec_comp_orth O hO hdiag_meas
  rw [hchange]
  have hsquare : (fun x : Vec p => (dot x (mv D x)) ^ 2) =
      fun x => ∑ i : Fin p, ∑ j : Fin p, l i * l j * (x i ^ 2 * x j ^ 2) := by
    funext x
    rw [congr_fun hdiag x]
    simp only [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hsquare]
  have hint : ∀ i j : Fin p, Integrable
      (fun x : Vec p => l i * l j * (x i ^ 2 * x j ^ 2)) (stdNormalVec p) := by
    intro i j
    have h := FiniteCenterInternal.integrable_coord_sq_mul i j
    simpa [stdNormalVec] using h.const_mul (l i * l j)
  rw [integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => hint i j))]
  have hinner : ∀ i : Fin p,
      (∫ x : Vec p, ∑ j : Fin p, l i * l j * (x i ^ 2 * x j ^ 2) ∂stdNormalVec p) =
        ∑ j : Fin p, l i * l j * (if i = j then (3 : ℝ) else 1) := by
    intro i
    rw [integral_finset_sum Finset.univ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [integral_const_mul]
    have hcoord := FiniteCenterInternal.integral_coord_sq_mul i j
    have hcoord' : (∫ x : Vec p, x i ^ 2 * x j ^ 2 ∂stdNormalVec p) =
        if i = j then (3 : ℝ) else 1 := by
      simpa [stdNormalVec] using hcoord
    rw [hcoord']
  simp_rw [hinner]
  have hsum : (∑ i : Fin p, ∑ j : Fin p, l i * l j * (if i = j then (3 : ℝ) else 1)) =
      (∑ i : Fin p, l i) ^ 2 + 2 * ∑ i : Fin p, (l i) ^ 2 := by
    have hsplit : ∀ i j : Fin p,
        l i * l j * (if i = j then (3 : ℝ) else 1) =
          l i * l j + (if i = j then 2 * (l i * l j) else 0) := by
      intro i j
      split_ifs with hij <;> subst_vars <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin p, ∑ j : Fin p, l i * l j) = (∑ i : Fin p, l i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have h2i : ∀ i : Fin p,
        (∑ j : Fin p, (if i = j then 2 * (l i * l j) else 0)) =
          2 * (l i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
      · intro hi; simp at hi
    simp_rw [h2i]
    rw [h1]
    rw [← Finset.mul_sum]
  rw [hsum]
  dsimp [l]
  rw [matTrace_spectral A hHerm, matTrace_sq_spectral A hHerm]

lemma integral_stdNormalMatrix_transpose_mulVec_quad {m n : ℕ}
    (q : Vec m) (A : Mat n n) (hA : transp A = A) :
    (∫ E : Fin m → Vec n,
      dot (mv (transp E) q) (mv A (mv (transp E) q)) ∂stdNormalMatrix m n) =
      (dot q q) * matTrace A := by
  let T := transposeMulVecCLM (m := m) (n := n) q
  let s := Real.sqrt (dot q q)
  let f : Vec n → ℝ := fun x => dot x (mv A x)
  have hT : AEMeasurable T (stdNormalMatrix m n) := T.continuous.measurable.aemeasurable
  have hfm : AEStronglyMeasurable f ((stdNormalMatrix m n).map T) := by
    have hcont : Continuous (fun x : Vec n => dot x (mv A x)) := by fun_prop
    exact hcont.measurable.aestronglyMeasurable
  calc
    (∫ E : Fin m → Vec n,
        dot (mv (transp E) q) (mv A (mv (transp E) q)) ∂stdNormalMatrix m n)
        = ∫ y : Vec n, f y ∂((stdNormalMatrix m n).map T) := by
            rw [integral_map hT hfm]
            rfl
    _ = ∫ y : Vec n, f y ∂((stdNormalVec n).map (scaleVecCLM n s)) := by
            rw [stdNormalMatrix_transpose_mulVec_law q]
    _ = ∫ x : Vec n, f (s • x) ∂stdNormalVec n := by
            have hs : AEMeasurable (scaleVecCLM n s) (stdNormalVec n) :=
              (scaleVecCLM n s).continuous.measurable.aemeasurable
            have hfs : AEStronglyMeasurable f
                ((stdNormalVec n).map (scaleVecCLM n s)) := by
              have hcont : Continuous (fun x : Vec n => dot x (mv A x)) := by fun_prop
              exact hcont.measurable.aestronglyMeasurable
            exact integral_map hs hfs
    _ = (dot q q) * ∫ x : Vec n, f x ∂stdNormalVec n := by
            have hscale : ∀ x : Vec n, f (s • x) = (dot q q) * f x := by
              intro x
              dsimp [f]
              have hmv : mv A (s • x) = s • mv A x := by
                simpa [mv] using Matrix.mulVec_smul A s x
              rw [hmv, Basic.dot_smul_left, Basic.dot_smul_right]
              have hsq : s ^ 2 = dot q q := Real.sq_sqrt (WishartTools.nrm2_nonneg q)
              rw [← hsq]
              ring
            simp_rw [hscale, integral_const_mul]
    _ = (dot q q) * matTrace A := by rw [integral_stdNormalVec_quad A hA]

lemma integral_stdNormalMatrix_transpose_mulVec_quad_sq {m n : ℕ}
    (q : Vec m) (A : Mat n n) (hA : transp A = A) :
    (∫ E : Fin m → Vec n,
      (dot (mv (transp E) q) (mv A (mv (transp E) q))) ^ 2 ∂stdNormalMatrix m n) =
      (dot q q) ^ 2 * ((matTrace A) ^ 2 + 2 * matTrace (A * A)) := by
  let T := transposeMulVecCLM (m := m) (n := n) q
  let s := Real.sqrt (dot q q)
  let f : Vec n → ℝ := fun x => (dot x (mv A x)) ^ 2
  have hT : AEMeasurable T (stdNormalMatrix m n) := T.continuous.measurable.aemeasurable
  have hfm : AEStronglyMeasurable f ((stdNormalMatrix m n).map T) := by
    have hcont : Continuous (fun x : Vec n => (dot x (mv A x)) ^ 2) := by fun_prop
    exact hcont.measurable.aestronglyMeasurable
  calc
    (∫ E : Fin m → Vec n,
        (dot (mv (transp E) q) (mv A (mv (transp E) q))) ^ 2 ∂stdNormalMatrix m n)
        = ∫ y : Vec n, f y ∂((stdNormalMatrix m n).map T) := by
            rw [integral_map hT hfm]
            rfl
    _ = ∫ y : Vec n, f y ∂((stdNormalVec n).map (scaleVecCLM n s)) := by
            rw [stdNormalMatrix_transpose_mulVec_law q]
    _ = ∫ x : Vec n, f (s • x) ∂stdNormalVec n := by
            have hs : AEMeasurable (scaleVecCLM n s) (stdNormalVec n) :=
              (scaleVecCLM n s).continuous.measurable.aemeasurable
            have hfs : AEStronglyMeasurable f
                ((stdNormalVec n).map (scaleVecCLM n s)) := by
              have hcont : Continuous (fun x : Vec n => (dot x (mv A x)) ^ 2) := by fun_prop
              exact hcont.measurable.aestronglyMeasurable
            exact integral_map hs hfs
    _ = (dot q q) ^ 2 * ∫ x : Vec n, f x ∂stdNormalVec n := by
            have hscale : ∀ x : Vec n, f (s • x) = (dot q q) ^ 2 * f x := by
              intro x
              dsimp [f]
              have hq : (dot (s • x) (mv A (s • x))) = (s ^ 2) * dot x (mv A x) := by
                have hmv : mv A (s • x) = s • mv A x := by
                  simpa [mv] using Matrix.mulVec_smul A s x
                rw [hmv, Basic.dot_smul_left, Basic.dot_smul_right]
                ring
              rw [hq]
              have hsq : s ^ 2 = dot q q := Real.sq_sqrt (WishartTools.nrm2_nonneg q)
              rw [hsq]
              ring
            simp_rw [hscale, integral_const_mul]
    _ = (dot q q) ^ 2 * ((matTrace A) ^ 2 + 2 * matTrace (A * A)) := by
            rw [integral_stdNormalVec_quad_sq A hA]

lemma integral_stdNormalMatrix_transpose_mulVec_bilinear_sq {m n : ℕ}
    (q : Vec m) (v : Vec n) :
    (∫ E : Fin m → Vec n,
      (dot v (mv (transp E) q)) ^ 2 ∂stdNormalMatrix m n) =
      (dot q q) * (dot v v) := by
  let A : Mat n n := vecOuter v
  have hA : transp A = A := transp_vecOuter v
  have hfun : (fun E : Fin m → Vec n =>
      (dot v (mv (transp E) q)) ^ 2) =
      fun E => dot (mv (transp E) q) (mv A (mv (transp E) q)) := by
    funext E
    dsimp [A]
    rw [vecOuter_mulVec, Basic.dot_smul_right, Basic.dot_comm]
    ring
  rw [hfun]
  change (∫ E : Fin m → Vec n,
    dot (mv (transp E) q) (mv A (mv (transp E) q)) ∂stdNormalMatrix m n) = _
  rw [integral_stdNormalMatrix_transpose_mulVec_quad (m := m) (n := n) q A hA]
  have htr : matTrace A = dot v v := by
    simp [A, matTrace, vecOuter, Matrix.vecMulVec, dot, dotProduct]
  rw [htr]


end WishartMoments
open Classical
namespace WishartMatrix

open Basic SpectralTools WishartTools
open HDLinearMediation.WishartMoments

variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def gramMat {m p : ℕ} (E : Fin m → Vec p) : Mat p p :=
  let E' : Mat m p := E
  transp E' * E'

noncomputable def scaleGramBy (m : ℕ) {n p : ℕ} (E : Mat n p) : Mat p p :=
  ((m : ℝ)⁻¹) • gramMat E

noncomputable def scaledGram {m p : ℕ} (E : Fin m → Vec p) : Mat p p :=
  scaleGramBy m E

lemma projPerp_trace {n d : ℕ} (B : Mat n (d + 1)) (hB : rankFull B)
    (hnd : d + 1 ≤ n) :
    matTrace (ProjPerp B) = (n : ℝ) - ((d + 1 : ℕ) : ℝ) := by
  let G : Mat (d + 1) (d + 1) := transp B * B
  have hGinv_mul : matInv G * G = 1 := by
    have h := Basic.e1_rank_inv_l B hB
    simpa [G] using h
  have hPtrace : matTrace (ProjPerp B) =
      (n : ℝ) - matTrace (B * matInv G * transp B) := by
    simp [ProjPerp, Iden, G, matTrace_sub, matTrace_one]
  have hprojectionTrace : matTrace (B * matInv G * transp B) = ((d + 1 : ℕ) : ℝ) := by
    change Matrix.trace (B * matInv G * transp B) = ((d + 1 : ℕ) : ℝ)
    calc
      Matrix.trace (B * matInv G * transp B)
          = Matrix.trace (B * (matInv G * transp B)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((matInv G * transp B) * B) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (matInv G * (transp B * B)) := by
            congr 1
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (matInv G * G) := by rfl
      _ = Matrix.trace (1 : Mat (d + 1) (d + 1)) := by rw [hGinv_mul]
      _ = ((d + 1 : ℕ) : ℝ) := by simp [Matrix.trace]
  rw [hPtrace, hprojectionTrace]

lemma projPerp_eigenvalue_zero_or_one {n d : ℕ} (B : Mat n (d + 1)) (hB : rankFull B)
    (i : Fin n) :
    let hHerm : (ProjPerp B).IsHermitian :=
      isHermitian_of_transp (projPerp_symm B hB)
    let lam := Matrix.IsHermitian.eigenvalues hHerm
    lam i = 0 ∨ lam i = 1 := by
  intro hHerm lam
  let P : Mat n n := ProjPerp B
  let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let q : Vec n := mv Q (evec i)
  have hQorth : transp Q * Q = 1 := eigenvectorUnitary_orth P hHerm
  have hQright : Q * transp Q = 1 := eigenvectorUnitary_right_orth P hHerm
  have hqnorm : dot q q = 1 := by
    have hO : transp (transp Q) * transp Q = 1 := by simpa [transp] using hQright
    have h := nrm2_mv_transp_mul (p := n) (O := transp Q) hO (evec i)
    have h' : dot q q = dot (evec i) (evec i) := by simpa [q] using h
    rw [h']
    simpa [evec] using Basic.evec_dot i (evec i)
  have hq : mv P q = lam i • q := by
    have hmv := Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm i
    have hQv := Matrix.IsHermitian.eigenvectorUnitary_mulVec hHerm i
    simpa [P, Q, q, evec, hQv] using hmv
  have hPidem : P * P = P := by simpa [P] using Basic.projPerp_mul_self B hB
  have hq2 : mv P (mv P q) = lam i ^ 2 • q := by
    rw [hq]
    change P *ᵥ (lam i • q) = lam i ^ 2 • q
    rw [Matrix.mulVec_smul]
    change lam i • mv P q = lam i ^ 2 • q
    rw [hq, smul_smul]
    simp [pow_two]
  have hq2' : mv P (mv P q) = lam i • q := by
    change P *ᵥ (P *ᵥ q) = lam i • q
    rw [Matrix.mulVec_mulVec, hPidem]
    exact hq
  have hscal : lam i ^ 2 • q = lam i • q := hq2.symm.trans hq2'
  have hdot : (lam i ^ 2) * dot q q = (lam i) * dot q q := by
    calc
      (lam i ^ 2) * dot q q = dot q ((lam i ^ 2) • q) := by rw [Basic.dot_smul_right]
      _ = dot q (lam i • q) := by rw [hscal]
      _ = (lam i) * dot q q := by rw [Basic.dot_smul_right]
  rw [hqnorm] at hdot
  have hsq : lam i ^ 2 = lam i := by simpa using hdot
  have hfac : lam i * (lam i - 1) = 0 := by linarith [hsq]
  exact mul_eq_zero.mp hfac |>.imp id (fun h => by linarith)

lemma projPerp_card_ones {n d : ℕ} (B : Mat n (d + 1)) (hB : rankFull B)
    (hnd : d + 1 ≤ n) :
    let hHerm : (ProjPerp B).IsHermitian :=
      isHermitian_of_transp (projPerp_symm B hB)
    let lam := Matrix.IsHermitian.eigenvalues hHerm
    let S := Finset.univ.filter (fun i : Fin n => lam i = 1)
    S.card = n - (d + 1) := by
  intro hHerm lam S
  have htrace := projPerp_trace B hB hnd
  have hsum : (∑ i : Fin n, lam i) = (n : ℝ) - ((d + 1 : ℕ) : ℝ) := by
    rw [← matTrace_spectral (ProjPerp B) hHerm]
    simpa [matTrace] using htrace
  have hreal : (∑ i : Fin n, lam i) = (S.card : ℝ) := by
    have hlam_eq : ∀ i : Fin n, lam i = if lam i = 1 then (1 : ℝ) else 0 := by
      intro i
      have hcases : lam i = 0 ∨ lam i = 1 := by
        simpa [lam] using projPerp_eigenvalue_zero_or_one B hB i
      rcases hcases with h0 | h1
      · rw [h0]
        simp
      · rw [h1]
        simp
    calc
      (∑ i : Fin n, lam i) = ∑ i : Fin n, (if lam i = 1 then (1 : ℝ) else 0) := by
        exact Finset.sum_congr rfl (fun i _ => hlam_eq i)
      _ = ((Finset.univ.filter (fun i : Fin n => lam i = 1)).card : ℝ) := by
        simpa [S] using Finset.sum_boole (s := Finset.univ)
          (p := fun i : Fin n => lam i = 1) (R := ℝ)
  have hcast : (S.card : ℝ) = ((n - (d + 1) : ℕ) : ℝ) := by
    have hreal' : (S.card : ℝ) = ∑ i : Fin n, lam i := hreal.symm
    rw [hreal', hsum, Nat.cast_sub hnd]
  exact Nat.cast_injective hcast

noncomputable def rowSelectLin {m n p : ℕ} (idx : Fin m → Fin n) :
    (Fin n → Vec p) →ₗ[ℝ] (Fin m → Vec p) where
  toFun Y := fun i => Y (idx i)
  map_add' Y Z := by ext i j; rfl
  map_smul' a Y := by ext i j; rfl

noncomputable def rowSelectCLM {m n p : ℕ} (idx : Fin m → Fin n) :
    (Fin n → Vec p) →L[ℝ] (Fin m → Vec p) :=
  LinearMap.toContinuousLinearMap (rowSelectLin (p := p) idx)

noncomputable def basisVec {p : ℕ} (j : Fin p) : Vec p :=
  Pi.single j (1 : ℝ)

noncomputable def basisMat {m p : ℕ} (i : Fin m) (j : Fin p) : Mat m p :=
  Pi.single i (basisVec j)

lemma rowSelectCLM_apply {m n p : ℕ} (idx : Fin m → Fin n)
    (Y : Fin n → Vec p) : rowSelectCLM (p := p) idx Y = fun i => Y (idx i) := rfl

lemma stdNormalMatrix_rowSelect_law {m n p : ℕ} (idx : Fin m → Fin n)
    (hidx : Function.Injective idx) :
    (stdNormalMatrix n p).map (rowSelectCLM (p := p) idx) = stdNormalMatrix m p := by
  let T := rowSelectCLM (p := p) idx
  refine Measure.ext_of_charFunDual ?_
  ext L
  change charFunDual ((stdNormalMatrix n p).map T) L = charFunDual (stdNormalMatrix m p) L
  rw [charFunDual_map T L, charFunDual_stdNormalMatrix, charFunDual_stdNormalMatrix]
  let c : Fin m → Vec p := fun i j => L (basisMat i j)
  let g : Fin n → Vec p := fun a j =>
    if h : ∃ i : Fin m, idx i = a then c (Classical.choose h) j else 0
  have hcoeff : (fun a j => (L.comp T) (basisMat a j)) = g := by
    ext a j
    dsimp [g]
    split_ifs with h
    · let i := Classical.choose h
      have hi := Classical.choose_spec h
      have hT : T (basisMat a j) = basisMat i j := by
        ext k l
        change (basisMat a j) (idx k) l = (basisMat i j) k l
        by_cases hk : k = i
        · subst k
          rw [hi]
          simp [basisMat, basisVec]
        · have hki : idx k ≠ a := by
            intro hka
            exact hk (hidx (hka.trans hi.symm))
          simp [basisMat, basisVec, hk, hki]
      calc
        (L.comp T) (basisMat a j)
            = L (T (basisMat a j)) := rfl
        _ = L (basisMat i j) := by rw [hT]
        _ = c i j := rfl
    · have hT0 : T (basisMat a j) = 0 := by
        ext k l
        change (basisMat a j) (idx k) l = 0
        have hka : idx k ≠ a := by
          intro hk
          exact h ⟨k, hk⟩
        simp [basisMat, basisVec, hka]
      simp [hT0]
  have hcoeff' : (fun i j =>
      (L.comp T) (Pi.single i (Pi.single j (1 : ℝ)))) = g := by
    simpa [basisMat, basisVec] using hcoeff
  rw [hcoeff']
  have hsum : (∑ a : Fin n, ∑ j : Fin p, (g a j) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin p, (c i j) ^ 2 := by
    let s := Finset.univ.image idx
    have hzero : ∀ a, a ∉ s → (∑ j : Fin p, (g a j) ^ 2) = 0 := by
      intro a ha
      have hnex : ¬ ∃ i : Fin m, idx i = a := by simpa [s, Finset.mem_image] using ha
      simp [g, hnex]
    calc
      (∑ a : Fin n, ∑ j : Fin p, (g a j) ^ 2)
          = ∑ a ∈ s, ∑ j : Fin p, (g a j) ^ 2 := by
            exact (Finset.sum_subset (Finset.subset_univ s) (by
              intro a _ ha
              exact hzero a ha)).symm
      _ = ∑ i : Fin m, ∑ j : Fin p, (c i j) ^ 2 := by
            have hinj : Set.InjOn idx (↑(Finset.univ : Finset (Fin m))) := by
              intro x _ y _ hxy
              exact hidx hxy
            rw [show s = Finset.univ.image idx from rfl, Finset.sum_image hinj]
            refine Finset.sum_congr rfl ?_
            intro i _
            have hex : ∃ i' : Fin m, idx i' = idx i := ⟨i, rfl⟩
            have hchoose : Classical.choose hex = i := hidx (Classical.choose_spec hex)
            simp [g, hex, hchoose]
  have hdot : matrixDot g g = matrixDot c c := by
    simpa [matrixDot, sq] using hsum
  have hdot' : matrixDot g g =
      matrixDot (fun i j => L (Pi.single i (Pi.single j (1 : ℝ))))
        (fun i j => L (Pi.single i (Pi.single j (1 : ℝ)))) := by
    simpa [c, basisMat, basisVec] using hdot
  rw [hdot']

lemma projPerp_gram_eq_spectral {n d p : ℕ} (B : Mat n (d + 1)) (E : Mat n p)
    (hB : rankFull B)
    (hHerm : (ProjPerp B).IsHermitian) :
    let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hHerm
    let lam := Matrix.IsHermitian.eigenvalues hHerm
    let Y : Mat n p := transp Q * E
    gramMat (Ebar B E) = transp Y * Matrix.diagonal lam * Y := by
  intro Q lam Y
  have hPsymm : transp (ProjPerp B) = ProjPerp B := projPerp_symm B hB
  have hPidem : ProjPerp B * ProjPerp B = ProjPerp B := projPerp_mul_self B hB
  have hsp := spectral_eq (ProjPerp B) hHerm
  have hsp' : ProjPerp B = Q * Matrix.diagonal lam * transp Q := by
    simpa [Q, lam] using hsp
  have hY : transp Y = transp E * Q := by
    dsimp [Y]
    change (transp Q * E).transpose = transp E * Q
    simp [transp, Matrix.transpose_mul]
  have hgram1 : gramMat (Ebar B E) =
      transp E * transp (ProjPerp B) * ProjPerp B * E := by
    dsimp [gramMat, Ebar]
    change (ProjPerp B * E).transpose * (ProjPerp B * E) =
      transp E * (ProjPerp B).transpose * ProjPerp B * E
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  calc
    gramMat (Ebar B E)
        = transp E * transp (ProjPerp B) * ProjPerp B * E := hgram1
    _ = transp E * ProjPerp B * ProjPerp B * E := by rw [hPsymm]
    _ = transp E * ProjPerp B * E := by
          simp only [Matrix.mul_assoc, hPidem]
    _ = transp E * (Q * Matrix.diagonal lam * transp Q) * E := by rw [hsp']
    _ = transp Y * Matrix.diagonal lam * Y := by
          rw [hY]
          simp only [Y, Matrix.mul_assoc]

lemma diag_gram_eq_selected {n m p : ℕ} (Y : Mat n p) (lam : Fin n → ℝ)
    (hlam : ∀ i, lam i = 0 ∨ lam i = 1)
    (e : Fin m ≃ {i : Fin n // lam i = 1}) :
    transp Y * Matrix.diagonal lam * Y =
      gramMat (rowSelectCLM (p := p) (fun a : Fin m => (e a).val) Y) := by
  let idx : Fin m → Fin n := fun a => (e a).val
  let Z : Mat m p := rowSelectCLM (p := p) idx Y
  ext i j
  change (transp Y * Matrix.diagonal lam * Y) i j = (transp Z * Z) i j
  have hleft : (transp Y * Matrix.diagonal lam * Y) i j =
      ∑ a : Fin n, Y a i * lam a * Y a j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp [Matrix.diagonal, Matrix.of_apply, transp, Matrix.transpose_apply]
    · intro b _ hba
      simp [Matrix.diagonal, Matrix.of_apply, hba]
    · intro ha
      simp at ha
  have hind : (∑ a : Fin n, Y a i * lam a * Y a j) =
      ∑ a : Fin n, (if lam a = 1 then Y a i * Y a j else 0) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rcases hlam a with h0 | h1
    · simp [h0]
    · simp [h1]
  have hfilter : (∑ a : Fin n, (if lam a = 1 then Y a i * Y a j else 0)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n => lam a = 1), Y a i * Y a j := by
    symm
    exact Finset.sum_filter (s := Finset.univ) (p := fun a : Fin n => lam a = 1)
      (f := fun a => Y a i * Y a j)
  have hsub : (∑ a ∈ Finset.univ.filter (fun a : Fin n => lam a = 1), Y a i * Y a j) =
      ∑ a : {a : Fin n // lam a = 1}, Y a.val i * Y a.val j := by
    exact Finset.sum_subtype (Finset.univ.filter (fun a : Fin n => lam a = 1))
      (by intro a; simp) (fun a => Y a i * Y a j)
  let F : {a : Fin n // lam a = 1} → ℝ := fun a => Y a.val i * Y a.val j
  have heq : (∑ a : {a : Fin n // lam a = 1}, F a) = ∑ t : Fin m, F (e t) := by
    symm
    exact Equiv.sum_comp e F
  have hright : (transp Z * Z) i j = ∑ t : Fin m, Y (idx t) i * Y (idx t) j := by
    simp only [Matrix.mul_apply, transp, Matrix.transpose_apply, Z, rowSelectCLM_apply]
  calc
    (transp Y * Matrix.diagonal lam * Y) i j
        = ∑ a : Fin n, Y a i * lam a * Y a j := hleft
    _ = ∑ a : Fin n, (if lam a = 1 then Y a i * Y a j else 0) := hind
    _ = ∑ a ∈ Finset.univ.filter (fun a : Fin n => lam a = 1), Y a i * Y a j := hfilter
    _ = ∑ a : {a : Fin n // lam a = 1}, Y a.val i * Y a.val j := hsub
    _ = ∑ t : Fin m, F (e t) := heq
    _ = ∑ t : Fin m, Y (idx t) i * Y (idx t) j := rfl
    _ = (transp Z * Z) i j := hright.symm

lemma matrixOrthCLM_transp_mul {n p : ℕ} (Q : Mat n n) (E : Mat n p) :
    matrixOrthCLM (transp Q) (1 : Mat p p) E = transp Q * E := by
  ext i j
  simp [matrixOrthCLM, matrixOrthLin, Matrix.mul_apply, transp]

lemma measurable_gramMat {m p : ℕ} : Measurable (gramMat (m := m) (p := p)) := by
  have h : Measurable (fun E : Mat m p => transp E * E) :=
    MeasurableAux.measurable_mul (m := p) (n := m) (o := p)
      (MeasurableAux.measurable_transp measurable_id) measurable_id
  simpa [gramMat] using h

lemma measurable_scaleGramBy {m n p : ℕ} :
    Measurable (scaleGramBy m (n := n) (p := p)) := by
  have h : Measurable (fun E : Mat n p => ((m : ℝ)⁻¹) • gramMat E) :=
    MeasurableAux.measurable_smul
    (m := p) (n := p) (Ω := Mat n p)
    (a := fun _ : Mat n p => ((m : ℝ)⁻¹))
    (A := fun E : Mat n p => gramMat E)
    measurable_const measurable_gramMat
  simpa [scaleGramBy] using h

lemma measurable_scaledGram {m p : ℕ} : Measurable (scaledGram (m := m) (p := p)) := by
  simpa [scaledGram] using measurable_scaleGramBy (m := m) (n := m) (p := p)

lemma stdNormalMatrix_projected_gram_law {n d p : ℕ} (B : Mat n (d + 1))
    (hB : rankFull B) (hnd : d + 1 ≤ n) :
    (stdNormalMatrix n p).map (fun E : Mat n p => gramMat (Ebar B E)) =
      (stdNormalMatrix (n - (d + 1)) p).map gramMat := by
  let hHerm : (ProjPerp B).IsHermitian :=
    isHermitian_of_transp (projPerp_symm B hB)
  let Q : Mat n n := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let lam := Matrix.IsHermitian.eigenvalues hHerm
  let S := Finset.univ.filter (fun i : Fin n => lam i = 1)
  have hS : S.card = n - (d + 1) := by
    simpa [S, lam, hHerm] using projPerp_card_ones B hB hnd
  have hcard : Fintype.card {i : Fin n // lam i = 1} = n - (d + 1) := by
    rw [Fintype.card_subtype]
    simpa [S] using hS
  let e : Fin (n - (d + 1)) ≃ {i : Fin n // lam i = 1} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let idx : Fin (n - (d + 1)) → Fin n := fun a => (e a).val
  have hidx : Function.Injective idx := by
    intro a b hab
    have hsub : e a = e b := Subtype.ext hab
    exact e.injective hsub
  let Ymap : (Fin n → Vec p) →L[ℝ] (Fin n → Vec p) :=
    matrixOrthCLM (transp Q) (1 : Mat p p)
  let Zmap : (Fin n → Vec p) →L[ℝ] (Fin (n - (d + 1)) → Vec p) :=
    (rowSelectCLM (p := p) idx).comp Ymap
  have hQ' : transp (transp Q) * transp Q = 1 := by
    simpa [transp] using eigenvectorUnitary_right_orth (ProjPerp B) hHerm
  have hYlaw : (stdNormalMatrix n p).map Ymap = stdNormalMatrix n p := by
    have h := stdNormalMatrix_orth_invariant (m := n) (n := p)
      (transp Q) (1 : Mat p p) hQ' (by simp)
    simpa [Ymap] using h
  have hZlaw : (stdNormalMatrix n p).map Zmap = stdNormalMatrix (n - (d + 1)) p := by
    have hsel := stdNormalMatrix_rowSelect_law (p := p) idx hidx
    calc
      (stdNormalMatrix n p).map Zmap
          = ((stdNormalMatrix n p).map Ymap).map
              (rowSelectCLM (p := p) idx) := by
                rw [Measure.map_map]
                · rfl
                · exact (rowSelectCLM (p := p) idx).continuous.measurable
                · exact Ymap.continuous.measurable
      _ = (stdNormalMatrix n p).map (rowSelectCLM (p := p) idx) := by rw [hYlaw]
      _ = stdNormalMatrix (n - (d + 1)) p := hsel
  have hgram : (fun E : Mat n p => gramMat (Ebar B E)) =
      gramMat ∘ (fun E => rowSelectCLM (p := p) idx (Ymap E)) := by
    funext E
    change gramMat (Ebar B E) =
      gramMat (rowSelectCLM (p := p) idx (Ymap E))
    have hspec := projPerp_gram_eq_spectral B E hB hHerm
    change gramMat (Ebar B E) =
      transp (transp Q * E) * Matrix.diagonal lam * (transp Q * E) at hspec
    have hlam : ∀ i, lam i = 0 ∨ lam i = 1 := by
      intro i
      have hcases : lam i = 0 ∨ lam i = 1 := by
        simpa [lam] using projPerp_eigenvalue_zero_or_one B hB i
      exact hcases
    have hdiag := diag_gram_eq_selected (transp Q * E) lam hlam e
    have hYmapE : Ymap E = transp Q * E := by
      simpa [Ymap] using matrixOrthCLM_transp_mul Q E
    rw [hspec, hYmapE]
    exact hdiag
  have hg_meas : Measurable (fun E : Mat n p =>
      rowSelectCLM (p := p) idx (Ymap E)) :=
    (rowSelectCLM (p := p) idx).continuous.measurable.comp Ymap.continuous.measurable
  calc
    (stdNormalMatrix n p).map (fun E : Mat n p => gramMat (Ebar B E))
        = (stdNormalMatrix n p).map
            (gramMat ∘ (fun E => rowSelectCLM (p := p) idx (Ymap E))) := by rw [hgram]
    _ = ((stdNormalMatrix n p).map
            (fun E => rowSelectCLM (p := p) idx (Ymap E))).map gramMat :=
          (Measure.map_map measurable_gramMat hg_meas).symm
    _ = (stdNormalMatrix (n - (d + 1)) p).map gramMat := by
          exact congrArg (fun ν : Measure (Fin (n - (d + 1)) → Vec p) =>
            ν.map gramMat) (by simpa [Zmap] using hZlaw)

noncomputable def wishartMeasure (m p : ℕ) : Measure (Mat p p) :=
  (stdNormalMatrix m p).map scaledGram

lemma measurable_projected_scaledGram {n d p : ℕ} (B : Mat n (d + 1)) :
    Measurable (fun E : Mat n p =>
      scaleGramBy (n - (d + 1)) (Ebar B E)) := by
  have hEbar : Measurable (fun E : Mat n p => Ebar B E) := by
    have hP : Measurable (fun _ : Mat n p => ProjPerp B) := measurable_const
    simpa [Ebar] using MeasurableAux.measurable_mul hP measurable_id
  exact (measurable_scaleGramBy (m := n - (d + 1)) (n := n) (p := p)).comp hEbar

lemma map_projected_scaledGram {n d p : ℕ} (B : Mat n (d + 1))
    (hB : rankFull B) (hnd : d + 1 ≤ n) :
    (stdNormalMatrix n p).map (fun E : Mat n p =>
      scaleGramBy (n - (d + 1)) (Ebar B E)) =
      wishartMeasure (n - (d + 1)) p := by
  let g : Mat n p → Mat p p := fun E => gramMat (Ebar B E)
  let s : Mat p p → Mat p p := fun X => (((n - (d + 1) : ℕ) : ℝ)⁻¹) • X
  have hgmap : (stdNormalMatrix n p).map g =
      (stdNormalMatrix (n - (d + 1)) p).map gramMat := by
    simpa [g] using stdNormalMatrix_projected_gram_law B hB hnd
  have hgmeas : Measurable g := by
    have hEbar : Measurable (fun E : Mat n p => Ebar B E) := by
      have hP : Measurable (fun _ : Mat n p => ProjPerp B) := measurable_const
      simpa [Ebar] using MeasurableAux.measurable_mul hP measurable_id
    exact measurable_gramMat.comp hEbar
  have hsmeas : Measurable s :=
    MeasurableAux.measurable_smul (m := p) (n := p) (Ω := Mat p p)
      (a := fun _ : Mat p p => (((n - (d + 1) : ℕ) : ℝ)⁻¹))
      (A := fun X : Mat p p => X) measurable_const measurable_id
  have hcomp : (fun E : Mat n p =>
      scaleGramBy (n - (d + 1)) (Ebar B E)) = s ∘ g := by
    funext E
    simp [scaleGramBy, s, g]
  calc
    (stdNormalMatrix n p).map (fun E : Mat n p =>
        scaleGramBy (n - (d + 1)) (Ebar B E))
        = (stdNormalMatrix n p).map (s ∘ g) := by rw [hcomp]
    _ = ((stdNormalMatrix n p).map g).map s := by
          exact (Measure.map_map hsmeas hgmeas).symm
    _ = ((stdNormalMatrix (n - (d + 1)) p).map gramMat).map s := by rw [hgmap]
    _ = (stdNormalMatrix (n - (d + 1)) p).map (s ∘ gramMat) := by
          exact Measure.map_map hsmeas measurable_gramMat
    _ = wishartMeasure (n - (d + 1)) p := by rfl

lemma integral_projected_scaledGram {n d p : ℕ} (B : Mat n (d + 1))
    (hB : rankFull B) (hnd : d + 1 ≤ n)
    {F : Mat p p → ℂ} (hF : Measurable F) (hFb : ∀ X, ‖F X‖ ≤ 1) :
    (∫ E : Mat n p, F (scaleGramBy (n - (d + 1)) (Ebar B E))
        ∂stdNormalMatrix n p) =
      ∫ Z : Mat (n - (d + 1)) p, F (scaledGram Z)
        ∂stdNormalMatrix (n - (d + 1)) p := by
  let f : Mat n p → Mat p p := fun E => scaleGramBy (n - (d + 1)) (Ebar B E)
  have hf : Measurable f := measurable_projected_scaledGram B
  have hmap := map_projected_scaledGram (p := p) B hB hnd
  have hleft : (∫ E : Mat n p, F (f E) ∂stdNormalMatrix n p) =
      ∫ X : Mat p p, F X ∂((stdNormalMatrix n p).map f) := by
    exact (MeasureTheory.integral_map hf.aemeasurable hF.aestronglyMeasurable).symm
  have hright : (∫ Z : Mat (n - (d + 1)) p, F (scaledGram Z)
        ∂stdNormalMatrix (n - (d + 1)) p) =
      ∫ X : Mat p p, F X ∂((stdNormalMatrix (n - (d + 1)) p).map scaledGram) := by
    exact (MeasureTheory.integral_map measurable_scaledGram.aemeasurable
      hF.aestronglyMeasurable).symm
  rw [hleft, hmap]
  change (∫ X : Mat p p, F X ∂(wishartMeasure (n - (d + 1)) p)) =
    ∫ Z : Mat (n - (d + 1)) p, F (scaledGram Z)
      ∂stdNormalMatrix (n - (d + 1)) p
  unfold wishartMeasure
  exact hright.symm

lemma rankBaProb_eq_BLaw (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ) :
    M.rankBaProb k =
      (M.BLaw k).real {b : BData (M.P.n k) (M.P.d k) |
        rankFull (foldB 0 b)} := by
  let S : Set (Mat (M.P.n k) (M.P.d k + 1)) :=
    {B | rankFull B}
  have hS : MeasurableSet S := by
    simpa [S] using MeasurableAux.measurable_set_rankFull
      (m := M.P.n k) (n := M.P.d k + 1) measurable_id
  have hfold0 : Measurable (fun b : BData (M.P.n k) (M.P.d k) => foldB 0 b) := by
    simpa [foldB] using (measurable_fst : Measurable
      (Prod.fst : BData (M.P.n k) (M.P.d k) → Mat (M.P.n k) (M.P.d k + 1)))
  let T : Set (BData (M.P.n k) (M.P.d k)) := {b | foldB 0 b ∈ S}
  have hT : MeasurableSet T := hS.preimage hfold0
  have hBmeas : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hmap : M.μ.map (M.B k) = M.BLaw k := DataIntegral.data_law_B M hM k
  have hm : M.μ {ω | foldB 0 (M.B k ω) ∈ S} = (M.BLaw k) T := by
    have h := Measure.map_apply hBmeas hT (μ := M.μ)
    rw [hmap] at h
    exact h.symm
  have hreal : M.μ.real {ω | foldB 0 (M.B k ω) ∈ S} = (M.BLaw k).real T := by
    simpa [Measure.real] using congrArg ENNReal.toReal hm
  simpa [Model.rankBaProb, Model.rankA, Model.Ba, Model.B, T, S] using hreal

lemma model_rankA_measure_eq (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ) :
    M.μ.real {ω | M.rankA k ω} = M.rankBaProb k := rfl

lemma rn_eq_sub_of_lt {n d : ℕ} (hnd : d + 1 ≤ n) :
    n - d - 1 = n - (d + 1) := by omega

lemma integral_rankA_projected_complex (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (hnd : M.P.d k + 1 ≤ M.P.n k)
    {F : Mat (M.P.p k) (M.P.p k) → ℂ}
    (hF : Measurable F) (hFb : ∀ X, ‖F X‖ ≤ 1) :
    (∫ ω, (if M.rankA k ω then F (M.Sres k ω) else 0) ∂M.μ) =
      M.rankBaProb k •
        (∫ Z : Mat (rn M.P k) (M.P.p k), F (scaledGram Z)
          ∂stdNormalMatrix (rn M.P k) (M.P.p k)) := by
  classical
  let n := M.P.n k
  let d := M.P.d k
  let p := M.P.p k
  have hsub : rn M.P k = n - (d + 1) := by
    dsimp [n, d, rn]
    exact rn_eq_sub_of_lt hnd
  let G : RawData n p d → ℂ := fun r =>
    if rankFull (foldB 0 r.1) then
      F (scaleGramBy (n - (d + 1)) (Ebar (foldB 0 r.1) (foldE 0 r.2.1)))
    else 0
  have hfoldB0 : Measurable (fun b : BData n d => foldB 0 b) := by
    simpa [foldB] using (measurable_fst : Measurable
      (Prod.fst : BData n d → Mat n (d + 1)))
  have hfoldE0 : Measurable (fun e : EData n p => foldE 0 e) := by
    simpa [foldE] using (measurable_fst : Measurable
      (Prod.fst : EData n p → Mat n p))
  have hBraw : Measurable (fun r : RawData n p d => foldB 0 r.1) :=
    hfoldB0.comp measurable_fst
  have hDraw : Measurable (fun r : RawData n p d => foldE 0 r.2.1) :=
    hfoldE0.comp (measurable_fst.comp measurable_snd)
  have hEbarraw : Measurable (fun r : RawData n p d =>
      Ebar (foldB 0 r.1) (foldE 0 r.2.1)) :=
    DataMeasurable.measurable_Ebar hBraw hDraw
  have hscaledraw : Measurable (fun r : RawData n p d =>
      scaleGramBy (n - (d + 1)) (Ebar (foldB 0 r.1) (foldE 0 r.2.1))) :=
    (measurable_scaleGramBy (m := n - (d + 1)) (n := n) (p := p)).comp hEbarraw
  have hsetraw : MeasurableSet {r : RawData n p d | rankFull (foldB 0 r.1)} :=
    MeasurableAux.measurable_set_rankFull (m := n) (n := d + 1) hBraw
  have hGmeas : Measurable G := by
    dsimp [G]
    exact Measurable.ite hsetraw (hF.comp hscaledraw) measurable_const
  have hGbound : ∀ r, ‖G r‖ ≤ 1 := by
    intro r
    dsimp [G]
    split_ifs
    · exact hFb _
    · simp
  have horig : (∫ ω, (if M.rankA k ω then F (M.Sres k ω) else 0) ∂M.μ) =
      ∫ ω, G (M.data k ω) ∂M.μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ω
    have hS : M.Sres k ω =
        scaleGramBy (n - (d + 1))
          (Ebar (foldB 0 (M.B k ω)) (foldE 0 (M.E k ω))) := by
      simp only [Model.Sres, Model.Ba, Model.Ea, Model.B, Model.E,
        Ebar, scaleGramBy, gramMat, hsub]
    simp only [G, Model.rankA, Model.Ba, Model.B, Model.E, Model.data, hS]
  have hraw := DataIntegral.integral_raw_BED M hM k hGmeas hGbound
  have hcollapse : (∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
        G (b, (ea, eb), (da, db))
        ∂stdNormalVec n ∂stdNormalVec n
        ∂stdNormalMatrix n p ∂stdNormalMatrix n p ∂(M.BLaw k)) =
      ∫ b, ∫ ea, G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))
        ∂stdNormalMatrix n p ∂(M.BLaw k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ea
    dsimp [G]
    split_ifs
    · simp [foldE]
    · simp [foldE]
  let C : ℂ := ∫ Z : Mat (n - (d + 1)) p, F (scaledGram Z)
    ∂stdNormalMatrix (n - (d + 1)) p
  have hinner : ∀ b : BData n d, rankFull (foldB 0 b) →
      (∫ ea, G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))
        ∂stdNormalMatrix n p) = C := by
    intro b hB
    have h := integral_projected_scaledGram (p := p) (B := foldB 0 b) hB hnd hF hFb
    have h' : (∫ E : Mat n p,
        F (scaleGramBy (n - (d + 1)) (Ebar (foldB 0 b) E))
          ∂stdNormalMatrix n p) = C := by
      simpa [C] using h
    have hEq : (fun ea : Fin n → Vec p =>
        G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))) =
        (fun ea : Fin n → Vec p =>
          F (scaleGramBy (n - (d + 1)) (Ebar (foldB 0 b) ea))) := by
      funext ea
      simp [G, hB, foldE]
    rw [hEq]
    exact h'
  have hinnerite : (∫ b, ∫ ea,
        G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))
        ∂stdNormalMatrix n p ∂(M.BLaw k)) =
      ∫ b : BData n d, (if rankFull (foldB 0 b) then C else 0) ∂(M.BLaw k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro b
    dsimp only
    by_cases hB : rankFull (foldB 0 b)
    · have hEq : (fun ea : Fin n → Vec p =>
          G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))) =
          (fun ea : Fin n → Vec p =>
            F (scaleGramBy (n - (d + 1)) (Ebar (foldB 0 b) ea))) := by
        funext ea
        simp [G, hB, foldE]
      have hinnerF : (∫ ea : Fin n → Vec p,
          F (scaleGramBy (n - (d + 1)) (Ebar (foldB 0 b) ea))
            ∂stdNormalMatrix n p) = C := by
        rw [← hEq]
        exact hinner b hB
      rw [hEq]
      simpa [hB] using hinnerF
    · simp [G, hB, foldE]
  let T : Set (BData n d) := {b | rankFull (foldB 0 b)}
  have hT : MeasurableSet T :=
    MeasurableAux.measurable_set_rankFull (m := n) (n := d + 1) hfoldB0
  have hfactor : (∫ b : BData n d,
        (if rankFull (foldB 0 b) then C else 0) ∂(M.BLaw k)) =
      (M.BLaw k).real T • C := by
    let g : BData n d → ℂ := fun _ => C
    have hite : (fun b : BData n d =>
        if rankFull (foldB 0 b) then C else 0) = T.indicator g := by
      ext b
      by_cases hb : rankFull (foldB 0 b) <;> simp [T, g, hb]
    rw [hite, integral_indicator hT, setIntegral_const]
  have hrank : M.rankBaProb k = (M.BLaw k).real T := by
    simpa [T, n, d] using rankBaProb_eq_BLaw M hM k
  calc
    (∫ ω, (if M.rankA k ω then F (M.Sres k ω) else 0) ∂M.μ)
        = ∫ ω, G (M.data k ω) ∂M.μ := horig
    _ = ∫ b, ∫ ea, ∫ eb, ∫ da, ∫ db,
          G (b, (ea, eb), (da, db))
          ∂stdNormalVec n ∂stdNormalVec n
          ∂stdNormalMatrix n p ∂stdNormalMatrix n p ∂(M.BLaw k) := hraw
    _ = ∫ b, ∫ ea,
          G (b, (ea, (0 : Mat n p)), ((0 : Vec n), (0 : Vec n)))
          ∂stdNormalMatrix n p ∂(M.BLaw k) := hcollapse
    _ = ∫ b : BData n d, (if rankFull (foldB 0 b) then C else 0)
          ∂(M.BLaw k) := hinnerite
    _ = (M.BLaw k).real T • C := hfactor
    _ = M.rankBaProb k • C := by rw [hrank]
    _ = M.rankBaProb k •
          (∫ Z : Mat (rn M.P k) (M.P.p k), F (scaledGram Z)
            ∂stdNormalMatrix (rn M.P k) (M.P.p k)) := by
          rw [hsub]

lemma measure_rankA_inter_wishart (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (hnd : M.P.d k + 1 ≤ M.P.n k)
    {A : Set (Mat (M.P.p k) (M.P.p k))} (hA : MeasurableSet A) :
    M.μ.real {ω | M.rankA k ω ∧ M.Sres k ω ∈ A} =
      M.rankBaProb k * (wishartMeasure (rn M.P k) (M.P.p k)).real A := by
  classical
  let F : Mat (M.P.p k) (M.P.p k) → ℂ := A.indicator (fun _ => (1 : ℂ))
  have hF : Measurable F := measurable_const.indicator hA
  have hFb : ∀ X, ‖F X‖ ≤ 1 := by
    intro X
    by_cases hX : X ∈ A
    · simp [F, hX]
    · simp [F, hX]
  have hrankintegral := integral_rankA_projected_complex M hM k hnd hF hFb
  have hleft : (∫ ω, (if M.rankA k ω then F (M.Sres k ω) else 0) ∂M.μ) =
      ((M.μ.real {ω | M.rankA k ω ∧ M.Sres k ω ∈ A} : ℝ) : ℂ) := by
    let s : Set Ω := {ω | M.rankA k ω ∧ M.Sres k ω ∈ A}
    have hs : MeasurableSet s := by
      have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
      have hE : Measurable (M.E k) := (measurable_fst.comp measurable_snd).comp (M.data_meas k)
      have hBa : Measurable (M.Ba k) := by
        simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 hB
      have hEa : Measurable (M.Ea k) := by
        simpa [Model.Ea] using DataMeasurable.measurable_foldE 0 hE
      have hrank : MeasurableSet {ω | M.rankA k ω} := by
        simpa [Model.rankA] using MeasurableAux.measurable_set_rankFull
          (m := M.P.n k) (n := M.P.d k + 1) hBa
      have hEbar : Measurable (fun ω => Ebar (M.Ba k ω) (M.Ea k ω)) :=
        DataMeasurable.measurable_Ebar hBa hEa
      have hSres : Measurable (M.Sres k) := by
        dsimp [Model.Sres]
        have hgram : Measurable (fun ω =>
            transp (Ebar (M.Ba k ω) (M.Ea k ω)) *
              Ebar (M.Ba k ω) (M.Ea k ω)) :=
          MeasurableAux.measurable_mul (MeasurableAux.measurable_transp hEbar) hEbar
        exact MeasurableAux.measurable_smul (m := M.P.p k) (n := M.P.p k)
          (a := fun _ : Ω => ((rn M.P k : ℝ)⁻¹)) (A := fun ω =>
            transp (Ebar (M.Ba k ω) (M.Ea k ω)) *
              Ebar (M.Ba k ω) (M.Ea k ω))
          measurable_const hgram
      change MeasurableSet {ω | M.rankA k ω ∧ M.Sres k ω ∈ A}
      exact hrank.inter (hA.preimage hSres)
    have hfun : (fun ω => if M.rankA k ω then F (M.Sres k ω) else 0) =
        s.indicator (fun _ => (1 : ℂ)) := by
      funext ω
      by_cases hr : M.rankA k ω <;>
        by_cases hm : M.Sres k ω ∈ A <;> simp [s, F, hr, hm]
    rw [hfun]
    rw [MeasureTheory.integral_indicator hs, MeasureTheory.setIntegral_const]
    simp [s, Measure.real]
  have hright : (∫ Z : Mat (rn M.P k) (M.P.p k), F (scaledGram Z)
        ∂stdNormalMatrix (rn M.P k) (M.P.p k)) =
      ((wishartMeasure (rn M.P k) (M.P.p k)).real A : ℂ) := by
    let s : Set (Mat (rn M.P k) (M.P.p k)) := {Z | scaledGram Z ∈ A}
    have hs : MeasurableSet s := hA.preimage measurable_scaledGram
    have hfun : (fun Z : Mat (rn M.P k) (M.P.p k) => F (scaledGram Z)) =
        s.indicator (fun _ => (1 : ℂ)) := by
      funext Z
      by_cases hZ : scaledGram Z ∈ A <;> simp [s, F, hZ]
    rw [hfun, MeasureTheory.integral_indicator hs, MeasureTheory.setIntegral_const]
    have hreal : (stdNormalMatrix (rn M.P k) (M.P.p k)).real s =
        (wishartMeasure (rn M.P k) (M.P.p k)).real A := by
      unfold wishartMeasure
      simp only [Measure.real]
      congr 1
      rw [Measure.map_apply measurable_scaledGram hA]
      rfl
    rw [hreal]
    simp [Complex.real_smul]
  have hfinal := hrankintegral
  rw [hleft, hright] at hfinal
  have hcomplex : ((M.μ.real {ω | M.rankA k ω ∧ M.Sres k ω ∈ A} : ℝ) : ℂ) =
      ((M.rankBaProb k * (wishartMeasure (rn M.P k) (M.P.p k)).real A : ℝ) : ℂ) := by
    simpa [Complex.real_smul] using hfinal
  exact Complex.ofReal_injective hcomplex

end WishartMatrix
namespace SpectralAsymptotics

open Basic SpectralTools WishartMatrix WishartMoments
open HDLinearMediation.ProbabilityLemmas

noncomputable def resolventMat {p : ℕ} (κ : ℝ) (S : Mat p p) : Mat p p :=
  matInv (S + κ • Iden p)

noncomputable def resolventSqMat {p : ℕ} (κ : ℝ) (S : Mat p p) : Mat p p :=
  resolventMat κ S * resolventMat κ S

noncomputable def resolventSResolventMat {p : ℕ} (κ : ℝ) (S : Mat p p) : Mat p p :=
  resolventMat κ S * S * resolventMat κ S

lemma measurable_resolventMat {p : ℕ} (κ : ℝ) :
    Measurable (resolventMat (p := p) κ) := by
  change Measurable (fun S : Mat p p => matInv (S + κ • Iden p))
  refine MeasurableAux.measurable_matInv ?_
  exact MeasurableAux.measurable_add measurable_id
    (measurable_const : Measurable (fun _ : Mat p p => κ • Iden p))

lemma measurable_resolventSqMat {p : ℕ} (κ : ℝ) :
    Measurable (resolventSqMat (p := p) κ) := by
  change Measurable (fun S : Mat p p => resolventMat κ S * resolventMat κ S)
  exact MeasurableAux.measurable_mul (measurable_resolventMat κ) (measurable_resolventMat κ)

lemma measurable_resolventSResolventMat {p : ℕ} (κ : ℝ) :
    Measurable (resolventSResolventMat (p := p) κ) := by
  change Measurable (fun S : Mat p p => resolventMat κ S * S * resolventMat κ S)
  exact MeasurableAux.measurable_mul
    (MeasurableAux.measurable_mul (measurable_resolventMat κ) measurable_id)
    (measurable_resolventMat κ)

instance wishartMeasure_probability (m p : ℕ) :
    IsProbabilityMeasure (wishartMeasure m p) := by
  have h := Measure.isProbabilityMeasure_map
    (μ := stdNormalMatrix m p) measurable_scaledGram.aemeasurable
  simpa [wishartMeasure] using h

/-! ### Cited random-matrix facts

The following two axioms are the external inputs used in the proof of Lemma D.5.
The first is the standard Haar-eigenvector factorization of a real Gaussian
Wishart matrix (equivalently, orthogonal invariance of the right singular
vectors of a standard Gaussian matrix); the second is the Marchenko--Pastur
Stieltjes-transform/empirical-spectral-distribution theorem (Bai--Silverstein).
They are kept narrowly specialized to the resolvent functions used in the paper.
-/

axiom wishart_haar_resolvent_quadratic_L2
    (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) (w : Vec p) :
    Integrable (fun S : Mat p p =>
      (dot w (mv (resolventMat κ S) w) -
        matTrace (resolventMat κ S) / (p : ℝ) * dot w w) ^ 2)
      (wishartMeasure m p) ∧
    (∫ S : Mat p p,
      (dot w (mv (resolventMat κ S) w) -
        matTrace (resolventMat κ S) / (p : ℝ) * dot w w) ^ 2
      ∂wishartMeasure m p) ≤
      2 * (nrm2 w) ^ 2 * (κ⁻¹) ^ 2 / ((p : ℝ) + 2)

axiom wishart_haar_resolventSq_quadratic_L2
    (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) (w : Vec p) :
    Integrable (fun S : Mat p p =>
      (dot w (mv (resolventSqMat κ S) w) -
        matTrace (resolventSqMat κ S) / (p : ℝ) * dot w w) ^ 2)
      (wishartMeasure m p) ∧
    (∫ S : Mat p p,
      (dot w (mv (resolventSqMat κ S) w) -
        matTrace (resolventSqMat κ S) / (p : ℝ) * dot w w) ^ 2
      ∂wishartMeasure m p) ≤
      2 * (nrm2 w) ^ 2 * (κ⁻¹) ^ 4 / ((p : ℝ) + 2)

axiom wishart_haar_resolventSResolvent_quadratic_L2
    (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) (w : Vec p) :
    Integrable (fun S : Mat p p =>
      (dot w (mv (resolventSResolventMat κ S) w) -
        matTrace (resolventSResolventMat κ S) / (p : ℝ) * dot w w) ^ 2)
      (wishartMeasure m p) ∧
    (∫ S : Mat p p,
      (dot w (mv (resolventSResolventMat κ S) w) -
        matTrace (resolventSResolventMat κ S) / (p : ℝ) * dot w w) ^ 2
      ∂wishartMeasure m p) ≤
      2 * (nrm2 w) ^ 2 * (κ⁻¹) ^ 2 / ((p : ℝ) + 2)

axiom wishart_MP_resolvent_trace_tendsto
    (m p : ℕ → ℕ) (κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c)) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
        {S | ε ≤ |matTrace (resolventMat κ S) / (p k : ℝ) - f1 κ c|})
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
        {S | ε ≤ |matTrace (resolventSqMat κ S) / (p k : ℝ) +
          deriv (fun z => f1 z c) κ|})
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
        {S | ε ≤ |matTrace (resolventSResolventMat κ S) / (p k : ℝ) - f2 κ c|})
      atTop (𝓝 0))

/-! ### Elementary convergence tools on varying Wishart spaces -/

noncomputable def WishartTendstoZero {p : ℕ → ℕ}
    (m : ℕ → ℕ) (X : ∀ k, Mat (p k) (p k) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun k => (wishartMeasure (m k) (p k)).real {S | ε ≤ |X k S|})
    atTop (𝓝 0)

lemma WishartTendstoZero.add {m p : ℕ → ℕ} {X Y : ∀ k, Mat (p k) (p k) → ℝ}
    (hX : WishartTendstoZero m X) (hY : WishartTendstoZero m Y) :
    WishartTendstoZero m (fun k S => X k S + Y k S) := by
  intro ε hε
  have hx := hX (ε / 2) (half_pos hε)
  have hy := hY (ε / 2) (half_pos hε)
  have hsum : Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
          {S | ε / 2 ≤ |X k S|} +
        (wishartMeasure (m k) (p k)).real
          {S | ε / 2 ≤ |Y k S|})
      atTop (𝓝 0) := by
    simpa using hx.add hy
  refine squeeze_zero (fun k => measureReal_nonneg)
    (fun k => ?_) hsum
  have hsub : {S : Mat (p k) (p k) | ε ≤ |X k S + Y k S|} ⊆
      {S | ε / 2 ≤ |X k S|} ∪ {S | ε / 2 ≤ |Y k S|} := by
    intro S hS
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hxlt : |X k S| < ε / 2 := lt_of_not_ge hnot.1
    have hylt : |Y k S| < ε / 2 := lt_of_not_ge hnot.2
    have htri : |X k S + Y k S| ≤ |X k S| + |Y k S| := abs_add_le _ _
    have hS' : ε ≤ |X k S + Y k S| := hS
    linarith
  calc
    (wishartMeasure (m k) (p k)).real
        {S : Mat (p k) (p k) | ε ≤ |X k S + Y k S|}
        ≤ (wishartMeasure (m k) (p k)).real
            ({S | ε / 2 ≤ |X k S|} ∪ {S | ε / 2 ≤ |Y k S|}) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (wishartMeasure (m k) (p k)).real {S | ε / 2 ≤ |X k S|} +
          (wishartMeasure (m k) (p k)).real {S | ε / 2 ≤ |Y k S|} :=
        measureReal_union_le _ _

lemma WishartTendstoZero.const_mul {m p : ℕ → ℕ} (c : ℝ)
    {X : ∀ k, Mat (p k) (p k) → ℝ} (hX : WishartTendstoZero m X) :
    WishartTendstoZero m (fun k S => c * X k S) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hzero : (fun k => (wishartMeasure (m k) (p k)).real
        {S : Mat (p k) (p k) | ε ≤ |(0 : ℝ) * X k S|}) = fun _ => 0 := by
      ext k
      have hempty : {S : Mat (p k) (p k) | ε ≤ |(0 : ℝ) * X k S|} = ∅ := by
        ext S
        simp [not_le_of_gt hε]
      rw [hempty]
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have h := hX (ε / |c|) (div_pos hε hcpos)
    refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) h
    have hsub : {S : Mat (p k) (p k) | ε ≤ |c * X k S|} ⊆
        {S | ε / |c| ≤ |X k S|} := by
      intro S hS
      simp only [Set.mem_setOf_eq, abs_mul] at hS ⊢
      rw [div_le_iff₀ hcpos]
      simpa [mul_comm] using hS
    exact measureReal_mono hsub (measure_ne_top _ _)

lemma WishartTendstoZero.neg {m p : ℕ → ℕ} {X : ∀ k, Mat (p k) (p k) → ℝ}
    (hX : WishartTendstoZero m X) :
    WishartTendstoZero m (fun k S => -X k S) := by
  simpa using WishartTendstoZero.const_mul (m := m) (p := p) (-1) hX

lemma WishartTendstoZero.sub {m p : ℕ → ℕ} {X Y : ∀ k, Mat (p k) (p k) → ℝ}
    (hX : WishartTendstoZero m X) (hY : WishartTendstoZero m Y) :
    WishartTendstoZero m (fun k S => X k S - Y k S) := by
  simpa [sub_eq_add_neg] using WishartTendstoZero.add (m := m) (p := p) hX hY.neg

lemma WishartTendstoZero.zero {m p : ℕ → ℕ} :
    WishartTendstoZero m (fun k (_ : Mat (p k) (p k)) => 0) := by
  intro ε hε
  have hzero : (fun k => (wishartMeasure (m k) (p k)).real
      {S : Mat (p k) (p k) | ε ≤ |(0 : ℝ)|}) = fun _ => 0 := by
    ext k
    have hempty : {S : Mat (p k) (p k) | ε ≤ |(0 : ℝ)|} = ∅ := by
      ext S
      simp
      linarith
    rw [hempty]
    simp
  rw [hzero]
  exact tendsto_const_nhds

lemma WishartTendstoZero.of_pointwise_le {m p : ℕ → ℕ}
    {A B : ∀ k, Mat (p k) (p k) → ℝ}
    (hAB : ∀ k S, |A k S| ≤ |B k S|)
    (hB : WishartTendstoZero m B) :
    WishartTendstoZero m A := by
  intro ε hε
  have h := hB ε hε
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) h
  have hsub : {S : Mat (p k) (p k) | ε ≤ |A k S|} ⊆
      {S | ε ≤ |B k S|} := by
    intro S hS
    exact le_trans hS (hAB k S)
  exact measureReal_mono hsub (measure_ne_top _ _)

lemma WishartTendstoZero.congr {m p : ℕ → ℕ}
    {A B : ∀ k, Mat (p k) (p k) → ℝ}
    (hAB : ∀ k S, A k S = B k S) (hA : WishartTendstoZero m A) :
    WishartTendstoZero m B :=
  WishartTendstoZero.of_pointwise_le (fun k S => by rw [hAB k S]) hA

lemma WishartTendstoZero.bounded_mul {m p : ℕ → ℕ}
    {A B : ∀ k, Mat (p k) (p k) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hAbound : ∀ k S, |A k S| ≤ C) (hB : WishartTendstoZero m B) :
    WishartTendstoZero m (fun k S => A k S * B k S) := by
  intro ε hε
  have hden : 0 < C + 1 := by linarith
  have h := hB (ε / (C + 1)) (div_pos hε hden)
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) h
  have hsub : {S : Mat (p k) (p k) | ε ≤ |A k S * B k S|} ⊆
      {S | ε / (C + 1) ≤ |B k S|} := by
    intro S hS
    have ha := hAbound k S
    have hb : ε / (C + 1) ≤ |B k S| := by
      rw [div_le_iff₀ hden]
      have hS' : ε ≤ |A k S * B k S| := hS
      rw [abs_mul] at hS'
      have hprod : |A k S| * |B k S| ≤ C * |B k S| :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      nlinarith [abs_nonneg (B k S)]
    exact hb
  exact measureReal_mono hsub (measure_ne_top _ _)

lemma WishartTendstoZero.of_tendsto_zero {m p : ℕ → ℕ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    WishartTendstoZero m (fun k (_ : Mat (p k) (p k)) => d k) := by
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hd) ε hε
  have hzero : ∀ᶠ k in atTop,
      (wishartMeasure (m k) (p k)).real
        {S : Mat (p k) (p k) | ε ≤ |d k|} = 0 := by
    filter_upwards [hev] with k hk
    have hempty : {S : Mat (p k) (p k) | ε ≤ |d k|} = ∅ := by
      ext S
      simp
      have hk' : |d k| < ε := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using hk
      linarith
    rw [hempty]
    simp
  exact Tendsto.congr' (hzero.mono fun k hk => hk.symm) tendsto_const_nhds

noncomputable def resolventQuadError (κ : ℝ) {p : ℕ} (w : Vec p) (S : Mat p p) : ℝ :=
  dot w (mv (resolventMat κ S) w) -
    matTrace (resolventMat κ S) / (p : ℝ) * dot w w

noncomputable def resolventSqQuadError (κ : ℝ) {p : ℕ} (w : Vec p) (S : Mat p p) : ℝ :=
  dot w (mv (resolventSqMat κ S) w) -
    matTrace (resolventSqMat κ S) / (p : ℝ) * dot w w

lemma wishart_resolvent_quad_centered_tendsto
    (m p : ℕ → ℕ) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m (fun k S => resolventQuadError κ (w k) S) := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hp2 : Tendsto (fun k => (p k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hpR
  have hinv : Tendsto (fun k => ((p k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    hp2.inv_tendsto_atTop
  have hbound : Tendsto
      (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2)))
      atTop (𝓝 0) := by
    let d : ℝ := 2 * C ^ 2 * (κ⁻¹) ^ 2 / ε ^ 2
    have hmul := hinv.const_mul d
    have hfun : (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 2 /
        (ε ^ 2 * ((p k : ℝ) + 2))) =
        fun k => d * ((p k : ℝ) + 2)⁻¹ := by
      ext k
      dsimp [d]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    simpa using hmul
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) hbound
  let e : Mat (p k) (p k) → ℝ := resolventQuadError κ (w k)
  let f : Mat (p k) (p k) → ℝ := fun S => (e S) ^ 2
  have hspec := wishart_haar_resolvent_quadratic_L2 (m k) (p k) κ hκ (w k)
  have hInt : Integrable f (wishartMeasure (m k) (p k)) := hspec.1
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := wishartMeasure (m k) (p k))
    (f := f) (Eventually.of_forall (fun S => sq_nonneg (e S))) hInt (ε ^ 2)
  have hsub : {S : Mat (p k) (p k) | ε ≤ |e S|} ⊆ {S | ε ^ 2 ≤ f S} := by
    intro S hS
    have hS' : ε ≤ |e S| := hS
    dsimp [f]
    have ha := abs_nonneg (e S)
    nlinarith [sq_abs (e S)]
  have hmeas : (wishartMeasure (m k) (p k)).real {S | ε ≤ |e S|} ≤
      (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hdiv1 : (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} ≤
      (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    simpa [mul_comm] using hmark
  have hnbound : (nrm2 (w k)) ^ 2 ≤ C ^ 2 := by
    exact pow_le_pow_left₀ (nrm2_nonneg (w k)) (hw k) 2
  have hcoeff : 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 2 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 := by
    nlinarith [sq_nonneg (κ⁻¹)]
  have hp2pos : 0 ≤ (p k : ℝ) + 2 := by positivity
  have hint_le : (∫ S, f S ∂wishartMeasure (m k) (p k)) ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) := by
    calc
      (∫ S, f S ∂wishartMeasure (m k) (p k))
          ≤ 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) := hspec.2
      _ ≤ 2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) :=
        div_le_div_of_nonneg_right hcoeff hp2pos
  have hdiv2 : (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2)) := by
    rw [div_le_iff₀ hε2]
    have hpne : (p k : ℝ) + 2 ≠ 0 := by positivity
    have hpow : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have hEq : 2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) =
        (2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2))) * ε ^ 2 := by
      field_simp [hpne, hpow]
    exact hint_le.trans hEq.le
  exact hmeas.trans (hdiv1.trans hdiv2)

lemma wishart_resolventSq_quad_centered_tendsto
    (m p : ℕ → ℕ) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m (fun k S => resolventSqQuadError κ (w k) S) := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hp2 : Tendsto (fun k => (p k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hpR
  have hinv : Tendsto (fun k => ((p k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    hp2.inv_tendsto_atTop
  have hbound : Tendsto
      (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 4 / (ε ^ 2 * ((p k : ℝ) + 2)))
      atTop (𝓝 0) := by
    let d : ℝ := 2 * C ^ 2 * (κ⁻¹) ^ 4 / ε ^ 2
    have hmul := hinv.const_mul d
    have hfun : (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 4 /
        (ε ^ 2 * ((p k : ℝ) + 2))) =
        fun k => d * ((p k : ℝ) + 2)⁻¹ := by
      ext k
      dsimp [d]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    simpa using hmul
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) hbound
  let e : Mat (p k) (p k) → ℝ := resolventSqQuadError κ (w k)
  let f : Mat (p k) (p k) → ℝ := fun S => (e S) ^ 2
  have hspec := wishart_haar_resolventSq_quadratic_L2 (m k) (p k) κ hκ (w k)
  have hInt : Integrable f (wishartMeasure (m k) (p k)) := hspec.1
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := wishartMeasure (m k) (p k))
    (f := f) (Eventually.of_forall (fun S => sq_nonneg (e S))) hInt (ε ^ 2)
  have hsub : {S : Mat (p k) (p k) | ε ≤ |e S|} ⊆ {S | ε ^ 2 ≤ f S} := by
    intro S hS
    have hS' : ε ≤ |e S| := hS
    dsimp [f]
    have ha := abs_nonneg (e S)
    nlinarith [sq_abs (e S)]
  have hmeas : (wishartMeasure (m k) (p k)).real {S | ε ≤ |e S|} ≤
      (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hdiv1 : (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} ≤
      (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    simpa [mul_comm] using hmark
  have hnbound : (nrm2 (w k)) ^ 2 ≤ C ^ 2 := by
    exact pow_le_pow_left₀ (nrm2_nonneg (w k)) (hw k) 2
  have hcoeff : 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 4 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 4 := by
    nlinarith [sq_nonneg (κ⁻¹), pow_nonneg (inv_nonneg.mpr hκ.le) 4]
  have hp2pos : 0 ≤ (p k : ℝ) + 2 := by positivity
  have hint_le : (∫ S, f S ∂wishartMeasure (m k) (p k)) ≤
      2 * C ^ 2 * (κ⁻¹) ^ 4 / ((p k : ℝ) + 2) := by
    calc
      (∫ S, f S ∂wishartMeasure (m k) (p k))
          ≤ 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 4 / ((p k : ℝ) + 2) := hspec.2
      _ ≤ 2 * C ^ 2 * (κ⁻¹) ^ 4 / ((p k : ℝ) + 2) :=
        div_le_div_of_nonneg_right hcoeff hp2pos
  have hdiv2 : (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 4 / (ε ^ 2 * ((p k : ℝ) + 2)) := by
    rw [div_le_iff₀ hε2]
    have hpne : (p k : ℝ) + 2 ≠ 0 := by positivity
    have hpow : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have hEq : 2 * C ^ 2 * (κ⁻¹) ^ 4 / ((p k : ℝ) + 2) =
        (2 * C ^ 2 * (κ⁻¹) ^ 4 / (ε ^ 2 * ((p k : ℝ) + 2))) * ε ^ 2 := by
      field_simp [hpne, hpow]
    exact hint_le.trans hEq.le
  exact hmeas.trans (hdiv1.trans hdiv2)

noncomputable def resolventSResolventQuadError (κ : ℝ) {p : ℕ} (w : Vec p)
    (S : Mat p p) : ℝ :=
  dot w (mv (resolventSResolventMat κ S) w) -
    matTrace (resolventSResolventMat κ S) / (p : ℝ) * dot w w

lemma wishart_resolventSResolvent_quad_centered_tendsto
    (m p : ℕ → ℕ) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m (fun k S => resolventSResolventQuadError κ (w k) S) := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hp2 : Tendsto (fun k => (p k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hpR
  have hinv : Tendsto (fun k => ((p k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    hp2.inv_tendsto_atTop
  have hbound : Tendsto
      (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2)))
      atTop (𝓝 0) := by
    let d : ℝ := 2 * C ^ 2 * (κ⁻¹) ^ 2 / ε ^ 2
    have hmul := hinv.const_mul d
    have hfun : (fun k => 2 * C ^ 2 * (κ⁻¹) ^ 2 /
        (ε ^ 2 * ((p k : ℝ) + 2))) =
        fun k => d * ((p k : ℝ) + 2)⁻¹ := by
      ext k
      dsimp [d]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    simpa using hmul
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) hbound
  let e : Mat (p k) (p k) → ℝ := resolventSResolventQuadError κ (w k)
  let f : Mat (p k) (p k) → ℝ := fun S => (e S) ^ 2
  have hspec := wishart_haar_resolventSResolvent_quadratic_L2 (m k) (p k) κ hκ (w k)
  have hInt : Integrable f (wishartMeasure (m k) (p k)) := hspec.1
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := wishartMeasure (m k) (p k))
    (f := f) (Eventually.of_forall (fun S => sq_nonneg (e S))) hInt (ε ^ 2)
  have hsub : {S : Mat (p k) (p k) | ε ≤ |e S|} ⊆ {S | ε ^ 2 ≤ f S} := by
    intro S hS
    have hS' : ε ≤ |e S| := hS
    dsimp [f]
    have ha := abs_nonneg (e S)
    nlinarith [sq_abs (e S)]
  have hmeas : (wishartMeasure (m k) (p k)).real {S | ε ≤ |e S|} ≤
      (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hdiv1 : (wishartMeasure (m k) (p k)).real {S | ε ^ 2 ≤ f S} ≤
      (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    simpa [mul_comm] using hmark
  have hnbound : (nrm2 (w k)) ^ 2 ≤ C ^ 2 := by
    exact pow_le_pow_left₀ (nrm2_nonneg (w k)) (hw k) 2
  have hcoeff : 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 2 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 := by
    nlinarith [sq_nonneg (κ⁻¹)]
  have hp2pos : 0 ≤ (p k : ℝ) + 2 := by positivity
  have hint_le : (∫ S, f S ∂wishartMeasure (m k) (p k)) ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) := by
    calc
      (∫ S, f S ∂wishartMeasure (m k) (p k))
          ≤ 2 * (nrm2 (w k)) ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) := hspec.2
      _ ≤ 2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) :=
        div_le_div_of_nonneg_right hcoeff hp2pos
  have hdiv2 : (∫ S, f S ∂wishartMeasure (m k) (p k)) / ε ^ 2 ≤
      2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2)) := by
    rw [div_le_iff₀ hε2]
    have hpne : (p k : ℝ) + 2 ≠ 0 := by positivity
    have hpow : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have hEq : 2 * C ^ 2 * (κ⁻¹) ^ 2 / ((p k : ℝ) + 2) =
        (2 * C ^ 2 * (κ⁻¹) ^ 2 / (ε ^ 2 * ((p k : ℝ) + 2))) * ε ^ 2 := by
      field_simp [hpne, hpow]
    exact hint_le.trans hEq.le
  exact hmeas.trans (hdiv1.trans hdiv2)

lemma nrm2_add_le_of_dot_abs_le {p : ℕ} {u v : Vec p} {C : ℝ}
    (hdot : |dot u v| ≤ C) : nrm2 (u + v) ≤ nrm2 u + nrm2 v + 2 * C := by
  have hbound : dot u v ≤ C := (le_abs_self _).trans hdot
  have huu := nrm2_nonneg u
  have hvv := nrm2_nonneg v
  have hexp : nrm2 (u + v) = nrm2 u + 2 * dot u v + nrm2 v := by
    simp only [nrm2, Basic.dot_add_left, Basic.dot_add_right, Basic.dot_comm u v]
    ring
  rw [hexp]
  linarith

lemma nrm2_sub_le_of_dot_abs_le {p : ℕ} {u v : Vec p} {C : ℝ}
    (hdot : |dot u v| ≤ C) : nrm2 (u - v) ≤ nrm2 u + nrm2 v + 2 * C := by
  have hneg : -C ≤ dot u v := (abs_le.mp hdot).1
  have huu := nrm2_nonneg u
  have hvv := nrm2_nonneg v
  have hexp : nrm2 (u - v) = nrm2 u - 2 * dot u v + nrm2 v := by
    simp only [nrm2, Basic.dot_sub_left, Basic.dot_sub_right, Basic.dot_comm u v]
    ring
  rw [hexp]
  linarith

lemma abs_dot_le_of_nrm2_le {p : ℕ} {u v : Vec p} {C : ℝ}
    (hC : 0 ≤ C) (hu : nrm2 u ≤ C) (hv : nrm2 v ≤ C) :
    |dot u v| ≤ C := by
  have hsym : transp (Iden p) = Iden p := by simp [transp, Iden]
  have hnonneg : ∀ x : Vec p, 0 ≤ dot x (mv (Iden p) x) := by
    intro x
    simpa [mv, Iden] using nrm2_nonneg x
  have hcs := ResolventAlgebra.symm_quad_cauchy (A := Iden p) hsym hnonneg u v
  have hsq : (dot u v) ^ 2 ≤ C ^ 2 := by
    calc
      (dot u v) ^ 2 = (dot u (mv (Iden p) v)) ^ 2 := by simp [mv, Iden]
      _ ≤ dot u (mv (Iden p) u) * dot v (mv (Iden p) v) := hcs
      _ = nrm2 u * nrm2 v := by simp [nrm2, mv, Iden]
      _ ≤ C * C := mul_le_mul hu hv (nrm2_nonneg v) hC
      _ = C ^ 2 := by ring
  have habs := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hC] using habs

lemma WishartTendstoZero.polar_combination
    {m p : ℕ → ℕ} {F : ∀ k, Mat (p k) (p k) → Mat (p k) (p k)} {L : ℝ}
    (hF : ∀ w : ∀ k, Vec (p k), ∀ C : ℝ, 0 ≤ C →
      (∀ k, nrm2 (w k) ≤ C) →
        WishartTendstoZero m (fun k S => dot (w k) (mv (F k S) (w k)) - L * nrm2 (w k)))
    (u v : ∀ k, Vec (p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv)
    (hsymm : ∀ k, (wishartMeasure (m k) (p k)).real
      {S : Mat (p k) (p k) | transp (F k S) ≠ F k S} = 0) :
    WishartTendstoZero m
      (fun k S => dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k)) := by
  intro ε hε
  -- Bounds for the polarized vectors u + v and u - v.
  have hdot_uv : ∀ k, |dot (u k) (v k)| ≤ max Cu Cv := by
    intro k
    have hD : 0 ≤ max Cu Cv := le_trans hCu (le_max_left _ _)
    exact abs_dot_le_of_nrm2_le hD
      ((hu k).trans (le_max_left _ _)) ((hv k).trans (le_max_right _ _))
  let D : ℝ := 4 * (Cu + Cv)
  have hDnonneg : 0 ≤ D := by dsimp [D]; linarith
  let wp : ∀ k, Vec (p k) := fun k => u k + v k
  let wm : ∀ k, Vec (p k) := fun k => u k - v k
  have hwp : ∀ k, nrm2 (wp k) ≤ D := by
    intro k
    have hDuv : |dot (u k) (v k)| ≤ Cu + Cv :=
      (hdot_uv k).trans (max_le (by linarith) (by linarith))
    have h := nrm2_add_le_of_dot_abs_le (u := u k) (v := v k) hDuv
    dsimp [wp, D]
    nlinarith [hu k, hv k]
  have hwm : ∀ k, nrm2 (wm k) ≤ D := by
    intro k
    have hDuv : |dot (u k) (v k)| ≤ Cu + Cv :=
      (hdot_uv k).trans (max_le (by linarith) (by linarith))
    have h := nrm2_sub_le_of_dot_abs_le (u := u k) (v := v k) hDuv
    dsimp [wm, D]
    nlinarith [hu k, hv k]
  have hqP := hF wp D hDnonneg hwp
  have hqM := hF wm D hDnonneg hwm
  have hpolar : WishartTendstoZero m
      (fun k S => (1 / 4 : ℝ) * ((dot (wp k) (mv (F k S) (wp k)) - L * nrm2 (wp k)) -
        (dot (wm k) (mv (F k S) (wm k)) - L * nrm2 (wm k)))) := by
    have hsub := hqP.sub hqM
    simpa [div_eq_mul_inv] using WishartTendstoZero.const_mul (m := m) (p := p) (1 / 4 : ℝ) hsub
  have hsplit : ∀ k S,
      dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k) =
        (1 / 4 : ℝ) * ((dot (wp k) (mv (F k S) (wp k)) - L * nrm2 (wp k)) -
          (dot (wm k) (mv (F k S) (wm k)) - L * nrm2 (wm k))) +
        (1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
          dot (v k) (mv (F k S) (u k))) := by
    intro k S
    simp only [wp, wm, nrm2, Basic.dot_add_left, Basic.dot_add_right,
      Basic.dot_sub_left, Basic.dot_sub_right, Matrix.mulVec_add, Matrix.mulVec_sub]
    have hcomm : dot (v k) (u k) = dot (u k) (v k) := Basic.dot_comm _ _
    rw [hcomm]
    ring
  -- The polarization defect is supported on non-symmetric matrices.
  have hdefect_zero : ∀ k,
      (wishartMeasure (m k) (p k)).real
        {S : Mat (p k) (p k) | ε / 2 ≤ |(1 / 2 : ℝ) *
          (dot (u k) (mv (F k S) (v k)) - dot (v k) (mv (F k S) (u k)))|} = 0 := by
    intro k
    have hempty_sub : {S : Mat (p k) (p k) | ε / 2 ≤ |(1 / 2 : ℝ) *
          (dot (u k) (mv (F k S) (v k)) - dot (v k) (mv (F k S) (u k)))|} ⊆
        {S | transp (F k S) ≠ F k S} := by
      intro S hS
      by_contra hsym
      have hsym' : transp (F k S) = F k S := not_not.mp hsym
      have hqv : dot (v k) (mv (F k S) (u k)) = dot (u k) (mv (F k S) (v k)) := by
        calc
          dot (v k) (mv (F k S) (u k)) = dot (mv (transp (F k S)) (v k)) (u k) :=
            Basic.dot_mv (v k) (F k S) (u k)
          _ = dot (mv (F k S) (v k)) (u k) := by rw [hsym']
          _ = dot (u k) (mv (F k S) (v k)) := Basic.dot_comm _ _
      have hS' : ε / 2 ≤ |(1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
          dot (v k) (mv (F k S) (u k)))| := hS
      rw [hqv, sub_self, mul_zero, abs_zero] at hS'
      linarith
    have hle := measureReal_mono (μ := wishartMeasure (m k) (p k)) hempty_sub
      (measure_ne_top _ _)
    have hzero := hsymm k
    exact le_antisymm (hle.trans_eq hzero) measureReal_nonneg
  -- Split the target event between polarization and the (null) symmetry defect.
  have hhalf := hpolar (ε / 2) (half_pos hε)
  have hdefect_tendsto : Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
        {S | ε / 2 ≤ |(1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
          dot (v k) (mv (F k S) (u k)))|}) atTop (𝓝 0) :=
    Tendsto.congr' (Eventually.of_forall (fun k => (hdefect_zero k).symm))
      tendsto_const_nhds
  have hsum : Tendsto
      (fun k => (wishartMeasure (m k) (p k)).real
          {S | ε / 2 ≤ |(1 / 4 : ℝ) * ((dot (wp k) (mv (F k S) (wp k)) - L * nrm2 (wp k)) -
            (dot (wm k) (mv (F k S) (wm k)) - L * nrm2 (wm k)))|} +
        (wishartMeasure (m k) (p k)).real
          {S | ε / 2 ≤ |(1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
            dot (v k) (mv (F k S) (u k)))|})
      atTop (𝓝 0) := by
    simpa using hhalf.add hdefect_tendsto
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) hsum
  have hsub : {S : Mat (p k) (p k) |
      ε ≤ |dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k)|} ⊆
      {S | ε / 2 ≤ |(1 / 4 : ℝ) * ((dot (wp k) (mv (F k S) (wp k)) - L * nrm2 (wp k)) -
            (dot (wm k) (mv (F k S) (wm k)) - L * nrm2 (wm k)))|} ∪
      {S | ε / 2 ≤ |(1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
            dot (v k) (mv (F k S) (u k)))|} := by
    intro S hS
    have hS' : ε ≤ |dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k)| := hS
    set A := (1 / 4 : ℝ) * ((dot (wp k) (mv (F k S) (wp k)) - L * nrm2 (wp k)) -
      (dot (wm k) (mv (F k S) (wm k)) - L * nrm2 (wm k)))
    set B := (1 / 2 : ℝ) * (dot (u k) (mv (F k S) (v k)) -
      dot (v k) (mv (F k S) (u k)))
    have hAB : A + B = dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k) :=
      (hsplit k S).symm
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hAlt : |A| < ε / 2 := lt_of_not_ge hnot.1
    have hBlt : |B| < ε / 2 := lt_of_not_ge hnot.2
    have htri : |A + B| ≤ |A| + |B| := abs_add_le _ _
    have hAB' : |A + B| = |dot (u k) (mv (F k S) (v k)) - L * dot (u k) (v k)| := by rw [hAB]
    linarith
  calc
    (wishartMeasure (m k) (p k)).real {S | ε ≤ |dot (u k) (mv (F k S) (v k)) -
        L * dot (u k) (v k)|}
        ≤ (wishartMeasure (m k) (p k)).real _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _

lemma measurable_resolvent_quad {p : ℕ} (κ : ℝ) (w : Vec p) :
    Measurable (fun S : Mat p p => dot w (mv (resolventMat κ S) w)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventMat κ) measurable_const)

lemma measurable_resolventSq_quad {p : ℕ} (κ : ℝ) (w : Vec p) :
    Measurable (fun S : Mat p p => dot w (mv (resolventSqMat κ S) w)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventSqMat κ) measurable_const)

lemma measurable_resolventSResolvent_quad {p : ℕ} (κ : ℝ) (w : Vec p) :
    Measurable (fun S : Mat p p => dot w (mv (resolventSResolventMat κ S) w)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventSResolventMat κ) measurable_const)

lemma measurable_resolvent_trace {p : ℕ} (κ : ℝ) :
    Measurable (fun S : Mat p p => matTrace (resolventMat κ S)) := by
  simp only [matTrace]
  exact Finset.measurable_sum Finset.univ (fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (measurable_resolventMat κ)))

lemma measurable_resolventSq_trace {p : ℕ} (κ : ℝ) :
    Measurable (fun S : Mat p p => matTrace (resolventSqMat κ S)) := by
  simp only [matTrace]
  exact Finset.measurable_sum Finset.univ (fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (measurable_resolventSqMat κ)))

lemma measurable_resolventSResolvent_trace {p : ℕ} (κ : ℝ) :
    Measurable (fun S : Mat p p => matTrace (resolventSResolventMat κ S)) := by
  simp only [matTrace]
  exact Finset.measurable_sum Finset.univ (fun i _ =>
    (measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp (measurable_resolventSResolventMat κ)))

lemma measurable_resolvent_bilinear {p : ℕ} (κ : ℝ) (u v : Vec p) :
    Measurable (fun S : Mat p p => dot u (mv (resolventMat κ S) v)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventMat κ) measurable_const)

lemma measurable_resolventSq_bilinear {p : ℕ} (κ : ℝ) (u v : Vec p) :
    Measurable (fun S : Mat p p => dot u (mv (resolventSqMat κ S) v)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventSqMat κ) measurable_const)

lemma measurable_resolventSResolvent_bilinear {p : ℕ} (κ : ℝ) (u v : Vec p) :
    Measurable (fun S : Mat p p => dot u (mv (resolventSResolventMat κ S) v)) := by
  exact MeasurableAux.measurable_dot measurable_const
    (MeasurableAux.measurable_mv (measurable_resolventSResolventMat κ) measurable_const)

variable {Ω : Type} [MeasurableSpace Ω]

lemma rankA_measurable (M : Model Ω) (k : ℕ) :
    MeasurableSet {ω : Ω | M.rankA k ω} := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hBa : Measurable (M.Ba k) := by
    simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 hB
  simpa [Model.rankA] using
    MeasurableAux.measurable_set_rankFull (m := M.P.n k) (n := M.P.d k + 1) hBa

lemma rankA_fail_tendsto (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => M.μ.real {ω : Ω | ¬ M.rankA k ω}) atTop (𝓝 0) := by
  have hcomp : ∀ k, M.μ.real {ω : Ω | ¬ M.rankA k ω} = 1 - M.rankBaProb k := by
    intro k
    change M.μ.real ({ω : Ω | M.rankA k ω}ᶜ) = 1 - M.rankBaProb k
    have h := measureReal_compl (μ := M.μ) (s := {ω : Ω | M.rankA k ω})
      (rankA_measurable M k)
    rw [h]
    simp [Model.rankBaProb, Model.rankA]
  have hlim : Tendsto (fun k => 1 - M.rankBaProb k) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hM.rank_a
    simpa using h
  exact hlim.congr (fun k => (hcomp k).symm)

lemma rankBaProb_le_one (M : Model Ω) (k : ℕ) : M.rankBaProb k ≤ 1 := by
  dsimp [Model.rankBaProb]
  have h := measureReal_mono (μ := M.μ) (s₁ := {ω : Ω | M.rankA k ω})
    (Set.subset_univ _) (measure_ne_top M.μ _)
  simpa using h

lemma model_littleOp_of_wishart (M : Model Ω) (hM : PaperAssumptions M)
    (F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ) (hFmeas : ∀ k, Measurable (F k))
    (hW : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (rn M.P k) (M.P.p k)).real
        {S | ε ≤ |F k S|}) atTop (𝓝 0)) :
    LittleOp M.μ (fun k ω => F k (M.Sres k ω)) := by
  unfold LittleOp
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hWε := hW ε hε
  have hfail := rankA_fail_tendsto M hM
  let W : ℕ → ℝ := fun k => (wishartMeasure (rn M.P k) (M.P.p k)).real
    {S | ε ≤ |F k S|}
  let fail : ℕ → ℝ := fun k => M.μ.real {ω : Ω | ¬ M.rankA k ω}
  let B : ℕ → ℝ := fun k =>
    (if M.P.d k < M.P.n k then M.rankBaProb k * W k else 1) + fail k
  have hB : Tendsto B atTop (𝓝 0) := by
    have hnd : ∀ᶠ k in atTop, M.P.d k < M.P.n k :=
      hM.nd_lt_n.mono (fun _ h => by omega)
    have hprod : Tendsto (fun k => M.rankBaProb k * W k) atTop (𝓝 0) := by
      have h := hM.rank_a.mul hWε
      simpa using h
    have hfirst : Tendsto (fun k =>
        if M.P.d k < M.P.n k then M.rankBaProb k * W k else 1)
        atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ hprod
      filter_upwards [hnd] with k hk
      simp [hk]
    have hsum := hfirst.add hfail
    simpa [B, fail] using hsum
  have hle : ∀ k,
      M.μ.real {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖} ≤ B k := by
    intro k
    have hsetmeas : MeasurableSet
        {S : Mat (M.P.p k) (M.P.p k) | ε ≤ |F k S|} :=
      measurableSet_le measurable_const (hFmeas k).norm
    have hSres : Measurable (M.Sres k) := by
      dsimp [Model.Sres]
      have hBm : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
      have hEm : Measurable (M.E k) :=
        (measurable_fst.comp measurable_snd).comp (M.data_meas k)
      have hBa : Measurable (M.Ba k) := by
        simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 hBm
      have hEa : Measurable (M.Ea k) := by
        simpa [Model.Ea] using DataMeasurable.measurable_foldE 0 hEm
      have hEbar : Measurable (fun ω => Ebar (M.Ba k ω) (M.Ea k ω)) :=
        DataMeasurable.measurable_Ebar hBa hEa
      have hgram : Measurable (fun ω =>
          transp (Ebar (M.Ba k ω) (M.Ea k ω)) *
            Ebar (M.Ba k ω) (M.Ea k ω)) :=
        MeasurableAux.measurable_mul (MeasurableAux.measurable_transp hEbar) hEbar
      exact MeasurableAux.measurable_smul (m := M.P.p k) (n := M.P.p k)
        (a := fun _ : Ω => ((rn M.P k : ℝ)⁻¹))
        (A := fun ω => transp (Ebar (M.Ba k ω) (M.Ea k ω)) *
          Ebar (M.Ba k ω) (M.Ea k ω)) measurable_const hgram
    have hrank_target : MeasurableSet
        {ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} :=
      (rankA_measurable M k).inter (hsetmeas.preimage hSres)
    have hsub : {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖} ⊆
        ({ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} ∪
          {ω : Ω | ¬ M.rankA k ω}) := by
      intro ω hω
      by_cases hr : M.rankA k ω
      · left
        refine ⟨hr, ?_⟩
        simpa [Real.norm_eq_abs] using hω
      · right
        exact hr
    have hsplit : M.μ.real {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖} ≤
        M.μ.real {ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} +
          fail k := by
      calc
        M.μ.real {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖}
            ≤ M.μ.real ({ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} ∪
                {ω : Ω | ¬ M.rankA k ω}) :=
              measureReal_mono hsub (measure_ne_top M.μ _)
        _ ≤ M.μ.real {ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} +
              fail k := measureReal_union_le _ _
    by_cases hk : M.P.d k < M.P.n k
    · have hrank_eq : M.μ.real
          {ω : Ω | M.rankA k ω ∧ ε ≤ |F k (M.Sres k ω)|} = M.rankBaProb k * W k := by
        simpa [W, hsetmeas] using
          measure_rankA_inter_wishart M hM k (by omega) hsetmeas
      rw [hrank_eq] at hsplit
      simpa [B, fail, hk] using hsplit
    · have huniv : M.μ.real {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖} ≤ 1 := by
        have h := measureReal_mono (μ := M.μ)
          (s₁ := {ω : Ω | ε ≤ ‖F k (M.Sres k ω) - 0‖}) (Set.subset_univ _)
          (measure_ne_top M.μ _)
        simpa using h
      have hfail_nonneg : 0 ≤ fail k := measureReal_nonneg
      have hBk : B k = 1 + fail k := by simp [B, hk]
      rw [hBk]
      linarith
  exact squeeze_zero (fun k => measureReal_nonneg) hle hB

lemma Model.Kres_eq_resolventMat (M : Model Ω) (k : ℕ) (ω : Ω) :
    M.Kres k ω = resolventMat M.P.κ1 (M.Sres k ω) := by
  simp [Model.Kres, Model.Sres, HkapInv, HkapMat, resolventMat, Ebar]

lemma Model.KSK_eq_resolventSResolventMat (M : Model Ω) (k : ℕ) (ω : Ω) :
    M.KSK k ω = resolventSResolventMat M.P.κ1 (M.Sres k ω) := by
  simp [Model.KSK, Model.Kres, Model.Sres, HkapInv, HkapMat,
    resolventSResolventMat, resolventMat, Ebar]

lemma Model.Kres_sq_eq_resolventSqMat (M : Model Ω) (k : ℕ) (ω : Ω) :
    M.Kres k ω * M.Kres k ω = resolventSqMat M.P.κ1 (M.Sres k ω) := by
  simp [Model.Kres, Model.Sres, HkapInv, HkapMat, resolventSqMat, resolventMat, Ebar]

lemma model_spectral_hypotheses (M : Model Ω) (hM : PaperAssumptions M) :
    0 < M.P.κ1 ∧ 0 < M.c1lim ∧
    Tendsto M.P.p atTop atTop ∧
    Tendsto (fun k => (M.P.p k : ℝ) / (rn M.P k : ℝ)) atTop (𝓝 M.c1lim) := by
  refine ⟨lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1, hM.c1_pos,
    DimensionLimits.tendsto_p_atTop M hM, ?_⟩
  simpa [c1n] using hM.c1_limit

lemma model_resolvent_trace_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => matTrace (M.Kres k ω) / (M.P.p k : ℝ) - M.f1lim) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    matTrace (resolventMat M.P.κ1 S) / (M.P.p k : ℝ) - f1 M.P.κ1 M.c1lim
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact ((measurable_resolvent_trace (p := M.P.p k) M.P.κ1).div_const _).sub
      measurable_const
  have hW : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (rn M.P k) (M.P.p k)).real {S | ε ≤ |F k S|})
      atTop (𝓝 0) := by
    intro ε hε
    simpa [F, Model.f1lim] using
      (wishart_MP_resolvent_trace_tendsto (fun k => rn M.P k) M.P.p
        M.P.κ1 M.c1lim hκ hc hp hratio).1 ε hε
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.Kres_eq_resolventMat, Model.f1lim])

lemma model_resolventSq_trace_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω =>
      matTrace (M.Kres k ω * M.Kres k ω) / (M.P.p k : ℝ) +
        deriv (fun z => f1 z M.c1lim) M.P.κ1) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    matTrace (resolventSqMat M.P.κ1 S) / (M.P.p k : ℝ) +
      deriv (fun z => f1 z M.c1lim) M.P.κ1
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact ((measurable_resolventSq_trace (p := M.P.p k) M.P.κ1).div_const _).add
      measurable_const
  have hW : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (rn M.P k) (M.P.p k)).real {S | ε ≤ |F k S|})
      atTop (𝓝 0) := by
    intro ε hε
    simpa [F] using
      (wishart_MP_resolvent_trace_tendsto (fun k => rn M.P k) M.P.p
        M.P.κ1 M.c1lim hκ hc hp hratio).2.1 ε hε
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.Kres_sq_eq_resolventSqMat])

lemma model_resolventSResolvent_trace_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => matTrace (M.KSK k ω) / (M.P.p k : ℝ) - M.f2lim) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    matTrace (resolventSResolventMat M.P.κ1 S) / (M.P.p k : ℝ) - f2 M.P.κ1 M.c1lim
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact ((measurable_resolventSResolvent_trace (p := M.P.p k) M.P.κ1).div_const _).sub
      measurable_const
  have hW : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => (wishartMeasure (rn M.P k) (M.P.p k)).real {S | ε ≤ |F k S|})
      atTop (𝓝 0) := by
    intro ε hε
    simpa [F, Model.f2lim] using
      (wishart_MP_resolvent_trace_tendsto (fun k => rn M.P k) M.P.p
        M.P.κ1 M.c1lim hκ hc hp hratio).2.2 ε hε
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.KSK_eq_resolventSResolventMat, Model.f2lim])



lemma wishart_measureReal_eq_zero_of_forall_range {m p : ℕ}
    {A : Set (Mat p p)} (hA : MeasurableSet A)
    (hpre : ∀ E : Fin m → Vec p, scaledGram (m := m) E ∉ A) :
    (wishartMeasure m p).real A = 0 := by
  have hzero : wishartMeasure m p A = 0 := by
    unfold wishartMeasure
    rw [Measure.map_apply measurable_scaledGram hA]
    have hempty : scaledGram (m := m) ⁻¹' A = ∅ := by
      ext E
      simp [hpre E]
    rw [hempty]
    simp
  simp [Measure.real, hzero]

lemma scaledGram_symm {m p : ℕ} (E : Fin m → Vec p) :
    transp (scaledGram (m := m) E) = scaledGram (m := m) E := by
  ext i j
  simp [scaledGram, scaleGramBy, gramMat, transp, Matrix.mul_apply, mul_comm]

lemma scaleGramBy_symm {m n p : ℕ} (E : Mat n p) :
    transp (scaleGramBy m E) = scaleGramBy m E := by
  ext i j
  simp [scaleGramBy, gramMat, transp, Matrix.mul_apply, mul_comm]

lemma scaledGram_quad_nonneg {m p : ℕ} (E : Fin m → Vec p) (x : Vec p) :
    0 ≤ dot x (mv (scaledGram (m := m) E) x) := by
  have hgram : dot x (mv (gramMat E) x) = nrm2 (mv E x) := by
    calc
      dot x (mv (gramMat E) x)
          = dot x (mv (transp (E : Mat m p)) (mv E x)) := by
              simp [gramMat, Matrix.mulVec_mulVec]
      _ = dot (mv E x) (mv E x) := by
            simpa [transp] using Basic.dot_mv x (transp (E : Mat m p)) (mv E x)
      _ = nrm2 (mv E x) := rfl
  have hinvnonneg : 0 ≤ ((m : ℝ)⁻¹) := by positivity
  have hquad : dot x (mv (scaledGram (m := m) E) x) =
      ((m : ℝ)⁻¹) * nrm2 (mv E x) := by
    have hmv : mv (scaledGram (m := m) E) x =
        ((m : ℝ)⁻¹) • mv (gramMat E) x := by
      simp [scaledGram, scaleGramBy, mv, Matrix.smul_mulVec]
    rw [hmv, Basic.dot_smul_right]
    change ((m : ℝ)⁻¹) * dot x (mv (gramMat E) x) = ((m : ℝ)⁻¹) * nrm2 (mv E x)
    rw [hgram]
  rw [hquad]
  exact mul_nonneg hinvnonneg (nrm2_nonneg _)

lemma scaleGramBy_quad_nonneg {m n p : ℕ} (E : Mat n p) (x : Vec p) :
    0 ≤ dot x (mv (scaleGramBy m E) x) := by
  have hgram : dot x (mv (gramMat E) x) = nrm2 (mv E x) := by
    calc
      dot x (mv (gramMat E) x)
          = dot x (mv (transp E) (mv E x)) := by
              simp [gramMat, Matrix.mulVec_mulVec]
      _ = dot (mv E x) (mv E x) := by
            simpa [transp] using Basic.dot_mv x (transp E) (mv E x)
      _ = nrm2 (mv E x) := rfl
  have hinvnonneg : 0 ≤ ((m : ℝ)⁻¹) := by positivity
  have hquad : dot x (mv (scaleGramBy m E) x) =
      ((m : ℝ)⁻¹) * nrm2 (mv E x) := by
    have hmv : mv (scaleGramBy m E) x =
        ((m : ℝ)⁻¹) • mv (gramMat E) x := by
      simp [scaleGramBy, mv, Matrix.smul_mulVec]
    rw [hmv, Basic.dot_smul_right]
    change ((m : ℝ)⁻¹) * dot x (mv (gramMat E) x) = ((m : ℝ)⁻¹) * nrm2 (mv E x)
    rw [hgram]
  rw [hquad]
  exact mul_nonneg hinvnonneg (nrm2_nonneg _)

lemma measurableSet_ne_mat {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {A B : Ω → Mat p p} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω | A ω ≠ B ω} := by
  let U : Set Ω := ⋃ i : Fin p, ⋃ j : Fin p, {ω | A ω i j ≠ B ω i j}
  have hU : MeasurableSet U := by
    refine MeasurableSet.iUnion ?_
    intro i
    refine MeasurableSet.iUnion ?_
    intro j
    have hAi : Measurable (fun ω => A ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
    have hBi : Measurable (fun ω => B ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)
    exact (measurableSet_eq_fun hAi hBi).compl
  have hset : {ω | A ω ≠ B ω} = U := by
    ext ω
    simp only [U, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      ext i j
      by_contra hij
      exact hnot ⟨i, j, hij⟩
    · rintro ⟨i, j, hij⟩ heq
      exact hij (by rw [heq])
  rw [hset]
  exact hU

lemma resolventMat_scaledGram_symm {m p : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (E : Fin m → Vec p) :
    transp (resolventMat κ (scaledGram (m := m) E)) =
      resolventMat κ (scaledGram (m := m) E) := by
  have hsymm := scaledGram_symm (m := m) E
  have hnonneg : ∀ x, 0 ≤ dot x (mv (scaledGram (m := m) E) x) :=
    scaledGram_quad_nonneg (m := m) E
  have hdet := ResolventAlgebra.inv_add_smul_I_det_ne_zero
    (S := scaledGram (m := m) E) hsymm hnonneg hκ
  simpa [resolventMat] using
    ResolventAlgebra.inv_add_smul_I_symm (scaledGram (m := m) E) hsymm (κ := κ) hdet

lemma resolventMat_nonsym_measure_zero (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    (wishartMeasure m p).real
      {S : Mat p p | transp (resolventMat κ S) ≠ resolventMat κ S} = 0 := by
  have hmeas : MeasurableSet
      {S : Mat p p | transp (resolventMat κ S) ≠ resolventMat κ S} :=
    measurableSet_ne_mat (MeasurableAux.measurable_transp (measurable_resolventMat κ))
      (measurable_resolventMat κ)
  exact wishart_measureReal_eq_zero_of_forall_range hmeas
    (fun E => by simpa using resolventMat_scaledGram_symm (m := m) (p := p) κ hκ E)

lemma resolventSqMat_scaledGram_symm {m p : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (E : Fin m → Vec p) :
    transp (resolventSqMat κ (scaledGram (m := m) E)) =
      resolventSqMat κ (scaledGram (m := m) E) := by
  have hK := resolventMat_scaledGram_symm (m := m) (p := p) κ hκ E
  simp [resolventSqMat, transp, Matrix.transpose_mul, hK]

lemma resolventSqMat_nonsym_measure_zero (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    (wishartMeasure m p).real
      {S : Mat p p | transp (resolventSqMat κ S) ≠ resolventSqMat κ S} = 0 := by
  have hmeas : MeasurableSet
      {S : Mat p p | transp (resolventSqMat κ S) ≠ resolventSqMat κ S} :=
    measurableSet_ne_mat (MeasurableAux.measurable_transp (measurable_resolventSqMat κ))
      (measurable_resolventSqMat κ)
  exact wishart_measureReal_eq_zero_of_forall_range hmeas
    (fun E => by simpa using resolventSqMat_scaledGram_symm (m := m) (p := p) κ hκ E)

lemma resolventSResolventMat_scaledGram_symm {m p : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (E : Fin m → Vec p) :
    transp (resolventSResolventMat κ (scaledGram (m := m) E)) =
      resolventSResolventMat κ (scaledGram (m := m) E) := by
  have hK := resolventMat_scaledGram_symm (m := m) (p := p) κ hκ E
  have hS := scaledGram_symm (m := m) E
  simp [resolventSResolventMat, transp, Matrix.transpose_mul, hK, hS, Matrix.mul_assoc]

lemma resolventSResolventMat_nonsym_measure_zero (m p : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    (wishartMeasure m p).real
      {S : Mat p p | transp (resolventSResolventMat κ S) ≠
        resolventSResolventMat κ S} = 0 := by
  have hmeas : MeasurableSet
      {S : Mat p p | transp (resolventSResolventMat κ S) ≠
        resolventSResolventMat κ S} :=
    measurableSet_ne_mat
      (MeasurableAux.measurable_transp (measurable_resolventSResolventMat κ))
      (measurable_resolventSResolventMat κ)
  exact wishart_measureReal_eq_zero_of_forall_range hmeas
    (fun E => by
      simpa using resolventSResolventMat_scaledGram_symm (m := m) (p := p) κ hκ E)

lemma WishartTendstoZero.trace_target
    {m p : ℕ → ℕ} {Q R : ∀ k, Mat (p k) (p k) → ℝ} {z : ∀ k, ℝ} {L C : ℝ}
    (hC : 0 ≤ C) (hz : ∀ k, |z k| ≤ C)
    (hcenter : WishartTendstoZero m (fun k S => Q k S - R k S * z k))
    (htrace : WishartTendstoZero m (fun k S => R k S - L)) :
    WishartTendstoZero m (fun k S => Q k S - L * z k) := by
  have hprod := WishartTendstoZero.bounded_mul (m := m) (p := p) (C := C)
    hC (A := fun k _ => z k) (B := fun k S => R k S - L) (fun k _ => hz k) htrace
  have hsum := hcenter.add hprod
  refine hsum.congr (fun k S => ?_)
  change (Q k S - R k S * z k) + z k * (R k S - L) = Q k S - L * z k
  ring

lemma wishart_resolvent_quad_tendsto
    (m p : ℕ → ℕ) (κ c C : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m
      (fun k S => dot (w k) (mv (resolventMat κ S) (w k)) - f1 κ c * nrm2 (w k)) := by
  have hcenter := wishart_resolvent_quad_centered_tendsto m p κ C hκ hC hp w hw
  have htrace : WishartTendstoZero m
      (fun k S => matTrace (resolventMat κ S) / (p k : ℝ) - f1 κ c) :=
    (wishart_MP_resolvent_trace_tendsto m p κ c hκ hc hp hratio).1
  have hz : ∀ k, |nrm2 (w k)| ≤ C := by
    intro k
    rw [abs_of_nonneg (nrm2_nonneg _)]
    exact hw k
  exact WishartTendstoZero.trace_target hC hz hcenter htrace

lemma wishart_resolventSq_quad_tendsto
    (m p : ℕ → ℕ) (κ c C : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m
      (fun k S => dot (w k) (mv (resolventSqMat κ S) (w k)) -
        (-deriv (fun z => f1 z c) κ) * nrm2 (w k)) := by
  have hcenter := wishart_resolventSq_quad_centered_tendsto m p κ C hκ hC hp w hw
  have htrace : WishartTendstoZero (m := m) (p := p)
      (fun k S => matTrace (resolventSqMat κ S) / (p k : ℝ) -
        (-deriv (fun z => f1 z c) κ)) := by
    have hraw : WishartTendstoZero (m := m) (p := p)
        (fun k S => matTrace (resolventSqMat κ S) / (p k : ℝ) +
          deriv (fun z => f1 z c) κ) :=
      (wishart_MP_resolvent_trace_tendsto m p κ c hκ hc hp hratio).2.1
    refine hraw.congr (fun k S => ?_)
    ring
  have hz : ∀ k, |nrm2 (w k)| ≤ C := by
    intro k
    rw [abs_of_nonneg (nrm2_nonneg _)]
    exact hw k
  exact WishartTendstoZero.trace_target hC hz hcenter htrace

lemma wishart_resolventSResolvent_quad_tendsto
    (m p : ℕ → ℕ) (κ c C : ℝ) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 ≤ C)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (w : ∀ k, Vec (p k)) (hw : ∀ k, nrm2 (w k) ≤ C) :
    WishartTendstoZero m
      (fun k S => dot (w k) (mv (resolventSResolventMat κ S) (w k)) -
        f2 κ c * nrm2 (w k)) := by
  have hcenter := wishart_resolventSResolvent_quad_centered_tendsto m p κ C hκ hC hp w hw
  have htrace : WishartTendstoZero m
      (fun k S => matTrace (resolventSResolventMat κ S) / (p k : ℝ) - f2 κ c) :=
    (wishart_MP_resolvent_trace_tendsto m p κ c hκ hc hp hratio).2.2
  have hz : ∀ k, |nrm2 (w k)| ≤ C := by
    intro k
    rw [abs_of_nonneg (nrm2_nonneg _)]
    exact hw k
  exact WishartTendstoZero.trace_target hC hz hcenter htrace

lemma wishart_resolvent_bilinear_tendsto
    (m p : ℕ → ℕ) (κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (u v : ∀ k, Vec (p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    WishartTendstoZero m
      (fun k S => dot (u k) (mv (resolventMat κ S) (v k)) -
        f1 κ c * dot (u k) (v k)) := by
  refine WishartTendstoZero.polar_combination
    (m := m) (p := p) (F := fun _ => resolventMat κ) (L := f1 κ c) ?_ u v hCu hCv hu hv ?_
  · intro w C hC hw
    exact wishart_resolvent_quad_tendsto m p κ c C hκ hc hC hp hratio w hw
  · intro k
    exact resolventMat_nonsym_measure_zero (m k) (p k) κ hκ

lemma wishart_resolventSq_bilinear_tendsto
    (m p : ℕ → ℕ) (κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (u v : ∀ k, Vec (p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    WishartTendstoZero m
      (fun k S => dot (u k) (mv (resolventSqMat κ S) (v k)) -
        (-deriv (fun z => f1 z c) κ) * dot (u k) (v k)) := by
  refine WishartTendstoZero.polar_combination
    (m := m) (p := p) (F := fun _ => resolventSqMat κ)
    (L := -deriv (fun z => f1 z c) κ) ?_ u v hCu hCv hu hv ?_
  · intro w C hC hw
    exact wishart_resolventSq_quad_tendsto m p κ c C hκ hc hC hp hratio w hw
  · intro k
    exact resolventSqMat_nonsym_measure_zero (m k) (p k) κ hκ

lemma wishart_resolventSResolvent_bilinear_tendsto
    (m p : ℕ → ℕ) (κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (u v : ∀ k, Vec (p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    WishartTendstoZero m
      (fun k S => dot (u k) (mv (resolventSResolventMat κ S) (v k)) -
        f2 κ c * dot (u k) (v k)) := by
  refine WishartTendstoZero.polar_combination
    (m := m) (p := p) (F := fun _ => resolventSResolventMat κ) (L := f2 κ c) ?_
    u v hCu hCv hu hv ?_
  · intro w C hC hw
    exact wishart_resolventSResolvent_quad_tendsto m p κ c C hκ hc hC hp hratio w hw
  · intro k
    exact resolventSResolventMat_nonsym_measure_zero (m k) (p k) κ hκ

lemma exists_abs_bound_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |f k| ≤ C := by
  have hev := hf.eventually (Metric.ball_mem_nhds L zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let S := Finset.sum (Finset.range N) (fun j => |f j|)
  let C := max (|L| + 1) S
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ |L| + 1) (le_max_left _ _), ?_⟩
  intro k
  by_cases hk : k < N
  · have hle : |f k| ≤ S :=
      Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr hk)
    exact hle.trans (le_max_right _ _)
  · have hkN : N ≤ k := Nat.le_of_not_gt hk
    have hmem := hN k hkN
    have hdist : |f k - L| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hmem
    have htri : |f k| ≤ |f k - L| + |L| := by
      have h := abs_add_le (f k - L) L
      simpa [sub_add_cancel] using h
    have h2 : |f k| ≤ |L| + 1 := by linarith
    exact h2.trans (le_max_left _ _)

lemma exists_nrm2_bound_of_tendsto {p : ℕ → ℕ} {v : ∀ k, Vec (p k)} {L : ℝ}
    (hv : Tendsto (fun k => nrm2 (v k)) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, nrm2 (v k) ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_abs_bound_of_tendsto hv
  refine ⟨C, hC, fun k => ?_⟩
  simpa [abs_of_nonneg (nrm2_nonneg (v k))] using hb k

lemma model_resolvent_bilinear_littleOp (M : Model Ω) (hM : PaperAssumptions M)
    (u v : ∀ k, Vec (M.P.p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    LittleOp M.μ (fun k ω =>
      dot (u k) (mv (M.Kres k ω) (v k)) - M.f1lim * dot (u k) (v k)) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    dot (u k) (mv (resolventMat M.P.κ1 S) (v k)) -
      f1 M.P.κ1 M.c1lim * dot (u k) (v k)
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact (measurable_resolvent_bilinear M.P.κ1 (u k) (v k)).sub measurable_const
  have hW := wishart_resolvent_bilinear_tendsto (fun k => rn M.P k) M.P.p
    M.P.κ1 M.c1lim hκ hc hp hratio u v hCu hCv hu hv
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.Kres_eq_resolventMat, Model.f1lim])

lemma model_resolventSq_bilinear_littleOp (M : Model Ω) (hM : PaperAssumptions M)
    (u v : ∀ k, Vec (M.P.p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    LittleOp M.μ (fun k ω =>
      dot (u k) (mv (M.Kres k ω * M.Kres k ω) (v k)) -
        (-deriv (fun z => f1 z M.c1lim) M.P.κ1) * dot (u k) (v k)) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    dot (u k) (mv (resolventSqMat M.P.κ1 S) (v k)) -
      (-deriv (fun z => f1 z M.c1lim) M.P.κ1) * dot (u k) (v k)
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact (measurable_resolventSq_bilinear M.P.κ1 (u k) (v k)).sub measurable_const
  have hW := wishart_resolventSq_bilinear_tendsto (fun k => rn M.P k) M.P.p
    M.P.κ1 M.c1lim hκ hc hp hratio u v hCu hCv hu hv
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.Kres_sq_eq_resolventSqMat])

lemma model_resolventSResolvent_bilinear_littleOp (M : Model Ω) (hM : PaperAssumptions M)
    (u v : ∀ k, Vec (M.P.p k)) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu : ∀ k, nrm2 (u k) ≤ Cu) (hv : ∀ k, nrm2 (v k) ≤ Cv) :
    LittleOp M.μ (fun k ω =>
      dot (u k) (mv (M.KSK k ω) (v k)) - M.f2lim * dot (u k) (v k)) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let F : ∀ k, Mat (M.P.p k) (M.P.p k) → ℝ := fun k S =>
    dot (u k) (mv (resolventSResolventMat M.P.κ1 S) (v k)) -
      f2 M.P.κ1 M.c1lim * dot (u k) (v k)
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    exact (measurable_resolventSResolvent_bilinear M.P.κ1 (u k) (v k)).sub measurable_const
  have hW := wishart_resolventSResolvent_bilinear_tendsto (fun k => rn M.P k) M.P.p
    M.P.κ1 M.c1lim hκ hc hp hratio u v hCu hCv hu hv
  have hmain := model_littleOp_of_wishart M hM F hFmeas hW
  refine ProbabilityLemmas.LittleOp.congr M.μ hmain ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.KSK_eq_resolventSResolventMat, Model.f2lim])

lemma tendsto_p_div_n (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => (M.P.p k : ℝ) / (M.P.n k : ℝ)) atTop
      (𝓝 (M.c1lim * (1 - M.c2lim))) := by
  have hprod : Tendsto (fun k => c1n M.P k *
      ((rn M.P k : ℝ) / (M.P.n k : ℝ))) atTop
      (𝓝 (M.c1lim * (1 - M.c2lim))) :=
    hM.c1_limit.mul (DimensionLimits.tendsto_rn_div_n M hM)
  refine hprod.congr' ?_
  filter_upwards [DimensionLimits.eventually_rn_pos M hM, hM.n_pos] with k hrn hn
  have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hrnne : (rn M.P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  unfold c1n
  field_simp [hnne, hrnne]

lemma model_V3_tendstoProb_V4 (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ M.V3 M.V4 := by
  have hTrace : LittleOp M.μ (fun k ω =>
      matTrace (M.KSK k ω) / (M.P.p k : ℝ) - M.f2lim) :=
    model_resolventSResolvent_trace_littleOp M hM
  have hTraceProb : TendstoProb M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.p k : ℝ)) M.f2lim := by
    have hconst : TendstoProb M.μ (fun _ _ => M.f2lim) M.f2lim :=
      ProbabilityLemmas.tendstoProb_const M.μ M.f2lim
    have hsum := ProbabilityLemmas.tendstoProb_add_little M.μ hconst hTrace
    refine ProbabilityLemmas.TendstoProb.congr M.μ hsum ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      ring)
  have hRatioProb : TendstoProb M.μ
      (fun k _ => (M.P.p k : ℝ) / (M.P.n k : ℝ)) (M.c1lim * (1 - M.c2lim)) :=
    DataIntegral.tendstoProb_of_tendsto M.μ (tendsto_p_div_n M hM)
  have hScaledTraceRaw := ProbabilityLemmas.TendstoProb.mul M.μ hRatioProb hTraceProb
  have hTraceDivN : TendstoProb M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.n k : ℝ))
      (M.c1lim * (1 - M.c2lim) * M.f2lim) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hScaledTraceRaw ?_
    filter_upwards [DimensionLimits.eventually_p_pos M hM] with k hp
    filter_upwards with ω
    have hpne : (M.P.p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
    field_simp [hpne]
  have hβbound := exists_nrm2_bound_of_tendsto (p := M.P.p) (v := M.P.βA) hM.signal_b
  obtain ⟨Cβ, hCβ, hβle⟩ := hβbound
  have hBilin := model_resolventSResolvent_bilinear_littleOp M hM
    M.P.βA M.P.βA hCβ hCβ hβle hβle
  have hβself : TendstoProb M.μ
      (fun k _ => M.f2lim * nrm2 (M.P.βA k)) (M.f2lim * M.bA) :=
    DataIntegral.tendstoProb_of_tendsto M.μ (hM.signal_b.const_mul M.f2lim)
  have hβsum := ProbabilityLemmas.tendstoProb_add_little M.μ hβself hBilin
  have hBilinProb : TendstoProb M.μ
      (fun k ω => dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)))
      (M.f2lim * M.bA) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hβsum ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [nrm2])
  let cA : ℝ := M.alpha * M.biasLim ^ 2
  have hV3first : TendstoProb M.μ
      (fun k ω => (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2 *
        M.f5SigmaB * matTrace (M.KSK k ω))
      (cA * M.f5SigmaB * (M.c1lim * (1 - M.c2lim) * M.f2lim)) := by
    have h := ProbabilityLemmas.TendstoProb.const_mul M.μ
      (cA * M.f5SigmaB) hTraceDivN
    refine ProbabilityLemmas.TendstoProb.congr M.μ h ?_
    filter_upwards [hM.n_pos] with k hn
    filter_upwards with ω
    have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    dsimp [cA]
    field_simp [hnne]
  have hV3second : TendstoProb M.μ
      (fun k ω => M.alpha * M.biasLim ^ 2 *
        dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)))
      (cA * (M.f2lim * M.bA)) := by
    simpa [cA] using
      ProbabilityLemmas.TendstoProb.const_mul M.μ cA hBilinProb
  have hV3sum := ProbabilityLemmas.TendstoProb.add M.μ hV3first hV3second
  have hLimit : cA * M.f5SigmaB * (M.c1lim * (1 - M.c2lim) * M.f2lim) +
      cA * (M.f2lim * M.bA) = M.V4 := by
    have hne : (1 - M.c2lim) ≠ 0 := ne_of_gt (sub_pos.mpr hM.c2_lt_one)
    have hcancel : M.alpha * (1 - M.c2lim) = 1 := by
      rw [hM.alpha_eq]
      field_simp [hne]
    unfold Model.V4
    dsimp [cA]
    linear_combination
      (M.c1lim * M.biasLim ^ 2 * M.f5SigmaB * M.f2lim) * hcancel
  have hV3 : TendstoProb M.μ M.V3 M.V4 := by
    have hV3' : TendstoProb M.μ
        (fun k ω =>
          (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2 * M.f5SigmaB *
              matTrace (M.KSK k ω) +
            M.alpha * M.biasLim ^ 2 *
              dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))) M.V4 := by
      simpa [hLimit] using hV3sum
    exact ProbabilityLemmas.TendstoProb.congr M.μ hV3' (Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [Model.V3]))
  exact hV3

namespace ResolventAlgebra

open Basic

lemma HkapMat_transpose (P : Params) (k : ℕ) (B : Mat (P.n k) (P.d k + 1))
    (E : Mat (P.n k) (P.p k)) :
    transp (HkapMat P k B E) = HkapMat P k B E := by
  unfold HkapMat transp
  simp [Matrix.transpose_add, Matrix.transpose_mul]

lemma HkapInv_transpose (P : Params) (k : ℕ) (B : Mat (P.n k) (P.d k + 1))
    (E : Mat (P.n k) (P.p k)) :
    transp (HkapInv P k B E) = HkapInv P k B E := by
  unfold HkapInv
  by_cases hdet : (HkapMat P k B E).det = 0
  · simp [matInv, hdet]
  · rw [matInv_eq_inv _ hdet]
    change (HkapMat P k B E)⁻¹.transpose = (HkapMat P k B E)⁻¹
    have hH : (HkapMat P k B E).transpose = HkapMat P k B E := by
      simpa [transp] using HkapMat_transpose P k B E
    rw [Matrix.transpose_nonsing_inv, hH, ← matInv_eq_inv _ hdet]

end ResolventAlgebra

lemma Model.Kres_transpose (M : Model Ω) (k : ℕ) (ω : Ω) :
    transp (M.Kres k ω) = M.Kres k ω := by
  simpa [Model.Kres] using
    ResolventAlgebra.HkapInv_transpose M.P k (M.Ba k ω) (M.Ea k ω)

lemma model_thetaBase_nrm2_eq (M : Model Ω) (k : ℕ) (ω : Ω)
    (hκ : 0 < M.P.κ1) (hrn : 0 < rn M.P k) :
    nrm2 (thetaBase M.P k (M.B k ω) (M.E k ω)) =
      nrm2 (M.P.θM k) -
        2 * M.P.κ1 * dot (M.P.θM k) (mv (M.Kres k ω) (M.P.θM k)) +
        M.P.κ1 ^ 2 *
          dot (M.P.θM k) (mv (M.Kres k ω * M.Kres k ω) (M.P.θM k)) := by
  let θ := M.P.θM k
  let K := M.Kres k ω
  have hθ : thetaBase M.P k (M.B k ω) (M.E k ω) =
      θ - M.P.κ1 • mv K θ := by
    rw [ResolventAlgebra.thetaBase_eq_of_rn_pos M.P k hrn hκ (M.B k ω) (M.E k ω)]
    simp [θ, K, Model.Kres, Model.Ba, Model.Ea, Model.B, Model.E, foldB, foldE]
  have hKt : transp K = K := Model.Kres_transpose M k ω
  have hcomm : dot (mv K θ) θ = dot θ (mv K θ) := by
    have h := Basic.dot_mv θ K θ
    rw [hKt] at h
    exact h.symm
  have hvv : dot (mv K θ) (mv K θ) = dot θ (mv (K * K) θ) := by
    have h := Basic.dot_mv θ K (mv K θ)
    rw [hKt] at h
    have h2 : dot θ (mv K (mv K θ)) = dot θ (mv (K * K) θ) := by
      simp [mv, Matrix.mulVec_mulVec]
    exact h.symm.trans h2
  rw [hθ]
  change dot (θ - M.P.κ1 • mv K θ) (θ - M.P.κ1 • mv K θ) = _
  simp only [Basic.dot_sub_left, Basic.dot_sub_right,
    Basic.dot_smul_left, Basic.dot_smul_right]
  rw [hcomm, hvv]
  simp [nrm2, θ]
  ring

lemma model_thetaBase_nrm2_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω =>
      nrm2 (thetaBase M.P k (M.B k ω) (M.E k ω)) -
        (1 - 2 * M.P.κ1 * M.f1lim -
            M.P.κ1 ^ 2 * deriv (fun z => f1 z M.c1lim) M.P.κ1) *
          nrm2 (M.P.θM k)) := by
  let κ := M.P.κ1
  let C : ℝ := 1 - 2 * κ * M.f1lim - κ ^ 2 * deriv (fun z => f1 z M.c1lim) κ
  have hκ : 0 < κ := lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1
  obtain ⟨Cθ, hCθ, hθle⟩ :=
    exists_nrm2_bound_of_tendsto (p := M.P.p) (v := M.P.θM) hM.signal_t
  let X1 : ℕ → Ω → ℝ := fun k ω =>
    dot (M.P.θM k) (mv (M.Kres k ω) (M.P.θM k))
  let X2 : ℕ → Ω → ℝ := fun k ω =>
    dot (M.P.θM k) (mv (M.Kres k ω * M.Kres k ω) (M.P.θM k))
  let L1 : ℕ → Ω → ℝ := fun k ω =>
    X1 k ω - M.f1lim * dot (M.P.θM k) (M.P.θM k)
  let L2 : ℕ → Ω → ℝ := fun k ω =>
    X2 k ω - (-deriv (fun z => f1 z M.c1lim) κ) * dot (M.P.θM k) (M.P.θM k)
  have hL1 : LittleOp M.μ L1 := by
    simpa [L1, X1] using
      model_resolvent_bilinear_littleOp M hM M.P.θM M.P.θM
        hCθ hCθ hθle hθle
  have hL2 : LittleOp M.μ L2 := by
    simpa [L2, X2, κ] using
      model_resolventSq_bilinear_littleOp M hM M.P.θM M.P.θM
        hCθ hCθ hθle hθle
  have hcomb : LittleOp M.μ (fun k ω =>
      (-2 * κ) * L1 k ω + κ ^ 2 * L2 k ω) := by
    exact ProbabilityLemmas.LittleOp.add M.μ
      (ProbabilityLemmas.LittleOp.const_mul M.μ (-2 * κ) hL1)
      (ProbabilityLemmas.LittleOp.const_mul M.μ (κ ^ 2) hL2)
  refine ProbabilityLemmas.LittleOp.congr M.μ hcomb ?_
  filter_upwards [DimensionLimits.eventually_rn_pos M hM] with k hrn
  filter_upwards with ω
  rw [model_thetaBase_nrm2_eq M k ω hκ hrn]
  simp [L1, L2, X1, X2, C, κ, nrm2]
  ring

lemma model_W2_sub_W3_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => M.W2 k ω - M.W3 k ω) := by
  let κ := M.P.κ1
  let C : ℝ := 1 - 2 * κ * M.f1lim - κ ^ 2 * deriv (fun z => f1 z M.c1lim) κ
  let D : ℕ → Ω → ℝ := fun k ω =>
    nrm2 (thetaBase M.P k (M.B k ω) (M.E k ω)) -
      C * nrm2 (M.P.θM k)
  let A : ℕ → Ω → ℝ := fun k ω =>
    (biasN M.P k) ^ 2 * D k ω +
      ((biasN M.P k) ^ 2 - M.biasLim ^ 2) * C * nrm2 (M.P.θM k)
  have hD : LittleOp M.μ D := by
    simpa [D, C, κ] using model_thetaBase_nrm2_littleOp M hM
  have hBiasSq : Tendsto (fun k => (biasN M.P k) ^ 2) atTop
      (𝓝 (M.biasLim ^ 2)) :=
    (DimensionLimits.tendsto_biasN M hM).pow 2
  have hBiasSqProb : TendstoProb M.μ
      (fun k _ => (biasN M.P k) ^ 2) (M.biasLim ^ 2) :=
    DataIntegral.tendstoProb_of_tendsto M.μ hBiasSq
  have hBiasSqOp : OpBounded M.μ (fun k _ => (biasN M.P k) ^ 2) :=
    ProbabilityLemmas.OpBounded.of_tendstoProb M.μ hBiasSqProb
  have hA1 : LittleOp M.μ (fun k ω => (biasN M.P k) ^ 2 * D k ω) :=
    ProbabilityLemmas.OpBounded.mul_littleOp M.μ hBiasSqOp hD
  have hdet : Tendsto (fun k =>
      ((biasN M.P k) ^ 2 - M.biasLim ^ 2) * C * nrm2 (M.P.θM k))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (biasN M.P k) ^ 2 - M.biasLim ^ 2) atTop (𝓝 0) := by
      have h := hBiasSq.sub (tendsto_const_nhds (x := M.biasLim ^ 2))
      simpa only [sub_self] using h
    have hmul := (h0.mul (tendsto_const_nhds (x := C))).mul hM.signal_t
    simpa using hmul
  have hA2 : LittleOp M.μ (fun k _ =>
      ((biasN M.P k) ^ 2 - M.biasLim ^ 2) * C * nrm2 (M.P.θM k)) :=
    DataIntegral.littleOp_of_tendsto_zero M.μ hdet
  have hA : LittleOp M.μ A := by
    simpa [A] using ProbabilityLemmas.LittleOp.add M.μ hA1 hA2
  have hNE : TendstoProb M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) M.f5SigmaB :=
    DataIntegral.tendstoProb_n_e1InvB M hM
  have hNEOp : OpBounded M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) :=
    ProbabilityLemmas.OpBounded.of_tendstoProb M.μ hNE
  have hprod := ProbabilityLemmas.OpBounded.mul_littleOp M.μ hNEOp hA
  refine ProbabilityLemmas.LittleOp.congr M.μ hprod ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [A, D, C, κ, Model.W2, Model.W3, nrm2]
    ring)

lemma model_W3_tendstoProb_W4 (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ M.W3 M.W4 := by
  let κ := M.P.κ1
  let C : ℝ := 1 - 2 * κ * M.f1lim - κ ^ 2 * deriv (fun z => f1 z M.c1lim) κ
  let F : ℕ → Ω → ℝ := fun k ω =>
    (M.P.n k : ℝ) * M.e1InvB k ω * (M.biasLim ^ 2 * C * nrm2 (M.P.θM k))
  have hNE : TendstoProb M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) M.f5SigmaB :=
    DataIntegral.tendstoProb_n_e1InvB M hM
  have hTheta : TendstoProb M.μ
      (fun k _ => M.biasLim ^ 2 * C * nrm2 (M.P.θM k))
      (M.biasLim ^ 2 * C * M.tM) :=
    DataIntegral.tendstoProb_of_tendsto M.μ (hM.signal_t.const_mul _)
  have hFraw := ProbabilityLemmas.TendstoProb.mul M.μ hNE hTheta
  have hF : TendstoProb M.μ F
      (M.f5SigmaB * (M.biasLim ^ 2 * C * M.tM)) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hFraw ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [F])
  have hLim : M.f5SigmaB * (M.biasLim ^ 2 * C * M.tM) = M.W4 := by
    unfold Model.W4
    dsimp [C, κ]
    ring
  have hF' : TendstoProb M.μ F M.W4 := by
    simpa [hLim] using hF
  refine ProbabilityLemmas.TendstoProb.congr M.μ hF' ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [F, Model.W3, C, κ]
    ring)

lemma matInv_smul_eq_smul_matInv {p : ℕ} (A : Mat p p) {c : ℝ} (hc : c ≠ 0) :
    matInv (c • A) = c⁻¹ • matInv A := by
  by_cases hA : A.det = 0
  · have hdet : (c • A).det = 0 := by
      rw [Matrix.det_smul]
      exact mul_eq_zero.mpr (Or.inr hA)
    simp [matInv, hdet, hA]
  · have hdet : (c • A).det ≠ 0 := by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hc) hA
    rw [matInv_eq_inv _ hdet, matInv_eq_inv _ hA]
    letI : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul A c (isUnit_iff_ne_zero.mpr hA)]
    simp

lemma Model.e1InvScaledB_eq_of_n_pos (M : Model Ω) (k : ℕ) (ω : Ω)
    (hn : 0 < M.P.n k) :
    M.e1InvScaledB k ω = (M.P.n k : ℝ) * M.e1InvB k ω := by
  let e := evec (0 : Fin (M.P.d k + 1))
  let Bb := M.Bb k ω
  let G := transp Bb * Bb
  have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hG := matInv_smul_eq_smul_matInv (p := M.P.d k + 1) G
    (c := ((M.P.n k : ℝ)⁻¹)) (inv_ne_zero hnne)
  simp only [Model.e1InvScaledB, Model.e1InvB, e1InvMat]
  change dot e (mv (matInv (((M.P.n k : ℝ)⁻¹) • G)) e) =
    (M.P.n k : ℝ) * dot e (mv (matInv G) e)
  rw [hG]
  simp only [mv, Matrix.smul_mulVec, Basic.dot_smul_left]
  have hcancel : (((M.P.n k : ℝ)⁻¹)⁻¹) = (M.P.n k : ℝ) := inv_inv _
  simp [hcancel, e, G, Bb]

lemma model_trace_div_n_tendstoProb (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.n k : ℝ))
      (M.c1lim * (1 - M.c2lim) * M.f2lim) := by
  have hTrace : LittleOp M.μ (fun k ω =>
      matTrace (M.KSK k ω) / (M.P.p k : ℝ) - M.f2lim) :=
    model_resolventSResolvent_trace_littleOp M hM
  have hTraceProb : TendstoProb M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.p k : ℝ)) M.f2lim := by
    have hconst : TendstoProb M.μ (fun _ _ => M.f2lim) M.f2lim :=
      ProbabilityLemmas.tendstoProb_const M.μ M.f2lim
    have hsum := ProbabilityLemmas.tendstoProb_add_little M.μ hconst hTrace
    refine ProbabilityLemmas.TendstoProb.congr M.μ hsum ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      ring)
  have hRatioProb : TendstoProb M.μ
      (fun k _ => (M.P.p k : ℝ) / (M.P.n k : ℝ)) (M.c1lim * (1 - M.c2lim)) :=
    DataIntegral.tendstoProb_of_tendsto M.μ (tendsto_p_div_n M hM)
  have hScaledTraceRaw := ProbabilityLemmas.TendstoProb.mul M.μ hRatioProb hTraceProb
  refine ProbabilityLemmas.TendstoProb.congr M.μ hScaledTraceRaw ?_
  filter_upwards [DimensionLimits.eventually_p_pos M hM] with k hp
  filter_upwards with ω
  have hpne : (M.P.p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  field_simp [hpne]

lemma model_V2_sub_V3_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => M.V2 k ω - M.V3 k ω) := by
  have hTraceDivN := model_trace_div_n_tendstoProb M hM
  have hTraceDivNOp : OpBounded M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.n k : ℝ)) :=
    ProbabilityLemmas.OpBounded.of_tendstoProb M.μ hTraceDivN
  have hNE : TendstoProb M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) M.f5SigmaB :=
    DataIntegral.tendstoProb_n_e1InvB M hM
  have hEminus : LittleOp M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω - M.f5SigmaB) := hNE
  have hProd := ProbabilityLemmas.OpBounded.mul_littleOp M.μ
    hTraceDivNOp hEminus
  have hConst := ProbabilityLemmas.LittleOp.const_mul M.μ
    (M.alpha * M.biasLim ^ 2) hProd
  refine ProbabilityLemmas.LittleOp.congr M.μ hConst ?_
  filter_upwards [hM.n_pos] with k hn
  filter_upwards with ω
  have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simp only [Model.V2, Model.V3]
  rw [Model.e1InvScaledB_eq_of_n_pos M k ω hn]
  field_simp [hnne]
  ring

lemma integral_prod_bounded_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : Measurable F) (hFb : ∀ p, |F p| ≤ 1) :
    (∫ p, F p ∂(μ.prod ν)) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ := by
  apply MeasureTheory.integral_prod
  exact Integrable.of_bound hF.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hFb p))

lemma integral_raw_BE_real (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    {F : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) → ℝ}
    (hF : Measurable F) (hFb : ∀ p, |F p| ≤ 1) :
    (∫ ω, F (M.B k ω, M.E k ω) ∂M.μ) =
      ∫ b, ∫ ea, ∫ eb, F (b, (ea, eb))
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hpair : Measurable (fun ω => (M.B k ω, M.E k ω)) := hB.prodMk hE
  calc
    (∫ ω, F (M.B k ω, M.E k ω) ∂M.μ)
        = ∫ p, F p ∂(M.μ.map (fun ω => (M.B k ω, M.E k ω))) := by
          exact (MeasureTheory.integral_map hpair.aemeasurable
            hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((M.BLaw k).prod (M.ELaw k)) := by
          rw [DataIntegral.data_law_BE M hM k]
    _ = ∫ b, ∫ e, F (b, e) ∂(M.ELaw k) ∂(M.BLaw k) :=
          integral_prod_bounded_real hF hFb
    _ = ∫ b, ∫ ea, ∫ eb, F (b, (ea, eb))
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂(M.BLaw k) := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro b
          have hFsec : Measurable (fun e : EData (M.P.n k) (M.P.p k) => F (b, e)) :=
            hF.comp (measurable_const.prodMk measurable_id)
          have hFsecb : ∀ e, |F (b, e)| ≤ 1 := fun e => hFb (b, e)
          simpa [Model.ELaw, stdNormalMatrix] using
            integral_prod_bounded_real (μ := stdNormalMatrix (M.P.n k) (M.P.p k))
              (ν := stdNormalMatrix (M.P.n k) (M.P.p k)) hFsec hFsecb

lemma lintegral_raw_BE (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    {F : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ ω, F (M.B k ω, M.E k ω) ∂M.μ) =
      ∫⁻ b, ∫⁻ ea, ∫⁻ eb, F (b, (ea, eb))
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hpair : Measurable (fun ω => (M.B k ω, M.E k ω)) := hB.prodMk hE
  calc
    (∫⁻ ω, F (M.B k ω, M.E k ω) ∂M.μ)
        = ∫⁻ p, F p ∂(M.μ.map (fun ω => (M.B k ω, M.E k ω))) := by
          rw [lintegral_map hF hpair]
    _ = ∫⁻ p, F p ∂((M.BLaw k).prod (M.ELaw k)) := by
          rw [DataIntegral.data_law_BE M hM k]
    _ = ∫⁻ b, ∫⁻ e, F (b, e) ∂(M.ELaw k) ∂(M.BLaw k) := by
          exact MeasureTheory.lintegral_prod F hF.aemeasurable
    _ = ∫⁻ b, ∫⁻ ea, ∫⁻ eb, F (b, (ea, eb))
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂(M.BLaw k) := by
          refine lintegral_congr fun b => ?_
          have hFsec : Measurable (fun e : EData (M.P.n k) (M.P.p k) =>
              F (b, e)) :=
            hF.comp (measurable_const.prodMk measurable_id)
          simpa [Model.ELaw, stdNormalMatrix] using
            (MeasureTheory.lintegral_prod
              (fun e : EData (M.P.n k) (M.P.p k) => F (b, e))
              hFsec.aemeasurable)

lemma measureReal_le_of_lintegral_ofReal_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hlin : (∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂μ) ≤ ENNReal.ofReal K) :
    μ.real {ω | ε ≤ |f ω|} ≤ K / ε ^ 2 := by
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((f ω) ^ 2)
  have hg_meas : Measurable g := by
    have hf2 : Measurable (fun ω => (f ω) ^ 2) := by
      simpa [pow_two] using hf.mul hf
    exact ENNReal.measurable_ofReal.comp hf2
  let s : Set Ω := {ω | ε ≤ |f ω|}
  have hs : MeasurableSet s := by
    exact measurableSet_le measurable_const
      ((continuous_abs.measurable).comp hf)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsub : s ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ g ω} := by
    intro ω hω
    dsimp [g]
    apply ENNReal.ofReal_le_ofReal
    have hsquare : ε ^ 2 ≤ |f ω| ^ 2 := by
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hε.le] using hω)
    simpa [sq_abs] using hsquare
  have hmark := MeasureTheory.mul_meas_ge_le_lintegral₀
    (μ := μ) (f := g) hg_meas.aemeasurable (ENNReal.ofReal (ε ^ 2))
  have hmul : ENNReal.ofReal (ε ^ 2) * μ s ≤ ENNReal.ofReal K := by
    calc
      ENNReal.ofReal (ε ^ 2) * μ s
          ≤ ENNReal.ofReal (ε ^ 2) * μ {ω | ENNReal.ofReal (ε ^ 2) ≤ g ω} := by
              gcongr
      _ ≤ ∫⁻ ω, g ω ∂μ := hmark
      _ ≤ ENNReal.ofReal K := hlin
  have hε2_ne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have hε2_ne_top : ENNReal.ofReal (ε ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hdiv : μ s ≤ ENNReal.ofReal K / ENNReal.ofReal (ε ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hε2_ne0) (Or.inl hε2_ne_top)).2 (by
      rw [mul_comm]
      exact hmul)
  rw [← ENNReal.ofReal_div_of_pos hε2_pos] at hdiv
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv
  have hreal_rhs_nonneg : 0 ≤ K / ε ^ 2 := div_nonneg hK (sq_nonneg ε)
  simpa [Measure.real, s, ENNReal.toReal_ofReal hreal_rhs_nonneg] using hreal_le

lemma measureReal_BE_set (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    {S : Set (BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k))}
    (hS : MeasurableSet S) :
    M.μ.real {ω | (M.B k ω, M.E k ω) ∈ S} =
      ∫ b, ∫ ea, ∫ eb, (if (b, (ea, eb)) ∈ S then (1 : ℝ) else 0)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
  let F : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) → ℝ :=
    S.indicator (fun _ => (1 : ℝ))
  have hFmeas : Measurable F := measurable_const.indicator hS
  have hFb : ∀ p, |F p| ≤ 1 := by
    intro p
    by_cases hp : p ∈ S <;> simp [F, hp]
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hpair : Measurable (fun ω => (M.B k ω, M.E k ω)) := hB.prodMk hE
  have hSpre : MeasurableSet {ω : Ω | (M.B k ω, M.E k ω) ∈ S} := hS.preimage hpair
  have hleft : (∫ ω, F (M.B k ω, M.E k ω) ∂M.μ) =
      M.μ.real {ω | (M.B k ω, M.E k ω) ∈ S} := by
    have hfun : (fun ω => F (M.B k ω, M.E k ω)) =
        ({ω : Ω | (M.B k ω, M.E k ω) ∈ S}).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : (M.B k ω, M.E k ω) ∈ S <;> simp [F, hω]
    rw [hfun, MeasureTheory.integral_indicator hSpre, MeasureTheory.setIntegral_const]
    simp
  calc
    M.μ.real {ω | (M.B k ω, M.E k ω) ∈ S}
        = ∫ ω, F (M.B k ω, M.E k ω) ∂M.μ := hleft.symm
    _ = ∫ b, ∫ ea, ∫ eb, F (b, (ea, eb))
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂(M.BLaw k) := integral_raw_BE_real M hM k hFmeas hFb
    _ = ∫ b, ∫ ea, ∫ eb, (if (b, (ea, eb)) ∈ S then (1 : ℝ) else 0)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂(M.BLaw k) := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro b
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro ea
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro eb
          by_cases hmem : (b, (ea, eb)) ∈ S <;> simp [F, hmem]

lemma stdNormalVec_comp_orth_integrable {p : ℕ} (O : Mat p p)
    (hO : transp O * O = 1) {f : Vec p → ℝ} (hf_meas : Measurable f)
    (hf : Integrable f (stdNormalVec p)) :
    Integrable (fun x => f (mv O x)) (stdNormalVec p) := by
  let Oclin := WishartTools.vecOrthCLM O
  have hmap : (stdNormalVec p).map Oclin = stdNormalVec p :=
    WishartTools.stdNormalVec_orth_invariant O hO
  have hmap_int : Integrable f (Measure.map Oclin (stdNormalVec p)) := by
    rw [hmap]
    exact hf
  have hfm : AEStronglyMeasurable f (Measure.map Oclin (stdNormalVec p)) :=
    hmap_int.aestronglyMeasurable
  have hcomp := (MeasureTheory.integrable_map_measure hfm
    Oclin.continuous.measurable.aemeasurable).mp hmap_int
  simpa [Function.comp, Oclin, WishartTools.vecOrthCLM, WishartTools.vecMulLin] using hcomp

lemma integrable_diag_quad_sq {p : ℕ} (l : Fin p → ℝ) :
    Integrable (fun x : Vec p => (dot x (mv (Matrix.diagonal l) x)) ^ 2)
      (stdNormalVec p) := by
  have hfun : (fun x : Vec p => (dot x (mv (Matrix.diagonal l) x)) ^ 2) =
      fun x => ∑ i : Fin p, ∑ j : Fin p,
        l i * l j * ((x i) ^ 2 * (x j) ^ 2) := by
    funext x
    have hdiag : dot x (mv (Matrix.diagonal l) x) =
        ∑ i : Fin p, l i * (x i) ^ 2 := by
      simp only [dot, dotProduct, mv, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
        ring
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
      · intro hi; simp at hi
    rw [hdiag]
    simp only [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hfun]
  exact integrable_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ (fun j _ => by
      have h := FiniteCenterInternal.integrable_coord_sq_mul i j
      simpa [stdNormalVec] using h.const_mul (l i * l j)))

lemma integrable_stdNormalVec_quad_sq {p : ℕ} (A : Mat p p)
    (hA : transp A = A) :
    Integrable (fun x : Vec p => (dot x (mv A x)) ^ 2) (stdNormalVec p) := by
  have hHerm : A.IsHermitian := isHermitian_of_transp hA
  let Q : Mat p p := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let l : Fin p → ℝ := hHerm.eigenvalues
  let D : Mat p p := Matrix.diagonal l
  let O : Mat p p := transp Q
  have hQr : Q * transp Q = 1 := eigenvectorUnitary_right_orth A hHerm
  have hO : transp O * O = 1 := by
    simpa [O, transp] using hQr
  have hspec : A = conjMat O D := by
    dsimp [O, D, l, Q, conjMat]
    simpa [transp] using spectral_eq A hHerm
  have hfun : (fun x : Vec p => (dot x (mv A x)) ^ 2) =
      fun x => (dot (mv O x) (mv D (mv O x))) ^ 2 := by
    funext x
    rw [hspec]
    exact congrArg (fun z : ℝ => z ^ 2) (quad_conjMat O D x)
  rw [hfun]
  let f : Vec p → ℝ := fun x => (dot x (mv D x)) ^ 2
  have hdiag : (fun x : Vec p => dot x (mv D x)) =
        fun x => ∑ i : Fin p, l i * (x i) ^ 2 := by
    funext x
    simp only [dot, dotProduct, mv, Matrix.mulVec, D, Matrix.diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [hij]
    · intro hi; simp at hi
  have hf_meas : Measurable f := by
    have hfun' : f = fun x => (∑ i : Fin p, l i * (x i) ^ 2) ^ 2 := by
      funext x
      simp [f, congr_fun hdiag x]
    rw [hfun']
    fun_prop
  have hf_int : Integrable f (stdNormalVec p) := by
    simpa [f, D] using integrable_diag_quad_sq l
  simpa [f] using stdNormalVec_comp_orth_integrable (f := f) O hO hf_meas hf_int

lemma integrable_stdNormalMatrix_transpose_mulVec_quad {m n : ℕ}
    (q : Vec m) (A : Mat n n) (hA : transp A = A) :
    Integrable (fun E : Fin m → Vec n =>
      dot (mv (transp E) q) (mv A (mv (transp E) q)))
      (stdNormalMatrix m n) := by
  let T := transposeMulVecCLM (m := m) (n := n) q
  let s := Real.sqrt (dot q q)
  let f : Vec n → ℝ := fun x => dot x (mv A x)
  have hbase : Integrable f (stdNormalVec n) := integrable_stdNormalVec_quad A hA
  have hf_cont : Continuous f := by fun_prop
  have hscale : Integrable (fun x : Vec n => f (scaleVecCLM n s x)) (stdNormalVec n) := by
    have hfun : (fun x : Vec n => f (scaleVecCLM n s x)) =
        fun x => (dot q q) * f x := by
      funext x
      dsimp [f]
      have hmv : mv A (s • x) = s • mv A x := by
        simpa [mv] using Matrix.mulVec_smul A s x
      rw [hmv, Basic.dot_smul_left, Basic.dot_smul_right]
      have hsq : s ^ 2 = dot q q := Real.sq_sqrt (WishartTools.nrm2_nonneg q)
      rw [← hsq]
      ring
    rw [hfun]
    exact hbase.const_mul (dot q q)
  have hmap_int : Integrable f ((stdNormalMatrix m n).map T) := by
    rw [stdNormalMatrix_transpose_mulVec_law q]
    exact (MeasureTheory.integrable_map_measure hf_cont.measurable.aestronglyMeasurable
      (scaleVecCLM n s).continuous.measurable.aemeasurable).mpr hscale
  have hT : AEMeasurable T (stdNormalMatrix m n) :=
    T.continuous.measurable.aemeasurable
  have hcomp := (MeasureTheory.integrable_map_measure
    hmap_int.aestronglyMeasurable hT).mp hmap_int
  refine hcomp.congr (Filter.Eventually.of_forall ?_)
  intro E
  change dot (T E) (mv A (T E)) = dot (mv (transp E) q) (mv A (mv (transp E) q))
  rw [transposeMulVecCLM_apply]

lemma integrable_stdNormalMatrix_transpose_mulVec_quad_sq {m n : ℕ}
    (q : Vec m) (A : Mat n n) (hA : transp A = A) :
    Integrable (fun E : Fin m → Vec n =>
      (dot (mv (transp E) q) (mv A (mv (transp E) q))) ^ 2)
      (stdNormalMatrix m n) := by
  let T := transposeMulVecCLM (m := m) (n := n) q
  let s := Real.sqrt (dot q q)
  let f : Vec n → ℝ := fun x => (dot x (mv A x)) ^ 2
  have hbase : Integrable f (stdNormalVec n) := integrable_stdNormalVec_quad_sq A hA
  have hf_cont : Continuous f := by fun_prop
  have hscale : Integrable (fun x : Vec n => f (scaleVecCLM n s x)) (stdNormalVec n) := by
    have hfun : (fun x : Vec n => f (scaleVecCLM n s x)) =
        fun x => ((dot q q) ^ 2) * f x := by
      funext x
      dsimp [f]
      have hmv : mv A (s • x) = s • mv A x := by
        simpa [mv] using Matrix.mulVec_smul A s x
      have hq : dot (s • x) (mv A (s • x)) = (s ^ 2) * dot x (mv A x) := by
        rw [hmv, Basic.dot_smul_left, Basic.dot_smul_right]
        ring
      rw [hq]
      have hsq : s ^ 2 = dot q q := Real.sq_sqrt (WishartTools.nrm2_nonneg q)
      rw [hsq]
      ring
    rw [hfun]
    exact hbase.const_mul ((dot q q) ^ 2)
  have hmap_int : Integrable f ((stdNormalMatrix m n).map T) := by
    rw [stdNormalMatrix_transpose_mulVec_law q]
    exact (MeasureTheory.integrable_map_measure hf_cont.measurable.aestronglyMeasurable
      (scaleVecCLM n s).continuous.measurable.aemeasurable).mpr hscale
  have hT : AEMeasurable T (stdNormalMatrix m n) :=
    T.continuous.measurable.aemeasurable
  have hcomp := (MeasureTheory.integrable_map_measure
    hmap_int.aestronglyMeasurable hT).mp hmap_int
  refine hcomp.congr (Filter.Eventually.of_forall ?_)
  intro E
  change (dot (T E) (mv A (T E))) ^ 2 =
    (dot (mv (transp E) q) (mv A (mv (transp E) q))) ^ 2
  rw [transposeMulVecCLM_apply]

lemma integrable_stdNormalMatrix_transpose_mulVec_bilinear_sq {m n : ℕ}
    (q : Vec m) (v : Vec n) :
    Integrable (fun E : Fin m → Vec n =>
      (dot v (mv (transp E) q)) ^ 2) (stdNormalMatrix m n) := by
  let A : Mat n n := vecOuter v
  have hA : transp A = A := transp_vecOuter v
  have hfun : (fun E : Fin m → Vec n =>
      (dot v (mv (transp E) q)) ^ 2) =
      fun E => dot (mv (transp E) q) (mv A (mv (transp E) q)) := by
    funext E
    dsimp [A]
    rw [vecOuter_mulVec, Basic.dot_smul_right, Basic.dot_comm]
    ring
  rw [hfun]
  exact integrable_stdNormalMatrix_transpose_mulVec_quad q A hA

lemma integral_stdNormalMatrix_transpose_mulVec_quad_centered_sq {m n : ℕ}
    (q : Vec m) (A : Mat n n) (hA : transp A = A) :
    (∫ E : Fin m → Vec n,
      (dot (mv (transp E) q) (mv A (mv (transp E) q)) -
        (dot q q) * matTrace A) ^ 2 ∂stdNormalMatrix m n) =
      2 * (dot q q) ^ 2 * matTrace (A * A) := by
  let quad : (Fin m → Vec n) → ℝ := fun E =>
    dot (mv (transp E) q) (mv A (mv (transp E) q))
  let c : ℝ := (dot q q) * matTrace A
  have hquad_int : Integrable quad (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad q A hA
  have hquad_sq_int : Integrable (fun E => (quad E) ^ 2) (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad_sq q A hA
  have hlin_int : Integrable (fun E => (-(2 * c)) * quad E) (stdNormalMatrix m n) :=
    hquad_int.const_mul (-(2 * c))
  have hsum_int : Integrable
      (fun E => (quad E) ^ 2 + (-(2 * c)) * quad E) (stdNormalMatrix m n) :=
    hquad_sq_int.add hlin_int
  have hfun : (fun E : Fin m → Vec n => (quad E - c) ^ 2) =
      fun E => ((quad E) ^ 2 + (-(2 * c)) * quad E) + c ^ 2 := by
    funext E
    ring
  rw [hfun, MeasureTheory.integral_add hsum_int (MeasureTheory.integrable_const (c ^ 2)),
    MeasureTheory.integral_add hquad_sq_int hlin_int,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
  have h1 : (∫ E : Fin m → Vec n, (quad E) ^ 2 ∂stdNormalMatrix m n) =
      (dot q q) ^ 2 * ((matTrace A) ^ 2 + 2 * matTrace (A * A)) :=
    integral_stdNormalMatrix_transpose_mulVec_quad_sq q A hA
  have h2 : (∫ E : Fin m → Vec n, quad E ∂stdNormalMatrix m n) =
      (dot q q) * matTrace A :=
    integral_stdNormalMatrix_transpose_mulVec_quad q A hA
  rw [h1, h2]
  simp [c]
  ring

lemma integral_stdNormalMatrix_combination_sq_le {m n : ℕ}
    (q : Vec m) (u : Vec n) (A : Mat n n) (hA : transp A = A) :
    (∫ E : Fin m → Vec n,
      (2 * dot u (mv (transp E) q) +
        dot (mv (transp E) q) (mv A (mv (transp E) q)) -
        (dot q q) * matTrace A) ^ 2 ∂stdNormalMatrix m n) ≤
      8 * (dot q q) * (dot u u) +
        4 * (dot q q) ^ 2 * matTrace (A * A) := by
  let cross : (Fin m → Vec n) → ℝ := fun E => dot u (mv (transp E) q)
  let quad : (Fin m → Vec n) → ℝ := fun E =>
    dot (mv (transp E) q) (mv A (mv (transp E) q))
  let c : ℝ := (dot q q) * matTrace A
  have hcross_sq_int : Integrable (fun E => (cross E) ^ 2) (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_bilinear_sq q u
  have hquad_int : Integrable quad (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad q A hA
  have hquad_sq_int : Integrable (fun E => (quad E) ^ 2) (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad_sq q A hA
  have hquad_cent_int : Integrable (fun E => (quad E - c) ^ 2) (stdNormalMatrix m n) := by
    have hlin := hquad_int.const_mul (-(2 * c))
    have hsum := (hquad_sq_int.add hlin).add (MeasureTheory.integrable_const (c ^ 2))
    have hpoly : Integrable (fun E =>
        (quad E) ^ 2 + (-(2 * c)) * quad E + c ^ 2) (stdNormalMatrix m n) := by
      simpa [Pi.add_apply] using hsum
    refine hpoly.congr (Filter.Eventually.of_forall ?_)
    intro E
    ring
  have hrhs_int : Integrable (fun E =>
      8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2) (stdNormalMatrix m n) :=
    (hcross_sq_int.const_mul 8).add (hquad_cent_int.const_mul 2)
  have hpoint : ∀ E : Fin m → Vec n,
      (2 * cross E + (quad E - c)) ^ 2 ≤
        8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2 := by
    intro E
    nlinarith [sq_nonneg (2 * cross E - (quad E - c))]
  have hmono := MeasureTheory.integral_mono_of_nonneg
    (f := fun E : Fin m → Vec n => (2 * cross E + (quad E - c)) ^ 2)
    (g := fun E : Fin m → Vec n => 8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2)
    (Filter.Eventually.of_forall (fun E => sq_nonneg _)) hrhs_int
    (Filter.Eventually.of_forall hpoint)
  have hrhs_eq : (∫ E : Fin m → Vec n,
      8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2 ∂stdNormalMatrix m n) =
      8 * (∫ E : Fin m → Vec n, (cross E) ^ 2 ∂stdNormalMatrix m n) +
        2 * (∫ E : Fin m → Vec n, (quad E - c) ^ 2 ∂stdNormalMatrix m n) := by
    rw [MeasureTheory.integral_add (hcross_sq_int.const_mul 8)
        (hquad_cent_int.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hcross_eq : (∫ E : Fin m → Vec n, (cross E) ^ 2 ∂stdNormalMatrix m n) =
      (dot q q) * (dot u u) :=
    integral_stdNormalMatrix_transpose_mulVec_bilinear_sq q u
  have hquad_eq : (∫ E : Fin m → Vec n, (quad E - c) ^ 2 ∂stdNormalMatrix m n) =
      2 * (dot q q) ^ 2 * matTrace (A * A) :=
    integral_stdNormalMatrix_transpose_mulVec_quad_centered_sq q A hA
  calc
    (∫ E : Fin m → Vec n,
      (2 * dot u (mv (transp E) q) +
        dot (mv (transp E) q) (mv A (mv (transp E) q)) -
        (dot q q) * matTrace A) ^ 2 ∂stdNormalMatrix m n)
        = ∫ E : Fin m → Vec n, (2 * cross E + (quad E - c)) ^ 2
          ∂stdNormalMatrix m n := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro E
          simp [cross, quad, c]
          ring
    _ ≤ ∫ E : Fin m → Vec n,
          8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2
          ∂stdNormalMatrix m n := hmono
    _ = 8 * (dot q q) * (dot u u) +
          4 * (dot q q) ^ 2 * matTrace (A * A) := by
          rw [hrhs_eq, hcross_eq, hquad_eq]
          ring

lemma integrable_stdNormalMatrix_combination_sq {m n : ℕ}
    (q : Vec m) (u : Vec n) (A : Mat n n) (hA : transp A = A) :
    Integrable (fun E : Fin m → Vec n =>
      (2 * dot u (mv (transp E) q) +
        dot (mv (transp E) q) (mv A (mv (transp E) q)) -
        (dot q q) * matTrace A) ^ 2) (stdNormalMatrix m n) := by
  let cross : (Fin m → Vec n) → ℝ := fun E => dot u (mv (transp E) q)
  let quad : (Fin m → Vec n) → ℝ := fun E =>
    dot (mv (transp E) q) (mv A (mv (transp E) q))
  let c : ℝ := (dot q q) * matTrace A
  have hcross_sq_int : Integrable (fun E => (cross E) ^ 2) (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_bilinear_sq q u
  have hquad_int : Integrable quad (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad q A hA
  have hquad_sq_int : Integrable (fun E => (quad E) ^ 2) (stdNormalMatrix m n) :=
    integrable_stdNormalMatrix_transpose_mulVec_quad_sq q A hA
  have hquad_cent_int : Integrable (fun E => (quad E - c) ^ 2) (stdNormalMatrix m n) := by
    have hlin := hquad_int.const_mul (-(2 * c))
    have hsum := (hquad_sq_int.add hlin).add (MeasureTheory.integrable_const (c ^ 2))
    have hpoly : Integrable (fun E =>
        (quad E) ^ 2 + (-(2 * c)) * quad E + c ^ 2) (stdNormalMatrix m n) := by
      simpa [Pi.add_apply] using hsum
    refine hpoly.congr (Filter.Eventually.of_forall ?_)
    intro E
    ring
  have hrhs_int : Integrable (fun E =>
      8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2) (stdNormalMatrix m n) :=
    (hcross_sq_int.const_mul 8).add (hquad_cent_int.const_mul 2)
  have htransp : Measurable (fun E : Fin m → Vec n => transp E) :=
    MeasurableAux.measurable_transp measurable_id
  have hmv : Measurable (fun E : Fin m → Vec n => mv (transp E) q) :=
    MeasurableAux.measurable_mv htransp measurable_const
  have hcross_meas : Measurable cross :=
    MeasurableAux.measurable_dot measurable_const hmv
  have hquad_meas : Measurable quad :=
    MeasurableAux.measurable_dot hmv
      (MeasurableAux.measurable_mv measurable_const hmv)
  have hL_meas : Measurable (fun E : Fin m → Vec n =>
      2 * cross E + (quad E - c)) :=
    (hcross_meas.const_mul 2).add (hquad_meas.sub measurable_const)
  have hL2_meas : AEStronglyMeasurable (fun E : Fin m → Vec n =>
      (2 * cross E + (quad E - c)) ^ 2) (stdNormalMatrix m n) :=
    by
      simpa [pow_two] using (hL_meas.mul hL_meas).aestronglyMeasurable
  have hbound : ∀ᵐ E ∂stdNormalMatrix m n,
      ‖(2 * cross E + (quad E - c)) ^ 2‖ ≤
        8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro E
    have hnonneg : 0 ≤ (2 * cross E + (quad E - c)) ^ 2 := sq_nonneg _
    have hle : (2 * cross E + (quad E - c)) ^ 2 ≤
        8 * (cross E) ^ 2 + 2 * (quad E - c) ^ 2 := by
      nlinarith [sq_nonneg (2 * cross E - (quad E - c))]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  have hmain := MeasureTheory.Integrable.mono' hrhs_int hL2_meas hbound
  refine hmain.congr (Filter.Eventually.of_forall ?_)
  intro E
  change (2 * cross E + (quad E - c)) ^ 2 = _
  simp [cross, quad, c]
  ring

lemma nrm2_smul {m : ℕ} (a : ℝ) (x : Vec m) : nrm2 (a • x) = a ^ 2 * nrm2 x := by
  unfold nrm2 dot dotProduct
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma Model.Sres_transpose (M : Model Ω) (k : ℕ) (ω : Ω) :
    transp (M.Sres k ω) = M.Sres k ω := by
  simp [Model.Sres, transp, Matrix.transpose_smul, Matrix.transpose_mul]

lemma Model.Sres_nonneg (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) :
    ∀ x : Vec (M.P.p k), 0 ≤ dot x (mv (M.Sres k ω) x) := by
  intro x
  let eb := Ebar (M.Ba k ω) (M.Ea k ω)
  have hc : 0 ≤ ((rn M.P k : ℝ)⁻¹) :=
    (inv_pos.mpr (Nat.cast_pos.mpr hrn)).le
  have hrewrite : dot x (mv (M.Sres k ω) x) =
      ((rn M.P k : ℝ)⁻¹) * dot (mv eb x) (mv eb x) := by
    calc
      dot x (mv (M.Sres k ω) x)
          = dot x (mv (((rn M.P k : ℝ)⁻¹) • (transp eb * eb)) x) := rfl
      _ = ((rn M.P k : ℝ)⁻¹) * dot x (mv (transp eb * eb) x) := by
            simp [mv, Matrix.smul_mulVec]
      _ = ((rn M.P k : ℝ)⁻¹) * dot x (mv (transp eb) (mv eb x)) := by
            congr 1
            change dot x ((transp eb * eb) *ᵥ x) =
              dot x ((transp eb) *ᵥ (eb *ᵥ x))
            rw [Matrix.mulVec_mulVec]
      _ = ((rn M.P k : ℝ)⁻¹) * dot (mv eb x) (mv eb x) := by
            congr 1
            rw [Basic.dot_mv x (transp eb) (mv eb x)]
            simp [transp]
  rw [hrewrite]
  exact mul_nonneg hc (by simpa [dot_self_eq_nrm2] using WishartTools.nrm2_nonneg (mv eb x))

lemma Model.Kres_KSK_properties (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) :
    transp (M.Kres k ω) = M.Kres k ω ∧
      transp (M.KSK k ω) = M.KSK k ω ∧
      (∀ x : Vec (M.P.p k), 0 ≤ dot x (mv (M.KSK k ω) x)) ∧
      (∀ x : Vec (M.P.p k), dot x (mv (M.KSK k ω) x) ≤ M.P.κ1⁻¹ * dot x x) ∧
      (∀ x : Vec (M.P.p k), dot (mv (M.KSK k ω) x) (mv (M.KSK k ω) x) ≤
        (M.P.κ1⁻¹) ^ 2 * dot x x) := by
  simpa [Model.Kres, Model.KSK, HkapInv, HkapMat] using
    ResolventAlgebra.inv_add_smul_I_KSK_bounds (S := M.Sres k ω)
      (Model.Sres_transpose M k ω) (Model.Sres_nonneg M k ω hrn) hκ

lemma Model.EbarKres_transpose_mul_self (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) :
    let C := Ebar (M.Ba k ω) (M.Ea k ω) * M.Kres k ω
    transp C * C = (rn M.P k : ℝ) • M.KSK k ω := by
  intro C
  let eb := Ebar (M.Ba k ω) (M.Ea k ω)
  let K := M.Kres k ω
  have hrn_ne : (rn M.P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have hK : transp K = K := by
    simpa [K] using (Model.Kres_KSK_properties M k ω hrn hκ).1
  have hrel : transp eb * eb = (rn M.P k : ℝ) • M.Sres k ω := by
    rw [Model.Sres, smul_smul, mul_inv_cancel₀ hrn_ne, one_smul]
  calc
    transp C * C = transp (eb * K) * (eb * K) := rfl
    _ = (transp K * transp eb) * (eb * K) := by
          change (eb * K).transpose * (eb * K) = _
          rw [Matrix.transpose_mul]
    _ = (K * transp eb) * (eb * K) := by rw [hK]
    _ = K * (transp eb * eb) * K := by simp [Matrix.mul_assoc]
    _ = K * ((rn M.P k : ℝ) • M.Sres k ω) * K := by rw [hrel]
    _ = (rn M.P k : ℝ) • (K * M.Sres k ω * K) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (rn M.P k : ℝ) • M.KSK k ω := rfl

lemma matTrace_mul_self_eq_sum_basis {p : ℕ} (A : Mat p p) (hA : transp A = A) :
    matTrace (A * A) = ∑ i : Fin p,
      dot (mv A (evec i)) (mv A (evec i)) := by
  unfold matTrace
  refine Finset.sum_congr rfl ?_
  intro i _
  let e := evec i
  have h1 : dot (mv A e) (mv A e) = dot e (mv (transp A) (mv A e)) := by
    have h := (Basic.dot_mv e (transp A) (mv A e)).symm
    simpa [transp] using h
  have h2 : dot e (mv (transp A) (mv A e)) = dot e (mv (A * A) e) := by
    rw [hA]
    change dot e (A *ᵥ (A *ᵥ e)) = dot e ((A * A) *ᵥ e)
    rw [Matrix.mulVec_mulVec]
  have h3 : dot e (mv (A * A) e) = (A * A) i i := by
    dsimp [e]
    rw [Basic.evec_dot]
    simp [mv, Matrix.mulVec, evec, Pi.single_apply]
  exact (h1.trans (h2.trans h3)).symm

lemma matTrace_mul_self_le_op_sq {p : ℕ} (A : Mat p p) (hA : transp A = A)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x : Vec p, dot (mv A x) (mv A x) ≤ c ^ 2 * dot x x) :
    matTrace (A * A) ≤ c ^ 2 * (p : ℝ) := by
  rw [matTrace_mul_self_eq_sum_basis A hA]
  calc
    (∑ i : Fin p, dot (mv A (evec i)) (mv A (evec i)))
        ≤ ∑ i : Fin p, c ^ 2 * dot (evec i) (evec i) := by
            refine Finset.sum_le_sum ?_
            intro i _
            exact hbound (evec i)
    _ = c ^ 2 * (p : ℝ) := by
          have hdot : ∀ i : Fin p, dot (evec i) (evec i) = 1 := by
            intro i
            rw [Basic.evec_dot]
            simp [evec]
          simp_rw [hdot]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma dot_evec_mv_evec {p : ℕ} (A : Mat p p) (i : Fin p) :
    dot (evec i) (mv A (evec i)) = A i i := by
  rw [Basic.evec_dot]
  simp [mv, Matrix.mulVec, evec]

lemma matTrace_le_of_quad_bound {p : ℕ} (A : Mat p p)
    {c : ℝ} (hupper : ∀ x : Vec p, dot x (mv A x) ≤ c * dot x x) :
    matTrace A ≤ c * (p : ℝ) := by
  unfold matTrace
  calc
    (∑ i : Fin p, A i i)
        = ∑ i : Fin p, dot (evec i) (mv A (evec i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact (dot_evec_mv_evec A i).symm
    _ ≤ ∑ _i : Fin p, c := by
          refine Finset.sum_le_sum ?_
          intro i _
          have h := hupper (evec i)
          simpa [Basic.evec_dot, evec] using h
    _ = c * (p : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma matTrace_nonneg_of_quad_bound {p : ℕ} (A : Mat p p)
    (hnonneg : ∀ x : Vec p, 0 ≤ dot x (mv A x)) :
    0 ≤ matTrace A := by
  unfold matTrace
  refine Finset.sum_nonneg ?_
  intro i _
  rw [← dot_evec_mv_evec A i]
  exact hnonneg (evec i)

lemma nrm2_add_eq {m : ℕ} (u v : Vec m) :
    nrm2 (u + v) = nrm2 u + 2 * dot u v + nrm2 v := by
  unfold nrm2
  rw [Basic.dot_add_left, Basic.dot_add_right, Basic.dot_add_right]
  have hcomm : dot v u = dot u v := Basic.dot_comm v u
  rw [hcomm]
  ring

namespace LemmaB1

noncomputable def V1CenteredFrom (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1)) (Eb : Mat (P.n k) (P.p k)) : ℝ :=
  let r : ℝ := (rn P k : ℝ)
  let c : ℝ := (P.n k : ℝ) * (biasN P k) ^ 2 * (r⁻¹) ^ 2
  let S : Mat (P.p k) (P.p k) :=
    ((rn P k : ℝ)⁻¹) • (transp (Ebar Ba Ea) * Ebar Ba Ea)
  let K : Mat (P.p k) (P.p k) := HkapInv P k Ba Ea
  let A : Mat (P.p k) (P.p k) := r • (K * S * K)
  let z : Vec (P.n k) := olsCoef Bb
  let y : Vec (P.p k) := mv (transp Eb) z
  c * (2 * dot (mv A (P.βA k)) y + dot y (mv A y) -
    nrm2 z * matTrace A)

noncomputable def Model.V1CenteredTerm (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  V1CenteredFrom M.P k (M.Ba k ω) (M.Ea k ω) (M.Bb k ω) (M.Eb k ω)

lemma integrable_centered_base_sq (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1)) (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    let r : ℝ := (rn P k : ℝ)
    let S : Mat (P.p k) (P.p k) :=
      ((rn P k : ℝ)⁻¹) • (transp (Ebar Ba Ea) * Ebar Ba Ea)
    let K : Mat (P.p k) (P.p k) := HkapInv P k Ba Ea
    let A : Mat (P.p k) (P.p k) := r • (K * S * K)
    let z : Vec (P.n k) := olsCoef Bb
    Integrable (fun eb : Mat (P.n k) (P.p k) =>
      (2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
        dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
        nrm2 z * matTrace A) ^ 2) (stdNormalMatrix (P.n k) (P.p k)) := by
  intro r S K A z
  have hSsymm : transp S = S := by
    simpa [S, scaleGramBy] using
      scaleGramBy_symm (m := rn P k) (n := P.n k) (p := P.p k)
        (E := Ebar Ba Ea)
  have hSnonneg : ∀ x : Vec (P.p k), 0 ≤ dot x (mv S x) := by
    intro x
    simpa [S, scaleGramBy] using
      scaleGramBy_quad_nonneg (m := rn P k) (n := P.n k) (p := P.p k)
        (E := Ebar Ba Ea) x
  have hprops := ResolventAlgebra.inv_add_smul_I_KSK_bounds (S := S)
    hSsymm hSnonneg hκ
  have hA0_symm : transp (K * S * K) = K * S * K := by
    simpa [K, HkapInv, HkapMat, S] using hprops.2.1
  have hA : transp A = A := by
    dsimp [A]
    rw [transp, Matrix.transpose_smul]
    congr 1
  have hint := integrable_stdNormalMatrix_combination_sq (q := z)
    (u := mv A (P.βA k)) (A := A) hA
  simpa [nrm2] using hint

lemma integral_centered_sq_le_raw (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1)) (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    let r : ℝ := (rn P k : ℝ)
    let S : Mat (P.p k) (P.p k) :=
      ((rn P k : ℝ)⁻¹) • (transp (Ebar Ba Ea) * Ebar Ba Ea)
    let K : Mat (P.p k) (P.p k) := HkapInv P k Ba Ea
    let A : Mat (P.p k) (P.p k) := r • (K * S * K)
    let z : Vec (P.n k) := olsCoef Bb
    (∫ eb : Mat (P.n k) (P.p k),
      (2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
        dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
        nrm2 z * matTrace A) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k)) ≤
      8 * e1InvMat Bb * (r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k) +
        4 * (e1InvMat Bb) ^ 2 * (r * P.κ1⁻¹) ^ 2 * (P.p k : ℝ) := by
  intro r S K A z
  have hSsymm : transp S = S := by
    simpa [S, scaleGramBy] using
      scaleGramBy_symm (m := rn P k) (n := P.n k) (p := P.p k)
        (E := Ebar Ba Ea)
  have hSnonneg : ∀ x : Vec (P.p k), 0 ≤ dot x (mv S x) := by
    intro x
    simpa [S, scaleGramBy] using
      scaleGramBy_quad_nonneg (m := rn P k) (n := P.n k) (p := P.p k)
        (E := Ebar Ba Ea) x
  have hprops := ResolventAlgebra.inv_add_smul_I_KSK_bounds (S := S)
    hSsymm hSnonneg hκ
  have hK : transp K = K := by
    simpa [K, HkapInv, HkapMat, S] using hprops.1
  have hA0_symm : transp (K * S * K) = K * S * K := by
    simpa [K, HkapInv, HkapMat, S] using hprops.2.1
  have hA0_sq : ∀ x : Vec (P.p k),
      dot (mv (K * S * K) x) (mv (K * S * K) x) ≤
        (P.κ1⁻¹) ^ 2 * dot x x := by
    intro x
    simpa [K, HkapInv, HkapMat, S] using hprops.2.2.2.2 x
  have hA : transp A = A := by
    dsimp [A]
    rw [transp, Matrix.transpose_smul]
    congr 1
  have hr0 : 0 ≤ r * P.κ1⁻¹ := by
    dsimp [r]
    exact mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hκ).le
  have hop : ∀ x : Vec (P.p k),
      dot (mv A x) (mv A x) ≤ (r * P.κ1⁻¹) ^ 2 * dot x x := by
    intro x
    have h0 := hA0_sq x
    dsimp [A]
    change dot ((r • (K * S * K)) *ᵥ x) ((r • (K * S * K)) *ᵥ x) ≤
      (r * P.κ1⁻¹) ^ 2 * dot x x
    rw [Matrix.smul_mulVec, Basic.dot_smul_left, Basic.dot_smul_right]
    calc
      r * (r * dot (mv (K * S * K) x) (mv (K * S * K) x))
          ≤ r * (r * ((P.κ1⁻¹) ^ 2 * dot x x)) := by
              have hr_nonneg : 0 ≤ r := Nat.cast_nonneg _
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h0 hr_nonneg) hr_nonneg
      _ = (r * P.κ1⁻¹) ^ 2 * dot x x := by ring
  have htrace := matTrace_mul_self_le_op_sq A hA hr0 hop
  have hcomb := integral_stdNormalMatrix_combination_sq_le (q := z)
    (u := mv A (P.βA k)) (A := A) hA
  have hz : dot z z = e1InvMat Bb := by
    have h := GaussianAlgebra.olsCoef_nrm2 (n := P.n k) (d := P.d k) Bb
    simpa [z, nrm2] using h
  have hdotu : dot (mv A (P.βA k)) (mv A (P.βA k)) ≤
      (r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k) := by
    simpa [nrm2] using hop (P.βA k)
  calc
    (∫ eb : Mat (P.n k) (P.p k),
      (2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
        dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
        nrm2 z * matTrace A) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k))
        = ∫ eb, (2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
          dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
          (dot z z) * matTrace A) ^ 2
          ∂stdNormalMatrix (P.n k) (P.p k) := by rfl
    _ ≤ 8 * (dot z z) * dot (mv A (P.βA k)) (mv A (P.βA k)) +
          4 * (dot z z) ^ 2 * matTrace (A * A) := hcomb
    _ ≤ 8 * (dot z z) * ((r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k)) +
          4 * (dot z z) ^ 2 * ((r * P.κ1⁻¹) ^ 2 * (P.p k : ℝ)) := by
          have hz_nonneg : 0 ≤ dot z z := by
            simpa [dot_self_eq_nrm2] using WishartTools.nrm2_nonneg z
          nlinarith
    _ = 8 * e1InvMat Bb * (r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k) +
          4 * (e1InvMat Bb) ^ 2 * (r * P.κ1⁻¹) ^ 2 * (P.p k : ℝ) := by
          rw [hz]
          ring

lemma integral_V1CenteredFrom_sq_le (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1)) (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    let r : ℝ := (rn P k : ℝ)
    let c : ℝ := (P.n k : ℝ) * (biasN P k) ^ 2 * (r⁻¹) ^ 2
    let S : Mat (P.p k) (P.p k) :=
      ((rn P k : ℝ)⁻¹) • (transp (Ebar Ba Ea) * Ebar Ba Ea)
    let K : Mat (P.p k) (P.p k) := HkapInv P k Ba Ea
    let A : Mat (P.p k) (P.p k) := r • (K * S * K)
    let z : Vec (P.n k) := olsCoef Bb
    (∫ eb : Mat (P.n k) (P.p k),
      (V1CenteredFrom P k Ba Ea Bb eb) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k)) ≤
      c ^ 2 * (8 * e1InvMat Bb * (r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k) +
        4 * (e1InvMat Bb) ^ 2 * (r * P.κ1⁻¹) ^ 2 * (P.p k : ℝ)) := by
  intro r c S K A z
  let base : Mat (P.n k) (P.p k) → ℝ := fun eb =>
    2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
      dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
      nrm2 z * matTrace A
  have hbase_int : Integrable (fun eb => (base eb) ^ 2)
      (stdNormalMatrix (P.n k) (P.p k)) := by
    convert integrable_centered_base_sq P k Ba Ea Bb hrn hκ using 2
  have hVCF : (fun eb => V1CenteredFrom P k Ba Ea Bb eb) =
      fun eb => c * base eb := by
    funext eb
    dsimp [V1CenteredFrom, base]
    rfl
  have hsq : (fun eb => (V1CenteredFrom P k Ba Ea Bb eb) ^ 2) =
      fun eb => c ^ 2 * (base eb) ^ 2 := by
    funext eb
    rw [show V1CenteredFrom P k Ba Ea Bb eb = c * base eb from congrFun hVCF eb]
    ring
  calc
    (∫ eb : Mat (P.n k) (P.p k),
      (V1CenteredFrom P k Ba Ea Bb eb) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k))
        = ∫ eb : Mat (P.n k) (P.p k), c ^ 2 * (base eb) ^ 2
            ∂stdNormalMatrix (P.n k) (P.p k) := by rw [hsq]
    _ = c ^ 2 * ∫ eb : Mat (P.n k) (P.p k), (base eb) ^ 2
          ∂stdNormalMatrix (P.n k) (P.p k) := by
          exact MeasureTheory.integral_const_mul _ _
    _ ≤ c ^ 2 * (8 * e1InvMat Bb * (r * P.κ1⁻¹) ^ 2 * nrm2 (P.βA k) +
          4 * (e1InvMat Bb) ^ 2 * (r * P.κ1⁻¹) ^ 2 * (P.p k : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
          have hraw := integral_centered_sq_le_raw P k Ba Ea Bb hrn hκ
          dsimp only at hraw
          convert hraw using 1

lemma integrable_V1CenteredFrom_sq (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1)) (hrn : 0 < rn P k) (hκ : 0 < P.κ1) :
    Integrable (fun eb : Mat (P.n k) (P.p k) =>
      (V1CenteredFrom P k Ba Ea Bb eb) ^ 2)
      (stdNormalMatrix (P.n k) (P.p k)) := by
  let r : ℝ := (rn P k : ℝ)
  let c : ℝ := (P.n k : ℝ) * (biasN P k) ^ 2 * (r⁻¹) ^ 2
  let S : Mat (P.p k) (P.p k) :=
    ((rn P k : ℝ)⁻¹) • (transp (Ebar Ba Ea) * Ebar Ba Ea)
  let K : Mat (P.p k) (P.p k) := HkapInv P k Ba Ea
  let A : Mat (P.p k) (P.p k) := r • (K * S * K)
  let z : Vec (P.n k) := olsCoef Bb
  let base : Mat (P.n k) (P.p k) → ℝ := fun eb =>
    2 * dot (mv A (P.βA k)) (mv (transp eb) z) +
      dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
      nrm2 z * matTrace A
  have hbase_int : Integrable (fun eb => (base eb) ^ 2)
      (stdNormalMatrix (P.n k) (P.p k)) := by
    convert integrable_centered_base_sq P k Ba Ea Bb hrn hκ using 2
  have hVCF : (fun eb => V1CenteredFrom P k Ba Ea Bb eb) =
      fun eb => c * base eb := by
    funext eb
    dsimp [V1CenteredFrom, base]
    rfl
  have hsq : (fun eb => (V1CenteredFrom P k Ba Ea Bb eb) ^ 2) =
      fun eb => c ^ 2 * (base eb) ^ 2 := by
    funext eb
    rw [show V1CenteredFrom P k Ba Ea Bb eb = c * base eb from congrFun hVCF eb]
    ring
  rw [hsq]
  exact hbase_int.const_mul (c ^ 2)

lemma EbarKres_norm_quad (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) (x : Vec (M.P.p k)) :
    let C := Ebar (M.Ba k ω) (M.Ea k ω) * M.Kres k ω
    nrm2 (mv C x) =
      dot x (mv ((rn M.P k : ℝ) • M.KSK k ω) x) := by
  intro C
  have hCC := Model.EbarKres_transpose_mul_self M k ω hrn hκ
  dsimp only at hCC
  calc
    nrm2 (mv C x) = dot (mv C x) (mv C x) := rfl
    _ = dot x (mv (transp C) (mv C x)) := by
          symm
          simpa [transp] using Basic.dot_mv x (transp C) (mv C x)
    _ = dot x (mv (transp C * C) x) := by
          congr 1
          change (transp C) *ᵥ (C *ᵥ x) =
            (transp C * C) *ᵥ x
          rw [Matrix.mulVec_mulVec]
    _ = dot x (mv ((rn M.P k : ℝ) • M.KSK k ω) x) := by rw [hCC]

lemma EbarKres_bilinear (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) (x y : Vec (M.P.p k)) :
    let C := Ebar (M.Ba k ω) (M.Ea k ω) * M.Kres k ω
    let A := (rn M.P k : ℝ) • M.KSK k ω
    dot (mv C x) (mv C y) = dot (mv A x) y := by
  intro C A
  have hCC := Model.EbarKres_transpose_mul_self M k ω hrn hκ
  dsimp only at hCC
  have hA_symm : transp A = A := by
    dsimp [A]
    rw [transp, Matrix.transpose_smul]
    congr 1
    exact (Model.Kres_KSK_properties M k ω hrn hκ).2.1
  calc
    dot (mv C x) (mv C y) = dot x (mv (transp C) (mv C y)) := by
          symm
          simpa [transp] using Basic.dot_mv x (transp C) (mv C y)
    _ = dot x (mv (transp C * C) y) := by
          congr 1
          change (transp C) *ᵥ (C *ᵥ y) =
            (transp C * C) *ᵥ y
          rw [Matrix.mulVec_mulVec]
    _ = dot x (mv A y) := by rw [hCC]
    _ = dot (mv (transp A) x) y := Basic.dot_mv x A y
    _ = dot (mv A x) y := by rw [hA_symm]

lemma Model.V1_eq_components (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) (hB : M.rankB k ω) :
    let r : ℝ := (rn M.P k : ℝ)
    let c : ℝ := (M.P.n k : ℝ) * (biasN M.P k) ^ 2 * (r⁻¹) ^ 2
    let A : Mat (M.P.p k) (M.P.p k) := r • M.KSK k ω
    let z : Vec (M.P.n k) := olsCoef (M.Bb k ω)
    let y : Vec (M.P.p k) := mv (transp (M.Eb k ω)) z
    M.V1 k ω = c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
      2 * dot (mv A (M.P.βA k)) y + dot y (mv A y)) := by
  intro r c A z y
  let Ba := M.Ba k ω
  let Ea := M.Ea k ω
  let Bb := M.Bb k ω
  let Eb := M.Eb k ω
  let C := Ebar Ba Ea * M.Kres k ω
  let beta := betaHatA M.P k (M.B k ω) (M.E k ω)
  have hrn_ne : r ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have hH : HlamInv M.P k Ba Ea = r⁻¹ • M.Kres k ω := by
    simpa [r, Ba, Ea, Model.Kres] using
      ResolventAlgebra.HlamInv_eq_smul_HkapInv M.P k Ba Ea hrn hκ
  have hvec : mv (Ebar Ba Ea) (mv (HlamInv M.P k Ba Ea) beta) =
      r⁻¹ • mv C beta := by
    rw [hH]
    change (Ebar Ba Ea) *ᵥ ((r⁻¹ • M.Kres k ω) *ᵥ beta) =
      r⁻¹ • (C *ᵥ beta)
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    congr 1
    change (Ebar Ba Ea) *ᵥ (M.Kres k ω *ᵥ beta) =
      ((Ebar Ba Ea) * M.Kres k ω) *ᵥ beta
    rw [Matrix.mulVec_mulVec]
  have hV : M.V1 k ω = c * nrm2 (mv C beta) := by
    unfold Model.V1
    change (M.P.n k : ℝ) * (biasN M.P k) ^ 2 *
        nrm2 (mv (Ebar Ba Ea) (mv (HlamInv M.P k Ba Ea) beta)) =
      c * nrm2 (mv C beta)
    rw [hvec]
    rw [nrm2_smul]
    dsimp [c, r]
    ring
  have hB' : rankFull (foldB 1 (M.B k ω)) := by
    simpa [Model.rankB, Model.Bb] using hB
  have hbeta := Decomposition.betaHatA_eq_of_rank M.P k (M.B k ω) (M.E k ω) hB'
  have hols : olsNoise M.P k (M.B k ω) (M.E k ω) =
      mv (transp Eb) z := by
    simpa [Model.Bb, Model.Eb, z] using
      GaussianAlgebra.olsNoise_eq_transp_mulVec M.P k (M.B k ω) (M.E k ω)
  have hCbeta : mv C beta = mv C (M.P.βA k) + mv C y := by
    change mv C (betaHatA M.P k (M.B k ω) (M.E k ω)) =
      mv C (M.P.βA k) + mv C (mv (transp Eb) z)
    rw [hbeta, hols]
    change C *ᵥ (M.P.βA k + mv (transp Eb) z) =
      C *ᵥ M.P.βA k + C *ᵥ (mv (transp Eb) z)
    rw [Matrix.mulVec_add]
  have hbetaC : mv C (M.P.βA k) = mv C (M.P.βA k) := rfl
  calc
    M.V1 k ω = c * nrm2 (mv C beta) := hV
    _ = c * nrm2 (mv C (M.P.βA k) + mv C y) := by rw [hCbeta]
    _ = c * (nrm2 (mv C (M.P.βA k)) +
          2 * dot (mv C (M.P.βA k)) (mv C y) + nrm2 (mv C y)) := by
          rw [nrm2_add_eq]
    _ = c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
          2 * dot (mv A (M.P.βA k)) y + dot y (mv A y)) := by
          have hn1 := EbarKres_norm_quad M k ω hrn hκ (M.P.βA k)
          have hn2 := EbarKres_norm_quad M k ω hrn hκ y
          have hcr := EbarKres_bilinear M k ω hrn hκ (M.P.βA k) y
          dsimp only at hn1 hn2 hcr
          rw [hn1, hn2, hcr]

lemma Model.V1_sub_conditional_form (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) (hB : M.rankB k ω) :
    let r : ℝ := (rn M.P k : ℝ)
    let c : ℝ := (M.P.n k : ℝ) * (biasN M.P k) ^ 2 * (r⁻¹) ^ 2
    let A : Mat (M.P.p k) (M.P.p k) := r • M.KSK k ω
    let z : Vec (M.P.n k) := olsCoef (M.Bb k ω)
    let y : Vec (M.P.p k) := mv (transp (M.Eb k ω)) z
    M.V1 k ω - c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
        nrm2 z * matTrace A) =
      c * (2 * dot (mv A (M.P.βA k)) y + dot y (mv A y) -
        nrm2 z * matTrace A) := by
  intro r c A z y
  have h := Model.V1_eq_components M k ω hrn hκ hB
  dsimp only at h
  rw [h]
  ring

lemma Model.V2_eq_common (M : Model Ω) (k : ℕ) (ω : Ω)
    (hn : 0 < M.P.n k) :
    M.V2 k ω = M.alpha * M.biasLim ^ 2 *
      (dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) +
        M.e1InvB k ω * matTrace (M.KSK k ω)) := by
  have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  rw [Model.V2, Model.e1InvScaledB_eq_of_n_pos M k ω hn]
  field_simp [hnne]
  ring

lemma Model.conditional_form_eq (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) :
    let r : ℝ := (rn M.P k : ℝ)
    let c : ℝ := (M.P.n k : ℝ) * (biasN M.P k) ^ 2 * (r⁻¹) ^ 2
    let A : Mat (M.P.p k) (M.P.p k) := r • M.KSK k ω
    let z : Vec (M.P.n k) := olsCoef (M.Bb k ω)
    c * (dot (M.P.βA k) (mv A (M.P.βA k)) + nrm2 z * matTrace A) =
      M.alphaN k * (biasN M.P k) ^ 2 *
        (dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) +
          M.e1InvB k ω * matTrace (M.KSK k ω)) := by
  intro r c A z
  have hrn_ne : ((rn M.P k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have hz : nrm2 z = M.e1InvB k ω := by
    simpa [z, Model.e1InvB, Model.Bb] using
      GaussianAlgebra.olsCoef_nrm2 (n := M.P.n k) (d := M.P.d k) (M.Bb k ω)
  have hdotA : dot (M.P.βA k) (mv A (M.P.βA k)) =
      r * dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) := by
    dsimp [A]
    change dot (M.P.βA k) ((r • M.KSK k ω) *ᵥ M.P.βA k) =
      r * dot (M.P.βA k) (M.KSK k ω *ᵥ M.P.βA k)
    rw [Matrix.smul_mulVec, Basic.dot_smul_right]
  have htraceA : matTrace A = r * matTrace (M.KSK k ω) := by
    dsimp [A]
    exact matTrace_smul r (M.KSK k ω)
  rw [hdotA, htraceA, hz]
  dsimp [c, r, Model.alphaN]
  field_simp [hrn_ne]

noncomputable def Model.conditionalBracket (M : Model Ω) (k : ℕ) (ω : Ω) : ℝ :=
  dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) +
    M.e1InvB k ω * matTrace (M.KSK k ω)

lemma Model.V1_sub_V2_eq (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) (hB : M.rankB k ω) :
    M.V1 k ω - M.V2 k ω =
      Model.V1CenteredTerm M k ω +
        (M.alphaN k * (biasN M.P k) ^ 2 - M.alpha * M.biasLim ^ 2) *
          Model.conditionalBracket M k ω := by
  let r : ℝ := (rn M.P k : ℝ)
  let c : ℝ := (M.P.n k : ℝ) * (biasN M.P k) ^ 2 * (r⁻¹) ^ 2
  let A : Mat (M.P.p k) (M.P.p k) := r • M.KSK k ω
  let z : Vec (M.P.n k) := olsCoef (M.Bb k ω)
  let y : Vec (M.P.p k) := mv (transp (M.Eb k ω)) z
  let R : ℝ := dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) +
    M.e1InvB k ω * matTrace (M.KSK k ω)
  let centered : ℝ := c * (2 * dot (mv A (M.P.βA k)) y + dot y (mv A y) -
    nrm2 z * matTrace A)
  have hn : 0 < M.P.n k := by
    unfold rn at hrn
    omega
  have h1 : M.V1 k ω - c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
      nrm2 z * matTrace A) = centered := by
    have h := Model.V1_sub_conditional_form M k ω hrn hκ hB
    dsimp only at h
    change M.V1 k ω - c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
      nrm2 z * matTrace A) = centered
    exact h
  have h2 : c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
      nrm2 z * matTrace A) = M.alphaN k * (biasN M.P k) ^ 2 * R := by
    have h := Model.conditional_form_eq M k ω hrn hκ
    dsimp only at h
    change c * (dot (M.P.βA k) (mv A (M.P.βA k)) +
      nrm2 z * matTrace A) = M.alphaN k * (biasN M.P k) ^ 2 * R
    exact h
  have h3 : M.V2 k ω = M.alpha * M.biasLim ^ 2 * R := by
    have h := Model.V2_eq_common M k ω hn
    simpa [R, Model.conditionalBracket] using h
  have hcentered : Model.V1CenteredTerm M k ω = centered := rfl
  have hR : Model.conditionalBracket M k ω = R := rfl
  rw [hcentered, hR, h3]
  rw [h2] at h1
  change M.V1 k ω - M.alpha * M.biasLim ^ 2 * R =
    centered + (M.alphaN k * (biasN M.P k) ^ 2 - M.alpha * M.biasLim ^ 2) * R
  linarith

lemma Model.integral_centered_sq_le (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) :
    let r : ℝ := (rn M.P k : ℝ)
    let A : Mat (M.P.p k) (M.P.p k) := r • M.KSK k ω
    let z : Vec (M.P.n k) := olsCoef (M.Bb k ω)
    (∫ eb : Mat (M.P.n k) (M.P.p k),
      (2 * dot (mv A (M.P.βA k)) (mv (transp eb) z) +
        dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
        nrm2 z * matTrace A) ^ 2
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)) ≤
      8 * M.e1InvB k ω * (r * M.P.κ1⁻¹) ^ 2 * nrm2 (M.P.βA k) +
        4 * (M.e1InvB k ω) ^ 2 * (r * M.P.κ1⁻¹) ^ 2 * (M.P.p k : ℝ) := by
  intro r A z
  have hprops := Model.Kres_KSK_properties M k ω hrn hκ
  have hA : transp A = A := by
    dsimp [A]
    rw [transp, Matrix.transpose_smul]
    congr 1
    exact hprops.2.1
  have hr0 : 0 ≤ r * M.P.κ1⁻¹ := by
    dsimp [r]
    exact mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hκ).le
  have hop : ∀ x : Vec (M.P.p k),
      dot (mv A x) (mv A x) ≤ (r * M.P.κ1⁻¹) ^ 2 * dot x x := by
    intro x
    have hksk := hprops.2.2.2.2 x
    dsimp [A]
    change dot ((r • M.KSK k ω) *ᵥ x) ((r • M.KSK k ω) *ᵥ x) ≤
      (r * M.P.κ1⁻¹) ^ 2 * dot x x
    rw [Matrix.smul_mulVec, Basic.dot_smul_left, Basic.dot_smul_right]
    calc
      r * (r * dot (mv (M.KSK k ω) x) (mv (M.KSK k ω) x))
          ≤ r * (r * ((M.P.κ1⁻¹) ^ 2 * dot x x)) := by
              have hr_nonneg : 0 ≤ r := Nat.cast_nonneg _
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hksk hr_nonneg) hr_nonneg
      _ = (r * M.P.κ1⁻¹) ^ 2 * dot x x := by ring
  have htrace := matTrace_mul_self_le_op_sq A hA hr0 hop
  have hcomb := integral_stdNormalMatrix_combination_sq_le (q := z)
    (u := mv A (M.P.βA k)) (A := A) hA
  have hz : dot z z = M.e1InvB k ω := by
    have h := GaussianAlgebra.olsCoef_nrm2 (n := M.P.n k) (d := M.P.d k)
      (M.Bb k ω)
    simpa [z, nrm2, Model.e1InvB, Model.Bb] using h
  have hdotu := hop (M.P.βA k)
  have hdotu' : dot (mv A (M.P.βA k)) (mv A (M.P.βA k)) ≤
      (r * M.P.κ1⁻¹) ^ 2 * nrm2 (M.P.βA k) := by
    simpa [nrm2] using hdotu
  calc
    (∫ eb : Mat (M.P.n k) (M.P.p k),
      (2 * dot (mv A (M.P.βA k)) (mv (transp eb) z) +
        dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
        nrm2 z * matTrace A) ^ 2
        ∂stdNormalMatrix (M.P.n k) (M.P.p k))
        = ∫ eb, (2 * dot (mv A (M.P.βA k)) (mv (transp eb) z) +
          dot (mv (transp eb) z) (mv A (mv (transp eb) z)) -
          (dot z z) * matTrace A) ^ 2
          ∂stdNormalMatrix (M.P.n k) (M.P.p k) := by rfl
    _ ≤ 8 * (dot z z) * dot (mv A (M.P.βA k)) (mv A (M.P.βA k)) +
          4 * (dot z z) ^ 2 * matTrace (A * A) := hcomb
    _ ≤ 8 * (dot z z) * ((r * M.P.κ1⁻¹) ^ 2 * nrm2 (M.P.βA k)) +
          4 * (dot z z) ^ 2 * ((r * M.P.κ1⁻¹) ^ 2 * (M.P.p k : ℝ)) := by
          have hz_nonneg : 0 ≤ dot z z := by
            simpa [dot_self_eq_nrm2] using WishartTools.nrm2_nonneg z
          nlinarith
    _ = 8 * M.e1InvB k ω * (r * M.P.κ1⁻¹) ^ 2 * nrm2 (M.P.βA k) +
          4 * (M.e1InvB k ω) ^ 2 * (r * M.P.κ1⁻¹) ^ 2 * (M.P.p k : ℝ) := by
          rw [hz]
          ring

lemma measurable_olsCoef {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {Bb : Ω → Mat n (d + 1)} (hBb : Measurable Bb) :
    Measurable (fun ω => olsCoef (Bb ω)) := by
  unfold olsCoef
  have hG : Measurable (fun ω => transp (Bb ω) * Bb ω) :=
    MeasurableAux.measurable_mul (MeasurableAux.measurable_transp hBb) hBb
  have hinv : Measurable (fun ω => matInv (transp (Bb ω) * Bb ω)) :=
    MeasurableAux.measurable_matInv hG
  have hinner : Measurable (fun ω =>
      matInv (transp (Bb ω) * Bb ω) *ᵥ evec (0 : Fin (d + 1))) :=
    MeasurableAux.measurable_mv hinv measurable_const
  exact MeasurableAux.measurable_mv hBb hinner

lemma measurable_HkapInv (P : Params) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Mat (P.n k) (P.d k + 1)} {E : Ω → Mat (P.n k) (P.p k)}
    (hB : Measurable B) (hE : Measurable E) :
    Measurable (fun ω => HkapInv P k (B ω) (E ω)) := by
  unfold HkapInv HkapMat
  have heb : Measurable (fun ω => Ebar (B ω) (E ω)) :=
    DataMeasurable.measurable_Ebar hB hE
  have hgram : Measurable (fun ω =>
      transp (Ebar (B ω) (E ω)) * Ebar (B ω) (E ω)) :=
    MeasurableAux.measurable_mul (MeasurableAux.measurable_transp heb) heb
  have hsmul : Measurable (fun ω =>
      ((rn P k : ℝ)⁻¹) • (transp (Ebar (B ω) (E ω)) * Ebar (B ω) (E ω))) :=
    MeasurableAux.measurable_smul (m := P.p k) (n := P.p k)
      (Ω := Ω) (a := fun _ => ((rn P k : ℝ)⁻¹))
      (A := fun ω => transp (Ebar (B ω) (E ω)) * Ebar (B ω) (E ω))
      measurable_const hgram
  have hadd : Measurable (fun ω =>
      ((rn P k : ℝ)⁻¹) • (transp (Ebar (B ω) (E ω)) * Ebar (B ω) (E ω)) +
        P.κ1 • Iden (P.p k)) :=
    MeasurableAux.measurable_add hsmul measurable_const
  exact MeasurableAux.measurable_matInv hadd

lemma measurable_Model_Kres (M : Model Ω) (k : ℕ) :
    Measurable (M.Kres k) := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hBa : Measurable (M.Ba k) := by
    simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 hB
  have hEa : Measurable (M.Ea k) := by
    simpa [Model.Ea] using DataMeasurable.measurable_foldE 0 hE
  simpa [Model.Kres] using measurable_HkapInv M.P k hBa hEa

lemma measurable_Model_Sres (M : Model Ω) (k : ℕ) :
    Measurable (M.Sres k) := by
  have hB : Measurable (M.B k) := measurable_fst.comp (M.data_meas k)
  have hE : Measurable (M.E k) :=
    measurable_fst.comp (measurable_snd.comp (M.data_meas k))
  have hBa : Measurable (M.Ba k) := by
    simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 hB
  have hEa : Measurable (M.Ea k) := by
    simpa [Model.Ea] using DataMeasurable.measurable_foldE 0 hE
  have heb : Measurable (fun ω => Ebar (M.Ba k ω) (M.Ea k ω)) :=
    DataMeasurable.measurable_Ebar hBa hEa
  have hgram : Measurable (fun ω =>
      transp (Ebar (M.Ba k ω) (M.Ea k ω)) * Ebar (M.Ba k ω) (M.Ea k ω)) :=
    MeasurableAux.measurable_mul (MeasurableAux.measurable_transp heb) heb
  simpa [Model.Sres] using
    MeasurableAux.measurable_smul (m := M.P.p k) (n := M.P.p k)
      (Ω := Ω) (a := fun _ => ((rn M.P k : ℝ)⁻¹))
      (A := fun ω => transp (Ebar (M.Ba k ω) (M.Ea k ω)) *
        Ebar (M.Ba k ω) (M.Ea k ω)) measurable_const hgram

lemma measurable_Model_KSK (M : Model Ω) (k : ℕ) : Measurable (M.KSK k) := by
  have hK := measurable_Model_Kres M k
  have hS := measurable_Model_Sres M k
  simpa [Model.KSK] using
    MeasurableAux.measurable_mul
      (MeasurableAux.measurable_mul hK hS) hK

lemma measurable_matTrace {p : ℕ} : Measurable (matTrace (m := p)) := by
  unfold matTrace
  fun_prop

lemma measurable_nrm2 {m : ℕ} : Measurable (nrm2 (m := m)) := by
  unfold nrm2 dot dotProduct
  fun_prop

lemma measurable_Model_B (M : Model Ω) (k : ℕ) : Measurable (M.B k) :=
  measurable_fst.comp (M.data_meas k)

lemma measurable_Model_E (M : Model Ω) (k : ℕ) : Measurable (M.E k) :=
  measurable_fst.comp (measurable_snd.comp (M.data_meas k))

lemma measurable_Model_Ba (M : Model Ω) (k : ℕ) : Measurable (M.Ba k) := by
  simpa [Model.Ba] using DataMeasurable.measurable_foldB 0 (measurable_Model_B M k)

lemma measurable_Model_Bb (M : Model Ω) (k : ℕ) : Measurable (M.Bb k) := by
  simpa [Model.Bb] using DataMeasurable.measurable_foldB 1 (measurable_Model_B M k)

lemma measurable_Model_Ea (M : Model Ω) (k : ℕ) : Measurable (M.Ea k) := by
  simpa [Model.Ea] using DataMeasurable.measurable_foldE 0 (measurable_Model_E M k)

lemma measurable_Model_Eb (M : Model Ω) (k : ℕ) : Measurable (M.Eb k) := by
  simpa [Model.Eb] using DataMeasurable.measurable_foldE 1 (measurable_Model_E M k)

lemma measurable_Model_rankB (M : Model Ω) (k : ℕ) :
    MeasurableSet {ω | M.rankB k ω} := by
  simpa [Model.rankB] using MeasurableAux.measurable_set_rankFull
    (m := M.P.n k) (n := M.P.d k + 1) (measurable_Model_Bb M k)

lemma measurable_Model_e1InvB (M : Model Ω) (k : ℕ) :
    Measurable (M.e1InvB k) := by
  simpa [Model.e1InvB] using
    DataMeasurable.measurable_e1InvMat (measurable_Model_Bb M k)

lemma measurable_Model_e1InvScaledB (M : Model Ω) (k : ℕ) :
    Measurable (M.e1InvScaledB k) := by
  let e : Vec (M.P.d k + 1) := evec (0 : Fin (M.P.d k + 1))
  have hBb := measurable_Model_Bb M k
  have hgram : Measurable (fun ω => transp (M.Bb k ω) * M.Bb k ω) :=
    MeasurableAux.measurable_mul (MeasurableAux.measurable_transp hBb) hBb
  have hscaled : Measurable (fun ω =>
      (((M.P.n k : ℝ)⁻¹) • (transp (M.Bb k ω) * M.Bb k ω))) :=
    MeasurableAux.measurable_smul (m := M.P.d k + 1) (n := M.P.d k + 1)
      (Ω := Ω) (a := fun _ => ((M.P.n k : ℝ)⁻¹))
      (A := fun ω => transp (M.Bb k ω) * M.Bb k ω) measurable_const hgram
  have hinv : Measurable (fun ω =>
      matInv (((M.P.n k : ℝ)⁻¹) • (transp (M.Bb k ω) * M.Bb k ω))) :=
    MeasurableAux.measurable_matInv hscaled
  have hmv : Measurable (fun ω =>
      mv (matInv (((M.P.n k : ℝ)⁻¹) • (transp (M.Bb k ω) * M.Bb k ω))) e) :=
    MeasurableAux.measurable_mv hinv measurable_const
  simpa [Model.e1InvScaledB, e] using
    MeasurableAux.measurable_dot (Ω := Ω) (m := M.P.d k + 1)
      (v := fun _ => e) (w := fun ω =>
        mv (matInv (((M.P.n k : ℝ)⁻¹) • (transp (M.Bb k ω) * M.Bb k ω))) e)
      measurable_const hmv

lemma measurable_Model_V1 (M : Model Ω) (k : ℕ) : Measurable (M.V1 k) := by
  have hB := measurable_Model_B M k
  have hE := measurable_Model_E M k
  have hBa := measurable_Model_Ba M k
  have hEa := measurable_Model_Ea M k
  have heb := DataMeasurable.measurable_Ebar hBa hEa
  have hbeta := DataMeasurable.measurable_betaHatA M.P k hB hE
  have hHinv := DataMeasurable.measurable_HlamInv M.P k hBa hEa
  have hvec := MeasurableAux.measurable_mv hHinv hbeta
  have hvec2 := MeasurableAux.measurable_mv heb hvec
  have hnorm : Measurable (fun ω => nrm2 (mv (Ebar (M.Ba k ω) (M.Ea k ω))
      (mv (HlamInv M.P k (M.Ba k ω) (M.Ea k ω))
        (betaHatA M.P k (M.B k ω) (M.E k ω))))) :=
    measurable_nrm2.comp hvec2
  have hcoef : Measurable (fun _ : Ω => (M.P.n k : ℝ) * (biasN M.P k) ^ 2) :=
    measurable_const
  change Measurable (fun ω => (M.P.n k : ℝ) * (biasN M.P k) ^ 2 *
    nrm2 (mv (Ebar (M.Ba k ω) (M.Ea k ω))
      (mv (HlamInv M.P k (M.Ba k ω) (M.Ea k ω))
        (betaHatA M.P k (M.B k ω) (M.E k ω)))))
  exact hcoef.mul hnorm

lemma measurable_Model_V2 (M : Model Ω) (k : ℕ) : Measurable (M.V2 k) := by
  have hKSK := measurable_Model_KSK M k
  have hquad : Measurable (fun ω =>
      dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))) :=
    MeasurableAux.measurable_dot (Ω := Ω) (m := M.P.p k)
      (v := fun _ => M.P.βA k) (w := fun ω => mv (M.KSK k ω) (M.P.βA k))
      measurable_const (MeasurableAux.measurable_mv hKSK measurable_const)
  have htrace : Measurable (fun ω => matTrace (M.KSK k ω)) :=
    measurable_matTrace.comp hKSK
  have he1 := measurable_Model_e1InvScaledB M k
  have hprod : Measurable (fun ω => M.e1InvScaledB k ω * matTrace (M.KSK k ω)) :=
    he1.mul htrace
  have hcoef1 : Measurable (fun _ : Ω =>
      (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2) := measurable_const
  have hfirst : Measurable (fun ω =>
      (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2 *
        M.e1InvScaledB k ω * matTrace (M.KSK k ω)) :=
    (hcoef1.mul he1).mul htrace
  have hcoef2 : Measurable (fun _ : Ω => M.alpha * M.biasLim ^ 2) :=
    measurable_const
  have hsecond : Measurable (fun ω =>
      M.alpha * M.biasLim ^ 2 *
        dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))) :=
    hcoef2.mul hquad
  change Measurable (fun ω =>
    (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2 *
      M.e1InvScaledB k ω * matTrace (M.KSK k ω) +
    M.alpha * M.biasLim ^ 2 *
      dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)))
  exact hfirst.add hsecond

lemma measurable_V1CenteredFrom_BE (P : Params) (k : ℕ) :
    Measurable (fun be : BData (P.n k) (P.d k) × EData (P.n k) (P.p k) =>
      V1CenteredFrom P k (foldB 0 be.1) (foldE 0 be.2)
        (foldB 1 be.1) (foldE 1 be.2)) := by
  have hB : Measurable (fun be : BData (P.n k) (P.d k) × EData (P.n k) (P.p k) =>
      be.1) := measurable_fst
  have hE : Measurable (fun be : BData (P.n k) (P.d k) × EData (P.n k) (P.p k) =>
      be.2) := measurable_snd
  have hBa : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => foldB 0 be.1) :=
    DataMeasurable.measurable_foldB 0 hB
  have hBb : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => foldB 1 be.1) :=
    DataMeasurable.measurable_foldB 1 hB
  have hEa : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => foldE 0 be.2) :=
    DataMeasurable.measurable_foldE 0 hE
  have hEb : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => foldE 1 be.2) :=
    DataMeasurable.measurable_foldE 1 hE
  have heb : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => Ebar (foldB 0 be.1) (foldE 0 be.2)) :=
    DataMeasurable.measurable_Ebar hBa hEa
  have hgram : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
          Ebar (foldB 0 be.1) (foldE 0 be.2)) :=
    MeasurableAux.measurable_mul (MeasurableAux.measurable_transp heb) heb
  have hS : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        ((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
          Ebar (foldB 0 be.1) (foldE 0 be.2))) :=
    MeasurableAux.measurable_smul (m := P.p k) (n := P.p k)
      (Ω := BData (P.n k) (P.d k) × EData (P.n k) (P.p k))
      (a := fun _ => ((rn P k : ℝ)⁻¹)) (A := fun be =>
        transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
          Ebar (foldB 0 be.1) (foldE 0 be.2)) measurable_const hgram
  have hK : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => HkapInv P k (foldB 0 be.1) (foldE 0 be.2)) :=
    measurable_HkapInv P k hBa hEa
  have hKS : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
          (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
            Ebar (foldB 0 be.1) (foldE 0 be.2)))) :=
    MeasurableAux.measurable_mul hK hS
  have hKSK : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        (HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
            (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
              Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
          HkapInv P k (foldB 0 be.1) (foldE 0 be.2)) :=
    MeasurableAux.measurable_mul hKS hK
  have hA : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        (rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
            (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
              Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
          HkapInv P k (foldB 0 be.1) (foldE 0 be.2))) :=
    MeasurableAux.measurable_smul (m := P.p k) (n := P.p k)
      (Ω := BData (P.n k) (P.d k) × EData (P.n k) (P.p k))
      (a := fun _ => (rn P k : ℝ)) (A := fun be =>
        (HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
            (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
              Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
          HkapInv P k (foldB 0 be.1) (foldE 0 be.2)) measurable_const hKSK
  have hz : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => olsCoef (foldB 1 be.1)) :=
    measurable_olsCoef hBb
  have hy : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        mv (transp (foldE 1 be.2)) (olsCoef (foldB 1 be.1))) :=
    MeasurableAux.measurable_mv (MeasurableAux.measurable_transp hEb) hz
  have hβ : Measurable (fun _ : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) => P.βA k) := measurable_const
  have hmvAβ : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        mv ((rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
            (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
              Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
          HkapInv P k (foldB 0 be.1) (foldE 0 be.2))) (P.βA k)) :=
    MeasurableAux.measurable_mv hA hβ
  have hcross : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        2 * dot
          (mv ((rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
              (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
                Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
            HkapInv P k (foldB 0 be.1) (foldE 0 be.2))) (P.βA k))
          (mv (transp (foldE 1 be.2)) (olsCoef (foldB 1 be.1)))) :=
    (MeasurableAux.measurable_dot hmvAβ hy).const_mul 2
  have hquad : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        dot (mv (transp (foldE 1 be.2)) (olsCoef (foldB 1 be.1)))
          (mv ((rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
              (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
                Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
            HkapInv P k (foldB 0 be.1) (foldE 0 be.2)))
            (mv (transp (foldE 1 be.2)) (olsCoef (foldB 1 be.1))))) :=
    MeasurableAux.measurable_dot hy
      (MeasurableAux.measurable_mv hA hy)
  have hnrm : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        nrm2 (olsCoef (foldB 1 be.1))) := by
    simpa [nrm2] using MeasurableAux.measurable_dot hz hz
  have htr : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        matTrace ((rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
            (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
              Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
          HkapInv P k (foldB 0 be.1) (foldE 0 be.2)))) :=
    measurable_matTrace.comp hA
  have hlast : Measurable (fun be : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        nrm2 (olsCoef (foldB 1 be.1)) *
          matTrace ((rn P k : ℝ) • ((HkapInv P k (foldB 0 be.1) (foldE 0 be.2) *
              (((rn P k : ℝ)⁻¹) • (transp (Ebar (foldB 0 be.1) (foldE 0 be.2)) *
                Ebar (foldB 0 be.1) (foldE 0 be.2)))) *
            HkapInv P k (foldB 0 be.1) (foldE 0 be.2)))) :=
    hnrm.mul htr
  have hinner := (hcross.add hquad).sub hlast
  have hcoef : Measurable (fun _ : BData (P.n k) (P.d k) ×
      EData (P.n k) (P.p k) =>
        (P.n k : ℝ) * (biasN P k) ^ 2 * (((rn P k : ℝ))⁻¹) ^ 2) :=
    measurable_const
  simpa [V1CenteredFrom] using hcoef.mul hinner

lemma measurable_Model_V1CenteredTerm (M : Model Ω) (k : ℕ) :
    Measurable (fun ω => Model.V1CenteredTerm M k ω) := by
  have hpair : Measurable (fun ω => (M.B k ω, M.E k ω)) :=
    (measurable_Model_B M k).prodMk (measurable_Model_E M k)
  simpa [Model.V1CenteredTerm] using
    (measurable_V1CenteredFrom_BE M.P k).comp hpair

lemma Model.conditionalBracket_bounds (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1)
    {C Cβ Cpn : ℝ} (hC : 0 ≤ C) (hCβ : 0 ≤ Cβ) (hCpn : 0 ≤ Cpn)
    (hE : |(M.P.n k : ℝ) * M.e1InvB k ω| ≤ C)
    (hβ : nrm2 (M.P.βA k) ≤ Cβ)
    (hpn : (M.P.p k : ℝ) / (M.P.n k : ℝ) ≤ Cpn) :
    0 ≤ Model.conditionalBracket M k ω ∧
      Model.conditionalBracket M k ω ≤ Cβ * M.P.κ1⁻¹ + C * Cpn * M.P.κ1⁻¹ := by
  have hn : 0 < M.P.n k := by
    unfold rn at hrn
    omega
  have hprops := Model.Kres_KSK_properties M k ω hrn hκ
  have hnonneg : ∀ x : Vec (M.P.p k), 0 ≤ dot x (mv (M.KSK k ω) x) :=
    hprops.2.2.1
  have hupper : ∀ x : Vec (M.P.p k),
      dot x (mv (M.KSK k ω) x) ≤ M.P.κ1⁻¹ * dot x x :=
    hprops.2.2.2.1
  have hfirst_nonneg : 0 ≤ dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) :=
    hnonneg (M.P.βA k)
  have hfirst_le : dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) ≤
      Cβ * M.P.κ1⁻¹ := by
    have h := hupper (M.P.βA k)
    have hβ_nonneg : 0 ≤ nrm2 (M.P.βA k) := nrm2_nonneg _
    have hc_nonneg : 0 ≤ M.P.κ1⁻¹ := (inv_pos.mpr hκ).le
    have hmul : M.P.κ1⁻¹ * nrm2 (M.P.βA k) ≤ M.P.κ1⁻¹ * Cβ :=
      mul_le_mul_of_nonneg_left hβ hc_nonneg
    have h' : dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) ≤
        M.P.κ1⁻¹ * nrm2 (M.P.βA k) := by simpa [nrm2] using h
    have hcomm : Cβ * M.P.κ1⁻¹ = M.P.κ1⁻¹ * Cβ := mul_comm _ _
    rw [hcomm]
    exact h'.trans hmul
  have he1_nonneg : 0 ≤ M.e1InvB k ω := GaussianAlgebra.e1InvMat_nonneg (M.Bb k ω)
  have htr_nonneg : 0 ≤ matTrace (M.KSK k ω) :=
    matTrace_nonneg_of_quad_bound (M.KSK k ω) hnonneg
  have htr_le : matTrace (M.KSK k ω) ≤ M.P.κ1⁻¹ * (M.P.p k : ℝ) :=
    matTrace_le_of_quad_bound (M.KSK k ω) hupper
  have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hE_le : (M.P.n k : ℝ) * M.e1InvB k ω ≤ C := (abs_le.mp hE).2
  have he1_le : M.e1InvB k ω ≤ C / (M.P.n k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    simpa [mul_comm] using hE_le
  have hsecond_nonneg : 0 ≤ M.e1InvB k ω * matTrace (M.KSK k ω) :=
    mul_nonneg he1_nonneg htr_nonneg
  have hsecond_le : M.e1InvB k ω * matTrace (M.KSK k ω) ≤
      C * Cpn * M.P.κ1⁻¹ := by
    calc
      M.e1InvB k ω * matTrace (M.KSK k ω)
          ≤ (C / (M.P.n k : ℝ)) * (M.P.κ1⁻¹ * (M.P.p k : ℝ)) := by
              exact mul_le_mul he1_le htr_le htr_nonneg
                (div_nonneg hC (Nat.cast_nonneg _))
      _ = C * ((M.P.p k : ℝ) / (M.P.n k : ℝ)) * M.P.κ1⁻¹ := by
              field_simp [hnne]
      _ ≤ C * Cpn * M.P.κ1⁻¹ := by
              have hκinv_nonneg : 0 ≤ M.P.κ1⁻¹ := (inv_pos.mpr hκ).le
              have hC_nonneg : 0 ≤ C := hC
              gcongr
  have hbracket_eq : Model.conditionalBracket M k ω =
      dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) +
        M.e1InvB k ω * matTrace (M.KSK k ω) := rfl
  constructor
  · rw [hbracket_eq]
    exact add_nonneg hfirst_nonneg hsecond_nonneg
  · rw [hbracket_eq]
    exact add_le_add hfirst_le hsecond_le

lemma centered_integral_le_inv_n (P : Params) (k : ℕ)
    (Ba : Mat (P.n k) (P.d k + 1)) (Ea : Mat (P.n k) (P.p k))
    (Bb : Mat (P.n k) (P.d k + 1))
    (hrn : 0 < rn P k) (hκ : 0 < P.κ1)
    {B D CE Cβ Cpn : ℝ}
    (hB0 : 0 ≤ B) (hD0 : 0 ≤ D) (hCE0 : 0 ≤ CE)
    (hCβ : 0 ≤ Cβ) (hCpn : 0 ≤ Cpn)
    (hbias : |biasN P k| ≤ B)
    (hratio : (P.n k : ℝ) / (rn P k : ℝ) ≤ D)
    (hE : (P.n k : ℝ) * e1InvMat Bb ≤ CE)
    (hβ : nrm2 (P.βA k) ≤ Cβ)
    (hpn : (P.p k : ℝ) / (P.n k : ℝ) ≤ Cpn) :
    let K : ℝ := (P.κ1⁻¹) ^ 2 *
      (8 * D ^ 2 * B ^ 4 * CE * Cβ + 4 * D ^ 2 * B ^ 4 * CE ^ 2 * Cpn)
    (∫ eb : Mat (P.n k) (P.p k),
      (V1CenteredFrom P k Ba Ea Bb eb) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k)) ≤ K / (P.n k : ℝ) := by
  intro K
  let nR : ℝ := (P.n k : ℝ)
  let rR : ℝ := (rn P k : ℝ)
  let bias : ℝ := biasN P k
  let e : ℝ := e1InvMat Bb
  let κinv : ℝ := P.κ1⁻¹
  let c : ℝ := nR * bias ^ 2 * (rR⁻¹) ^ 2
  have hn : 0 < nR := by
    dsimp [nR]
    unfold rn at hrn
    exact Nat.cast_pos.mpr (by omega)
  have hne : nR ≠ 0 := ne_of_gt hn
  have hrne : rR ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hrn)
  have he_nonneg : 0 ≤ e := by
    dsimp [e]
    exact GaussianAlgebra.e1InvMat_nonneg Bb
  have hbias4 : bias ^ 4 ≤ B ^ 4 := by
    have hbias2 : bias ^ 2 ≤ B ^ 2 := by
      have habs : |bias| ≤ |B| := by
        rw [abs_of_nonneg hB0]
        exact hbias
      simpa [sq_abs] using (sq_le_sq.mpr habs)
    calc
      bias ^ 4 = (bias ^ 2) ^ 2 := by ring
      _ ≤ (B ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hbias2 2
      _ = B ^ 4 := by ring
  have hratio_nonneg : 0 ≤ nR / rR := div_nonneg hn.le (Nat.cast_nonneg _)
  have hratio2 : (nR / rR) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ hratio_nonneg hratio 2
  have hne_nonneg : 0 ≤ nR * e := mul_nonneg hn.le he_nonneg
  have hA :
      (nR / rR) ^ 2 * bias ^ 4 * (nR * e) * nrm2 (P.βA k) ≤
        D ^ 2 * B ^ 4 * CE * Cβ := by
    have h1 : (nR / rR) ^ 2 * bias ^ 4 ≤ D ^ 2 * B ^ 4 :=
      mul_le_mul hratio2 hbias4 (by positivity) (sq_nonneg D)
    have h2 : (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ≤
        D ^ 2 * B ^ 4 * CE :=
      mul_le_mul h1 (by simpa [e, nR] using hE) hne_nonneg
        (mul_nonneg (sq_nonneg D) (pow_nonneg hB0 4))
    exact mul_le_mul h2 hβ (nrm2_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg D) (pow_nonneg hB0 4)) hCE0)
  have hBterm :
      (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ^ 2 * ((P.p k : ℝ) / nR) ≤
        D ^ 2 * B ^ 4 * CE ^ 2 * Cpn := by
    have h1 : (nR / rR) ^ 2 * bias ^ 4 ≤ D ^ 2 * B ^ 4 :=
      mul_le_mul hratio2 hbias4 (by positivity) (sq_nonneg D)
    have hne2 : (nR * e) ^ 2 ≤ CE ^ 2 := by
      have h' : 0 ≤ nR * e := hne_nonneg
      exact pow_le_pow_left₀ h' (by simpa [e, nR] using hE) 2
    have h2 : (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ^ 2 ≤
        D ^ 2 * B ^ 4 * CE ^ 2 :=
      mul_le_mul h1 hne2 (sq_nonneg _)
        (mul_nonneg (sq_nonneg D) (pow_nonneg hB0 4))
    exact mul_le_mul h2 hpn (div_nonneg (Nat.cast_nonneg _) hn.le)
      (mul_nonneg (mul_nonneg (sq_nonneg D) (pow_nonneg hB0 4)) (sq_nonneg CE))
  have hinside :
      8 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) * nrm2 (P.βA k) +
          4 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ^ 2 *
            ((P.p k : ℝ) / nR) ≤
        8 * D ^ 2 * B ^ 4 * CE * Cβ +
          4 * D ^ 2 * B ^ 4 * CE ^ 2 * Cpn := by
    nlinarith [hA, hBterm]
  have hraw := integral_V1CenteredFrom_sq_le P k Ba Ea Bb hrn hκ
  dsimp only at hraw
  have hrewrite :
      c ^ 2 * (8 * e * (rR * κinv) ^ 2 * nrm2 (P.βA k) +
          4 * e ^ 2 * (rR * κinv) ^ 2 * (P.p k : ℝ)) =
        (κinv ^ 2 / nR) *
          (8 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) * nrm2 (P.βA k) +
            4 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ^ 2 *
              ((P.p k : ℝ) / nR)) := by
    dsimp [c, e, bias, rR, nR, κinv]
    field_simp [hne, hrne]
  have hκinv_nonneg : 0 ≤ κinv ^ 2 / nR := by
    dsimp [κinv]
    positivity
  calc
    (∫ eb : Mat (P.n k) (P.p k),
      (V1CenteredFrom P k Ba Ea Bb eb) ^ 2
        ∂stdNormalMatrix (P.n k) (P.p k))
        ≤ c ^ 2 * (8 * e * (rR * κinv) ^ 2 * nrm2 (P.βA k) +
            4 * e ^ 2 * (rR * κinv) ^ 2 * (P.p k : ℝ)) := by
            simpa [c, e, rR, κinv, mul_assoc] using hraw
    _ = (κinv ^ 2 / nR) *
          (8 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) * nrm2 (P.βA k) +
            4 * (nR / rR) ^ 2 * bias ^ 4 * (nR * e) ^ 2 *
              ((P.p k : ℝ) / nR)) := hrewrite
    _ ≤ (κinv ^ 2 / nR) *
          (8 * D ^ 2 * B ^ 4 * CE * Cβ +
            4 * D ^ 2 * B ^ 4 * CE ^ 2 * Cpn) :=
          mul_le_mul_of_nonneg_left hinside hκinv_nonneg
    _ = K / (P.n k : ℝ) := by
          dsimp [K, nR]
          ring

lemma centered_markov_bound (M : Model Ω) (hM : PaperAssumptions M) (k : ℕ)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1)
    {ε B D CE Cβ Cpn : ℝ}
    (hε : 0 < ε)
    (hB0 : 0 ≤ B) (hD0 : 0 ≤ D) (hCE0 : 0 ≤ CE)
    (hCβ : 0 ≤ Cβ) (hCpn : 0 ≤ Cpn)
    (hbias : |biasN M.P k| ≤ B)
    (hratio : (M.P.n k : ℝ) / (rn M.P k : ℝ) ≤ D)
    (hβ : nrm2 (M.P.βA k) ≤ Cβ)
    (hpn : (M.P.p k : ℝ) / (M.P.n k : ℝ) ≤ Cpn) :
    let K : ℝ := (M.P.κ1⁻¹) ^ 2 *
      (8 * D ^ 2 * B ^ 4 * CE * Cβ + 4 * D ^ 2 * B ^ 4 * CE ^ 2 * Cpn)
    let f' : Ω → ℝ := fun ω =>
      if M.rankB k ω ∧ (M.P.n k : ℝ) * M.e1InvB k ω ≤ CE
        then Model.V1CenteredTerm M k ω else 0
    M.μ.real {ω | ε ≤ |f' ω|} ≤ (K / (M.P.n k : ℝ)) / ε ^ 2 := by
  intro K f'
  classical
  let nR : ℝ := (M.P.n k : ℝ)
  let GoodB : BData (M.P.n k) (M.P.d k) → Prop := fun b =>
    rankFull (foldB 1 b) ∧ nR * e1InvMat (foldB 1 b) ≤ CE
  have hGoodB_meas : MeasurableSet {b : BData (M.P.n k) (M.P.d k) | GoodB b} := by
    have hBb : Measurable (fun b : BData (M.P.n k) (M.P.d k) => foldB 1 b) :=
      DataMeasurable.measurable_foldB 1 measurable_id
    have hrank : MeasurableSet
        {b : BData (M.P.n k) (M.P.d k) | rankFull (foldB 1 b)} :=
      MeasurableAux.measurable_set_rankFull hBb
    have he1 : Measurable
        (fun b : BData (M.P.n k) (M.P.d k) => e1InvMat (foldB 1 b)) :=
      DataMeasurable.measurable_e1InvMat hBb
    have hle : MeasurableSet
        {b : BData (M.P.n k) (M.P.d k) | nR * e1InvMat (foldB 1 b) ≤ CE} :=
      measurableSet_le (measurable_const.mul he1) measurable_const
    have hset : {b : BData (M.P.n k) (M.P.d k) | GoodB b} =
        {b | rankFull (foldB 1 b)} ∩
          {b | nR * e1InvMat (foldB 1 b) ≤ CE} := by
      ext b
      simp [GoodB]
    rw [hset]
    exact hrank.inter hle
  have hf'_meas : Measurable f' := by
    have hB := measurable_Model_B M k
    have hGoodΩ : MeasurableSet {ω : Ω | GoodB (M.B k ω)} :=
      hGoodB_meas.preimage hB
    have hcent := measurable_Model_V1CenteredTerm M k
    have hf : Measurable (fun ω => if GoodB (M.B k ω) then
        Model.V1CenteredTerm M k ω else 0) :=
      Measurable.ite hGoodΩ hcent measurable_const
    have hfun : (fun ω => if GoodB (M.B k ω) then
        Model.V1CenteredTerm M k ω else 0) = f' := by
      funext ω
      simp [f', GoodB, nR, Model.rankB, Model.e1InvB, Model.Bb]
    rw [← hfun]
    exact hf
  let F : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) → ℝ≥0∞ :=
    fun be => ENNReal.ofReal ((if GoodB be.1 then
      V1CenteredFrom M.P k (foldB 0 be.1) (foldE 0 be.2)
        (foldB 1 be.1) (foldE 1 be.2) else 0) ^ 2)
  have hcentBE := measurable_V1CenteredFrom_BE M.P k
  have hgoodPre : MeasurableSet
      {be : BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k) | GoodB be.1} :=
    hGoodB_meas.preimage measurable_fst
  have hFreal : Measurable (fun be : BData (M.P.n k) (M.P.d k) ×
      EData (M.P.n k) (M.P.p k) =>
      if GoodB be.1 then V1CenteredFrom M.P k (foldB 0 be.1) (foldE 0 be.2)
        (foldB 1 be.1) (foldE 1 be.2) else 0) :=
    Measurable.ite hgoodPre hcentBE measurable_const
  have hFsq : Measurable (fun be : BData (M.P.n k) (M.P.d k) ×
      EData (M.P.n k) (M.P.p k) =>
      (if GoodB be.1 then V1CenteredFrom M.P k (foldB 0 be.1) (foldE 0 be.2)
        (foldB 1 be.1) (foldE 1 be.2) else 0) ^ 2) :=
    by simpa only [pow_two] using hFreal.mul hFreal
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp hFsq
  have hK_nonneg : 0 ≤ K / nR := by
    have hn : 0 < nR := by
      dsimp [nR]
      unfold rn at hrn
      exact Nat.cast_pos.mpr (by omega)
    dsimp [K]
    positivity
  have hinner_le : ∀ b : BData (M.P.n k) (M.P.d k),
      (∫⁻ ea, ∫⁻ eb, F (b, (ea, eb))
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)
          ∂stdNormalMatrix (M.P.n k) (M.P.p k)) ≤
        ENNReal.ofReal (K / nR) := by
    intro b
    by_cases hb : GoodB b
    · have hinner : ∀ ea : Mat (M.P.n k) (M.P.p k),
          (∫⁻ eb, F (b, (ea, eb))
              ∂stdNormalMatrix (M.P.n k) (M.P.p k)) ≤
            ENNReal.ofReal (K / nR) := by
        intro ea
        have hIntEq : (∫⁻ eb, F (b, (ea, eb))
            ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
            ∫⁻ eb, ENNReal.ofReal
              ((V1CenteredFrom M.P k (foldB 0 b) ea (foldB 1 b) eb) ^ 2)
              ∂stdNormalMatrix (M.P.n k) (M.P.p k) := by
          apply MeasureTheory.lintegral_congr
          intro eb
          simp [F, hb, foldB, foldE]
        rw [hIntEq]
        have hint := integrable_V1CenteredFrom_sq M.P k (foldB 0 b) ea
          (foldB 1 b) hrn hκ
        have hlin_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (μ := stdNormalMatrix (M.P.n k) (M.P.p k)) hint
          (Filter.Eventually.of_forall (fun eb => sq_nonneg _))
        rw [← hlin_eq]
        apply ENNReal.ofReal_le_ofReal
        exact centered_integral_le_inv_n M.P k (foldB 0 b) ea (foldB 1 b)
          hrn hκ hB0 hD0 hCE0 hCβ hCpn hbias hratio hb.2 hβ hpn
      calc
        (∫⁻ ea,
            ∫⁻ eb, F (b, (ea, eb))
              ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k))
            ≤ ∫⁻ _ea, ENNReal.ofReal (K / nR)
                ∂stdNormalMatrix (M.P.n k) (M.P.p k) :=
              MeasureTheory.lintegral_mono hinner
        _ = ENNReal.ofReal (K / nR) := by
              rw [MeasureTheory.lintegral_const]
              simp
    · calc
        (∫⁻ ea,
            ∫⁻ eb, F (b, (ea, eb))
              ∂stdNormalMatrix (M.P.n k) (M.P.p k)
            ∂stdNormalMatrix (M.P.n k) (M.P.p k))
            ≤ ∫⁻ _ea, (0 : ℝ≥0∞)
                ∂stdNormalMatrix (M.P.n k) (M.P.p k) := by
              apply MeasureTheory.lintegral_mono
              intro ea
              have hzero : (∫⁻ eb, F (b, (ea, eb))
                  ∂stdNormalMatrix (M.P.n k) (M.P.p k)) = 0 := by
                rw [show (∫⁻ eb, F (b, (ea, eb))
                    ∂stdNormalMatrix (M.P.n k) (M.P.p k)) =
                    ∫⁻ _eb, (0 : ℝ≥0∞)
                      ∂stdNormalMatrix (M.P.n k) (M.P.p k) by
                  apply MeasureTheory.lintegral_congr
                  intro eb
                  simp [F, hb, foldB, foldE]]
                simp
              simpa [hzero]
        _ = 0 := by simp
        _ ≤ ENNReal.ofReal (K / nR) := zero_le _
  have hraw := lintegral_raw_BE M hM k (F := F) hF_meas
  have hpoint : ∀ ω : Ω, F (M.B k ω, M.E k ω) = ENNReal.ofReal ((f' ω) ^ 2) := by
    intro ω
    simp [F, f', GoodB, nR, Model.V1CenteredTerm, Model.Ba, Model.Bb,
      Model.Ea, Model.Eb, Model.rankB, Model.e1InvB, Model.B, Model.E, foldB, foldE]
  have hleft : (∫⁻ ω, ENNReal.ofReal ((f' ω) ^ 2) ∂M.μ) =
      ∫⁻ b, ∫⁻ ea, ∫⁻ eb, F (b, (ea, eb))
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂stdNormalMatrix (M.P.n k) (M.P.p k)
        ∂(M.BLaw k) := by
    calc
      (∫⁻ ω, ENNReal.ofReal ((f' ω) ^ 2) ∂M.μ)
          = ∫⁻ ω, F (M.B k ω, M.E k ω) ∂M.μ := by
              exact MeasureTheory.lintegral_congr (fun ω => (hpoint ω).symm)
      _ = _ := hraw
  have hlin : (∫⁻ ω, ENNReal.ofReal ((f' ω) ^ 2) ∂M.μ) ≤ ENNReal.ofReal (K / nR) := by
    rw [hleft]
    have hbconst : (∫⁻ _, ENNReal.ofReal (K / nR)
        ∂(M.BLaw k)) = ENNReal.ofReal (K / nR) := by
      rw [MeasureTheory.lintegral_const]
      simp
    exact (MeasureTheory.lintegral_mono hinner_le).trans_eq hbconst
  simpa [f'] using
    measureReal_le_of_lintegral_ofReal_sq_le hf'_meas hε hK_nonneg hlin

lemma rankB_fail_tendsto (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => M.μ.real {ω : Ω | ¬ M.rankB k ω}) atTop (𝓝 0) := by
  have hcomp : ∀ k, M.μ.real {ω : Ω | ¬ M.rankB k ω} = 1 - M.rankBbProb k := by
    intro k
    change M.μ.real ({ω : Ω | M.rankB k ω}ᶜ) = 1 - M.rankBbProb k
    have h := measureReal_compl (μ := M.μ) (s := {ω : Ω | M.rankB k ω})
      (measurable_Model_rankB M k)
    rw [h]
    simp [Model.rankBbProb, Model.rankB]
  have hlim : Tendsto (fun k => 1 - M.rankBbProb k) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hM.rank_b
    simpa using h
  exact hlim.congr (fun k => (hcomp k).symm)

lemma model_conditionalBracket_tendstoProb (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ (fun k ω => Model.conditionalBracket M k ω)
      (M.f2lim * M.bA +
        M.f5SigmaB * (M.c1lim * (1 - M.c2lim) * M.f2lim)) := by
  obtain ⟨Cβ, hCβ0, hCβ⟩ :=
    exists_nrm2_bound_of_tendsto (p := M.P.p) (v := M.P.βA) hM.signal_b
  let Q : ℕ → Ω → ℝ := fun k ω =>
    dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k))
  let LQ : ℕ → Ω → ℝ := fun k _ =>
    M.f2lim * dot (M.P.βA k) (M.P.βA k)
  have hBilinLittle : LittleOp M.μ (fun k ω =>
      dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) -
        M.f2lim * dot (M.P.βA k) (M.P.βA k)) :=
    model_resolventSResolvent_bilinear_littleOp M hM M.P.βA M.P.βA
      hCβ0 hCβ0 hCβ hCβ
  have hNorm : TendstoProb M.μ
      (fun k _ => nrm2 (M.P.βA k)) M.bA :=
    DataIntegral.tendstoProb_of_tendsto M.μ hM.signal_b
  have hDotConstRaw := ProbabilityLemmas.TendstoProb.const_mul M.μ M.f2lim hNorm
  have hDotConst : TendstoProb M.μ LQ (M.f2lim * M.bA) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hDotConstRaw ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [LQ, nrm2])
  have hQsum := ProbabilityLemmas.tendstoProb_add_little M.μ hDotConst hBilinLittle
  have hQ : TendstoProb M.μ Q (M.f2lim * M.bA) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hQsum ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [Q, LQ])
  have hNE : TendstoProb M.μ
      (fun k ω => (M.P.n k : ℝ) * M.e1InvB k ω) M.f5SigmaB :=
    DataIntegral.tendstoProb_n_e1InvB M hM
  have hTraceDivN : TendstoProb M.μ
      (fun k ω => matTrace (M.KSK k ω) / (M.P.n k : ℝ))
      (M.c1lim * (1 - M.c2lim) * M.f2lim) :=
    model_trace_div_n_tendstoProb M hM
  have hProdRaw := ProbabilityLemmas.TendstoProb.mul M.μ hNE hTraceDivN
  have hProd : TendstoProb M.μ
      (fun k ω => M.e1InvB k ω * matTrace (M.KSK k ω))
      (M.f5SigmaB * (M.c1lim * (1 - M.c2lim) * M.f2lim)) := by
    refine ProbabilityLemmas.TendstoProb.congr M.μ hProdRaw ?_
    filter_upwards [hM.n_pos] with k hn
    filter_upwards with ω
    have hnne : (M.P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    field_simp [hnne]
  have hBrSum := ProbabilityLemmas.TendstoProb.add M.μ hQ hProd
  refine ProbabilityLemmas.TendstoProb.congr M.μ hBrSum ?_
  exact Eventually.of_forall (fun k => by
    filter_upwards with ω
    simp [Q, Model.conditionalBracket])

lemma model_conditionalBracket_opBounded (M : Model Ω) (hM : PaperAssumptions M) :
    OpBounded M.μ (fun k ω => Model.conditionalBracket M k ω) :=
  ProbabilityLemmas.OpBounded.of_tendstoProb M.μ
    (model_conditionalBracket_tendstoProb M hM)

lemma model_V1CenteredTerm_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => Model.V1CenteredTerm M k ω) := by
  unfold LittleOp
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  obtain ⟨Cbias, hB0, hbias⟩ :=
    exists_abs_bound_of_tendsto (DimensionLimits.tendsto_biasN M hM)
  obtain ⟨Cβ, hCβ0, hCβ⟩ :=
    exists_nrm2_bound_of_tendsto (p := M.P.p) (v := M.P.βA) hM.signal_b
  obtain ⟨Cpn, hCpn0, hCpnabs⟩ :=
    exists_abs_bound_of_tendsto (tendsto_p_div_n M hM)
  obtain ⟨D, hD0, hDabs⟩ :=
    exists_abs_bound_of_tendsto (DimensionLimits.tendsto_alphaN M hM)
  obtain ⟨CE, hCE0, hCEtail⟩ :=
    ProbabilityLemmas.OpBounded.of_tendstoProb M.μ
      (DataIntegral.tendstoProb_n_e1InvB M hM)
  have hBadE : Tendsto (fun k => M.μ.real
      {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hCEtail η hη] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hk
  let K : ℝ := (M.P.κ1⁻¹) ^ 2 *
    (8 * D ^ 2 * Cbias ^ 4 * CE * Cβ +
      4 * D ^ 2 * Cbias ^ 4 * CE ^ 2 * Cpn)
  have hnTop : Tendsto (fun k => (M.P.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM.n_tendsto
  have hKlim : Tendsto (fun k => (K / (M.P.n k : ℝ)) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K)).div_atTop hnTop).div_const (ε ^ 2)
  let f' : ℕ → Ω → ℝ := fun k ω =>
    if M.rankB k ω ∧ (M.P.n k : ℝ) * M.e1InvB k ω ≤ CE
      then Model.V1CenteredTerm M k ω else 0
  let g : ℕ → ℝ := fun k =>
    M.μ.real {ω : Ω | ¬ M.rankB k ω} +
      M.μ.real {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|} +
        (K / (M.P.n k : ℝ)) / ε ^ 2
  have hg : Tendsto g atTop (𝓝 0) := by
    have hRank := rankB_fail_tendsto M hM
    have hs1 := hRank.add hBadE
    have hs2 := hs1.add hKlim
    simpa [g, add_assoc] using hs2
  have hκ : 0 < M.P.κ1 := lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1
  have hbound : ∀ᶠ k in atTop,
      M.μ.real {ω : Ω | ε ≤ ‖Model.V1CenteredTerm M k ω - 0‖} ≤ g k := by
    filter_upwards [DimensionLimits.eventually_rn_pos M hM, hM.n_pos] with k hrn hn
    have hratio_nonneg : 0 ≤ (M.P.n k : ℝ) / (rn M.P k : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hratio : (M.P.n k : ℝ) / (rn M.P k : ℝ) ≤ D := by
      have h : |(M.P.n k : ℝ) / (rn M.P k : ℝ)| ≤ D := hDabs k
      rwa [abs_of_nonneg hratio_nonneg] at h
    have hpn_nonneg : 0 ≤ (M.P.p k : ℝ) / (M.P.n k : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpn : (M.P.p k : ℝ) / (M.P.n k : ℝ) ≤ Cpn := by
      have h := hCpnabs k
      rwa [abs_of_nonneg hpn_nonneg] at h
    have hMark := centered_markov_bound M hM k hrn hκ (ε := ε) hε
      hB0 hD0 hCE0 hCβ0 hCpn0 (hbias k) hratio (hCβ k) hpn
    have hMark' : M.μ.real {ω : Ω | ε ≤ |f' k ω|} ≤
        (K / (M.P.n k : ℝ)) / ε ^ 2 := by
      simpa [K, f'] using hMark
    have hsub : {ω : Ω | ε ≤ ‖Model.V1CenteredTerm M k ω - 0‖} ⊆
        ({ω : Ω | ¬ M.rankB k ω} ∪
          {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}) ∪
          {ω : Ω | ε ≤ |f' k ω|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω
      by_cases hgood : M.rankB k ω ∧ (M.P.n k : ℝ) * M.e1InvB k ω ≤ CE
      · right
        have hf : f' k ω = Model.V1CenteredTerm M k ω := by
          simp [f', hgood]
        simpa [hf] using hω
      · left
        by_cases hr : M.rankB k ω
        · right
          have hnle : ¬ (M.P.n k : ℝ) * M.e1InvB k ω ≤ CE :=
            fun h => hgood ⟨hr, h⟩
          have hnonneg : 0 ≤ (M.P.n k : ℝ) * M.e1InvB k ω :=
            mul_nonneg (Nat.cast_nonneg _)
              (GaussianAlgebra.e1InvMat_nonneg (M.Bb k ω))
          change CE < |(M.P.n k : ℝ) * M.e1InvB k ω|
          rw [abs_of_nonneg hnonneg]
          exact lt_of_not_ge hnle
        · exact Or.inl hr
    calc
      M.μ.real {ω : Ω | ε ≤ ‖Model.V1CenteredTerm M k ω - 0‖}
          ≤ M.μ.real (({ω : Ω | ¬ M.rankB k ω} ∪
              {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}) ∪
              {ω : Ω | ε ≤ |f' k ω|}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ M.μ.real ({ω : Ω | ¬ M.rankB k ω} ∪
              {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}) +
            M.μ.real {ω : Ω | ε ≤ |f' k ω|} :=
            measureReal_union_le _ _
      _ ≤ (M.μ.real {ω : Ω | ¬ M.rankB k ω} +
              M.μ.real {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}) +
            M.μ.real {ω : Ω | ε ≤ |f' k ω|} := by
            have h := measureReal_union_le (μ := M.μ)
              {ω : Ω | ¬ M.rankB k ω}
              {ω : Ω | CE < |(M.P.n k : ℝ) * M.e1InvB k ω|}
            linarith
      _ ≤ g k := by
            dsimp [g]
            linarith [hMark']
  exact squeeze_zero' (Eventually.of_forall (fun k => measureReal_nonneg))
    hbound hg

lemma model_V1_sub_V2_littleOp (M : Model Ω) (hM : PaperAssumptions M) :
    LittleOp M.μ (fun k ω => M.V1 k ω - M.V2 k ω) := by
  let Coef : ℕ → ℝ := fun k =>
    M.alphaN k * (biasN M.P k) ^ 2 - M.alpha * M.biasLim ^ 2
  have hBiasSq : Tendsto (fun k => (biasN M.P k) ^ 2) atTop
      (𝓝 (M.biasLim ^ 2)) :=
    (DimensionLimits.tendsto_biasN M hM).pow 2
  have hAlphaBias := (DimensionLimits.tendsto_alphaN M hM).mul hBiasSq
  have hCoefTendsto : Tendsto Coef atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => M.alpha * M.biasLim ^ 2)
        atTop (𝓝 (M.alpha * M.biasLim ^ 2)) := tendsto_const_nhds
    have h := hAlphaBias.sub hConst
    simpa [Coef] using h
  have hCoefLittle : LittleOp M.μ (fun k _ => Coef k) :=
    DataIntegral.littleOp_of_tendsto_zero M.μ hCoefTendsto
  have hBrOp := model_conditionalBracket_opBounded M hM
  have hBrCoefRaw : LittleOp M.μ (fun k ω =>
      Model.conditionalBracket M k ω * Coef k) :=
    ProbabilityLemmas.OpBounded.mul_littleOp M.μ hBrOp hCoefLittle
  have hBrCoef : LittleOp M.μ (fun k ω =>
      Coef k * Model.conditionalBracket M k ω) := by
    refine ProbabilityLemmas.LittleOp.congr M.μ hBrCoefRaw ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      ring)
  have hCent := model_V1CenteredTerm_littleOp M hM
  have hSumRaw := ProbabilityLemmas.LittleOp.add M.μ hCent hBrCoef
  have hSum : LittleOp M.μ (fun k ω =>
      Model.V1CenteredTerm M k ω +
        Coef k * Model.conditionalBracket M k ω) := by
    refine ProbabilityLemmas.LittleOp.congr M.μ hSumRaw ?_
    exact Eventually.of_forall (fun k => by
      filter_upwards with ω
      simp [Coef])
  unfold LittleOp
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hSumMeasure : Tendsto (fun k =>
      M.μ.real {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
        Coef k * Model.conditionalBracket M k ω) - 0‖}) atTop (𝓝 0) := by
    unfold LittleOp at hSum
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hSum
    exact hSum ε hε
  have hRank := rankB_fail_tendsto M hM
  have hκ : 0 < M.P.κ1 := lt_of_lt_of_le hM.kappa_pos hM.kappa_mem.1
  have hbound : ∀ᶠ k in atTop,
      M.μ.real {ω : Ω | ε ≤ ‖(M.V1 k ω - M.V2 k ω) - 0‖} ≤
        M.μ.real {ω : Ω | ¬ M.rankB k ω} +
          M.μ.real {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
            Coef k * Model.conditionalBracket M k ω) - 0‖} := by
    filter_upwards [DimensionLimits.eventually_rn_pos M hM] with k hrn
    have hsub : {ω : Ω | ε ≤ ‖(M.V1 k ω - M.V2 k ω) - 0‖} ⊆
        {ω : Ω | ¬ M.rankB k ω} ∪
          {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
            Coef k * Model.conditionalBracket M k ω) - 0‖} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω
      by_cases hr : M.rankB k ω
      · right
        have hid := Model.V1_sub_V2_eq M k ω hrn hκ hr
        have hsum_eq : Model.V1CenteredTerm M k ω +
            Coef k * Model.conditionalBracket M k ω =
            M.V1 k ω - M.V2 k ω := by
          dsimp [Coef]
          exact hid.symm
        simpa [hsum_eq] using hω
      · exact Or.inl hr
    calc
      M.μ.real {ω : Ω | ε ≤ ‖(M.V1 k ω - M.V2 k ω) - 0‖}
          ≤ M.μ.real ({ω : Ω | ¬ M.rankB k ω} ∪
              {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
                Coef k * Model.conditionalBracket M k ω) - 0‖}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ M.μ.real {ω : Ω | ¬ M.rankB k ω} +
            M.μ.real {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
              Coef k * Model.conditionalBracket M k ω) - 0‖} :=
            measureReal_union_le _ _
  have hg : Tendsto (fun k =>
      M.μ.real {ω : Ω | ¬ M.rankB k ω} +
        M.μ.real {ω : Ω | ε ≤ ‖(Model.V1CenteredTerm M k ω +
          Coef k * Model.conditionalBracket M k ω) - 0‖}) atTop (𝓝 0) := by
    simpa using hRank.add hSumMeasure
  exact squeeze_zero' (Eventually.of_forall (fun k => measureReal_nonneg))
    hbound hg

end LemmaB1

namespace LemmaB5

/-! The following axiom is the Gaussian specialization of the bilinear
resolvent CLT used in the paper as Lemma D.2 ([64, Theorem 2.3]).  The finite-n
centering is the deterministic equivalent `finiteCenter` from the paper, and
`scaleGramBy m E` is `EᵀE / m`.  All deterministic algebra, Wishart projection
transfer, rank localization, and the final variance simplification are proved
below. -/
axiom gaussian_bilinear_resolvent_CLT
    (m p : ℕ → ℕ) (κ c bA tM g : ℝ)
    (hκ : 0 < κ) (hc : 0 < c)
    (hp : Tendsto p atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (m k : ℝ)) atTop (𝓝 c))
    (β θ : ∀ k, Vec (p k))
    (hβ : Tendsto (fun k => nrm2 (β k)) atTop (𝓝 bA))
    (hθ : Tendsto (fun k => nrm2 (θ k)) atTop (𝓝 tM))
    (hβθ : Tendsto (fun k => dot (β k) (θ k)) atTop (𝓝 g))
    (t : ℝ) :
    Tendsto
      (fun k => ∫ E : Mat (m k) (p k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.sqrt (p k : ℝ) *
            (dot (β k) (mv (resolventMat κ (scaleGramBy (m k) E)) (θ k)) -
              finiteCenter (p k) κ ((p k : ℝ) / (m k : ℝ)) *
                dot (β k) (θ k))) : ℝ))
        ∂stdNormalMatrix (m k) (p k))
      atTop
      (𝓝 (Complex.exp (-
        ((((κ * f1 κ c) ^ 4 * h1 (-κ) c * (g ^ 2 + bA * tM)) : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / 2)))

noncomputable def d3Scale (M : Model Ω) (k : ℕ) : ℝ :=
  -(M.P.κ1 * biasN M.P k) /
    Real.sqrt ((M.P.p k : ℝ) / (M.P.n k : ℝ))

noncomputable def d3Beta (M : Model Ω) (k : ℕ) : Vec (M.P.p k) :=
  d3Scale M k • M.P.βA k

noncomputable def Delta3FromRes (M : Model Ω) (k : ℕ)
    (S : Mat (M.P.p k) (M.P.p k)) : ℝ :=
  Real.sqrt (M.P.n k : ℝ) *
    (biasN M.P k * dot (M.P.βA k)
      (M.P.θM k - M.P.κ1 • mv (resolventMat M.P.κ1 S) (M.P.θM k)) -
      dot (M.P.βA k) (M.P.θM k))

noncomputable def D3StatFromRes (M : Model Ω) (k : ℕ)
    (S : Mat (M.P.p k) (M.P.p k)) : ℝ :=
  Real.sqrt (M.P.p k : ℝ) *
    (dot (d3Beta M k) (mv (resolventMat M.P.κ1 S) (M.P.θM k)) -
      f1n M.P k * dot (d3Beta M k) (M.P.θM k))

lemma measurable_Delta3FromRes (M : Model Ω) (k : ℕ) :
    Measurable (Delta3FromRes M k) := by
  have hS : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      resolventMat M.P.κ1 S) := measurable_resolventMat M.P.κ1
  have hmv : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      mv (resolventMat M.P.κ1 S) (M.P.θM k)) :=
    MeasurableAux.measurable_mv hS measurable_const
  have hsmul : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      M.P.κ1 • mv (resolventMat M.P.κ1 S) (M.P.θM k)) :=
    MeasurableAux.measurable_vec_smul (m := M.P.p k)
      (Ω := Mat (M.P.p k) (M.P.p k))
      (a := fun _ => M.P.κ1)
      (v := fun S => mv (resolventMat M.P.κ1 S) (M.P.θM k))
      measurable_const hmv
  have htheta : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      M.P.θM k - M.P.κ1 • mv (resolventMat M.P.κ1 S) (M.P.θM k)) :=
    measurable_const.sub hsmul
  have hdot : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      dot (M.P.βA k)
        (M.P.θM k - M.P.κ1 • mv (resolventMat M.P.κ1 S) (M.P.θM k))) :=
    MeasurableAux.measurable_dot measurable_const htheta
  have hinner : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      biasN M.P k * dot (M.P.βA k)
          (M.P.θM k - M.P.κ1 • mv (resolventMat M.P.κ1 S) (M.P.θM k)) -
        dot (M.P.βA k) (M.P.θM k)) :=
    (measurable_const.mul hdot).sub measurable_const
  exact measurable_const.mul hinner

lemma Delta3_eq_Delta3FromRes (M : Model Ω) (k : ℕ) (ω : Ω)
    (hrn : 0 < rn M.P k) (hκ : 0 < M.P.κ1) :
    M.Delta3 k ω = Delta3FromRes M k (M.Sres k ω) := by
  have htheta := ResolventAlgebra.thetaBase_eq_of_rn_pos M.P k hrn hκ
    (M.B k ω) (M.E k ω)
  dsimp [Model.Delta3, delta3, Delta3FromRes]
  rw [htheta]
  have hres : M.Kres k ω = resolventMat M.P.κ1 (M.Sres k ω) :=
    Model.Kres_eq_resolventMat M k ω
  change Real.sqrt (M.P.n k : ℝ) *
      (biasN M.P k * dot (M.P.βA k)
        (M.P.θM k - M.P.κ1 • mv (M.Kres k ω) (M.P.θM k)) -
        dot (M.P.βA k) (M.P.θM k)) = _
  rw [hres]

lemma d3Scale_eq_sqrt_div (M : Model Ω) (k : ℕ)
    (hn : 0 < M.P.n k) (hp : 0 < M.P.p k) :
    d3Scale M k = -(M.P.κ1 * biasN M.P k) *
      (Real.sqrt (M.P.n k : ℝ) / Real.sqrt (M.P.p k : ℝ)) := by
  dsimp [d3Scale]
  have hsqrt_div : Real.sqrt ((M.P.p k : ℝ) / (M.P.n k : ℝ)) =
      Real.sqrt (M.P.p k : ℝ) / Real.sqrt (M.P.n k : ℝ) :=
    Real.sqrt_div (Nat.cast_nonneg _) _
  rw [hsqrt_div]
  have hspos : 0 < Real.sqrt (M.P.p k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsnpos : 0 < Real.sqrt (M.P.n k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  field_simp [hspos.ne', hsnpos.ne']

lemma Delta3FromRes_eq_D3StatFromRes (M : Model Ω) (k : ℕ)
    (S : Mat (M.P.p k) (M.P.p k))
    (hn : 0 < M.P.n k) (hp : 0 < M.P.p k)
    (hden : 1 - M.P.κ1 * f1n M.P k ≠ 0) :
    Delta3FromRes M k S = D3StatFromRes M k S := by
  let b : ℝ := biasN M.P k
  let f : ℝ := f1n M.P k
  let q : ℝ := dot (M.P.βA k) (M.P.θM k)
  let r : ℝ := dot (M.P.βA k)
    (mv (resolventMat M.P.κ1 S) (M.P.θM k))
  have hb : b * (1 - M.P.κ1 * f) = 1 := by
    dsimp [b]
    dsimp [f]
    rw [biasN]
    field_simp [hden]
  have hscale := d3Scale_eq_sqrt_div M k hn hp
  have hdist : Delta3FromRes M k S =
      Real.sqrt (M.P.n k : ℝ) * (b * (q - M.P.κ1 * r) - q) := by
    dsimp [Delta3FromRes, q, r, b]
    simp only [Basic.dot_sub_right, Basic.dot_smul_right]
  have hstat : D3StatFromRes M k S =
      d3Scale M k * Real.sqrt (M.P.p k : ℝ) * (r - f * q) := by
    dsimp [D3StatFromRes, d3Beta, f, q, r]
    simp only [Basic.dot_smul_left]
    ring
  have hsqrtp : 0 < Real.sqrt (M.P.p k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsqrtn : 0 < Real.sqrt (M.P.n k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hstat' : D3StatFromRes M k S =
      -(M.P.κ1 * b) * Real.sqrt (M.P.n k : ℝ) * (r - f * q) := by
    rw [hstat, hscale]
    field_simp [hsqrtp.ne']
    ring
  have hleft : Delta3FromRes M k S =
      -(M.P.κ1 * b) * Real.sqrt (M.P.n k : ℝ) * (r - f * q) := by
    rw [hdist]
    have hb' : b = 1 + b * M.P.κ1 * f := by
      linear_combination hb
    linear_combination (Real.sqrt (M.P.n k : ℝ) * q) * hb'
  exact hleft.trans hstat'.symm

lemma measurable_D3StatFromRes (M : Model Ω) (k : ℕ) :
    Measurable (D3StatFromRes M k) := by
  have hres : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
      dot (d3Beta M k) (mv (resolventMat M.P.κ1 S) (M.P.θM k))) :=
    measurable_resolvent_bilinear M.P.κ1 (d3Beta M k) (M.P.θM k)
  exact measurable_const.mul (hres.sub measurable_const)

noncomputable def d3ScaleLim (M : Model Ω) : ℝ :=
  -(M.P.κ1 * M.biasLim) / Real.sqrt (M.c1lim * (1 - M.c2lim))

lemma d3Scale_tendsto (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (d3Scale M) atTop (𝓝 (d3ScaleLim M)) := by
  have hcprod : 0 < M.c1lim * (1 - M.c2lim) :=
    mul_pos hM.c1_pos (sub_pos.mpr hM.c2_lt_one)
  have hratio : Tendsto (fun k => (M.P.p k : ℝ) / (M.P.n k : ℝ)) atTop
      (𝓝 (M.c1lim * (1 - M.c2lim))) := tendsto_p_div_n M hM
  have hsqrt : Tendsto (fun k => Real.sqrt ((M.P.p k : ℝ) / (M.P.n k : ℝ)))
      atTop (𝓝 (Real.sqrt (M.c1lim * (1 - M.c2lim)))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hratio
  have hsqrt_ne : Real.sqrt (M.c1lim * (1 - M.c2lim)) ≠ 0 :=
    (Real.sqrt_pos.mpr hcprod).ne'
  have hnum : Tendsto (fun k => -(M.P.κ1 * biasN M.P k)) atTop
      (𝓝 (-(M.P.κ1 * M.biasLim))) :=
    ((tendsto_const_nhds.mul (DimensionLimits.tendsto_biasN M hM)).neg)
  have hprod := hnum.mul (hsqrt.inv₀ hsqrt_ne)
  have hfun : d3Scale M = fun k => -(M.P.κ1 * biasN M.P k) *
      (Real.sqrt ((M.P.p k : ℝ) / (M.P.n k : ℝ)))⁻¹ := by
    funext k
    simp [d3Scale, div_eq_mul_inv]
  rw [hfun]
  simpa [d3ScaleLim, div_eq_mul_inv] using hprod

lemma d3Beta_nrm2_tendsto (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => nrm2 (d3Beta M k)) atTop
      (𝓝 ((d3ScaleLim M) ^ 2 * M.bA)) := by
  have hs := d3Scale_tendsto M hM
  have hfun : (fun k => nrm2 (d3Beta M k)) =
      fun k => (d3Scale M k) ^ 2 * nrm2 (M.P.βA k) := by
    funext k
    dsimp [d3Beta]
    rw [nrm2_smul]
  rw [hfun]
  simpa [pow_two] using (hs.mul hs).mul hM.signal_b

lemma d3Beta_dot_theta_tendsto (M : Model Ω) (hM : PaperAssumptions M) :
    Tendsto (fun k => dot (d3Beta M k) (M.P.θM k)) atTop
      (𝓝 (d3ScaleLim M * M.g)) := by
  have hfun : (fun k => dot (d3Beta M k) (M.P.θM k)) =
      fun k => d3Scale M k * dot (M.P.βA k) (M.P.θM k) := by
    funext k
    dsimp [d3Beta]
    rw [Basic.dot_smul_left]
  rw [hfun]
  exact (d3Scale_tendsto M hM).mul hM.signal_g

lemma Delta3_eq_D3StatFromRes_of_pos (M : Model Ω) (k : ℕ) (ω : Ω)
    (hn : 0 < M.P.n k) (hp : 0 < M.P.p k) (hrn : 0 < rn M.P k)
    (hκ : 0 < M.P.κ1) :
    M.Delta3 k ω = D3StatFromRes M k (M.Sres k ω) := by
  have hc1 : 0 < c1n M.P k := by
    dsimp [c1n]
    positivity
  have hspec := finiteCenter_spec (p := M.P.p k) (κ := M.P.κ1) (c := c1n M.P k)
    hp hκ hc1
  have hlt : M.P.κ1 * f1n M.P k < 1 := by
    have hm := mul_lt_mul_of_pos_left hspec.2.1 hκ
    simpa [f1n, mul_inv_cancel₀ hκ.ne'] using hm
  have hden : 1 - M.P.κ1 * f1n M.P k ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  exact (Delta3_eq_Delta3FromRes M k ω hrn hκ).trans
    (Delta3FromRes_eq_D3StatFromRes M k (M.Sres k ω) hn hp hden)

lemma wishart_D3Stat_tendsto (M : Model Ω) (hM : PaperAssumptions M) (t : ℝ) :
    Tendsto
      (fun k => ∫ Z : Mat (rn M.P k) (M.P.p k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k (scaledGram Z) : ℝ) : ℂ))
        ∂stdNormalMatrix (rn M.P k) (M.P.p k))
      atTop
      (𝓝 (Complex.exp (-(M.Vlim : ℂ) * (t : ℂ) ^ 2 / 2))) := by
  obtain ⟨hκ, hc, hp, hratio⟩ := model_spectral_hypotheses M hM
  let A : ℝ := d3ScaleLim M
  let bA' : ℝ := A ^ 2 * M.bA
  let g' : ℝ := A * M.g
  have hm : Tendsto (rn M.P) atTop atTop := DimensionLimits.tendsto_rn_atTop M hM
  have hratio' : Tendsto (fun k => (M.P.p k : ℝ) / (rn M.P k : ℝ))
      atTop (𝓝 M.c1lim) := by
    simpa [c1n] using hM.c1_limit
  have hbeta : Tendsto (fun k => nrm2 (d3Beta M k)) atTop (𝓝 bA') := by
    simpa [bA', A] using d3Beta_nrm2_tendsto M hM
  have hdot : Tendsto (fun k => dot (d3Beta M k) (M.P.θM k)) atTop (𝓝 g') := by
    simpa [g', A] using d3Beta_dot_theta_tendsto M hM
  have hW := gaussian_bilinear_resolvent_CLT
    (fun k => rn M.P k) M.P.p M.P.κ1 M.c1lim bA' M.tM g'
    hκ hc hp hm hratio'
    (fun k => d3Beta M k) (fun k => M.P.θM k)
    hbeta hM.signal_t hdot t
  have hW' : Tendsto
      (fun k => ∫ Z : Mat (rn M.P k) (M.P.p k),
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k (scaledGram Z) : ℝ) : ℂ))
        ∂stdNormalMatrix (rn M.P k) (M.P.p k))
      atTop
      (𝓝 (Complex.exp (- (((((M.P.κ1 * f1 M.P.κ1 M.c1lim) ^ 4 *
        h1 (-M.P.κ1) M.c1lim * (g' ^ 2 + bA' * M.tM)) : ℝ) : ℂ)) *
          (t : ℂ) ^ 2 / 2))) := by
    simpa [D3StatFromRes, d3Beta, scaledGram, f1n, c1n] using hW
  have hcprod : 0 < M.c1lim * (1 - M.c2lim) :=
    mul_pos hM.c1_pos (sub_pos.mpr hM.c2_lt_one)
  have hA_sq : A ^ 2 = (M.P.κ1 * M.biasLim) ^ 2 /
      (M.c1lim * (1 - M.c2lim)) := by
    dsimp [A, d3ScaleLim]
    rw [div_pow, neg_sq]
    rw [Real.sq_sqrt (le_of_lt hcprod)]
  have hvariance :
      (M.P.κ1 * f1 M.P.κ1 M.c1lim) ^ 4 * h1 (-M.P.κ1) M.c1lim *
        (g' ^ 2 + bA' * M.tM) = M.Vlim := by
    have hCne : M.c1lim * (1 - M.c2lim) ≠ 0 := hcprod.ne'
    dsimp [bA', g']
    rw [show (A * M.g) ^ 2 + A ^ 2 * M.bA * M.tM =
        A ^ 2 * (M.g ^ 2 + M.bA * M.tM) by ring]
    rw [hA_sq]
    dsimp [Model.Vlim, Model.f1lim]
    field_simp [hCne]
  convert hW' using 1
  congr 1
  rw [hvariance]

theorem model_Delta3_tendstoGaussian (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoGaussian M.μ M.Delta3 M.Vlim := by
  intro t
  let L : ℂ := Complex.exp (-(M.Vlim : ℂ) * (t : ℂ) ^ 2 / 2)
  let W : ℕ → ℂ := fun k =>
    ∫ Z : Mat (rn M.P k) (M.P.p k),
      Complex.exp (Complex.I * (t : ℂ) *
        ((D3StatFromRes M k (scaledGram Z) : ℝ) : ℂ))
      ∂stdNormalMatrix (rn M.P k) (M.P.p k)
  have hW : Tendsto W atTop (𝓝 L) := by
    simpa [W, L] using wishart_D3Stat_tendsto M hM t
  let A : ℕ → ℂ := fun k =>
    ∫ ω, (if M.rankA k ω then
      Complex.exp (Complex.I * (t : ℂ) *
        ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ)) else 0) ∂M.μ
  let B : ℕ → ℂ := fun k =>
    ∫ ω, (if M.rankA k ω then 0 else
      Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ))) ∂M.μ
  have hφ : Continuous (fun y : ℝ =>
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) := by fun_prop
  have hA_bound : ∀ (k : ℕ) ω,
      ‖(if M.rankA k ω then
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ)) else 0)‖ ≤ 1 := by
    intro k ω
    by_cases hr : M.rankA k ω
    · simp [hr, ProbabilityLemmas.norm_characteristic_factor]
    · simp [hr]
  have hB_bound : ∀ (k : ℕ) ω,
      ‖(if M.rankA k ω then 0 else
        Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ)))‖ ≤ 1 := by
    intro k ω
    by_cases hr : M.rankA k ω
    · simp [hr]
    · simp [hr, ProbabilityLemmas.norm_characteristic_factor]
  have hA_meas : ∀ k : ℕ, Measurable (fun ω : Ω =>
      if M.rankA k ω then
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ)) else 0) := by
    intro k
    have hG : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k S : ℝ) : ℂ))) :=
      hφ.measurable.comp (measurable_D3StatFromRes M k)
    exact Measurable.ite (rankA_measurable M k)
      (hG.comp (LemmaB1.measurable_Model_Sres M k)) measurable_const
  have hB_meas : ∀ k : ℕ, Measurable (fun ω : Ω =>
      if M.rankA k ω then 0 else
        Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ))) := by
    intro k
    have hDelta3 : Measurable (M.Delta3 k) := by
      simpa [Model.Delta3] using
        DataMeasurable.measurable_delta3 M.P k (LemmaB1.measurable_Model_B M k)
          (LemmaB1.measurable_Model_E M k)
    exact Measurable.ite (rankA_measurable M k) measurable_const
      (hφ.measurable.comp hDelta3)
  have hAint : ∀ k : ℕ, Integrable (fun ω : Ω =>
      if M.rankA k ω then
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ)) else 0) M.μ := by
    intro k
    exact Integrable.of_bound (hA_meas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hA_bound k))
  have hBint : ∀ k : ℕ, Integrable (fun ω : Ω =>
      if M.rankA k ω then 0 else
        Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ))) M.μ := by
    intro k
    exact Integrable.of_bound (hB_meas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hB_bound k))
  obtain ⟨hκ, _, _, _⟩ := model_spectral_hypotheses M hM
  have hpoint : ∀ᶠ k in atTop, ∀ ω : Ω,
      Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ)) =
        (if M.rankA k ω then
          Complex.exp (Complex.I * (t : ℂ) *
            ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ))
        else Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ))) := by
    filter_upwards [DimensionLimits.eventually_rn_pos M hM,
      DimensionLimits.eventually_p_pos M hM, hM.n_pos] with k hrn hp hn
    intro ω
    by_cases hr : M.rankA k ω
    · simp only [hr, if_true]
      rw [Delta3_eq_D3StatFromRes_of_pos M k ω hn hp hrn hκ]
    · simp [hr]
  have hsplit : ∀ᶠ k in atTop,
      (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        ((M.Delta3 k ω : ℝ) : ℂ)) ∂M.μ) = A k + B k := by
    filter_upwards [hpoint] with k hk
    calc
      (∫ ω, Complex.exp (Complex.I * (t : ℂ) *
          ((M.Delta3 k ω : ℝ) : ℂ)) ∂M.μ)
          = ∫ ω, (if M.rankA k ω then
              Complex.exp (Complex.I * (t : ℂ) *
                ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ))
            else Complex.exp (Complex.I * (t : ℂ) *
              ((M.Delta3 k ω : ℝ) : ℂ))) ∂M.μ :=
            integral_congr_ae (Filter.Eventually.of_forall hk)
      _ = ∫ ω, ((if M.rankA k ω then
              Complex.exp (Complex.I * (t : ℂ) *
                ((D3StatFromRes M k (M.Sres k ω) : ℝ) : ℂ)) else 0) +
            (if M.rankA k ω then 0 else
              Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ))))
            ∂M.μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro ω
            by_cases hr : M.rankA k ω <;> simp [hr]
      _ = A k + B k := integral_add (hAint k) (hBint k)
  have hAeq : ∀ᶠ k in atTop, A k = M.rankBaProb k • W k := by
    filter_upwards [hM.nd_lt_n] with k hndlt
    have hnd : M.P.d k + 1 ≤ M.P.n k := le_of_lt hndlt
    have hG : Measurable (fun S : Mat (M.P.p k) (M.P.p k) =>
        Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k S : ℝ) : ℂ))) :=
      hφ.measurable.comp (measurable_D3StatFromRes M k)
    have hGb : ∀ S : Mat (M.P.p k) (M.P.p k),
        ‖Complex.exp (Complex.I * (t : ℂ) *
          ((D3StatFromRes M k S : ℝ) : ℂ))‖ ≤ 1 := by
      intro S
      rw [ProbabilityLemmas.norm_characteristic_factor]
    simpa [A, W] using integral_rankA_projected_complex M hM k hnd hG hGb
  have hBnorm_le : ∀ k : ℕ, ‖B k‖ ≤
      M.μ.real {ω : Ω | ¬ M.rankA k ω} := by
    intro k
    calc
      ‖B k‖ ≤ ∫ ω, ‖(if M.rankA k ω then (0 : ℂ) else
          Complex.exp (Complex.I * (t : ℂ) * ((M.Delta3 k ω : ℝ) : ℂ)))‖ ∂M.μ :=
            norm_integral_le_integral_norm _
      _ = ∫ ω, (if M.rankA k ω then (0 : ℝ) else 1) ∂M.μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro ω
            by_cases hr : M.rankA k ω <;>
              simp [hr, ProbabilityLemmas.norm_characteristic_factor]
      _ = M.μ.real {ω : Ω | ¬ M.rankA k ω} := by
            have hset : MeasurableSet {ω : Ω | ¬ M.rankA k ω} :=
              (rankA_measurable M k).compl
            have hfun : (fun ω : Ω => if M.rankA k ω then (0 : ℝ) else 1) =
                ({ω : Ω | ¬ M.rankA k ω}).indicator (fun _ => (1 : ℝ)) := by
              funext ω
              by_cases hr : M.rankA k ω <;> simp [hr]
            rw [hfun, MeasureTheory.integral_indicator hset, MeasureTheory.setIntegral_const]
            simp [Measure.real]
  have hBnorm0 : Tendsto (fun k => ‖B k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => norm_nonneg (B k)))
      (Eventually.of_forall hBnorm_le) (rankA_fail_tendsto M hM)
  have hB0 : Tendsto B atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hBnorm0
  have hrankW : Tendsto (fun k => M.rankBaProb k • W k) atTop (𝓝 L) := by
    have h := hM.rank_a.smul hW
    simpa [L] using h
  have hsum : Tendsto (fun k => M.rankBaProb k • W k + B k) atTop (𝓝 L) := by
    simpa using hrankW.add hB0
  refine hsum.congr' ?_
  filter_upwards [hsplit, hAeq] with k hk hA
  rw [hk, hA]

end LemmaB5

namespace MainTheorem

lemma nonneg_of_tendstoProb_eventually (M : Model Ω)
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : ∀ᶠ k in atTop, ∀ ω, 0 ≤ X k ω)
    (h : TendstoProb M.μ X c) : 0 ≤ c := by
  by_contra hc
  have hcneg : c < 0 := lt_of_not_ge hc
  have hδ : 0 < -c / 2 := by linarith
  unfold TendstoProb LittleOp at h
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at h
  have ht0 := h (-c / 2) hδ
  have ht : Tendsto (fun k =>
      M.μ.real {ω : Ω | -c / 2 ≤ ‖X k ω - c‖}) atTop (𝓝 0) := by
    simpa using ht0
  have heq : ∀ᶠ k in atTop,
      {ω : Ω | -c / 2 ≤ ‖X k ω - c‖} = Set.univ := by
    filter_upwards [hX] with k hk
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have hx := hk ω
    have hnorm : ‖X k ω - c‖ = |X k ω - c| := Real.norm_eq_abs _
    have hxc : 0 ≤ X k ω - c := sub_nonneg.mpr (by linarith : c ≤ X k ω)
    rw [hnorm, abs_of_nonneg hxc]
    linarith
  have hconst : Tendsto (fun k =>
      M.μ.real {ω : Ω | -c / 2 ≤ ‖X k ω - c‖}) atTop (𝓝 1) := by
    have hEq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] fun k =>
        M.μ.real {ω : Ω | -c / 2 ≤ ‖X k ω - c‖} := by
      filter_upwards [heq] with k hk
      rw [hk]
      simp [Measure.real]
    exact tendsto_const_nhds.congr' hEq
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hconst ht
  norm_num at h10

lemma model_Vlim_nonneg (M : Model Ω) (hM : PaperAssumptions M) :
    0 ≤ M.Vlim := by
  let W : ℕ → ℂ := fun k =>
    ∫ Z : Mat (rn M.P k) (M.P.p k),
      Complex.exp (Complex.I * (1 : ℂ) *
        ((LemmaB5.D3StatFromRes M k (scaledGram Z) : ℝ) : ℂ))
      ∂stdNormalMatrix (rn M.P k) (M.P.p k)
  let L : ℂ := Complex.exp (-(M.Vlim : ℂ) * (1 : ℂ) ^ 2 / 2)
  have hW : Tendsto W atTop (𝓝 L) := by
    simpa [W, L] using LemmaB5.wishart_D3Stat_tendsto M hM 1
  have hWnorm_le : ∀ k, ‖W k‖ ≤ 1 := by
    intro k
    calc
      ‖W k‖ ≤ ∫ Z : Mat (rn M.P k) (M.P.p k),
            ‖Complex.exp (Complex.I * (1 : ℂ) *
            ((LemmaB5.D3StatFromRes M k (scaledGram Z) : ℝ) : ℂ))‖
          ∂stdNormalMatrix (rn M.P k) (M.P.p k) :=
            norm_integral_le_integral_norm _
      _ = ∫ _ : Mat (rn M.P k) (M.P.p k), (1 : ℝ)
          ∂stdNormalMatrix (rn M.P k) (M.P.p k) := by
            refine integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro Z
            exact ProbabilityLemmas.norm_characteristic_factor 1
              (LemmaB5.D3StatFromRes M k (scaledGram Z))
      _ = 1 := by
            exact MeasureTheory.integral_eq_const
              (μ := stdNormalMatrix (rn M.P k) (M.P.p k))
              (f := fun _ : Mat (rn M.P k) (M.P.p k) => (1 : ℝ)) (c := 1)
              (Filter.Eventually.of_forall (fun _ => rfl))
  have hnorm := hW.norm
  have hLle : ‖L‖ ≤ 1 :=
    le_of_tendsto_of_tendsto' hnorm tendsto_const_nhds
      hWnorm_le
  have hcast : -(M.Vlim : ℂ) * (1 : ℂ) ^ 2 / 2 =
      (((-(M.Vlim / 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  have hLnorm : ‖L‖ = Real.exp (-(M.Vlim / 2)) := by
    dsimp [L]
    rw [hcast, Complex.norm_exp_ofReal]
  have hexp : Real.exp (-(M.Vlim / 2)) ≤ 1 := by
    simpa [hLnorm] using hLle
  have hexp' : Real.exp (-(M.Vlim / 2)) ≤ Real.exp 0 := by
    simpa using hexp
  have hle : -(M.Vlim / 2) ≤ 0 := Real.exp_le_exp.mp hexp'
  linarith

lemma model_W2_tendstoProb_W4 (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ M.W2 M.W4 := by
  have h23 : LittleOp M.μ (fun k ω => M.W2 k ω - M.W3 k ω) :=
    model_W2_sub_W3_littleOp M hM
  have h34 : LittleOp M.μ (fun k ω => M.W3 k ω - M.W4) :=
    model_W3_tendstoProb_W4 M hM
  have hsum := ProbabilityLemmas.LittleOp.add M.μ h23 h34
  exact ProbabilityLemmas.LittleOp.congr M.μ hsum (by
    filter_upwards with k
    filter_upwards with ω
    ring)

lemma model_V2_tendstoProb_V4 (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ M.V2 M.V4 := by
  have h23 : LittleOp M.μ (fun k ω => M.V2 k ω - M.V3 k ω) :=
    model_V2_sub_V3_littleOp M hM
  have h34 : LittleOp M.μ (fun k ω => M.V3 k ω - M.V4) :=
    model_V3_tendstoProb_V4 M hM
  have hsum := ProbabilityLemmas.LittleOp.add M.μ h23 h34
  exact ProbabilityLemmas.LittleOp.congr M.μ hsum (by
    filter_upwards with k
    filter_upwards with ω
    ring)

lemma model_V2_nonneg_eventually (M : Model Ω) (hM : PaperAssumptions M) :
    ∀ᶠ k in atTop, ∀ ω, 0 ≤ M.V2 k ω := by
  obtain ⟨hκ, _, _, _⟩ := model_spectral_hypotheses M hM
  have hα : 0 ≤ M.alpha := by
    rw [hM.alpha_eq]
    exact inv_nonneg.mpr (sub_pos.mpr hM.c2_lt_one).le
  filter_upwards [DimensionLimits.eventually_rn_pos M hM, hM.n_pos] with k hrn hn
  intro ω
  have he1 : 0 ≤ M.e1InvScaledB k ω := by
    rw [Model.e1InvScaledB_eq_of_n_pos M k ω hn]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    simpa [Model.e1InvB] using GaussianAlgebra.e1InvMat_nonneg (M.Bb k ω)
  have hKSK := Model.Kres_KSK_properties M k ω hrn hκ
  have htrace : 0 ≤ matTrace (M.KSK k ω) :=
    matTrace_nonneg_of_quad_bound (M.KSK k ω) hKSK.2.2.1
  have hquad : 0 ≤ dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) :=
    hKSK.2.2.1 (M.P.βA k)
  have hb2 : 0 ≤ M.biasLim ^ 2 := sq_nonneg _
  have hnin : 0 ≤ (M.P.n k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  dsimp [Model.V2]
  have hterm1 : 0 ≤ (M.P.n k : ℝ)⁻¹ * M.alpha * M.biasLim ^ 2 *
      M.e1InvScaledB k ω * matTrace (M.KSK k ω) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnin hα) hb2) he1) htrace
  have hterm2 : 0 ≤ M.alpha * M.biasLim ^ 2 *
      dot (M.P.βA k) (mv (M.KSK k ω) (M.P.βA k)) :=
    mul_nonneg (mul_nonneg hα hb2) hquad
  exact add_nonneg hterm1 hterm2

lemma model_W4_nonneg (M : Model Ω) (hM : PaperAssumptions M) :
    0 ≤ M.W4 := by
  have hW2 : ∀ᶠ k in atTop, ∀ ω, 0 ≤ M.W2 k ω := by
    refine Filter.Eventually.of_forall ?_
    intro k ω
    simpa [Model.W2, Model.e1InvB, W2Data] using
      GaussianAlgebra.W2Data_nonneg M.P k (M.B k ω) (M.E k ω)
  exact nonneg_of_tendstoProb_eventually M hW2 (model_W2_tendstoProb_W4 M hM)

lemma model_V4_nonneg (M : Model Ω) (hM : PaperAssumptions M) :
    0 ≤ M.V4 := by
  exact nonneg_of_tendstoProb_eventually M (model_V2_nonneg_eventually M hM)
    (model_V2_tendstoProb_V4 M hM)

lemma model_V1_tendstoProb_V4 (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoProb M.μ M.V1 M.V4 := by
  have h12 : LittleOp M.μ (fun k ω => M.V1 k ω - M.V2 k ω) :=
    LemmaB1.model_V1_sub_V2_littleOp M hM
  have h24 : LittleOp M.μ (fun k ω => M.V2 k ω - M.V4) :=
    model_V2_tendstoProb_V4 M hM
  have hsum := ProbabilityLemmas.LittleOp.add M.μ h12 h24
  exact ProbabilityLemmas.LittleOp.congr M.μ hsum (by
    filter_upwards with k
    filter_upwards with ω
    ring)

lemma measurable_Model_W2 (M : Model Ω) (k : ℕ) : Measurable (M.W2 k) := by
  simpa [Model.W2] using DataMeasurable.measurable_W2Data M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)

lemma model_W2_nonneg (M : Model Ω) (k : ℕ) (ω : Ω) :
    0 ≤ M.W2 k ω := by
  simpa [Model.W2, Model.e1InvB, W2Data] using
    GaussianAlgebra.W2Data_nonneg M.P k (M.B k ω) (M.E k ω)

lemma model_V1_nonneg (M : Model Ω) (k : ℕ) (ω : Ω) :
    0 ≤ M.V1 k ω := by
  simpa [Model.V1, V1Data, delta1Coeff, Model.Ba, Model.Ea, Model.B, Model.E] using
    GaussianAlgebra.V1Data_nonneg M.P k (M.B k ω) (M.E k ω)

lemma model_Delta2_add_Delta3_tendstoGaussian
    (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoGaussian M.μ
      (fun k ω => M.Delta2 k ω + M.Delta3 k ω)
      (M.W4 + M.Vlim) := by
  let α : ℕ → Type := fun k =>
    Mat (M.P.n k) (M.P.d k + 1) ×
      Mat (M.P.n k) (M.P.p k) ×
      Mat (M.P.n k) (M.P.d k + 1)
  let Z : ∀ k, Ω → α k := fun k ω =>
    (M.Ba k ω, M.Ea k ω, M.Bb k ω)
  let h : ∀ k, α k → ℝ := fun k z =>
    delta3 M.P k (z.1, z.2.2) (z.2.1, z.2.1)
  have hZ : ∀ k, Measurable (Z k) := by
    intro k
    exact (LemmaB1.measurable_Model_Ba M k).prodMk
      ((LemmaB1.measurable_Model_Ea M k).prodMk
        (LemmaB1.measurable_Model_Bb M k))
  have hh : ∀ k, Measurable (h k) := by
    intro k
    have hB : Measurable (fun z : α k => (z.1, z.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hE : Measurable (fun z : α k => (z.2.1, z.2.1)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)
    exact DataMeasurable.measurable_delta3 M.P k hB hE
  have hY : ∀ k, M.Delta3 k = h k ∘ Z k := by
    intro k
    funext ω
    dsimp [h, Z, Model.Delta3]
    have hBpair : (M.Ba k ω, M.Bb k ω) = M.B k ω := by
      ext <;> simp [Model.Ba, Model.Bb, foldB]
    rw [← hBpair]
    have hE : delta3 M.P k (M.B k ω) (M.Ea k ω, M.Ea k ω) =
        delta3 M.P k (M.B k ω) (M.E k ω) := by
      simp [delta3, thetaBase, Model.Ea, foldE]
    exact hE.symm
  have hcond := ConditionalGaussian.delta2_condGaussian M hM
  have hf := model_W2_tendstoProb_W4 M hM
  have hYdist := LemmaB5.model_Delta3_tendstoGaussian M hM
  have hW2meas : ∀ k, Measurable (M.W2 k) := fun k => measurable_Model_W2 M k
  have hW2nonneg : ∀ k ω, 0 ≤ M.W2 k ω := fun k ω => model_W2_nonneg M k ω
  exact ProbabilityLemmas.lemma_D6 (μ := M.μ)
    (α := α) (Z := Z) (h := h)
    (X := M.Delta2) (Y := M.Delta3) (f := M.W2)
    (σ1sq := M.W4) (σ2sq := M.Vlim)
    (model_W4_nonneg M hM) (model_Vlim_nonneg M hM)
    hZ hh hY hW2meas hW2nonneg hcond hf hYdist

lemma model_Delta1_add_Delta23_tendstoGaussian
    (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoGaussian M.μ
      (fun k ω => M.Delta1 k ω + (M.Delta2 k ω + M.Delta3 k ω))
      (M.V4 + (M.W4 + M.Vlim)) := by
  let α : ℕ → Type := fun k =>
    BData (M.P.n k) (M.P.d k) × EData (M.P.n k) (M.P.p k)
  let Z : ∀ k, Ω → α k := fun k ω => (M.B k ω, M.E k ω)
  let h : ∀ k, α k → ℝ := fun k z =>
    delta2 M.P k z.1 z.2 + delta3 M.P k z.1 z.2
  have hZ : ∀ k, Measurable (Z k) := by
    intro k
    exact (LemmaB1.measurable_Model_B M k).prodMk
      (LemmaB1.measurable_Model_E M k)
  have hh : ∀ k, Measurable (h k) := by
    intro k
    have hd2 : Measurable (fun z : α k => delta2 M.P k z.1 z.2) :=
      DataMeasurable.measurable_delta2 M.P k measurable_fst measurable_snd
    have hd3 : Measurable (fun z : α k => delta3 M.P k z.1 z.2) :=
      DataMeasurable.measurable_delta3 M.P k measurable_fst measurable_snd
    exact hd2.add hd3
  have hY : ∀ k, (fun ω => M.Delta2 k ω + M.Delta3 k ω) = h k ∘ Z k := by
    intro k
    funext ω
    simp [h, Z, Model.Delta2, Model.Delta3, Model.B, Model.E]
  have hcond := ConditionalGaussian.delta1_condGaussian M hM
  have hf := model_V1_tendstoProb_V4 M hM
  have hYdist := model_Delta2_add_Delta3_tendstoGaussian M hM
  have hV1meas : ∀ k, Measurable (M.V1 k) := fun k => LemmaB1.measurable_Model_V1 M k
  have hV1nonneg : ∀ k ω, 0 ≤ M.V1 k ω := fun k ω => model_V1_nonneg M k ω
  exact ProbabilityLemmas.lemma_D6 (μ := M.μ)
    (α := α) (Z := Z) (h := h)
    (X := M.Delta1) (Y := fun k ω => M.Delta2 k ω + M.Delta3 k ω)
    (f := M.V1) (σ1sq := M.V4) (σ2sq := M.W4 + M.Vlim)
    (model_V4_nonneg M hM) (add_nonneg (model_W4_nonneg M hM) (model_Vlim_nonneg M hM))
    hZ hh hY hV1meas hV1nonneg hcond hf hYdist

lemma measurable_Model_D (M : Model Ω) (k : ℕ) : Measurable (M.D k) := by
  change Measurable (fun ω => (M.data k ω).2.2)
  exact (measurable_snd.comp measurable_snd).comp (M.data_meas k)

lemma measurable_Model_Delta1 (M : Model Ω) (k : ℕ) : Measurable (M.Delta1 k) := by
  simpa [Model.Delta1] using DataMeasurable.measurable_delta1 M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)
    (measurable_Model_D M k)

lemma measurable_Model_Delta2 (M : Model Ω) (k : ℕ) : Measurable (M.Delta2 k) := by
  simpa [Model.Delta2] using DataMeasurable.measurable_delta2 M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)

lemma measurable_Model_Delta3 (M : Model Ω) (k : ℕ) : Measurable (M.Delta3 k) := by
  simpa [Model.Delta3] using DataMeasurable.measurable_delta3 M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)

lemma thetaTilde_eq_ite (P : Params) (k : ℕ)
    (B : BData (P.n k) (P.d k)) (E : EData (P.n k) (P.p k))
    (D : DData (P.n k)) :
    thetaTilde P k B E D =
      if rankFull (foldB 0 B) then thetaBase P k B E + thetaNoise P k B E D else 0 := by
  dsimp [thetaTilde, thetaBase, thetaNoise]

lemma measurable_Model_thetaTilde (M : Model Ω) (k : ℕ) :
    Measurable (fun ω => thetaTilde M.P k (M.B k ω) (M.E k ω) (M.D k ω)) := by
  let good : Ω → Vec (M.P.p k) := fun ω =>
    thetaBase M.P k (M.B k ω) (M.E k ω) +
      thetaNoise M.P k (M.B k ω) (M.E k ω) (M.D k ω)
  have hbase := DataMeasurable.measurable_thetaBase M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)
  have hnoise := DataMeasurable.measurable_thetaNoise M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)
    (measurable_Model_D M k)
  have hgood : Measurable good := hbase.add hnoise
  have hset : MeasurableSet {ω : Ω | rankFull (foldB 0 (M.B k ω))} := by
    simpa [Model.rankA, Model.Ba] using rankA_measurable M k
  have hite : Measurable (fun ω => if rankFull (foldB 0 (M.B k ω)) then good ω else 0) :=
    Measurable.ite hset hgood measurable_const
  have hfun : (fun ω => thetaTilde M.P k (M.B k ω) (M.E k ω) (M.D k ω)) =
      fun ω => if rankFull (foldB 0 (M.B k ω)) then good ω else 0 := by
    funext ω
    rw [thetaTilde_eq_ite]
  rw [hfun]
  exact hite

lemma measurable_Model_gammaHat (M : Model Ω) (k : ℕ) :
    Measurable (fun ω => gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω)) := by
  have hbeta := DataMeasurable.measurable_betaHatA M.P k
    (LemmaB1.measurable_Model_B M k) (LemmaB1.measurable_Model_E M k)
  have htheta : Measurable (fun ω =>
      thetaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω)) := by
    dsimp [thetaHat]
    exact MeasurableAux.measurable_vec_smul measurable_const
      (measurable_Model_thetaTilde M k)
  exact MeasurableAux.measurable_dot hbeta htheta

lemma variance_eq_sigmaSqM (M : Model Ω) (hM : PaperAssumptions M) :
    M.V4 + (M.W4 + M.Vlim) = sigmaSqM M := by
  have hbias_sq : M.biasLim ^ 2 =
      (1 - M.P.κ1 * f1 M.P.κ1 M.c1lim) ^ (-2 : ℤ) := by
    dsimp [Model.biasLim, Model.f1lim]
    rw [zpow_neg, zpow_ofNat]
    simp [inv_pow]
  have halpha : M.alpha = (1 - M.c2lim)⁻¹ := hM.alpha_eq
  dsimp [Model.V4, Model.W4, Model.Vlim, sigmaSqM, sigmaSq,
    phi1, phi2, phi3, phi4, Model.f1lim, Model.f2lim]
  rw [halpha, ← hbias_sq]
  ring

lemma tendstoGaussian_of_eq_on_complement
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {v : ℝ}
    (hXmeas : ∀ k, Measurable (X k)) (hYmeas : ∀ k, Measurable (Y k))
    (hXdist : TendstoGaussian μ X v)
    (hbad : Tendsto (fun k => μ.real {ω : Ω | X k ω ≠ Y k ω}) atTop (𝓝 0)) :
    TendstoGaussian μ Y v := by
  intro t
  let φ : ℝ → ℂ := fun y => Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))
  have hφ : Continuous φ := by fun_prop
  let FX : ℕ → Ω → ℂ := fun k ω => φ (X k ω)
  let FY : ℕ → Ω → ℂ := fun k ω => φ (Y k ω)
  let D : ℕ → Ω → ℂ := fun k ω => FY k ω - FX k ω
  have hFXmeas : ∀ k, Measurable (FX k) := fun k => hφ.measurable.comp (hXmeas k)
  have hFYmeas : ∀ k, Measurable (FY k) := fun k => hφ.measurable.comp (hYmeas k)
  have hnormφ : ∀ y : ℝ, ‖φ y‖ = 1 := fun y =>
    ProbabilityLemmas.norm_characteristic_factor t y
  have hFXint : ∀ k, Integrable (FX k) μ := by
    intro k
    exact Integrable.of_bound (hFXmeas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ω => by
        rw [show ‖FX k ω‖ = 1 by exact hnormφ (X k ω)]))
  have hFYint : ∀ k, Integrable (FY k) μ := by
    intro k
    exact Integrable.of_bound (hFYmeas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ω => by
        rw [show ‖FY k ω‖ = 1 by exact hnormφ (Y k ω)]))
  have hDint : ∀ k, Integrable (D k) μ := by
    intro k
    refine Integrable.of_bound ((hFYmeas k).sub (hFXmeas k)).aestronglyMeasurable 2 ?_
    filter_upwards with ω
    have h1 := hnormφ (Y k ω)
    have h2 := hnormφ (X k ω)
    calc
      ‖FY k ω - FX k ω‖ ≤ ‖FY k ω‖ + ‖FX k ω‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  have hDnorm_le : ∀ k, ‖∫ ω, D k ω ∂μ‖ ≤
      2 * μ.real {ω : Ω | X k ω ≠ Y k ω} := by
    intro k
    have hset : MeasurableSet {ω : Ω | X k ω ≠ Y k ω} :=
      (measurableSet_eq_fun (hXmeas k) (hYmeas k)).compl
    have hindmeas : Measurable (fun ω : Ω =>
        if X k ω ≠ Y k ω then (2 : ℝ) else 0) :=
      Measurable.ite hset measurable_const measurable_const
    have hindint : Integrable (fun ω : Ω =>
        if X k ω ≠ Y k ω then (2 : ℝ) else 0) μ :=
      Integrable.of_bound hindmeas.aestronglyMeasurable 2
        (Filter.Eventually.of_forall (fun ω => by
          by_cases h : X k ω ≠ Y k ω <;> simp [h]))
    calc
      ‖∫ ω, D k ω ∂μ‖ ≤ ∫ ω, ‖D k ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (if X k ω ≠ Y k ω then (2 : ℝ) else 0) ∂μ := by
        refine integral_mono_ae (hDint k).norm hindint
          (Filter.Eventually.of_forall ?_)
        intro ω
        by_cases h : X k ω ≠ Y k ω
        · have h1 := hnormφ (Y k ω)
          have h2 := hnormφ (X k ω)
          have hbound : ‖D k ω‖ ≤ 2 := by
            dsimp [D, FX, FY]
            calc
              ‖φ (Y k ω) - φ (X k ω)‖ ≤ ‖φ (Y k ω)‖ + ‖φ (X k ω)‖ := norm_sub_le _ _
              _ = 2 := by rw [h1, h2]; norm_num
          simpa [h] using hbound
        · have hxy : X k ω = Y k ω := not_not.mp h
          simp [D, FX, FY, hxy]
      _ = 2 * μ.real {ω : Ω | X k ω ≠ Y k ω} := by
        have hfun : (fun ω : Ω => if X k ω ≠ Y k ω then (2 : ℝ) else 0) =
            ({ω : Ω | X k ω ≠ Y k ω}).indicator (fun _ => (2 : ℝ)) := by
          funext ω
          by_cases h : X k ω ≠ Y k ω <;> simp [h]
        rw [hfun, MeasureTheory.integral_indicator hset, MeasureTheory.setIntegral_const]
        simp [Measure.real, smul_eq_mul, mul_comm]
  have hnorm0 : Tendsto (fun k => ‖∫ ω, D k ω ∂μ‖) atTop (𝓝 0) := by
    have h2bad : Tendsto (fun k =>
        2 * μ.real {ω : Ω | X k ω ≠ Y k ω}) atTop (𝓝 0) := by
      simpa using hbad.const_mul 2
    exact squeeze_zero' (Eventually.of_forall (fun k => norm_nonneg _))
      (Eventually.of_forall hDnorm_le) h2bad
  have hD0 : Tendsto (fun k => ∫ ω, D k ω ∂μ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hXint : Tendsto (fun k => ∫ ω, FX k ω ∂μ) atTop
      (𝓝 (Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2))) := hXdist t
  have hsum := hXint.add hD0
  have hfun : (fun k => ∫ ω, FY k ω ∂μ) =
      fun k => (∫ ω, FX k ω ∂μ) + (∫ ω, D k ω ∂μ) := by
    funext k
    have hint := integral_add (hFXint k) (hDint k)
    calc
      (∫ ω, FY k ω ∂μ) = ∫ ω, (FX k ω + D k ω) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall ?_)
        intro ω
        dsimp [D]
        ring_nf
      _ = (∫ ω, FX k ω ∂μ) + (∫ ω, D k ω ∂μ) := hint
  rw [← hfun] at hsum
  simpa [FX, FY] using hsum

lemma model_foldGamma_tendstoGaussian (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoGaussian M.μ
      (fun k ω => Real.sqrt (M.P.n k : ℝ) *
        (gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω) - gamma M.P k))
      (sigmaSqM M) := by
  let S : ℕ → Ω → ℝ := fun k ω =>
    M.Delta1 k ω + (M.Delta2 k ω + M.Delta3 k ω)
  let Est : ℕ → Ω → ℝ := fun k ω => Real.sqrt (M.P.n k : ℝ) *
    (gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω) - gamma M.P k)
  have hS0 := model_Delta1_add_Delta23_tendstoGaussian M hM
  have hvar := variance_eq_sigmaSqM M hM
  have hS : TendstoGaussian M.μ S (sigmaSqM M) := by
    simpa [S, hvar] using hS0
  have hSmeas : ∀ k, Measurable (S k) := by
    intro k
    exact (measurable_Model_Delta1 M k).add
      ((measurable_Model_Delta2 M k).add (measurable_Model_Delta3 M k))
  have hEstmeas : ∀ k, Measurable (Est k) := by
    intro k
    exact measurable_const.mul
      ((measurable_Model_gammaHat M k).sub measurable_const)
  let BadRank : ℕ → Set Ω := fun k =>
    {ω : Ω | ¬ M.rankA k ω ∨ ¬ M.rankB k ω}
  have hBadRank : Tendsto (fun k => M.μ.real (BadRank k)) atTop (𝓝 0) := by
    have hA := rankA_fail_tendsto M hM
    have hB := LemmaB1.rankB_fail_tendsto M hM
    have hsum := hA.add hB
    have hle : ∀ᶠ k in atTop, M.μ.real (BadRank k) ≤
        M.μ.real {ω : Ω | ¬ M.rankA k ω} + M.μ.real {ω : Ω | ¬ M.rankB k ω} := by
      filter_upwards with k
      have hsub : BadRank k ⊆
          {ω : Ω | ¬ M.rankA k ω} ∪ {ω : Ω | ¬ M.rankB k ω} := by
        intro ω hω
        exact hω
      exact (measureReal_mono hsub (measure_ne_top M.μ _)).trans
        (measureReal_union_le _ _)
    exact squeeze_zero' (Eventually.of_forall (fun k => measureReal_nonneg)) hle
      (by simpa using hsum)
  have hneq_sub : ∀ k, {ω : Ω | S k ω ≠ Est k ω} ⊆ BadRank k := by
    intro k ω hne
    by_contra hgood
    have hgood' : M.rankA k ω ∧ M.rankB k ω := by
      simpa [BadRank] using hgood
    have hdecomp := Decomposition.decomposition_B1 M.P k
      (M.B k ω) (M.E k ω) (M.D k ω) hgood'.1 hgood'.2
    have hEq : S k ω = Est k ω := by
      dsimp [S, Est, Model.Delta1, Model.Delta2, Model.Delta3]
      rw [hdecomp, ← add_assoc]
    exact hne hEq
  have hbad : Tendsto (fun k =>
      M.μ.real {ω : Ω | S k ω ≠ Est k ω}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun k => measureReal_nonneg))
      (Eventually.of_forall (fun k => measureReal_mono (hneq_sub k) (measure_ne_top M.μ _)))
      hBadRank
  have hmain := tendstoGaussian_of_eq_on_complement M.μ hSmeas hEstmeas hS hbad
  simpa [Est] using hmain

lemma TendstoGaussian.const_mul
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v c : ℝ}
    (hX : TendstoGaussian μ X v) :
    TendstoGaussian μ (fun k ω => c * X k ω) (c ^ 2 * v) := by
  intro t
  have h := hX (t * c)
  have h' : Tendsto
      (fun k => ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
        (((c * X k ω : ℝ)) : ℂ)) ∂μ)
      atTop
      (𝓝 (Complex.exp (-(v : ℂ) * (((t * c : ℝ)) : ℂ) ^ 2 / 2))) := by
    refine h.congr' (Filter.Eventually.of_forall ?_)
    intro k
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro ω
    push_cast
    ring
  have hlim : Complex.exp (-(v : ℂ) * (((t * c : ℝ)) : ℂ) ^ 2 / 2) =
      Complex.exp (-(((c ^ 2 * v : ℝ)) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    congr 1
    push_cast
    ring
  rw [hlim] at h'
  exact h'

end MainTheorem

end SpectralAsymptotics

theorem theorem_3_1 {Ω : Type} [MeasurableSpace Ω]
    (M : Model Ω) (hM : PaperAssumptions M) :
    TendstoGaussian M.μ
      (fun k ω => Real.sqrt (((2 * M.P.n k : ℕ) : ℝ)) *
        (gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω) - gamma M.P k))
      (2 * sigmaSqM M) := by
  have hfold := SpectralAsymptotics.MainTheorem.model_foldGamma_tendstoGaussian M hM
  have hscaled := SpectralAsymptotics.MainTheorem.TendstoGaussian.const_mul
    M.μ (c := Real.sqrt 2) hfold
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfun : (fun k ω => Real.sqrt (((2 * M.P.n k : ℕ) : ℝ)) *
        (gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω) - gamma M.P k)) =
      fun k ω => Real.sqrt 2 * (Real.sqrt (M.P.n k : ℝ) *
        (gammaHat M.P k (M.B k ω) (M.E k ω) (M.D k ω) - gamma M.P k)) := by
    funext k ω
    have hcast : (((2 * M.P.n k : ℕ) : ℝ)) =
        (2 : ℝ) * (M.P.n k : ℝ) := by
      push_cast
      ring
    have hsqrt : Real.sqrt (((2 * M.P.n k : ℕ) : ℝ)) =
        Real.sqrt 2 * Real.sqrt (M.P.n k : ℝ) := by
      rw [hcast, Real.sqrt_mul (by norm_num)]
    rw [hsqrt]
    ring
  rw [hfun]
  simpa [hsqrt2] using hscaled

end HDLinearMediation
