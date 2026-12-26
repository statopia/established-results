import Mathlib

open scoped BigOperators NNReal Matrix
open WithLp

namespace LipschitzApproximation

abbrev Vec (n : ℕ) := Fin n → ℝ

def relu (t : ℝ) : ℝ := max t 0

@[simp] theorem relu_zero : relu 0 = 0 := by simp [relu]

theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht

theorem relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  rcases le_total 0 t with ht | ht
  · simp [relu, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
  · simp [relu, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]

theorem relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with ht | ht
  · simp [relu, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]
  · simp [relu, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), abs_of_nonpos ht]

structure Affine (p q : ℕ) where
  weight : Matrix (Fin q) (Fin p) ℝ
  bias : Vec q

namespace Affine

def eval {p q : ℕ} (A : Affine p q) (x : Vec p) : Vec q :=
  A.weight *ᵥ x + A.bias

def comp {p q r : ℕ} (B : Affine q r) (A : Affine p q) : Affine p r :=
  ⟨B.weight * A.weight, B.eval A.bias⟩

@[simp] theorem eval_comp {p q r : ℕ} (B : Affine q r) (A : Affine p q) (x : Vec p) :
    (B.comp A).eval x = B.eval (A.eval x) := by
  simp [eval, comp, Matrix.mulVec_mulVec, Matrix.mulVec_add, add_assoc]

def admissible {p q : ℕ} (A : Affine p q) (I : Finset (Fin q)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    ¬ ((∀ k, A.weight i k = -A.weight j k) ∧ A.bias i = -A.bias j)

noncomputable def selections {p q : ℕ} (A : Affine p q) : Finset (Finset (Fin q)) :=
  open Classical in Finset.univ.filter A.admissible

@[simp] theorem mem_selections {p q : ℕ} {A : Affine p q} {I : Finset (Fin q)} :
    I ∈ A.selections ↔ A.admissible I := by
  classical
  simp [selections]

theorem admissible_comp {p q r : ℕ} {B : Affine q r} {A : Affine p q}
    {I : Finset (Fin r)} (h : (B.comp A).admissible I) : B.admissible I := by
  intro i hi j hj hij hOpp
  apply h i hi j hj hij
  constructor
  · intro k
    change (B.weight * A.weight) i k = -(B.weight * A.weight) j k
    simp [Matrix.mul_apply, hOpp.1, neg_mul, Finset.sum_neg_distrib]
  · change B.eval A.bias i = -B.eval A.bias j
    simp [eval, Matrix.mulVec, dotProduct, hOpp.1, hOpp.2, neg_mul, Finset.sum_neg_distrib, add_comm]

end Affine

noncomputable def matrixCLM {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (Matrix.toEuclideanLin W).toContinuousLinearMap

theorem matrixCLM_apply {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ) (x : Vec p) :
    matrixCLM W (toLp 2 x) = toLp 2 (W *ᵥ x) := rfl

noncomputable def spectral {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ) : ℝ≥0 :=
  ‖matrixCLM W‖₊

def masked {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (I : Finset (Fin q)) (J : Finset (Fin p)) : Matrix (Fin q) (Fin p) ℝ :=
  fun i j => if i ∈ I ∧ j ∈ J then W i j else 0

def maskVec {n : ℕ} (I : Finset (Fin n)) (x : Vec n) : Vec n :=
  fun i => if i ∈ I then x i else 0

theorem maskVec_norm_le {n : ℕ} (I : Finset (Fin n)) (x : Vec n) :
    ‖(toLp 2 (maskVec I x) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖toLp 2 x‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ I <;> simp [maskVec, hi, sq_nonneg]

theorem masked_mulVec {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (I : Finset (Fin q)) (J : Finset (Fin p)) (x : Vec p) :
    masked W I J *ᵥ x = maskVec I (W *ᵥ maskVec J x) := by
  ext i
  by_cases hi : i ∈ I
  · simp only [Matrix.mulVec, dotProduct, maskVec, hi, if_true]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ J <;> simp [masked, hi, hj]
  · simp [Matrix.mulVec, dotProduct, maskVec, masked, hi]

theorem spectral_masked_le {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (I : Finset (Fin q)) (J : Finset (Fin p)) :
    spectral (masked W I J) ≤ spectral W := by
  change ‖matrixCLM (masked W I J)‖ ≤ ‖matrixCLM W‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  rw [matrixCLM_apply, masked_mulVec]
  calc
    _ ≤ ‖toLp 2 (W *ᵥ maskVec J x)‖ := maskVec_norm_le _ _
    _ = ‖matrixCLM W (toLp 2 (maskVec J x))‖ := by rw [matrixCLM_apply]
    _ ≤ ‖matrixCLM W‖ * ‖toLp 2 (maskVec J x)‖ := (matrixCLM W).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (maskVec_norm_le _ _) (norm_nonneg _)

noncomputable def splitFactor {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (outputs : Finset (Finset (Fin q))) (inputs : Finset (Finset (Fin p))) : ℝ≥0 :=
  (outputs ×ˢ inputs).sup fun IJ => spectral (masked W IJ.1 IJ.2)

def fullSelection (n : ℕ) : Finset (Finset (Fin n)) := {Finset.univ}

theorem spectral_masked_le_splitFactor {p q : ℕ} {W : Matrix (Fin q) (Fin p) ℝ}
    {outputs : Finset (Finset (Fin q))} {inputs : Finset (Finset (Fin p))}
    {I : Finset (Fin q)} {J : Finset (Fin p)} (hI : I ∈ outputs) (hJ : J ∈ inputs) :
    spectral (masked W I J) ≤ splitFactor W outputs inputs := by
  unfold splitFactor
  apply Finset.le_sup
    (f := fun IJ : Finset (Fin q) × Finset (Fin p) => spectral (masked W IJ.1 IJ.2))
    (b := (I, J))
  exact Finset.mem_product.mpr ⟨hI, hJ⟩

theorem splitFactor_le_spectral {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (outputs : Finset (Finset (Fin q))) (inputs : Finset (Finset (Fin p))) :
    splitFactor W outputs inputs ≤ spectral W := by
  apply Finset.sup_le
  intro IJ _
  exact spectral_masked_le W IJ.1 IJ.2

theorem splitFactor_mono {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    {outputs outputs' : Finset (Finset (Fin q))}
    {inputs inputs' : Finset (Finset (Fin p))}
    (hO : outputs ⊆ outputs') (hI : inputs ⊆ inputs') :
    splitFactor W outputs inputs ≤ splitFactor W outputs' inputs' := by
  apply Finset.sup_le
  intro IJ hIJ
  obtain ⟨hI', hJ'⟩ := Finset.mem_product.mp hIJ
  exact spectral_masked_le_splitFactor (hO hI') (hI hJ')

@[simp] theorem masked_univ {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ) :
    masked W Finset.univ Finset.univ = W := by
  ext i j
  simp [masked]

theorem masked_mul {p q r : ℕ} (B : Matrix (Fin r) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin p) ℝ) (I : Finset (Fin r)) (J : Finset (Fin p)) :
    masked (B * A) I J = masked B I Finset.univ * masked A Finset.univ J := by
  ext i j
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;>
    simp [masked, Matrix.mul_apply, hi, hj]

theorem spectral_mul_le {p q r : ℕ} (B : Matrix (Fin r) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin p) ℝ) :
    spectral (B * A) ≤ spectral B * spectral A := by
  have h : matrixCLM (B * A) = (matrixCLM B).comp (matrixCLM A) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := toLp_surjective 2 v
    simp [matrixCLM_apply, Matrix.mulVec_mulVec]
  change ‖matrixCLM (B * A)‖ ≤ ‖matrixCLM B‖ * ‖matrixCLM A‖
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem splitFactor_mul_le {p q r : ℕ} (B : Matrix (Fin r) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin p) ℝ)
    {outputs outputs' : Finset (Finset (Fin r))}
    (hO : outputs ⊆ outputs') (inputs : Finset (Finset (Fin p))) :
    splitFactor (B * A) outputs inputs ≤
      splitFactor B outputs' (fullSelection q) * splitFactor A (fullSelection q) inputs := by
  apply Finset.sup_le
  intro IJ hIJ
  obtain ⟨hI, hJ⟩ := Finset.mem_product.mp hIJ
  rw [masked_mul]
  exact (spectral_mul_le _ _).trans
    (mul_le_mul' (spectral_masked_le_splitFactor (hO hI) (by simp [fullSelection]))
      (spectral_masked_le_splitFactor (by simp [fullSelection]) hJ))

theorem Affine.selections_comp_subset {p q r : ℕ} (B : Affine q r) (A : Affine p q) :
    (B.comp A).selections ⊆ B.selections := by
  intro I hI
  exact mem_selections.mpr (admissible_comp (mem_selections.mp hI))

theorem splitFactor_le_full_output {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (outputs : Finset (Finset (Fin q))) (inputs : Finset (Finset (Fin p))) :
    splitFactor W outputs inputs ≤ splitFactor W (fullSelection q) inputs := by
  apply Finset.sup_le
  intro IJ hIJ
  have hJ := (Finset.mem_product.mp hIJ).2
  have he : masked W IJ.1 IJ.2 = masked (masked W Finset.univ IJ.2) IJ.1 Finset.univ := by
    ext i j
    by_cases hi : i ∈ IJ.1 <;> by_cases hj : j ∈ IJ.2 <;> simp [masked, hi, hj]
  rw [he]
  exact (spectral_masked_le _ _ _).trans
    (spectral_masked_le_splitFactor (by simp [fullSelection]) hJ)

@[simp] theorem spectral_one_le (n : ℕ) : spectral (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  change ‖matrixCLM (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  simp [matrixCLM_apply]

@[simp] theorem spectral_zero (p q : ℕ) : spectral (0 : Matrix (Fin q) (Fin p) ℝ) = 0 := by
  have he : matrixCLM (0 : Matrix (Fin q) (Fin p) ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := toLp_surjective 2 v
    simp [matrixCLM_apply]
  simp [spectral, he]

theorem spectral_le_of_sq {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Vec p, (∑ k, (W *ᵥ x) k ^ 2) ≤ c ^ 2 * (∑ l, x l ^ 2)) :
    (spectral W : ℝ) ≤ c := by
  change ‖matrixCLM W‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  rw [matrixCLM_apply]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow]
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h x

theorem splitFactor_le_of_sq {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (I : Finset (Finset (Fin q))) (J : Finset (Finset (Fin p))) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ I, ∀ j ∈ J, ∀ x : Vec p,
      (∑ k, (masked W i j *ᵥ x) k ^ 2) ≤ c ^ 2 * (∑ l, x l ^ 2)) :
    (splitFactor W I J : ℝ) ≤ c := by
  let bound : ℝ≥0 := ⟨c, hc⟩
  change splitFactor W I J ≤ bound
  apply Finset.sup_le
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  change ‖matrixCLM (masked W ij.1 ij.2)‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  rw [matrixCLM_apply]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow]
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h _ hi _ hj x

inductive Network : ℕ → ℕ → Type
  | output {p q} (A : Affine p q) : Network p q
  | hidden {p q r} (A : Affine p r) (tail : Network r q) : Network p q

namespace Network

def eval {p q : ℕ} : Network p q → Vec p → Vec q
  | .output A, x => A.eval x
  | .hidden A tail, x => tail.eval (fun i => relu (A.eval x i))

def depth {p q : ℕ} : Network p q → ℕ
  | .output _ => 0
  | .hidden _ tail => tail.depth + 1

def width {p q : ℕ} : Network p q → ℕ
  | .output _ => max p q
  | .hidden _ tail => max p tail.width

noncomputable def splitProductFrom {p q : ℕ} (N : Network p q)
    (inputs : Finset (Finset (Fin p))) : ℝ≥0 :=
  match N with
  | .output A => splitFactor A.weight (fullSelection q) inputs
  | .hidden A tail => splitFactor A.weight A.selections inputs * tail.splitProductFrom A.selections

noncomputable def ssnp {p q : ℕ} (N : Network p q) : ℝ≥0 :=
  N.splitProductFrom (fullSelection p)

def scalar {p : ℕ} (N : Network p 1) (x : Vec p) : ℝ := N.eval x 0

def comp {p q r : ℕ} (B : Network q r) (A : Network p q) : Network p r :=
  match A with
  | .hidden C tail => .hidden C (B.comp tail)
  | .output C =>
    match B with
    | .output D => .output (D.comp C)
    | .hidden D tail => .hidden (D.comp C) tail

@[simp] theorem eval_comp {p q r : ℕ} (B : Network q r) (A : Network p q) (x : Vec p) :
    (B.comp A).eval x = B.eval (A.eval x) := by
  induction A with
  | output C => cases B <;> simp [comp, eval]
  | hidden C tail ih => simp [comp, eval, ih]

@[simp] theorem depth_comp {p q r : ℕ} (B : Network q r) (A : Network p q) :
    (B.comp A).depth = B.depth + A.depth := by
  induction A with
  | output => cases B <;> simp [comp, depth]
  | hidden C tail ih => simp [comp, depth, ih, Nat.add_assoc]

theorem width_comp_le {p q r : ℕ} (B : Network q r) (A : Network p q) :
    (B.comp A).width ≤ max B.width A.width := by
  induction A with
  | output => cases B <;> simp [comp, width] <;> omega
  | hidden C tail ih =>
    simp only [comp, width]
    apply max_le
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (ih B).trans (max_le_max_left _ (le_max_right _ _))

theorem splitProductFrom_mono {p q : ℕ} (A : Network p q)
    {inputs inputs' : Finset (Finset (Fin p))} (h : inputs ⊆ inputs') :
    A.splitProductFrom inputs ≤ A.splitProductFrom inputs' := by
  cases A with
  | output B => exact splitFactor_mono B.weight (fun _ hi => hi) h
  | hidden B tail =>
    exact mul_le_mul' (splitFactor_mono B.weight (fun _ hi => hi) h) le_rfl

theorem splitProductFrom_comp_le {p q r : ℕ} (B : Network q r) (A : Network p q)
    (inputs : Finset (Finset (Fin p))) :
    (B.comp A).splitProductFrom inputs ≤ B.ssnp * A.splitProductFrom inputs := by
  induction A with
  | output C =>
    cases B with
    | output D =>
      exact splitFactor_mul_le D.weight C.weight (fun _ hi => hi) inputs
    | hidden D tail =>
      simp only [comp, splitProductFrom, ssnp, Affine.comp]
      calc
        _ ≤ (splitFactor D.weight D.selections (fullSelection _) *
            splitFactor C.weight (fullSelection _) inputs) *
            tail.splitProductFrom D.selections :=
          mul_le_mul' (splitFactor_mul_le D.weight C.weight
            (D.selections_comp_subset C) inputs)
            (tail.splitProductFrom_mono (D.selections_comp_subset C))
        _ = _ := by ring
  | hidden C tail ih =>
    simp only [comp, splitProductFrom]
    calc
      _ ≤ splitFactor C.weight C.selections inputs *
          (B.ssnp * tail.splitProductFrom C.selections) := mul_le_mul' le_rfl (ih B C.selections)
      _ = _ := by ring

theorem ssnp_comp_le {p q r : ℕ} (B : Network q r) (A : Network p q) :
    (B.comp A).ssnp ≤ B.ssnp * A.ssnp :=
  splitProductFrom_comp_le B A (fullSelection p)

def identity (p : ℕ) : Network p p := .output ⟨1, 0⟩

def shift {p : ℕ} (b : Vec p) : Network p p := .output ⟨1, b⟩

def constant (p : ℕ) {q : ℕ} (b : Vec q) : Network p q := .output ⟨0, b⟩

@[simp] theorem eval_shift {p : ℕ} (b : Vec p) (x : Vec p) :
    (shift b).eval x = x + b := by simp [shift, eval, Affine.eval]

@[simp] theorem eval_constant {p q : ℕ} (b : Vec q) (x : Vec p) :
    (constant p b).eval x = b := by simp [constant, eval, Affine.eval]

@[simp] theorem ssnp_constant (p : ℕ) {q : ℕ} (b : Vec q) :
    (constant p b).ssnp = 0 := by
  apply le_antisymm _ (zero_le _)
  unfold constant ssnp splitProductFrom
  exact (splitFactor_le_spectral _ _ _).trans (by simp)

def appendLayer {p q : ℕ} (A : Network p q) (b : Vec q) : Network p q :=
  match A with
  | .output C => .hidden ⟨C.weight, C.bias + b⟩ (.output ⟨1, -b⟩)
  | .hidden C tail => .hidden C (tail.appendLayer b)

theorem eval_appendLayer {p q : ℕ} (A : Network p q) (x : Vec p) (b : Vec q)
    (h : ∀ i, 0 ≤ A.eval x i + b i) :
    (A.appendLayer b).eval x = A.eval x := by
  induction A with
  | output C =>
    ext i
    have hi := h i
    simp only [appendLayer, eval, Affine.eval, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply]
    rw [← add_assoc]
    change 0 ≤ (C.weight *ᵥ x) i + C.bias i + b i at hi
    rw [relu_of_nonneg hi]
    ring
  | hidden C tail ih =>
    exact ih (fun i => relu (C.eval x i)) b h

@[simp] theorem depth_appendLayer {p q : ℕ} (A : Network p q) (b : Vec q) :
    (A.appendLayer b).depth = A.depth + 1 := by
  induction A with
  | output C => rfl
  | hidden C tail ih => simp [appendLayer, depth, ih]

@[simp] theorem width_appendLayer {p q : ℕ} (A : Network p q) (b : Vec q) :
    (A.appendLayer b).width = A.width := by
  induction A with
  | output C => simp [appendLayer, width]
  | hidden C tail ih => simp [appendLayer, width, ih]

theorem splitProductFrom_appendLayer_le {p q : ℕ} (A : Network p q) (b : Vec q)
    (inputs : Finset (Finset (Fin p))) :
    (A.appendLayer b).splitProductFrom inputs ≤ A.splitProductFrom inputs := by
  induction A with
  | output C =>
    simp only [appendLayer, splitProductFrom]
    calc
      _ ≤ splitFactor C.weight (fullSelection _) inputs * 1 :=
        mul_le_mul' (splitFactor_le_full_output _ _ _)
          ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _))
      _ = _ := mul_one _
  | hidden C tail ih =>
    exact mul_le_mul' le_rfl (ih b C.selections)

def pad {p q : ℕ} (A : Network p q) (b : Vec q) : ℕ → Network p q
  | 0 => A
  | k + 1 => (A.pad b k).appendLayer b

theorem eval_pad {p q : ℕ} (A : Network p q) (x : Vec p) (b : Vec q) (k : ℕ)
    (h : ∀ i, 0 ≤ A.eval x i + b i) :
    (A.pad b k).eval x = A.eval x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pad, eval_appendLayer _ _ _ (by simpa only [ih] using h), ih]

@[simp] theorem depth_pad {p q : ℕ} (A : Network p q) (b : Vec q) (k : ℕ) :
    (A.pad b k).depth = A.depth + k := by
  induction k with
  | zero => simp [pad]
  | succ k ih => simp [pad, ih, Nat.add_assoc]

@[simp] theorem width_pad {p q : ℕ} (A : Network p q) (b : Vec q) (k : ℕ) :
    (A.pad b k).width = A.width := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pad, ih]

theorem ssnp_pad_le {p q : ℕ} (A : Network p q) (b : Vec q) (k : ℕ) :
    (A.pad b k).ssnp ≤ A.ssnp := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (splitProductFrom_appendLayer_le _ _ _).trans ih

theorem ssnp_output_le {p q : ℕ} (A : Affine p q) :
    (Network.output A).ssnp ≤ spectral A.weight :=
  splitFactor_le_spectral _ _ _

theorem ssnp_comp_le_real {p q r : ℕ} (B : Network q r) (A : Network p q) :
    ((B.comp A).ssnp : ℝ) ≤ (B.ssnp : ℝ) * (A.ssnp : ℝ) := by
  exact_mod_cast B.ssnp_comp_le A

end Network
end LipschitzApproximation
