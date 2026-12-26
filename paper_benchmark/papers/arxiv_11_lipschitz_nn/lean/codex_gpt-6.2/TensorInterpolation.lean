import Interpolation
import Network

open scoped BigOperators
open WithLp

namespace LipschitzApproximation

abbrev AxisFunctional := (ℝ → ℝ) →ₗ[ℝ] ℝ

noncomputable def axisInterpolation (K : ℕ) (x : ℝ) : AxisFunctional where
  toFun f := linearBlend K f x
  map_add' f g := by
    simp [linearBlend, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [linearBlend, smul_eq_mul, Finset.mul_sum, mul_assoc]

noncomputable def axisDetail (K : ℕ) (x : ℝ) : AxisFunctional :=
  axisInterpolation (2*K) x - axisInterpolation K x

theorem axisDetail_eval {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (f : ℝ → ℝ) :
    axisDetail K x f =
      ∑ i : Fin K, (f (((2*i.val+1 : ℕ) : ℝ) / (2*(K : ℝ))) -
          (f ((i.val : ℝ)/K) + f ((i.val+1 : ℕ) / (K : ℝ)))/2) *
        hat (2*(K : ℝ)*x - (2*i.val+1 : ℕ)) := by
  change linearBlend (2*K) f x - linearBlend K f x = _
  rw [linearBlend_refinement hK f hx]

theorem axisInterpolation_dyadic (J : ℕ) (x : ℝ) :
    axisInterpolation (2^J) x = axisInterpolation 1 x +
      ∑ j ∈ Finset.range J, axisDetail (2^j) x := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, axisDetail, pow_succ, mul_comm (2^j) 2]
    abel

noncomputable def axisBand (J : ℕ) (x : ℝ) (i : Fin (J+1)) : AxisFunctional :=
  Fin.cons (α := fun _ => AxisFunctional)
    (axisInterpolation 1 x) (fun j : Fin J => axisDetail (2^j.val) x) i

theorem axisBand_sum (J : ℕ) (x : ℝ) :
    ∑ i : Fin (J+1), axisBand J x i = axisInterpolation (2^J) x := by
  rw [axisInterpolation_dyadic, Fin.sum_univ_succ]
  simp only [axisBand, Fin.cons_zero, Fin.cons_succ]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => axisDetail (2^j) x) J

noncomputable def tensorApply : (d : ℕ) → (Fin d → AxisFunctional) → (Vec d → ℝ) → ℝ
  | 0, _, f => f (fun i => Fin.elim0 i)
  | d+1, A, f => A 0 (fun t => tensorApply d (Fin.tail A) (fun x => f (Fin.cons t x)))

theorem tensorApply_sum {d m : ℕ} (A : Fin d → Fin m → AxisFunctional) (f : Vec d → ℝ) :
    tensorApply d (fun i => ∑ k, A i k) f =
      ∑ σ : Fin d → Fin m, tensorApply d (fun i => A i (σ i)) f := by
  induction d with
  | zero => simp [tensorApply]
  | succ d ih =>
    let Q (σ : Fin (d+1) → Fin m) := tensorApply (d+1) (fun i => A i (σ i)) f
    have he :
        (∑ σ, Q σ) = ∑ a : Fin m, ∑ b : Fin d → Fin m, Q (Fin.cons a b) := by
      rw [← Fintype.sum_prod_type (fun p : Fin m × (Fin d → Fin m) => Q (Fin.cons p.1 p.2))]
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d+1) => Fin m) _ Q
        (fun _ => rfl)).symm
    change _ = ∑ σ, Q σ
    rw [he]
    simp only [tensorApply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    have hinner :
        (fun t => tensorApply d (fun i => ∑ k, A i.succ k) (fun x => f (Fin.cons t x))) =
          ∑ b : Fin d → Fin m, (fun t =>
            tensorApply d (fun i => A i.succ (b i)) (fun x => f (Fin.cons t x))) := by
      funext t
      rw [Finset.sum_apply]
      exact ih _ _
    change A 0 a (fun t => tensorApply d (fun i => ∑ k, A i.succ k)
      (fun x => f (Fin.cons t x))) = _
    rw [hinner, map_sum]
    rfl

theorem tensorApply_interpolation {d : ℕ} (K : ℕ) (x : Vec d) (f : Vec d → ℝ) :
    tensorApply d (fun i => axisInterpolation K (x i)) f =
      ∑ τ : Node d K, (∏ i, hat ((K : ℝ) * x i - (τ i).val)) *
        f (fun i => ((τ i).val : ℝ) / K) := by
  induction d with
  | zero =>
    simp only [tensorApply, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    let Q (τ : Node (d+1) K) :=
      (∏ i, hat ((K : ℝ) * x i - (τ i).val)) * f (fun i => ((τ i).val : ℝ) / K)
    have he :
        (∑ τ, Q τ) = ∑ a : Fin (K+1), ∑ b : Node d K, Q (Fin.cons a b) := by
      rw [← Fintype.sum_prod_type (fun p : Fin (K+1) × Node d K => Q (Fin.cons p.1 p.2))]
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d+1) => Fin (K+1)) _ Q
        (fun _ => rfl)).symm
    change _ = ∑ τ, Q τ
    rw [he]
    simp only [tensorApply]
    change linearBlend K (fun t => tensorApply d (fun i => axisInterpolation K (Fin.tail x i))
      (fun y => f (Fin.cons t y))) (x 0) = _
    unfold linearBlend
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [ih (Fin.tail x), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [Q]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [show Fin.cons ((a.val : ℝ) / K) (fun i => ((b i).val : ℝ) / K) =
        (fun i => (((Fin.cons (α := fun _ => Fin (K+1)) a b) i).val : ℝ) / K) from by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i]
    ring

theorem zerothTaylor_tensor_refinement {d : ℕ} (J : ℕ) (f : Point d → ℝ) (x : Point d) :
    taylorDegree (2^J) 0 f x =
      ∑ σ : Fin d → Fin (J+1),
        tensorApply d (fun i => axisBand J (x i) (σ i)) (f ∘ toLp 2) := by
  rw [← tensorApply_sum]
  simp_rw [axisBand_sum]
  rw [tensorApply_interpolation, taylorDegree_zero]
  rfl

noncomputable def finiteAxis {ι : Type*} [Fintype ι] (w x : ι → ℝ) : AxisFunctional where
  toFun f := ∑ i, w i * f (x i)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem tensorApply_finiteAxis {d : ℕ} (ι : Fin d → Type*) [∀ i, Fintype (ι i)]
    (w x : ∀ i, ι i → ℝ) (f : Vec d → ℝ) :
    tensorApply d (fun i => finiteAxis (w i) (x i)) f =
      ∑ j : ∀ i, ι i, (∏ i, w i (j i)) * f (fun i => x i (j i)) := by
  induction d with
  | zero =>
    simp only [tensorApply, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    let Q (j : ∀ i, ι i) := (∏ i, w i (j i)) * f (fun i => x i (j i))
    have he : (∑ j, Q j) = ∑ a : ι 0, ∑ b : ∀ i : Fin d, ι i.succ, Q (Fin.cons a b) := by
      rw [← Fintype.sum_prod_type (fun p : ι 0 × (∀ i : Fin d, ι i.succ) => Q (Fin.cons p.1 p.2))]
      exact (Fintype.sum_equiv (Fin.consEquiv ι) _ Q (fun _ => rfl)).symm
    change _ = ∑ j, Q j
    rw [he]
    change (∑ a : ι 0, w 0 a * tensorApply d (fun i => finiteAxis (w i.succ) (x i.succ))
      (fun y => f (Fin.cons (x 0 a) y))) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (fun i => ι i.succ) (fun i => w i.succ) (fun i => x i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [Q]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
    congr 2
    apply congrArg f
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

end LipschitzApproximation
