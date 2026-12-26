import Mathlib

open scoped BigOperators
open WithLp

namespace LipschitzApproximation

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cube (d : ℕ) : Set (Point d) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

abbrev MultiIndex (d : ℕ) := Fin d → ℕ

def order {d : ℕ} (α : MultiIndex d) : ℕ := ∑ i, α i

def multiFactorial {d : ℕ} (α : MultiIndex d) : ℕ := ∏ i, (α i).factorial

def monomial {d : ℕ} (α : MultiIndex d) (x : Point d) : ℝ := ∏ i, x i ^ α i

noncomputable def degree (s : ℝ) : ℕ := ⌈s⌉₊ - 1

def orderedCoordinates {d : ℕ} (α : MultiIndex d) : List (Fin d) :=
  (List.ofFn (fun i : Fin d => i)).flatMap fun i => List.replicate (α i) i

theorem length_orderedCoordinates {d : ℕ} (α : MultiIndex d) :
    (orderedCoordinates α).length = order α := by
  simp [orderedCoordinates, order, List.length_flatMap, List.sum_ofFn]

def coordinateOfSlot {d : ℕ} (α : MultiIndex d) (j : Fin (order α)) : Fin d :=
  (orderedCoordinates α)[j.val]'(by rw [length_orderedCoordinates]; exact j.isLt)

theorem prod_coordinates {d : ℕ} (α : MultiIndex d) (x : Fin d → ℝ) :
    ∏ j, x (coordinateOfSlot α j) = ∏ i, x i ^ α i := by
  have hlist : List.ofFn (coordinateOfSlot α) = orderedCoordinates α := by
    apply List.ext_getElem
    · simp [length_orderedCoordinates]
    · intro n hn hm
      simp [coordinateOfSlot]
  rw [← List.prod_ofFn]
  change (List.ofFn (x ∘ coordinateOfSlot α)).prod = _
  rw [← List.map_ofFn, hlist]
  have aux (l : List (Fin d)) :
      (l.flatMap (fun i => List.replicate (α i) (x i))).prod =
        (l.map (fun i => x i ^ α i)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [List.prod_replicate, ih]
  rw [orderedCoordinates, List.map_flatMap]
  simp only [List.map_replicate]
  rw [aux, List.map_ofFn, List.prod_ofFn]
  rfl

noncomputable def partialWithin {d : ℕ} (α : MultiIndex d)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  iteratedFDerivWithin ℝ (order α) f (cube d) x
    (fun j => EuclideanSpace.single (coordinateOfSlot α j) 1)

def HolderOnCube {d : ℕ} (s B : ℝ) (f : Point d → ℝ) : Prop :=
  ContDiffOn ℝ (degree s : ℕ) f (cube d) ∧
  (∀ α : MultiIndex d, order α ≤ degree s →
    ∀ x ∈ cube d, |partialWithin α f x| ≤ B) ∧
  (∀ α : MultiIndex d, order α = degree s →
    ∀ x ∈ cube d, ∀ y ∈ cube d,
      |partialWithin α f x - partialWithin α f y| ≤
        B * ‖x - y‖ ^ (s - degree s : ℝ))

abbrev Node (d K : ℕ) := Fin d → Fin (K + 1)

def hat (t : ℝ) : ℝ := max (1 - |t|) 0

noncomputable def gridPoint {d K : ℕ} (τ : Node d K) : Point d :=
  toLp 2 (fun i => ((τ i).val : ℝ) / K)

def gridWeight {d K : ℕ} (τ : Node d K) (x : Point d) : ℝ :=
  ∏ i, hat ((K : ℝ) * x i - (τ i).val)

def indices (d u : ℕ) : Finset (MultiIndex d) :=
  ((Finset.univ : Finset (Fin d → Fin (u + 1))).image
    (fun α i => (α i).val)).filter fun α => order α ≤ u

noncomputable def localTaylor {d K : ℕ} (u : ℕ) (f : Point d → ℝ)
    (τ : Node d K) (x : Point d) : ℝ :=
  ∑ α ∈ indices d u,
    partialWithin α f (gridPoint τ) / multiFactorial α *
      monomial α (x - gridPoint τ)

noncomputable def taylorGrid {d : ℕ} (K u : ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ τ : Node d K, gridWeight τ x * localTaylor u f τ x

theorem hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_right _ _

theorem hat_le_one (t : ℝ) : hat t ≤ 1 := by
  unfold hat
  exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem hat_pos_iff (t : ℝ) : 0 < hat t ↔ |t| < 1 := by
  simp [hat]

theorem gridPoint_mem_cube {d K : ℕ} (hK : 0 < K) (τ : Node d K) :
    gridPoint τ ∈ cube d := by
  intro i
  change 0 ≤ ((τ i).val : ℝ) / K ∧ ((τ i).val : ℝ) / K ≤ 1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨by positivity, (div_le_iff₀ hK').mpr ?_⟩
  have hi : (τ i).val ≤ K := Nat.le_of_lt_succ (τ i).isLt
  simpa using (show ((τ i).val : ℝ) ≤ K by exact_mod_cast hi)

theorem gridWeight_nonneg {d K : ℕ} (τ : Node d K) (x : Point d) :
    0 ≤ gridWeight τ x := by
  exact Finset.prod_nonneg fun _ _ => hat_nonneg _

theorem gridWeight_pos_distance {d K : ℕ} (hK : 0 < K)
    {τ : Node d K} {x : Point d} (h : 0 < gridWeight τ x) (i : Fin d) :
    |x i - gridPoint τ i| < 1 / (K : ℝ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hi : 0 < hat ((K : ℝ) * x i - (τ i).val) := by
    apply lt_of_le_of_ne (hat_nonneg _)
    intro he
    have hp : gridWeight τ x = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact he.symm
    rw [hp] at h
    exact (lt_irrefl 0 h).elim
  apply (lt_div_iff₀ hK').2
  rw [← abs_of_pos hK', ← abs_mul]
  change |(x i - ((τ i).val : ℝ) / (K : ℝ)) * (K : ℝ)| < 1
  rw [sub_mul, div_mul_cancel₀ _ hK'.ne', mul_comm (x i)]
  exact (hat_pos_iff _).mp hi

theorem hat_sum_eq_one {K : ℕ} (hK : 0 < K) {t : ℝ}
    (ht0 : 0 ≤ t) (htK : t ≤ K) :
    ∑ k : Fin (K + 1), hat (t - (k.val : ℝ)) = 1 := by
  let m := min ⌊t⌋₊ (K - 1)
  have hmK : m < K := (min_le_right _ _).trans_lt (Nat.sub_lt hK (by decide))
  have hm0 : (m : ℝ) ≤ t :=
    (show (m : ℝ) ≤ (⌊t⌋₊ : ℕ) by exact_mod_cast min_le_left ⌊t⌋₊ (K - 1)).trans
      (Nat.floor_le ht0)
  have hm1 : t ≤ (m : ℝ) + 1 := by
    by_cases h : ⌊t⌋₊ ≤ K - 1
    · simpa [m, min_eq_left h] using (Nat.lt_floor_add_one t).le
    · have hm : m + 1 = K := by
        rw [show m = K - 1 from min_eq_right (by omega)]
        omega
      have hm' : (m : ℝ) + 1 = K := by exact_mod_cast hm
      rwa [hm']
  let k : Fin (K + 1) := ⟨m, by omega⟩
  let l : Fin (K + 1) := ⟨m + 1, by omega⟩
  have hkl : k ≠ l := by
    intro h
    have := congrArg Fin.val h
    change m = m + 1 at this
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({k, l} : Finset (Fin (K + 1))))]
  · rw [Finset.sum_pair hkl]
    change hat (t - (m : ℝ)) + hat (t - ((m + 1 : ℕ) : ℝ)) = 1
    rw [Nat.cast_add, Nat.cast_one]
    simp only [hat, abs_of_nonneg (sub_nonneg.mpr hm0), abs_of_nonpos (sub_nonpos.mpr hm1)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · intro i _ hi
    have hik : i.val ≠ m := by
      intro h
      exact hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hil : i.val ≠ m + 1 := by
      intro h
      exact hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
    change hat (t - (i.val : ℝ)) = 0
    apply max_eq_right
    apply sub_nonpos.mpr
    rcases (show i.val + 1 ≤ m ∨ m + 2 ≤ i.val by omega) with h | h
    · have : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact le_abs_self _ |>.trans' (by linarith)
    · have : (m : ℝ) + 2 ≤ i.val := by exact_mod_cast h
      exact neg_le_abs _ |>.trans' (by linarith)

theorem gridWeight_sum_eq_one {d K : ℕ} (hK : 0 < K)
    {x : Point d} (hx : x ∈ cube d) :
    ∑ τ : Node d K, gridWeight τ x = 1 := by
  classical
  simp only [gridWeight]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Fin (K + 1))
    (fun i j => hat ((K : ℝ) * x i - (j.val : ℝ)))]
  apply Finset.prod_eq_one
  intro i _
  apply hat_sum_eq_one hK
  · exact mul_nonneg (Nat.cast_nonneg _) (hx i).1
  · simpa using mul_le_mul_of_nonneg_left (hx i).2 (Nat.cast_nonneg K)

theorem weightedTaylor_error {d K u : ℕ} (hK : 0 < K)
    {x : Point d} (hx : x ∈ cube d) {f : Point d → ℝ} {ε : ℝ}
    (h : ∀ τ : Node d K, 0 < gridWeight τ x →
      |f x - localTaylor u f τ x| ≤ ε) :
    |f x - taylorGrid K u f x| ≤ ε := by
  have hsum : (∑ τ : Node d K, gridWeight τ x * (f x - localTaylor u f τ x)) =
      f x - taylorGrid K u f x := by
    simp only [mul_sub, Finset.sum_sub_distrib, taylorGrid]
    rw [← Finset.sum_mul, gridWeight_sum_eq_one hK hx, one_mul]
  rw [← hsum]
  calc
    _ ≤ ∑ τ : Node d K, |gridWeight τ x * (f x - localTaylor u f τ x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ : Node d K, gridWeight τ x * ε := by
      apply Finset.sum_le_sum
      intro τ _
      have hw := gridWeight_nonneg τ x
      rcases hw.eq_or_lt with he | hp
      · simp [← he]
      · rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (h τ hp) hw
    _ = ε := by rw [← Finset.sum_mul, gridWeight_sum_eq_one hK hx, one_mul]

theorem convex_cube (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
  exact (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab

theorem coord_abs_le_norm {d : ℕ} (x : Point d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (|x j|)) (Finset.mem_univ i)

theorem uniqueDiffOn_cube (d : ℕ) : UniqueDiffOn ℝ (cube d) := by
  apply uniqueDiffOn_convex (convex_cube d)
  let c : Point d := toLp 2 (fun _ => (1 : ℝ) / 2)
  refine ⟨c, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)⟩
  intro x hx i
  have hnorm : ‖x - c‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h : |x i - 1 / 2| < 1 / 2 := (coord_abs_le_norm (x - c) i).trans_lt hnorm
  rw [abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem degree_fraction {s : ℝ} (hs : 0 < s) :
    0 < s - (degree s : ℝ) ∧ s - (degree s : ℝ) ≤ 1 := by
  have hceil : 1 ≤ ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have he : (degree s : ℝ) + 1 = (⌈s⌉₊ : ℕ) := by
    unfold degree
    exact_mod_cast Nat.sub_add_cancel hceil
  have hlo := Nat.le_ceil s
  have hhi := Nat.ceil_lt_add_one hs.le
  constructor <;> linarith

@[simp] theorem order_zero (d : ℕ) : order (0 : MultiIndex d) = 0 := by simp [order]

theorem eq_zero_of_order_zero {d : ℕ} {α : MultiIndex d}
    (h : order α = 0) : α = 0 := by
  funext i
  have hi : α i ≤ order α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp [h] at hi
  exact hi

@[simp] theorem partialWithin_zero {d : ℕ} (f : Point d → ℝ) (x : Point d) :
    partialWithin (0 : MultiIndex d) f x = f x := by
  have aux (n : ℕ) (hn : n = 0) (v : Fin n → Point d) :
      iteratedFDerivWithin ℝ n f (cube d) x v = f x := by
    subst n
    exact iteratedFDerivWithin_zero_apply v
  exact aux _ (order_zero d) _

theorem HolderOnCube.bound_value {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) {x : Point d} (hx : x ∈ cube d) : |f x| ≤ B := by
  simpa using hf.2.1 0 (by simp) x hx

theorem HolderOnCube.smul {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) (a : ℝ) :
    HolderOnCube s (|a| * B) (fun x => a * f x) := by
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have he (α : MultiIndex d) (hα : order α ≤ degree s)
      (x : Point d) (hx : x ∈ cube d) :
      partialWithin α (fun y => a * f y) x = a * partialWithin α f x := by
    have hl := L.iteratedFDerivWithin_comp_left (hf.1 x hx)
      (uniqueDiffOn_cube d) hx (i := order α) (by exact_mod_cast hα)
    unfold partialWithin
    rw [show (fun y => a * f y) = L ∘ f from rfl, hl]
    rfl
  refine ⟨hf.1.continuousLinearMap_comp L, ?_, ?_⟩
  · intro α hα x hx
    rw [he α hα x hx, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.2.1 α hα x hx) (abs_nonneg _)
  · intro α hα x hx y hy
    rw [he α hα.le x hx, he α hα.le y hy, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2.2 α hα x hx y hy) (abs_nonneg _)

theorem HolderOnCube.eq_zero_on_cube {d : ℕ} {s : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s 0 f) {x : Point d} (hx : x ∈ cube d) : f x = 0 :=
  abs_eq_zero.mp (le_antisymm (hf.bound_value hx) (abs_nonneg _))

@[simp] theorem mem_indices {d u : ℕ} {α : MultiIndex d} :
    α ∈ indices d u ↔ order α ≤ u := by
  simp only [indices, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hα
  have hi (i : Fin d) : α i ≤ u :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα
  exact ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hi i)⟩, rfl⟩

theorem gridWeight_distance_euclidean {d K : ℕ} (hK : 0 < K)
    {τ : Node d K} {x : Point d} (h : 0 < gridWeight τ x) :
    ‖x - gridPoint τ‖ ≤ Real.sqrt d / (K : ℝ) := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin d, (1 / (K : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (gridWeight_pos_distance hK h i).le _
    _ = _ := by simp [div_eq_mul_inv]

noncomputable def taylorTerm {d : ℕ} (K : ℕ) (α : MultiIndex d)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ τ : Node d K, partialWithin α f (gridPoint τ) / multiFactorial α *
    gridWeight τ x * monomial α (x - gridPoint τ)

noncomputable def taylorDegree {d : ℕ} (K r : ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ α ∈ (indices d r).filter (fun α => order α = r), taylorTerm K α f x

theorem taylorGrid_sum_terms {d K u : ℕ} (f : Point d → ℝ) (x : Point d) :
    taylorGrid K u f x = ∑ α ∈ indices d u, taylorTerm K α f x := by
  simp only [taylorGrid, localTaylor, Finset.mul_sum, taylorTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem taylorGrid_sum_degrees {d K u : ℕ} (f : Point d → ℝ) (x : Point d) :
    taylorGrid K u f x = ∑ r ∈ Finset.range (u + 1), taylorDegree K r f x := by
  rw [taylorGrid_sum_terms]
  have hfilter (r : ℕ) (hr : r ∈ Finset.range (u + 1)) :
      (indices d r).filter (fun α => order α = r) =
        (indices d u).filter (fun α => order α = r) := by
    ext α
    simp only [Finset.mem_filter, mem_indices, Finset.mem_range] at *
    omega
  calc
    _ = ∑ r ∈ Finset.range (u + 1),
        ∑ α ∈ (indices d u).filter (fun α => order α = r), taylorTerm K α f x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := order)
        (fun α hα => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp hα))) _
    _ = _ := Finset.sum_congr rfl (fun r hr => by rw [taylorDegree, hfilter r hr])

theorem taylorDegree_zero {d K : ℕ} (f : Point d → ℝ) (x : Point d) :
    taylorDegree K 0 f x = ∑ τ : Node d K, gridWeight τ x * f (gridPoint τ) := by
  have he : (indices d 0).filter (fun α => order α = 0) = {0} := by
    ext α
    simp only [Finset.mem_filter, mem_indices, Finset.mem_singleton]
    constructor
    · intro h
      exact eq_zero_of_order_zero h.2
    · rintro rfl
      simp
  rw [taylorDegree, he, Finset.sum_singleton]
  simp [taylorTerm, multiFactorial, monomial, mul_comm]

end LipschitzApproximation
