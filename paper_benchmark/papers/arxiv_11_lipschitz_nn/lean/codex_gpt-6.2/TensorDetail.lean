import HolderCrossDetail
import TensorInterpolation

open Set WithLp
open scoped BigOperators

namespace LipschitzApproximation

private noncomputable def cellCenter (h : ℝ) (a : ℕ) : ℝ := ((a : ℝ)+1/2) * h

theorem cellHat_eq_hat {K : ℕ} (hK : 0 < K) (a : ℕ) (x : ℝ) :
    cellHat (1/K) a x = hat (2*(K : ℝ)*x - (2*a+1 : ℕ)) := by
  let h : ℝ := 1/K
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hh : 0 < h := one_div_pos.mpr hK'
  have h₂ : 0 ≤ 2/h := by positivity
  unfold cellHat tent hat relu
  change (2/h) * max (tentCandidate _ h x) 0 = _
  rw [tentCandidate_eq, mul_max_of_nonneg _ _ h₂, mul_zero, mul_sub]
  have he₁ : 2/h * (h/2) = 1 := by field_simp [hh.ne']
  have he₂ : 2/h * |x-((a:ℝ)+1/2)*h| = |2*(K:ℝ)*x-(2*a+1 : ℕ)| := by
    rw [← abs_of_nonneg h₂, ← abs_mul]
    congr 1
    unfold h
    push_cast
    field_simp
  rw [he₁, he₂]

theorem axisDetail_as_finiteAxis {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ∈ Icc 0 1) :
    axisDetail K x =
      finiteAxis (fun p : Fin K × Fin 3 => cellHat (1/K) p.1.val x * differenceWeight p.2)
        (fun p => cellCenter (1/K) p.1.val + differenceSign p.2 * (1/(K:ℝ)/2)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply LinearMap.ext
  intro f
  rw [axisDetail_eval hK hx]
  change _ = ∑ p : Fin K × Fin 3,
    (cellHat (1/K) p.1.val x * differenceWeight p.2) *
      f (cellCenter (1/K) p.1.val + differenceSign p.2 * (1/(K:ℝ)/2))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_three, cellHat_eq_hat hK]
  have hleft : cellCenter (1/K) j.val + differenceSign (0:Fin 3) * (1/(K:ℝ)/2) =
      (j.val : ℝ)/K := by
    simp [cellCenter, differenceSign]
    ring
  have hmean : cellCenter (1/K) j.val + differenceSign (1:Fin 3) * (1/(K:ℝ)/2) =
      ((2*j.val+1 : ℕ) : ℝ) / (2*(K : ℝ)) := by
    simp [cellCenter, differenceSign]
    field_simp
  have hright : cellCenter (1/K) j.val + differenceSign (2:Fin 3) * (1/(K:ℝ)/2) =
      ((j.val+1 : ℕ) : ℝ)/K := by
    simp [cellCenter, differenceSign]
    ring
  rw [hleft, hmean, hright]
  rw [show differenceWeight (0 : Fin 3) = -(1/2) from rfl,
    show differenceWeight (1 : Fin 3) = 1 from rfl,
    show differenceWeight (2 : Fin 3) = -(1/2) from rfl]
  ring

private def splitIndexEquiv {d : ℕ} (K : Fin d → ℕ) :
    (∀ i, Fin (K i) × Fin 3) ≃ ((∀ i, Fin (K i)) × (Fin d → Fin 3)) where
  toFun a := (fun i => (a i).1, fun i => (a i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv a := by funext i; exact Prod.mk.eta
  right_inv p := by cases p; rfl

private theorem tensorDetail_as_mixedDifference {d : ℕ} (K : Fin d → ℕ) (hK : ∀ i, 0 < K i)
    (f : Point d → ℝ) {x : Point d} (hx : x ∈ cube d) :
    tensorApply d (fun i => axisDetail (K i) (x i)) (f ∘ toLp 2) =
      ∑ a : ∀ i, Fin (K i),
        (∏ i, cellHat (1/(K i : ℝ)) (a i).val (x i)) *
        mixedDifference (fun i => 1/(K i : ℝ)) f (List.ofFn (fun i : Fin d => i))
          (toLp 2 fun i => cellCenter (1/(K i : ℝ)) (a i).val) := by
  simp_rw [axisDetail_as_finiteAxis (hK _) (hx _)]
  rw [tensorApply_finiteAxis]
  let Q (a : ∀ i, Fin (K i) × Fin 3) :=
    (∏ i, cellHat (1/(K i : ℝ)) (a i).1.val (x i) * differenceWeight (a i).2) *
      f (toLp 2 fun i => cellCenter (1/(K i : ℝ)) (a i).1.val +
        differenceSign (a i).2 * (1/(K i : ℝ)/2))
  change (∑ a, Q a) = _
  have he : (∑ a, Q a) = ∑ a : ∀ i, Fin (K i), ∑ ν : Fin d → Fin 3, Q (fun i => (a i, ν i)) := by
    rw [← Fintype.sum_prod_type (fun p : (∀ i, Fin (K i)) × (Fin d → Fin 3) =>
      Q (fun i => (p.1 i, p.2 i)))]
    exact (Fintype.sum_equiv (splitIndexEquiv K).symm _ Q (fun _ => rfl)).symm
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  rw [mixedDifference_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  dsimp only [Q]
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 3
  ext i
  let π := PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin d => ℝ) 2 i
  change _ = cellCenter (1/(K i : ℝ)) (a i).val + π
    (∑ j, (differenceSign (ν j) * (1/(K j : ℝ)/2)) • coordinateAxis j)
  rw [map_sum]
  have hπ (j : Fin d) : π (coordinateAxis j) = if i = j then 1 else 0 := by
    change coordinateAxis j i = _
    simp [coordinateAxis, EuclideanSpace.single_apply]
  simp only [map_smul, hπ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem tensorDetail_sum_mixed {d : ℕ} (K : Fin d → ℕ) (hK : ∀ i, 0 < K i)
    (f : Point d → ℝ) {x : Point d} (hx : x ∈ cube d) :
    tensorApply d (fun i => axisDetail (K i) (x i)) (f ∘ toLp 2) =
      ∑ a : ∀ i, Fin (K i),
        (∏ i, cellHat (1/(K i : ℝ)) (a i).val (x i)) *
        mixedDifference (fun i => 1/(K i : ℝ)) f (List.ofFn (fun i : Fin d => i))
          (toLp 2 fun i => (((a i).val:ℝ)+1/2)*(1/(K i:ℝ))) :=
  tensorDetail_as_mixedDifference K hK f hx

theorem cellHat_off_cell {h : ℝ} (hh : 0 ≤ h) {k i : ℕ} (hne : i ≠ k)
    {x : ℝ} (hx : x ∈ Icc ((k:ℝ)*h) (((k:ℝ)+1)*h)) : cellHat h i x = 0 := by
  have ht : tent (((i:ℝ)+1/2)*h) h x = 0 := by
    apply le_antisymm _ (tent_nonneg _ _ _)
    apply le_of_not_gt
    intro hp
    have hp := tent_pos_iff.mp hp
    rcases hne.lt_or_gt with hl | hr
    · have hl' : (i:ℝ)+1 ≤ k := by exact_mod_cast hl
      nlinarith only [hp.2, hx.1, mul_le_mul_of_nonneg_right hl' hh]
    · have hr' : (k:ℝ)+1 ≤ i := by exact_mod_cast hr
      nlinarith only [hp.1, hx.2, mul_le_mul_of_nonneg_right hr' hh]
  rw [cellHat, ht, mul_zero]

theorem tensorDetail_as_crossDetail {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁) (hK : ∀ i, 0 < K i)
    (f : Point (n+1) → ℝ) (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n)
    (hx : x ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
    (ha : inOuterCell (fun i => 1/(K i : ℝ)) (fun i => (a i).val) z) :
    let v := Fin.cons (α := fun _ => ℝ) x z
    tensorApply (n+1) (fun i => axisDetail (fullGrid K₁ K i) (v i)) (f ∘ toLp 2) =
      (∑ j : Fin K₁, crossDetailCoefficient K f (fun i => (a i).val) j * cellHat (1/K₁) j.val x) *
        ∏ i, cellHat (1/(K i : ℝ)) (a i).val (z i) := by
  let v := Fin.cons (α := fun _ => ℝ) x z
  let K' := fullGrid K₁ K
  have hv : toLp 2 v ∈ cube (n+1) := by
    intro i
    exact Fin.cases hx hz i
  have hK' (i : Fin (n+1)) : 0 < K' i := Fin.cases hK₁ hK i
  change tensorApply (n+1) (fun i => axisDetail (K' i) (v i)) (f ∘ toLp 2) = _
  rw [tensorDetail_as_mixedDifference K' hK' f hv]
  let Q (b : ∀ i, Fin (K' i)) :=
    (∏ i, cellHat (1/(K' i : ℝ)) (b i).val (v i)) *
      mixedDifference (fun i => 1/(K' i : ℝ)) f (List.ofFn (fun i : Fin (n+1) => i))
        (toLp 2 fun i => cellCenter (1/(K' i : ℝ)) (b i).val)
  change (∑ b, Q b) = _
  have he : (∑ b, Q b) = ∑ j : Fin K₁, ∑ b : ∀ i, Fin (K i), Q (Fin.cons j b) := by
    rw [← Fintype.sum_prod_type (fun p : Fin K₁ × (∀ i, Fin (K i)) => Q (Fin.cons p.1 p.2))]
    exact (Fintype.sum_equiv (Fin.consEquiv (fun i => Fin (K' i))) _ Q (fun _ => rfl)).symm
  rw [he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single a]
  · have ha' : ∀ i, (a i).val < K i := fun i => (a i).isLt
    have hcf : crossDetailCoefficient K f (fun i => (a i).val) j =
        mixedDifference (fun i => 1/(K' i : ℝ)) f (List.ofFn (fun i : Fin (n+1) => i))
          (toLp 2 fun i => cellCenter (1/(K' i : ℝ)) ((Fin.cons (α := fun i => Fin (K' i)) j a) i).val) := by
      rw [crossDetailCoefficient, if_pos ha']
      apply congrArg (mixedDifference (crossMesh K₁ K) f (List.ofFn (fun i : Fin (n+1) => i)))
      apply congrArg (toLp 2)
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    dsimp only [Q]
    rw [Fin.prod_univ_succ, hcf]
    simp only [v, K', fullGrid, Fin.cons_zero, Fin.cons_succ]
    ring
  · intro b _ hb
    have hne : ∃ i, (b i).val ≠ (a i).val := by
      by_contra! h
      exact hb (funext fun i => Fin.ext (h i))
    obtain ⟨i, hi⟩ := hne
    have hz₀ := cellHat_off_cell (by positivity : 0 ≤ 1/(K i : ℝ)) hi (ha i)
    unfold Q
    rw [Finset.prod_eq_zero (Finset.mem_univ i.succ)
      (show cellHat (1/(K i : ℝ)) (b i).val (z i) = 0 from hz₀), zero_mul]
  · simp

end LipschitzApproximation
