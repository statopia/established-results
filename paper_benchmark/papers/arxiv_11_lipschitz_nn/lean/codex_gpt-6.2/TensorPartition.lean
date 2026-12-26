import TensorDetail

open Set
open scoped BigOperators

namespace LipschitzApproximation

def mergeCoordinates {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (v : Vec r) (z : Vec n) :
    Vec d :=
  fun i => Sum.elim v z (e.symm i)

@[simp] theorem mergeCoordinates_inl {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (v : Vec r) (z : Vec n) (i : Fin r) :
    mergeCoordinates e v z (e (Sum.inl i)) = v i := by simp [mergeCoordinates]

@[simp] theorem mergeCoordinates_inr {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (v : Vec r) (z : Vec n) (i : Fin n) :
    mergeCoordinates e v z (e (Sum.inr i)) = z i := by simp [mergeCoordinates]

theorem tensorApply_partition_finiteAxis {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (ι : Fin d → Type*) [∀ i, Fintype (ι i)] (w x : ∀ i, ι i → ℝ) (f : Vec d → ℝ) :
    tensorApply d (fun i => finiteAxis (w i) (x i)) f =
      ∑ a : ∀ j, ι (e (Sum.inr j)), (∏ j, w (e (Sum.inr j)) (a j)) *
        tensorApply r (fun i => finiteAxis (w (e (Sum.inl i))) (x (e (Sum.inl i))))
          (fun v => f (mergeCoordinates e v (fun j => x (e (Sum.inr j)) (a j)))) := by
  simp only [tensorApply_finiteAxis]
  let E := (Equiv.sumPiEquivProdPi (fun i => ι (e i))).symm.trans (Equiv.piCongrLeft ι e)
  let Q (a : ∀ i, ι i) := (∏ i, w i (a i)) * f (fun i => x i (a i))
  have he :
      (∑ a, Q a) = ∑ a : ∀ j, ι (e (Sum.inr j)), ∑ b : ∀ i, ι (e (Sum.inl i)), Q (E (b,a)) := by
    rw [← Fintype.sum_prod_type (fun p : (∀ j, ι (e (Sum.inr j))) × (∀ i, ι (e (Sum.inl i))) =>
      Q (E (p.2,p.1)))]
    exact (Fintype.sum_equiv (Equiv.prodComm _ _ |>.trans E) _ Q (fun _ => rfl)).symm
  change (∑ a, Q a) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hL (i : Fin r) : E (b,a) (e (Sum.inl i)) = b i := Equiv.piCongrLeft_sumInl ι e b a i
  have hR (j : Fin n) : E (b,a) (e (Sum.inr j)) = a j := Equiv.piCongrLeft_sumInr ι e b a j
  dsimp only [Q]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp only [hL, hR]
  have hpoints : (fun i => x i (E (b,a) i)) =
      mergeCoordinates e (fun i => x (e (Sum.inl i)) (b i)) (fun j => x (e (Sum.inr j)) (a j)) := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [hL, hR]
  rw [hpoints]
  ring

noncomputable def zeroLevelWeight (x : ℝ) : Fin 2 → ℝ := ![1-x, x]

theorem axisInterpolation_one {x : ℝ} (hx : x ∈ Icc 0 1) :
    axisInterpolation 1 x = finiteAxis (zeroLevelWeight x) (fun i => i.val) := by
  apply LinearMap.ext
  intro f
  change (∑ i : Fin 2, f ((i.val : ℝ) / ((1:ℕ):ℝ)) * hat (((1:ℕ):ℝ)*x-i.val)) =
    ∑ i : Fin 2, zeroLevelWeight x i * f i.val
  simp only [Fin.sum_univ_two, Nat.cast_one, div_one, one_mul,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, sub_zero, zeroLevelWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha : |x| ≤ 1 := by simpa only [abs_of_nonneg hx.1] using hx.2
  have hb : |x-1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]
  rw [hat_of_abs_le_one ha, hat_of_abs_le_one hb, abs_of_nonneg hx.1, abs_of_nonpos (sub_nonpos.mpr hx.2)]
  ring

def partitionAxes {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (A : Fin r → AxisFunctional) (B : Fin n → AxisFunctional) : Fin d → AxisFunctional :=
  fun i => Sum.elim A B (e.symm i)

theorem tensorApply_partition_finiteFamily {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (ι : Fin r ⊕ Fin n → Type*) [F : ∀ j, Fintype (ι j)]
    (w x : ∀ j, ι j → ℝ) (f : Vec d → ℝ) :
    tensorApply d (fun i => finiteAxis (w (e.symm i)) (x (e.symm i))) f =
      ∑ a : ∀ j, ι (Sum.inr j), (∏ j, w (Sum.inr j) (a j)) *
        tensorApply r (fun i => finiteAxis (w (Sum.inl i)) (x (Sum.inl i)))
          (fun v => f (mergeCoordinates e v (fun j => x (Sum.inr j) (a j)))) := by
  letI (i : Fin d) : Fintype ((ι ∘ e.symm) i) := F (e.symm i)
  rw [tensorApply_finiteAxis (ι ∘ e.symm)]
  simp only [tensorApply_finiteAxis]
  let E := (Equiv.sumPiEquivProdPi ι).symm.trans (Equiv.piCongrLeft' ι e)
  let Q (a : ∀ i, ι (e.symm i)) := (∏ i, w (e.symm i) (a i)) * f (fun i => x (e.symm i) (a i))
  have he :
      (∑ a, Q a) = ∑ a : ∀ j, ι (Sum.inr j), ∑ b : ∀ i, ι (Sum.inl i), Q (E (b,a)) := by
    rw [← Fintype.sum_prod_type (fun p : (∀ j, ι (Sum.inr j)) × (∀ i, ι (Sum.inl i)) => Q (E (p.2,p.1)))]
    exact (Fintype.sum_equiv (Equiv.prodComm _ _ |>.trans E) _ Q (fun _ => rfl)).symm
  change (∑ a, Q a) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let g := (Equiv.sumPiEquivProdPi ι).symm (b,a)
  let W (i : Fin r ⊕ Fin n) := w i (g i)
  change (∏ i, W (e.symm i)) * f (fun i => x (e.symm i) (g (e.symm i))) = _
  rw [Equiv.prod_comp e.symm W, Fintype.prod_sum_type]
  have hW₁ (i : Fin r) : W (Sum.inl i) = w (Sum.inl i) (b i) := rfl
  have hW₂ (i : Fin n) : W (Sum.inr i) = w (Sum.inr i) (a i) := rfl
  simp only [hW₁, hW₂]
  have hsites : (fun i => x (e.symm i) (g (e.symm i))) =
      mergeCoordinates e (fun i => x (Sum.inl i) (b i)) (fun j => x (Sum.inr j) (a j)) := by
    funext i
    unfold mergeCoordinates
    cases e.symm i <;> rfl
  rw [hsites]
  ring

theorem tensorApply_mixed_endpoint {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (K : Fin r → ℕ) (hK : ∀ i, 0 < K i) (v : Vec r) (z : Vec n)
    (hv : ∀ i, v i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1) (f : Vec d → ℝ) :
    tensorApply d (partitionAxes e (fun i => axisDetail (K i) (v i))
      (fun j => axisInterpolation 1 (z j))) f =
      ∑ ν : Fin n → Fin 2, (∏ j, zeroLevelWeight (z j) (ν j)) *
        tensorApply r (fun i => axisDetail (K i) (v i))
          (fun x => f (mergeCoordinates e x (fun j => (ν j).val))) := by
  let I (s : Fin r ⊕ Fin n) := Sum.elim (fun i => Fin (K i) × Fin 3) (fun _ => Fin 2) s
  let W (s : Fin r ⊕ Fin n) : I s → ℝ :=
    match s with
    | Sum.inl i => fun p => cellHat (1/(K i : ℝ)) p.1.val (v i) * differenceWeight p.2
    | Sum.inr j => zeroLevelWeight (z j)
  let X (s : Fin r ⊕ Fin n) : I s → ℝ :=
    match s with
    | Sum.inl i => fun p => ((p.1.val : ℝ)+1/2)*(1/(K i : ℝ)) +
      differenceSign p.2 * (1/(K i : ℝ)/2)
    | Sum.inr _ => fun j => j.val
  letI instI (s : Fin r ⊕ Fin n) : Fintype (I s) := by cases s <;> dsimp [I] <;> infer_instance
  letI (i : Fin d) : Fintype ((I ∘ e.symm) i) := instI (e.symm i)
  have he (i : Fin d) :
      partitionAxes e (fun i => axisDetail (K i) (v i)) (fun j => axisInterpolation 1 (z j)) i =
        finiteAxis (W (e.symm i)) (X (e.symm i)) := by
    unfold partitionAxes
    cases hs : e.symm i with
    | inl j => exact axisDetail_as_finiteAxis (hK j) (hv j)
    | inr j => exact axisInterpolation_one (hz j)
  rw [funext he]
  rw [tensorApply_partition_finiteFamily e I W X]
  simp only [I, W, X, Sum.elim_inl, Sum.elim_inr]
  simp_rw [axisDetail_as_finiteAxis (hK _) (hv _)]
  rfl

end LipschitzApproximation
