import ScannerNet
import Bridge
import NetTools

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-- Branch index for the normalized coefficient and geometric factors. -/
abbrev Branch (m : ℕ) := Parity m ⊕ Parity m

/-- The geometric normalization `sqrt(h) * (h / 2) = h^(3/2) / 2`. -/
noncomputable def geomB {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) : ℝ :=
  Real.sqrt (coordH lev q.succ) * (coordH lev q.succ / 2)

lemma geomB_pos {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) : 0 < geomB lev q := by
  unfold geomB
  have h := coordH_pos lev q.succ
  positivity

lemma geomB_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) : 0 ≤ geomB lev q :=
  (geomB_pos lev q).le

/-- The normalized factor `j` on branch `g`: `j = 0` is the coefficient state,
and `j = q.succ` is the geometric state for the `q`-th outer coordinate. -/
noncomputable def scanNormFactorVal {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (z : CrossIdx m → ℝ) (g : Branch m) : Fin (m + 1) → ℝ :=
  match g with
  | Sum.inl η => Fin.cases
      (z (idxP η) / A)
      (fun q => z (idxY q (η q)) / geomB lev q)
  | Sum.inr η => Fin.cases
      (z (idxN η) / A)
      (fun q => z (idxY q (η q)) / geomB lev q)

/-- The affine normalization layer producing all branch factors. -/
noncomputable def scanNormLayer {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) (A : ℝ) :
    Layer (Fintype.card (Branch m) * (m + 1)) (Fintype.card (CrossIdx m)) := by
  classical
  let eb : Branch m ≃ Fin (Fintype.card (Branch m)) := Fintype.equivFin (Branch m)
  exact {
    W := Matrix.of fun row col =>
      let p := finProdFinEquiv.symm row
      let g : Branch m := eb.symm p.1
      let j : Fin (m + 1) := p.2
      match g with
      | Sum.inl η =>
          Fin.cases
            (if e (idxP η) = col then (1 : ℝ) / A else 0)
            (fun q => if e (idxY q (η q)) = col then (1 : ℝ) / geomB lev q else 0)
            j
      | Sum.inr η =>
          Fin.cases
            (if e (idxN η) = col then (1 : ℝ) / A else 0)
            (fun q => if e (idxY q (η q)) = col then (1 : ℝ) / geomB lev q else 0)
            j
    b := 0 }

lemma scanNormLayer_apply {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) (A : ℝ)
    (z : CrossIdx m → ℝ) :
    (scanNormLayer lev e A).apply (reindexVec e z) =
      blockJoin (fun g : Fin (Fintype.card (Branch m)) =>
        scanNormFactorVal lev A z
          ((Fintype.equivFin (Branch m)).symm g)) := by
  classical
  let eb : Branch m ≃ Fin (Fintype.card (Branch m)) := Fintype.equivFin (Branch m)
  funext row
  let p := finProdFinEquiv.symm row
  let g : Fin (Fintype.card (Branch m)) := p.1
  let j : Fin (m + 1) := p.2
  have hrow : row = finProdFinEquiv (g, j) := by
    dsimp [g, j, p]
    exact (Equiv.apply_symm_apply finProdFinEquiv row).symm
  rw [hrow, blockJoin_apply]
  simp only [Layer.apply, scanNormLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
    finProdFinEquiv_symm_pair, Pi.add_apply, Pi.zero_apply, add_zero, reindexVec]
  change (∑ x : Fin (Fintype.card (CrossIdx m)),
      (match eb.symm g with
        | Sum.inl η =>
            Fin.cases (if e (idxP η) = x then (1 : ℝ) / A else 0)
              (fun q => if e (idxY q (η q)) = x then (1 : ℝ) / geomB lev q else 0) j
        | Sum.inr η =>
            Fin.cases (if e (idxN η) = x then (1 : ℝ) / A else 0)
              (fun q => if e (idxY q (η q)) = x then (1 : ℝ) / geomB lev q else 0) j) *
        z (e.symm x)) =
    scanNormFactorVal lev A z (eb.symm g) j
  generalize hb : eb.symm g = b
  rcases b with η | η
  · simp only [scanNormFactorVal]
    induction j using Fin.cases with
    | zero =>
        simp [Fin.cases]
        rw [div_eq_mul_inv]
        ring
    | succ q =>
        simp [Fin.cases]
        rw [div_eq_mul_inv]
        ring
  · simp only [scanNormFactorVal]
    induction j using Fin.cases with
    | zero =>
        simp [Fin.cases]
        rw [div_eq_mul_inv]
        ring
    | succ q =>
        simp [Fin.cases]
        rw [div_eq_mul_inv]
        ring

/-- Signed scalar readout from the parallel branch products. -/
noncomputable def scanReadoutLayer {m : ℕ} (A : ℝ) : Layer 1 (Fintype.card (Branch m) * 1) := by
  classical
  let eb : Branch m ≃ Fin (Fintype.card (Branch m)) := Fintype.equivFin (Branch m)
  exact {
    W := Matrix.of fun _ col =>
      let g : Fin (Fintype.card (Branch m)) := (finProdFinEquiv.symm col).1
      match eb.symm g with
      | Sum.inl _ => A
      | Sum.inr _ => -A
    b := 0 }

lemma scanReadoutLayer_apply {m : ℕ} (A : ℝ)
    (y : Fin (Fintype.card (Branch m) * 1) → ℝ) :
    (scanReadoutLayer A).apply y 0 =
      ∑ g : Branch m,
        (match g with | Sum.inl _ => A | Sum.inr _ => -A) *
          y (finProdFinEquiv (Fintype.equivFin (Branch m) g, (0 : Fin 1))) := by
  classical
  let eb : Branch m ≃ Fin (Fintype.card (Branch m)) := Fintype.equivFin (Branch m)
  rw [Layer.apply]
  simp only [scanReadoutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, Pi.zero_apply, add_zero]
  let f : Fin (Fintype.card (Branch m)) → ℝ := fun g =>
    (match eb.symm g with | Sum.inl _ => A | Sum.inr _ => -A) *
      y (finProdFinEquiv (g, (0 : Fin 1)))
  have hleft : (∑ x : Fin (Fintype.card (Branch m) * 1),
      (match eb.symm (finProdFinEquiv.symm x).1 with
        | Sum.inl _ => A | Sum.inr _ => -A) * y x) =
      ∑ g : Fin (Fintype.card (Branch m)), f g := by
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin (Fintype.card (Branch m)) × Fin 1 => f p.1)
      (fun x : Fin (Fintype.card (Branch m) * 1) =>
        (match eb.symm (finProdFinEquiv.symm x).1 with
          | Sum.inl _ => A | Sum.inr _ => -A) * y x)
      (by rintro ⟨g, j⟩; fin_cases j; simp [f])]
    rw [Fintype.sum_prod_type]
    simp [f]
  have hright : (∑ g : Branch m,
      (match g with | Sum.inl _ => A | Sum.inr _ => -A) *
        y (finProdFinEquiv (eb g, (0 : Fin 1)))) =
      ∑ g : Fin (Fintype.card (Branch m)), f g := by
    rw [← Fintype.sum_equiv eb
      (fun g : Branch m =>
        (match g with | Sum.inl _ => A | Sum.inr _ => -A) *
          y (finProdFinEquiv (eb g, (0 : Fin 1)))) f]
    intro g
    simp [f]
  rw [hleft, hright]

/-- Product of all normalized factors in one scanner branch. -/
noncomputable def scanFactorProd {m : ℕ} (v : Fin (m + 1) → ℝ) : ℝ :=
  ∏ j : Fin (m + 1), v j

/-- The exact signed readout from the parallel normalized branch products. -/
noncomputable def scanReadoutVal {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (z : CrossIdx m → ℝ) : ℝ :=
  ∑ g : Branch m,
    (match g with | Sum.inl _ => A | Sum.inr _ => -A) *
      scanFactorProd (scanNormFactorVal lev A z g)

lemma scanNormFactorVal_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    {A : ℝ} (hA : 0 < A) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (g : Branch m) (j : Fin (m + 1)) :
    0 ≤ scanNormFactorVal lev A z g j := by
  rcases g with η | η <;> induction j using Fin.cases with
  | zero =>
      simp only [scanNormFactorVal, Fin.cases]
      exact div_nonneg (hz _) hA.le
  | succ q =>
      simp only [scanNormFactorVal, Fin.cases]
      exact div_nonneg (hz _) (geomB_pos lev q).le

lemma scanNormFactorVal_le_one {m : ℕ} (lev : Fin (m + 1) → ℕ)
    {A : ℝ} (hA : 0 < A) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (hY : ∀ q γ, z (idxY q γ) ≤ geomB lev q)
    (g : Branch m) (j : Fin (m + 1)) :
    scanNormFactorVal lev A z g j ≤ 1 := by
  rcases g with η | η
  · induction j using Fin.cases with
    | zero =>
        simp only [scanNormFactorVal, Fin.cases]
        exact (div_le_one hA).mpr (hP η)
    | succ q =>
        simp only [scanNormFactorVal, Fin.cases]
        exact (div_le_one (geomB_pos lev q)).mpr (hY q (η q))
  · induction j using Fin.cases with
    | zero =>
        simp only [scanNormFactorVal, Fin.cases]
        exact (div_le_one hA).mpr (hN η)
    | succ q =>
        simp only [scanNormFactorVal, Fin.cases]
        exact (div_le_one (geomB_pos lev q)).mpr (hY q (η q))

lemma scanFactorProd_nonneg {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv : ∀ j, 0 ≤ v j) : 0 ≤ scanFactorProd v := by
  unfold scanFactorProd
  exact Finset.prod_nonneg (fun j _ => hv j)

lemma scanFactorProd_le_one {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1) : scanFactorProd v ≤ 1 := by
  unfold scanFactorProd
  calc
    (∏ j : Fin (m + 1), v j) ≤ ∏ _j : Fin (m + 1), (1 : ℝ) :=
      Finset.prod_le_prod (fun j _ => hv0 j) (fun j _ => hv1 j)
    _ = 1 := by simp

lemma fullScan_Y_eq_parity_sum {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) (q : Fin m) (γ : Bool) :
    (fullScan lev e A).evalVec (crossInitState x) (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ b ∈ Finset.range (2 ^ lev q.succ),
          if decide (b % 2 = 1) = γ then
            tentV (coordH lev q.succ) b (x q.succ) else 0) := by
  have h := (fullScan_eval lev e he hA0 x hx).2.2.2.2.1 q γ
  simpa [crossInitState] using h

lemma scanFactorProd_branch_ne_zero {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x)
    {g : Branch m} (hne : match g with
      | Sum.inl η => η ≠ cellParity a
      | Sum.inr η => η ≠ cellParity a) :
    scanFactorProd (scanNormFactorVal lev A
      ((fullScan lev e A).evalVec (crossInitState x)) g) = 0 := by
  classical
  rcases g with η | η
  · have hη : η ≠ cellParity a := hne
    have hq : ∃ q : Fin m, η q ≠ cellParity a q := by
      by_contra h
      apply hη
      funext q
      by_contra hq
      exact h ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hq
    have hq' : cellParity a q ≠ η q := fun h => hq h.symm
    have hy : (fullScan lev e A).evalVec (crossInitState x) (idxY q (η q)) = 0 := by
      rw [fullScan_Y_eq_parity_sum lev e he hA0 x hx q (η q)]
      have hsum : (∑ b ∈ Finset.range (2 ^ lev q.succ),
          if decide (b % 2 = 1) = η q then
            tentV (coordH lev q.succ) b (x q.succ) else 0) = 0 := by
        rw [parity_sum_tentV_eq (coordH_nonneg lev q.succ) (a q).isLt
          (ha q).1 (ha q).2 (η q)]
        have hnot : (decide ((a q).val % 2 = 1) : Bool) ≠ η q := by
          simpa [cellParity] using hq'
        simp [hnot]
      rw [hsum, mul_zero]
    have hfzero : scanNormFactorVal lev A
        ((fullScan lev e A).evalVec (crossInitState x)) (Sum.inl η) q.succ = 0 := by
      simp [scanNormFactorVal, Fin.cases, hy]
    unfold scanFactorProd
    rw [Finset.prod_eq_zero (i := q.succ) (by simp) hfzero]
  · have hη : η ≠ cellParity a := hne
    have hq : ∃ q : Fin m, η q ≠ cellParity a q := by
      by_contra h
      apply hη
      funext q
      by_contra hq
      exact h ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hq
    have hq' : cellParity a q ≠ η q := fun h => hq h.symm
    have hy : (fullScan lev e A).evalVec (crossInitState x) (idxY q (η q)) = 0 := by
      rw [fullScan_Y_eq_parity_sum lev e he hA0 x hx q (η q)]
      have hsum : (∑ b ∈ Finset.range (2 ^ lev q.succ),
          if decide (b % 2 = 1) = η q then
            tentV (coordH lev q.succ) b (x q.succ) else 0) = 0 := by
        rw [parity_sum_tentV_eq (coordH_nonneg lev q.succ) (a q).isLt
          (ha q).1 (ha q).2 (η q)]
        have hnot : (decide ((a q).val % 2 = 1) : Bool) ≠ η q := by
          simpa [cellParity] using hq'
        simp [hnot]
      rw [hsum, mul_zero]
    have hfzero : scanNormFactorVal lev A
        ((fullScan lev e A).evalVec (crossInitState x)) (Sum.inr η) q.succ = 0 := by
      simp [scanNormFactorVal, Fin.cases, hy]
    unfold scanFactorProd
    rw [Finset.prod_eq_zero (i := q.succ) (by simp) hfzero]

lemma scanNormFactorVal_succ_current {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x)
    (g : Branch m) (hg : match g with
      | Sum.inl η => η = cellParity a
      | Sum.inr η => η = cellParity a)
    (q : Fin m) :
    scanNormFactorVal lev A ((fullScan lev e A).evalVec (crossInitState x)) g q.succ =
      (2 / coordH lev q.succ) * tentV (coordH lev q.succ) (a q).val (x q.succ) := by
  classical
  let η : Parity m := match g with
    | Sum.inl η => η
    | Sum.inr η => η
  have hη : η = cellParity a := by
    rcases g with η | η <;> simpa [η] using hg
  have hYeq (η' : Parity m) (hη' : η' = cellParity a) :
      (fullScan lev e A).evalVec (crossInitState x) (idxY q (η' q)) =
        Real.sqrt (coordH lev q.succ) *
          tentV (coordH lev q.succ) (a q).val (x q.succ) := by
    rw [fullScan_Y_eq_parity_sum lev e he hA0 x hx q (η' q)]
    have hsum : (∑ b ∈ Finset.range (2 ^ lev q.succ),
        if decide (b % 2 = 1) = η' q then
          tentV (coordH lev q.succ) b (x q.succ) else 0) =
        tentV (coordH lev q.succ) (a q).val (x q.succ) := by
      rw [hη', parity_sum_tentV_eq (coordH_nonneg lev q.succ) (a q).isLt
        (ha q).1 (ha q).2 (cellParity a q)]
      simp [cellParity]
    rw [hsum]
  have hhpos : 0 < coordH lev q.succ := coordH_pos lev q.succ
  have hsqrpos : 0 < Real.sqrt (coordH lev q.succ) := Real.sqrt_pos.mpr hhpos
  rcases g with η' | η'
  · have hη' : η' = cellParity a := hg
    simp only [scanNormFactorVal, Fin.cases_succ]
    rw [hYeq η' hη']
    unfold geomB
    field_simp [ne_of_gt hsqrpos, ne_of_gt hhpos]
  · have hη' : η' = cellParity a := hg
    simp only [scanNormFactorVal, Fin.cases_succ]
    rw [hYeq η' hη']
    unfold geomB
    field_simp [ne_of_gt hsqrpos, ne_of_gt hhpos]

lemma scanFactorProd_current {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A) (hA : 0 < A)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x) :
    scanFactorProd (scanNormFactorVal lev A
        ((fullScan lev e A).evalVec (crossInitState x)) (Sum.inl (cellParity a))) =
      (coeffP lev e a (x 0) / A) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) ∧
    scanFactorProd (scanNormFactorVal lev A
        ((fullScan lev e A).evalVec (crossInitState x)) (Sum.inr (cellParity a))) =
      (coeffN lev e a (x 0) / A) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) := by
  classical
  have hcoef := fullScan_coeff lev e he hA0 x hx a ha
  constructor
  · unfold scanFactorProd
    rw [Fin.prod_univ_succ]
    simp only [scanNormFactorVal, Fin.cases, Fin.cases_succ]
    rw [hcoef.1]
    congr 1
    exact Finset.prod_congr rfl (fun q _ => by
      exact scanNormFactorVal_succ_current (A := A) (x := x) lev e he hA0 hx a ha
        (Sum.inl (cellParity a)) rfl q)
  · unfold scanFactorProd
    rw [Fin.prod_univ_succ]
    simp only [scanNormFactorVal, Fin.cases, Fin.cases_succ]
    rw [hcoef.2]
    congr 1
    exact Finset.prod_congr rfl (fun q _ => by
      exact scanNormFactorVal_succ_current (A := A) (x := x) lev e he hA0 hx a ha
        (Sum.inr (cellParity a)) rfl q)

lemma scanReadoutVal_strict {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A) (hA : 0 < A)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x) :
    scanReadoutVal lev A ((fullScan lev e A).evalVec (crossInitState x)) =
      (coeffP lev e a (x 0) - coeffN lev e a (x 0)) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) := by
  classical
  let z := (fullScan lev e A).evalVec (crossInitState x)
  let η0 : Parity m := cellParity a
  have hcur := scanFactorProd_current lev e he hA0 hA hx a ha
  have hleft : (∑ η : Parity m, A *
      scanFactorProd (scanNormFactorVal lev A z (Sum.inl η))) =
      coeffP lev e a (x 0) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) := by
    rw [Finset.sum_eq_single η0]
    · have hp : scanFactorProd (scanNormFactorVal lev A
          ((fullScan lev e A).evalVec (crossInitState x))
          (Sum.inl (cellParity a))) =
          (coeffP lev e a (x 0) / A) *
            ∏ q : Fin m, (2 / coordH lev q.succ) *
              tentV (coordH lev q.succ) (a q).val (x q.succ) := hcur.1
      calc
        A * scanFactorProd (scanNormFactorVal lev A z (Sum.inl η0))
            = A * ((coeffP lev e a (x 0) / A) *
                ∏ q : Fin m, (2 / coordH lev q.succ) *
                  tentV (coordH lev q.succ) (a q).val (x q.succ)) := by
              change A * scanFactorProd (scanNormFactorVal lev A
                ((fullScan lev e A).evalVec (crossInitState x))
                (Sum.inl (cellParity a))) = _
              rw [hp]
        _ = coeffP lev e a (x 0) *
              ∏ q : Fin m, (2 / coordH lev q.succ) *
                tentV (coordH lev q.succ) (a q).val (x q.succ) := by
              field_simp [ne_of_gt hA]
    · intro η _ hη
      have hzero := scanFactorProd_branch_ne_zero lev e he hA0 hx a ha
        (g := Sum.inl η) (by simpa using hη)
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ η0))
  have hright : (∑ η : Parity m, -A *
      scanFactorProd (scanNormFactorVal lev A z (Sum.inr η))) =
      -coeffN lev e a (x 0) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) := by
    rw [Finset.sum_eq_single η0]
    · have hp : scanFactorProd (scanNormFactorVal lev A
          ((fullScan lev e A).evalVec (crossInitState x))
          (Sum.inr (cellParity a))) =
          (coeffN lev e a (x 0) / A) *
            ∏ q : Fin m, (2 / coordH lev q.succ) *
              tentV (coordH lev q.succ) (a q).val (x q.succ) := hcur.2
      calc
        (-A) * scanFactorProd (scanNormFactorVal lev A z (Sum.inr η0))
            = (-A) * ((coeffN lev e a (x 0) / A) *
                ∏ q : Fin m, (2 / coordH lev q.succ) *
                  tentV (coordH lev q.succ) (a q).val (x q.succ)) := by
              change (-A) * scanFactorProd (scanNormFactorVal lev A
                ((fullScan lev e A).evalVec (crossInitState x))
                (Sum.inr (cellParity a))) = _
              rw [hp]
        _ = -coeffN lev e a (x 0) *
              ∏ q : Fin m, (2 / coordH lev q.succ) *
                tentV (coordH lev q.succ) (a q).val (x q.succ) := by
              field_simp [ne_of_gt hA]
    · intro η _ hη
      have hzero := scanFactorProd_branch_ne_zero lev e he hA0 hx a ha
        (g := Sum.inr η) (by simpa using hη)
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ η0))
  unfold scanReadoutVal
  rw [Fintype.sum_sum_type]
  simp only
  rw [hleft, hright]
  ring

/-- The normalized active-coordinate scanner readout at `x`. -/
noncomputable def crossDetailValue {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (x : Fin (m + 1) → ℝ) : ℝ :=
  scanReadoutVal lev A ((fullScan lev e A).evalVec (crossInitState x))

lemma crossDetailValue_strict {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A) (hA : 0 < A)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x) :
    crossDetailValue lev e A x =
      (2 / coordH lev 0) *
        (∑ a0 : InnerCell lev,
          e a a0 * tentV (coordH lev 0) a0.val (x 0)) *
        ∏ q : Fin m,
          (2 / coordH lev q.succ) *
            tentV (coordH lev q.succ) (a q).val (x q.succ) := by
  unfold crossDetailValue
  rw [scanReadoutVal_strict lev e he hA0 hA hx a ha,
    coeffP_sub_coeffN]


end Scan

end LipschitzNN
