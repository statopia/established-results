import BlockChain
import CenteredDifference
import Grid
import Product
import XAlpha

set_option maxHeartbeats 1000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

namespace Scan

/-- Parity/type of an outer multi-index in the multivariate cross-detail scanner. -/
abbrev Parity (m : ℕ) := Fin m → Bool

/-- Full scanner state: positive and negative coefficient states indexed by parity,
geometric states `(q, γ)` for the remaining coordinates, and the original coordinates. -/
abbrev CrossIdx (m : ℕ) :=
  Parity m ⊕ (Parity m ⊕ ((Fin m × Bool) ⊕ Fin (m + 1)))

noncomputable def idxP {m : ℕ} (η : Parity m) : CrossIdx m := Sum.inl η
noncomputable def idxN {m : ℕ} (η : Parity m) : CrossIdx m := Sum.inr (Sum.inl η)
noncomputable def idxY {m : ℕ} (q : Fin m) (γ : Bool) : CrossIdx m :=
  Sum.inr (Sum.inr (Sum.inl (q, γ)))
noncomputable def idxX {m : ℕ} (i : Fin (m + 1)) : CrossIdx m :=
  Sum.inr (Sum.inr (Sum.inr i))

noncomputable def getP {m : ℕ} (z : CrossIdx m → ℝ) (η : Parity m) : ℝ := z (idxP η)
noncomputable def getN {m : ℕ} (z : CrossIdx m → ℝ) (η : Parity m) : ℝ := z (idxN η)
noncomputable def getY {m : ℕ} (z : CrossIdx m → ℝ) (q : Fin m) (γ : Bool) : ℝ :=
  z (idxY q γ)
noncomputable def getX {m : ℕ} (z : CrossIdx m → ℝ) (i : Fin (m + 1)) : ℝ := z (idxX i)

/-- Coordinates `2,...,d` as ambient cross-scanner indices. -/
noncomputable def outerX {m : ℕ} (q : Fin m) : CrossIdx m := idxX q.succ

lemma outerX_injective {m : ℕ} : Function.Injective (outerX (m := m)) := by
  intro q r h
  have h' : q.succ = r.succ := by simpa [outerX, idxX] using h
  exact Fin.succ_injective _ h'

lemma outerX_ne_P {m : ℕ} (q : Fin m) (η : Parity m) :
    outerX q ≠ idxP η := by simp [outerX, idxX, idxP]

lemma outerX_ne_N {m : ℕ} (q : Fin m) (η : Parity m) :
    outerX q ≠ idxN η := by simp [outerX, idxX, idxN]

lemma outerX_ne_Y {m : ℕ} (q r : Fin m) (γ : Bool) :
    outerX q ≠ idxY r γ := by simp [outerX, idxX, idxY]

lemma outerX_ne_X0 {m : ℕ} (q : Fin m) : outerX q ≠ idxX 0 := by
  simp [outerX, idxX]

/-- Lexicographic enumeration of bounded cells.  The first coordinate is the
most significant one. -/
noncomputable def lexCells : (n : ℕ) → (K : Fin n → ℕ) →
    List ((i : Fin n) → Fin (K i))
  | 0, _ => [fun i => i.elim0]
  | m + 1, K =>
      (List.finRange (K 0)).flatMap fun a0 =>
        (lexCells m (fun i : Fin m => K i.succ)).map fun tail =>
          fun i => Fin.cases a0 tail i

noncomputable def crossInitState {m : ℕ} (x : Fin (m + 1) → ℝ) : CrossIdx m → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr i)) => x i

lemma crossInitState_nonneg {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ a, 0 ≤ crossInitState x a := by
  intro a
  rcases a with η | a
  · simp [crossInitState]
  · rcases a with η | a
    · simp [crossInitState]
    · rcases a with q | i
      · simp [crossInitState]
      · simpa [crossInitState] using hx i

noncomputable def crossInitLayer (m : ℕ) : ILayer (Fin (m + 1)) (CrossIdx m) where
  W := Matrix.of fun out inp =>
    match out with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr i)) => if i = inp then (1 : ℝ) else 0
  b := 0

lemma crossInitLayer_apply {m : ℕ} (x : Fin (m + 1) → ℝ) :
    (crossInitLayer m).apply x = crossInitState x := by
  ext out
  rcases out with η | out
  · simp [crossInitLayer, crossInitState, ILayer.apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
  · rcases out with η | out
    · simp [crossInitLayer, crossInitState, ILayer.apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
    · rcases out with q | i
      · simp [crossInitLayer, crossInitState, ILayer.apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply]
      · simp [crossInitLayer, crossInitState, ILayer.apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply]

lemma parity_eq_of_val_mod_two {K : ℕ} (a b : Fin K)
    (h : a.val % 2 = b.val % 2) : (decide (a.val % 2 = 1) : Bool) = decide (b.val % 2 = 1) := by
  simp [h]

lemma idxY_ne_outerX {m : ℕ} (q r : Fin m) (γ : Bool) :
    idxY (m := m) q γ ≠ outerX r := by
  simp [idxY, outerX, idxX]

lemma idxY_ne_idxP {m : ℕ} (q : Fin m) (γ : Bool) (η : Parity m) :
    idxY (m := m) q γ ≠ idxP η := by simp [idxY, idxP]

lemma idxY_ne_idxN {m : ℕ} (q : Fin m) (γ : Bool) (η : Parity m) :
    idxY (m := m) q γ ≠ idxN η := by simp [idxY, idxN]

lemma idxY_ne_idxY_other {m : ℕ} (q r : Fin m) (γ δ : Bool)
    (hqr : q ≠ r ∨ γ ≠ δ) : idxY (m := m) q γ ≠ idxY r δ := by
  rcases hqr with hqr | hγδ
  · intro h
    apply hqr
    have h' : (q, γ) = (r, δ) := by simpa [idxY] using h
    exact congrArg Prod.fst h'
  · intro h
    apply hγδ
    have h' : (q, γ) = (r, δ) := by simpa [idxY] using h
    exact congrArg Prod.snd h'

lemma idxY_eq_idxY {m : ℕ} {q r : Fin m} {γ δ : Bool}
    (h : idxY (m := m) q γ = idxY r δ) : q = r ∧ γ = δ := by
  have h' : (q, γ) = (r, δ) := by simpa [idxY] using h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

lemma idxX_ne_idxP {m : ℕ} (i : Fin (m + 1)) (η : Parity m) :
    idxX (m := m) i ≠ idxP η := by simp [idxX, idxP]

lemma idxX_ne_idxN {m : ℕ} (i : Fin (m + 1)) (η : Parity m) :
    idxX (m := m) i ≠ idxN η := by simp [idxX, idxN]

lemma idxX_ne_idxY {m : ℕ} (i : Fin (m + 1)) (q : Fin m) (γ : Bool) :
    idxX (m := m) i ≠ idxY q γ := by simp [idxX, idxY]

lemma idxX_injective {m : ℕ} : Function.Injective (idxX (m := m)) := by
  intro i j h
  simpa [idxX] using h

lemma idxX_ne_idxX_other {m : ℕ} (i j : Fin (m + 1)) (h : i ≠ j) :
    idxX (m := m) i ≠ idxX j :=
  fun hij => h (idxX_injective hij)

lemma idxP_ne_idxN {m : ℕ} (η θ : Parity m) : idxP (m := m) η ≠ idxN θ := by
  simp [idxP, idxN]

lemma splitTwoEquiv_symm_inl {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c) :
    (splitTwoEquiv s c hsc).symm (Sum.inl ()) = s := rfl

lemma splitTwoEquiv_symm_inr_inl {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c) :
    (splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inl ())) = c := rfl

lemma splitTwoEquiv_symm_inr_inr {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c)
    (r : {t : σ // t ≠ s ∧ t ≠ c}) :
    (splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inr r)) = r.val := rfl

lemma splitTwoEquiv_apply_eq_s {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c) :
    (splitTwoEquiv s c hsc) s = Sum.inl () := by
  have h := (splitTwoEquiv s c hsc).apply_symm_apply (Sum.inl ())
  simpa [splitTwoEquiv_symm_inl] using h

lemma splitTwoEquiv_apply_eq_c {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c) :
    (splitTwoEquiv s c hsc) c = Sum.inr (Sum.inl ()) := by
  have h := (splitTwoEquiv s c hsc).apply_symm_apply (Sum.inr (Sum.inl ()))
  simpa [splitTwoEquiv_symm_inr_inl] using h

lemma splitTwoEquiv_apply_of_ne {σ : Type} [DecidableEq σ] (s c u : σ) (hsc : s ≠ c)
    (hus : u ≠ s) (huc : u ≠ c) :
    (splitTwoEquiv s c hsc) u = Sum.inr (Sum.inr ⟨u, hus, huc⟩) := by
  have h := (splitTwoEquiv s c hsc).apply_symm_apply (Sum.inr (Sum.inr ⟨u, hus, huc⟩))
  simpa [splitTwoEquiv_symm_inr_inr] using h

lemma splitVecEquiv_symm_inl {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) :
    (splitVecEquiv s coords hinj hnot).symm (Sum.inl ()) = s := rfl

lemma splitVecEquiv_symm_inr_inl {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (i : ι) :
    (splitVecEquiv s coords hinj hnot).symm (Sum.inr (Sum.inl i)) = coords i := rfl

lemma splitVecEquiv_apply_eq_s {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) :
    (splitVecEquiv s coords hinj hnot) s = Sum.inl () := by
  have h := (splitVecEquiv s coords hinj hnot).apply_symm_apply (Sum.inl ())
  simpa [splitVecEquiv_symm_inl] using h

lemma splitVecEquiv_apply_eq_coord {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (i : ι) :
    (splitVecEquiv s coords hinj hnot) (coords i) = Sum.inr (Sum.inl i) := by
  have h := (splitVecEquiv s coords hinj hnot).apply_symm_apply (Sum.inr (Sum.inl i))
  simpa [splitVecEquiv_symm_inr_inl] using h

lemma splitVecEquiv_apply_of_not_mem {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (u : σ) (hus : u ≠ s)
    (hnotu : ∀ i, coords i ≠ u) :
    (splitVecEquiv s coords hinj hnot) u =
      Sum.inr (Sum.inr ⟨u, hus, hnotu⟩) := by
  unfold splitVecEquiv
  simp [hus, hnotu]

lemma splitMaskEquiv_symm_inl {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm (Sum.inl ()) = s := rfl

lemma splitMaskEquiv_symm_inr_inl {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm (Sum.inr (Sum.inl ())) = c := rfl

lemma splitMaskEquiv_symm_inr_inr_inl {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) (i : ι) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm (Sum.inr (Sum.inr (Sum.inl i))) =
      coords i := rfl

lemma splitMaskEquiv_symm_inr_inr_inr {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c)
    (r : {t : σ // t ≠ s ∧ t ≠ c ∧ ∀ i, coords i ≠ t}) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm
      (Sum.inr (Sum.inr (Sum.inr r))) = r.val := rfl

lemma splitMaskEquiv_apply_eq_s {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) s = Sum.inl () := by
  have h := (splitMaskEquiv s c hsc coords hinj hnotS hnotC).apply_symm_apply (Sum.inl ())
  simpa [splitMaskEquiv_symm_inl] using h

lemma splitMaskEquiv_apply_eq_c {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) c = Sum.inr (Sum.inl ()) := by
  have h := (splitMaskEquiv s c hsc coords hinj hnotS hnotC).apply_symm_apply
    (Sum.inr (Sum.inl ()))
  simpa [splitMaskEquiv_symm_inr_inl] using h

lemma splitMaskEquiv_apply_eq_coord {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) (i : ι) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) (coords i) =
      Sum.inr (Sum.inr (Sum.inl i)) := by
  have h := (splitMaskEquiv s c hsc coords hinj hnotS hnotC).apply_symm_apply
    (Sum.inr (Sum.inr (Sum.inl i)))
  simpa [splitMaskEquiv_symm_inr_inr_inl] using h

lemma splitMaskEquiv_apply_of_not_mem {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) (u : σ)
    (hus : u ≠ s) (huc : u ≠ c) (hnotu : ∀ i, coords i ≠ u) :
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) u =
      Sum.inr (Sum.inr (Sum.inr ⟨u, hus, huc, hnotu⟩)) := by
  unfold splitMaskEquiv
  simp [hus, huc, hnotu]

/-- Embedded one-state tent update on an ambient cross-detail state. -/
noncomputable def tentSig {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : SigBlock (CrossIdx d) := by
  classical
  let R : Type := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  exact {
    μ := MaxHidden (Unit ⊕ R)
    iμ := inferInstance
    block := embedBlock (splitTwoEquiv s c hsc) (tentBlock (α := R) c0 t h) }

lemma tentSig_eval {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c) (c0 t h : ℝ)
    (x : CrossIdx d → ℝ) (hx : ∀ u, 0 ≤ x u) (hc0 : 0 ≤ c0) :
    (tentSig s c hsc c0 t h).evalVec x =
      Function.update x s (max (x s)
        (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0))) := by
  classical
  let R : Type := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let e := splitTwoEquiv s c hsc
  let loc : MaxMid R → ℝ :=
    Sum.elim (fun _ : Unit => x s) (Sum.elim (fun _ : Unit => x c) (fun r => x r.val))
  have hlocal : (fun a : MaxMid R => x (e.symm a)) = loc := by
    funext a
    rcases a with u | a
    · rcases u with ⟨⟩
      change x ((splitTwoEquiv s c hsc).symm (Sum.inl ())) = x s
      rw [splitTwoEquiv_symm_inl]
    · rcases a with u | r
      · rcases u with ⟨⟩
        change x ((splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inl ()))) = x c
        rw [splitTwoEquiv_symm_inr_inl]
      · change x ((splitTwoEquiv s c hsc).symm (Sum.inr (Sum.inr r))) = x r.val
        rw [splitTwoEquiv_symm_inr_inr]
  have hbase := (tentBlock_eval (α := R) c0 t h (x s) (x c) (fun r => x r.val)
    (hx s) (hx c) hc0 (fun r => hx r.val))
  have heval_local :
      (tentBlock (α := R) c0 t h).evalVec (fun a => x (e.symm a)) =
        Sum.elim
          (fun _ : Unit => max (x s) (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0)))
          (Sum.elim (fun _ : Unit => x c) (fun r => x r.val)) := by
    rw [hlocal, hbase]
  funext u
  unfold SigBlock.evalVec
  change IActBlock.evalVec (embedBlock e (tentBlock (α := R) c0 t h)) x u = _
  rw [evalVec_embedBlock e (tentBlock (α := R) c0 t h) x hx]
  change (tentBlock (α := R) c0 t h).evalVec (fun a => x (e.symm a)) (e u) = _
  rw [heval_local]
  by_cases hus : u = s
  · rw [hus, splitTwoEquiv_apply_eq_s s c hsc]
    simp [Sum.elim, Function.update]
  · by_cases huc : u = c
    · rw [huc, splitTwoEquiv_apply_eq_c s c hsc]
      simp [Sum.elim, Function.update, hsc.symm]
    · rw [splitTwoEquiv_apply_of_ne s c u hsc hus huc]
      simp [Sum.elim, Function.update, hus]

lemma tentSig_nonneg {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c) (c0 t h : ℝ)
    (x : CrossIdx d → ℝ) (hx : ∀ u, 0 ≤ x u) (hc0 : 0 ≤ c0) :
    ∀ u, 0 ≤ (tentSig s c hsc c0 t h).evalVec x u := by
  intro u
  rw [tentSig_eval s c hsc c0 t h x hx hc0]
  by_cases hu : u = s
  · rw [hu]
    simp only [Function.update_self]
    exact (hx s).trans (le_max_left _ _)
  · simp [Function.update, hu, hx u]

lemma tentSig_range {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c) (c0 t h B : ℝ)
    (x : CrossIdx d → ℝ) (hx : ∀ u, 0 ≤ x u) (hxB : ∀ u, x u ≤ B)
    (hc0 : 0 ≤ c0) (hh : 0 ≤ h) (hch : c0 * h / 2 ≤ B) :
    ∀ u, (tentSig s c hsc c0 t h).evalVec x u ≤ B := by
  intro u
  rw [tentSig_eval s c hsc c0 t h x hx hc0]
  by_cases hu : u = s
  · rw [hu]
    simp only [Function.update_self]
    apply max_le (hxB s)
    have h1 : 0 ≤ max (x c - t) 0 := le_max_right _ _
    have h2 : 0 ≤ max (t - x c) 0 := le_max_right _ _
    have htau : h / 2 - max (x c - t) 0 - max (t - x c) 0 ≤ h / 2 := by linarith
    have hm : c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0) ≤ c0 * (h / 2) :=
      mul_le_mul_of_nonneg_left htau hc0
    have hch' : c0 * (h / 2) = c0 * h / 2 := by ring
    linarith
  · simpa [Function.update, hu] using hxB u

noncomputable def vecResetSig {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) : SigBlock (CrossIdx m) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  exact {
    μ := MaxHidden (ι ⊕ Rest)
    iμ := inferInstance
    block := embedBlock (splitVecEquiv s coords hinj hnot)
      (vecResetBlock (ι := ι) (α := Rest) R β) }

lemma vecResetSig_eval {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ)
    (x : CrossIdx m → ℝ) (hx : ∀ u, 0 ≤ x u) :
    (vecResetSig s coords hinj hnot R β).evalVec x =
      Function.update x s
        (min (x s) (∑ i, R i * max (β i - x (coords i)) 0)) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let e := splitVecEquiv s coords hinj hnot
  let loc : VecState ι Rest → ℝ :=
    Sum.elim (fun _ : Unit => x s)
      (Sum.elim (fun i => x (coords i)) (fun r => x r.val))
  have hlocal : (fun a : VecState ι Rest => x (e.symm a)) = loc := by
    funext a
    rcases a with u | a
    · rcases u with ⟨⟩
      change x ((splitVecEquiv s coords hinj hnot).symm (Sum.inl ())) = x s
      rw [splitVecEquiv_symm_inl]
    · rcases a with i | r
      · change x ((splitVecEquiv s coords hinj hnot).symm (Sum.inr (Sum.inl i))) =
          x (coords i)
        rw [splitVecEquiv_symm_inr_inl]
      · change x ((splitVecEquiv s coords hinj hnot).symm (Sum.inr (Sum.inr r))) = x r.val
        rfl
  have hbase := vecResetBlock_eval (ι := ι) (α := Rest) R β (x s)
    (fun i => x (coords i)) (fun r => x r.val) (hx s)
    (fun i => hx (coords i)) (fun r => hx r.val)
  have heval_local :
      (vecResetBlock (ι := ι) (α := Rest) R β).evalVec (fun a => x (e.symm a)) =
        Sum.elim
          (fun _ : Unit => min (x s) (∑ i, R i * max (β i - x (coords i)) 0))
          (Sum.elim (fun i => x (coords i)) (fun r => x r.val)) := by
    rw [hlocal, hbase]
  funext u
  unfold SigBlock.evalVec
  change IActBlock.evalVec (embedBlock e (vecResetBlock (ι := ι) (α := Rest) R β)) x u = _
  rw [evalVec_embedBlock e (vecResetBlock (ι := ι) (α := Rest) R β) x hx]
  change (vecResetBlock (ι := ι) (α := Rest) R β).evalVec
    (fun a => x (e.symm a)) (e u) = _
  rw [heval_local]
  by_cases hus : u = s
  · subst hus
    rw [splitVecEquiv_apply_eq_s]
    simp [Sum.elim, Function.update]
  · by_cases hmem : ∃ i, coords i = u
    · obtain ⟨i, rfl⟩ := hmem
      rw [splitVecEquiv_apply_eq_coord]
      simp [Sum.elim, Function.update, hnot i]
    · have hnotu : ∀ i, coords i ≠ u := by
        intro i hi; exact hmem ⟨i, hi⟩
      rw [splitVecEquiv_apply_of_not_mem s coords hinj hnot u hus hnotu]
      simp [Sum.elim, Function.update, hus]

noncomputable def maskedSig {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    SigBlock (CrossIdx m) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  exact {
    μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
    iμ := inferInstance
    block := embedBlock (splitMaskEquiv s c hsc coords hinj hnotS hnotC)
      (maskedBlock (ι := ι) (α := Rest) c0 t h M β) }

lemma maskedSig_eval {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ)
    (x : CrossIdx m → ℝ) (hx : ∀ u, 0 ≤ x u) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).evalVec x =
      Function.update x s
        (max (x s)
          (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0) -
            ∑ i, M i * max (β i - x (coords i)) 0)) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let e := splitMaskEquiv s c hsc coords hinj hnotS hnotC
  let loc : MaxMid (ι ⊕ Rest) → ℝ :=
    Sum.elim (fun _ : Unit => x s)
      (Sum.elim (fun _ : Unit => x c)
        (Sum.elim (fun i => x (coords i)) (fun r => x r.val)))
  have hlocal : (fun a : MaxMid (ι ⊕ Rest) => x (e.symm a)) = loc := by
    funext a
    rcases a with u | a
    · rcases u with ⟨⟩
      change x ((splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm (Sum.inl ())) = x s
      rw [splitMaskEquiv_symm_inl]
    · rcases a with u | a
      · rcases u with ⟨⟩
        change x ((splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm
          (Sum.inr (Sum.inl ()))) = x c
        rw [splitMaskEquiv_symm_inr_inl]
      · rcases a with i | r
        · change x ((splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm
            (Sum.inr (Sum.inr (Sum.inl i)))) = x (coords i)
          rw [splitMaskEquiv_symm_inr_inr_inl]
        · change x ((splitMaskEquiv s c hsc coords hinj hnotS hnotC).symm
            (Sum.inr (Sum.inr (Sum.inr r)))) = x r.val
          rw [splitMaskEquiv_symm_inr_inr_inr]
  have hbase := maskedBlock_eval (ι := ι) (α := Rest) c0 t h M β
    (x s) (x c) (fun i => x (coords i)) (fun r => x r.val)
    (hx s) (hx c) (fun i => hx (coords i)) (fun r => hx r.val)
  have heval_local :
      (maskedBlock (ι := ι) (α := Rest) c0 t h M β).evalVec
          (fun a => x (e.symm a)) =
        Sum.elim
          (fun _ : Unit => max (x s)
            (c0 * (h / 2 - max (x c - t) 0 - max (t - x c) 0) -
              ∑ i, M i * max (β i - x (coords i)) 0))
          (Sum.elim (fun _ : Unit => x c)
            (Sum.elim (fun i => x (coords i)) (fun r => x r.val))) := by
    rw [hlocal, hbase]
  funext u
  unfold SigBlock.evalVec
  change IActBlock.evalVec
    (embedBlock e (maskedBlock (ι := ι) (α := Rest) c0 t h M β)) x u = _
  rw [evalVec_embedBlock e (maskedBlock (ι := ι) (α := Rest) c0 t h M β) x hx]
  change (maskedBlock (ι := ι) (α := Rest) c0 t h M β).evalVec
    (fun a => x (e.symm a)) (e u) = _
  rw [heval_local]
  by_cases hus : u = s
  · subst hus
    rw [splitMaskEquiv_apply_eq_s]
    simp [Sum.elim, Function.update]
  · by_cases huc : u = c
    · subst huc
      rw [splitMaskEquiv_apply_eq_c]
      simp [Sum.elim, Function.update, hus]
    · by_cases hmem : ∃ i, coords i = u
      · obtain ⟨i, rfl⟩ := hmem
        rw [splitMaskEquiv_apply_eq_coord]
        simp [Sum.elim, Function.update, hnotS i]
      · have hnotu : ∀ i, coords i ≠ u := by
          intro i hi; exact hmem ⟨i, hi⟩
        rw [splitMaskEquiv_apply_of_not_mem s c hsc coords hinj hnotS hnotC u hus huc hnotu]
        simp [Sum.elim, Function.update, hus]

lemma SigBlock.outAllAdmissible_of_iActBlock {S μ : Type} [Fintype S] [Fintype μ]
    (iμ : Fintype μ) (B : @IActBlock S inferInstance μ iμ S)
    (hB : @iAdmissibleSets μ S inferInstance B.out = Finset.univ) :
    (⟨μ, iμ, B⟩ : SigBlock S).outAllAdmissible := by
  classical
  change @iAdmissibleSets μ S inferInstance B.out = Finset.univ
  exact hB

lemma embedBlock_outAllAdmissible {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A)
    (hB : iAdmissibleSets B.out = Finset.univ) :
    iAdmissibleSets (embedBlock e B).out = Finset.univ := by
  classical
  have hAdm : IAdmissible B.out Finset.univ := by
    rw [← mem_iAdmissibleSets]
    rw [hB]
    exact Finset.mem_univ _
  have hNo : ∀ i j, i ≠ j → ¬ (B.out.W i = -B.out.W j ∧ B.out.b i = -B.out.b j) := by
    intro i j hij
    exact hAdm i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hNoComp := noOppositeRows_imp_comp_perm e B.out hNo
  simpa [embedBlock] using noOppositeRows_iAdmissibleSets _ hNoComp

lemma SigBlock.outAllAdmissible_embed {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (B : SigBlock A)
    (hB : B.outAllAdmissible) : (SigBlock.embed e B).outAllAdmissible := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  have hB' : iAdmissibleSets BA.out = Finset.univ := by
    simpa [SigBlock.outAllAdmissible, SigBlock] using hB
  have he := embedBlock_outAllAdmissible e BA hB'
  simpa [SigBlock.outAllAdmissible, SigBlock.embed] using he

lemma tentSig_outAllAdmissible {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : (tentSig s c hsc c0 t h).outAllAdmissible := by
  classical
  let R : Type := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let B : SigBlock (MaxMid R) :=
    { μ := MaxHidden (Unit ⊕ R)
      iμ := inferInstance
      block := tentBlock (α := R) c0 t h }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, tentBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ R))
  have h := SigBlock.outAllAdmissible_embed (splitTwoEquiv s c hsc) B hB
  simpa [tentSig, B, R] using h

lemma vecResetSig_outAllAdmissible {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).outAllAdmissible := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let B : SigBlock (VecState ι Rest) :=
    { μ := MaxHidden (ι ⊕ Rest)
      iμ := inferInstance
      block := vecResetBlock (ι := ι) (α := Rest) R β }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, vecResetBlock] using (iMaxMinLayer2_iAdmissibleSets (-1 : ℝ) (ι ⊕ Rest))
  have h := SigBlock.outAllAdmissible_embed (splitVecEquiv s coords hinj hnot) B hB
  simpa [vecResetSig, B, Rest] using h

lemma maskedSig_outAllAdmissible {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).outAllAdmissible := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let B : SigBlock (MaxMid (ι ⊕ Rest)) :=
    { μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
      iμ := inferInstance
      block := maskedBlock (ι := ι) (α := Rest) c0 t h M β }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, maskedBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ (ι ⊕ Rest)))
  have h := SigBlock.outAllAdmissible_embed
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) B hB
  simpa [maskedSig, B, Rest] using h

lemma tentSig_splitFactor_le {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) (prev : Finset (Finset (CrossIdx d))) (hprev : prev.Nonempty) :
    (tentSig s c hsc c0 t h).splitFactor prev hprev ≤ Real.sqrt (1 + c0 ^ 2) := by
  classical
  let R : Type := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let B : SigBlock (MaxMid R) :=
    { μ := MaxHidden (Unit ⊕ R)
      iμ := inferInstance
      block := tentBlock (α := R) c0 t h }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, tentBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ R))
  have hle := SigBlock.splitFactor_embed_le (splitTwoEquiv s c hsc) B hB prev hprev
  have hg : B.splitFactor (Finset.univ : Finset (Finset (MaxMid R)))
      ⟨∅, Finset.mem_univ _⟩ ≤ Real.sqrt (1 + c0 ^ 2) := by
    simpa [B, SigBlock.splitFactor] using
      (tentBlock_splitFactor_le (α := R) c0 t h
        (Finset.univ : Finset (Finset (MaxMid R))) ⟨∅, Finset.mem_univ _⟩)
  have heq : (tentSig s c hsc c0 t h).splitFactor prev hprev =
      (SigBlock.embed (splitTwoEquiv s c hsc) B).splitFactor prev hprev := by
    rfl
  rw [heq]
  exact hle.trans hg

lemma vecResetSig_splitFactor_le {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (vecResetSig s coords hinj hnot R β).splitFactor prev hprev ≤
      Real.sqrt (1 + (Rstar R) ^ 2) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let B : SigBlock (VecState ι Rest) :=
    { μ := MaxHidden (ι ⊕ Rest)
      iμ := inferInstance
      block := vecResetBlock (ι := ι) (α := Rest) R β }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, vecResetBlock] using (iMaxMinLayer2_iAdmissibleSets (-1 : ℝ) (ι ⊕ Rest))
  have hle := SigBlock.splitFactor_embed_le (splitVecEquiv s coords hinj hnot) B hB prev hprev
  have hg : B.splitFactor
      (@Finset.univ (Finset (Unit ⊕ (ι ⊕ Rest)))
        (@Finset.fintype (Unit ⊕ (ι ⊕ Rest)) inferInstance))
      ⟨∅, @Finset.mem_univ _ (@Finset.fintype (Unit ⊕ (ι ⊕ Rest)) inferInstance) ∅⟩ ≤
        Real.sqrt (1 + (Rstar R) ^ 2) := by
    let U : Finset (Finset (Unit ⊕ (ι ⊕ Rest))) :=
      @Finset.univ (Finset (Unit ⊕ (ι ⊕ Rest)))
        (@Finset.fintype (Unit ⊕ (ι ⊕ Rest)) inferInstance)
    have hU : U.Nonempty :=
      ⟨∅, @Finset.mem_univ _ (@Finset.fintype (Unit ⊕ (ι ⊕ Rest)) inferInstance) ∅⟩
    have hraw :=
      (vecResetBlock_splitFactor_le (ι := ι) (α := Rest) R β
        U hU)
    simpa [B, U, SigBlock.splitFactor] using hraw
  have heq : (vecResetSig s coords hinj hnot R β).splitFactor prev hprev =
      (SigBlock.embed (splitVecEquiv s coords hinj hnot) B).splitFactor prev hprev := by
    rfl
  rw [heq]
  exact hle.trans hg

lemma maskedSig_splitFactor_le {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).splitFactor prev hprev ≤
      Real.sqrt (1 + c0 ^ 2 + ∑ i, (M i) ^ 2) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let B : SigBlock (MaxMid (ι ⊕ Rest)) :=
    { μ := MaxHidden (Unit ⊕ (ι ⊕ Rest))
      iμ := inferInstance
      block := maskedBlock (ι := ι) (α := Rest) c0 t h M β }
  have hB : B.outAllAdmissible := by
    apply SigBlock.outAllAdmissible_of_iActBlock
    simpa [B, maskedBlock] using (iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ (ι ⊕ Rest)))
  have hle := SigBlock.splitFactor_embed_le
    (splitMaskEquiv s c hsc coords hinj hnotS hnotC) B hB prev hprev
  have hg : B.splitFactor (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest))))
      ⟨∅, Finset.mem_univ _⟩ ≤ Real.sqrt (1 + c0 ^ 2 + ∑ i, (M i) ^ 2) := by
    have hraw := maskedBlock_splitFactor_le (ι := ι) (α := Rest) c0 t h M β
      (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest)))) ⟨∅, Finset.mem_univ _⟩
    have hsquare : (1 : ℝ) + (MaskR c0 M) ^ 2 = 1 + c0 ^ 2 + ∑ i, (M i) ^ 2 := by
      rw [MaskR_sq]
      ring
    rw [hsquare] at hraw
    simpa [B, SigBlock.splitFactor] using hraw
  have heq : (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).splitFactor prev hprev =
      (SigBlock.embed (splitMaskEquiv s c hsc coords hinj hnotS hnotC) B).splitFactor
        prev hprev := by
    rfl
  rw [heq]
  exact hle.trans hg

/-! ## Identity blocks and the one-dimensional diagonal tent -/

noncomputable def idSig (S : Type) [Fintype S] [DecidableEq S] : SigBlock S :=
  { μ := S
    iμ := inferInstance
    block := identityActBlock S }

@[simp] lemma idSig_evalVec (S : Type) [Fintype S] [DecidableEq S] (x : S → ℝ) :
    (idSig S).evalVec x = x := by
  simp [idSig, SigBlock.evalVec, evalVec_identityActBlock]

@[simp] lemma idSig_depth (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).depth = 0 := rfl

@[simp] lemma idSig_width (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).width = Fintype.card S := rfl

@[simp] lemma idSig_normProd (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).normProd = 1 := by
  simp [idSig, SigBlock.normProd, normProd_identityActBlock]

noncomputable def tentMid (h : ℝ) (a : ℕ) : ℝ :=
  ((a : ℝ) + (1 / 2 : ℝ)) * h

noncomputable def tentRaw (h : ℝ) (a : ℕ) (z : ℝ) : ℝ :=
  h / 2 - max (z - tentMid h a) 0 - max (tentMid h a - z) 0

noncomputable def tentV (h : ℝ) (a : ℕ) (z : ℝ) : ℝ :=
  max (tentRaw h a z) 0

lemma tentRaw_le_half (h : ℝ) (a : ℕ) (z : ℝ) :
    tentRaw h a z ≤ h / 2 := by
  unfold tentRaw
  have h1 : 0 ≤ max (z - tentMid h a) 0 := le_max_right _ _
  have h2 : 0 ≤ max (tentMid h a - z) 0 := le_max_right _ _
  linarith

lemma tentV_nonneg (h : ℝ) (a : ℕ) (z : ℝ) : 0 ≤ tentV h a z :=
  le_max_right _ _

lemma tentV_le_half {h : ℝ} (hh : 0 ≤ h) (a : ℕ) (z : ℝ) :
    tentV h a z ≤ h / 2 := by
  unfold tentV
  exact max_le (tentRaw_le_half h a z) (by linarith)

lemma tentRaw_nonpos_of_le {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : z ≤ (a : ℝ) * h) : tentRaw h a z ≤ 0 := by
  have hmid : tentMid h a - z ≥ h / 2 := by
    unfold tentMid
    nlinarith
  have hm : max (z - tentMid h a) 0 ≥ 0 := le_max_right _ _
  have hm2 : max (tentMid h a - z) 0 ≥ h / 2 := le_max_of_le_left hmid
  unfold tentRaw
  linarith

lemma tentRaw_nonpos_of_ge {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : ((a : ℝ) + 1) * h ≤ z) : tentRaw h a z ≤ 0 := by
  have hmid : z - tentMid h a ≥ h / 2 := by
    unfold tentMid
    nlinarith
  have hm : max (z - tentMid h a) 0 ≥ h / 2 := le_max_of_le_left hmid
  have hm2 : max (tentMid h a - z) 0 ≥ 0 := le_max_right _ _
  unfold tentRaw
  linarith

lemma tentRaw_nonneg_of_between {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz0 : (a : ℝ) * h ≤ z) (hz1 : z ≤ ((a : ℝ) + 1) * h) :
    0 ≤ tentRaw h a z := by
  unfold tentRaw
  by_cases hzc : z ≤ tentMid h a
  · have hleft : z - tentMid h a ≤ 0 := sub_nonpos.mpr hzc
    have hmax1 : max (z - tentMid h a) 0 = 0 := max_eq_right hleft
    have hdist : tentMid h a - z ≤ h / 2 := by
      unfold tentMid
      nlinarith
    have hmax2 : max (tentMid h a - z) 0 = tentMid h a - z := max_eq_left (sub_nonneg.mpr hzc)
    rw [hmax1, hmax2]
    linarith
  · have hzc' : tentMid h a ≤ z := le_of_not_ge hzc
    have hright : tentMid h a - z ≤ 0 := sub_nonpos.mpr hzc'
    have hmax2 : max (tentMid h a - z) 0 = 0 := max_eq_right hright
    have hdist : z - tentMid h a ≤ h / 2 := by
      unfold tentMid
      nlinarith
    have hmax1 : max (z - tentMid h a) 0 = z - tentMid h a := max_eq_left (sub_nonneg.mpr hzc')
    rw [hmax1, hmax2]
    linarith

lemma tentV_eq_raw_of_between {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz0 : (a : ℝ) * h ≤ z) (hz1 : z ≤ ((a : ℝ) + 1) * h) :
    tentV h a z = tentRaw h a z := by
  unfold tentV
  exact max_eq_left (tentRaw_nonneg_of_between hh a hz0 hz1)

lemma tentV_eq_zero_of_le {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : z ≤ (a : ℝ) * h) : tentV h a z = 0 := by
  unfold tentV
  exact max_eq_right (tentRaw_nonpos_of_le hh a hz)

lemma tentV_eq_zero_of_ge {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : ((a : ℝ) + 1) * h ≤ z) : tentV h a z = 0 := by
  unfold tentV
  exact max_eq_right (tentRaw_nonpos_of_ge hh a hz)

lemma sum_tentV_parity_le_half {h : ℝ} (hh : 0 ≤ h) (N γ : ℕ) (z : ℝ) :
    (∑ a ∈ Finset.range N, if a % 2 = γ then tentV h a z else 0) ≤ h / 2 := by
  induction N with
  | zero => simp; linarith
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hpar : N % 2 = γ
      · rw [if_pos hpar]
        by_cases hzlt : z < (N : ℝ) * h
        · have hVN : tentV h N z = 0 := by
            apply tentV_eq_zero_of_le hh
            linarith
          rw [hVN, add_zero]
          exact ih
        · have hzge : (N : ℝ) * h ≤ z := le_of_not_gt hzlt
          by_cases hzhi : z ≤ ((N : ℝ) + 1) * h
          · have hsumzero : (∑ a ∈ Finset.range N, if a % 2 = γ then tentV h a z else 0) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro a ha
              have haN : a < N := Finset.mem_range.mp ha
              have hle : ((a : ℝ) + 1) * h ≤ (N : ℝ) * h := by
                have ha1 : a + 1 ≤ N := by omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha1) hh
              have hvz : tentV h a z = 0 :=
                tentV_eq_zero_of_ge hh a (hle.trans hzge)
              by_cases hp : a % 2 = γ <;> simp [hp, hvz]
            rw [hsumzero, zero_add]
            have hVeq := tentV_eq_raw_of_between hh N hzge hzhi
            rw [hVeq]
            exact tentRaw_le_half h N z
          · have hzge2 : ((N : ℝ) + 1) * h ≤ z := le_of_not_ge hzhi
            have hVN : tentV h N z = 0 := tentV_eq_zero_of_ge hh N hzge2
            rw [hVN, add_zero]
            exact ih
      · rw [if_neg hpar, add_zero]
        exact ih

lemma tent_sqrt_max_update {h : ℝ} (hh : 0 ≤ h) (N γ : ℕ) (z : ℝ)
    (hpar : N % 2 = γ) :
    max (Real.sqrt h * (∑ a ∈ Finset.range N,
        if a % 2 = γ then tentV h a z else 0))
      (Real.sqrt h * tentRaw h N z) =
    Real.sqrt h * (∑ a ∈ Finset.range (N + 1),
        if a % 2 = γ then tentV h a z else 0) := by
  rw [Finset.sum_range_succ, if_pos hpar]
  by_cases hzlt : z < (N : ℝ) * h
  · have hVN : tentV h N z = 0 := by
      apply tentV_eq_zero_of_le hh (z := z)
      linarith
    rw [hVN, add_zero]
    have hraw : tentRaw h N z ≤ 0 := tentRaw_nonpos_of_le hh N (le_of_lt hzlt)
    have hsraw : Real.sqrt h * tentRaw h N z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hraw
    have hsum : 0 ≤ Real.sqrt h * (∑ a ∈ Finset.range N,
        if a % 2 = γ then tentV h a z else 0) := by
      refine mul_nonneg (Real.sqrt_nonneg _) ?_
      exact Finset.sum_nonneg (fun a ha => by
        by_cases hp : a % 2 = γ
        · simp [hp, tentV_nonneg]
        · simp [hp])
    exact max_eq_left (hsraw.trans hsum)
  · have hzge : (N : ℝ) * h ≤ z := le_of_not_gt hzlt
    by_cases hzhi : z ≤ ((N : ℝ) + 1) * h
    · have hsumzero : (∑ a ∈ Finset.range N,
          if a % 2 = γ then tentV h a z else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro a ha
        have haN : a < N := Finset.mem_range.mp ha
        have hle : ((a : ℝ) + 1) * h ≤ (N : ℝ) * h := by
          have ha1 : a + 1 ≤ N := by omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha1) hh
        have hvz : tentV h a z = 0 :=
          tentV_eq_zero_of_ge hh a (hle.trans hzge)
        by_cases hp : a % 2 = γ <;> simp [hp, hvz]
      rw [hsumzero, mul_zero]
      have hVeq := tentV_eq_raw_of_between hh N hzge hzhi
      rw [hVeq]
      rw [max_eq_right ?_]
      · ring
      · exact mul_nonneg (Real.sqrt_nonneg _) (tentRaw_nonneg_of_between hh N hzge hzhi)
    · have hzge2 : ((N : ℝ) + 1) * h ≤ z := le_of_not_ge hzhi
      have hVN : tentV h N z = 0 := tentV_eq_zero_of_ge hh N hzge2
      rw [hVN, add_zero]
      have hraw : tentRaw h N z ≤ 0 := tentRaw_nonpos_of_ge hh N hzge2
      have hsraw : Real.sqrt h * tentRaw h N z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hraw
      have hsum : 0 ≤ Real.sqrt h * (∑ a ∈ Finset.range N,
          if a % 2 = γ then tentV h a z else 0) := by
        refine mul_nonneg (Real.sqrt_nonneg _) ?_
        exact Finset.sum_nonneg (fun a ha => by
          by_cases hp : a % 2 = γ
          · simp [hp, tentV_nonneg]
          · simp [hp])
      exact max_eq_left (hsraw.trans hsum)

noncomputable def coordH {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) : ℝ :=
  ((2 : ℝ) ^ lev i)⁻¹

lemma coordH_pos {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) : 0 < coordH lev i := by
  unfold coordH
  positivity

lemma coordH_nonneg {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) : 0 ≤ coordH lev i :=
  (coordH_pos lev i).le

lemma coordH_le_one {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) : coordH lev i ≤ 1 := by
  unfold coordH
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

noncomputable def geomStep {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : SigBlock (CrossIdx m) :=
  let γ : Bool := decide (a.val % 2 = 1)
  tentSig (idxY q γ) (outerX q) (idxY_ne_outerX q q γ)
    (Real.sqrt (coordH lev q.succ)) (tentMid (coordH lev q.succ) a.val)
    (coordH lev q.succ)

lemma geomStep_eval {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) (x : CrossIdx m → ℝ) (hx : ∀ u, 0 ≤ x u) :
    (geomStep lev q a).evalVec x =
      Function.update x (idxY q (decide (a.val % 2 = 1)))
        (max (x (idxY q (decide (a.val % 2 = 1))))
          (Real.sqrt (coordH lev q.succ) *
            tentRaw (coordH lev q.succ) a.val (x (outerX q)))) := by
  unfold geomStep
  rw [tentSig_eval _ _ _ _ _ _ x hx (Real.sqrt_nonneg _)]
  rfl

lemma geomStep_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) (x : CrossIdx m → ℝ) (hx : ∀ u, 0 ≤ x u) :
    ∀ u, 0 ≤ (geomStep lev q a).evalVec x u :=
  tentSig_nonneg _ _ _ _ _ _ x hx (Real.sqrt_nonneg _)

noncomputable def geomRun {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → N ≤ 2 ^ lev q.succ → SigBlock (CrossIdx m)
  | 0, _ => idSig (CrossIdx m)
  | N + 1, h =>
      (geomRun lev q N (Nat.le_of_succ_le h)).chain
        (geomStep lev q ⟨N, Nat.lt_of_succ_le h⟩)

lemma geomRun_eval {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) → (x : CrossIdx m → ℝ) →
    (∀ u, 0 ≤ x u) →
    x (idxY q false) = 0 → x (idxY q true) = 0 →
    let z := (geomRun lev q N hN).evalVec x
    (∀ u, 0 ≤ z u) ∧
    (∀ γ : Bool, z (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ a ∈ Finset.range N,
          if decide (a % 2 = 1) = γ then
            tentV (coordH lev q.succ) a (x (outerX q)) else 0)) ∧
    (∀ u, u ≠ idxY q false → u ≠ idxY q true → z u = x u)
  | 0, _, x, hx, hx0, hx1 => by
      have hz : (geomRun lev q 0 (Nat.zero_le _)).evalVec x = x := by
        change (idSig (CrossIdx m)).evalVec x = x
        exact idSig_evalVec (CrossIdx m) x
      refine ⟨?_, ?_, ?_⟩
      · intro u
        rw [hz]
        exact hx u
      · intro γ
        cases γ
        · simp [hz, hx0]
        · simp [hz, hx1]
      · intro u _ _
        rw [hz]
  | N + 1, hN, x, hx, hx0, hx1 => by
      let A := geomRun lev q N (Nat.le_of_succ_le hN)
      let y := A.evalVec x
      let B := geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩
      have hA := geomRun_eval lev q N (Nat.le_of_succ_le hN) x hx hx0 hx1
      have hy_nonneg : ∀ u, 0 ≤ y u := hA.1
      have hchain : (geomRun lev q (N + 1) hN).evalVec x = B.evalVec y := by
        simp [geomRun, A, B, y]
        exact SigBlock.evalVec_chain A B x hy_nonneg
      have hBnonneg := geomStep_nonneg lev q ⟨N, Nat.lt_of_succ_le hN⟩ y hy_nonneg
      have hBpres : ∀ u, u ≠ idxY q (decide (N % 2 = 1)) →
          (B.evalVec y) u = y u := by
        intro u hu
        rw [geomStep_eval lev q ⟨N, Nat.lt_of_succ_le hN⟩ y hy_nonneg]
        simp [Function.update, hu]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        rw [hchain]
        exact hBnonneg u
      · intro γ
        rw [hchain]
        by_cases hpar : decide (N % 2 = 1) = γ
        · rw [geomStep_eval lev q ⟨N, Nat.lt_of_succ_le hN⟩ y hy_nonneg]
          rw [hpar]
          simp only [Function.update_self]
          have hyY : y (idxY q γ) =
              Real.sqrt (coordH lev q.succ) *
                (∑ a ∈ Finset.range N,
                  if decide (a % 2 = 1) = γ then
                    tentV (coordH lev q.succ) a (x (outerX q)) else 0) := hA.2.1 γ
          have hyX : y (outerX q) = x (outerX q) :=
            hA.2.2 (outerX q) (Ne.symm (idxY_ne_outerX q q false))
              (Ne.symm (idxY_ne_outerX q q true))
          rw [hyY, hyX]
          cases γ
          · have hparN : N % 2 = 0 := by
              have : ¬ (N % 2 = 1) := by simpa using hpar
              omega
            have hmax := tent_sqrt_max_update (coordH_nonneg lev q.succ) N 0
              (x (outerX q)) hparN
            simpa [hpar, hparN] using hmax
          · have hparN : N % 2 = 1 := by simpa using hpar
            have hmax := tent_sqrt_max_update (coordH_nonneg lev q.succ) N 1
              (x (outerX q)) hparN
            simpa [hpar, hparN] using hmax
        · have hNpar : decide (N % 2 = 1) ≠ γ := hpar
          have hpres : (B.evalVec y) (idxY q γ) = y (idxY q γ) := by
            apply hBpres
            intro hEq
            apply hNpar
            exact ((idxY_eq_idxY hEq).2).symm
          rw [hpres]
          have hyY : y (idxY q γ) =
              Real.sqrt (coordH lev q.succ) *
                (∑ a ∈ Finset.range N,
                  if decide (a % 2 = 1) = γ then
                    tentV (coordH lev q.succ) a (x (outerX q)) else 0) := by
            simpa [A, y] using hA.2.1 γ
          rw [hyY]
          congr 1
          rw [Finset.sum_range_succ, if_neg hNpar, add_zero]
      · intro u huFalse huTrue
        rw [hchain]
        by_cases hu : u = idxY q (decide (N % 2 = 1))
        · subst hu
          have hupd : (B.evalVec y) (idxY q (decide (N % 2 = 1))) =
              max (y (idxY q (decide (N % 2 = 1))))
                (Real.sqrt (coordH lev q.succ) *
                  tentRaw (coordH lev q.succ) N (y (outerX q))) := by
            rw [geomStep_eval lev q ⟨N, Nat.lt_of_succ_le hN⟩ y hy_nonneg]
            simp [Function.update]
          -- a parity state is never arbitrary under the two excluded indices
          cases hp : decide (N % 2 = 1)
          · apply False.elim (huFalse (by simp [hp]))
          · apply False.elim (huTrue (by simp [hp]))
        · rw [hBpres u hu]
          simpa [A, y] using hA.2.2 u huFalse huTrue

noncomputable def geomBlock {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    SigBlock (CrossIdx m) :=
  geomRun lev q (2 ^ lev q.succ) (le_refl _)

end Scan

end LipschitzNN
