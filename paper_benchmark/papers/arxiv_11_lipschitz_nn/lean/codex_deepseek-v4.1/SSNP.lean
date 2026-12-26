import Network

open scoped Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

namespace Layer

/-- Scale both the linear part and bias of a layer by a scalar. -/
def scale {m n : ℕ} (c : ℝ) (L : Layer m n) : Layer m n where
  W := c • L.W
  b := c • L.b

@[simp] lemma apply_scale {m n : ℕ} (c : ℝ) (L : Layer m n) (x : Fin n → ℝ) :
    (L.scale c).apply x = c • L.apply x := by
  ext i
  simp [Layer.apply, Layer.scale, Matrix.smul_mulVec]
  ring

/-- Scale weights and biases independently. -/
def rescale {m n : ℕ} (cw db : ℝ) (L : Layer m n) : Layer m n where
  W := cw • L.W
  b := db • L.b

@[simp] lemma rescale_W {m n : ℕ} (cw db : ℝ) (L : Layer m n) :
    (L.rescale cw db).W = cw • L.W := rfl

@[simp] lemma rescale_b {m n : ℕ} (cw db : ℝ) (L : Layer m n) :
    (L.rescale cw db).b = db • L.b := rfl

@[simp] lemma apply_rescale {m n : ℕ} (cw db : ℝ) (L : Layer m n) (x : Fin n → ℝ) :
    (L.rescale cw db).apply x = cw • L.W.mulVec x + db • L.b := by
  ext i
  simp [Layer.apply, Layer.rescale, Matrix.smul_mulVec]

@[simp] lemma scale_eq_rescale {m n : ℕ} (c : ℝ) (L : Layer m n) :
    L.scale c = L.rescale c c := rfl

@[simp] lemma apply_scale_rescale {m n : ℕ} (c : ℝ) (L : Layer m n) (x : Fin n → ℝ) :
    (L.scale c).apply x = c • L.apply x := by
  rw [scale_eq_rescale, apply_rescale, Layer.apply, smul_add]

end Layer

namespace Net

/-- A constant scalar network from `n` inputs to one output. -/
def const (n : ℕ) (c : ℝ) : Net n 1 :=
  .affine ⟨0, fun _ => c⟩

@[simp] lemma evalVec_const (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    evalVec (const n c) x = fun _ => c := by
  simp [const, evalVec, Layer.apply]

@[simp] lemma eval_const (n : ℕ) (c : ℝ) (x : E n) : eval (const n c) x = c := by
  simp [eval, evalVec_const]

/-- Identity network as an affine map. -/
def id (n : ℕ) : Net n n := .affine (Layer.id n)

@[simp] lemma evalVec_id (n : ℕ) (x : Fin n → ℝ) : evalVec (id n) x = x := by
  simp [id, evalVec]

lemma depth_affine {n m : ℕ} (L : Layer m n) : (Net.affine L).depth = 0 := rfl

lemma depth_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
    (Net.relu L rest).depth = rest.depth + 1 := rfl

lemma width_affine {n m : ℕ} (L : Layer m n) : (Net.affine L).width = max n m := rfl

lemma width_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
    (Net.relu L rest).width = max n rest.width := rfl

end Net

namespace Layer

lemma oppositeRow_scale_iff {m n : ℕ} (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i j : Fin m) :
    OppositeRow (c • A) (c • b) i j ↔ OppositeRow A b i j := by
  constructor
  · intro h
    constructor
    · ext k
      have hk := congrFun h.1 k
      simp only [Matrix.smul_apply, Pi.neg_apply, smul_eq_mul] at hk
      have : c * A i k = c * (-A j k) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hc) this
    · have hb := h.2
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have : c * b i = c * (-b j) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hc) this
  · intro h
    constructor
    · ext k
      simp only [Matrix.smul_apply, Pi.neg_apply, smul_eq_mul]
      have := congrFun h.1 k
      simp only [Pi.neg_apply] at this
      rw [this]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [h.2]; ring

lemma oppositeRow_rescale_iff {m n : ℕ} (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i j : Fin m) :
    OppositeRow (cw • A) (db • b) i j ↔ OppositeRow A b i j := by
  constructor
  · intro h
    constructor
    · ext k
      have hk := congrFun h.1 k
      simp only [Matrix.smul_apply, Pi.neg_apply, smul_eq_mul] at hk
      have : cw * A i k = cw * (-A j k) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hcw) this
    · have hb := h.2
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have : db * b i = db * (-b j) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hdb) this
  · intro h
    constructor
    · ext k
      simp only [Matrix.smul_apply, Pi.neg_apply, smul_eq_mul]
      have := congrFun h.1 k
      simp only [Pi.neg_apply] at this
      rw [this]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [h.2]; ring

lemma admissible_rescale_iff {m n : ℕ} (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (S : Finset (Fin m)) :
    Admissible (cw • A) (db • b) S ↔ Admissible A b S := by
  simp only [Admissible, oppositeRow_rescale_iff cw db hcw hdb]

lemma admissibleSets_rescale {m n : ℕ} (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    admissibleSets (cw • A) (db • b) = admissibleSets A b := by
  classical
  unfold admissibleSets
  congr 1
  ext S
  simp [admissible_rescale_iff cw db hcw hdb]

lemma admissible_scale_iff {m n : ℕ} (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (S : Finset (Fin m)) :
    Admissible (c • A) (c • b) S ↔ Admissible A b S := by
  simp only [Admissible, oppositeRow_scale_iff c hc]

lemma admissibleSets_scale {m n : ℕ} (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    admissibleSets (c • A) (c • b) = admissibleSets A b := by
  classical
  unfold admissibleSets
  congr 1
  ext S
  simp [admissible_scale_iff c hc]

lemma submatrixNorm_scale {m n : ℕ} (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    submatrixNorm (c • A) S T = c * submatrixNorm A S T := by
  unfold submatrixNorm
  have hsub : (c • A).submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) =
      c • A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]

lemma sup'_image_mul (s : Finset ℝ) (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    (s.image (c * ·)).sup' (hs.image _) _root_.id = c * s.sup' hs _root_.id := by
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hs _root_.id
  have hxle : ∀ z ∈ s, z ≤ x := by
    intro z hz
    have hthis := Finset.le_sup' (s := s) _root_.id hz
    rwa [hxeq] at hthis
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hthis := mul_le_mul_of_nonneg_left (hxle z hz) hc
    change c * z ≤ c * s.sup' hs _root_.id
    rw [hxeq]
    exact hthis
  · rw [hxeq]
    exact Finset.le_sup' _root_.id (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

lemma sup'_congr_set {s t : Finset ℝ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty)
    (f : ℝ → ℝ) : s.sup' hs f = t.sup' ht f := by
  subst h
  rfl


lemma layerFactor_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    0 ≤ layerFactor A b prev hprev := by
  classical
  let vals : Finset ℝ := ((admissibleSets A b).product prev).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  have hne : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hne _root_.id
  have hx0 : 0 ≤ x := by
    rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, hST, rfl⟩
    exact norm_nonneg _
  calc
    0 ≤ x := hx0
    _ = layerFactor A b prev hprev := by
      change x = vals.sup' hne _root_.id
      exact hxeq.symm

lemma layerFactor_rescale {m n : ℕ} (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (cw • A) (db • b) prev hprev = cw * layerFactor A b prev hprev := by
  classical
  let vo : Finset ℝ := ((admissibleSets A b).product prev).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  let vs : Finset ℝ := ((admissibleSets (cw • A) (db • b)).product prev).image
    (fun ST => submatrixNorm (cw • A) ST.1 ST.2)
  have hvo : vo.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hvs : vs = vo.image (cw * ·) := by
    apply Finset.ext
    intro x
    simp only [vs, vo, admissibleSets_rescale cw db hcw hdb, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      exact ⟨submatrixNorm A S T, ⟨(S, T), hST, rfl⟩, (submatrixNorm_scale cw hcw A S T).symm⟩
    · rintro ⟨y, ⟨⟨S, T⟩, hST, rfl⟩, rfl⟩
      exact ⟨(S, T), hST, submatrixNorm_scale cw hcw A S T⟩
  have hvsne : vs.Nonempty := by rw [hvs]; exact hvo.image _
  calc
    layerFactor (cw • A) (db • b) prev hprev = vs.sup' hvsne _root_.id := rfl
    _ = (vo.image (cw * ·)).sup' (hvo.image _) _root_.id :=
      sup'_congr_set hvs hvsne (hvo.image _) _root_.id
    _ = cw * vo.sup' hvo _root_.id := sup'_image_mul vo hvo (le_of_lt hcw)
    _ = cw * layerFactor A b prev hprev := rfl

lemma layerFactor_scale {m n : ℕ} (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (c • A) (c • b) prev hprev = c * layerFactor A b prev hprev := by
  classical
  let vo : Finset ℝ := ((admissibleSets A b).product prev).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  let vs : Finset ℝ := ((admissibleSets (c • A) (c • b)).product prev).image
    (fun ST => submatrixNorm (c • A) ST.1 ST.2)
  have hvo : vo.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty A b
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hvs : vs = vo.image (c * ·) := by
    apply Finset.ext
    intro x
    simp only [vs, vo, admissibleSets_scale c hc, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      exact ⟨submatrixNorm A S T, ⟨(S, T), hST, rfl⟩, (submatrixNorm_scale c hc A S T).symm⟩
    · rintro ⟨y, ⟨⟨S, T⟩, hST, rfl⟩, rfl⟩
      exact ⟨(S, T), hST, submatrixNorm_scale c hc A S T⟩
  have hvsne : vs.Nonempty := by rw [hvs]; exact hvo.image _
  calc
    layerFactor (c • A) (c • b) prev hprev = vs.sup' hvsne _root_.id := rfl
    _ = (vo.image (c * ·)).sup' (hvo.image _) _root_.id :=
      sup'_congr_set hvs hvsne (hvo.image _) _root_.id
    _ = c * vo.sup' hvo _root_.id := sup'_image_mul vo hvo hc.le
    _ = c * layerFactor A b prev hprev := rfl

end Layer

end LipschitzNN
