import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators MatrixOrder Matrix Topology

abbrev V (d : ℕ) := Fin d → ℝ

noncomputable def dot {d : ℕ} (x y : V d) : ℝ := ∑ i, x i * y i

noncomputable def qform {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : V d) : ℝ :=
  dot z (A *ᵥ z)

noncomputable def dotCLM {d : ℕ} (x : V d) : V d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => dot x y
      map_add' := by
        intro y z
        simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r y
        change (∑ i, x i * (r * y i)) = r * (∑ i, x i * y i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }

@[simp] lemma dotCLM_apply {d : ℕ} (x y : V d) : dotCLM x y = dot x y := rfl

lemma dot_comm {d : ℕ} (x y : V d) : dot x y = dot y x := by
  simp [dot, mul_comm]

lemma dot_add_left {d : ℕ} (x y z : V d) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {d : ℕ} (x y z : V d) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {d : ℕ} (x y z : V d) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {d : ℕ} (x y z : V d) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {d : ℕ} (a : ℝ) (x y : V d) : dot (a • x) y = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {d : ℕ} (a : ℝ) (x y : V d) : dot x (a • y) = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_left_comm]

@[simp] lemma dot_zero_left {d : ℕ} (x : V d) : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_zero_right {d : ℕ} (x : V d) : dot x 0 = 0 := by simp [dot]

lemma dot_self_nonneg {d : ℕ} (x : V d) : 0 ≤ dot x x := by
  simp only [dot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_self_eq_zero {d : ℕ} {x : V d} (h : dot x x = 0) : x = 0 := by
  ext i
  have hsum : ∑ j, (x j) ^ 2 = 0 := by simpa [dot, pow_two] using h
  have hi : (x i) ^ 2 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 hsum i (Finset.mem_univ _)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hi

noncomputable def toE {d : ℕ} : V d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

noncomputable def eNorm {d : ℕ} (x : V d) : ℝ := ‖toE x‖

lemma eNorm_nonneg {d : ℕ} (x : V d) : 0 ≤ eNorm x := norm_nonneg _

lemma eNorm_sq {d : ℕ} (x : V d) : eNorm x ^ 2 = dot x x := by
  rw [eNorm, EuclideanSpace.norm_sq_eq]
  simp [toE, EuclideanSpace.equiv, dot]
  ring_nf

lemma eNorm_eq_zero {d : ℕ} {x : V d} : eNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : dot x x = 0 := by rw [← eNorm_sq, h]; simp
    exact dot_self_eq_zero hsq
  · intro h
    simp [eNorm, h]

noncomputable def B2 (d : ℕ) (M : ℝ) : Set (V d) := {x | eNorm x ≤ M}

lemma B2_eq_preimage_closedBall (d : ℕ) (M : ℝ) :
    B2 d M = toE ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M := by
  ext x
  simp [B2, eNorm, Metric.mem_closedBall, dist_eq_norm]

lemma isCompact_B2 (d : ℕ) (M : ℝ) : IsCompact (B2 d M) := by
  rw [B2_eq_preimage_closedBall]
  have h := (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) M).image toE.symm.continuous
  have hset : toE.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M =
      toE ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨toE x, by simpa using hx, by simp⟩
  rwa [hset] at h

lemma convex_B2 (d : ℕ) (M : ℝ) : Convex ℝ (B2 d M) := by
  intro x hx y hy a b ha hb hab
  simp only [B2, eNorm, Set.mem_setOf_eq] at hx hy ⊢
  have hlin : toE (a • x + b • y) = a • toE x + b • toE y := by simp
  rw [hlin]
  calc
    ‖a • toE x + b • toE y‖ ≤ ‖a • toE x‖ + ‖b • toE y‖ := norm_add_le _ _
    _ = a * ‖toE x‖ + b * ‖toE y‖ := by
      simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by gcongr
    _ = M := by rw [← add_mul, hab, one_mul]

lemma zero_mem_B2 {d : ℕ} {M : ℝ} (hM : 0 ≤ M) : (0 : V d) ∈ B2 d M := by
  simp [B2, eNorm, hM]

lemma continuous_dot_uncurry (d : ℕ) : Continuous fun p : V d × V d => dot p.1 p.2 := by
  simpa [dot] using continuous_finset_sum Finset.univ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))

lemma dot_single_right {d : ℕ} (x : V d) (i : Fin d) :
    dot x (Pi.single i (1 : ℝ)) = x i := by
  rw [dot, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    simp at hi

lemma dot_single_left {d : ℕ} (x : V d) (i : Fin d) :
    dot (Pi.single i (1 : ℝ)) x = x i := by
  rw [dot_comm, dot_single_right]

noncomputable def support {d : ℕ} (Ω : Set (V d)) (z : V d) : ℝ :=
  sSup ((fun w => dot z w) '' Ω)

lemma support_continuous {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) :
    Continuous (support Ω) := by
  simpa [support] using hΩ.continuous_sSup (continuous_dot_uncurry d)

lemma support_attained {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (z : V d) : ∃ w ∈ Ω, dot z w = support Ω z := by
  obtain ⟨w, hwΩ, hwmax⟩ := hΩ.exists_isMaxOn hne (dotCLM z).continuous.continuousOn
  refine ⟨w, hwΩ, ?_⟩
  apply le_antisymm
  · exact le_csSup (hΩ.bddAbove_image (dotCLM z).continuous.continuousOn)
      (Set.mem_image_of_mem (fun y => dot z y) hwΩ)
  · exact csSup_le (hne.image _) (by
      rintro _ ⟨y, hyΩ, rfl⟩
      simpa using hwmax hyΩ)

lemma le_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) {z w : V d} (hw : w ∈ Ω) :
    dot z w ≤ support Ω z := by
  exact le_csSup (hΩ.bddAbove_image (dotCLM z).continuous.continuousOn)
    (Set.mem_image_of_mem (fun y => dot z y) hw)

lemma support_convex_ineq {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b = 1) (z₁ z₂ : V d) :
    support Ω (a • z₁ + b • z₂) ≤ a * support Ω z₁ + b * support Ω z₂ := by
  apply csSup_le (hne.image _)
  rintro _ ⟨w, hw, rfl⟩
  calc
    dot (a • z₁ + b • z₂) w = a * dot z₁ w + b * dot z₂ w := by
      rw [dot_add_left, dot_smul_left, dot_smul_left]
    _ ≤ a * support Ω z₁ + b * support Ω z₂ := by
      gcongr
      · exact le_support hΩ hw
      · exact le_support hΩ hw

lemma support_differentiable_at_eq {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z : V d} {L : V d →L[ℝ] ℝ} (hf : HasFDerivAt (support Ω) L z) :
    ∃ w ∈ Ω, dot z w = support Ω z ∧ ∀ u : V d, L u = dot u w := by
  obtain ⟨w, hwΩ, hwz⟩ := support_attained hΩ hne z
  refine ⟨w, hwΩ, hwz, ?_⟩
  intro u
  let g : ℝ → ℝ := fun t => support Ω (z + t • u)
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hg : HasDerivAt g (L u) 0 := by
    simpa [g, Function.comp_def] using hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hslope : Tendsto (slope g 0) (𝓝[≠] (0 : ℝ)) (𝓝 (L u)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg)
  have hslope_pos : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (L u)) :=
    hslope.mono_left (nhdsWithin_mono 0 (by intro t ht; exact ne_of_gt ht))
  have hslope_neg : Tendsto (slope g 0) (𝓝[<] (0 : ℝ)) (𝓝 (L u)) :=
    hslope.mono_left (nhdsWithin_mono 0 (by intro t ht; exact ne_of_lt ht))
  have hge_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), dot u w ≤ slope g 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hle : dot (z + t • u) w ≤ support Ω (z + t • u) :=
      le_support hΩ hwΩ
    have hdt : dot (z + t • u) w = dot z w + t * dot u w := by
      rw [dot_add_left, dot_smul_left]
    have hg0 : g 0 = dot z w := by simp [g, hwz]
    have hgt : g t = support Ω (z + t • u) := rfl
    rw [slope_def_field, sub_zero, hg0, hgt]
    rw [le_div_iff₀ htpos]
    linarith
  have hle_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope g 0 t ≤ dot u w := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htneg : t < 0 := ht
    have hle : dot (z + t • u) w ≤ support Ω (z + t • u) :=
      le_support hΩ hwΩ
    have hdt : dot (z + t • u) w = dot z w + t * dot u w := by
      rw [dot_add_left, dot_smul_left]
    have hg0 : g 0 = dot z w := by simp [g, hwz]
    have hgt : g t = support Ω (z + t • u) := rfl
    rw [slope_def_field, sub_zero, hg0, hgt]
    rw [div_le_iff_of_neg htneg]
    linarith
  have h1 : dot u w ≤ L u := ge_of_tendsto hslope_pos hge_pos
  have h2 : L u ≤ dot u w := le_of_tendsto hslope_neg hle_neg
  exact le_antisymm h2 h1

noncomputable def grad {d : ℕ} (f : V d → ℝ) (z : V d) : V d :=
  fun i => fderiv ℝ f z (Pi.single i 1)

lemma grad_spec {d : ℕ} {f : V d → ℝ} {z : V d} {L : V d →L[ℝ] ℝ}
    (hf : HasFDerivAt f L z) (u : V d) : dot (grad f z) u = L u := by
  have hrepr : u = ∑ i, u i • (Pi.single i (1 : ℝ) : V d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hrepr]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [grad, hf.fderiv, mul_comm]

lemma support_grad_mem {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z : V d} (hdiff : DifferentiableAt ℝ (support Ω) z) :
    grad (support Ω) z ∈ Ω := by
  obtain ⟨w, hwΩ, _, hw⟩ := support_differentiable_at_eq hΩ hne hdiff.hasFDerivAt
  have hgrad : grad (support Ω) z = w := by
    ext i
    have h := hw (Pi.single i 1)
    rw [dot, Finset.sum_eq_single i] at h
    · simpa [grad] using h
    · intro j _ hji; simp [Pi.single_apply, hji]
    · intro hi; simp at hi
  simpa [hgrad] using hwΩ

lemma support_grad_max {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z : V d} (hdiff : DifferentiableAt ℝ (support Ω) z) (w : V d) (hw : w ∈ Ω) :
    dot z w ≤ dot z (grad (support Ω) z) := by
  obtain ⟨w0, hw0Ω, hw0z, hL⟩ := support_differentiable_at_eq hΩ hne hdiff.hasFDerivAt
  have hgrad : grad (support Ω) z = w0 := by
    ext i
    have h_e := grad_spec hdiff.hasFDerivAt (Pi.single i 1)
    rw [hL (Pi.single i 1)] at h_e
    calc
      grad (support Ω) z i = dot (grad (support Ω) z) (Pi.single i 1) :=
        (dot_single_right _ i).symm
      _ = dot (Pi.single i 1) w0 := h_e
      _ = w0 i := dot_single_left w0 i
  calc
    dot z w ≤ support Ω z := le_support hΩ hw
    _ = dot z w0 := hw0z.symm
    _ = dot z (grad (support Ω) z) := by rw [hgrad]

lemma support_grad_mono {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z₁ z₂ : V d} (h₁ : DifferentiableAt ℝ (support Ω) z₁)
    (h₂ : DifferentiableAt ℝ (support Ω) z₂) :
    0 ≤ dot (z₂ - z₁) (grad (support Ω) z₂ - grad (support Ω) z₁) := by
  let w₁ := grad (support Ω) z₁
  let w₂ := grad (support Ω) z₂
  have hw₁ : w₁ ∈ Ω := support_grad_mem hΩ hne h₁
  have hw₂ : w₂ ∈ Ω := support_grad_mem hΩ hne h₂
  have hmax₁ := support_grad_max hΩ hne h₁ w₂ hw₂
  have hmax₂ := support_grad_max hΩ hne h₂ w₁ hw₁
  have hexp : dot (z₂ - z₁) (w₂ - w₁) =
      (dot z₂ w₂ - dot z₁ w₂) - (dot z₂ w₁ - dot z₁ w₁) := by
    simp only [dot_sub_left, dot_sub_right]
  rw [hexp]
  linarith

noncomputable def hessCLM {d : ℕ} (f : V d → ℝ) (x : V d) :
    V d →L[ℝ] V d →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

noncomputable def hessianMatrix {d : ℕ} (f : V d → ℝ) (x : V d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => hessCLM f x (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

lemma repr_single {d : ℕ} (u : V d) :
    u = ∑ i, u i • (Pi.single i (1 : ℝ) : V d) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma hessianMatrix_bilin {d : ℕ} (f : V d → ℝ) (x u v : V d) :
    hessCLM f x u v = dot u (hessianMatrix f x *ᵥ v) := by
  let e : Fin d → V d := fun i => Pi.single i (1 : ℝ)
  have hv : v = ∑ j, v j • e j := repr_single v
  have hu : u = ∑ i, u i • e i := repr_single u
  have hLv : hessCLM f x u v = ∑ j, v j * (hessCLM f x u) (e j) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp [map_smul, e, mul_comm]
  have hLu : ∀ j, (hessCLM f x u) (e j) = ∑ i, u i * hessCLM f x (e i) (e j) := by
    intro j
    conv_lhs => rw [hu]
    rw [map_sum]
    simp [map_smul, e, mul_comm]
  rw [hLv]
  simp_rw [hLu]
  simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, hessianMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hessianMatrix_symm {d : ℕ} {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    hessianMatrix f x i j = hessianMatrix f x j i := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  exact hsymm (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

lemma hessianMatrix_isHermitian {d : ℕ} {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simpa [Matrix.transpose_apply] using hessianMatrix_symm hf j i

lemma support_hessian_nonneg {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z : V d} (hf : ContDiffAt ℝ 2 (support Ω) z) (u : V d) :
    0 ≤ qform (hessianMatrix (support Ω) z) u := by
  have hf1 : DifferentiableAt ℝ (support Ω) z := hf.differentiableAt (by norm_num)
  have hf2 : HasFDerivAt (fderiv ℝ (support Ω)) (hessCLM (support Ω) z) z := by
    exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  let g : ℝ → ℝ := fun t => fderiv ℝ (support Ω) (z + t • u) u
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ (support Ω) (z + t • u))
      (hessCLM (support Ω) z u) 0 := by
    simpa [Function.comp_def] using hf2.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hg : HasDerivAt g ((hessCLM (support Ω) z u) u) 0 := by
    have happly : HasFDerivAt (fun L : V d →L[ℝ] ℝ => L u)
        (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ (support Ω) z) :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt
    have hcomp2 : HasDerivAt (fun t : ℝ => (fderiv ℝ (support Ω) (z + t • u)) u)
        ((hessCLM (support Ω) z u) u) 0 :=
      happly.comp_hasDerivAt_of_eq 0 hcomp (by simp)
    simpa [g] using hcomp2
  have hslope : Tendsto (slope g 0) (𝓝[≠] (0 : ℝ)) (𝓝 ((hessCLM (support Ω) z u) u)) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hslope_pos : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 ((hessCLM (support Ω) z u) u)) :=
    hslope.mono_left (nhdsWithin_mono 0 (by intro t ht; exact ne_of_gt ht))
  have hsupp : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (support Ω) (z + t • u) := by
    have hcont : Continuous fun t : ℝ => z + t • u := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (support Ω) (z + t • u) := by
      have hz : z + (0 : ℝ) • u = z := by simp
      have hnear : ∀ᶠ y in 𝓝 (z + (0 : ℝ) • u), ContDiffAt ℝ 2 (support Ω) y := by
        simpa [hz] using hf.eventually (by simp)
      exact hcont.continuousAt.preimage_mem_nhds hnear
    filter_upwards [nhdsWithin_le_nhds hev] with t hcd
    exact hcd.differentiableAt (by norm_num)
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
    filter_upwards [self_mem_nhdsWithin, hsupp] with t ht hdiff
    have htpos : 0 < t := ht
    have hmono := support_grad_mono hΩ hne hf1 hdiff
    have hzp : z + t • u - z = t • u := by abel
    have hmono' : 0 ≤ dot (t • u) (grad (support Ω) (z + t • u) - grad (support Ω) z) := by
      simpa [hzp] using hmono
    rw [dot_smul_left] at hmono'
    have hgrad : ∀ w, DifferentiableAt ℝ (support Ω) w →
        dot u (grad (support Ω) w) = fderiv ℝ (support Ω) w u := by
      intro w hw
      simpa [dot_comm] using grad_spec hw.hasFDerivAt u
    have hdiffdot : dot u (grad (support Ω) (z + t • u) - grad (support Ω) z) =
        g t - g 0 := by
      rw [dot_sub_right, hgrad _ hdiff, hgrad _ hf1]
      simp [g]
    rw [hdiffdot] at hmono'
    have hnonneg : 0 ≤ g t - g 0 := by
      by_contra hneg
      have hneg' : g t - g 0 < 0 := lt_of_not_ge hneg
      have : t * (g t - g 0) < 0 := mul_neg_of_pos_of_neg htpos hneg'
      linarith
    have : 0 ≤ (g t - g 0) / t := div_nonneg hnonneg htpos.le
    simpa [slope_def_field, sub_zero] using this
  have hlim_nonneg : 0 ≤ (hessCLM (support Ω) z u) u :=
    ge_of_tendsto hslope_pos hge
  have hbilin := hessianMatrix_bilin (support Ω) z u u
  unfold qform
  rw [← hbilin]
  exact hlim_nonneg

lemma hessianMatrix_psd {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {z : V d} (hf : ContDiffAt ℝ 2 (support Ω) z) :
    ∀ u : V d, 0 ≤ qform (hessianMatrix (support Ω) z) u :=
  support_hessian_nonneg hΩ hne hf

lemma measurable_grad {d : ℕ} (f : V d → ℝ) : Measurable (grad f) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_fderiv_apply_const ℝ f (Pi.single i (1 : ℝ))

noncomputable def localPolicy {d : ℕ} (f : V d → ℝ) (z₀ : V d) (r : ℝ) (w₀ : V d)
    (z : V d) : V d :=
  by
    classical
    exact if z ∈ Metric.ball z₀ r then grad f z else w₀

lemma localPolicy_measurable {d : ℕ} (f : V d → ℝ) (z₀ : V d) (r : ℝ) (w₀ : V d) :
    Measurable (localPolicy f z₀ r w₀) := by
  classical
  unfold localPolicy
  exact (measurable_grad f).ite measurableSet_ball measurable_const

lemma localPolicy_mem {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (f : V d → ℝ) (z₀ : V d) (r : ℝ) (w₀ : V d) (hw₀ : w₀ ∈ Ω)
    (hdiff : ∀ z ∈ Metric.ball z₀ r, DifferentiableAt ℝ f z)
    (hfsupp : f = support Ω) :
    ∀ z, localPolicy f z₀ r w₀ z ∈ Ω := by
  intro z
  classical
  by_cases hz : z ∈ Metric.ball z₀ r
  · have hd : DifferentiableAt ℝ (support Ω) z := by simpa [hfsupp] using hdiff z hz
    have hmem : grad (support Ω) z ∈ Ω := support_grad_mem hΩ hne hd
    simpa [localPolicy, hz, hfsupp] using hmem
  · simpa [localPolicy, hz] using hw₀

lemma localPolicy_max {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (f : V d → ℝ) (z₀ : V d) (r : ℝ) (w₀ : V d)
    (hdiff : ∀ z ∈ Metric.ball z₀ r, DifferentiableAt ℝ f z)
    (hfsupp : f = support Ω) {z : V d} (hz : z ∈ Metric.ball z₀ r) :
    ∀ w : V d, w ∈ Ω → dot z w ≤ dot z (localPolicy f z₀ r w₀ z) := by
  have hd : DifferentiableAt ℝ (support Ω) z := by simpa [hfsupp] using hdiff z hz
  intro w hw
  classical
  have h := support_grad_max hΩ hne hd w hw
  simpa [localPolicy, hz, hfsupp] using h

/-! ## Gaussian covariance infrastructure -/

noncomputable def mulVecCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : V d →L[ℝ] V d :=
  (Matrix.mulVecLin A).toContinuousLinearMap

@[simp] lemma mulVecCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : V d) :
    mulVecCLM A x = A *ᵥ x := by
  simp [mulVecCLM]

lemma mulVecCLM_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    mulVecCLM A (Pi.single k (1 : ℝ)) i = A i k := by
  simp [mulVecCLM, Matrix.mulVec, dotProduct, Pi.single_apply]

noncomputable def covPSD {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) : cov.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact hH
  · intro x
    simpa [dot, star_trivial] using hnn x

lemma sqrt_symm {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt cov)ᵀ = CFC.sqrt cov := by
  have hH : (CFC.sqrt cov).IsHermitian := by simpa using (CFC.sqrt_nonneg cov).1
  have h := hH.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma sqrt_sq {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (hH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) :
    CFC.sqrt cov * CFC.sqrt cov = cov := by
  have hpsd : cov.PosSemidef := covPSD cov hH hnn
  have hnonneg : 0 ≤ cov := hpsd.nonneg
  simpa using CFC.sqrt_mul_sqrt_self cov hnonneg

noncomputable def stdGauss (d : ℕ) : Measure (V d) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

instance isProb_stdGauss (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss
  infer_instance

lemma map_eval_stdGauss {d : ℕ} (i : Fin d) :
    Measure.map (fun x : V d => x i) (stdGauss d) = gaussianReal 0 1 := by
  unfold stdGauss
  rw [Measure.pi_map_eval]
  simp

lemma integral_eval_gaussianReal : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp

lemma integral_sq_gaussianReal : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := ProbabilityTheory.variance_of_integral_eq_zero (X := id)
    (μ := gaussianReal 0 1) (by fun_prop) (by simp)
  have hv : Var[id; gaussianReal 0 1] = 1 := by
    simpa using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  simpa [id] using h.symm.trans hv

lemma integral_eval_stdGauss {d : ℕ} (i : Fin d) :
    ∫ x : V d, x i ∂(stdGauss d) = 0 := by
  unfold stdGauss
  calc
    ∫ x : V d, x i ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1)
        = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
          exact MeasureTheory.integral_comp_eval
            (μ := fun _ : Fin d => gaussianReal 0 1) (i := i)
            (f := fun x : ℝ => x) (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) (gaussianReal 0 1))
    _ = 0 := integral_eval_gaussianReal

lemma variance_eval_stdGauss {d : ℕ} (i : Fin d) :
    Var[fun x : V d => x i; stdGauss d] = 1 := by
  have h := ProbabilityTheory.variance_map (X := id) (Y := fun x : V d => x i)
    (μ := stdGauss d) (by fun_prop) (measurable_pi_apply i).aemeasurable
  rw [map_eval_stdGauss i] at h
  have hv : Var[id; gaussianReal 0 1] = 1 := by
    simpa using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  simpa [Function.comp_def] using h.symm.trans hv

lemma memLp_eval_stdGauss {d : ℕ} (i : Fin d) :
    MemLp (fun x : V d => x i) 2 (stdGauss d) := by
  have hmap := map_eval_stdGauss i
  have hmem_map : MemLp id 2 (Measure.map (fun x : V d => x i) (stdGauss d)) := by
    rw [hmap]
    exact memLp_id_gaussianReal 2
  have h := (MeasureTheory.memLp_map_measure_iff
    (f := fun x : V d => x i) (g := id) (μ := stdGauss d)
    (by fun_prop : AEStronglyMeasurable id (Measure.map (fun x : V d => x i) (stdGauss d)))
    (measurable_pi_apply i).aemeasurable).1 hmem_map
  simpa [Function.comp_def] using h

lemma integrable_eval_sq_stdGauss {d : ℕ} (i : Fin d) :
    Integrable (fun x : V d => (x i)^2) (stdGauss d) :=
  (memLp_eval_stdGauss i).integrable_sq

lemma integral_sq_eval_stdGauss {d : ℕ} (i : Fin d) :
    ∫ x : V d, (x i)^2 ∂(stdGauss d) = 1 := by
  have h := ProbabilityTheory.variance_of_integral_eq_zero
    (X := fun x : V d => x i) (μ := stdGauss d)
    (measurable_pi_apply i).aemeasurable (integral_eval_stdGauss i)
  rw [variance_eval_stdGauss] at h
  exact h.symm

lemma moments_eval_stdGauss {d : ℕ} (i j : Fin d) :
    ∫ x : V d, x i * x j ∂(stdGauss d) = if i = j then 1 else 0 := by
  unfold stdGauss
  let μ : (Fin d) → Measure ℝ := fun _ => gaussianReal 0 1
  have hfun : (fun x : Fin d → ℝ => x i * x j) =
      (fun x : Fin d → ℝ => ∏ k, ((if k = i then x k else (1 : ℝ)) * (if k = j then x k else 1))) := by
    ext x
    rw [Finset.prod_mul_distrib]
    simp
  rw [hfun]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k y => (if k = i then y else (1 : ℝ)) * (if k = j then y else 1)) (μ := μ)]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single i]
    · have : (∫ y : ℝ, (if i = i then y else (1 : ℝ)) * (if i = i then y else 1) ∂μ i) = ∫ y : ℝ, y ^ 2 ∂μ i := by
        simp [pow_two]
      rw [this]
      simpa [μ] using integral_sq_gaussianReal
    · intro b _ hbi
      simp [hbi]
    · simp
  · simp only [hij, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [μ, hij]

noncomputable def linearCoeff {d : ℕ} (L : V d →L[ℝ] ℝ) (i : Fin d) : ℝ :=
  L (Pi.single i 1)

lemma linear_apply_eq_sum {d : ℕ} (L : V d →L[ℝ] ℝ) (x : V d) :
    L x = ∑ i, linearCoeff L i * x i := by
  have h := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin d => ℝ) L x
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i (x i)) = _
  have hxi : ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i (x i) = x i • (Pi.single i (1 : ℝ) : V d) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single, hji]
  rw [hxi, map_smul, linearCoeff]
  simp [smul_eq_mul, mul_comm]

lemma integral_linear_stdGauss {d : ℕ} (L : V d →L[ℝ] ℝ) :
    ∫ x : V d, L x ∂(stdGauss d) = 0 := by
  have hrewrite : (fun x : V d => L x) = fun x => ∑ i, linearCoeff L i * x i := by
    funext x; exact linear_apply_eq_sum L x
  rw [hrewrite]
  rw [MeasureTheory.integral_finset_sum]
  · simp_rw [integral_const_mul]
    simp [integral_eval_stdGauss]
  · intro i _
    exact (MeasureTheory.MemLp.integrable (by norm_num) (memLp_eval_stdGauss i)).const_mul _

lemma variance_linear_stdGauss {d : ℕ} (L : V d →L[ℝ] ℝ) :
    Var[L; stdGauss d] = ∑ i, (linearCoeff L i)^2 := by
  let X : Fin d → V d → ℝ := fun i x => linearCoeff L i * x i
  have hfun : (fun x : V d => L x) = ∑ i ∈ Finset.univ, X i := by
    funext x
    simp only [Finset.sum_apply]
    rw [linear_apply_eq_sum]
  have hvarEq : Var[L; stdGauss d] = Var[(∑ i ∈ Finset.univ, X i); stdGauss d] := by
    congr 1
  rw [hvarEq]
  have hind : ProbabilityTheory.iIndepFun (fun i (x : V d) => x i) (stdGauss d) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hpair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      (fun i j => X i ⟂ᵢ[stdGauss d] X j) := by
    intro i _ j _ hij
    have h := (hind.indepFun hij).comp (measurable_const_mul (linearCoeff L i))
      (measurable_const_mul (linearCoeff L j))
    simpa [X, Function.comp_def] using h
  rw [ProbabilityTheory.IndepFun.variance_sum (μ := stdGauss d)
    (X := X) (s := Finset.univ)
    (fun i _ => MeasureTheory.MemLp.const_mul (memLp_eval_stdGauss i) (linearCoeff L i)) hpair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProbabilityTheory.variance_const_mul]
  rw [variance_eval_stdGauss]
  ring

lemma charFunDual_gaussianReal_zero_one (L : ℝ →L[ℝ] ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1)^2 : ℂ) / 2) := by
  rw [ProbabilityTheory.IsGaussian.charFunDual_eq L]
  rw [integral_complex_ofReal, integral_continuousLinearMap_gaussianReal]
  rw [show L 0 = 0 by simp]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  rw [variance_continuousLinearMap_gaussianReal]
  have hv : (↑(L 1 ^ 2).toNNReal * (1 : NNReal) : ℝ) = (L 1)^2 := by
    simp only [NNReal.coe_one, mul_one]
    exact Real.coe_toNNReal (L 1 ^ 2) (sq_nonneg _)
  rw [hv]
  congr 1
  push_cast
  ring

lemma stdGauss_isGaussian (d : ℕ) : IsGaussian (stdGauss d) := by
  apply ProbabilityTheory.isGaussian_of_charFunDual_eq
  intro L
  have hchar : charFunDual (stdGauss d) L =
      ∏ i : Fin d, charFunDual (gaussianReal 0 1)
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i)) := by
    unfold stdGauss
    rw [MeasureTheory.charFunDual_pi]
  rw [hchar]
  have hfac : ∀ i : Fin d,
      charFunDual (gaussianReal 0 1)
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i))
          = Complex.exp (-((linearCoeff L i)^2 : ℂ) / 2) := by
    intro i
    simpa [linearCoeff] using charFunDual_gaussianReal_zero_one
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i))
  simp_rw [hfac]
  rw [← Complex.exp_sum]
  rw [integral_complex_ofReal, integral_linear_stdGauss, variance_linear_stdGauss]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  ring

lemma memLp_linear_stdGauss {d : ℕ} (L : V d →L[ℝ] ℝ) :
    MemLp L 2 (stdGauss d) := by
  have hfun : (⇑L : V d → ℝ) = fun x => ∑ i ∈ Finset.univ, linearCoeff L i * x i := by
    funext x
    exact linear_apply_eq_sum L x
  rw [hfun]
  exact MeasureTheory.memLp_finset_sum Finset.univ fun i _ =>
    MeasureTheory.MemLp.const_mul (memLp_eval_stdGauss i) (linearCoeff L i)

noncomputable def noiseLaw {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) : Measure (V d) :=
  (stdGauss d).map (mulVecCLM (CFC.sqrt cov))

instance isProb_noiseLaw {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (noiseLaw cov) := by
  unfold noiseLaw
  exact MeasureTheory.Measure.isProbabilityMeasure_map (by fun_prop)

instance stdGauss_gaussian (d : ℕ) : IsGaussian (stdGauss d) := stdGauss_isGaussian d

instance noiseLaw_gaussian {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian (noiseLaw cov) := by
  unfold noiseLaw
  infer_instance

lemma integral_noise_linear {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (L : V d →L[ℝ] ℝ) :
    ∫ z : V d, L z ∂(noiseLaw cov) = 0 := by
  unfold noiseLaw
  rw [MeasureTheory.integral_map (φ := mulVecCLM (CFC.sqrt cov)) (f := L)
    (by fun_prop) (by fun_prop)]
  simpa [ContinuousLinearMap.comp_apply] using
    integral_linear_stdGauss (L.comp (mulVecCLM (CFC.sqrt cov)))

lemma variance_noise_linear {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (L : V d →L[ℝ] ℝ) :
    Var[L; noiseLaw cov] = ∑ k, (L (mulVecCLM (CFC.sqrt cov) (Pi.single k 1)))^2 := by
  calc
    Var[L; noiseLaw cov] = Var[L.comp (mulVecCLM (CFC.sqrt cov)); stdGauss d] := by
      unfold noiseLaw
      have h := ProbabilityTheory.variance_map (X := L) (Y := mulVecCLM (CFC.sqrt cov))
        (μ := stdGauss d) (by fun_prop) (by fun_prop)
      simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using h
    _ = ∑ k, (L (mulVecCLM (CFC.sqrt cov) (Pi.single k 1)))^2 := by
      rw [variance_linear_stdGauss]
      simp [linearCoeff]

lemma memLp_noise_linear {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (L : V d →L[ℝ] ℝ) : MemLp L 2 (noiseLaw cov) := by
  unfold noiseLaw
  refine (MeasureTheory.memLp_map_measure_iff (p := 2)
    (f := fun x => mulVecCLM (CFC.sqrt cov) x) (g := L) (μ := stdGauss d)
    L.continuous.aestronglyMeasurable (mulVecCLM (CFC.sqrt cov)).continuous.measurable.aemeasurable).2 ?_
  simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using
    memLp_linear_stdGauss (L.comp (mulVecCLM (CFC.sqrt cov)))

lemma memLp_eval_noise {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    MemLp (fun z : V d => z i) 2 (noiseLaw cov) := by
  simpa [ContinuousLinearMap.comp_apply] using
    memLp_noise_linear cov (ContinuousLinearMap.proj i)

lemma integral_eval_noise {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ∫ z : V d, z i ∂(noiseLaw cov) = 0 := by
  simpa [ContinuousLinearMap.comp_apply] using
    integral_noise_linear cov (ContinuousLinearMap.proj i)

lemma sum_polarization {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ k, (a k + b k)^2) - (∑ k, a k^2) - (∑ k, b k^2)
      = 2 * ∑ k, a k * b k := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have h : ∀ k, (a k + b k)^2 - a k^2 - b k^2 = 2 * (a k * b k) := by
    intro k; ring
  simp_rw [h, ← Finset.mul_sum]

lemma noise_moment_eval {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (i j : Fin d) :
    ∫ z : V d, z i * z j ∂(noiseLaw cov) = cov i j := by
  let R := CFC.sqrt cov
  let ei : V d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let ej : V d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hsum : MemLp (fun z : V d => z i + z j) 2 (noiseLaw cov) :=
    MeasureTheory.MemLp.add (memLp_eval_noise cov i) (memLp_eval_noise cov j)
  have hsumint : ∫ z : V d, z i + z j ∂(noiseLaw cov) = 0 := by
    rw [integral_add (MeasureTheory.MemLp.integrable (by norm_num) (memLp_eval_noise cov i))
      (MeasureTheory.MemLp.integrable (by norm_num) (memLp_eval_noise cov j))]
    simp [integral_eval_noise]
  have hsum_sq : ∫ z : V d, (z i + z j)^2 ∂(noiseLaw cov) =
      Var[fun z : V d => z i + z j; noiseLaw cov] := by
    symm
    exact ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) hsumint
  have hi_sq : ∫ z : V d, (z i)^2 ∂(noiseLaw cov) = Var[ei; noiseLaw cov] := by
    symm
    exact ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) (by simpa using integral_eval_noise cov i)
  have hj_sq : ∫ z : V d, (z j)^2 ∂(noiseLaw cov) = Var[ej; noiseLaw cov] := by
    symm
    exact ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) (by simpa using integral_eval_noise cov j)
  have hicross : Integrable (fun z : V d => z i * z j) (noiseLaw cov) := by
    have h := MeasureTheory.MemLp.integrable_mul (memLp_eval_noise cov i) (memLp_eval_noise cov j)
    simpa [Pi.mul_apply] using h
  have hsquare_expand : ∫ z : V d, (z i + z j)^2 ∂(noiseLaw cov) =
      ∫ z : V d, (z i)^2 ∂(noiseLaw cov) + 2 * ∫ z : V d, z i * z j ∂(noiseLaw cov)
        + ∫ z : V d, (z j)^2 ∂(noiseLaw cov) := by
    have h1 : (fun z : V d => (z i + z j)^2) =
        fun z => (z i)^2 + 2 * (z i * z j) + (z j)^2 := by
      funext z; ring
    have hi2 : Integrable (fun z : V d => (z i)^2) (noiseLaw cov) :=
      MeasureTheory.MemLp.integrable_sq (memLp_eval_noise cov i)
    have hj2 : Integrable (fun z : V d => (z j)^2) (noiseLaw cov) :=
      MeasureTheory.MemLp.integrable_sq (memLp_eval_noise cov j)
    have hmix : Integrable (fun z : V d => 2 * (z i * z j)) (noiseLaw cov) := hicross.const_mul 2
    have houter : Integrable (fun z : V d => (z i)^2 + 2 * (z i * z j)) (noiseLaw cov) := by
      simpa [Pi.add_apply] using hi2.add hmix
    rw [h1]
    rw [integral_add houter hj2]
    rw [integral_add hi2 hmix]
    rw [integral_const_mul]
  have hcross_eq : ∫ z : V d, z i * z j ∂(noiseLaw cov) =
      (Var[fun z : V d => z i + z j; noiseLaw cov] - Var[ei; noiseLaw cov] - Var[ej; noiseLaw cov]) / 2 := by
    rw [← hsum_sq, ← hi_sq, ← hj_sq, hsquare_expand]
    ring
  have hRsum : Var[fun z : V d => z i + z j; noiseLaw cov] =
      ∑ k, (R i k + R j k)^2 := by
    have hL : (fun z : V d => z i + z j) = (ei + ej : V d →L[ℝ] ℝ) := by rfl
    rw [hL, variance_noise_linear cov (ei + ej)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ei, ej, R, mulVecCLM_single]
  have hRi : Var[ei; noiseLaw cov] = ∑ k, (R i k)^2 := by
    rw [variance_noise_linear cov ei]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ei, R, mulVecCLM_single]
  have hRj : Var[ej; noiseLaw cov] = ∑ k, (R j k)^2 := by
    rw [variance_noise_linear cov ej]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ej, R, mulVecCLM_single]
  have hcross_R : ∫ z : V d, z i * z j ∂(noiseLaw cov) = ∑ k, R i k * R j k := by
    rw [hcross_eq, hRsum, hRi, hRj]
    have hp := sum_polarization (fun k => R i k) (fun k => R j k)
    linarith
  rw [hcross_R]
  have hR_symm : Rᵀ = R := by
    unfold R
    exact sqrt_symm cov
  have hR_sq : R * R = cov := by
    unfold R
    exact sqrt_sq cov hH hnn
  have hsymm_entry : ∀ a b : Fin d, R a b = R b a := by
    intro a b
    have h := congr_fun (congr_fun hR_symm a) b
    simpa [Matrix.transpose_apply] using h.symm
  calc
    ∑ k, R i k * R j k = ∑ k, R i k * R k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsymm_entry j k]
    _ = (R * R) i j := by simp [Matrix.mul_apply]
    _ = cov i j := by rw [hR_sq]

lemma qform_expand {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : V d) :
    qform A z = ∑ i, ∑ j, A i j * (z i * z j) := by
  simp only [qform, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma integrable_cross_noise {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun z : V d => z i * z j) (noiseLaw cov) := by
  have h := MeasureTheory.MemLp.integrable_mul (memLp_eval_noise cov i) (memLp_eval_noise cov j)
  simpa [Pi.mul_apply] using h

lemma integral_qform_noise {d : ℕ} (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hcovH : cov.IsHermitian) (hcovnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hH : H.IsHermitian) :
    ∫ z : V d, qform H z ∂(noiseLaw cov) = (cov * H).trace := by
  have hrewrite : (fun z : V d => qform H z) =
      fun z => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, H i j * (z i * z j) := by
    funext z
    exact qform_expand H z
  rw [hrewrite]
  rw [MeasureTheory.integral_finset_sum Finset.univ]
  · rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum Finset.univ]
    · simp_rw [integral_const_mul, noise_moment_eval cov hcovH hcovnn]
      rw [Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : H j i = H i j := by
        have h := congr_fun (congr_fun hH.eq i) j
        simpa [Matrix.transpose_apply] using h
      rw [hs, mul_comm (cov i j) (H i j)]
    · intro j _
      exact (integrable_cross_noise cov i j).const_mul (H i j)
  · intro i _
    exact integrable_finset_sum Finset.univ fun j _ =>
      (integrable_cross_noise cov i j).const_mul (H i j)

/-! ## Matrix inequalities and the covariance class -/

lemma dot_mulVecCLM_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : V d) :
    dot (mulVecCLM A x) y = dot x (Aᵀ *ᵥ y) := by
  simp only [dot, Matrix.mulVec, dotProduct, mulVecCLM, Matrix.mulVecLin_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma qform_noise_graph {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcovH : cov.IsHermitian) (hcovnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) (g : V d) :
    eNorm (mulVecCLM (CFC.sqrt cov) g) ^ 2 = qform cov g := by
  let R := CFC.sqrt cov
  have hR_symm : Rᵀ = R := sqrt_symm cov
  have hR_sq : R * R = cov := sqrt_sq cov hcovH hcovnn
  calc
    eNorm (mulVecCLM R g) ^ 2 = dot (mulVecCLM R g) (mulVecCLM R g) := eNorm_sq _
    _ = dot g (R *ᵥ (R *ᵥ g)) := by
      rw [dot_mulVecCLM_eq, mulVecCLM_apply]
      rw [Matrix.mulVec_mulVec g Rᵀ R]
      simp [hR_symm]
    _ = dot g ((R * R) *ᵥ g) := by rw [Matrix.mulVec_mulVec]
    _ = qform cov g := by rw [hR_sq]; rfl

noncomputable def CovClass {d : ℕ} (lo hi : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  { cov | cov.IsHermitian ∧ ∀ x : V d, lo * dot x x ≤ qform cov x ∧ qform cov x ≤ hi * dot x x }

lemma CovClass_psd {d : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo) {cov : Matrix (Fin d) (Fin d) ℝ}
    (hcov : cov ∈ CovClass lo hi) : ∀ x : V d, 0 ≤ qform cov x := by
  intro x
  exact (mul_nonneg hlo (dot_self_nonneg x)).trans (hcov.2 x).1

lemma CovClass_isHermitian {d : ℕ} {lo hi : ℝ} {cov : Matrix (Fin d) (Fin d) ℝ}
    (hcov : cov ∈ CovClass lo hi) : cov.IsHermitian := hcov.1

lemma CovClass_trace_le {d : ℕ} {lo hi : ℝ} {cov : Matrix (Fin d) (Fin d) ℝ}
    (hcov : cov ∈ CovClass lo hi) : Matrix.trace cov ≤ hi * (d : ℝ) := by
  let e : Fin d → V d := fun i => Pi.single i 1
  have hsum : Matrix.trace cov = ∑ i, qform cov (e i) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [qform, dot, Matrix.mulVec, dotProduct, e, Pi.single_apply]
  rw [hsum]
  calc
    ∑ i, qform cov (e i) ≤ ∑ i, hi * dot (e i) (e i) := by
      exact Finset.sum_le_sum fun i _ => (hcov.2 (e i)).2
    _ = hi * (d : ℝ) := by
      simp [dot, e, Pi.single_apply]
      ring

lemma noise_qform_le_hi {d : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) (g : V d) :
    eNorm (mulVecCLM (CFC.sqrt cov) g) ^ 2 ≤ hi * eNorm g ^ 2 := by
  rw [qform_noise_graph cov hcov.1 (CovClass_psd hlo hcov) g]
  calc
    qform cov g ≤ hi * dot g g := (hcov.2 g).2
    _ = hi * eNorm g ^ 2 := by rw [eNorm_sq]

lemma noise_qform_ge_lo {d : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) (g : V d) :
    lo * eNorm g ^ 2 ≤ eNorm (mulVecCLM (CFC.sqrt cov) g) ^ 2 := by
  rw [qform_noise_graph cov hcov.1 (CovClass_psd hlo hcov) g, eNorm_sq g]
  exact (hcov.2 g).1

lemma noiseLaw_map_sqrt {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    noiseLaw cov = (stdGauss d).map (mulVecCLM (CFC.sqrt cov)) := rfl

lemma integral_qform_noiseLe {d : ℕ} {lo hi : ℝ} (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) :
    Integrable (fun z : V d => qform H z) (noiseLaw cov) := by
  have hrewrite : (fun z : V d => qform H z) =
      fun z => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, H i j * (z i * z j) := by
    funext z; exact qform_expand H z
  rw [hrewrite]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_cross_noise cov i j).const_mul (H i j)

/-! ## Compact convex separation and conditional expectations -/

lemma exists_dot_eq_linear {d : ℕ} (L : V d →L[ℝ] ℝ) :
    ∃ z : V d, ∀ x : V d, L x = dot z x := by
  refine ⟨fun i => linearCoeff L i, fun x => ?_⟩
  simpa [dot] using linear_apply_eq_sum L x

lemma mem_of_forall_dot_le_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hconv : Convex ℝ Ω) {w : V d} (hne : Ω.Nonempty)
    (h : ∀ z : V d, dot z w ≤ support Ω z) : w ∈ Ω := by
  by_contra hw
  obtain ⟨L, u, hLΩ, hLw⟩ :=
    geometric_hahn_banach_closed_point hconv hΩ.isClosed hw
  obtain ⟨z, hz⟩ := exists_dot_eq_linear L
  have hle : support Ω z ≤ u := by
    apply csSup_le (hne.image _)
    rintro _ ⟨a, ha, rfl⟩
    simpa [hz a] using (hLΩ a ha).le
  have hlt : dot z w < dot z w := by
    calc
      dot z w = L w := (hz w).symm
      _ > u := hLw
      _ ≥ support Ω z := hle
      _ ≥ dot z w := h z
  exact lt_irrefl _ hlt

lemma mem_iff_forall_dot_le_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) (w : V d) :
    w ∈ Ω ↔ ∀ z : V d, dot z w ≤ support Ω z := by
  constructor
  · intro hw z
    exact le_support hΩ hw
  · exact mem_of_forall_dot_le_support hΩ hconv hne

lemma condExp_dot_eq {d : ℕ} {α : Type*} {m m₀ : MeasurableSpace α}
    {μ : Measure[m₀] α} (hm : m ≤ m₀) {f : α → V d} (hf_int : Integrable f μ) (z : V d) :
    (fun x => dot z (μ[f|m] x)) =ᵐ[μ] μ[fun x => dot z (f x)|m] := by
  have h := (dotCLM z).comp_condExp_comm (μ := μ) (m := m) hf_int
  filter_upwards [h] with x hx
  simpa [Function.comp_def, dotCLM_apply] using hx

lemma continuous_le_of_dense_range {d : ℕ}
    {f g : V d → ℝ} (hf : Continuous f) (hg : Continuous g) {u : ℕ → V d} (hu : DenseRange u)
    (h : ∀ n, f (u n) ≤ g (u n)) : ∀ x, f x ≤ g x := by
  intro x
  by_contra hx
  have hpos : 0 < f x - g x := sub_pos.mpr (lt_of_not_ge hx)
  have hη : 0 < (f x - g x) / 2 := half_pos hpos
  obtain ⟨δf, hδf, hbf⟩ := Metric.continuousAt_iff.mp hf.continuousAt ((f x - g x) / 2) hη
  obtain ⟨δg, hδg, hbg⟩ := Metric.continuousAt_iff.mp hg.continuousAt ((f x - g x) / 2) hη
  let ε : ℝ := min δf δg
  have hε : 0 < ε := lt_min hδf hδg
  have hne : (Metric.ball x ε).Nonempty := ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨n, hn⟩ := hu.exists_mem_open Metric.isOpen_ball hne
  have hxn : dist (u n) x < ε := by simpa [Metric.mem_ball, dist_comm] using hn
  have hfn : dist (f (u n)) (f x) < (f x - g x) / 2 :=
    hbf (lt_of_lt_of_le hxn (min_le_left _ _))
  have hgn : dist (g (u n)) (g x) < (f x - g x) / 2 :=
    hbg (lt_of_lt_of_le hxn (min_le_right _ _))
  have h1 : f (u n) > f x - (f x - g x) / 2 := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hfn)
    linarith
  have h2 : g (u n) < g x + (f x - g x) / 2 := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hgn)
    linarith
  have : f (u n) > g (u n) := by linarith
  exact not_lt_of_ge (h n) this

lemma condExp_mem_convex_compact {d : ℕ} {α : Type*} {m m₀ : MeasurableSpace α}
    {μ : Measure[m₀] α} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    {f : α → V d} (hf_int : Integrable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Ω) :
    ∀ᵐ x ∂μ, μ[f|m] x ∈ Ω := by
  classical
  obtain ⟨zs, hzs⟩ := TopologicalSpace.exists_dense_seq (V d)
  have hpoint : ∀ n : ℕ, ∀ᵐ x ∂μ, dot (zs n) (μ[f|m] x) ≤ support Ω (zs n) := by
    intro n
    have hineq : (fun x => dot (zs n) (f x)) ≤ᵐ[μ] fun _ => support Ω (zs n) := by
      filter_upwards [hf_mem] with x hx
      exact le_support hΩ hx
    have hcond := condExp_mono (μ := μ) (m := m)
      ((dotCLM (zs n)).integrable_comp hf_int) (integrable_const _) hineq
    filter_upwards [hcond, condExp_dot_eq hm hf_int (zs n)] with x hx1 hx2
    rw [hx2]
    simpa [condExp_const hm] using hx1
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, dot (zs n) (μ[f|m] x) ≤ support Ω (zs n) :=
    ae_all_iff.mpr hpoint
  filter_upwards [hall] with x hx
  apply (mem_iff_forall_dot_le_support hΩ hconv hne (μ[f|m] x)).2
  intro z
  let F : V d → ℝ := fun z => dot z (μ[f|m] x)
  let G : V d → ℝ := fun z => support Ω z
  have hF : Continuous F := by
    simp only [F]
    simpa [dot] using continuous_finset_sum Finset.univ
      (fun i _ => ((continuous_apply i : Continuous fun z : V d => z i).mul continuous_const))
  have hG : Continuous G := support_continuous hΩ
  exact continuous_le_of_dense_range hF hG hzs hx z

/-! ## Gaussian local experiment and posterior means -/

/-- Existence of a measurable maximizing selection, a standard consequence of the measurable
maximum theorem (Aliprantis and Border, 2006, Theorem 18.19), as cited in Section 2.1. -/
axiom measurable_argmax_selection {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ w : V d → V d, Measurable w ∧
      ∀ z, w z ∈ Ω ∧ ∀ v ∈ Ω, dot z v ≤ dot z (w z)

noncomputable def localMean {d : ℕ} (μ : V d) (n : ℕ) (t : V d) : V d :=
  μ + (Real.sqrt (n : ℝ))⁻¹ • t

noncomputable def gaussianLaw {d : ℕ} (mean : V d) (cov : Matrix (Fin d) (Fin d) ℝ) : Measure (V d) :=
  (noiseLaw cov).map (fun z => mean + z)

instance isProb_gaussianLaw {d : ℕ} (mean : V d) (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (gaussianLaw mean cov) := by
  unfold gaussianLaw
  exact MeasureTheory.Measure.isProbabilityMeasure_map (by fun_prop)

instance gaussianLaw_gaussian {d : ℕ} (mean : V d) (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian (gaussianLaw mean cov) := by
  unfold gaussianLaw
  infer_instance

lemma integral_linear_gaussianLaw {d : ℕ} (mean : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    (L : V d →L[ℝ] ℝ) :
    ∫ x : V d, L x ∂(gaussianLaw mean cov) = L mean := by
  unfold gaussianLaw
  have hL : Integrable L (noiseLaw cov) := IsGaussian.integrable_dual _ L
  rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun x : V d => L (mean + x)) = fun x => L mean + L x := by
    funext x; simp
  rw [hfun]
  rw [integral_add (integrable_const _) hL]
  simp [integral_noise_linear]

lemma variance_linear_gaussianLaw {d : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : V d →L[ℝ] ℝ) :
    Var[fun x : V d => L x; gaussianLaw mean cov] = Var[L; noiseLaw cov] := by
  unfold gaussianLaw
  have hLcont : Continuous L := L.continuous
  have h := ProbabilityTheory.variance_map
    (X := L) (Y := fun x : V d => mean + x) (μ := noiseLaw cov)
    (hLcont.aestronglyMeasurable.aemeasurable)
    (by fun_prop : AEMeasurable (fun x : V d => mean + x) (noiseLaw cov))
  rw [h]
  change Var[fun x : V d => L (mean + x); noiseLaw cov] = Var[L; noiseLaw cov]
  have hcomp : (fun x : V d => L (mean + x)) = fun x => L mean + L x := by
    funext x; simp
  rw [hcomp]
  exact variance_const_add hLcont.aestronglyMeasurable (L mean)

lemma memLp_linear_gaussianLaw {d : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : V d →L[ℝ] ℝ) :
    MemLp (fun x : V d => L x) 2 (gaussianLaw mean cov) := by
  have hmap : (gaussianLaw mean cov).map L = gaussianReal (L mean) (Var[L; noiseLaw cov]).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal]
    rw [integral_linear_gaussianLaw, variance_linear_gaussianLaw]
  have hmem_map : MemLp id 2 ((gaussianLaw mean cov).map L) := by
    rw [hmap]
    exact memLp_id_gaussianReal 2
  have h := (MeasureTheory.memLp_map_measure_iff
    (f := L) (g := id) (μ := gaussianLaw mean cov)
    (by fun_prop : AEStronglyMeasurable id ((gaussianLaw mean cov).map L))
    (by fun_prop : AEMeasurable L (gaussianLaw mean cov))).1 hmem_map
  simpa [Function.comp_def] using h

def IsShiftPolicy {d : ℕ} (Ω : Set (V d)) (w : V d → V d) : Prop :=
  Measurable w ∧ ∀ y, w y ∈ Ω

noncomputable def shiftRisk {d : ℕ} (Ω : Set (V d)) (f : V d → ℝ) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t : V d) (w : V d → V d) : ℝ :=
  ∫ z : V d, (n : ℝ) * (f (localMean μ n t) - dot (localMean μ n t) (w (t + z)))
    ∂(noiseLaw cov)

noncomputable def shiftMinimax {d : ℕ} (Ω : Set (V d)) (f : V d → ℝ) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ w : V d → V d, IsShiftPolicy Ω w ∧
    ∀ t ∈ B2 d M, shiftRisk Ω f μ cov n t w ≤ c }

noncomputable def sampleLaw {d : ℕ} (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Measure (Fin n → V d) :=
  Measure.pi (fun _ : Fin n => gaussianLaw μ cov)

instance isProb_sampleLaw {d : ℕ} (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw μ cov n) := by
  unfold sampleLaw
  infer_instance

noncomputable def sampleMean {d n : ℕ} (xs : Fin n → V d) : V d :=
  ((n : ℝ)⁻¹) • ∑ i, xs i

noncomputable def sampleMeanCLM (d n : ℕ) : (Fin n → V d) →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap
    { toFun := sampleMean
      map_add' := by
        intro xs ys
        simp [sampleMean, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r xs
        simp [sampleMean, Finset.smul_sum, smul_smul, mul_comm] }

noncomputable def sqrtNMeanCLM (d n : ℕ) : (Fin n → V d) →L[ℝ] V d :=
  Real.sqrt (n : ℝ) • sampleMeanCLM d n

lemma sqrtNMeanCLM_apply {d n : ℕ} (xs : Fin n → V d) :
    sqrtNMeanCLM d n xs = Real.sqrt (n : ℝ) • sampleMean xs := rfl

noncomputable def sampleStat {d n : ℕ} (μ : V d) (xs : Fin n → V d) : V d :=
  Real.sqrt (n : ℝ) • (sampleMean xs - μ)

noncomputable def sampleStatMap {d n : ℕ} (μ : V d) (xs : Fin n → V d) : V d :=
  sqrtNMeanCLM d n xs - Real.sqrt (n : ℝ) • μ

lemma sampleStat_eq_map {d n : ℕ} (μ : V d) (xs : Fin n → V d) :
    sampleStat μ xs = sampleStatMap μ xs := by
  simp only [sampleStat, sampleStatMap, sqrtNMeanCLM_apply, sampleMean]
  rw [smul_sub]

lemma measurable_sampleStatMap {d n : ℕ} (μ : V d) : Measurable (sampleStatMap (d := d) (n := n) μ) := by
  unfold sampleStatMap
  exact (sqrtNMeanCLM d n).continuous.measurable.sub measurable_const

lemma measurable_sampleStat {d n : ℕ} (μ : V d) : Measurable (sampleStat (d := d) (n := n) μ) := by
  have h : sampleStat (d := d) (n := n) μ = sampleStatMap μ := by
    funext xs
    exact sampleStat_eq_map μ xs
  simpa [h] using measurable_sampleStatMap μ

lemma comp_sqrtNMeanCLM_single {d n : ℕ} (hn : 0 < n) (L : V d →L[ℝ] ℝ) (i : Fin n) :
    (L.comp (sqrtNMeanCLM d n)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) =
      (Real.sqrt (n : ℝ))⁻¹ • L := by
  ext v
  have hsum : (∑ j : Fin n,
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) v j) = v := by
    rw [Finset.sum_eq_single i]
    · simp [ContinuousLinearMap.single]
    · intro j _ hji
      simp [ContinuousLinearMap.single, Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  have hval : sqrtNMeanCLM d n
      ((ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) v) =
      (Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹)) • v := by
    simp [sqrtNMeanCLM_apply, sampleMean, hsum, smul_smul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hval]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hcoef : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    field_simp [hsqrt]
    rw [sq, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n)]
  rw [hcoef]

lemma charFunDual_map_sampleStat {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : V d →L[ℝ] ℝ) :
    charFunDual ((sampleLaw (localMean μ n t) cov n).map (sampleStat (d := d) (n := n) μ)) L =
      Complex.exp ((L t : ℂ) * Complex.I - (Var[L; noiseLaw cov] : ℂ) / 2) := by
  classical
  let μn : V d := localMean μ n t
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let c : V d := -(Real.sqrt (n : ℝ) • μ)
  let sample : Measure (Fin n → V d) := sampleLaw μn cov n
  have hstat : (sample.map (sampleStat (d := d) (n := n) μ)) =
      (sample.map (sqrtNMeanCLM d n)).map (fun y : V d => y + c) := by
    rw [Measure.map_map (by fun_prop) (sqrtNMeanCLM d n).continuous.measurable]
    congr 1
    funext xs
    simp only [Function.comp_def]
    rw [sampleStat_eq_map]
    change sqrtNMeanCLM d n xs - Real.sqrt (n : ℝ) • μ = sqrtNMeanCLM d n xs + c
    simp [c, sub_eq_add_neg]
  rw [hstat, charFunDual_map_add_const, charFunDual_map]
  change charFunDual sample (L.comp (sqrtNMeanCLM d n)) * Complex.exp
      ((L c : ℂ) * Complex.I) = _
  dsimp only [sample, sampleLaw]
  rw [charFunDual_pi]
  have hfactor : ∀ i : Fin n,
      charFunDual (gaussianLaw μn cov)
        ((L.comp (sqrtNMeanCLM d n)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) =
      Complex.exp (((a * L μn : ℝ) : ℂ) * Complex.I -
        ((a ^ 2 * Var[L; noiseLaw cov] : ℝ) : ℂ) / 2) := by
    intro i
    rw [comp_sqrtNMeanCLM_single hn]
    rw [IsGaussian.charFunDual_eq]
    have hmeanC :
        (∫ x : V d, (((a • L) x : ℝ) : ℂ) ∂(gaussianLaw μn cov)) =
          ((a * L μn : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]
      have h1 : (fun x : V d => (a • L) x) = fun x => a * L x := by
        funext x
        simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [h1, MeasureTheory.integral_const_mul, integral_linear_gaussianLaw]
    have hvar :
        Var[⇑(a • L); gaussianLaw μn cov] =
          a ^ 2 * Var[L; noiseLaw cov] := by
      have h1 : (⇑(a • L) : V d → ℝ) = fun x => a * L x := by
        funext x
        simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [h1, ProbabilityTheory.variance_const_mul, variance_linear_gaussianLaw]
    rw [hmeanC, hvar]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i)]
  rw [← Complex.exp_sum]
  have hsum : (∑ i : Fin n,
      (((a * L μn : ℝ) : ℂ) * Complex.I -
        ((a ^ 2 * Var[L; noiseLaw cov] : ℝ) : ℂ) / 2)) =
      ((n : ℝ) * (a * L μn) : ℂ) * Complex.I -
        ((n : ℝ) * (a ^ 2 * Var[L; noiseLaw cov]) : ℂ) / 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hna : (n : ℝ) * a = Real.sqrt (n : ℝ) := by
    simp only [a]
    field_simp [hsqrt]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hna2 : (n : ℝ) * a ^ 2 = 1 := by
    simp only [a]
    field_simp [hsqrt]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hmeanC : (((n : ℝ) : ℂ) * ((a : ℂ) * (L μn : ℂ))) =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (L μn : ℂ) := by
    calc
      (((n : ℝ) : ℂ) * ((a : ℂ) * (L μn : ℂ)))
          = ((((n : ℝ) * a : ℝ) : ℂ) * (L μn : ℂ)) := by
              push_cast
              ring
      _ = ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (L μn : ℂ) := by rw [hna]
  have hvarC : (((n : ℝ) : ℂ) * ((a : ℂ) ^ 2 * (Var[L; noiseLaw cov] : ℂ))) =
      (Var[L; noiseLaw cov] : ℂ) := by
    calc
      (((n : ℝ) : ℂ) * ((a : ℂ) ^ 2 * (Var[L; noiseLaw cov] : ℂ)))
          = ((((n : ℝ) * a ^ 2 : ℝ) : ℂ) * (Var[L; noiseLaw cov] : ℂ)) := by
              push_cast
              ring
      _ = (Var[L; noiseLaw cov] : ℂ) := by rw [hna2]; simp
  rw [hmeanC, hvarC]
  have hLμn : L μn = L μ + a * L t := by
    simp only [μn, localMean, map_add, map_smul, smul_eq_mul, a]
  have hLc : L c = -(Real.sqrt (n : ℝ) * L μ) := by
    simp [c, map_smul, smul_eq_mul]
  have hsqrt_a : Real.sqrt (n : ℝ) * a = 1 := by
    simp only [a]
    field_simp [hsqrt]
  have hreal : Real.sqrt (n : ℝ) * L μn + L c = L t := by
    rw [hLμn, hLc]
    calc
      Real.sqrt (n : ℝ) * (L μ + a * L t) + -(Real.sqrt (n : ℝ) * L μ)
          = (Real.sqrt (n : ℝ) * L μ - Real.sqrt (n : ℝ) * L μ) +
              Real.sqrt (n : ℝ) * a * L t := by ring
      _ = L t := by rw [hsqrt_a]; ring
  have hcomplex : ((Real.sqrt (n : ℝ) * L μn : ℝ) : ℂ) * Complex.I +
      ((L c : ℝ) : ℂ) * Complex.I = (L t : ℂ) * Complex.I := by
    rw [← add_mul, ← Complex.ofReal_add, hreal]
  have hprod :
      ((Real.sqrt (n : ℝ) * L μn : ℝ) : ℂ) =
        (Real.sqrt (n : ℝ) : ℂ) * (L μn : ℂ) := by
    push_cast
    rfl
  rw [← hprod]
  calc
    Complex.exp (((Real.sqrt (n : ℝ) * L μn : ℝ) : ℂ) * Complex.I -
        (Var[L; noiseLaw cov] : ℂ) / 2) *
      Complex.exp ((L c : ℂ) * Complex.I)
        = Complex.exp (((Real.sqrt (n : ℝ) * L μn : ℝ) : ℂ) * Complex.I -
            (Var[L; noiseLaw cov] : ℂ) / 2 + (L c : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
    _ = Complex.exp ((L t : ℂ) * Complex.I - (Var[L; noiseLaw cov] : ℂ) / 2) := by
          congr 1
          linear_combination hcomplex

lemma map_sampleStat_eq_gaussianLaw {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (sampleLaw (localMean μ n t) cov n).map (sampleStat (d := d) (n := n) μ) =
      gaussianLaw t cov := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map_sampleStat hn]
  rw [IsGaussian.charFunDual_eq]
  have hmean : (∫ x : V d, (L x : ℂ) ∂(gaussianLaw t cov)) = (L t : ℂ) := by
    rw [integral_complex_ofReal, integral_linear_gaussianLaw]
  rw [hmean, variance_linear_gaussianLaw]

lemma exists_norm_bound_of_compact {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ Ω, ‖w‖ ≤ R := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : V d)
  refine ⟨max R 0, le_max_right _ _, fun w hw => ?_⟩
  have hw' := hR hw
  have hnorm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
  exact hnorm.trans (le_max_left _ _)

lemma abs_dot_le_sum_abs_mul_norm {d : ℕ} (v w : V d) :
    |dot v w| ≤ (∑ i : Fin d, |v i|) * ‖w‖ := by
  calc
    |dot v w| = |∑ i : Fin d, v i * w i| := rfl
    _ ≤ ∑ i : Fin d, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |v i| * |w i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul]
    _ ≤ ∑ i : Fin d, |v i| * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)
    _ = (∑ i : Fin d, |v i|) * ‖w‖ := by
      rw [Finset.sum_mul]

lemma integrable_dot_comp_of_mem_compact {d : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {w : α → V d} (hw_meas : Measurable w)
    (hw_mem : ∀ x, w x ∈ Ω) (v : V d) :
    Integrable (fun x => dot v (w x)) ν := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  have hmeas : AEStronglyMeasurable (fun x => dot v (w x)) ν := by
    simpa [Function.comp_def] using
      (dotCLM v).continuous.comp_aestronglyMeasurable hw_meas.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂ν, ‖dot v (w x)‖ ≤ (∑ i : Fin d, |v i|) * R := by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (abs_dot_le_sum_abs_mul_norm v (w x)).trans <|
      mul_le_mul_of_nonneg_left (hR (w x) (hw_mem x)) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  exact (integrable_const ((∑ i : Fin d, |v i|) * R)).mono' hmeas hbound

lemma measurable_condExp_sampleStat_factor {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (t : V d) (w : (Fin n → V d) → V d) :
    let ν := sampleLaw (localMean μ n t) cov n
    let raw := MeasureTheory.condExp
      (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance) ν w
    ∃ g : V d → V d, Measurable g ∧
      (g ∘ sampleStat (d := d) (n := n) μ) =ᵐ[ν] raw := by
  intro ν raw
  have hraw : StronglyMeasurable[MeasurableSpace.comap
      (sampleStat (d := d) (n := n) μ) inferInstance] raw := by
    simpa [raw] using (MeasureTheory.stronglyMeasurable_condExp :
      StronglyMeasurable[MeasurableSpace.comap
        (sampleStat (d := d) (n := n) μ) inferInstance]
        (MeasureTheory.condExp
          (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance) ν w))
  let g : V d → V d := Classical.choose (hraw.exists_eq_measurable_comp
    (f := sampleStat (d := d) (n := n) μ))
  refine ⟨g, ((Classical.choose_spec (hraw.exists_eq_measurable_comp
    (f := sampleStat (d := d) (n := n) μ))).1).measurable, ?_⟩
  have hcomp := (Classical.choose_spec (hraw.exists_eq_measurable_comp
    (f := sampleStat (d := d) (n := n) μ))).2
  filter_upwards with xs
  exact (congrFun hcomp xs).symm

lemma integral_gaussianLaw_eq_noiseLaw {d : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (g : V d → ℝ) (hg : Measurable g) :
    ∫ y : V d, g y ∂(gaussianLaw mean cov) =
      ∫ z : V d, g (mean + z) ∂(noiseLaw cov) := by
  unfold gaussianLaw
  rw [MeasureTheory.integral_map
    (by fun_prop : AEMeasurable (fun z : V d => mean + z) (noiseLaw cov))
    (hg.aestronglyMeasurable : AEStronglyMeasurable g
      (Measure.map (fun z : V d => mean + z) (noiseLaw cov)))]

lemma condExp_factor_shift_policy {d n : ℕ} (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) {w : (Fin n → V d) → V d}
    (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) :
    ∃ g : V d → V d, IsShiftPolicy Ω g ∧
      (g ∘ sampleStat (d := d) (n := n) μ) =ᵐ[sampleLaw (localMean μ n t) cov n]
        MeasureTheory.condExp
          (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance)
          (sampleLaw (localMean μ n t) cov n) w := by
  let ν := sampleLaw (localMean μ n t) cov n
  let raw := MeasureTheory.condExp
    (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance) ν w
  obtain ⟨g₀, hg₀_meas, hg₀_comp⟩ := measurable_condExp_sampleStat_factor μ cov t w
  have hne_keep : Ω.Nonempty := hne
  obtain ⟨w₀, hw₀⟩ := hne
  let g : V d → V d := fun y => by
    classical
    exact if g₀ y ∈ Ω then g₀ y else w₀
  have hg_meas : Measurable g := by
    classical
    have hset : MeasurableSet {y : V d | g₀ y ∈ Ω} :=
      hΩ.isClosed.measurableSet.preimage hg₀_meas
    simpa [g] using Measurable.ite hset hg₀_meas measurable_const
  have hg_mem : ∀ y, g y ∈ Ω := by
    intro y
    classical
    by_cases h : g₀ y ∈ Ω
    · simpa [g, h] using h
    · simpa [g, h] using hw₀
  have hw_int : Integrable w ν := by
    obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne_keep
    have hmeas : AEStronglyMeasurable w ν := hw_meas.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂ν, ‖w x‖ ≤ R := by
      filter_upwards with x
      exact hR (w x) (hw_mem x)
    exact (integrable_const R).mono' hmeas hbound
  have hraw_mem : ∀ᵐ xs ∂ν, raw xs ∈ Ω := by
    have hm : MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance ≤
        (inferInstance : MeasurableSpace (Fin n → V d)) :=
      (measurable_sampleStat μ).comap_le
    simpa [raw] using condExp_mem_convex_compact (μ := ν)
      (m := MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance)
      hm hΩ hconv hne_keep (f := w) hw_int (Filter.Eventually.of_forall hw_mem)
  have hcomp_mem : ∀ᵐ xs ∂ν, g₀ (sampleStat (d := d) (n := n) μ xs) ∈ Ω := by
    filter_upwards [hg₀_comp, hraw_mem] with xs hxs hmem
    have hxs' : g₀ (sampleStat (d := d) (n := n) μ xs) = raw xs := by
      simpa [Function.comp_def] using hxs
    rw [hxs']
    exact hmem
  have hg_comp : (g ∘ sampleStat (d := d) (n := n) μ) =ᵐ[ν] raw := by
    filter_upwards [hg₀_comp, hcomp_mem] with xs hxs hmem
    have hxs' : g₀ (sampleStat (d := d) (n := n) μ xs) = raw xs := by
      simpa [Function.comp_def] using hxs
    change g (sampleStat (d := d) (n := n) μ xs) = raw xs
    calc
      g (sampleStat (d := d) (n := n) μ xs) = g₀ (sampleStat (d := d) (n := n) μ xs) := by
        simp [g, hmem]
      _ = raw xs := hxs'
  exact ⟨g, ⟨hg_meas, hg_mem⟩, hg_comp⟩


noncomputable def sampleRisk {d : ℕ} (Ω : Set (V d)) (f : V d → ℝ) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t : V d) (w : (Fin n → V d) → V d) : ℝ :=
  ∫ xs, (n : ℝ) * (f (localMean μ n t) - dot (localMean μ n t) (w xs))
    ∂(sampleLaw (localMean μ n t) cov n)

def IsSamplePolicy {d n : ℕ} (Ω : Set (V d)) (w : (Fin n → V d) → V d) : Prop :=
  Measurable w ∧ ∀ xs, w xs ∈ Ω

noncomputable def sampleMinimax {d : ℕ} (Ω : Set (V d)) (f : V d → ℝ) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ w : (Fin n → V d) → V d, IsSamplePolicy Ω w ∧
    ∀ t ∈ B2 d M, sampleRisk Ω f μ cov n t w ≤ c }

def IsPriorOn {d : ℕ} (M : ℝ) (π : Measure (V d)) : Prop :=
  IsProbabilityMeasure π ∧ π (B2 d M) = 1

noncomputable def jointLaw {d : ℕ} (π : Measure (V d)) (cov : Matrix (Fin d) (Fin d) ℝ) :
    Measure (V d × V d) :=
  π.prod (noiseLaw cov)

instance isProb_jointLaw {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (jointLaw π cov) := by
  unfold jointLaw
  infer_instance

noncomputable def obsVar {d : ℕ} (p : V d × V d) : V d := p.1 + p.2

lemma measurable_obsVar {d : ℕ} : Measurable (obsVar (d := d)) := by
  unfold obsVar
  fun_prop

abbrev obsSigma (d : ℕ) : MeasurableSpace (V d × V d) :=
  MeasurableSpace.comap (obsVar (d := d)) inferInstance

noncomputable def posteriorMeanRaw {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) : V d × V d → V d :=
  MeasureTheory.condExp (MeasurableSpace.comap (obsVar (d := d)) inferInstance)
    (jointLaw π cov) (fun p => p.1)

lemma posteriorMeanRaw_stronglyMeasurable {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    StronglyMeasurable[MeasurableSpace.comap (obsVar (d := d)) inferInstance]
      (posteriorMeanRaw π cov) := by
  unfold posteriorMeanRaw
  exact MeasureTheory.stronglyMeasurable_condExp

noncomputable def posteriorMean {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) : V d → V d :=
  Classical.choose ((posteriorMeanRaw_stronglyMeasurable π cov).exists_eq_measurable_comp
    (f := obsVar (d := d)))

lemma posteriorMean_measurable {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) : Measurable (posteriorMean π cov) :=
  ((Classical.choose_spec ((posteriorMeanRaw_stronglyMeasurable π cov).exists_eq_measurable_comp
    (f := obsVar (d := d)))).1).measurable

lemma posteriorMean_comp_obs {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    posteriorMean π cov ∘ obsVar = posteriorMeanRaw π cov :=
  (Classical.choose_spec ((posteriorMeanRaw_stronglyMeasurable π cov).exists_eq_measurable_comp
    (f := obsVar (d := d)))).2.symm

lemma posteriorMean_comp_apply {d : ℕ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (p : V d × V d) :
    posteriorMean π cov (obsVar p) = posteriorMeanRaw π cov p := by
  simpa [Function.comp_def] using congrFun (posteriorMean_comp_obs π cov) p

lemma map_eval_sampleLaw {d n : ℕ} (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    (sampleLaw μ cov n).map (fun xs : Fin n → V d => xs i) = gaussianLaw μ cov := by
  unfold sampleLaw
  rw [Measure.pi_map_eval]
  simp

lemma isGaussian_sampleLaw {d n : ℕ} (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsGaussian (sampleLaw μ cov n) := by
  classical
  apply ProbabilityTheory.isGaussian_of_charFunDual_eq
  intro L
  let ν : Fin n → Measure (V d) := fun _ => gaussianLaw μ cov
  let Li : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  have hchar : charFunDual (sampleLaw μ cov n) L =
      ∏ i : Fin n, charFunDual (gaussianLaw μ cov) (Li i) := by
    unfold sampleLaw
    rw [MeasureTheory.charFunDual_pi]
  rw [hchar]
  have hfac : ∀ i : Fin n,
      charFunDual (gaussianLaw μ cov) (Li i) =
        Complex.exp (((Li i μ : ℝ) : ℂ) * Complex.I -
          ((Var[Li i; noiseLaw cov] : ℝ) : ℂ) / 2) := by
    intro i
    rw [IsGaussian.charFunDual_eq]
    rw [integral_complex_ofReal, integral_linear_gaussianLaw, variance_linear_gaussianLaw]
  simp_rw [hfac]
  rw [← Complex.exp_sum]
  let Xi : Fin n → (Fin n → V d) → ℝ := fun i xs => Li i (xs i)
  have hLdecomp : (fun xs : Fin n → V d => L xs) = fun xs => ∑ i : Fin n, Xi i xs := by
    funext xs
    have h := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => V d) L xs
    simpa [Xi, Li] using h.symm
  have hX_int : ∀ i : Fin n, Integrable (Xi i) (sampleLaw μ cov n) := by
    intro i
    have hLi : Integrable (Li i) (gaussianLaw μ cov) :=
      IsGaussian.integrable_dual (gaussianLaw μ cov) (Li i)
    have hcomp := MeasureTheory.integrable_comp_eval (μ := ν) (i := i) hLi
    simpa [Xi, Li, ν] using hcomp
  have hmean : (∫ xs : Fin n → V d, L xs ∂(sampleLaw μ cov n)) =
      ∑ i : Fin n, Li i μ := by
    rw [hLdecomp]
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hX_int i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmeas : AEStronglyMeasurable (Li i) (gaussianLaw μ cov) :=
      (Li i).continuous.aestronglyMeasurable
    have hcomp := MeasureTheory.integral_comp_eval (μ := ν) (i := i) hmeas
    have hint := integral_linear_gaussianLaw μ cov (Li i)
    calc
      ∫ xs : Fin n → V d, Li i (xs i) ∂(sampleLaw μ cov n)
          = ∫ y : V d, Li i y ∂(gaussianLaw μ cov) := by
              simpa [sampleLaw, ν] using hcomp
      _ = Li i μ := hint
  have hXi_memLp : ∀ i : Fin n, MemLp (Xi i) 2 (sampleLaw μ cov n) := by
    intro i
    have hLi : MemLp (Li i) 2 (gaussianLaw μ cov) :=
      IsGaussian.memLp_dual (gaussianLaw μ cov) (Li i) 2 (by simp)
    have hcomp := hLi.comp_measurePreserving (measurePreserving_eval ν i)
    simpa [Xi, Li, ν, Function.comp_def] using hcomp
  have hind_base : ProbabilityTheory.iIndepFun (fun i (xs : Fin n → V d) => xs i)
      (sampleLaw μ cov n) := by
    unfold sampleLaw
    exact ProbabilityTheory.iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hind_Xi : ProbabilityTheory.iIndepFun Xi (sampleLaw μ cov n) := by
    have hcomp := hind_base.comp (fun i => Li i) (fun i => (Li i).continuous.measurable)
    simpa [Xi, Function.comp_def] using hcomp
  have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j => Xi i ⟂ᵢ[sampleLaw μ cov n] Xi j) := by
    intro i _ j _ hij
    exact hind_Xi.indepFun hij
  have hvar_sum : Var[L; sampleLaw μ cov n] =
      ∑ i : Fin n, Var[Xi i; sampleLaw μ cov n] := by
    have hfun : (fun xs : Fin n → V d => L xs) = ∑ i ∈ Finset.univ, Xi i := by
      funext xs
      simpa using congrFun hLdecomp xs
    rw [show Var[L; sampleLaw μ cov n] =
        Var[(∑ i ∈ Finset.univ, Xi i); sampleLaw μ cov n] by congr 1]
    rw [ProbabilityTheory.IndepFun.variance_sum (μ := sampleLaw μ cov n)
      (X := Xi) (s := Finset.univ) (fun i _ => hXi_memLp i) hpair]
  have hvar_each : ∀ i : Fin n, Var[Xi i; sampleLaw μ cov n] =
      Var[Li i; noiseLaw cov] := by
    intro i
    have hmap := ProbabilityTheory.variance_map (X := Li i) (Y := fun xs : Fin n → V d => xs i)
      (μ := sampleLaw μ cov n) (Li i).continuous.aestronglyMeasurable.aemeasurable
      (measurable_pi_apply i).aemeasurable
    rw [map_eval_sampleLaw μ cov i] at hmap
    change Var[fun xs : Fin n → V d => Li i (xs i); sampleLaw μ cov n] = Var[Li i; noiseLaw cov]
    have hfun : (fun xs : Fin n → V d => Li i (xs i)) =
        (Li i ∘ fun xs : Fin n → V d => xs i) := rfl
    rw [hfun, ← hmap, variance_linear_gaussianLaw]
  have hvar : Var[L; sampleLaw μ cov n] =
      ∑ i : Fin n, Var[Li i; noiseLaw cov] := by
    rw [hvar_sum]
    exact Finset.sum_congr rfl fun i _ => hvar_each i
  rw [integral_complex_ofReal, hmean, hvar]
  congr 1
  have hsum_complex :
      (∑ x : Fin n,
        (((Li x μ : ℝ) : ℂ) * Complex.I -
          ((Var[Li x; noiseLaw cov] : ℝ) : ℂ) / 2)) =
      (((∑ x : Fin n, Li x μ : ℝ) : ℂ) * Complex.I -
        ((∑ x : Fin n, Var[Li x; noiseLaw cov] : ℝ) : ℂ) / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    simp only [← Complex.ofReal_sum]
  exact hsum_complex

lemma indepFun_of_pair_gaussian_cross_zero
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y)
    (hQ : IsGaussian (P.map (fun ω => (X ω, Y ω))))
    (hzero : ∀ (L1 : E →L[ℝ] ℝ) (L2 : F →L[ℝ] ℝ),
      cov[fun ω => L1 (X ω), fun ω => L2 (Y ω); P] = 0) :
    X ⟂ᵢ[P] Y := by
  classical
  let pairMap : Ω → E × F := fun ω => (X ω, Y ω)
  let Q : Measure (E × F) := P.map pairMap
  have hpair_meas : Measurable pairMap := hX.prodMk hY
  have hfst_meas : Measurable (ContinuousLinearMap.fst ℝ E F) := by fun_prop
  have hsnd_meas : Measurable (ContinuousLinearMap.snd ℝ E F) := by fun_prop
  have hmapX : Q.map (ContinuousLinearMap.fst ℝ E F) = P.map X := by
    simpa [Q, pairMap, Function.comp_def] using
      (Measure.map_map hfst_meas hpair_meas)
  have hmapY : Q.map (ContinuousLinearMap.snd ℝ E F) = P.map Y := by
    simpa [Q, pairMap, Function.comp_def] using
      (Measure.map_map hsnd_meas hpair_meas)
  have hXG : IsGaussian (P.map X) := by
    rw [← hmapX]
    infer_instance
  have hYG : IsGaussian (P.map Y) := by
    rw [← hmapY]
    infer_instance
  rw [ProbabilityTheory.indepFun_iff_charFunDual_prod
    hX.aemeasurable hY.aemeasurable]
  intro L
  let L1 : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E F)
  let L2 : F →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ E F)
  let A : E × F →L[ℝ] ℝ := L1.comp (ContinuousLinearMap.fst ℝ E F)
  let B : E × F →L[ℝ] ℝ := L2.comp (ContinuousLinearMap.snd ℝ E F)
  have hL_AB : L = A + B := by
    refine ContinuousLinearMap.ext fun p => ?_
    rcases p with ⟨e, f⟩
    change L (e, f) = L (e, 0) + L (0, f)
    conv_lhs =>
      rw [show (e, f) = (e, 0) + (0, f) by ext <;> simp]
    rw [map_add]
  have hcharL : charFunDual Q L = charFunDual Q (A + B) := by rw [hL_AB]
  have hcharA : charFunDual (Q.map (ContinuousLinearMap.fst ℝ E F)) L1 =
      charFunDual Q A := by
    simpa [A] using MeasureTheory.charFunDual_map
      (μ := Q) (ContinuousLinearMap.fst ℝ E F) L1
  have hcharB : charFunDual (Q.map (ContinuousLinearMap.snd ℝ E F)) L2 =
      charFunDual Q B := by
    simpa [B] using MeasureTheory.charFunDual_map
      (μ := Q) (ContinuousLinearMap.snd ℝ E F) L2
  have hA_int : Integrable A Q := IsGaussian.integrable_dual Q A
  have hB_int : Integrable B Q := IsGaussian.integrable_dual Q B
  have hA_memLp : MemLp A 2 Q := IsGaussian.memLp_dual Q A 2 (by simp)
  have hB_memLp : MemLp B 2 Q := IsGaussian.memLp_dual Q B 2 (by simp)
  have hzeroQ : cov[A, B; Q] = 0 := by
    have hXa : AEStronglyMeasurable A (P.map pairMap) := A.continuous.aestronglyMeasurable
    have hYa : AEStronglyMeasurable B (P.map pairMap) := B.continuous.aestronglyMeasurable
    have hcov := ProbabilityTheory.covariance_map (μ := P) (Z := pairMap)
      (X := A) (Y := B) hXa hYa hpair_meas.aemeasurable
    have hcompA : (⇑A ∘ pairMap) = fun ω => L1 (X ω) := by
      funext ω; simp [pairMap, A, Function.comp_def]
    have hcompB : (⇑B ∘ pairMap) = fun ω => L2 (Y ω) := by
      funext ω; simp [pairMap, B, Function.comp_def]
    have hzero' : cov[fun ω => L1 (X ω), fun ω => L2 (Y ω); P] = 0 := hzero L1 L2
    rw [show Q = P.map pairMap from rfl, hcov, hcompA, hcompB]
    exact hzero'
  have hmeanAB : (∫ p, (A + B) p ∂Q) = (∫ p, A p ∂Q) + (∫ p, B p ∂Q) := by
    simpa [ContinuousLinearMap.add_apply] using integral_add hA_int hB_int
  have hvarAB : Var[A + B; Q] = Var[A; Q] + Var[B; Q] := by
    have hv := ProbabilityTheory.variance_add (X := ⇑A) (Y := ⇑B) hA_memLp hB_memLp
    simpa [hzeroQ, ContinuousLinearMap.coe_add, Pi.add_apply] using hv
  rw [hcharL]
  rw [← hmapX, ← hmapY, hcharA, hcharB]
  rw [IsGaussian.charFunDual_eq (μ := Q) (A + B),
    IsGaussian.charFunDual_eq (μ := Q) A,
    IsGaussian.charFunDual_eq (μ := Q) B]
  rw [← Complex.exp_add]
  simp_rw [integral_complex_ofReal]
  rw [hmeanAB, hvarAB]
  congr 1
  push_cast
  ring

lemma isGaussian_map_affine {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [CompleteSpace B]
    {μ : Measure A} [IsGaussian μ] (M : A →L[ℝ] B) (c : B) :
    IsGaussian (μ.map (fun x => M x + c)) := by
  have hfun : (fun x => M x + c) = (fun y : B => y + c) ∘ M := rfl
  rw [hfun, ← Measure.map_map (by fun_prop : Measurable (fun y : B => y + c))
    M.continuous.measurable]
  infer_instance

lemma covariance_linear_noise {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (L M : V d →L[ℝ] ℝ) :
    cov[L, M; noiseLaw cov] =
      (Var[(L + M); noiseLaw cov] - Var[L; noiseLaw cov] - Var[M; noiseLaw cov]) / 2 := by
  have hv := ProbabilityTheory.variance_add (X := ⇑L) (Y := ⇑M)
    (memLp_noise_linear cov L) (memLp_noise_linear cov M)
  have hLM : Var[⇑(L + M); noiseLaw cov] = Var[⇑L + ⇑M; noiseLaw cov] := by
    congr 1
  rw [hLM]
  linarith

lemma covariance_linear_gaussianLaw {d : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L M : V d →L[ℝ] ℝ) :
    cov[L, M; gaussianLaw mean cov] = cov[L, M; noiseLaw cov] := by
  have hv := ProbabilityTheory.variance_add (X := ⇑L) (Y := ⇑M)
    (memLp_linear_gaussianLaw mean cov L) (memLp_linear_gaussianLaw mean cov M)
  have hv' := ProbabilityTheory.variance_add (X := ⇑L) (Y := ⇑M)
    (memLp_noise_linear cov L) (memLp_noise_linear cov M)
  have hL : Var[⇑L; gaussianLaw mean cov] = Var[⇑L; noiseLaw cov] :=
    variance_linear_gaussianLaw mean cov L
  have hM : Var[⇑M; gaussianLaw mean cov] = Var[⇑M; noiseLaw cov] :=
    variance_linear_gaussianLaw mean cov M
  have hLM : Var[⇑L + ⇑M; gaussianLaw mean cov] = Var[⇑L + ⇑M; noiseLaw cov] := by
    rw [show (⇑L + ⇑M : V d → ℝ) = ⇑(L + M) by ext x; rfl]
    exact variance_linear_gaussianLaw mean cov (L + M)
  rw [hLM, hL, hM] at hv
  linarith

lemma memLp_linear_sampleLaw {d n : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : (Fin n → V d) →L[ℝ] ℝ) :
    MemLp L 2 (sampleLaw mean cov n) := by
  haveI : IsGaussian (sampleLaw mean cov n) := isGaussian_sampleLaw mean cov
  exact IsGaussian.memLp_dual (sampleLaw mean cov n) L 2 (by simp)

lemma variance_linear_sampleLaw {d n : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : (Fin n → V d) →L[ℝ] ℝ) :
    Var[L; sampleLaw mean cov n] =
      ∑ i : Fin n, Var[L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i);
        noiseLaw cov] := by
  classical
  let Li : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  have hLdecomp : (fun xs : Fin n → V d => L xs) =
      fun xs => ∑ i : Fin n, Li i (xs i) := by
    funext xs
    have h := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => V d) L xs
    simpa [Li] using h.symm
  have hind_base : ProbabilityTheory.iIndepFun (fun i (xs : Fin n → V d) => xs i)
      (sampleLaw mean cov n) := by
    unfold sampleLaw
    exact ProbabilityTheory.iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hind_Xi : ProbabilityTheory.iIndepFun (fun i xs => Li i (xs i))
      (sampleLaw mean cov n) := by
    have hcomp := hind_base.comp (fun i => Li i) (fun i => (Li i).continuous.measurable)
    simpa [Function.comp_def] using hcomp
  have hXi_memLp : ∀ i : Fin n, MemLp (fun xs : Fin n → V d => Li i (xs i)) 2
      (sampleLaw mean cov n) := by
    intro i
    have hLi : MemLp (Li i) 2 (gaussianLaw mean cov) :=
      IsGaussian.memLp_dual (gaussianLaw mean cov) (Li i) 2 (by simp)
    have hcomp := hLi.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianLaw mean cov) i)
    simpa [Li, sampleLaw, Function.comp_def] using hcomp
  have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j => (fun xs : Fin n → V d => Li i (xs i)) ⟂ᵢ[sampleLaw mean cov n]
        (fun xs : Fin n → V d => Li j (xs j))) := by
    intro i _ j _ hij
    exact hind_Xi.indepFun hij
  have hvar_sum : Var[L; sampleLaw mean cov n] =
      ∑ i : Fin n, Var[fun xs : Fin n → V d => Li i (xs i); sampleLaw mean cov n] := by
    rw [show Var[L; sampleLaw mean cov n] =
        Var[(∑ i ∈ Finset.univ, fun xs : Fin n → V d => Li i (xs i));
          sampleLaw mean cov n] by
      congr 1
      funext xs
      simpa [Finset.sum_apply] using congrFun hLdecomp xs]
    rw [ProbabilityTheory.IndepFun.variance_sum (μ := sampleLaw mean cov n)
      (X := fun i xs => Li i (xs i)) (s := Finset.univ)
      (fun i _ => hXi_memLp i) hpair]
  have hvar_each : ∀ i : Fin n,
      Var[fun xs : Fin n → V d => Li i (xs i); sampleLaw mean cov n] =
        Var[Li i; noiseLaw cov] := by
    intro i
    have hmap := ProbabilityTheory.variance_map
      (X := Li i) (Y := fun xs : Fin n → V d => xs i)
      (μ := sampleLaw mean cov n) (Li i).continuous.aestronglyMeasurable.aemeasurable
      (measurable_pi_apply i).aemeasurable
    rw [map_eval_sampleLaw mean cov i] at hmap
    have hfun : (fun xs : Fin n → V d => Li i (xs i)) =
        (Li i ∘ fun xs : Fin n → V d => xs i) := rfl
    rw [hfun, ← hmap, variance_linear_gaussianLaw]
  rw [hvar_sum]
  exact Finset.sum_congr rfl fun i _ => hvar_each i

lemma covariance_linear_sampleLaw {d n : ℕ} (mean : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ)
    (L M : (Fin n → V d) →L[ℝ] ℝ) :
    cov[L, M; sampleLaw mean cov n] =
      ∑ i : Fin n,
        cov[L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i),
          M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i);
          noiseLaw cov] := by
  classical
  let Li : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  let Mi : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  have hV := ProbabilityTheory.variance_add (X := ⇑L) (Y := ⇑M)
    (memLp_linear_sampleLaw mean cov L) (memLp_linear_sampleLaw mean cov M)
  have hcov : cov[L, M; sampleLaw mean cov n] =
      (Var[L + M; sampleLaw mean cov n] - Var[L; sampleLaw mean cov n] -
        Var[M; sampleLaw mean cov n]) / 2 := by
    have hV' : Var[⇑L + ⇑M; sampleLaw mean cov n] =
        Var[⇑L; sampleLaw mean cov n] + 2 * cov[⇑L, ⇑M; sampleLaw mean cov n] +
          Var[⇑M; sampleLaw mean cov n] := hV
    have hVarLM : Var[L + M; sampleLaw mean cov n] =
        Var[⇑L + ⇑M; sampleLaw mean cov n] := by congr 1
    rw [hVarLM, hV']
    ring
  rw [hcov, variance_linear_sampleLaw, variance_linear_sampleLaw, variance_linear_sampleLaw]
  have hLi : ∀ i : Fin n,
      (L + M).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) =
      Li i + Mi i := by
    intro i; rfl
  simp_rw [hLi]
  have hvar_sum_LM : ∀ i, Var[Li i + Mi i; noiseLaw cov] =
      Var[Li i; noiseLaw cov] + Var[Mi i; noiseLaw cov] + 2 * cov[Li i, Mi i; noiseLaw cov] := by
    intro i
    have hv := ProbabilityTheory.variance_add (X := ⇑(Li i)) (Y := ⇑(Mi i))
      (memLp_noise_linear cov (Li i)) (memLp_noise_linear cov (Mi i))
    have hAB : Var[Li i + Mi i; noiseLaw cov] =
        Var[⇑(Li i) + ⇑(Mi i); noiseLaw cov] := by congr 1
    rw [hAB, hv]
    ring
  simp_rw [hvar_sum_LM]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [Li, Mi]
  rw [← Finset.mul_sum]
  ring

noncomputable def sampleResidualCLM (d n : ℕ) :
    (Fin n → V d) →L[ℝ] (Fin n → V d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xs i => xs i - sampleMean xs
      map_add' := by
        intro xs ys
        funext i
        simp only [sampleMean, Pi.add_apply, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro r xs
        funext i
        simp only [sampleMean, Pi.smul_apply, smul_sub, Finset.smul_sum, smul_smul]
        simp only [mul_comm ((n : ℝ)⁻¹) r, RingHom.id_apply] }

@[simp] lemma sampleResidualCLM_apply {d n : ℕ} (xs : Fin n → V d) (i : Fin n) :
    sampleResidualCLM d n xs i = xs i - sampleMean xs := rfl

lemma linear_sampleResidual_eq_sum {d n : ℕ} (L : (Fin n → V d) →L[ℝ] ℝ)
    (xs : Fin n → V d) :
    L (sampleResidualCLM d n xs) =
      ∑ j : Fin n,
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) j) -
          (n : ℝ)⁻¹ • (∑ i : Fin n,
            L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)))
          (xs j) := by
  classical
  let Li : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  have hdecomp : L (sampleResidualCLM d n xs) = ∑ i : Fin n, Li i (sampleResidualCLM d n xs i) := by
    have h := ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => V d) L (sampleResidualCLM d n xs)
    simpa [Li, ContinuousLinearMap.comp_apply] using h.symm
  rw [hdecomp]
  have hterm : ∀ i : Fin n, Li i (sampleResidualCLM d n xs i) =
      Li i (xs i) - (n : ℝ)⁻¹ * ∑ j : Fin n, Li i (xs j) := by
    intro i
    rw [sampleResidualCLM_apply, map_sub, sampleMean, map_smul, map_sum, smul_eq_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hRHS : (∑ j : Fin n,
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) j) -
          (n : ℝ)⁻¹ • (∑ i : Fin n,
            L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)))
          (xs j)) =
      (∑ j : Fin n, Li j (xs j)) -
        (∑ j : Fin n, (n : ℝ)⁻¹ * ∑ i : Fin n, Li i (xs j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Li, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hRHS]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma covariance_clm_sum_right {d : ℕ} {ι : Type*}
    (cov : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (A : V d →L[ℝ] ℝ)
    (B : ι → (V d →L[ℝ] ℝ)) :
    cov[A, ∑ i ∈ s, B i; noiseLaw cov] =
      ∑ i ∈ s, cov[A, B i; noiseLaw cov] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have hA : MemLp A 2 (noiseLaw cov) :=
        IsGaussian.memLp_dual (noiseLaw cov) A 2 (by simp)
      have hBa : MemLp (B a) 2 (noiseLaw cov) :=
        IsGaussian.memLp_dual (noiseLaw cov) (B a) 2 (by simp)
      have hBs : MemLp (fun v : V d => ∑ i ∈ s, (B i) v) 2 (noiseLaw cov) :=
        MeasureTheory.memLp_finset_sum s (fun i _ =>
          (IsGaussian.memLp_dual (noiseLaw cov) (B i) 2 (by simp)))
      rw [Finset.sum_insert ha]
      have hfun : (⇑(B a) + ∑ i ∈ s, ⇑(B i) : V d → ℝ) =
          fun v => (B a) v + ∑ i ∈ s, (B i) v := by
        funext v
        simp [Finset.sum_apply]
      have hadd : cov[⇑A, fun v => (B a) v + ∑ i ∈ s, (B i) v; noiseLaw cov] =
          cov[⇑A, ⇑(B a); noiseLaw cov] +
            cov[⇑A, fun v => ∑ i ∈ s, (B i) v; noiseLaw cov] := by
        simpa using
          ProbabilityTheory.covariance_add_right (μ := noiseLaw cov) hA hBa hBs
      rw [hfun, hadd]
      have hsum_eq : cov[⇑A, fun v => ∑ i ∈ s, (B i) v; noiseLaw cov] =
          cov[A, ∑ i ∈ s, B i; noiseLaw cov] := by
        congr 2
        funext v
        simp [Finset.sum_apply]
      rw [hsum_eq, ih]
      rw [Finset.sum_insert ha]

lemma covariance_clm_smul_right {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (A B : V d →L[ℝ] ℝ) :
    cov[A, c • B; noiseLaw cov] = c * cov[A, B; noiseLaw cov] := by
  simpa [ContinuousLinearMap.coe_smul, Pi.smul_apply, smul_eq_mul] using
    ProbabilityTheory.covariance_smul_right (μ := noiseLaw cov) (X := ⇑A) (Y := ⇑B) c

lemma covariance_clm_smul_left {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (A B : V d →L[ℝ] ℝ) :
    cov[c • A, B; noiseLaw cov] = c * cov[A, B; noiseLaw cov] := by
  simpa [ContinuousLinearMap.coe_smul, Pi.smul_apply, smul_eq_mul] using
    ProbabilityTheory.covariance_smul_left (μ := noiseLaw cov) (X := ⇑A) (Y := ⇑B) c

lemma covariance_clm_sub_right {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (A B C : V d →L[ℝ] ℝ) :
    cov[A, B - C; noiseLaw cov] = cov[A, B; noiseLaw cov] - cov[A, C; noiseLaw cov] := by
  have hA : MemLp A 2 (noiseLaw cov) :=
    IsGaussian.memLp_dual (noiseLaw cov) A 2 (by simp)
  have hB : MemLp B 2 (noiseLaw cov) :=
    IsGaussian.memLp_dual (noiseLaw cov) B 2 (by simp)
  have hC : MemLp C 2 (noiseLaw cov) :=
    IsGaussian.memLp_dual (noiseLaw cov) C 2 (by simp)
  have hCneg : MemLp (fun v : V d => (-1 : ℝ) * C v) 2 (noiseLaw cov) := by
    simpa [ContinuousLinearMap.smul_apply, smul_eq_mul] using
      (IsGaussian.memLp_dual (noiseLaw cov) ((-1 : ℝ) • C) 2 (by simp))
  have hadd : cov[⇑A, (fun v : V d => B v) + (fun v : V d => (-1 : ℝ) * C v);
      noiseLaw cov] = cov[⇑A, ⇑B; noiseLaw cov] +
        cov[⇑A, fun v : V d => (-1 : ℝ) * C v; noiseLaw cov] := by
    simpa using
      ProbabilityTheory.covariance_add_right (μ := noiseLaw cov) hA hB hCneg
  have hfun : (fun v : V d => B v - C v) = fun v => B v + (-1 : ℝ) * C v := by
    funext v
    ring
  change cov[⇑A, fun v : V d => B v - C v; noiseLaw cov] =
    cov[A, B; noiseLaw cov] - cov[A, C; noiseLaw cov]
  rw [hfun]
  calc
    cov[⇑A, fun v : V d => B v + (-1 : ℝ) * C v; noiseLaw cov]
        = cov[⇑A, ⇑B; noiseLaw cov] +
          cov[⇑A, fun v : V d => (-1 : ℝ) * C v; noiseLaw cov] := hadd
    _ = cov[A, B; noiseLaw cov] + (-1 : ℝ) * cov[A, C; noiseLaw cov] := by
          rw [ProbabilityTheory.covariance_const_mul_right]
    _ = cov[A, B; noiseLaw cov] - cov[A, C; noiseLaw cov] := by ring

lemma comp_sampleResidualCLM_single {d n : ℕ}
    (M : (Fin n → V d) →L[ℝ] ℝ) (j : Fin n) :
    (M.comp (sampleResidualCLM d n)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) j) =
      M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) j) -
        (n : ℝ)⁻¹ • (∑ i : Fin n,
          M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) := by
  classical
  ext v
  let e : Fin n → (Fin n → V d) := fun i =>
    ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i v
  have hsum : (∑ k : Fin n, (e j) k) = v := by
    rw [Finset.sum_eq_single j]
    · simp [e, ContinuousLinearMap.single]
    · intro k _ hkj
      simp [e, ContinuousLinearMap.single, hkj]
    · intro hj
      simp at hj
  have hdecomp : M (sampleResidualCLM d n (e j)) =
      ∑ i : Fin n, (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i))
        (sampleResidualCLM d n (e j) i) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => V d) M
        (sampleResidualCLM d n (e j))).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdecomp]
  have hterm : ∀ i : Fin n,
      (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i))
          (sampleResidualCLM d n (e j) i) =
        (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) (e j i) -
          (n : ℝ)⁻¹ * (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) v := by
    intro i
    rw [sampleResidualCLM_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [sampleMean]
    have hmean : (n : ℝ)⁻¹ • (∑ k : Fin n, (e j) k) = (n : ℝ)⁻¹ • v := by
      rw [hsum]
    rw [hmean]
    simp only [map_sub, map_smul, smul_eq_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfirst : (∑ i : Fin n,
      (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) (e j i)) =
      (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) j)) v := by
    rw [Finset.sum_eq_single j]
    · simp [e, ContinuousLinearMap.single]
    · intro i _ hij
      simp [e, ContinuousLinearMap.single, hij]
    · intro hj
      simp at hj
  have hsecond : (∑ i : Fin n,
      (n : ℝ)⁻¹ * (M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) v) =
      (n : ℝ)⁻¹ * (∑ i : Fin n,
        M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)) v := by
    rw [ContinuousLinearMap.sum_apply, Finset.mul_sum]
  rw [hfirst, hsecond]
  simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul]

lemma cov_sampleStat_residual {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (L : V d →L[ℝ] ℝ)
    (M : (Fin n → V d) →L[ℝ] ℝ) :
    cov[fun xs => L (sampleStat (d := d) (n := n) μ xs),
        fun xs => M (sampleResidualCLM d n xs);
        sampleLaw (localMean μ n t) cov n] = 0 := by
  classical
  let L1 : (Fin n → V d) →L[ℝ] ℝ := L.comp (sqrtNMeanCLM d n)
  let L2 : (Fin n → V d) →L[ℝ] ℝ := M.comp (sampleResidualCLM d n)
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  have hLstat : (fun xs : Fin n → V d => L (sampleStat (d := d) (n := n) μ xs)) =
      fun xs => L1 xs + (-(L (Real.sqrt (n : ℝ) • μ))) := by
    funext xs
    rw [sampleStat_eq_map]
    simp [sampleStatMap, L1, map_sub, sub_eq_add_neg]
  have hint : Integrable (fun xs : Fin n → V d => L1 xs) ν := by
    haveI : IsGaussian ν := by
      dsimp [ν]
      exact isGaussian_sampleLaw (localMean μ n t) cov
    exact (IsGaussian.memLp_dual ν L1 2 (by simp)).integrable (by simp)
  rw [hLstat]
  change cov[fun xs => L1 xs + (-(L (Real.sqrt (n : ℝ) • μ))),
    fun xs => L2 xs; ν] = 0
  rw [ProbabilityTheory.covariance_add_const_left (μ := ν) (X := fun xs => L1 xs)
    (Y := fun xs => L2 xs) hint]
  change cov[L1, L2; sampleLaw (localMean μ n t) cov n] = 0
  rw [covariance_linear_sampleLaw]
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let Mi : Fin n → (V d →L[ℝ] ℝ) := fun i =>
    M.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i)
  let avg : V d →L[ℝ] ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, Mi i
  have hleft : ∀ i : Fin n,
      L1.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) = a • L := by
    intro i
    exact comp_sqrtNMeanCLM_single hn L i
  have hright : ∀ i : Fin n,
      L2.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => V d) i) = Mi i - avg := by
    intro i
    have h := comp_sampleResidualCLM_single M i
    simpa [L2, Mi, avg] using h
  simp_rw [hleft, hright]
  have hterm : ∀ i : Fin n,
      cov[a • L, Mi i - avg; noiseLaw cov] =
        a * cov[L, Mi i; noiseLaw cov] - a * cov[L, avg; noiseLaw cov] := by
    intro i
    rw [covariance_clm_sub_right, covariance_clm_smul_left, covariance_clm_smul_left]
  have htermsum : (∑ i : Fin n, cov[⇑(a • L), ⇑(Mi i - avg); noiseLaw cov]) =
      ∑ i : Fin n, (a * cov[L, Mi i; noiseLaw cov] -
        a * cov[L, avg; noiseLaw cov]) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoe : (⇑(Mi i - avg) : V d → ℝ) = ⇑(Mi i) - ⇑avg := by
      ext v
      rfl
    rw [hcoe]
    exact hterm i
  rw [htermsum, Finset.sum_sub_distrib]
  have hsumMi : (∑ i : Fin n, cov[L, Mi i; noiseLaw cov]) =
      cov[L, fun v : V d => ∑ i : Fin n, Mi i v; noiseLaw cov] := by
    symm
    have hfun : (fun v : V d => ∑ i : Fin n, Mi i v) = ∑ i : Fin n, ⇑(Mi i) := by
      ext v
      simp [Finset.sum_apply]
    rw [hfun]
    exact covariance_clm_sum_right cov Finset.univ L Mi
  have havg : cov[L, avg; noiseLaw cov] =
      (n : ℝ)⁻¹ * ∑ i : Fin n, cov[L, Mi i; noiseLaw cov] := by
    dsimp [avg]
    rw [covariance_clm_smul_right]
    congr 1
    have hsumCoe : (⇑(∑ i : Fin n, Mi i) : V d → ℝ) =
        fun v : V d => ∑ i : Fin n, Mi i v := by
      ext v
      simp [Finset.sum_apply]
    rw [hsumCoe]
    exact hsumMi.symm
  have hfirst : (∑ i : Fin n, a * cov[L, Mi i; noiseLaw cov]) =
      a * cov[L, fun v : V d => ∑ i : Fin n, Mi i v; noiseLaw cov] := by
    rw [← Finset.mul_sum, hsumMi]
  have hsecond : (∑ i : Fin n, a * cov[L, avg; noiseLaw cov]) =
      a * cov[L, fun v : V d => ∑ i : Fin n, Mi i v; noiseLaw cov] := by
    rw [← Finset.mul_sum]
    congr 1
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul, havg]
    field_simp [hnR]
    exact hsumMi
  rw [hfirst, hsecond, sub_self]

lemma indepFun_sampleStat_residual {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    sampleStat (d := d) (n := n) μ ⟂ᵢ[sampleLaw (localMean μ n t) cov n]
      sampleResidualCLM d n := by
  classical
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let pairMap : (Fin n → V d) → (V d × (Fin n → V d)) :=
    fun xs => (sampleStat (d := d) (n := n) μ xs, sampleResidualCLM d n xs)
  let A : (Fin n → V d) →L[ℝ] (V d × (Fin n → V d)) :=
    (sqrtNMeanCLM d n).prod (sampleResidualCLM d n)
  have hpair_affine : pairMap = fun xs => A xs + (-(Real.sqrt (n : ℝ) • μ), 0) := by
    funext xs
    ext
    · simp [pairMap, A, sampleStat_eq_map, sampleStatMap, sub_eq_add_neg]
    · simp [pairMap, A]
  have hGaussian : IsGaussian (ν.map pairMap) := by
    rw [hpair_affine]
    haveI : IsGaussian ν := by
      dsimp [ν]
      exact isGaussian_sampleLaw (localMean μ n t) cov
    exact isGaussian_map_affine A (-(Real.sqrt (n : ℝ) • μ), 0)
  have hzero : ∀ (L : V d →L[ℝ] ℝ) (M : (Fin n → V d) →L[ℝ] ℝ),
      cov[fun xs => L (sampleStat (d := d) (n := n) μ xs),
        fun xs => M (sampleResidualCLM d n xs); ν] = 0 := by
    intro L M
    exact cov_sampleStat_residual hn μ t cov L M
  have hmain := indepFun_of_pair_gaussian_cross_zero
    (P := ν) (X := sampleStat (d := d) (n := n) μ) (Y := sampleResidualCLM d n)
    (measurable_sampleStat μ) (sampleResidualCLM d n).continuous.measurable
    hGaussian hzero
  exact hmain

lemma sampleStat_eq_sum_smul_sub {d n : ℕ} (μ : V d) (xs : Fin n → V d) :
    sampleStat μ xs =
      (∑ i : Fin n, ((Real.sqrt (n : ℝ)) * (n : ℝ)⁻¹) • xs i) -
        Real.sqrt (n : ℝ) • μ := by
  simp only [sampleStat, sampleMean, smul_sub, ← Finset.smul_sum, smul_smul]

/-! ## Passing from full-sample policies to conditional-expectation policies -/

lemma integrable_comp_of_mem_compact {d : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {w : α → V d} (hw_meas : Measurable w)
    (hw_mem : ∀ x, w x ∈ Ω) : Integrable w ν := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  have hmeas : AEStronglyMeasurable w ν := hw_meas.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂ν, ‖w x‖ ≤ R := by
    filter_upwards with x
    exact hR (w x) (hw_mem x)
  exact (integrable_const R).mono' hmeas hbound

lemma integral_linear_condExp_eq {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (t : V d) {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) {w : (Fin n → V d) → V d}
    (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) (x : V d) :
    ∫ xs, dot x (w xs) ∂(sampleLaw (localMean μ n t) cov n) =
      ∫ xs, dot x (MeasureTheory.condExp
        (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance)
        (sampleLaw (localMean μ n t) cov n) w xs)
        ∂(sampleLaw (localMean μ n t) cov n) := by
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let L : V d →L[ℝ] ℝ := dotCLM x
  have hw_int : Integrable w ν :=
    integrable_comp_of_mem_compact hΩ hne hw_meas hw_mem
  let m := MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance
  have hcomm : (L ∘ MeasureTheory.condExp m ν w) =ᵐ[ν]
      MeasureTheory.condExp m ν (L ∘ w) :=
    L.comp_condExp_comm hw_int
  have hint1 : ∫ xs, L (w xs) ∂ν = ∫ xs, MeasureTheory.condExp m ν (L ∘ w) xs ∂ν := by
    rw [MeasureTheory.integral_condExp ((measurable_sampleStat (d := d) (n := n) μ).comap_le)]
    rfl
  have hcongr : ∫ xs, MeasureTheory.condExp m ν (L ∘ w) xs ∂ν =
      ∫ xs, L (MeasureTheory.condExp m ν w xs) ∂ν := by
    exact (MeasureTheory.integral_congr_ae hcomm).symm
  simpa [L, ν, m, ContinuousLinearMap.comp_apply, Function.comp_def] using
    hint1.trans hcongr

lemma sampleRisk_eq_shiftRisk_of_condExp {d n : ℕ} (Ω : Set (V d)) (f : V d → ℝ)
    (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (t : V d)
    (hn : 0 < n)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) {w : (Fin n → V d) → V d}
    (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) {g : V d → V d}
    (hg : IsShiftPolicy Ω g)
    (hcomp : (g ∘ sampleStat (d := d) (n := n) μ) =ᵐ[sampleLaw (localMean μ n t) cov n]
      MeasureTheory.condExp
        (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance)
        (sampleLaw (localMean μ n t) cov n) w) :
    sampleRisk Ω f μ cov n t w = shiftRisk Ω f μ cov n t g := by
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let x : V d := localMean μ n t
  have hw_dot_int : Integrable (fun xs => dot x (w xs)) ν :=
    integrable_dot_comp_of_mem_compact hΩ hne hw_meas hw_mem x
  have hg_meas : Measurable g := hg.1
  have hg_mem : ∀ z, g z ∈ Ω := hg.2
  have hg_int : Integrable (fun z : V d => dot x (g (t + z))) (noiseLaw cov) := by
    have hm : Measurable (fun z : V d => g (t + z)) := hg_meas.comp (measurable_const.add measurable_id)
    simpa [Function.comp_def] using
      integrable_dot_comp_of_mem_compact hΩ hne hm (fun z => hg_mem (t + z)) x
  have hsample_int : Integrable (fun xs => (n : ℝ) *
      (f x - dot x (w xs))) ν := by
    have h1 : Integrable (fun xs => (n : ℝ) * dot x (w xs)) ν := hw_dot_int.const_mul _
    have h2 : Integrable (fun xs : Fin n → V d => (n : ℝ) * f x) ν := integrable_const _
    simpa [mul_sub] using h2.sub h1
  have hshift_int : Integrable (fun z : V d => (n : ℝ) *
      (f x - dot x (g (t + z)))) (noiseLaw cov) := by
    have h1 : Integrable (fun z : V d => (n : ℝ) * dot x (g (t + z))) (noiseLaw cov) :=
      hg_int.const_mul _
    have h2 : Integrable (fun z : V d => (n : ℝ) * f x) (noiseLaw cov) := integrable_const _
    simpa [mul_sub] using h2.sub h1
  have hsample_expand : sampleRisk Ω f μ cov n t w =
      ∫ xs, ((n : ℝ) * f x - (n : ℝ) * dot x (w xs)) ∂ν := by
    unfold sampleRisk
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun xs => ?_)
    ring
  have hshift_expand : shiftRisk Ω f μ cov n t g =
      ∫ z, ((n : ℝ) * f x - (n : ℝ) * dot x (g (t + z))) ∂(noiseLaw cov) := by
    unfold shiftRisk
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [hsample_expand, hshift_expand]
  have hsample_split : ∫ xs, ((n : ℝ) * f x - (n : ℝ) * dot x (w xs)) ∂ν =
      (n : ℝ) * f x - (n : ℝ) * ∫ xs, dot x (w xs) ∂ν := by
    haveI : IsProbabilityMeasure ν := by
      dsimp [ν]
      infer_instance
    have hconst : ∫ _ : Fin n → V d, ((n : ℝ) * f x) ∂ν = (n : ℝ) * f x := by
      rw [MeasureTheory.integral_const]
      simp
    calc
      ∫ xs, ((n : ℝ) * f x - (n : ℝ) * dot x (w xs)) ∂ν
          = ∫ xs : Fin n → V d, ((n : ℝ) * f x) ∂ν -
              ∫ xs : Fin n → V d, ((n : ℝ) * dot x (w xs)) ∂ν :=
            MeasureTheory.integral_sub (integrable_const _) (hw_dot_int.const_mul _)
      _ = (n : ℝ) * f x - (n : ℝ) * ∫ xs, dot x (w xs) ∂ν := by
            rw [hconst, MeasureTheory.integral_const_mul]
  have hshift_split : ∫ z, ((n : ℝ) * f x - (n : ℝ) * dot x (g (t + z))) ∂(noiseLaw cov) =
      (n : ℝ) * f x - (n : ℝ) * ∫ z, dot x (g (t + z)) ∂(noiseLaw cov) := by
    have hconst : ∫ _ : V d, ((n : ℝ) * f x) ∂(noiseLaw cov) = (n : ℝ) * f x := by
      rw [MeasureTheory.integral_const]
      simp
    calc
      ∫ z : V d, ((n : ℝ) * f x - (n : ℝ) * dot x (g (t + z))) ∂(noiseLaw cov)
          = ∫ z : V d, ((n : ℝ) * f x) ∂(noiseLaw cov) -
              ∫ z : V d, ((n : ℝ) * dot x (g (t + z))) ∂(noiseLaw cov) :=
            MeasureTheory.integral_sub (integrable_const _) (hg_int.const_mul _)
      _ = (n : ℝ) * f x - (n : ℝ) * ∫ z, dot x (g (t + z)) ∂(noiseLaw cov) := by
            rw [hconst, MeasureTheory.integral_const_mul]
  rw [hsample_split, hshift_split]
  congr 2
  have hdotg_meas : Measurable (fun y : V d => dot x (g y)) := by
    exact (continuous_dot_uncurry d).measurable.comp (measurable_const.prodMk hg_meas)
  calc
    ∫ xs, dot x (w xs) ∂ν
        = ∫ xs, dot x (MeasureTheory.condExp
            (MeasurableSpace.comap (sampleStat (d := d) (n := n) μ) inferInstance) ν w xs) ∂ν :=
          integral_linear_condExp_eq μ cov t hΩ hne hw_meas hw_mem x
    _ = ∫ xs, dot x ((g ∘ sampleStat (d := d) (n := n) μ) xs) ∂ν := by
          exact MeasureTheory.integral_congr_ae (hcomp.symm.mono fun xs hxs =>
            congrArg (fun v => dot x v) hxs)
    _ = ∫ y, dot x (g y) ∂(ν.map (sampleStat (d := d) (n := n) μ)) := by
          simpa only [Function.comp_apply] using
            (MeasureTheory.integral_map
              (measurable_sampleStat (d := d) (n := n) μ).aemeasurable
              (hdotg_meas.aestronglyMeasurable)).symm
    _ = ∫ y, dot x (g y) ∂(gaussianLaw t cov) := by
          rw [show ν = sampleLaw (localMean μ n t) cov n from rfl,
            map_sampleStat_eq_gaussianLaw hn μ t cov]
    _ = ∫ z, dot x (g (t + z)) ∂(noiseLaw cov) := by
          exact integral_gaussianLaw_eq_noiseLaw t cov (fun y => dot x (g y)) hdotg_meas

/-! ## A globally measurable maximizing selection -/

noncomputable def argmaxPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) : V d → V d :=
  Classical.choose (measurable_argmax_selection hΩ hne)

lemma argmaxPolicy_measurable {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) : Measurable (argmaxPolicy hΩ hne) :=
  (Classical.choose_spec (measurable_argmax_selection hΩ hne)).1

lemma argmaxPolicy_mem {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (z : V d) : argmaxPolicy hΩ hne z ∈ Ω :=
  ((Classical.choose_spec (measurable_argmax_selection hΩ hne)).2 z).1

lemma argmaxPolicy_max {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (z : V d) {w : V d} (hw : w ∈ Ω) :
    dot z w ≤ dot z (argmaxPolicy hΩ hne z) :=
  ((Classical.choose_spec (measurable_argmax_selection hΩ hne)).2 z).2 w hw

lemma argmaxPolicy_dot_eq_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (z : V d) :
    dot z (argmaxPolicy hΩ hne z) = support Ω z := by
  apply le_antisymm
  · exact le_support hΩ (argmaxPolicy_mem hΩ hne z)
  · obtain ⟨w, hwΩ, hwz⟩ := support_attained hΩ hne z
    rw [← hwz]
    exact argmaxPolicy_max hΩ hne z hwΩ

lemma support_eq_argmaxPolicy_dot {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (z : V d) :
    support Ω z = dot z (argmaxPolicy hΩ hne z) :=
  (argmaxPolicy_dot_eq_support hΩ hne z).symm

lemma argmaxPolicy_comp_localMean_measurable {d n : ℕ} {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d) :
    Measurable (fun y : V d => argmaxPolicy hΩ hne (localMean μ n y)) := by
  exact (argmaxPolicy_measurable hΩ hne).comp
    (measurable_const.add (measurable_const.smul measurable_id))

/-! ## Rao--Blackwell reduction to the sample statistic -/

noncomputable def residualLaw (d n : ℕ) (cov : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Fin n → V d) :=
  (sampleLaw (0 : V d) cov n).map (sampleResidualCLM d n)

instance isProb_residualLaw {d n : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (residualLaw d n cov) := by
  unfold residualLaw
  exact MeasureTheory.Measure.isProbabilityMeasure_map
    (sampleResidualCLM d n).continuous.measurable.aemeasurable

lemma gaussianLaw_eq_shift {d : ℕ} (mean : V d) (cov : Matrix (Fin d) (Fin d) ℝ) :
    gaussianLaw mean cov = (gaussianLaw (0 : V d) cov).map (fun z : V d => mean + z) := by
  unfold gaussianLaw
  rw [Measure.map_map (by fun_prop : Measurable (fun z : V d => mean + z))
    (by fun_prop : Measurable (fun z : V d => (0 : V d) + z))]
  congr 1
  funext z
  simp

lemma sampleLaw_localMean_eq_shift {d n : ℕ} (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    sampleLaw (localMean μ n t) cov n =
      (sampleLaw (0 : V d) cov n).map
        (fun xs : Fin n → V d => fun i => localMean μ n t + xs i) := by
  unfold sampleLaw
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin n => gaussianLaw (0 : V d) cov)
    (f := fun _ (z : V d) => localMean μ n t + z)
    (by intro i; exact (measurable_const.add measurable_id).aemeasurable)
  rw [show (fun (xs : Fin n → V d) i => localMean μ n t + xs i) =
      fun xs i => (fun z : V d => localMean μ n t + z) (xs i) by rfl]
  rw [hmap]
  congr 1
  funext i
  exact gaussianLaw_eq_shift (localMean μ n t) cov

lemma sampleResidualCLM_shift {d n : ℕ} (hn : 0 < n) (m : V d) (xs : Fin n → V d) :
    sampleResidualCLM d n (fun i => m + xs i) = sampleResidualCLM d n xs := by
  funext i
  have hmean : sampleMean (fun j : Fin n => m + xs j) = m + sampleMean xs := by
    have hsum : (∑ j : Fin n, (m + xs j)) = n • m + ∑ j : Fin n, xs j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [sampleMean, hsum, smul_add]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← Nat.cast_smul_eq_nsmul ℝ n m, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  simp only [sampleResidualCLM_apply, hmean]
  abel

lemma map_sampleResidual_localMean_eq {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (sampleLaw (localMean μ n t) cov n).map (sampleResidualCLM d n) =
      residualLaw d n cov := by
  rw [sampleLaw_localMean_eq_shift]
  have hmeasShift : Measurable
      (fun xs : Fin n → V d => fun i => localMean μ n t + xs i) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_const.add (measurable_pi_apply i)
  rw [Measure.map_map (sampleResidualCLM d n).continuous.measurable hmeasShift]
  have hcomp : (fun xs : Fin n → V d =>
      sampleResidualCLM d n (fun i => localMean μ n t + xs i)) = sampleResidualCLM d n := by
    funext xs
    exact sampleResidualCLM_shift hn (localMean μ n t) xs
  rw [show (⇑(sampleResidualCLM d n) ∘
      (fun xs : Fin n → V d => fun i => localMean μ n t + xs i)) =
      sampleResidualCLM d n by
    simpa [Function.comp_def] using hcomp]
  rfl

lemma map_pair_sampleStat_residual {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (sampleLaw (localMean μ n t) cov n).map
        (fun xs => (sampleStat (d := d) (n := n) μ xs, sampleResidualCLM d n xs)) =
      (gaussianLaw t cov).prod (residualLaw d n cov) := by
  have hind := indepFun_sampleStat_residual hn μ t cov
  have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (μ := sampleLaw (localMean μ n t) cov n)
    (f := sampleStat (d := d) (n := n) μ) (g := sampleResidualCLM d n)
    (measurable_sampleStat μ).aemeasurable
    (sampleResidualCLM d n).continuous.measurable.aemeasurable).1 hind
  rw [hprod, map_sampleStat_eq_gaussianLaw hn μ t cov,
    map_sampleResidual_localMean_eq hn μ t cov]

noncomputable def reconstructSample {d n : ℕ} (μ y : V d) (r : Fin n → V d) :
    Fin n → V d :=
  fun i => μ + (Real.sqrt (n : ℝ))⁻¹ • y + r i

lemma reconstructSample_sampleStat_residual {d n : ℕ} (hn : 0 < n) (μ : V d)
    (xs : Fin n → V d) :
    reconstructSample μ (sampleStat (d := d) (n := n) μ xs)
      (sampleResidualCLM d n xs) = xs := by
  funext i
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  change μ + (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (sampleMean xs - μ)) +
      (xs i - sampleMean xs) = xs i
  rw [smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
  abel

noncomputable def residualAveragePolicy {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (w : (Fin n → V d) → V d) : V d → V d :=
  fun y => ∫ r, w (reconstructSample μ y r) ∂(residualLaw d n cov)

lemma residualAveragePolicy_measurable {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {w : (Fin n → V d) → V d} (hw_meas : Measurable w) :
    Measurable (residualAveragePolicy μ cov w) := by
  have hcont : Continuous
      (fun p : V d × (Fin n → V d) => reconstructSample μ p.1 p.2) := by
    rw [continuous_pi_iff]
    intro i
    simp only [reconstructSample]
    fun_prop
  have hstrong : StronglyMeasurable
      (fun p : V d × (Fin n → V d) => w (reconstructSample μ p.1 p.2)) :=
    (hw_meas.comp hcont.measurable).stronglyMeasurable
  simpa [residualAveragePolicy] using
    (hstrong.integral_prod_right' (ν := residualLaw d n cov)).measurable

lemma residualAveragePolicy_mem {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    {w : (Fin n → V d) → V d} (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) :
    ∀ y, residualAveragePolicy μ cov w y ∈ Ω := by
  intro y
  unfold residualAveragePolicy
  have hrec_meas : Measurable (fun r : Fin n → V d => reconstructSample μ y r) := by
    rw [measurable_pi_iff]
    intro i
    simp only [reconstructSample]
    fun_prop
  have hmeas : Measurable (fun r : Fin n → V d => w (reconstructSample μ y r)) :=
    hw_meas.comp hrec_meas
  have hint : Integrable (fun r : Fin n → V d => w (reconstructSample μ y r))
      (residualLaw d n cov) :=
    integrable_comp_of_mem_compact hΩ hne hmeas (fun r => hw_mem _)
  exact hconv.integral_mem hΩ.isClosed (Filter.Eventually.of_forall fun r => hw_mem _) hint

lemma integrable_reconstructSample_comp {d n : ℕ} (μ : V d) (y : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) {w : (Fin n → V d) → V d}
    (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) :
    Integrable (fun r : Fin n → V d => w (reconstructSample μ y r))
      (residualLaw d n cov) := by
  have hrec_meas : Measurable (fun r : Fin n → V d => reconstructSample μ y r) := by
    rw [measurable_pi_iff]
    intro i
    simp only [reconstructSample]
    fun_prop
  exact integrable_comp_of_mem_compact hΩ hne (hw_meas.comp hrec_meas)
    (fun r => hw_mem _)

lemma integral_dot_eq_residualAveragePolicy {d n : ℕ} (hn : 0 < n) (μ t : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) {w : (Fin n → V d) → V d}
    (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) (x : V d) :
    ∫ xs, dot x (w xs) ∂(sampleLaw (localMean μ n t) cov n) =
      ∫ y, dot x (residualAveragePolicy μ cov w y) ∂(gaussianLaw t cov) := by
  classical
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let ρ : Measure (Fin n → V d) := residualLaw d n cov
  let pair : (Fin n → V d) → (V d × (Fin n → V d)) :=
    fun xs => (sampleStat (d := d) (n := n) μ xs, sampleResidualCLM d n xs)
  let W : V d × (Fin n → V d) → ℝ :=
    fun p => dot x (w (reconstructSample μ p.1 p.2))
  have hpair_meas : Measurable pair :=
    (measurable_sampleStat μ).prodMk (sampleResidualCLM d n).continuous.measurable
  have hrec_meas : Measurable
      (fun p : V d × (Fin n → V d) => reconstructSample μ p.1 p.2) := by
    rw [measurable_pi_iff]
    intro i
    simp only [reconstructSample]
    fun_prop
  have hW_meas : Measurable W :=
    (dotCLM x).continuous.measurable.comp (hw_meas.comp hrec_meas)
  obtain ⟨RΩ, hR0, hRΩ⟩ := exists_norm_bound_of_compact hΩ hne
  have hW_bound : ∀ p : V d × (Fin n → V d),
      ‖W p‖ ≤ (∑ i : Fin d, |x i|) * RΩ := by
    intro p
    rw [Real.norm_eq_abs]
    exact (abs_dot_le_sum_abs_mul_norm x _).trans
      (mul_le_mul_of_nonneg_left (hRΩ _ (hw_mem _))
        (Finset.sum_nonneg fun i _ => abs_nonneg _))
  have hW_int : Integrable W ((gaussianLaw t cov).prod ρ) :=
    (integrable_const _).mono' hW_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hW_bound)
  have hsource : (∫ xs, dot x (w xs) ∂ν) = ∫ xs, W (pair xs) ∂ν := by
    apply integral_congr_ae
    filter_upwards with xs
    simp [W, pair, reconstructSample_sampleStat_residual hn μ xs]
  have hmap : (∫ xs, W (pair xs) ∂ν) = ∫ p, W p ∂(ν.map pair) :=
    (MeasureTheory.integral_map hpair_meas.aemeasurable hW_meas.aestronglyMeasurable).symm
  have hνpair : ν.map pair = (gaussianLaw t cov).prod ρ := by
    simpa [ν, ρ, pair] using map_pair_sampleStat_residual hn μ t cov
  have hprod : (∫ p, W p ∂(ν.map pair)) =
      ∫ p, W p ∂((gaussianLaw t cov).prod ρ) := by
    rw [hνpair]
  have hfubini : (∫ p, W p ∂((gaussianLaw t cov).prod ρ)) =
      ∫ y, ∫ r, dot x (w (reconstructSample μ y r)) ∂ρ ∂(gaussianLaw t cov) := by
    rw [MeasureTheory.integral_prod W hW_int]
  have hlin : ∀ y : V d,
      ∫ r, dot x (w (reconstructSample μ y r)) ∂ρ =
        dot x (residualAveragePolicy μ cov w y) := by
    intro y
    have hint : Integrable (fun r : Fin n → V d => w (reconstructSample μ y r)) ρ :=
      integrable_reconstructSample_comp μ y cov hΩ hne hw_meas hw_mem
    simpa [dotCLM_apply, residualAveragePolicy, ρ] using
      ((dotCLM x).integral_comp_comm (μ := ρ) hint)
  calc
    ∫ xs, dot x (w xs) ∂ν
        = ∫ xs, W (pair xs) ∂ν := hsource
    _ = ∫ p, W p ∂(ν.map pair) := hmap
    _ = ∫ p, W p ∂((gaussianLaw t cov).prod ρ) := hprod
    _ = ∫ y, ∫ r, dot x (w (reconstructSample μ y r)) ∂ρ ∂(gaussianLaw t cov) := hfubini
    _ = ∫ y, dot x (residualAveragePolicy μ cov w y) ∂(gaussianLaw t cov) := by
        apply integral_congr_ae
        filter_upwards with y
        exact hlin y

lemma sampleRisk_eq_shiftRisk_residualAveragePolicy {d n : ℕ} (hn : 0 < n)
    (Ω : Set (V d)) (f : V d → ℝ) (μ t : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    {w : (Fin n → V d) → V d} (hw_meas : Measurable w) (hw_mem : ∀ xs, w xs ∈ Ω) :
    sampleRisk Ω f μ cov n t w =
      shiftRisk Ω f μ cov n t (residualAveragePolicy μ cov w) := by
  classical
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let x : V d := localMean μ n t
  let g : V d → V d := residualAveragePolicy μ cov w
  have hw_int : Integrable (fun xs => dot x (w xs)) ν :=
    integrable_dot_comp_of_mem_compact hΩ hne hw_meas hw_mem x
  have hg_meas : Measurable g := residualAveragePolicy_measurable μ cov hw_meas
  have hg_mem : ∀ y, g y ∈ Ω :=
    residualAveragePolicy_mem μ cov hΩ hconv hne hw_meas hw_mem
  have hg_int : Integrable (fun y => dot x (g y)) (gaussianLaw t cov) :=
    integrable_dot_comp_of_mem_compact hΩ hne hg_meas hg_mem x
  have hdot := integral_dot_eq_residualAveragePolicy hn μ t cov hΩ hne hw_meas hw_mem x
  have hsample_split : (∫ xs, (n : ℝ) * (f x - dot x (w xs)) ∂ν) =
      (n : ℝ) * f x - (n : ℝ) * ∫ xs, dot x (w xs) ∂ν := by
    haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hfun : (fun xs : Fin n → V d => (n : ℝ) * (f x - dot x (w xs))) =
        fun xs => (n : ℝ) * f x - (n : ℝ) * dot x (w xs) := by
      funext xs; ring
    rw [hfun]
    have hconst : ∫ _ : Fin n → V d, ((n : ℝ) * f x) ∂ν = (n : ℝ) * f x := by
      rw [MeasureTheory.integral_const]
      simp
    calc
      ∫ xs, ((n : ℝ) * f x - (n : ℝ) * dot x (w xs)) ∂ν
          = ∫ _ : Fin n → V d, ((n : ℝ) * f x) ∂ν -
              ∫ xs, ((n : ℝ) * dot x (w xs)) ∂ν :=
            MeasureTheory.integral_sub (integrable_const _) (hw_int.const_mul _)
      _ = (n : ℝ) * f x - (n : ℝ) * ∫ xs, dot x (w xs) ∂ν := by
            rw [hconst, MeasureTheory.integral_const_mul]
  have hg_meas_scalar : Measurable
      (fun y : V d => (n : ℝ) * (f x - dot x (g y))) := by
    exact measurable_const.mul (measurable_const.sub
      ((dotCLM x).continuous.measurable.comp hg_meas))
  have hshift_gauss : shiftRisk Ω f μ cov n t g =
      ∫ y, (n : ℝ) * (f x - dot x (g y)) ∂(gaussianLaw t cov) := by
    unfold shiftRisk
    exact (integral_gaussianLaw_eq_noiseLaw t cov
      (fun y : V d => (n : ℝ) * (f x - dot x (g y))) hg_meas_scalar).symm
  have hshift_split : (∫ y, (n : ℝ) * (f x - dot x (g y)) ∂(gaussianLaw t cov)) =
      (n : ℝ) * f x - (n : ℝ) * ∫ y, dot x (g y) ∂(gaussianLaw t cov) := by
    have hfun : (fun y : V d => (n : ℝ) * (f x - dot x (g y))) =
        fun y => (n : ℝ) * f x - (n : ℝ) * dot x (g y) := by
      funext y; ring
    rw [hfun]
    have hconst : ∫ _ : V d, ((n : ℝ) * f x) ∂(gaussianLaw t cov) = (n : ℝ) * f x := by
      rw [MeasureTheory.integral_const]
      simp
    calc
      ∫ y, ((n : ℝ) * f x - (n : ℝ) * dot x (g y)) ∂(gaussianLaw t cov)
          = ∫ _ : V d, ((n : ℝ) * f x) ∂(gaussianLaw t cov) -
              ∫ y, ((n : ℝ) * dot x (g y)) ∂(gaussianLaw t cov) :=
            MeasureTheory.integral_sub (integrable_const _) (hg_int.const_mul _)
      _ = (n : ℝ) * f x - (n : ℝ) * ∫ y, dot x (g y) ∂(gaussianLaw t cov) := by
            rw [hconst, MeasureTheory.integral_const_mul]
  unfold sampleRisk
  rw [hsample_split, hshift_gauss, hshift_split, hdot]

lemma sampleRisk_comp_sampleStat_eq_shiftRisk {d n : ℕ} (hn : 0 < n)
    (Ω : Set (V d)) (f : V d → ℝ) (μ t : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    {g : V d → V d} (hg : IsShiftPolicy Ω g) :
    sampleRisk Ω f μ cov n t (fun xs => g (sampleStat (d := d) (n := n) μ xs)) =
      shiftRisk Ω f μ cov n t g := by
  classical
  let ν : Measure (Fin n → V d) := sampleLaw (localMean μ n t) cov n
  let x : V d := localMean μ n t
  let h : V d → ℝ := fun y => (n : ℝ) * (f x - dot x (g y))
  have hmeas : Measurable h := by
    exact measurable_const.mul (measurable_const.sub
      ((dotCLM x).continuous.measurable.comp hg.1))
  have hmap : (∫ y, h y ∂(ν.map (sampleStat (d := d) (n := n) μ))) =
      ∫ xs, h (sampleStat (d := d) (n := n) μ xs) ∂ν :=
    MeasureTheory.integral_map (μ := ν)
      (φ := sampleStat (d := d) (n := n) μ)
      (measurable_sampleStat μ).aemeasurable hmeas.aestronglyMeasurable
  rw [show ν.map (sampleStat (d := d) (n := n) μ) = gaussianLaw t cov by
    simpa [ν] using map_sampleStat_eq_gaussianLaw (d := d) (n := n) hn μ t cov] at hmap
  have hsample : sampleRisk Ω f μ cov n t
      (fun xs => g (sampleStat (d := d) (n := n) μ xs)) =
      ∫ y, h y ∂(gaussianLaw t cov) := by
    unfold sampleRisk
    simpa [h, x, Function.comp_def] using hmap.symm
  rw [hsample]
  unfold shiftRisk
  simpa [h, x, Function.comp_def] using
    (integral_gaussianLaw_eq_noiseLaw t cov h hmeas)

lemma abs_coord_le_eNorm {d : ℕ} (x : V d) (i : Fin d) : |x i| ≤ eNorm x := by
  have hsq : (x i) ^ 2 ≤ eNorm x ^ 2 := by
    calc
      (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      _ = eNorm x ^ 2 := by
        rw [eNorm_sq]
        simp [dot, sq]
  have hx := eNorm_nonneg x
  have habs := abs_nonneg (x i)
  nlinarith [sq_abs (x i)]

lemma sum_abs_localMean_le {d : ℕ} {n : ℕ} (hM : 0 ≤ M) (μ t : V d)
    (ht : t ∈ B2 d M) :
    (∑ i : Fin d, |localMean μ n t i|) ≤
      (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
  have hc0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hterm : ∀ i : Fin d, |localMean μ n t i| ≤
      |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by
    intro i
    have hti : |t i| ≤ M := (abs_coord_le_eNorm t i).trans ht
    simp only [localMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |μ i + (Real.sqrt (n : ℝ))⁻¹ * t i|
          ≤ |μ i| + |(Real.sqrt (n : ℝ))⁻¹ * t i| := abs_add_le _ _
      _ = |μ i| + (Real.sqrt (n : ℝ))⁻¹ * |t i| := by
            rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by gcongr
  calc
    (∑ i : Fin d, |localMean μ n t i|)
        ≤ ∑ i : Fin d, (|μ i| + (Real.sqrt (n : ℝ))⁻¹ * M) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

lemma exists_uniform_risk_upper_bound {d n : ℕ} (hn : 0 < n) (Ω : Set (V d))
    (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (M : ℝ)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hM : 0 ≤ M) :
    ∃ C : ℝ,
      (∀ w : (Fin n → V d) → V d, IsSamplePolicy Ω w →
        ∀ t ∈ B2 d M, sampleRisk Ω (support Ω) μ cov n t w ≤ C) ∧
      (∀ g : V d → V d, IsShiftPolicy Ω g →
        ∀ t ∈ B2 d M, shiftRisk Ω (support Ω) μ cov n t g ≤ C) := by
  obtain ⟨RΩ, hR0, hRΩ⟩ := exists_norm_bound_of_compact hΩ hne
  let A : ℝ := ∑ i : Fin d, |μ i|
  let Fmax : ℝ := sSup (support Ω '' (localMean μ n '' B2 d M))
  have hlm_cont : Continuous (localMean μ n) := by
    unfold localMean
    fun_prop
  have hcomp_img : IsCompact (localMean μ n '' B2 d M) :=
    (isCompact_B2 d M).image hlm_cont
  have hne_img : (localMean μ n '' B2 d M).Nonempty :=
    ⟨localMean μ n 0, ⟨0, zero_mem_B2 hM, rfl⟩⟩
  have hFmax : ∀ t ∈ B2 d M, support Ω (localMean μ n t) ≤ Fmax := by
    intro t ht
    exact le_csSup (hcomp_img.image (support_continuous hΩ)).bddAbove
      (Set.mem_image_of_mem (support Ω) $ Set.mem_image_of_mem (localMean μ n) ht)
  let Ccoord : ℝ := A + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)
  let Cdot : ℝ := Ccoord * RΩ
  let C : ℝ := (n : ℝ) * (Fmax + Cdot)
  refine ⟨C, ?_, ?_⟩
  · intro w hw t ht
    let u : V d := localMean μ n t
    let ν : Measure (Fin n → V d) := sampleLaw u cov n
    have hw_int : Integrable (fun xs => dot u (w xs)) ν :=
      integrable_dot_comp_of_mem_compact hΩ hne hw.1 hw.2 u
    have hcoord : (∑ i : Fin d, |u i|) ≤ Ccoord :=
      sum_abs_localMean_le hM μ t ht
    have hdot_low : ∀ xs : Fin n → V d, -Cdot ≤ dot u (w xs) := by
      intro xs
      have habs := abs_dot_le_sum_abs_mul_norm u (w xs)
      have hnorm : ‖w xs‖ ≤ RΩ := hRΩ _ (hw.2 xs)
      have hprod : (∑ i : Fin d, |u i|) * ‖w xs‖ ≤ Ccoord * RΩ := by
        exact mul_le_mul hcoord hnorm (norm_nonneg _) (by positivity)
      have hle : |dot u (w xs)| ≤ Cdot := habs.trans (by simpa [Cdot] using hprod)
      exact (neg_le_of_abs_le hle)
    have hint_low : -Cdot ≤ ∫ xs, dot u (w xs) ∂ν := by
      have hmono := integral_mono (μ := ν) (integrable_const (-Cdot)) hw_int
        hdot_low
      simpa using hmono
    have hsplit : (∫ xs, (n : ℝ) * (support Ω u - dot u (w xs)) ∂ν) =
        (n : ℝ) * support Ω u - (n : ℝ) * ∫ xs, dot u (w xs) ∂ν := by
      haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
      have hfun : (fun xs : Fin n → V d => (n : ℝ) * (support Ω u - dot u (w xs))) =
          fun xs => (n : ℝ) * support Ω u - (n : ℝ) * dot u (w xs) := by
        funext xs; ring
      rw [hfun]
      have hconst : ∫ _ : Fin n → V d, ((n : ℝ) * support Ω u) ∂ν =
          (n : ℝ) * support Ω u := by
        rw [MeasureTheory.integral_const]
        simp
      calc
        ∫ xs, ((n : ℝ) * support Ω u - (n : ℝ) * dot u (w xs)) ∂ν
            = ∫ _ : Fin n → V d, ((n : ℝ) * support Ω u) ∂ν -
                ∫ xs, ((n : ℝ) * dot u (w xs)) ∂ν :=
              MeasureTheory.integral_sub (integrable_const _) (hw_int.const_mul _)
        _ = (n : ℝ) * support Ω u - (n : ℝ) * ∫ xs, dot u (w xs) ∂ν := by
              rw [hconst, MeasureTheory.integral_const_mul]
    unfold sampleRisk
    dsimp only [u, ν] at hsplit hFmax hint_low hcoord ⊢
    rw [hsplit]
    have hF := hFmax t ht
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have : support Ω (localMean μ n t) - ∫ xs, dot (localMean μ n t) (w xs)
        ∂(sampleLaw (localMean μ n t) cov n) ≤ Fmax + Cdot := by linarith
    nlinarith
  · intro g hg t ht
    let u : V d := localMean μ n t
    let ν : Measure (V d) := noiseLaw cov
    have hg_meas_shift : Measurable (fun z : V d => g (t + z)) :=
      hg.1.comp (measurable_const.add measurable_id)
    have hg_int : Integrable (fun z => dot u (g (t + z))) ν :=
      integrable_dot_comp_of_mem_compact hΩ hne hg_meas_shift (fun z => hg.2 _) u
    have hcoord : (∑ i : Fin d, |u i|) ≤ Ccoord :=
      sum_abs_localMean_le hM μ t ht
    have hdot_low : ∀ z : V d, -Cdot ≤ dot u (g (t + z)) := by
      intro z
      have habs := abs_dot_le_sum_abs_mul_norm u (g (t + z))
      have hnorm : ‖g (t + z)‖ ≤ RΩ := hRΩ _ (hg.2 _)
      have hprod : (∑ i : Fin d, |u i|) * ‖g (t + z)‖ ≤ Ccoord * RΩ := by
        exact mul_le_mul hcoord hnorm (norm_nonneg _) (by positivity)
      have hle : |dot u (g (t + z))| ≤ Cdot := habs.trans (by simpa [Cdot] using hprod)
      exact (neg_le_of_abs_le hle)
    have hint_low : -Cdot ≤ ∫ z, dot u (g (t + z)) ∂ν := by
      have hmono := integral_mono (μ := ν) (integrable_const (-Cdot)) hg_int
        hdot_low
      simpa using hmono
    have hsplit : (∫ z, (n : ℝ) * (support Ω u - dot u (g (t + z))) ∂ν) =
        (n : ℝ) * support Ω u - (n : ℝ) * ∫ z, dot u (g (t + z)) ∂ν := by
      haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
      have hfun : (fun z : V d => (n : ℝ) * (support Ω u - dot u (g (t + z)))) =
          fun z => (n : ℝ) * support Ω u - (n : ℝ) * dot u (g (t + z)) := by
        funext z; ring
      rw [hfun]
      have hconst : ∫ _ : V d, ((n : ℝ) * support Ω u) ∂ν =
          (n : ℝ) * support Ω u := by
        rw [MeasureTheory.integral_const]
        simp
      calc
        ∫ z, ((n : ℝ) * support Ω u - (n : ℝ) * dot u (g (t + z))) ∂ν
            = ∫ _ : V d, ((n : ℝ) * support Ω u) ∂ν -
                ∫ z, ((n : ℝ) * dot u (g (t + z))) ∂ν :=
              MeasureTheory.integral_sub (integrable_const _) (hg_int.const_mul _)
        _ = (n : ℝ) * support Ω u - (n : ℝ) * ∫ z, dot u (g (t + z)) ∂ν := by
              rw [hconst, MeasureTheory.integral_const_mul]
    unfold shiftRisk
    dsimp only [u, ν] at hsplit hFmax hint_low hcoord ⊢
    rw [hsplit]
    have hF := hFmax t ht
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have : support Ω (localMean μ n t) - ∫ z, dot (localMean μ n t) (g (t + z))
        ∂(noiseLaw cov) ≤ Fmax + Cdot := by linarith
    nlinarith

lemma sampleMinimax_eq_shiftMinimax {d n : ℕ} (hn : 0 < n)
    (Ω : Set (V d)) (f : V d → ℝ) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    (M : ℝ) (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    sampleMinimax Ω f μ cov n M = shiftMinimax Ω f μ cov n M := by
  classical
  unfold sampleMinimax shiftMinimax
  congr 1
  ext c
  constructor
  · rintro ⟨w, hw, hbound⟩
    let g : V d → V d := residualAveragePolicy μ cov w
    have hg_meas : Measurable g :=
      residualAveragePolicy_measurable μ cov hw.1
    have hg_mem : ∀ y, g y ∈ Ω :=
      residualAveragePolicy_mem μ cov hΩ hconv hne hw.1 hw.2
    refine ⟨g, ⟨hg_meas, hg_mem⟩, ?_⟩
    intro t ht
    rw [← sampleRisk_eq_shiftRisk_residualAveragePolicy hn Ω f μ t cov
      hΩ hconv hne hw.1 hw.2]
    exact hbound t ht
  · rintro ⟨g, hg, hbound⟩
    let w : (Fin n → V d) → V d := fun xs => g (sampleStat (d := d) (n := n) μ xs)
    have hw_meas : Measurable w := hg.1.comp (measurable_sampleStat μ)
    have hw_mem : ∀ xs, w xs ∈ Ω := fun xs => hg.2 _
    refine ⟨w, ⟨hw_meas, hw_mem⟩, ?_⟩
    intro t ht
    rw [sampleRisk_comp_sampleStat_eq_shiftRisk hn Ω f μ t cov hg]
    exact hbound t ht

/-! ## Fixed-prior Bayes representation -/

noncomputable def localRemainder {d : ℕ} (Ω : Set (V d)) (μ w₀ u : V d) : ℝ :=
  support Ω (μ + u) - support Ω μ - dot u w₀

lemma localRemainder_nonneg {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (u : V d) :
    0 ≤ localRemainder Ω μ (argmaxPolicy hΩ hne μ) u := by
  have hμ : support Ω μ = dot μ (argmaxPolicy hΩ hne μ) :=
    support_eq_argmaxPolicy_dot hΩ hne μ
  have hle : dot μ (argmaxPolicy hΩ hne μ) ≤ support Ω μ :=
    le_support hΩ (argmaxPolicy_mem hΩ hne μ)
  have hnew : dot (μ + u) (argmaxPolicy hΩ hne μ) ≤ support Ω (μ + u) :=
    le_support hΩ (argmaxPolicy_mem hΩ hne μ)
  have hdot : dot (μ + u) (argmaxPolicy hΩ hne μ) =
      dot μ (argmaxPolicy hΩ hne μ) + dot u (argmaxPolicy hΩ hne μ) := by
    rw [dot_add_left]
  simp only [localRemainder]
  linarith

lemma ae_mem_B2_fst {d : ℕ} {M : ℝ} (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) :
    ∀ᵐ p ∂(jointLaw π cov), p.1 ∈ B2 d M := by
  classical
  let s : Set (V d × V d) := {p | p.1 ∈ B2 d M}
  have hs : MeasurableSet s :=
    (isCompact_B2 d M).isClosed.measurableSet.preimage measurable_fst
  have hμs : (jointLaw π cov) s = 1 := by
    unfold jointLaw
    rw [show s = B2 d M ×ˢ Set.univ by ext p; simp [s]]
    rw [Measure.prod_prod]
    simp [hπM]
  change s ∈ ae (jointLaw π cov)
  rw [mem_ae_iff_prob_eq_one hs]
  exact hμs

lemma integrable_fst_of_prior {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d => p.1) (jointLaw π cov) := by
  have hmem := ae_mem_B2_fst π cov hπM
  have hbound : ∀ᵐ p ∂(jointLaw π cov), ‖p.1‖ ≤ M := by
    filter_upwards [hmem] with p hp
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    have h := (abs_coord_le_eNorm p.1 i).trans hp
    simpa [Real.norm_eq_abs] using h
  exact (integrable_const M).mono' measurable_fst.aestronglyMeasurable hbound

lemma posteriorMean_mem_B2_ae {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) :
    ∀ᵐ p ∂(jointLaw π cov), posteriorMean π cov (obsVar p) ∈ B2 d M := by
  classical
  let ν := jointLaw π cov
  have hm : obsSigma d ≤ (Prod.instMeasurableSpace : MeasurableSpace (V d × V d)) :=
    (measurable_obsVar (d := d)).comap_le
  have hT_int : Integrable (fun p : V d × V d => p.1) ν :=
    integrable_fst_of_prior hM π cov hπM
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hraw : ∀ᵐ p ∂ν, posteriorMeanRaw π cov p ∈ B2 d M := by
    simpa [ν, obsSigma, posteriorMeanRaw] using
      condExp_mem_convex_compact (μ := ν) (m := obsSigma d) hm
        (isCompact_B2 d M) (convex_B2 d M) ⟨0, zero_mem_B2 hM⟩ hT_int hT_mem
  filter_upwards [hraw] with p hp
  simpa [ν, posteriorMean_comp_apply] using hp

lemma integral_coord_localMean_mul_obs {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i : Fin d)
    {h : V d → ℝ} (hh : Measurable h) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |h y| ≤ C) :
    ∫ p : V d × V d, (localMean μ n p.1 i) * h (obsVar p) ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        (localMean μ n (posteriorMean π cov (obsVar p)) i) * h (obsVar p)
          ∂(jointLaw π cov) := by
  classical
  letI := ‹IsProbabilityMeasure π›
  let ν := jointLaw π cov
  have hm : obsSigma d ≤ (Prod.instMeasurableSpace : MeasurableSpace (V d × V d)) :=
    (measurable_obsVar (d := d)).comap_le
  let f : V d × V d → ℝ := fun p => p.1 i
  let g : V d × V d → ℝ := fun p => h (obsVar p)
  have hf_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ f :=
    (measurable_pi_apply i).comp measurable_fst
  have hg_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ g :=
    hh.comp (measurable_obsVar (d := d))
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hf_bound : ∀ᵐ p ∂ν, ‖f p‖ ≤ M := by
    filter_upwards [hT_mem] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm p.1 i).trans hp
  have hf_int : Integrable f ν :=
    (integrable_const M).mono' hf_meas.aestronglyMeasurable hf_bound
  have hg_bound : ∀ p, ‖g p‖ ≤ C := by
    intro p
    rw [Real.norm_eq_abs]
    exact hb _
  have hfg_bound : ∀ᵐ p ∂ν, ‖(f * g) p‖ ≤ M * C := by
    filter_upwards [hf_bound] with p hp
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hp (hg_bound p) (norm_nonneg _) hM
  have hfg_int : Integrable (f * g) ν :=
    (integrable_const (M * C)).mono' (hf_meas.mul hg_meas).aestronglyMeasurable hfg_bound
  have hg_comap : Measurable[obsSigma d] g := by
    change Measurable[MeasurableSpace.comap (obsVar (d := d)) inferInstance]
      (fun p : V d × V d => h (obsVar p))
    exact hh.comp (comap_measurable (m := (inferInstance : MeasurableSpace (V d)))
      (obsVar (d := d)))
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_right
    (μ := ν) (m := obsSigma d) (f := f) (g := g)
    hg_comap.stronglyMeasurable.aestronglyMeasurable hfg_int hf_int
  have hfcond_eq_g : ∀ᵐ p ∂ν, ν[f | obsSigma d] p = posteriorMean π cov (obsVar p) i := by
    have hvec_int : Integrable (fun p : V d × V d => p.1) ν :=
      integrable_fst_of_prior hM π cov hπM
    have hcoord := condExp_dot_eq (μ := ν) (m := obsSigma d) hm hvec_int
      (Pi.single i (1 : ℝ))
    filter_upwards [hcoord] with p hp
    have hp' : (ν[fun q : V d × V d => q.1 | obsSigma d] p) i = ν[f | obsSigma d] p := by
      simpa [f, dot_single_left, posteriorMeanRaw, obsSigma, ν] using hp
    calc
      ν[f | obsSigma d] p = (ν[fun q : V d × V d => q.1 | obsSigma d] p) i := hp'.symm
      _ = (posteriorMeanRaw π cov p) i := by rfl
      _ = posteriorMean π cov (obsVar p) i := by
        rw [← posteriorMean_comp_apply π cov p]
  have hprod_eq : (∫ p : V d × V d, f p * g p ∂ν) =
      ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν := by
    calc
      ∫ p : V d × V d, f p * g p ∂ν
          = ∫ p : V d × V d, ν[f * g | obsSigma d] p ∂ν := by
              exact (MeasureTheory.integral_condExp (μ := ν) (m := obsSigma d) (f := f * g) hm).symm
      _ = ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν :=
              MeasureTheory.integral_congr_ae hpull
  have hpost_bound : ∀ᵐ p ∂ν, ‖posteriorMean π cov (obsVar p) i‖ ≤ M := by
    filter_upwards [posteriorMean_mem_B2_ae hM π cov hπM] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm (posteriorMean π cov (obsVar p)) i).trans hp
  have hpostg_bound : ∀ᵐ p ∂ν, ‖(fun q : V d × V d => posteriorMean π cov (obsVar q) i) p * g p‖ ≤ M * C := by
    filter_upwards [hpost_bound] with p hp
    rw [norm_mul]
    exact mul_le_mul hp (hg_bound p) (norm_nonneg _) hM
  have hpostg_int : Integrable
      (fun p : V d × V d => posteriorMean π cov (obsVar p) i * g p) ν := by
    have hpm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _ 
        (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
      (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
    have hpm_i : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
        (fun p : V d × V d => posteriorMean π cov (obsVar p) i) :=
      (measurable_pi_apply i).comp hpm
    exact (integrable_const (M * C)).mono' (hpm_i.mul hg_meas).aestronglyMeasurable hpostg_bound
  have hprod_post : (∫ p : V d × V d, f p * g p ∂ν) =
      ∫ p : V d × V d, (posteriorMean π cov (obsVar p) i) * g p ∂ν := by
    rw [hprod_eq]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hfcond_eq_g] with p hp
    change (ν[f | obsSigma d] p) * g p = (posteriorMean π cov (obsVar p) i) * g p
    rw [hp]
  have hconst_int : Integrable g ν := by
    exact (integrable_const C).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hg_bound)
  have hlocal : ∀ p : V d × V d, localMean μ n p.1 i =
      μ i + (Real.sqrt (n : ℝ))⁻¹ * f p := by
    intro p
    simp [localMean, f]
  have hlocal_post : ∀ p : V d × V d,
      localMean μ n (posteriorMean π cov (obsVar p)) i =
        μ i + (Real.sqrt (n : ℝ))⁻¹ * posteriorMean π cov (obsVar p) i := by
    intro p
    simp [localMean]
  calc
    ∫ p : V d × V d, (localMean μ n p.1 i) * h (obsVar p) ∂ν
        = ∫ p : V d × V d, (μ i * g p + (Real.sqrt (n : ℝ))⁻¹ * (f p * g p)) ∂ν := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with p
            rw [hlocal p]
            change (μ i + (Real.sqrt (n : ℝ))⁻¹ * f p) * g p = _
            ring
    _ = ∫ p : V d × V d, (μ i * g p) ∂ν +
          ∫ p : V d × V d, ((Real.sqrt (n : ℝ))⁻¹ * (f p * g p)) ∂ν := by
            exact MeasureTheory.integral_add
              (hconst_int.const_mul (μ i)) (hfg_int.const_mul _)
    _ = ∫ p : V d × V d, (μ i * g p) ∂ν +
          (Real.sqrt (n : ℝ))⁻¹ * ∫ p : V d × V d, (f p * g p) ∂ν := by
            exact congrArg (fun z => ∫ p : V d × V d, (μ i * g p) ∂ν + z)
              (MeasureTheory.integral_const_mul (Real.sqrt (n : ℝ))⁻¹ (fun p => f p * g p))
    _ = ∫ p : V d × V d, (μ i * g p) ∂ν +
          (Real.sqrt (n : ℝ))⁻¹ *
            ∫ p : V d × V d, (posteriorMean π cov (obsVar p) i) * g p ∂ν := by
            rw [hprod_post]
    _ = ∫ p : V d × V d, (μ i * g p) ∂ν +
          ∫ p : V d × V d,
            ((Real.sqrt (n : ℝ))⁻¹ * ((posteriorMean π cov (obsVar p) i) * g p)) ∂ν := by
            exact congrArg (fun z => ∫ p : V d × V d, (μ i * g p) ∂ν + z)
              (MeasureTheory.integral_const_mul (Real.sqrt (n : ℝ))⁻¹
                (fun p => posteriorMean π cov (obsVar p) i * g p)).symm
    _ = ∫ p : V d × V d,
          (μ i * g p + (Real.sqrt (n : ℝ))⁻¹ *
            ((posteriorMean π cov (obsVar p) i) * g p)) ∂ν := by
            exact (MeasureTheory.integral_add
              (hconst_int.const_mul (μ i))
              (hpostg_int.const_mul _)).symm
    _ = ∫ p : V d × V d,
          (localMean μ n (posteriorMean π cov (obsVar p)) i) * h (obsVar p) ∂(jointLaw π cov) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with p
            rw [hlocal_post p]
            change _ = (μ i + (Real.sqrt (n : ℝ))⁻¹ *
              posteriorMean π cov (obsVar p) i) * g p
            ring

lemma abs_support_le_sum_abs_mul {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ w ∈ Ω, ‖w‖ ≤ R) (z : V d) :
    |support Ω z| ≤ (∑ i : Fin d, |z i|) * R := by
  obtain ⟨w, hw, hwz⟩ := support_attained hΩ hne z
  rw [← hwz]
  exact (abs_dot_le_sum_abs_mul_norm z w).trans
    (mul_le_mul_of_nonneg_left (hR w hw)
      (Finset.sum_nonneg fun i _ => abs_nonneg _))

lemma integrable_dot_localMean_obs {d n : ℕ} (Ω : Set (V d))
    (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1)
    {g : V d → V d} (hg : IsShiftPolicy Ω g)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p))) (jointLaw π cov) := by
  classical
  let ν := jointLaw π cov
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hcoord : ∀ᵐ p ∂ν, (∑ i : Fin d, |(localMean μ n p.1) i|) ≤
      (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
    filter_upwards [hT_mem] with p hp
    exact sum_abs_localMean_le (n := n) hM μ p.1 hp
  have hdot_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d => dot (localMean μ n p.1) (g (obsVar p))) := by
    have hlm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => localMean μ n p.1) :=
      measurable_const.add (measurable_const.smul measurable_fst)
    have hg_obs : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => g (obsVar p)) := hg.1.comp (measurable_obsVar (d := d))
    exact (continuous_dot_uncurry d).measurable.comp (hlm.prodMk hg_obs)
  have hbound : ∀ᵐ p ∂ν, ‖dot (localMean μ n p.1) (g (obsVar p))‖ ≤
      ((∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    filter_upwards [hcoord] with p hp
    rw [Real.norm_eq_abs]
    have hB_nonneg : 0 ≤ (∑ i : Fin d, |μ i|) +
        (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM))
    exact (abs_dot_le_sum_abs_mul_norm (localMean μ n p.1) (g (obsVar p))).trans
      (mul_le_mul hp (hR _ (hg.2 _)) (norm_nonneg _) hB_nonneg)
  have hB_nonneg : 0 ≤ ((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    refine mul_nonneg ?_ hR0
    refine add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM)
  have hbase : Integrable (fun p : V d × V d =>
      dot (localMean μ n p.1) (g (obsVar p))) ν :=
    (integrable_const (((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R)).mono'
      hdot_meas.aestronglyMeasurable hbound
  simpa [ν] using hbase.const_mul (n : ℝ)

lemma integrable_support_localMean_obs {d n : ℕ} (Ω : Set (V d))
    (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n p.1)) (jointLaw π cov) := by
  classical
  let ν := jointLaw π cov
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hsum_bound : ∀ᵐ p ∂ν, (∑ i : Fin d, |(localMean μ n p.1) i|) ≤
      (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
    filter_upwards [hT_mem] with p hp
    exact sum_abs_localMean_le (n := n) hM μ p.1 hp
  have hlm_cont : Continuous (fun p : V d × V d => localMean μ n p.1) := by
    simpa [localMean] using continuous_const.add (continuous_const.smul continuous_fst)
  have hsupp_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d => support Ω (localMean μ n p.1)) :=
    (support_continuous hΩ).measurable.comp hlm_cont.measurable
  have hbound : ∀ᵐ p ∂ν, ‖support Ω (localMean μ n p.1)‖ ≤
      ((∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    filter_upwards [hsum_bound] with p hp
    rw [Real.norm_eq_abs]
    have hB_nonneg : 0 ≤ (∑ i : Fin d, |μ i|) +
        (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM))
    exact (abs_support_le_sum_abs_mul hΩ hne hR0 hR (localMean μ n p.1)).trans
      (mul_le_mul_of_nonneg_right hp hR0)
  have hB_nonneg : 0 ≤ ((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    refine mul_nonneg ?_ hR0
    refine add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM)
  have hbase : Integrable (fun p : V d × V d => support Ω (localMean μ n p.1)) ν :=
    (integrable_const (((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R)).mono'
      hsupp_meas.aestronglyMeasurable hbound
  simpa [ν] using hbase.const_mul (n : ℝ)

lemma integrable_support_localMean_posterior {d n : ℕ} (Ω : Set (V d))
    (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
        (jointLaw π cov) := by
  classical
  let ν := jointLaw π cov
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  have hP_mem : ∀ᵐ p ∂ν, posteriorMean π cov (obsVar p) ∈ B2 d M :=
    posteriorMean_mem_B2_ae hM π cov hπM
  have hsum_bound : ∀ᵐ p ∂ν,
      (∑ i : Fin d, |(localMean μ n (posteriorMean π cov (obsVar p))) i|) ≤
      (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
    filter_upwards [hP_mem] with p hp
    exact sum_abs_localMean_le (n := n) hM μ _ hp
  have hpm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
      (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hlm_meas : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
      (fun p : V d × V d => localMean μ n (posteriorMean π cov (obsVar p))) :=
    measurable_const.add (measurable_const.smul hpm)
  have hsupp_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d => support Ω
        (localMean μ n (posteriorMean π cov (obsVar p)))) :=
    (support_continuous hΩ).measurable.comp hlm_meas
  have hbound : ∀ᵐ p ∂ν,
      ‖support Ω (localMean μ n (posteriorMean π cov (obsVar p)))‖ ≤
      ((∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    filter_upwards [hsum_bound] with p hp
    rw [Real.norm_eq_abs]
    have hB_nonneg : 0 ≤ (∑ i : Fin d, |μ i|) +
        (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM))
    exact (abs_support_le_sum_abs_mul hΩ hne hR0 hR
      (localMean μ n (posteriorMean π cov (obsVar p)))).trans
      (mul_le_mul_of_nonneg_right hp hR0)
  have hB_nonneg : 0 ≤ ((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R := by
    refine mul_nonneg ?_ hR0
    refine add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM)
  have hbase : Integrable (fun p : V d × V d =>
      support Ω (localMean μ n (posteriorMean π cov (obsVar p)))) ν :=
    (integrable_const (((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R)).mono'
      hsupp_meas.aestronglyMeasurable hbound
  simpa [ν] using hbase.const_mul (n : ℝ)

lemma integral_dot_localMean_obs_eq_posterior {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1)
    {h : V d → V d} (hh : Measurable h) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, ‖h y‖ ≤ C) :
    ∫ p : V d × V d, dot (localMean μ n p.1) (h (obsVar p)) ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        dot (localMean μ n (posteriorMean π cov (obsVar p))) (h (obsVar p))
          ∂(jointLaw π cov) := by
  classical
  let ν := jointLaw π cov
  let hc : Fin d → V d → ℝ := fun i y => h y i
  have hhc_meas : ∀ i, Measurable (hc i) := fun i => (measurable_pi_apply i).comp hh
  have hhc_bound : ∀ i y, |hc i y| ≤ C := by
    intro i y
    exact (norm_le_pi_norm (h y) i).trans (hb y)
  have hcoord_eq : ∀ i : Fin d,
      ∫ p : V d × V d, (localMean μ n p.1 i) * hc i (obsVar p) ∂ν =
        ∫ p : V d × V d,
          (localMean μ n (posteriorMean π cov (obsVar p)) i) * hc i (obsVar p) ∂ν := by
    intro i
    exact integral_coord_localMean_mul_obs μ cov π hM hπM i (hhc_meas i) hC (hhc_bound i)
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hP_mem : ∀ᵐ p ∂ν, posteriorMean π cov (obsVar p) ∈ B2 d M :=
    posteriorMean_mem_B2_ae hM π cov hπM
  have hterm_int_left : ∀ i : Fin d, Integrable
      (fun p : V d × V d => (localMean μ n p.1 i) * hc i (obsVar p)) ν := by
    intro i
    let B : ℝ := (|μ i| + (Real.sqrt (n : ℝ))⁻¹ * M) * C
    have hbound : ∀ᵐ p ∂ν, ‖(localMean μ n p.1 i) * hc i (obsVar p)‖ ≤ B := by
      filter_upwards [hT_mem] with p hp
      have hTi : |p.1 i| ≤ M := (abs_coord_le_eNorm p.1 i).trans hp
      have hinv0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hloc : |localMean μ n p.1 i| ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by
        simp only [localMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          |μ i + (Real.sqrt (n : ℝ))⁻¹ * p.1 i|
              ≤ |μ i| + |(Real.sqrt (n : ℝ))⁻¹ * p.1 i| := abs_add_le _ _
          _ = |μ i| + (Real.sqrt (n : ℝ))⁻¹ * |p.1 i| := by
              rw [abs_mul, abs_of_nonneg hinv0]
          _ ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by gcongr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hB_nonneg : 0 ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M :=
        add_nonneg (abs_nonneg _) (mul_nonneg hinv0 hM)
      exact mul_le_mul hloc (hhc_bound i (obsVar p)) (abs_nonneg _) hB_nonneg
    have hmeas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
        (fun p : V d × V d => (localMean μ n p.1 i) * hc i (obsVar p)) := by
      have hlm : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
          (fun p : V d × V d => (localMean μ n p.1) i) :=
        (measurable_pi_apply i).comp (measurable_const.add (measurable_const.smul measurable_fst))
      have hho : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
          (fun p : V d × V d => hc i (obsVar p)) := (hhc_meas i).comp (measurable_obsVar (d := d))
      exact hlm.mul hho
    exact (integrable_const B).mono' hmeas.aestronglyMeasurable hbound
  have hterm_int_right : ∀ i : Fin d, Integrable
      (fun p : V d × V d =>
        (localMean μ n (posteriorMean π cov (obsVar p)) i) * hc i (obsVar p)) ν := by
    intro i
    let B : ℝ := (|μ i| + (Real.sqrt (n : ℝ))⁻¹ * M) * C
    have hbound : ∀ᵐ p ∂ν,
        ‖(localMean μ n (posteriorMean π cov (obsVar p)) i) * hc i (obsVar p)‖ ≤ B := by
      filter_upwards [hP_mem] with p hp
      have hPi : |posteriorMean π cov (obsVar p) i| ≤ M :=
        (abs_coord_le_eNorm _ i).trans hp
      have hinv0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hloc : |localMean μ n (posteriorMean π cov (obsVar p)) i| ≤
          |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by
        simp only [localMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          |μ i + (Real.sqrt (n : ℝ))⁻¹ * posteriorMean π cov (obsVar p) i|
              ≤ |μ i| + |(Real.sqrt (n : ℝ))⁻¹ *
                  posteriorMean π cov (obsVar p) i| := abs_add_le _ _
          _ = |μ i| + (Real.sqrt (n : ℝ))⁻¹ *
                |posteriorMean π cov (obsVar p) i| := by
              rw [abs_mul, abs_of_nonneg hinv0]
          _ ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M := by gcongr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hB_nonneg : 0 ≤ |μ i| + (Real.sqrt (n : ℝ))⁻¹ * M :=
        add_nonneg (abs_nonneg _) (mul_nonneg hinv0 hM)
      exact mul_le_mul hloc (hhc_bound i (obsVar p)) (abs_nonneg _) hB_nonneg
    have hpm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
      (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
    have hlm : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
        (fun p : V d × V d => (localMean μ n (posteriorMean π cov (obsVar p))) i) :=
      (measurable_pi_apply i).comp (measurable_const.add (measurable_const.smul hpm))
    have hho : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
        (fun p : V d × V d => hc i (obsVar p)) := (hhc_meas i).comp (measurable_obsVar (d := d))
    exact (integrable_const B).mono' (hlm.mul hho).aestronglyMeasurable hbound
  have hdot_left : (fun p : V d × V d => dot (localMean μ n p.1) (h (obsVar p))) =
      fun p => ∑ i : Fin d, (localMean μ n p.1 i) * hc i (obsVar p) := by
    funext p; rfl
  have hdot_right : (fun p : V d × V d =>
      dot (localMean μ n (posteriorMean π cov (obsVar p))) (h (obsVar p))) =
      fun p => ∑ i : Fin d,
        (localMean μ n (posteriorMean π cov (obsVar p)) i) * hc i (obsVar p) := by
    funext p; rfl
  rw [hdot_left, hdot_right]
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hterm_int_left i)]
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hterm_int_right i)]
  refine Finset.sum_congr rfl fun i _ => hcoord_eq i

noncomputable def bayesPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π] :
    V d → V d :=
  fun y => argmaxPolicy hΩ hne (localMean μ n (posteriorMean π cov y))

lemma bayesPolicy_measurable {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π] :
    Measurable (bayesPolicy hΩ hne μ n cov π) := by
  have hpost : Measurable (posteriorMean π cov) := posteriorMean_measurable π cov
  have hlm : Measurable (fun y : V d => localMean μ n (posteriorMean π cov y)) :=
    measurable_const.add (measurable_const.smul hpost)
  exact (argmaxPolicy_measurable hΩ hne).comp hlm

lemma bayesPolicy_mem {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (y : V d) : bayesPolicy hΩ hne μ n cov π y ∈ Ω :=
  argmaxPolicy_mem hΩ hne _

lemma bayesPolicy_isShiftPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π] :
    IsShiftPolicy Ω (bayesPolicy hΩ hne μ n cov π) :=
  ⟨bayesPolicy_measurable hΩ hne μ n cov π, bayesPolicy_mem hΩ hne μ n cov π⟩

lemma bayesPolicy_dot_eq_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (y : V d) :
    dot (localMean μ n (posteriorMean π cov y))
        (bayesPolicy hΩ hne μ n cov π y) =
      support Ω (localMean μ n (posteriorMean π cov y)) :=
  argmaxPolicy_dot_eq_support hΩ hne _

lemma bayesPolicy_max {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (n : ℕ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (y : V d) {w : V d} (hw : w ∈ Ω) :
    dot (localMean μ n (posteriorMean π cov y)) w ≤
      dot (localMean μ n (posteriorMean π cov y))
        (bayesPolicy hΩ hne μ n cov π y) :=
  argmaxPolicy_max hΩ hne _ hw

noncomputable def priorPolicyRisk {d : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (g : V d → V d)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) : ℝ := by
  letI := hπ
  exact ∫ p : V d × V d,
    (n : ℝ) * (support Ω (localMean μ n p.1) -
      dot (localMean μ n p.1) (g (obsVar p))) ∂(jointLaw π cov)

noncomputable def priorBayesRisk {d : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) : ℝ := by
  letI := hπ
  exact ∫ p : V d × V d,
    (n : ℝ) * (support Ω (localMean μ n p.1) -
      support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
      ∂(jointLaw π cov)

lemma priorPolicyRisk_eq_split {d n : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    {g : V d → V d} (hg : IsShiftPolicy Ω g)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorPolicyRisk Ω μ cov n g π hπ =
      (∫ p : V d × V d,
          (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)) -
        ∫ p : V d × V d,
          (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p))
            ∂(jointLaw π cov) := by
  classical
  letI := hπ
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n p.1)) (jointLaw π cov) :=
    integrable_support_localMean_obs Ω μ cov π hM hπM hΩ hne
  have hB : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p))) (jointLaw π cov) :=
    integrable_dot_localMean_obs Ω μ cov π hM hπM hg hΩ hne
  have hfun : (fun p : V d × V d =>
      (n : ℝ) * (support Ω (localMean μ n p.1) -
        dot (localMean μ n p.1) (g (obsVar p)))) =
      fun p => (n : ℝ) * support Ω (localMean μ n p.1) -
        (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p)) := by
    funext p
    ring
  dsimp [priorPolicyRisk]
  rw [hfun]
  exact MeasureTheory.integral_sub hA hB

lemma priorBayesRisk_eq_split {d n : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorBayesRisk Ω μ cov n π hπ =
      (∫ p : V d × V d,
          (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)) -
        ∫ p : V d × V d,
          (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
            ∂(jointLaw π cov) := by
  classical
  letI := hπ
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n p.1)) (jointLaw π cov) :=
    integrable_support_localMean_obs Ω μ cov π hM hπM hΩ hne
  have hB : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
        (jointLaw π cov) :=
    integrable_support_localMean_posterior Ω μ cov π hM hπM hΩ hne
  have hfun : (fun p : V d × V d =>
      (n : ℝ) * (support Ω (localMean μ n p.1) -
        support Ω (localMean μ n (posteriorMean π cov (obsVar p))))) =
      fun p => (n : ℝ) * support Ω (localMean μ n p.1) -
        (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))) := by
    funext p
    ring
  dsimp [priorBayesRisk]
  rw [hfun]
  exact MeasureTheory.integral_sub hA hB

lemma integral_dot_localMean_eq_posterior {d n : ℕ} (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1)
    {Ω : Set (V d)} {g : V d → V d} (hg : IsShiftPolicy Ω g)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    ∫ p : V d × V d, dot (localMean μ n p.1) (g (obsVar p)) ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p))
          ∂(jointLaw π cov) := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
  exact integral_dot_localMean_obs_eq_posterior μ cov π hM hπM hg.1 hR0
    (fun y => hR (g y) (hg.2 y))

lemma priorBayesRisk_le_priorPolicyRisk {d n : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    {g : V d → V d} (hg : IsShiftPolicy Ω g)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorBayesRisk Ω μ cov n π hπ ≤ priorPolicyRisk Ω μ cov n g π hπ := by
  classical
  letI := hπ
  let A : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)
  let D : ℝ := ∫ p : V d × V d,
    (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p)) ∂(jointLaw π cov)
  let S : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
      ∂(jointLaw π cov)
  have hpol : priorPolicyRisk Ω μ cov n g π hπ = A - D := by
    simpa [A, D] using priorPolicyRisk_eq_split Ω μ cov hM π hπ hπM hg hΩ hne
  have hbay : priorBayesRisk Ω μ cov n π hπ = A - S := by
    simpa [A, S] using priorBayesRisk_eq_split Ω μ cov hM π hπ hπM hΩ hne
  have hsub : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p))) (jointLaw π cov) :=
    integrable_dot_localMean_obs Ω μ cov π hM hπM hg hΩ hne
  have hsup_int : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
        (jointLaw π cov) :=
    integrable_support_localMean_posterior Ω μ cov π hM hπM hΩ hne
  have hpostdot_int : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
        (g (obsVar p))) (jointLaw π cov) := by
    have hpm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
      (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
    have hlm : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => localMean μ n (posteriorMean π cov (obsVar p))) :=
      measurable_const.add (measurable_const.smul hpm)
    have hg_obs : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
        (fun p : V d × V d => g (obsVar p)) :=
      hg.1.comp (measurable_obsVar (d := d))
    have hdot_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
        (fun p : V d × V d => dot (localMean μ n (posteriorMean π cov (obsVar p)))
          (g (obsVar p))) :=
      (continuous_dot_uncurry d).measurable.comp (hlm.prodMk hg_obs)
    obtain ⟨R, hR0, hR⟩ := exists_norm_bound_of_compact hΩ hne
    have hT_mem : ∀ᵐ p ∂(jointLaw π cov), posteriorMean π cov (obsVar p) ∈ B2 d M :=
      posteriorMean_mem_B2_ae hM π cov hπM
    have hcoord : ∀ᵐ p ∂(jointLaw π cov),
        (∑ i : Fin d, |(localMean μ n (posteriorMean π cov (obsVar p))) i|) ≤
        (∑ i : Fin d, |μ i|) + (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) := by
      filter_upwards [hT_mem] with p hp
      exact sum_abs_localMean_le (n := n) hM μ _ hp
    let B : ℝ := ((∑ i : Fin d, |μ i|) +
      (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M)) * R
    have hB_nonneg : 0 ≤ (∑ i : Fin d, |μ i|) +
        (d : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * M) :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM))
    have hbound : ∀ᵐ p ∂(jointLaw π cov),
        ‖dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p))‖ ≤ B := by
      filter_upwards [hcoord] with p hp
      rw [Real.norm_eq_abs]
      exact (abs_dot_le_sum_abs_mul_norm _ _).trans
        (mul_le_mul hp (hR _ (hg.2 _)) (norm_nonneg _) hB_nonneg)
    have hint : Integrable (fun p : V d × V d =>
        dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p)))
          (jointLaw π cov) :=
      (integrable_const B).mono' hdot_meas.aestronglyMeasurable hbound
    exact (by
      have hint' : Integrable (fun p : V d × V d =>
          dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p)))
            (jointLaw π cov) := hint
      exact hint'.const_mul (n : ℝ))
  have hD_eq : D = ∫ p : V d × V d,
      (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
        (g (obsVar p)) ∂(jointLaw π cov) := by
    have hraw := integral_dot_localMean_eq_posterior (n := n) μ cov π hM hπM hg hΩ hne
    calc
      D = (n : ℝ) * ∫ p : V d × V d,
          dot (localMean μ n p.1) (g (obsVar p)) ∂(jointLaw π cov) := by
            dsimp [D]
            exact MeasureTheory.integral_const_mul _ _
      _ = (n : ℝ) * ∫ p : V d × V d,
          dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p))
            ∂(jointLaw π cov) := by rw [hraw]
      _ = ∫ p : V d × V d,
          (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
            (g (obsVar p)) ∂(jointLaw π cov) := by
            exact (MeasureTheory.integral_const_mul _ _).symm
  have hDleS : D ≤ S := by
    rw [hD_eq]
    dsimp [S]
    exact MeasureTheory.integral_mono hpostdot_int hsup_int
      (fun p => by
        have hle' : dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p)) ≤
            support Ω (localMean μ n (posteriorMean π cov (obsVar p))) :=
          le_support hΩ (hg.2 (obsVar p))
        exact mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg n))
  rw [hpol, hbay]
  linarith

lemma priorBayesRisk_eq_priorPolicyRisk_bayes {d n : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorPolicyRisk Ω μ cov n (bayesPolicy hΩ hne μ n cov π) π hπ =
      priorBayesRisk Ω μ cov n π hπ := by
  classical
  letI := hπ
  let g := bayesPolicy hΩ hne μ n cov π
  have hg : IsShiftPolicy Ω g := bayesPolicy_isShiftPolicy hΩ hne μ n cov π
  let A : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)
  let D : ℝ := ∫ p : V d × V d,
    (n : ℝ) * dot (localMean μ n p.1) (g (obsVar p)) ∂(jointLaw π cov)
  let S : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
      ∂(jointLaw π cov)
  have hpol : priorPolicyRisk Ω μ cov n g π hπ = A - D := by
    simpa [A, D] using priorPolicyRisk_eq_split Ω μ cov hM π hπ hπM hg hΩ hne
  have hbay : priorBayesRisk Ω μ cov n π hπ = A - S := by
    simpa [A, S] using priorBayesRisk_eq_split Ω μ cov hM π hπ hπM hΩ hne
  have hD_eq_post : D = ∫ p : V d × V d,
      (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
        (g (obsVar p)) ∂(jointLaw π cov) := by
    have hraw := integral_dot_localMean_eq_posterior (n := n) μ cov π hM hπM hg hΩ hne
    calc
      D = (n : ℝ) * ∫ p : V d × V d,
          dot (localMean μ n p.1) (g (obsVar p)) ∂(jointLaw π cov) := by
            dsimp [D]
            exact MeasureTheory.integral_const_mul _ _
      _ = (n : ℝ) * ∫ p : V d × V d,
          dot (localMean μ n (posteriorMean π cov (obsVar p))) (g (obsVar p))
            ∂(jointLaw π cov) := by rw [hraw]
      _ = ∫ p : V d × V d,
          (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
            (g (obsVar p)) ∂(jointLaw π cov) := by
            exact (MeasureTheory.integral_const_mul _ _).symm
  have hD_eq_S : D = S := by
    rw [hD_eq_post]
    dsimp [S]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with p
    have hb := bayesPolicy_dot_eq_support hΩ hne μ n cov π (obsVar p)
    change (n : ℝ) * dot (localMean μ n (posteriorMean π cov (obsVar p)))
      (bayesPolicy hΩ hne μ n cov π (obsVar p)) =
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
    rw [hb]
  rw [hpol, hbay, hD_eq_S]

lemma priorRisk_sInf_eq_bayes {d n : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    sInf {c : ℝ | ∃ g : V d → V d, IsShiftPolicy Ω g ∧
      priorPolicyRisk Ω μ cov n g π hπ ≤ c} =
      priorBayesRisk Ω μ cov n π hπ := by
  classical
  letI := hπ
  let gstar := bayesPolicy hΩ hne μ n cov π
  have hgstar : IsShiftPolicy Ω gstar :=
    bayesPolicy_isShiftPolicy hΩ hne μ n cov π
  have hstar_eq : priorPolicyRisk Ω μ cov n gstar π hπ =
      priorBayesRisk Ω μ cov n π hπ :=
    priorBayesRisk_eq_priorPolicyRisk_bayes Ω μ cov hM π hπ hπM hΩ hne
  have hmem : priorBayesRisk Ω μ cov n π hπ ∈
      {c : ℝ | ∃ g : V d → V d, IsShiftPolicy Ω g ∧
        priorPolicyRisk Ω μ cov n g π hπ ≤ c} := by
    refine ⟨gstar, hgstar, ?_⟩
    rw [hstar_eq]
  have hbdd : BddBelow {c : ℝ | ∃ g : V d → V d, IsShiftPolicy Ω g ∧
      priorPolicyRisk Ω μ cov n g π hπ ≤ c} := by
    refine ⟨priorBayesRisk Ω μ cov n π hπ, ?_⟩
    rintro c ⟨g, hg, hle⟩
    exact (priorBayesRisk_le_priorPolicyRisk Ω μ cov hM π hπ hπM hg hΩ hne).trans hle
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · exact le_csInf ⟨priorBayesRisk Ω μ cov n π hπ, hmem⟩ (fun c hc => by
      rcases hc with ⟨g, hg, hle⟩
      exact (priorBayesRisk_le_priorPolicyRisk Ω μ cov hM π hπ hπM hg hΩ hne).trans hle)

noncomputable def priorBayesValues {d : ℕ} (Ω : Set (V d)) (μ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (M : ℝ) : Set ℝ :=
  {x : ℝ | ∃ (π : Measure (V d)) (hπ : IsProbabilityMeasure π),
    π (B2 d M) = 1 ∧ priorBayesRisk Ω μ cov n π hπ = x}

/-- Liese and Miescke (2008, Theorem 3.78), specialized to the Gaussian shift experiment
with compact convex decision set Ω and compact local parameter set B₂(M). -/
axiom liese_miescke_minimax_shift {d n : ℕ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (μ : V d) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    {M : ℝ} (hM : 0 < M) :
    shiftMinimax Ω (support Ω) μ cov n M =
      sSup {x : ℝ | ∃ (π : Measure (V d)) (hπ : IsProbabilityMeasure π),
        π (B2 d M) = 1 ∧
        x = sInf {c : ℝ | ∃ g : V d → V d, IsShiftPolicy Ω g ∧
          priorPolicyRisk Ω μ cov n g π hπ ≤ c}}

lemma shiftMinimax_eq_supPriorBayes {d n : ℕ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (μ : V d) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    {M : ℝ} (hM : 0 < M) :
    shiftMinimax Ω (support Ω) μ cov n M =
      sSup (priorBayesValues Ω μ cov n M) := by
  rw [liese_miescke_minimax_shift hlo hle hΩ hconv hne μ hcov hM]
  congr 1
  ext x
  constructor
  · rintro ⟨π, hπ, hπM, hx⟩
    refine ⟨π, hπ, hπM, ?_⟩
    rw [hx]
    exact (priorRisk_sInf_eq_bayes (n := n) Ω μ cov (le_of_lt hM) π hπ hπM hΩ hconv hne).symm
  · rintro ⟨π, hπ, hπM, hx⟩
    refine ⟨π, hπ, hπM, ?_⟩
    rw [← hx]
    exact (priorRisk_sInf_eq_bayes (n := n) Ω μ cov (le_of_lt hM) π hπ hπM hΩ hconv hne).symm

lemma sampleMinimax_eq_supPriorBayes {d n : ℕ} (hn : 0 < n) {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (μ : V d) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    {M : ℝ} (hM : 0 < M) :
    sampleMinimax Ω (support Ω) μ cov n M =
      sSup (priorBayesValues Ω μ cov n M) := by
  rw [sampleMinimax_eq_shiftMinimax hn Ω (support Ω) μ cov M hΩ hconv hne]
  exact shiftMinimax_eq_supPriorBayes hlo hle hΩ hconv hne μ hcov hM

noncomputable def localStep {d : ℕ} (n : ℕ) (t : V d) : V d :=
  (Real.sqrt (n : ℝ))⁻¹ • t

noncomputable def scaledLocalRemainder {d : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (n : ℕ) (t : V d) : ℝ :=
  (n : ℝ) * localRemainder Ω μ w₀ (localStep n t)

noncomputable def priorExpectedRemainder {d : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) : ℝ := by
  letI := hπ
  exact ∫ p : V d × V d, scaledLocalRemainder Ω μ w₀ n p.1 ∂(jointLaw π cov)

noncomputable def priorExpectedPosteriorRemainder {d : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) : ℝ := by
  letI := hπ
  exact ∫ p : V d × V d,
    scaledLocalRemainder Ω μ w₀ n (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)

lemma integrable_posteriorMean_obs {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d => posteriorMean π cov (obsVar p)) (jointLaw π cov) := by
  have hmeas : Measurable (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hbound : ∀ᵐ p ∂(jointLaw π cov),
      ‖posteriorMean π cov (obsVar p)‖ ≤ M := by
    filter_upwards [posteriorMean_mem_B2_ae hM π cov hπM] with p hp
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    simpa [Real.norm_eq_abs] using (abs_coord_le_eNorm _ i).trans hp
  exact (integrable_const M).mono' hmeas.aestronglyMeasurable hbound

lemma integrable_scaled_dot_localStep_fst {d n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) (w₀ : V d) :
    Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n p.1) w₀) (jointLaw π cov) := by
  have hT_int : Integrable (fun p : V d × V d => p.1) (jointLaw π cov) :=
    integrable_fst_of_prior hM π cov hπM
  have hdot_int : Integrable (fun p : V d × V d => dot p.1 w₀) (jointLaw π cov) := by
    have h' : Integrable (fun p : V d × V d => dot w₀ p.1) (jointLaw π cov) := by
      simpa [Function.comp_def] using (dotCLM w₀).integrable_comp hT_int
    exact h'.congr (Filter.Eventually.of_forall fun p => (dot_comm p.1 w₀).symm)
  have h1 : Integrable (fun p : V d × V d =>
      ((Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)) * dot p.1 w₀) (jointLaw π cov) :=
    hdot_int.const_mul _
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [localStep, dot_smul_left]
  ring

lemma integrable_scaled_dot_localStep_posterior {d n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) (w₀ : V d) :
    Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀)
        (jointLaw π cov) := by
  have hP_int := integrable_posteriorMean_obs hM π cov hπM
  have hdot_int : Integrable (fun p : V d × V d =>
      dot (posteriorMean π cov (obsVar p)) w₀) (jointLaw π cov) := by
    have h' : Integrable (fun p : V d × V d =>
        dot w₀ (posteriorMean π cov (obsVar p))) (jointLaw π cov) := by
      simpa [Function.comp_def] using (dotCLM w₀).integrable_comp hP_int
    exact h'.congr (Filter.Eventually.of_forall fun p =>
      (dot_comm (posteriorMean π cov (obsVar p)) w₀).symm)
  have h1 : Integrable (fun p : V d × V d =>
      ((Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)) *
        dot (posteriorMean π cov (obsVar p)) w₀) (jointLaw π cov) :=
    hdot_int.const_mul _
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [localStep, dot_smul_left]
  ring

lemma integrable_scaledLocalRemainder_left {d n : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    Integrable (fun p : V d × V d =>
      scaledLocalRemainder Ω μ w₀ n p.1) (jointLaw π cov) := by
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n p.1)) (jointLaw π cov) :=
    integrable_support_localMean_obs Ω μ cov π hM hπM hΩ hne
  have hconst : Integrable (fun _ : V d × V d =>
      (n : ℝ) * support Ω μ) (jointLaw π cov) := integrable_const _
  have hD : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n p.1) w₀) (jointLaw π cov) :=
    integrable_scaled_dot_localStep_fst hM π cov hπM w₀
  have hfun : (fun p : V d × V d => scaledLocalRemainder Ω μ w₀ n p.1) =
      fun p => ((n : ℝ) * support Ω (localMean μ n p.1) -
        (n : ℝ) * support Ω μ) -
        (n : ℝ) * dot (localStep n p.1) w₀ := by
    funext p
    simp only [scaledLocalRemainder, localRemainder, localStep, localMean]
    ring
  rw [hfun]
  exact (hA.sub hconst).sub hD

lemma integrable_scaledLocalRemainder_posterior {d n : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    Integrable (fun p : V d × V d =>
      scaledLocalRemainder Ω μ w₀ n (posteriorMean π cov (obsVar p)))
        (jointLaw π cov) := by
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
        (jointLaw π cov) :=
    integrable_support_localMean_posterior Ω μ cov π hM hπM hΩ hne
  have hconst : Integrable (fun _ : V d × V d =>
      (n : ℝ) * support Ω μ) (jointLaw π cov) := integrable_const _
  have hD : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀)
        (jointLaw π cov) :=
    integrable_scaled_dot_localStep_posterior hM π cov hπM w₀
  have hfun : (fun p : V d × V d =>
      scaledLocalRemainder Ω μ w₀ n (posteriorMean π cov (obsVar p))) =
      fun p => ((n : ℝ) * support Ω
          (localMean μ n (posteriorMean π cov (obsVar p))) -
        (n : ℝ) * support Ω μ) -
        (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀ := by
    funext p
    simp only [scaledLocalRemainder, localRemainder, localStep, localMean]
    ring
  rw [hfun]
  exact (hA.sub hconst).sub hD

lemma integral_dot_obs_eq_posterior {d : ℕ} (w₀ : V d)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    ∫ p : V d × V d, dot p.1 w₀ ∂(jointLaw π cov) =
      ∫ p : V d × V d, dot (posteriorMean π cov (obsVar p)) w₀
        ∂(jointLaw π cov) := by
  have h := integral_dot_localMean_obs_eq_posterior (d := d) (n := 1) (0 : V d)
    cov π hM hπM (h := fun _ => w₀) measurable_const (norm_nonneg w₀) (fun _ => le_rfl)
  simpa [localMean, localStep] using h

lemma integral_scaled_dot_localStep_eq_posterior {d n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π]
    (cov : Matrix (Fin d) (Fin d) ℝ) (hπM : π (B2 d M) = 1) (w₀ : V d) :
    ∫ p : V d × V d, (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
          ∂(jointLaw π cov) := by
  have hdot := integral_dot_obs_eq_posterior (d := d) w₀ π cov hM hπM
  have hT_dot : Integrable (fun p : V d × V d => dot p.1 w₀) (jointLaw π cov) := by
    have h' : Integrable (fun p : V d × V d => dot w₀ p.1) (jointLaw π cov) := by
      simpa [Function.comp_def] using
        (dotCLM w₀).integrable_comp (integrable_fst_of_prior hM π cov hπM)
    exact h'.congr (Filter.Eventually.of_forall fun p => (dot_comm p.1 w₀).symm)
  have hP_dot : Integrable (fun p : V d × V d =>
      dot (posteriorMean π cov (obsVar p)) w₀) (jointLaw π cov) := by
    have h' : Integrable (fun p : V d × V d =>
        dot w₀ (posteriorMean π cov (obsVar p))) (jointLaw π cov) := by
      simpa [Function.comp_def] using
        (dotCLM w₀).integrable_comp (integrable_posteriorMean_obs hM π cov hπM)
    exact h'.congr (Filter.Eventually.of_forall fun p =>
      (dot_comm (posteriorMean π cov (obsVar p)) w₀).symm)
  calc
    ∫ p : V d × V d, (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov)
        = ∫ p : V d × V d,
            (((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) * dot p.1 w₀)
              ∂(jointLaw π cov) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with p
            simp only [localStep, dot_smul_left]
            ring
    _ = ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
          ∫ p : V d × V d, dot p.1 w₀ ∂(jointLaw π cov) := by
            exact MeasureTheory.integral_const_mul _ _
    _ = ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
          ∫ p : V d × V d, dot (posteriorMean π cov (obsVar p)) w₀
            ∂(jointLaw π cov) := by rw [hdot]
    _ = ∫ p : V d × V d,
          (((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
            dot (posteriorMean π cov (obsVar p)) w₀) ∂(jointLaw π cov) := by
            exact (MeasureTheory.integral_const_mul _ _).symm
    _ = ∫ p : V d × V d,
          (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
            ∂(jointLaw π cov) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with p
            simp only [localStep, dot_smul_left]
            ring

lemma priorExpectedRemainder_eq_split {d n : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorExpectedRemainder Ω μ w₀ cov n π hπ =
      (∫ p : V d × V d,
          (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)) -
        (n : ℝ) * support Ω μ -
        ∫ p : V d × V d,
          (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let A := (∫ p : V d × V d,
      (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov))
  let C : ℝ := (n : ℝ) * support Ω μ
  let D := ∫ p : V d × V d,
      (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov)
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n p.1)) (jointLaw π cov) :=
    integrable_support_localMean_obs Ω μ cov π hM hπM hΩ hne
  have hC : Integrable (fun _ : V d × V d => C) (jointLaw π cov) := integrable_const C
  have hD : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n p.1) w₀) (jointLaw π cov) :=
    integrable_scaled_dot_localStep_fst hM π cov hπM w₀
  have hfun : (fun p : V d × V d => scaledLocalRemainder Ω μ w₀ n p.1) =
      fun p => ((n : ℝ) * support Ω (localMean μ n p.1) - C) -
        (n : ℝ) * dot (localStep n p.1) w₀ := by
    funext p
    simp only [scaledLocalRemainder, localRemainder, localStep, localMean, C]
    ring
  dsimp [priorExpectedRemainder, A, C, D]
  rw [hfun]
  have houter : (∫ p : V d × V d,
      ((n : ℝ) * support Ω (localMean μ n p.1) - C) -
        (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov)) =
      (∫ p : V d × V d,
        ((n : ℝ) * support Ω (localMean μ n p.1) - C) ∂(jointLaw π cov)) -
        ∫ p : V d × V d,
          (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov) :=
    MeasureTheory.integral_sub (hA.sub hC) hD
  have hinner : (∫ p : V d × V d,
      ((n : ℝ) * support Ω (localMean μ n p.1) - C) ∂(jointLaw π cov)) =
      (∫ p : V d × V d,
        (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)) - C := by
    simpa using MeasureTheory.integral_sub hA hC
  rw [houter, hinner]

lemma priorExpectedPosteriorRemainder_eq_split {d n : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorExpectedPosteriorRemainder Ω μ w₀ cov n π hπ =
      (∫ p : V d × V d,
          (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
            ∂(jointLaw π cov)) -
        (n : ℝ) * support Ω μ -
        ∫ p : V d × V d,
          (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
            ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let A := ∫ p : V d × V d,
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
        ∂(jointLaw π cov)
  let C : ℝ := (n : ℝ) * support Ω μ
  let D := ∫ p : V d × V d,
      (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
        ∂(jointLaw π cov)
  have hA : Integrable (fun p : V d × V d =>
      (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))))
        (jointLaw π cov) :=
    integrable_support_localMean_posterior Ω μ cov π hM hπM hΩ hne
  have hC : Integrable (fun _ : V d × V d => C) (jointLaw π cov) := integrable_const C
  have hD : Integrable (fun p : V d × V d =>
      (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀)
        (jointLaw π cov) :=
    integrable_scaled_dot_localStep_posterior hM π cov hπM w₀
  have hfun : (fun p : V d × V d =>
      scaledLocalRemainder Ω μ w₀ n (posteriorMean π cov (obsVar p))) =
      fun p => ((n : ℝ) * support Ω
          (localMean μ n (posteriorMean π cov (obsVar p))) - C) -
        (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀ := by
    funext p
    simp only [scaledLocalRemainder, localRemainder, localStep, localMean, C]
    ring
  dsimp [priorExpectedPosteriorRemainder, A, C, D]
  rw [hfun]
  have houter : (∫ p : V d × V d,
      ((n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))) - C) -
        (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
          ∂(jointLaw π cov)) =
      (∫ p : V d × V d,
        ((n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))) - C)
          ∂(jointLaw π cov)) -
        ∫ p : V d × V d,
          (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
            ∂(jointLaw π cov) :=
    MeasureTheory.integral_sub (hA.sub hC) hD
  have hinner : (∫ p : V d × V d,
      ((n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p))) - C)
        ∂(jointLaw π cov)) =
      (∫ p : V d × V d,
        (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
          ∂(jointLaw π cov)) - C := by
    simpa using MeasureTheory.integral_sub hA hC
  rw [houter, hinner]

lemma priorBayesRisk_eq_remainder_gap {d n : ℕ} (Ω : Set (V d)) (μ w₀ : V d)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorBayesRisk Ω μ cov n π hπ =
      priorExpectedRemainder Ω μ w₀ cov n π hπ -
        priorExpectedPosteriorRemainder Ω μ w₀ cov n π hπ := by
  classical
  letI := hπ
  let A : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n p.1) ∂(jointLaw π cov)
  let S : ℝ := ∫ p : V d × V d,
    (n : ℝ) * support Ω (localMean μ n (posteriorMean π cov (obsVar p)))
      ∂(jointLaw π cov)
  let L₁ : ℝ := ∫ p : V d × V d,
    (n : ℝ) * dot (localStep n p.1) w₀ ∂(jointLaw π cov)
  let L₂ : ℝ := ∫ p : V d × V d,
    (n : ℝ) * dot (localStep n (posteriorMean π cov (obsVar p))) w₀
      ∂(jointLaw π cov)
  have hbay : priorBayesRisk Ω μ cov n π hπ = A - S := by
    simpa [A, S] using priorBayesRisk_eq_split (n := n) Ω μ cov hM π hπ hπM hΩ hne
  have hRT : priorExpectedRemainder Ω μ w₀ cov n π hπ =
      A - (n : ℝ) * support Ω μ - L₁ := by
    simpa [A, L₁] using
      priorExpectedRemainder_eq_split Ω μ w₀ cov hM π hπ hπM hΩ hne
  have hRM : priorExpectedPosteriorRemainder Ω μ w₀ cov n π hπ =
      S - (n : ℝ) * support Ω μ - L₂ := by
    simpa [S, L₂] using
      priorExpectedPosteriorRemainder_eq_split Ω μ w₀ cov hM π hπ hπM hΩ hne
  have hL : L₁ = L₂ :=
    integral_scaled_dot_localStep_eq_posterior hM π cov hπM w₀
  rw [hbay, hRT, hRM, hL]
  ring

/-! ## Integral second-order Taylor expansion -/

lemma hasDerivAt_support_line {d : ℕ} (f : V d → ℝ) (x h : V d) (s : ℝ)
    (hf : DifferentiableAt ℝ f (x + s • h)) :
    HasDerivAt (fun t : ℝ => f (x + t • h)) (fderiv ℝ f (x + s • h) h) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt s hline

lemma hasDerivAt_deriv_support_line {d : ℕ} (f : V d → ℝ) (x h : V d) (s : ℝ)
    (hf : ContDiffAt ℝ 2 f (x + s • h)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • h) h)
      (hessCLM f (x + s • h) h h) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  have hfderiv : ContDiffAt ℝ 1 (fderiv ℝ f) (x + s • h) :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hF : HasFDerivAt (fderiv ℝ f) (hessCLM f (x + s • h)) (x + s • h) :=
    (hfderiv.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • h))
      (hessCLM f (x + s • h) h) s := by
    simpa [Function.comp_def] using hF.comp_hasDerivAt s hline
  have happly : HasFDerivAt (fun L : V d →L[ℝ] ℝ => L h)
      (ContinuousLinearMap.apply ℝ ℝ h) (fderiv ℝ f (x + s • h)) :=
    (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt
  simpa [Function.comp_def] using happly.comp_hasDerivAt s hcomp

lemma hessCLM_continuousAt_of_contDiffAt {d : ℕ} {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun z : V d => hessCLM f z) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact h1.continuousAt_fderiv (by norm_num)

lemma second_order_taylor_integral {d : ℕ} {f : V d → ℝ} {x h : V d}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + s • h)) :
    f (x + h) - f x - fderiv ℝ f x h =
      ∫ s in (0 : ℝ)..1, (1 - s) * hessCLM f (x + s • h) h h := by
  let γ : ℝ → V d := fun s => x + s • h
  let g : ℝ → ℝ := fun s => f (γ s)
  let q : ℝ → ℝ := fun s => fderiv ℝ f (γ s) h
  let r : ℝ → ℝ := fun s => hessCLM f (γ s) h h
  have hγ : ∀ s, HasDerivAt γ h s := by
    intro s
    simpa [γ] using ((hasDerivAt_id s).smul_const h).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x + h := by simp [γ]
  have hf_cont : ContinuousOn (fun z : V d => fderiv ℝ f z) (γ '' Set.Icc (0 : ℝ) 1) := by
    intro z hz
    rcases hz with ⟨s, hs, rfl⟩
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (γ s) :=
      (hseg s hs).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.continuousAt.continuousWithinAt
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (γ '' Set.Icc (0 : ℝ) 1) :=
    Set.mapsTo_image γ _
  have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) 1) := by
    have hcomp : ContinuousOn (fun s => fderiv ℝ f (γ s)) (Set.Icc (0 : ℝ) 1) :=
      hf_cont.comp hγ_cont.continuousOn hγ_maps
    exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn hcomp
  have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (q s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    have hd : DifferentiableAt ℝ f (γ s) := (hseg s hs').differentiableAt (by norm_num)
    simpa [g, q, γ] using hasDerivAt_support_line f x h s hd
  have hg_int : IntervalIntegrable q volume (0 : ℝ) 1 :=
    hq_cont.intervalIntegrable_of_Icc (by norm_num)
  have hg_ftc : ∫ s in (0 : ℝ)..1, q s = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_int
  have hr_cont : ContinuousOn r (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hc : ContinuousAt (fun z : V d => hessCLM f z) (γ s) :=
      hessCLM_continuousAt_of_contDiffAt (hseg s hs)
    have hcomp : ContinuousAt (fun t : ℝ => hessCLM f (γ t)) s :=
      hc.comp hγ_cont.continuousAt
    have happly : ContinuousAt (fun t : ℝ => (hessCLM f (γ t)) h h) s :=
      (hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact happly.continuousWithinAt
  have hq_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt q (r s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    simpa [q, r, γ] using hasDerivAt_deriv_support_line f x h s (hseg s hs')
  have hr_int : IntervalIntegrable r volume (0 : ℝ) 1 :=
    hr_cont.intervalIntegrable_of_Icc (by norm_num)
  let A : ℝ → ℝ := fun s => (1 - s) * (q s - q 0)
  have hA_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt A (-(q s - q 0) + (1 - s) * r s) s := by
    intro s hs
    have hq_s : HasDerivAt q (r s) s := hq_deriv s hs
    have hsub : HasDerivAt (fun t => q t - q 0) (r s) s := hq_s.sub_const (q 0)
    have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    convert hlin.mul hsub using 1
    ring
  have hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) 1) := by
    have hq_sub : ContinuousOn (fun s => q s - q 0) (Set.Icc (0 : ℝ) 1) :=
      hq_cont.sub continuousOn_const
    exact (continuousOn_const.sub continuousOn_id).mul hq_sub
  have hA_int : IntervalIntegrable (fun s => -(q s - q 0) + (1 - s) * r s)
      volume (0 : ℝ) 1 := by
    have hterm1 : IntervalIntegrable (fun s => -(q s - q 0)) volume (0 : ℝ) 1 :=
      (((hq_cont.sub continuousOn_const).neg).intervalIntegrable_of_Icc (by norm_num))
    have hterm2 : IntervalIntegrable (fun s => (1 - s) * r s) volume (0 : ℝ) 1 :=
      (((continuousOn_const.sub continuousOn_id).mul hr_cont).intervalIntegrable_of_Icc
        (by norm_num))
    exact hterm1.add hterm2
  have hA_ftc : ∫ s in (0 : ℝ)..1, (-(q s - q 0) + (1 - s) * r s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA_deriv hA_int]
    simp [A]
  have h1 : IntervalIntegrable (fun s => -(q s - q 0)) volume (0 : ℝ) 1 :=
    (((hq_cont.sub continuousOn_const).neg).intervalIntegrable_of_Icc (by norm_num))
  have h2 : IntervalIntegrable (fun s => (1 - s) * r s) volume (0 : ℝ) 1 :=
    (((continuousOn_const.sub continuousOn_id).mul hr_cont).intervalIntegrable_of_Icc
      (by norm_num))
  have hsplit : (∫ s in (0 : ℝ)..1, (-(q s - q 0) + (1 - s) * r s)) =
      -(∫ s in (0 : ℝ)..1, (q s - q 0)) + ∫ s in (0 : ℝ)..1, (1 - s) * r s := by
    rw [intervalIntegral.integral_add h1 h2]
    have hneg : (∫ s in (0 : ℝ)..1, -(q s - q 0)) =
        -(∫ s in (0 : ℝ)..1, (q s - q 0)) := by
      simpa using intervalIntegral.integral_neg (a := (0 : ℝ)) (b := 1)
        (f := fun s => q s - q 0)
    rw [hneg]
  let g₀ : ℝ → ℝ := fun s => g s - s * q 0
  have hg₀_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g₀ (q s - q 0) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    have hd : DifferentiableAt ℝ f (γ s) := (hseg s hs').differentiableAt (by norm_num)
    have hg_s : HasDerivAt g (q s) s := hg_deriv s hs
    have hlin : HasDerivAt (fun t : ℝ => t * q 0) (q 0) s := by
      simpa using (hasDerivAt_id s).mul_const (q 0)
    simpa [g₀] using hg_s.sub hlin
  have hqsub_int : IntervalIntegrable (fun s => q s - q 0) volume (0 : ℝ) 1 :=
    (hq_cont.sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hqsub_ftc : ∫ s in (0 : ℝ)..1, (q s - q 0) = g 1 - g 0 - q 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg₀_deriv hqsub_int]
    simp [g₀]
    ring
  have htarget : ∫ s in (0 : ℝ)..1, (1 - s) * r s = (g 1 - g 0) - q 0 := by
    have hzero : (-(∫ s in (0 : ℝ)..1, (q s - q 0))) +
        ∫ s in (0 : ℝ)..1, (1 - s) * r s = 0 := by
      rw [← hsplit]
      exact hA_ftc
    rw [hqsub_ftc] at hzero
    linarith
  have hq0 : q 0 = fderiv ℝ f x h := by simp [q, γ, hγ0]
  have htarget' : g 1 - g 0 - fderiv ℝ f x h =
      ∫ s in (0 : ℝ)..1, (1 - s) * r s := by
    rw [← hq0]
    exact htarget.symm
  simpa [g, r, γ, hγ0, hγ1] using htarget'

lemma localStep_eq_smul {d : ℕ} (n : ℕ) (t : V d) :
    localStep n t = (Real.sqrt (n : ℝ))⁻¹ • t := rfl

lemma eNorm_localStep {d : ℕ} {n : ℕ} (hn : 0 < n) (t : V d) :
    eNorm (localStep n t) = (Real.sqrt (n : ℝ))⁻¹ * eNorm t := by
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  unfold eNorm localStep
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt)]

lemma hessCLM_localStep_scale {d : ℕ} (f : V d → ℝ) (x t : V d) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * hessCLM f x (localStep n t) (localStep n t) = hessCLM f x t t := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp only [localStep, map_smul, smul_eq_mul]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc
    (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ * hessCLM f x t t))
        = ((n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹)) *
            hessCLM f x t t := by ring
    _ = (((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
          ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹)) *
            hessCLM f x t t) := by rw [hsq]
    _ = hessCLM f x t t := by
      field_simp [hsqrt]

lemma qform_hessianMatrix_eq {d : ℕ} (f : V d → ℝ) (x t : V d) :
    qform (hessianMatrix f x) t = hessCLM f x t t := by
  unfold qform
  exact (hessianMatrix_bilin f x t t).symm

lemma qform_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (t : V d) :
    qform (A - B) t = qform A t - qform B t := by
  simp only [qform, dot, Matrix.sub_mulVec, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

noncomputable def taylorError {d : ℕ} (f : V d → ℝ) (μ w₀ : V d) (n : ℕ) (t : V d) : ℝ :=
  (n : ℝ) * (f (μ + localStep n t) - f μ - dot (localStep n t) w₀) -
    (1 / 2 : ℝ) * qform (hessianMatrix f μ) t

lemma continuousOn_hessCLM_localStep {d : ℕ} {f : V d → ℝ} {μ t : V d} {n : ℕ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (μ + s • localStep n t)) (u v : V d) :
    ContinuousOn (fun s : ℝ => hessCLM f (μ + s • localStep n t) u v) (Set.Icc (0 : ℝ) 1) := by
  intro s hs
  have hc : ContinuousAt (fun z : V d => hessCLM f z) (μ + s • localStep n t) :=
    hessCLM_continuousAt_of_contDiffAt (hseg s hs)
  have hline : ContinuousAt (fun r : ℝ => μ + r • localStep n t) s := by fun_prop
  have hcomp : ContinuousAt (fun r : ℝ => hessCLM f (μ + r • localStep n t)) s := by
    exact ContinuousAt.comp (f := fun r : ℝ => μ + r • localStep n t)
      (g := fun z : V d => hessCLM f z) hc hline
  exact ((hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt

lemma taylorError_eq_integral {d : ℕ} (f : V d → ℝ) (μ w₀ : V d) (n : ℕ) (t : V d)
    (hn : 0 < n) (hw₀ : ∀ u : V d, fderiv ℝ f μ u = dot u w₀)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (μ + s • localStep n t)) :
    taylorError f μ w₀ n t =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * (hessCLM f (μ + s • localStep n t) t t - hessCLM f μ t t) := by
  have hrem := second_order_taylor_integral (f := f) (x := μ) (h := localStep n t) (by simpa using hseg)
  have hrem' : f (μ + localStep n t) - f μ - dot (localStep n t) w₀ =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * hessCLM f (μ + s • localStep n t) (localStep n t) (localStep n t) := by
    rw [← hw₀ (localStep n t)]
    exact hrem
  have hint_hess : IntervalIntegrable (fun s : ℝ =>
      (1 - s) * hessCLM f (μ + s • localStep n t) (localStep n t) (localStep n t))
      volume (0 : ℝ) 1 :=
    ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_hessCLM_localStep hseg (localStep n t) (localStep n t))).intervalIntegrable_of_Icc
      (by norm_num)
  have hscale : (n : ℝ) * (∫ s in (0 : ℝ)..1,
        (1 - s) * hessCLM f (μ + s • localStep n t) (localStep n t) (localStep n t)) =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * hessCLM f (μ + s • localStep n t) t t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change (n : ℝ) * ((1 - s) * hessCLM f (μ + s • localStep n t)
      (localStep n t) (localStep n t)) =
        (1 - s) * hessCLM f (μ + s • localStep n t) t t
    rw [show (n : ℝ) * ((1 - s) * hessCLM f (μ + s • localStep n t)
      (localStep n t) (localStep n t)) =
        (1 - s) * ((n : ℝ) * hessCLM f (μ + s • localStep n t)
          (localStep n t) (localStep n t)) by ring]
    rw [hessCLM_localStep_scale f (μ + s • localStep n t) t hn]
  have hconst : (∫ s in (0 : ℝ)..1, (1 - s)) = (1 / 2 : ℝ) := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun s : ℝ => s) volume (0 : ℝ) 1 :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2]
    simp [intervalIntegral.integral_const, integral_id]
    norm_num
  have hmid : (1 / 2 : ℝ) * hessCLM f μ t t =
      ∫ s in (0 : ℝ)..1, (1 - s) * hessCLM f μ t t := by
    rw [intervalIntegral.integral_mul_const, hconst]
  have hint_a : IntervalIntegrable (fun s : ℝ =>
      (1 - s) * hessCLM f (μ + s • localStep n t) t t) volume (0 : ℝ) 1 :=
    ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_hessCLM_localStep hseg t t)).intervalIntegrable_of_Icc (by norm_num)
  have hint_b : IntervalIntegrable (fun s : ℝ =>
      (1 - s) * hessCLM f μ t t) volume (0 : ℝ) 1 :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc
      (by norm_num)
  have hsplit : (∫ s in (0 : ℝ)..1,
      (1 - s) * (hessCLM f (μ + s • localStep n t) t t - hessCLM f μ t t)) =
      (∫ s in (0 : ℝ)..1, (1 - s) * hessCLM f (μ + s • localStep n t) t t) -
        ∫ s in (0 : ℝ)..1, (1 - s) * hessCLM f μ t t := by
    have hfun : (fun s : ℝ => (1 - s) *
        (hessCLM f (μ + s • localStep n t) t t - hessCLM f μ t t)) =
        fun s => (1 - s) * hessCLM f (μ + s • localStep n t) t t -
          (1 - s) * hessCLM f μ t t := by
      funext s; ring
    rw [hfun, intervalIntegral.integral_sub hint_a hint_b]
  rw [taylorError, hrem', hscale, qform_hessianMatrix_eq, hmid, hsplit]

lemma norm_le_eNorm {d : ℕ} (x : V d) : ‖x‖ ≤ eNorm x := by
  rw [pi_norm_le_iff_of_nonneg (eNorm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using abs_coord_le_eNorm x i

lemma abs_qform_le {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) {t : V d} {M : ℝ}
    (ht : t ∈ B2 d M) :
    |qform D t| ≤ (∑ i, ∑ j, |D i j|) * M ^ 2 := by
  rw [qform_expand]
  calc
    |∑ i, ∑ j, D i j * (t i * t j)|
        ≤ ∑ i, |∑ j, D i j * (t i * t j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D i j * (t i * t j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D i j| * M ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hti : |t i| ≤ M := (abs_coord_le_eNorm t i).trans ht
      have htj : |t j| ≤ M := (abs_coord_le_eNorm t j).trans ht
      have hM : 0 ≤ M := (eNorm_nonneg t).trans ht
      rw [abs_mul, abs_mul]
      have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
      have h1 : |D i j| * |t i| ≤ |D i j| * M := by gcongr
      have h2 : (|D i j| * |t i|) * |t j| ≤ (|D i j| * M) * M := by gcongr
      nlinarith [abs_nonneg (D i j)]
    _ = (∑ i, ∑ j, |D i j|) * M ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]

lemma hessianMatrix_entry_continuousAt {d : ℕ} {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    ContinuousAt (fun z : V d => hessianMatrix f z i j) x := by
  have hh : ContinuousAt (fun z : V d => hessCLM f z) x :=
    hessCLM_continuousAt_of_contDiffAt hf
  have heval : Continuous (fun L : V d →L[ℝ] V d →L[ℝ] ℝ =>
      L (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))) := by
    fun_prop
  exact heval.continuousAt.comp hh

noncomputable def hessDiffSum {d : ℕ} (f : V d → ℝ) (μ z : V d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    |hessianMatrix f z i j - hessianMatrix f μ i j|

lemma hessianMatrix_continuousAt {d : ℕ} {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun z : V d => hessianMatrix f z) x := by
  exact continuousAt_pi' fun i =>
    continuousAt_pi' fun j => hessianMatrix_entry_continuousAt hf i j

lemma hessDiffSum_continuousAt {d : ℕ} {f : V d → ℝ} {μ : V d}
    (hf : ContDiffAt ℝ 2 f μ) :
    ContinuousAt (fun z : V d => hessDiffSum f μ z) μ := by
  have hmat : ContinuousAt (fun z : V d => hessianMatrix f z) μ :=
    hessianMatrix_continuousAt hf
  let F : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A =>
    ∑ i : Fin d, ∑ j : Fin d, |A i j - hessianMatrix f μ i j|
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hcomp := hF.continuousAt.comp hmat
  simpa [hessDiffSum, Function.comp_def, F] using hcomp

lemma hessDiffSum_self {d : ℕ} (f : V d → ℝ) (μ : V d) :
    hessDiffSum f μ μ = 0 := by
  simp [hessDiffSum]

lemma eNorm_localStep_le {d : ℕ} {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {t : V d} (ht : t ∈ B2 d M) :
    eNorm (localStep n t) ≤ M / Real.sqrt (n : ℝ) := by
  rw [eNorm_localStep hn]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  calc
    (Real.sqrt (n : ℝ))⁻¹ * eNorm t ≤ (Real.sqrt (n : ℝ))⁻¹ * M := by
      gcongr
      exact ht
    _ = M / Real.sqrt (n : ℝ) := by rw [div_eq_mul_inv, mul_comm]

lemma segment_dist_lt {d : ℕ} {μ h : V d} {r : ℝ} (hr : 0 ≤ r) (hh : ‖h‖ < r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : dist (μ + s • h) μ < r := by
  rw [dist_eq_norm]
  have hsub : μ + s • h - μ = s • h := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  calc
    |s| * ‖h‖ ≤ 1 * ‖h‖ := by gcongr
    _ = ‖h‖ := by ring
    _ < r := hh

lemma contDiffAt_segment_of_ball {d : ℕ} {f : V d → ℝ} {μ : V d} {δ : ℝ}
    (hδ : 0 < δ) (hball : ∀ ⦃y : V d⦄, dist y μ < δ → ContDiffAt ℝ 2 f y)
    {h : V d} (hh : ‖h‖ < δ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (μ + s • h) := by
  intro s hs
  exact hball (segment_dist_lt hδ.le hh hs)

theorem taylorError_tendsto_uniform {d : ℕ} (f : V d → ℝ) {μ : V d} {M : ℝ}
    (hM : 0 ≤ M) (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 f z) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ B2 d M,
      |taylorError f μ (grad f μ) n t| < ε := by
  classical
  obtain ⟨δ₀, hδ₀pos, hδ₀ball⟩ := Metric.eventually_nhds_iff.mp hsmooth
  have hfμ : ContDiffAt ℝ 2 f μ := hsmooth.self_of_nhds
  have hw₀ : ∀ u : V d, fderiv ℝ f μ u = dot u (grad f μ) := by
    intro u
    have hd : DifferentiableAt ℝ f μ := hfμ.differentiableAt (by norm_num)
    rw [← grad_spec hd.hasFDerivAt u, dot_comm]
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlim : Tendsto (fun n : ℕ => M * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul M
  intro ε hε
  let δ : ℝ := ε / (2 * (M ^ 2 + 1))
  have hden : 0 < 2 * (M ^ 2 + 1) := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have hdiff_cont : ContinuousAt (fun z : V d => hessDiffSum f μ z) μ :=
    hessDiffSum_continuousAt hfμ
  have hdiff_tendsto : Tendsto (fun z : V d => hessDiffSum f μ z) (𝓝 μ) (𝓝 0) := by
    simpa [ContinuousAt, hessDiffSum_self] using hdiff_cont
  have hdiff_ev : ∀ᶠ z in 𝓝 μ, hessDiffSum f μ z < δ :=
    hdiff_tendsto.eventually (Iio_mem_nhds hδpos)
  obtain ⟨η, hηpos, hηball⟩ := Metric.eventually_nhds_iff.mp hdiff_ev
  let ρ : ℝ := min δ₀ η
  have hρpos : 0 < ρ := lt_min hδ₀pos hηpos
  have hρlim : ∀ᶠ n : ℕ in atTop, M * (Real.sqrt (n : ℝ))⁻¹ < ρ :=
    hlim.eventually (Iio_mem_nhds hρpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hρlim
  refine ⟨N + 1, ?_⟩
  intro n hn t ht
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) hn
  have hnN : n ≥ N := le_trans (Nat.le_succ N) hn
  have hnorm_le : ‖localStep n t‖ < ρ := by
    calc
      ‖localStep n t‖ ≤ eNorm (localStep n t) := norm_le_eNorm _
      _ ≤ M / Real.sqrt (n : ℝ) := eNorm_localStep_le hnpos hM ht
      _ = M * (Real.sqrt (n : ℝ))⁻¹ := by rw [div_eq_mul_inv]
      _ < ρ := hN n hnN
  have hnormδ₀ : ‖localStep n t‖ < δ₀ := lt_of_lt_of_le hnorm_le (min_le_left _ _)
  have hnormη : ‖localStep n t‖ < η := lt_of_lt_of_le hnorm_le (min_le_right _ _)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (μ + s • localStep n t) :=
    contDiffAt_segment_of_ball hδ₀pos hδ₀ball hnormδ₀
  have hEq := taylorError_eq_integral f μ (grad f μ) n t hnpos hw₀ hseg
  have hfun : (fun s : ℝ => (1 - s) *
      (hessCLM f (μ + s • localStep n t) t t - hessCLM f μ t t)) =
      fun s => (1 - s) * qform (hessianMatrix f (μ + s • localStep n t) -
        hessianMatrix f μ) t := by
    funext s
    rw [qform_sub, qform_hessianMatrix_eq, qform_hessianMatrix_eq]
  rw [hEq, hfun]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - s) * qform (hessianMatrix f (μ + s • localStep n t) -
        hessianMatrix f μ) t‖ ≤ M ^ 2 * δ := by
    intro s hs
    have hs_u : s ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
      exact hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs_u.1, hs_u.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |1 - s| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hsIcc.2])]
      linarith [hsIcc.1]
    have hq := abs_qform_le (hessianMatrix f (μ + s • localStep n t) -
      hessianMatrix f μ) ht
    have hdist : dist (μ + s • localStep n t) μ < η :=
      segment_dist_lt hηpos.le hnormη hsIcc
    have hsumlt : (∑ i : Fin d, ∑ j : Fin d,
        |(hessianMatrix f (μ + s • localStep n t) - hessianMatrix f μ) i j|) < δ := by
      simpa [hessDiffSum, Matrix.sub_apply] using hηball hdist
    have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        |(hessianMatrix f (μ + s • localStep n t) - hessianMatrix f μ) i j| := by
      positivity
    calc
      |1 - s| * |qform (hessianMatrix f (μ + s • localStep n t) -
          hessianMatrix f μ) t|
          ≤ 1 * ((∑ i : Fin d, ∑ j : Fin d,
            |(hessianMatrix f (μ + s • localStep n t) - hessianMatrix f μ) i j|) * M ^ 2) := by
              gcongr
      _ ≤ 1 * (δ * M ^ 2) := by gcongr
      _ = M ^ 2 * δ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M ^ 2 * δ) hbound
  have hleε : M ^ 2 * δ < ε := by
    have hM2 : M ^ 2 ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
    have hcalc : M ^ 2 * δ = (M ^ 2 / (M ^ 2 + 1)) * (ε / 2) := by
      dsimp [δ]
      field_simp [show M ^ 2 + 1 ≠ 0 by positivity]
    rw [hcalc]
    have hratio : M ^ 2 / (M ^ 2 + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [sq_nonneg M]
    nlinarith
  have hfinal : |∫ s in (0 : ℝ)..1, (1 - s) * qform (hessianMatrix f
      (μ + s • localStep n t) - hessianMatrix f μ) t| ≤ M ^ 2 * δ := by
    simpa using hint
  exact lt_of_le_of_lt hfinal hleε

/-! ## Prior quadratic risk functional -/

lemma integral_coord_mul_posterior_coord {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i j : Fin d) :
    ∫ p : V d × V d, p.1 i * posteriorMean π cov (obsVar p) j ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j
          ∂(jointLaw π cov) := by
  classical
  letI := ‹IsProbabilityMeasure π›
  let ν := jointLaw π cov
  have hm : obsSigma d ≤ (Prod.instMeasurableSpace : MeasurableSpace (V d × V d)) :=
    (measurable_obsVar (d := d)).comap_le
  let f : V d × V d → ℝ := fun p => p.1 i
  let g : V d × V d → ℝ := fun p => posteriorMean π cov (obsVar p) j
  have hpost : @Measurable (V d × V d) (V d) Prod.instMeasurableSpace _
      (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hf_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ f :=
    (measurable_pi_apply i).comp measurable_fst
  have hg_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ g :=
    (measurable_pi_apply j).comp hpost
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hP_mem : ∀ᵐ p ∂ν, posteriorMean π cov (obsVar p) ∈ B2 d M :=
    posteriorMean_mem_B2_ae hM π cov hπM
  have hf_bound : ∀ᵐ p ∂ν, ‖f p‖ ≤ M := by
    filter_upwards [hT_mem] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm p.1 i).trans hp
  have hg_bound : ∀ᵐ p ∂ν, ‖g p‖ ≤ M := by
    filter_upwards [hP_mem] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm (posteriorMean π cov (obsVar p)) j).trans hp
  have hf_int : Integrable f ν :=
    (integrable_const M).mono' hf_meas.aestronglyMeasurable hf_bound
  have hfg_bound : ∀ᵐ p ∂ν, ‖(f * g) p‖ ≤ M * M := by
    filter_upwards [hf_bound, hg_bound] with p hp hq
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hp hq (norm_nonneg _) hM
  have hfg_int : Integrable (f * g) ν :=
    (integrable_const (M * M)).mono' (hf_meas.mul hg_meas).aestronglyMeasurable hfg_bound
  have hg_comap : Measurable[obsSigma d] g := by
    change Measurable[MeasurableSpace.comap (obsVar (d := d)) inferInstance]
      (fun p : V d × V d => posteriorMean π cov (obsVar p) j)
    exact ((measurable_pi_apply j).comp (posteriorMean_measurable π cov)).comp
      (comap_measurable (m := (inferInstance : MeasurableSpace (V d)))
        (obsVar (d := d)))
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_right
    (μ := ν) (m := obsSigma d) (f := f) (g := g)
    hg_comap.stronglyMeasurable.aestronglyMeasurable hfg_int hf_int
  have hfcond_eq_g : ∀ᵐ p ∂ν, ν[f | obsSigma d] p = posteriorMean π cov (obsVar p) i := by
    have hvec_int : Integrable (fun p : V d × V d => p.1) ν :=
      integrable_fst_of_prior hM π cov hπM
    have hcoord := condExp_dot_eq (μ := ν) (m := obsSigma d) hm hvec_int
      (Pi.single i (1 : ℝ))
    filter_upwards [hcoord] with p hp
    have hp' : (ν[fun q : V d × V d => q.1 | obsSigma d] p) i = ν[f | obsSigma d] p := by
      simpa [f, dot_single_left, posteriorMeanRaw, obsSigma, ν] using hp
    calc
      ν[f | obsSigma d] p = (ν[fun q : V d × V d => q.1 | obsSigma d] p) i := hp'.symm
      _ = (posteriorMeanRaw π cov p) i := by rfl
      _ = posteriorMean π cov (obsVar p) i := by
        rw [← posteriorMean_comp_apply π cov p]
  have hprod_eq : (∫ p : V d × V d, f p * g p ∂ν) =
      ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν := by
    calc
      ∫ p : V d × V d, f p * g p ∂ν
          = ∫ p : V d × V d, ν[f * g | obsSigma d] p ∂ν := by
              exact (MeasureTheory.integral_condExp (μ := ν) (m := obsSigma d) (f := f * g) hm).symm
      _ = ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν :=
              MeasureTheory.integral_congr_ae hpull
  have hpostg_bound : ∀ᵐ p ∂ν,
      ‖(posteriorMean π cov (obsVar p) i) * g p‖ ≤ M * M := by
    have hP_i : ∀ᵐ p ∂ν, ‖posteriorMean π cov (obsVar p) i‖ ≤ M := by
      filter_upwards [hP_mem] with p hp
      rw [Real.norm_eq_abs]
      exact (abs_coord_le_eNorm _ i).trans hp
    filter_upwards [hP_i, hg_bound] with p hp hq
    rw [norm_mul]
    exact mul_le_mul hp hq (norm_nonneg _) hM
  have hpostg_int : Integrable
      (fun p : V d × V d => posteriorMean π cov (obsVar p) i * g p) ν := by
    exact (integrable_const (M * M)).mono'
      (((measurable_pi_apply i).comp hpost).mul hg_meas).aestronglyMeasurable hpostg_bound
  calc
    ∫ p : V d × V d, p.1 i * posteriorMean π cov (obsVar p) j ∂(jointLaw π cov)
        = ∫ p : V d × V d, f p * g p ∂ν := rfl
    _ = ∫ p : V d × V d, (posteriorMean π cov (obsVar p) i) * g p ∂ν := by
          rw [hprod_eq]
          apply MeasureTheory.integral_congr_ae
          filter_upwards [hfcond_eq_g] with p hp
          rw [hp]
    _ = ∫ p : V d × V d,
          posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j
            ∂(jointLaw π cov) := rfl

lemma dot_mulVec_comm_of_symm {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ i j, H i j = H j i) (x y : V d) :
    dot x (H *ᵥ y) = dot y (H *ᵥ x) := by
  simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsymm j i]
  ring

lemma qform_sub_symm {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ i j, H i j = H j i) (x y : V d) :
    qform H (x - y) = qform H x - 2 * dot x (H *ᵥ y) + qform H y := by
  have hmul : H *ᵥ (x - y) = H *ᵥ x - H *ᵥ y := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  unfold qform
  rw [hmul, dot_sub_left, dot_sub_right, dot_sub_right]
  have hcomm := dot_mulVec_comm_of_symm H hsymm x y
  ring_nf
  rw [hcomm]
  ring

lemma integrable_fst_coord_mul {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i j : Fin d) :
    Integrable (fun p : V d × V d => p.1 i * p.1 j) (jointLaw π cov) := by
  have hmem := ae_mem_B2_fst π cov hπM
  have hmeas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d => p.1 i * p.1 j) :=
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_fst)
  have hbound : ∀ᵐ p ∂(jointLaw π cov), ‖p.1 i * p.1 j‖ ≤ M * M := by
    filter_upwards [hmem] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hi : |p.1 i| ≤ M := (abs_coord_le_eNorm p.1 i).trans hp
    have hj : |p.1 j| ≤ M := (abs_coord_le_eNorm p.1 j).trans hp
    exact mul_le_mul hi hj (abs_nonneg _) hM
  exact (integrable_const (M * M)).mono' hmeas.aestronglyMeasurable hbound

lemma integrable_posterior_coord_mul {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i j : Fin d) :
    Integrable (fun p : V d × V d =>
      posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j)
      (jointLaw π cov) := by
  have hmem := posteriorMean_mem_B2_ae hM π cov hπM
  have hpost : Measurable (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hmeas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d =>
        posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j) :=
    ((measurable_pi_apply i).comp hpost).mul ((measurable_pi_apply j).comp hpost)
  have hbound : ∀ᵐ p ∂(jointLaw π cov),
      ‖posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j‖ ≤ M * M := by
    filter_upwards [hmem] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hi : |posteriorMean π cov (obsVar p) i| ≤ M :=
      (abs_coord_le_eNorm _ i).trans hp
    have hj : |posteriorMean π cov (obsVar p) j| ≤ M :=
      (abs_coord_le_eNorm _ j).trans hp
    exact mul_le_mul hi hj (abs_nonneg _) hM
  exact (integrable_const (M * M)).mono' hmeas.aestronglyMeasurable hbound

lemma integrable_fst_coord_mul_posterior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i j : Fin d) :
    Integrable (fun p : V d × V d => p.1 i * posteriorMean π cov (obsVar p) j)
      (jointLaw π cov) := by
  have hT := ae_mem_B2_fst π cov hπM
  have hP := posteriorMean_mem_B2_ae hM π cov hπM
  have hpost : Measurable (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hmeas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _
      (fun p : V d × V d => p.1 i * posteriorMean π cov (obsVar p) j) :=
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply j).comp hpost)
  have hbound : ∀ᵐ p ∂(jointLaw π cov),
      ‖p.1 i * posteriorMean π cov (obsVar p) j‖ ≤ M * M := by
    filter_upwards [hT, hP] with p hp hq
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hi : |p.1 i| ≤ M := (abs_coord_le_eNorm p.1 i).trans hp
    have hj : |posteriorMean π cov (obsVar p) j| ≤ M :=
      (abs_coord_le_eNorm _ j).trans hq
    exact mul_le_mul hi hj (abs_nonneg _) hM
  exact (integrable_const (M * M)).mono' hmeas.aestronglyMeasurable hbound

lemma integrable_qform_fst {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d => qform H p.1) (jointLaw π cov) := by
  have hfun : (fun p : V d × V d => qform H p.1) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (p.1 i * p.1 j) := by
    funext p; exact qform_expand H p.1
  rw [hfun]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_fst_coord_mul cov π hM hπM i j).const_mul (H i j)

lemma integrable_qform_posterior {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d => qform H (posteriorMean π cov (obsVar p)))
      (jointLaw π cov) := by
  have hfun : (fun p : V d × V d => qform H (posteriorMean π cov (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * (posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j) := by
    funext p; exact qform_expand H (posteriorMean π cov (obsVar p))
  rw [hfun]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_posterior_coord_mul cov π hM hπM i j).const_mul (H i j)

lemma integrable_dot_fst_mulVec_posterior {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d =>
      dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))) (jointLaw π cov) := by
  have hfun : (fun p : V d × V d => dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * (p.1 i * posteriorMean π cov (obsVar p) j) := by
    funext p
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_fst_coord_mul_posterior cov π hM hπM i j).const_mul (H i j)

lemma integral_dot_fst_mulVec_posterior_eq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    ∫ p : V d × V d, dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))
        ∂(jointLaw π cov) =
      ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
        ∂(jointLaw π cov) := by
  have hleft : (fun p : V d × V d => dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * (p.1 i * posteriorMean π cov (obsVar p) j) := by
    funext p
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hright : (fun p : V d × V d => qform H (posteriorMean π cov (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * (posteriorMean π cov (obsVar p) i * posteriorMean π cov (obsVar p) j) := by
    funext p; exact qform_expand H _
  rw [hleft, hright]
  have hL_i : ∀ i : Fin d, Integrable (fun p : V d × V d =>
      ∑ j : Fin d, H i j * (p.1 i * posteriorMean π cov (obsVar p) j))
      (jointLaw π cov) := fun i =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_fst_coord_mul_posterior cov π hM hπM i j).const_mul (H i j)
  have hR_i : ∀ i : Fin d, Integrable (fun p : V d × V d =>
      ∑ j : Fin d, H i j * (posteriorMean π cov (obsVar p) i *
        posteriorMean π cov (obsVar p) j)) (jointLaw π cov) := fun i =>
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_posterior_coord_mul cov π hM hπM i j).const_mul (H i j)
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hL_i i),
    MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hR_i i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finset_sum Finset.univ
      (fun j _ => (integrable_fst_coord_mul_posterior cov π hM hπM i j).const_mul (H i j)),
    MeasureTheory.integral_finset_sum Finset.univ
      (fun j _ => (integrable_posterior_coord_mul cov π hM hπM i j).const_mul (H i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_coord_mul_posterior_coord cov π hM hπM i j]

lemma integral_qform_sub_eq {d : ℕ} {f : V d → ℝ} {μ : V d}
    (hf : ContDiffAt ℝ 2 f μ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    ∫ p : V d × V d, qform (hessianMatrix f μ)
        (p.1 - posteriorMean π cov (obsVar p)) ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        (qform (hessianMatrix f μ) p.1 -
          qform (hessianMatrix f μ) (posteriorMean π cov (obsVar p)))
          ∂(jointLaw π cov) := by
  let H := hessianMatrix f μ
  have hsymm : ∀ i j, H i j = H j i := fun i j => hessianMatrix_symm hf i j
  have hpoint : ∀ p : V d × V d,
      qform H (p.1 - posteriorMean π cov (obsVar p)) =
        qform H p.1 - 2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p)) +
          qform H (posteriorMean π cov (obsVar p)) :=
    fun p => qform_sub_symm H hsymm _ _
  have hq1 : Integrable (fun p : V d × V d => qform H p.1) (jointLaw π cov) :=
    integrable_qform_fst H cov π hM hπM
  have hcr : Integrable (fun p : V d × V d =>
      2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))) (jointLaw π cov) :=
    (integrable_dot_fst_mulVec_posterior H cov π hM hπM).const_mul 2
  have hq2 : Integrable (fun p : V d × V d =>
      qform H (posteriorMean π cov (obsVar p))) (jointLaw π cov) :=
    integrable_qform_posterior H cov π hM hπM
  calc
    ∫ p : V d × V d, qform (hessianMatrix f μ)
        (p.1 - posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)
        = ∫ p : V d × V d,
            (qform H p.1 - 2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p)) +
              qform H (posteriorMean π cov (obsVar p))) ∂(jointLaw π cov) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with p
              exact hpoint p
    _ = (∫ p : V d × V d, qform H p.1 ∂(jointLaw π cov)) -
          ∫ p : V d × V d,
            2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p)) ∂(jointLaw π cov) +
          ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) := by
            let f1 : V d × V d → ℝ := fun p => qform H p.1
            let f2 : V d × V d → ℝ := fun p =>
              2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))
            let f3 : V d × V d → ℝ := fun p =>
              qform H (posteriorMean π cov (obsVar p))
            have h1 : Integrable f1 (jointLaw π cov) := hq1
            have h2 : Integrable f2 (jointLaw π cov) := hcr
            have h3 : Integrable f3 (jointLaw π cov) := hq2
            calc
              ∫ p : V d × V d,
                  (qform H p.1 - 2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p)) +
                    qform H (posteriorMean π cov (obsVar p))) ∂(jointLaw π cov)
                  = ∫ p : V d × V d, (f1 - f2) p + f3 p ∂(jointLaw π cov) := by
                      apply MeasureTheory.integral_congr_ae
                      filter_upwards with p
                      rfl
              _ = (∫ p : V d × V d, (f1 - f2) p ∂(jointLaw π cov)) +
                    ∫ p : V d × V d, f3 p ∂(jointLaw π cov) := by
                      simpa only [Pi.add_apply] using
                        MeasureTheory.integral_add (h1.sub h2) h3
              _ = ((∫ p : V d × V d, f1 p ∂(jointLaw π cov)) -
                    ∫ p : V d × V d, f2 p ∂(jointLaw π cov)) +
                    ∫ p : V d × V d, f3 p ∂(jointLaw π cov) := by
                      have hsub : (∫ p : V d × V d, (f1 - f2) p ∂(jointLaw π cov)) =
                          (∫ p : V d × V d, f1 p ∂(jointLaw π cov)) -
                            ∫ p : V d × V d, f2 p ∂(jointLaw π cov) := by
                        simpa only [Pi.sub_apply] using
                          MeasureTheory.integral_sub h1 h2
                      rw [hsub]
              _ = (∫ p : V d × V d, qform H p.1 ∂(jointLaw π cov)) -
                    ∫ p : V d × V d,
                      2 * dot p.1 (H *ᵥ posteriorMean π cov (obsVar p))
                        ∂(jointLaw π cov) +
                    ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
                      ∂(jointLaw π cov) := by
                      rfl
    _ = (∫ p : V d × V d, qform H p.1 ∂(jointLaw π cov)) -
          2 * ∫ p : V d × V d,
            dot p.1 (H *ᵥ posteriorMean π cov (obsVar p)) ∂(jointLaw π cov) +
          ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) := by
            rw [MeasureTheory.integral_const_mul]
    _ = (∫ p : V d × V d, qform H p.1 ∂(jointLaw π cov)) -
          2 * ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) +
          ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) := by
            rw [integral_dot_fst_mulVec_posterior_eq H cov π hM hπM]
    _ = (∫ p : V d × V d, qform H p.1 ∂(jointLaw π cov)) -
          ∫ p : V d × V d, qform H (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) := by ring
    _ = ∫ p : V d × V d,
        (qform (hessianMatrix f μ) p.1 -
          qform (hessianMatrix f μ) (posteriorMean π cov (obsVar p)))
            ∂(jointLaw π cov) := by
          rw [MeasureTheory.integral_sub hq1 hq2]

/-! ## Fixed-prior quadratic limit (3.8) -/

noncomputable def priorQuadratic {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (cov : Matrix (Fin d) (Fin d) ℝ)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) : ℝ := by
  letI := hπ
  exact ∫ p : V d × V d, qform H (p.1 - posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)

noncomputable def priorQuadraticValues {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (cov : Matrix (Fin d) (Fin d) ℝ) (M : ℝ) : Set ℝ :=
  {x : ℝ | ∃ (π : Measure (V d)) (hπ : IsProbabilityMeasure π),
    π (B2 d M) = 1 ∧ x = priorQuadratic H cov π hπ}

noncomputable def bayesQuadratic {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (cov : Matrix (Fin d) (Fin d) ℝ) (M : ℝ) : ℝ :=
  sSup (priorQuadraticValues H cov M)

lemma scaledLocalRemainder_eq_taylorError_add_half_qform {d : ℕ} (Ω : Set (V d))
    (μ w₀ : V d) (n : ℕ) (t : V d) :
    scaledLocalRemainder Ω μ w₀ n t =
      (1 / 2 : ℝ) * qform (hessianMatrix (support Ω) μ) t +
        taylorError (support Ω) μ w₀ n t := by
  unfold scaledLocalRemainder localRemainder taylorError
  ring

lemma integrable_qform_sub_general {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d =>
      qform H (p.1 - posteriorMean π cov (obsVar p))) (jointLaw π cov) := by
  have hfun : (fun p : V d × V d =>
      qform H (p.1 - posteriorMean π cov (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j *
        ((p.1 i - posteriorMean π cov (obsVar p) i) *
          (p.1 j - posteriorMean π cov (obsVar p) j)) := by
    funext p
    exact qform_expand H (p.1 - posteriorMean π cov (obsVar p))
  rw [hfun]
  apply integrable_finset_sum Finset.univ
  intro i _
  apply integrable_finset_sum Finset.univ
  intro j _
  have h1 : Integrable (fun p : V d × V d =>
      H i j * (p.1 i * p.1 j)) (jointLaw π cov) :=
    (integrable_fst_coord_mul cov π hM hπM i j).const_mul (H i j)
  have h2 : Integrable (fun p : V d × V d =>
      H i j * (p.1 i * posteriorMean π cov (obsVar p) j)) (jointLaw π cov) :=
    (integrable_fst_coord_mul_posterior cov π hM hπM i j).const_mul (H i j)
  have h3 : Integrable (fun p : V d × V d =>
      H i j * (p.1 j * posteriorMean π cov (obsVar p) i)) (jointLaw π cov) :=
    (integrable_fst_coord_mul_posterior cov π hM hπM j i).const_mul (H i j)
  have h4 : Integrable (fun p : V d × V d =>
      H i j * (posteriorMean π cov (obsVar p) i *
        posteriorMean π cov (obsVar p) j)) (jointLaw π cov) :=
    (integrable_posterior_coord_mul cov π hM hπM i j).const_mul (H i j)
  refine ((h1.sub h2).sub h3 |>.add h4).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

lemma abs_priorQuadratic_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1) :
    |priorQuadratic H cov π hπ| ≤
      (∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2 := by
  classical
  letI := hπ
  let ν := jointLaw π cov
  let z : V d × V d → V d := fun p => p.1 - posteriorMean π cov (obsVar p)
  have hzmem : ∀ᵐ p ∂ν, z p ∈ B2 d (2 * M) := by
    filter_upwards [ae_mem_B2_fst π cov hπM,
      posteriorMean_mem_B2_ae hM π cov hπM] with p hp hq
    have hp' : eNorm p.1 ≤ M := hp
    have hq' : eNorm (posteriorMean π cov (obsVar p)) ≤ M := hq
    show eNorm (z p) ≤ 2 * M
    calc
      eNorm (z p) = ‖toE (z p)‖ := rfl
      _ = ‖toE p.1 - toE (posteriorMean π cov (obsVar p))‖ := by
            simp only [z, map_sub]
      _ ≤ ‖toE p.1‖ + ‖toE (posteriorMean π cov (obsVar p))‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hp' hq'
      _ = 2 * M := by ring
  have hint : Integrable (fun p : V d × V d => qform H (z p)) ν :=
    integrable_qform_sub_general H cov π hM hπM
  have hbound : ∀ᵐ p ∂ν, ‖qform H (z p)‖ ≤
      (∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2 := by
    filter_upwards [hzmem] with p hp
    rw [Real.norm_eq_abs]
    exact abs_qform_le H hp
  have hnorm : ‖priorQuadratic H cov π hπ‖ =
      ‖∫ p : V d × V d, qform H (z p) ∂ν‖ := rfl
  rw [Real.norm_eq_abs] at hnorm
  rw [hnorm]
  calc
    ‖∫ p : V d × V d, qform H (z p) ∂ν‖
        ≤ ∫ p : V d × V d, ‖qform H (z p)‖ ∂ν :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _p : V d × V d, ((∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2) ∂ν := by
          apply integral_mono_ae hint.norm (integrable_const _)
          filter_upwards [hbound] with p hp
          exact hp
    _ = (∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2 := by simp

lemma priorQuadraticValues_bddAbove {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    BddAbove (priorQuadraticValues H cov M) := by
  refine ⟨(∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2, ?_⟩
  rintro x ⟨π, hπ, hπM, rfl⟩
  exact (le_abs_self _).trans (abs_priorQuadratic_le H cov hM π hπ hπM)

lemma priorQuadraticValues_nonempty {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (priorQuadraticValues H cov M).Nonempty := by
  refine ⟨priorQuadratic H cov (Measure.dirac (0 : V d)) inferInstance,
    Measure.dirac (0 : V d), inferInstance, ?_, rfl⟩
  rw [Measure.dirac_apply]
  simp [zero_mem_B2 hM]

lemma integrable_taylorError_left {d n : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (w₀ : V d) :
    Integrable (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n p.1) (jointLaw π cov) := by
  have hEq : (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n p.1) =
      fun p => scaledLocalRemainder Ω μ w₀ n p.1 -
        (1 / 2 : ℝ) * qform (hessianMatrix (support Ω) μ) p.1 := by
    funext p
    rw [scaledLocalRemainder_eq_taylorError_add_half_qform]
    ring
  rw [hEq]
  exact (integrable_scaledLocalRemainder_left Ω μ w₀ cov hM π hπM hΩ hne).sub
    ((integrable_qform_fst (hessianMatrix (support Ω) μ) cov π hM hπM).const_mul (1 / 2))

lemma integrable_taylorError_posterior {d n : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (w₀ : V d) :
    Integrable (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n (posteriorMean π cov (obsVar p)))
        (jointLaw π cov) := by
  have hEq : (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n (posteriorMean π cov (obsVar p))) =
      fun p => scaledLocalRemainder Ω μ w₀ n
        (posteriorMean π cov (obsVar p)) -
        (1 / 2 : ℝ) *
          qform (hessianMatrix (support Ω) μ) (posteriorMean π cov (obsVar p)) := by
    funext p
    rw [scaledLocalRemainder_eq_taylorError_add_half_qform]
    ring
  rw [hEq]
  exact (integrable_scaledLocalRemainder_posterior Ω μ w₀ cov hM π hπM hΩ hne).sub
    ((integrable_qform_posterior (hessianMatrix (support Ω) μ) cov π hM hπM).const_mul (1 / 2))

lemma priorExpectedRemainder_eq_half_priorQ_add_taylorError {d n : ℕ}
    (Ω : Set (V d)) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) (hπ : IsProbabilityMeasure π)
    (hπM : π (B2 d M) = 1) (w₀ : V d) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorExpectedRemainder Ω μ w₀ cov n π hπ =
      (1 / 2 : ℝ) * (∫ p : V d × V d,
        qform (hessianMatrix (support Ω) μ) p.1 ∂(jointLaw π cov)) +
        ∫ p : V d × V d,
          taylorError (support Ω) μ w₀ n p.1 ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let ν := jointLaw π cov
  let H := hessianMatrix (support Ω) μ
  have hq : Integrable (fun p : V d × V d => qform H p.1) ν :=
    integrable_qform_fst H cov π hM hπM
  have ht : Integrable (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n p.1) ν :=
    integrable_taylorError_left hΩ hne cov hM π hπM w₀
  have hEqfun : (fun p : V d × V d => scaledLocalRemainder Ω μ w₀ n p.1) =
      fun p => (1 / 2 : ℝ) * qform H p.1 +
        taylorError (support Ω) μ w₀ n p.1 := by
    funext p
    exact scaledLocalRemainder_eq_taylorError_add_half_qform Ω μ w₀ n p.1
  dsimp [priorExpectedRemainder]
  rw [hEqfun]
  have hadd : (∫ p : V d × V d, ((1 / 2 : ℝ) * qform H p.1 +
      taylorError (support Ω) μ w₀ n p.1) ∂ν) =
      (∫ p : V d × V d, (1 / 2 : ℝ) * qform H p.1 ∂ν) +
        ∫ p : V d × V d, taylorError (support Ω) μ w₀ n p.1 ∂ν := by
    simpa only [Pi.add_apply] using
      MeasureTheory.integral_add (hq.const_mul (1 / 2)) ht
  rw [hadd, MeasureTheory.integral_const_mul]

lemma priorExpectedPosteriorRemainder_eq_half_priorQ_add_taylorError {d n : ℕ}
    (Ω : Set (V d)) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) (hπ : IsProbabilityMeasure π)
    (hπM : π (B2 d M) = 1) (w₀ : V d) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    priorExpectedPosteriorRemainder Ω μ w₀ cov n π hπ =
      (1 / 2 : ℝ) * (∫ p : V d × V d,
        qform (hessianMatrix (support Ω) μ)
          (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)) +
        ∫ p : V d × V d,
          taylorError (support Ω) μ w₀ n
            (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let ν := jointLaw π cov
  let H := hessianMatrix (support Ω) μ
  have hq : Integrable (fun p : V d × V d =>
      qform H (posteriorMean π cov (obsVar p))) ν :=
    integrable_qform_posterior H cov π hM hπM
  have ht : Integrable (fun p : V d × V d =>
      taylorError (support Ω) μ w₀ n (posteriorMean π cov (obsVar p))) ν :=
    integrable_taylorError_posterior hΩ hne cov hM π hπM w₀
  have hEqfun : (fun p : V d × V d =>
      scaledLocalRemainder Ω μ w₀ n (posteriorMean π cov (obsVar p))) =
      fun p => (1 / 2 : ℝ) * qform H (posteriorMean π cov (obsVar p)) +
        taylorError (support Ω) μ w₀ n (posteriorMean π cov (obsVar p)) := by
    funext p
    exact scaledLocalRemainder_eq_taylorError_add_half_qform Ω μ w₀ n
      (posteriorMean π cov (obsVar p))
  dsimp [priorExpectedPosteriorRemainder]
  rw [hEqfun]
  have hadd : (∫ p : V d × V d, ((1 / 2 : ℝ) *
        qform H (posteriorMean π cov (obsVar p)) +
      taylorError (support Ω) μ w₀ n (posteriorMean π cov (obsVar p))) ∂ν) =
      (∫ p : V d × V d,
        (1 / 2 : ℝ) * qform H (posteriorMean π cov (obsVar p)) ∂ν) +
        ∫ p : V d × V d,
          taylorError (support Ω) μ w₀ n
            (posteriorMean π cov (obsVar p)) ∂ν := by
    simpa only [Pi.add_apply] using
      MeasureTheory.integral_add (hq.const_mul (1 / 2)) ht
  rw [hadd, MeasureTheory.integral_const_mul]

lemma priorQuadratic_eq_integral_sub {d : ℕ} {f : V d → ℝ} {μ : V d}
    (hf : ContDiffAt ℝ 2 f μ)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1) :
    priorQuadratic (hessianMatrix f μ) cov π hπ =
      (∫ p : V d × V d, qform (hessianMatrix f μ) p.1 ∂(jointLaw π cov)) -
        ∫ p : V d × V d,
          qform (hessianMatrix f μ) (posteriorMean π cov (obsVar p))
            ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let H := hessianMatrix f μ
  dsimp [priorQuadratic]
  rw [integral_qform_sub_eq hf cov π hM hπM]
  exact MeasureTheory.integral_sub (integrable_qform_fst H cov π hM hπM)
    (integrable_qform_posterior H cov π hM hπM)

lemma priorBayesRisk_sub_half_priorQuadratic_eq_taylorError {d n : ℕ}
    {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hf : ContDiffAt ℝ 2 (support Ω) μ)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) (hπ : IsProbabilityMeasure π) (hπM : π (B2 d M) = 1) :
    priorBayesRisk Ω μ cov n π hπ -
      (1 / 2 : ℝ) * priorQuadratic (hessianMatrix (support Ω) μ) cov π hπ =
    (∫ p : V d × V d,
        taylorError (support Ω) μ (grad (support Ω) μ) n p.1
          ∂(jointLaw π cov)) -
      ∫ p : V d × V d,
        taylorError (support Ω) μ (grad (support Ω) μ) n
          (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov) := by
  classical
  letI := hπ
  let w₀ := grad (support Ω) μ
  let H := hessianMatrix (support Ω) μ
  let ν := jointLaw π cov
  have hgap := priorBayesRisk_eq_remainder_gap (n := n) Ω μ w₀ cov hM π hπ hπM hΩ hne
  have hRT := priorExpectedRemainder_eq_half_priorQ_add_taylorError (n := n)
    Ω μ cov hM π hπ hπM w₀ hΩ hne
  have hRM := priorExpectedPosteriorRemainder_eq_half_priorQ_add_taylorError (n := n)
    Ω μ cov hM π hπ hπM w₀ hΩ hne
  have hQ := priorQuadratic_eq_integral_sub hf cov hM π hπ hπM
  rw [hgap, hRT, hRM, hQ]
  ring

lemma abs_integral_taylorError_fst_le {d n : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M ε : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (w₀ : V d)
    (hbound : ∀ t ∈ B2 d M,
      |taylorError (support Ω) μ w₀ n t| ≤ ε) :
    |∫ p : V d × V d,
        taylorError (support Ω) μ w₀ n p.1 ∂(jointLaw π cov)| ≤ ε := by
  have hint := integrable_taylorError_left (n := n) (μ := μ) hΩ hne cov hM π hπM w₀
  have h1 : ‖∫ p : V d × V d,
      taylorError (support Ω) μ w₀ n p.1 ∂(jointLaw π cov)‖ ≤
      ∫ p : V d × V d,
        ‖taylorError (support Ω) μ w₀ n p.1‖ ∂(jointLaw π cov) :=
    norm_integral_le_integral_norm _
  have h2 : (∫ p : V d × V d,
      ‖taylorError (support Ω) μ w₀ n p.1‖ ∂(jointLaw π cov)) ≤
      ∫ _p : V d × V d, ε ∂(jointLaw π cov) := by
    apply integral_mono_ae hint.norm (integrable_const ε)
    filter_upwards [ae_mem_B2_fst π cov hπM] with p hp
    simpa only [Real.norm_eq_abs] using hbound p.1 hp
  have h3 : (∫ _p : V d × V d, ε ∂(jointLaw π cov)) = ε := by simp
  calc
    |∫ p : V d × V d,
        taylorError (support Ω) μ w₀ n p.1 ∂(jointLaw π cov)|
        = ‖∫ p : V d × V d,
            taylorError (support Ω) μ w₀ n p.1 ∂(jointLaw π cov)‖ := by
              rw [Real.norm_eq_abs]
    _ ≤ ε := by
      rw [← h3]
      exact h1.trans h2

lemma abs_integral_taylorError_posterior_le {d n : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M ε : ℝ} (hM : 0 ≤ M)
    (π : Measure (V d)) [IsProbabilityMeasure π] (hπM : π (B2 d M) = 1)
    (w₀ : V d)
    (hbound : ∀ t ∈ B2 d M,
      |taylorError (support Ω) μ w₀ n t| ≤ ε) :
    |∫ p : V d × V d,
        taylorError (support Ω) μ w₀ n
          (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)| ≤ ε := by
  have hint := integrable_taylorError_posterior (n := n) (μ := μ) hΩ hne cov hM π hπM w₀
  have h1 : ‖∫ p : V d × V d,
      taylorError (support Ω) μ w₀ n
        (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)‖ ≤
      ∫ p : V d × V d,
        ‖taylorError (support Ω) μ w₀ n
          (posteriorMean π cov (obsVar p))‖ ∂(jointLaw π cov) :=
    norm_integral_le_integral_norm _
  have h2 : (∫ p : V d × V d,
      ‖taylorError (support Ω) μ w₀ n
        (posteriorMean π cov (obsVar p))‖ ∂(jointLaw π cov)) ≤
      ∫ _p : V d × V d, ε ∂(jointLaw π cov) := by
    apply integral_mono_ae hint.norm (integrable_const ε)
    filter_upwards [posteriorMean_mem_B2_ae hM π cov hπM] with p hp
    simpa only [Real.norm_eq_abs] using hbound _ hp
  have h3 : (∫ _p : V d × V d, ε ∂(jointLaw π cov)) = ε := by simp
  calc
    |∫ p : V d × V d,
        taylorError (support Ω) μ w₀ n
          (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)|
        = ‖∫ p : V d × V d,
            taylorError (support Ω) μ w₀ n
              (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)‖ := by
              rw [Real.norm_eq_abs]
    _ ≤ ε := by
      rw [← h3]
      exact h1.trans h2

lemma priorBayesRisk_eventually_close_half_priorQuadratic
    {d : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (π : Measure (V d)) (hπ : IsProbabilityMeasure π),
      π (B2 d M) = 1 →
        |priorBayesRisk Ω μ cov n π hπ -
          (1 / 2 : ℝ) * priorQuadratic (hessianMatrix (support Ω) μ) cov π hπ| < δ := by
  have hb : 0 < δ / 3 := by positivity
  obtain ⟨N, hN⟩ := taylorError_tendsto_uniform (support Ω) hM hsmooth (δ / 3) hb
  filter_upwards [Filter.eventually_ge_atTop N] with n hn π hπ hπM
  have hbound : ∀ t ∈ B2 d M,
      |taylorError (support Ω) μ (grad (support Ω) μ) n t| ≤ δ / 3 := by
    intro t ht
    exact le_of_lt (hN n hn t ht)
  have hIntT := abs_integral_taylorError_fst_le (n := n) (μ := μ) hΩ hne cov hM π hπM
    (grad (support Ω) μ) hbound
  have hIntM := abs_integral_taylorError_posterior_le (n := n) (μ := μ) hΩ hne cov hM π hπM
    (grad (support Ω) μ) hbound
  have hid := priorBayesRisk_sub_half_priorQuadratic_eq_taylorError (n := n)
    hΩ hne hsmooth.self_of_nhds cov hM π hπ hπM
  calc
    |priorBayesRisk Ω μ cov n π hπ -
        (1 / 2 : ℝ) * priorQuadratic (hessianMatrix (support Ω) μ) cov π hπ|
        = |(∫ p : V d × V d,
              taylorError (support Ω) μ (grad (support Ω) μ) n p.1
                ∂(jointLaw π cov)) -
            ∫ p : V d × V d,
              taylorError (support Ω) μ (grad (support Ω) μ) n
                (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)| := by
              rw [hid]
    _ ≤ |∫ p : V d × V d,
              taylorError (support Ω) μ (grad (support Ω) μ) n p.1
                ∂(jointLaw π cov)| +
          |∫ p : V d × V d,
              taylorError (support Ω) μ (grad (support Ω) μ) n
                (posteriorMean π cov (obsVar p)) ∂(jointLaw π cov)| :=
          abs_sub _ _
    _ ≤ δ / 3 + δ / 3 := add_le_add hIntT hIntM
    _ < δ := by linarith

lemma tendsto_sSup_priorBayesValues_half_bayesQuadratic
    {d : ℕ} {Ω : Set (V d)} {μ : V d}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z)
    (cov : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ => sSup (priorBayesValues Ω μ cov n M)) atTop
      (𝓝 ((1 / 2 : ℝ) *
        bayesQuadratic (hessianMatrix (support Ω) μ) cov M)) := by
  classical
  let H := hessianMatrix (support Ω) μ
  let B := priorQuadraticValues H cov M
  let K : ℝ := (∑ i : Fin d, ∑ j : Fin d, |H i j|) * (2 * M) ^ 2
  have hBbdd : BddAbove B := priorQuadraticValues_bddAbove H cov hM
  have hBne : B.Nonempty := priorQuadraticValues_nonempty H cov hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (priorBayesRisk_eventually_close_half_priorQuadratic hΩ hne hsmooth cov hM hδpos)
  refine ⟨N, ?_⟩
  intro n hn
  let A := priorBayesValues Ω μ cov n M
  have hAne : A.Nonempty := by
    refine ⟨priorBayesRisk Ω μ cov n (Measure.dirac (0 : V d)) inferInstance,
      Measure.dirac (0 : V d), inferInstance, ?_, rfl⟩
    rw [Measure.dirac_apply]
    simp [zero_mem_B2 hM]
  have hclose : ∀ (π : Measure (V d)) (hπ : IsProbabilityMeasure π),
      π (B2 d M) = 1 →
        |priorBayesRisk Ω μ cov n π hπ -
          (1 / 2 : ℝ) * priorQuadratic H cov π hπ| < δ :=
    fun π hπ hπM => hN n hn π hπ hπM
  have hAbdd : BddAbove A := by
    refine ⟨(1 / 2 : ℝ) * K + δ, ?_⟩
    rintro x ⟨π, hπ, hπM, rfl⟩
    have hq := abs_priorQuadratic_le H cov hM π hπ hπM
    have hcl := hclose π hπ hπM
    have hq2 : |priorQuadratic H cov π hπ| ≤ K := hq
    have hqle : priorQuadratic H cov π hπ ≤ K := (le_abs_self _).trans hq2
    have hdiff : priorBayesRisk Ω μ cov n π hπ -
        (1 / 2 : ℝ) * priorQuadratic H cov π hπ ≤ δ :=
      le_of_lt (lt_of_le_of_lt (le_abs_self _) hcl)
    linarith
  have hUpper : sSup A ≤ (1 / 2 : ℝ) * sSup B + δ := by
    apply csSup_le hAne
    rintro x ⟨π, hπ, hπM, rfl⟩
    have hcl := hclose π hπ hπM
    have hqle : priorQuadratic H cov π hπ ≤ sSup B :=
      le_csSup hBbdd ⟨π, hπ, hπM, rfl⟩
    have hdiff : priorBayesRisk Ω μ cov n π hπ -
        (1 / 2 : ℝ) * priorQuadratic H cov π hπ ≤ δ :=
      le_of_lt (lt_of_le_of_lt (le_abs_self _) hcl)
    linarith
  have hLower : (1 / 2 : ℝ) * sSup B - δ ≤ sSup A := by
    have hBle : sSup B ≤ 2 * sSup A + 2 * δ := by
      apply csSup_le hBne
      rintro b ⟨π, hπ, hπM, rfl⟩
      have hcl := hclose π hπ hπM
      have hmemA : priorBayesRisk Ω μ cov n π hπ ∈ A := ⟨π, hπ, hπM, rfl⟩
      have hleA : priorBayesRisk Ω μ cov n π hπ ≤ sSup A :=
        le_csSup hAbdd hmemA
      have hdiff : (1 / 2 : ℝ) * priorQuadratic H cov π hπ -
          priorBayesRisk Ω μ cov n π hπ ≤ δ := by
        have h := neg_abs_le (priorBayesRisk Ω μ cov n π hπ -
          (1 / 2 : ℝ) * priorQuadratic H cov π hπ)
        linarith
      linarith
    linarith
  have hdist : dist (sSup A) ((1 / 2 : ℝ) * sSup B) < ε := by
    rw [Real.dist_eq]
    have h1 : sSup A - (1 / 2 : ℝ) * sSup B ≤ δ := by linarith
    have h2 : -δ ≤ sSup A - (1 / 2 : ℝ) * sSup B := by linarith
    have h3 : |sSup A - (1 / 2 : ℝ) * sSup B| ≤ δ := abs_le.mpr ⟨h2, h1⟩
    have h4 : δ < ε := by dsimp [δ]; linarith
    exact lt_of_le_of_lt h3 h4
  exact hdist

/-! ### Statement (3.8) -/

theorem tendsto_sampleMinimax_eq_bayesQuadratic
    {d : ℕ} {Ω : Set (V d)} {μ : V d} {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n : ℕ => sampleMinimax Ω (support Ω) μ cov n M) atTop
      (𝓝 ((1 / 2 : ℝ) *
        bayesQuadratic (hessianMatrix (support Ω) μ) cov M)) := by
  have hbase := tendsto_sSup_priorBayesValues_half_bayesQuadratic
    hΩ hne hsmooth cov (le_of_lt hM)
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := hn
  exact (sampleMinimax_eq_supPriorBayes hnpos hlo hle hΩ hconv hne μ hcov hM).symm

/-! ## Gaussian prior moments for the lower bound (3.9) -/

noncomputable def scaleCLM {d : ℕ} (τ : ℝ) : V d →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : V d => τ • x
      map_add' := by intro x y; simp [smul_add]
      map_smul' := by intro c x; simp [smul_smul, mul_comm] }

@[simp] lemma scaleCLM_apply {d : ℕ} (τ : ℝ) (x : V d) :
    scaleCLM τ x = τ • x := rfl

lemma continuous_eNorm {d : ℕ} : Continuous (eNorm (d := d)) :=
  continuous_norm.comp toE.continuous

noncomputable def gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) : Measure (V d) :=
  (noiseLaw cov).map (scaleCLM τ)

instance isProb_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    IsProbabilityMeasure (gaussianPrior cov τ) := by
  unfold gaussianPrior
  exact MeasureTheory.Measure.isProbabilityMeasure_map (by fun_prop)

instance gaussianPrior_gaussian {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    IsGaussian (gaussianPrior cov τ) := by
  unfold gaussianPrior
  have h := isGaussian_map_affine (μ := noiseLaw cov)
    (M := scaleCLM τ) (c := (0 : V d))
  simpa using h

lemma integral_eval_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i : Fin d) :
    ∫ x : V d, x i ∂(gaussianPrior cov τ) = 0 := by
  unfold gaussianPrior
  rw [MeasureTheory.integral_map (φ := scaleCLM τ) (f := fun x : V d => x i)
    (by fun_prop) (continuous_apply i).aestronglyMeasurable]
  simp only [scaleCLM_apply, Pi.smul_apply, smul_eq_mul]
  rw [MeasureTheory.integral_const_mul, integral_eval_noise, mul_zero]

lemma memLp_eval_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i : Fin d) :
    MemLp (fun x : V d => x i) 2 (gaussianPrior cov τ) := by
  unfold gaussianPrior
  rw [MeasureTheory.memLp_map_measure_iff
    (g := fun x : V d => x i) (f := scaleCLM τ)
    ((continuous_apply i).aestronglyMeasurable) (by fun_prop)]
  have hfun : (fun x : V d => x i) ∘ scaleCLM τ = fun z => τ * z i := by
    funext z
    simp
  rw [hfun]
  exact (memLp_eval_noise cov i).const_mul τ

lemma integral_coord_mul_coord_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (i j : Fin d) :
    ∫ x : V d, x i * x j ∂(gaussianPrior cov τ) = τ ^ 2 * cov i j := by
  unfold gaussianPrior
  rw [MeasureTheory.integral_map (φ := scaleCLM τ)
    (f := fun x : V d => x i * x j)
    (by fun_prop) (((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable)]
  have hfun : (fun x : V d => (fun y : V d => y i * y j) (scaleCLM τ x)) =
      fun x => τ ^ 2 * (x i * x j) := by
    funext x
    simp only [scaleCLM_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, MeasureTheory.integral_const_mul, noise_moment_eval cov hcovH hnn i j]

lemma qform_one_eq_eNorm_sq {d : ℕ} (z : V d) :
    qform (1 : Matrix (Fin d) (Fin d) ℝ) z = eNorm z ^ 2 := by
  rw [eNorm_sq]
  simp [qform, dot, Matrix.mulVec, dotProduct, Matrix.one_apply]

lemma integral_eNorm_sq_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) :
    ∫ x : V d, eNorm x ^ 2 ∂(gaussianPrior cov τ) = τ ^ 2 * Matrix.trace cov := by
  unfold gaussianPrior
  rw [MeasureTheory.integral_map (φ := scaleCLM τ)
    (f := fun x : V d => eNorm x ^ 2)
    (by fun_prop) ((continuous_eNorm.pow 2).aestronglyMeasurable)]
  have hfun : (fun x : V d => eNorm (scaleCLM τ x) ^ 2) =
      fun x => τ ^ 2 * eNorm x ^ 2 := by
    funext x
    have he : eNorm (scaleCLM τ x) = |τ| * eNorm x := by
      unfold eNorm
      rw [scaleCLM_apply, map_smul, norm_smul, Real.norm_eq_abs]
    rw [he, mul_pow, sq_abs]
  rw [hfun, MeasureTheory.integral_const_mul]
  have hHerm : (1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    by_cases h : i = j <;> simp [Matrix.transpose_apply, Matrix.one_apply, h, eq_comm]
  have hq := integral_qform_noise cov (1 : Matrix (Fin d) (Fin d) ℝ) hcovH hnn hHerm
  have heq : (∫ x : V d, eNorm x ^ 2 ∂(noiseLaw cov)) = (cov * 1).trace := by
    have hf : (fun x : V d => eNorm x ^ 2) =
        fun x => qform (1 : Matrix (Fin d) (Fin d) ℝ) x := by
      funext x
      rw [qform_one_eq_eNorm_sq]
    rw [hf, hq]
  rw [heq]
  simp

lemma integrable_eval_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i : Fin d) :
    Integrable (fun x : V d => x i) (gaussianPrior cov τ) :=
  (memLp_eval_gaussianPrior cov τ i).integrable (by norm_num)

lemma integrable_eNorm_sq_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    Integrable (fun x : V d => eNorm x ^ 2) (gaussianPrior cov τ) := by
  have hfun : (fun x : V d => eNorm x ^ 2) = fun x => ∑ i : Fin d, (x i) ^ 2 := by
    funext x
    rw [eNorm_sq, dot]
    simp [pow_two]
  rw [hfun]
  exact integrable_finset_sum Finset.univ fun i _ =>
    MeasureTheory.MemLp.integrable_sq (memLp_eval_gaussianPrior cov τ i)

lemma integral_fst_eval_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (i : Fin d) :
    ∫ p : V d × V d, p.1 i ∂(jointLaw π cov) = ∫ t : V d, t i ∂π := by
  unfold jointLaw
  simpa using (MeasureTheory.integral_fun_fst
    (μ := π) (ν := noiseLaw cov) (f := fun t : V d => t i))

lemma integral_snd_eval_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (i : Fin d) :
    ∫ p : V d × V d, p.2 i ∂(jointLaw π cov) = ∫ z : V d, z i ∂(noiseLaw cov) := by
  unfold jointLaw
  simpa using (MeasureTheory.integral_fun_snd
    (μ := π) (ν := noiseLaw cov) (f := fun z : V d => z i))

lemma integral_fst_mul_fst_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (i j : Fin d) :
    ∫ p : V d × V d, p.1 i * p.1 j
        ∂(jointLaw (gaussianPrior cov τ) cov) = τ ^ 2 * cov i j := by
  have hfun : (fun p : V d × V d => p.1 i * p.1 j) =
      fun p => (fun t : V d => t i * t j) p.1 := rfl
  rw [hfun]
  unfold jointLaw
  have h := MeasureTheory.integral_fun_fst (μ := gaussianPrior cov τ)
    (ν := noiseLaw cov) (f := fun t : V d => t i * t j)
  simpa [integral_coord_mul_coord_gaussianPrior cov τ hcovH hnn i j] using h

lemma integral_snd_mul_snd_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (i j : Fin d) :
    ∫ p : V d × V d, p.2 i * p.2 j
        ∂(jointLaw (gaussianPrior cov τ) cov) = cov i j := by
  have hfun : (fun p : V d × V d => p.2 i * p.2 j) =
      fun p => (fun z : V d => z i * z j) p.2 := rfl
  rw [hfun]
  unfold jointLaw
  have h := MeasureTheory.integral_fun_snd (μ := gaussianPrior cov τ)
    (ν := noiseLaw cov) (f := fun z : V d => z i * z j)
  simpa [noise_moment_eval cov hcovH hnn i j] using h

lemma integral_fst_mul_snd_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (i j : Fin d) :
    ∫ p : V d × V d, p.1 i * p.2 j ∂(jointLaw π cov) = 0 := by
  unfold jointLaw
  rw [MeasureTheory.integral_prod_mul (fun t : V d => t i) (fun z : V d => z j)]
  simp [integral_eval_noise]

lemma integral_snd_mul_fst_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (i j : Fin d) :
    ∫ p : V d × V d, p.2 i * p.1 j ∂(jointLaw π cov) = 0 := by
  have hcomm : (fun p : V d × V d => p.2 i * p.1 j) =
      fun p => p.1 j * p.2 i := by
    funext p; ring
  rw [hcomm]
  exact integral_fst_mul_snd_gaussianPrior_jointLaw cov π j i

lemma memLp_fst_eval_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i : Fin d) :
    MemLp (fun p : V d × V d => p.1 i) 2
      (jointLaw (gaussianPrior cov τ) cov) := by
  simpa [jointLaw] using
    (memLp_eval_gaussianPrior cov τ i).comp_fst (noiseLaw cov)

lemma memLp_snd_eval_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (i : Fin d) :
    MemLp (fun p : V d × V d => p.2 i) 2 (jointLaw π cov) := by
  simpa [jointLaw] using
    (memLp_eval_noise cov i).comp_snd π

noncomputable def residualCoordCLM {d : ℕ} (α : ℝ) (i : Fin d) :
    (V d × V d) →L[ℝ] ℝ :=
  (1 - α) • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (V d) (V d))) -
    α • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (V d) (V d)))

noncomputable def obsCoordCLM {d : ℕ} (i : Fin d) :
    (V d × V d) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (V d) (V d))) +
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (V d) (V d)))

@[simp] lemma residualCoordCLM_apply {d : ℕ} (α : ℝ) (i : Fin d) (p : V d × V d) :
    residualCoordCLM α i p = (1 - α) * p.1 i - α * p.2 i := by
  simp [residualCoordCLM, sub_mul, mul_comm]

@[simp] lemma obsCoordCLM_apply {d : ℕ} (i : Fin d) (p : V d × V d) :
    obsCoordCLM i p = p.1 i + p.2 i := by
  simp [obsCoordCLM]

lemma integral_residualCoordCLM_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ) (i : Fin d) :
    ∫ p : V d × V d, residualCoordCLM α i p
        ∂(jointLaw (gaussianPrior cov τ) cov) = 0 := by
  have hfun : (fun p : V d × V d => residualCoordCLM α i p) =
      fun p => (1 - α) * p.1 i - α * p.2 i := by
    funext p; simp
  rw [hfun]
  have h1 : Integrable (fun p : V d × V d => (1 - α) * p.1 i)
      (jointLaw (gaussianPrior cov τ) cov) :=
    (memLp_fst_eval_gaussianPrior_jointLaw cov τ i).integrable (by norm_num) |>.const_mul _
  have h2 : Integrable (fun p : V d × V d => α * p.2 i)
      (jointLaw (gaussianPrior cov τ) cov) :=
    (memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) i).integrable (by norm_num) |>.const_mul _
  rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_fst_eval_jointLaw, integral_snd_eval_jointLaw]
  simp [integral_eval_gaussianPrior, integral_eval_noise]

lemma integral_obsCoordCLM_gaussianPrior_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (i : Fin d) :
    ∫ p : V d × V d, obsCoordCLM i p
        ∂(jointLaw (gaussianPrior cov τ) cov) = 0 := by
  have hfun : (fun p : V d × V d => obsCoordCLM i p) =
      fun p => p.1 i + p.2 i := by
    funext p; simp
  rw [hfun]
  have h1 : Integrable (fun p : V d × V d => p.1 i)
      (jointLaw (gaussianPrior cov τ) cov) :=
    (memLp_fst_eval_gaussianPrior_jointLaw cov τ i).integrable (by norm_num)
  have h2 : Integrable (fun p : V d × V d => p.2 i)
      (jointLaw (gaussianPrior cov τ) cov) :=
    (memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) i).integrable (by norm_num)
  rw [MeasureTheory.integral_add h1 h2, integral_fst_eval_jointLaw, integral_snd_eval_jointLaw]
  simp [integral_eval_gaussianPrior, integral_eval_noise]

lemma integral_residualCoordCLM_mul_obsCoordCLM_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hα : α = τ ^ 2 / (1 + τ ^ 2))
    (i j : Fin d) :
    ∫ p : V d × V d, residualCoordCLM α i p * obsCoordCLM j p
        ∂(jointLaw (gaussianPrior cov τ) cov) = 0 := by
  let P := jointLaw (gaussianPrior cov τ) cov
  have hTi : MemLp (fun p : V d × V d => p.1 i) 2 P :=
    memLp_fst_eval_gaussianPrior_jointLaw cov τ i
  have hTj : MemLp (fun p : V d × V d => p.1 j) 2 P :=
    memLp_fst_eval_gaussianPrior_jointLaw cov τ j
  have hZi : MemLp (fun p : V d × V d => p.2 i) 2 P :=
    memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) i
  have hZj : MemLp (fun p : V d × V d => p.2 j) 2 P :=
    memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) j
  have hTT : Integrable (fun p : V d × V d => p.1 i * p.1 j) P :=
    hTi.integrable_mul hTj
  have hTZ : Integrable (fun p : V d × V d => p.1 i * p.2 j) P :=
    hTi.integrable_mul hZj
  have hZT : Integrable (fun p : V d × V d => p.2 i * p.1 j) P :=
    hZi.integrable_mul hTj
  have hZZ : Integrable (fun p : V d × V d => p.2 i * p.2 j) P :=
    hZi.integrable_mul hZj
  have hfun : (fun p : V d × V d => residualCoordCLM α i p * obsCoordCLM j p) =
      fun p => ((1 - α) * p.1 i - α * p.2 i) * (p.1 j + p.2 j) := by
    funext p; simp
  rw [hfun]
  have hsplit : (fun p : V d × V d =>
      ((1 - α) * p.1 i - α * p.2 i) * (p.1 j + p.2 j)) =
      fun p => ((1 - α) * (p.1 i * p.1 j) + (1 - α) * (p.1 i * p.2 j)) -
        (α * (p.2 i * p.1 j) + α * (p.2 i * p.2 j)) := by
    funext p; ring
  rw [hsplit]
  have hA : Integrable (fun p : V d × V d =>
      (1 - α) * (p.1 i * p.1 j) + (1 - α) * (p.1 i * p.2 j)) P :=
    (hTT.const_mul _).add (hTZ.const_mul _)
  have hB : Integrable (fun p : V d × V d =>
      α * (p.2 i * p.1 j) + α * (p.2 i * p.2 j)) P :=
    (hZT.const_mul _).add (hZZ.const_mul _)
  rw [MeasureTheory.integral_sub hA hB]
  rw [MeasureTheory.integral_add (hTT.const_mul _) (hTZ.const_mul _)]
  rw [MeasureTheory.integral_add (hZT.const_mul _) (hZZ.const_mul _)]
  simp only [MeasureTheory.integral_const_mul]
  rw [integral_fst_mul_fst_gaussianPrior_jointLaw cov τ hcovH hnn i j,
    integral_fst_mul_snd_gaussianPrior_jointLaw cov (gaussianPrior cov τ) i j,
    integral_snd_mul_fst_gaussianPrior_jointLaw cov (gaussianPrior cov τ) i j,
    integral_snd_mul_snd_gaussianPrior_jointLaw cov τ hcovH hnn i j]
  subst hα
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma covariance_residualCoord_obsCoord_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hα : α = τ ^ 2 / (1 + τ ^ 2))
    (i j : Fin d) :
    cov[fun p : V d × V d => residualCoordCLM α i p,
      fun p : V d × V d => obsCoordCLM j p;
      jointLaw (gaussianPrior cov τ) cov] = 0 := by
  let P := jointLaw (gaussianPrior cov τ) cov
  have hG : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  have hMi : MemLp (fun p : V d × V d => residualCoordCLM α i p) 2 P :=
    IsGaussian.memLp_dual P (residualCoordCLM α i) 2 (by simp)
  have hMj : MemLp (fun p : V d × V d => obsCoordCLM j p) 2 P :=
    IsGaussian.memLp_dual P (obsCoordCLM j) 2 (by simp)
  rw [ProbabilityTheory.covariance_eq_sub hMi hMj]
  change ∫ p : V d × V d, residualCoordCLM α i p * obsCoordCLM j p ∂P -
      (∫ p : V d × V d, residualCoordCLM α i p ∂P) *
        (∫ p : V d × V d, obsCoordCLM j p ∂P) = 0
  rw [integral_residualCoordCLM_gaussianPrior_jointLaw cov τ α i,
    integral_obsCoordCLM_gaussianPrior_jointLaw cov τ j,
    integral_residualCoordCLM_mul_obsCoordCLM_gaussianPrior cov τ α hcovH hnn hα i j]
  ring

lemma covariance_linear_residual_obs_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hα : α = τ ^ 2 / (1 + τ ^ 2))
    (L1 L2 : V d →L[ℝ] ℝ) :
    cov[fun p : V d × V d => L1 (fun i => residualCoordCLM α i p),
      fun p : V d × V d => L2 (fun i => obsCoordCLM i p);
      jointLaw (gaussianPrior cov τ) cov] = 0 := by
  classical
  let P := jointLaw (gaussianPrior cov τ) cov
  have hG : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  let Rf : Fin d → (V d × V d) → ℝ := fun i p => residualCoordCLM α i p
  let Yf : Fin d → (V d × V d) → ℝ := fun j p => obsCoordCLM j p
  have hL1 : (fun p : V d × V d => L1 (fun i => residualCoordCLM α i p)) =
      fun p => ∑ i : Fin d, linearCoeff L1 i * Rf i p := by
    funext p
    simpa [Rf] using linear_apply_eq_sum L1 (fun i : Fin d => residualCoordCLM α i p)
  have hL2 : (fun p : V d × V d => L2 (fun j => obsCoordCLM j p)) =
      fun p => ∑ j : Fin d, linearCoeff L2 j * Yf j p := by
    funext p
    simpa [Yf] using linear_apply_eq_sum L2 (fun j : Fin d => obsCoordCLM j p)
  have hRmem : ∀ i : Fin d, MemLp (Rf i) 2 P := fun i =>
    IsGaussian.memLp_dual P (residualCoordCLM α i) 2 (by simp)
  have hYmem : ∀ j : Fin d, MemLp (Yf j) 2 P := fun j =>
    IsGaussian.memLp_dual P (obsCoordCLM j) 2 (by simp)
  have hL2mem : MemLp (fun p : V d × V d =>
      ∑ j : Fin d, linearCoeff L2 j * Yf j p) 2 P := by
    exact MeasureTheory.memLp_finset_sum Finset.univ fun j _ =>
      (hYmem j).const_mul _
  rw [hL1, hL2]
  rw [ProbabilityTheory.covariance_fun_sum_left
    (fun i => (hRmem i).const_mul (linearCoeff L1 i)) hL2mem]
  apply Finset.sum_eq_zero
  intro i _
  rw [ProbabilityTheory.covariance_const_mul_left]
  have hRmem_i : MemLp (Rf i) 2 P := hRmem i
  rw [ProbabilityTheory.covariance_fun_sum_right
    (fun j => (hYmem j).const_mul (linearCoeff L2 j)) hRmem_i]
  have hinner : (∑ j : Fin d, cov[Rf i,
      fun p : V d × V d => linearCoeff L2 j * Yf j p; P]) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [ProbabilityTheory.covariance_const_mul_right]
    rw [covariance_residualCoord_obsCoord_gaussianPrior cov τ α hcovH hnn hα i j]
    ring
  rw [hinner]
  ring

noncomputable def gaussianResidualMap {d : ℕ} (α : ℝ) (p : V d × V d) : V d :=
  fun i => residualCoordCLM α i p

noncomputable def obsVarMap {d : ℕ} (p : V d × V d) : V d :=
  fun i => obsCoordCLM i p

noncomputable def gaussianResidualMapCLM {d : ℕ} (α : ℝ) :
    (V d × V d) →L[ℝ] V d :=
  ContinuousLinearMap.pi (fun i : Fin d => residualCoordCLM α i)

noncomputable def obsVarMapCLM {d : ℕ} :
    (V d × V d) →L[ℝ] V d :=
  ContinuousLinearMap.pi (fun i : Fin d => obsCoordCLM i)

@[simp] lemma gaussianResidualMapCLM_apply {d : ℕ} (α : ℝ) (p : V d × V d) :
    gaussianResidualMapCLM α p = gaussianResidualMap α p := by
  ext i
  simp [gaussianResidualMapCLM, gaussianResidualMap, ContinuousLinearMap.pi_apply]

@[simp] lemma obsVarMapCLM_apply {d : ℕ} (p : V d × V d) :
    obsVarMapCLM (d := d) p = obsVarMap p := by
  ext i
  simp [obsVarMapCLM, obsVarMap, ContinuousLinearMap.pi_apply]

noncomputable def gaussianResidualPairCLM {d : ℕ} (α : ℝ) :
    (V d × V d) →L[ℝ] (V d × V d) :=
  (gaussianResidualMapCLM α).prod (obsVarMapCLM (d := d))

@[simp] lemma gaussianResidualPairCLM_apply {d : ℕ} (α : ℝ) (p : V d × V d) :
    gaussianResidualPairCLM α p = (gaussianResidualMap α p, obsVarMap p) := by
  simp [gaussianResidualPairCLM, ContinuousLinearMap.prod_apply]

lemma obsVarMap_eq_obsVar {d : ℕ} (p : V d × V d) :
    obsVarMap p = obsVar p := by
  funext i
  simp [obsVarMap, obsVar]

lemma gaussianResidualMap_add_smul_obs {d : ℕ} (α : ℝ) (p : V d × V d) :
    gaussianResidualMap α p + α • obsVar p = p.1 := by
  funext i
  simp [gaussianResidualMap, obsVarMap, obsVar, residualCoordCLM_apply]
  ring

lemma indepFun_gaussianResidual_obs {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hα : α = τ ^ 2 / (1 + τ ^ 2)) :
    (fun p : V d × V d => gaussianResidualMap α p) ⟂ᵢ[
      jointLaw (gaussianPrior cov τ) cov]
      (fun p : V d × V d => obsVar p) := by
  classical
  let P := jointLaw (gaussianPrior cov τ) cov
  have hG : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  let pairL : (V d × V d) →L[ℝ] (V d × V d) := gaussianResidualPairCLM α
  have hpairG : IsGaussian (P.map (fun p : V d × V d =>
      (gaussianResidualMap α p, obsVar p))) := by
    have hfun : (fun p : V d × V d => (gaussianResidualMap α p, obsVar p)) =
        fun p => pairL p := by
      funext p
      simp [pairL, obsVarMap_eq_obsVar]
    rw [hfun]
    infer_instance
  refine indepFun_of_pair_gaussian_cross_zero
    (P := P)
    (X := fun p => gaussianResidualMap α p)
    (Y := fun p => obsVar p) ?_ ?_ hpairG ?_
  · rw [measurable_pi_iff]
    intro i
    exact (residualCoordCLM α i).continuous.measurable
  · exact measurable_obsVar
  · intro L1 L2
    let L1' : V d →L[ℝ] ℝ :=
      ∑ i : Fin d, linearCoeff L1 i • ContinuousLinearMap.proj i
    have hcompL1 : (⇑L1' : V d → ℝ) = fun x => L1 x := by
      funext x
      calc
        L1' x = ∑ i : Fin d, linearCoeff L1 i * x i := by
          simp [L1', ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
        _ = L1 x := (linear_apply_eq_sum L1 x).symm
    have h1 : (fun p : V d × V d => L1 (gaussianResidualMap α p)) =
        fun p => L1' (gaussianResidualMap α p) := by
      funext p
      exact (congrFun hcompL1 (gaussianResidualMap α p)).symm
    have h2 : (fun p : V d × V d => L2 (obsVar p)) =
        fun p => L2 (fun i => obsCoordCLM i p) := by
      funext p
      rw [← obsVarMap_eq_obsVar p]
      rfl
    rw [h1, h2]
    exact covariance_linear_residual_obs_gaussianPrior cov τ α hcovH hnn hα L1' L2

lemma posteriorMean_gaussianPrior_ae {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hτ : τ ≠ 0) :
    let α : ℝ := τ ^ 2 / (1 + τ ^ 2)
    ∀ᵐ p ∂(jointLaw (gaussianPrior cov τ) cov),
      posteriorMean (gaussianPrior cov τ) cov (obsVar p) = α • obsVar p := by
  classical
  intro α
  let P := jointLaw (gaussianPrior cov τ) cov
  haveI : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  have hm : obsSigma d ≤ (Prod.instMeasurableSpace : MeasurableSpace (V d × V d)) :=
    (measurable_obsVar (d := d)).comap_le
  have hind : (fun p : V d × V d => gaussianResidualMap α p) ⟂ᵢ[P]
      (fun p : V d × V d => obsVar p) :=
    indepFun_gaussianResidual_obs cov τ α hcovH hnn rfl
  have hindAlg : Indep (MeasurableSpace.comap (fun p : V d × V d => gaussianResidualMap α p)
      inferInstance) (obsSigma d) P := by
    rw [← ProbabilityTheory.IndepFun_iff_Indep]
    exact hind
  have hRmeas : Measurable (fun p : V d × V d => gaussianResidualMap α p) := by
    rw [measurable_pi_iff]
    intro i
    exact (residualCoordCLM α i).continuous.measurable
  have hRstrong : StronglyMeasurable[MeasurableSpace.comap
      (fun p : V d × V d => gaussianResidualMap α p) inferInstance]
      (fun p : V d × V d => gaussianResidualMap α p) :=
    (comap_measurable (m := (inferInstance : MeasurableSpace (V d)))
      (fun p : V d × V d => gaussianResidualMap α p)).stronglyMeasurable
  have hRint : Integrable (fun p : V d × V d => gaussianResidualMap α p) P := by
    have hcoord : ∀ i : Fin d, Integrable
        (fun p : V d × V d => (gaussianResidualMap α p) i) P := by
      intro i
      have hm' : MemLp (fun p : V d × V d => (gaussianResidualMap α p) i) 2 P := by
        simpa [gaussianResidualMap] using
          (IsGaussian.memLp_dual P (residualCoordCLM α i) 2 (by simp))
      exact hm'.integrable (by norm_num)
    have hRnorm_bound : ∀ᵐ p ∂P, True := Eventually.of_forall (fun _ => trivial)
    rw [integrable_pi_iff]
    exact hcoord
  have hRmean : (∫ p : V d × V d, gaussianResidualMap α p ∂P) = 0 := by
    ext i
    have hproj := ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hRint).symm
    change (∫ p : V d × V d, gaussianResidualMap α p ∂P) i =
      ∫ p : V d × V d, residualCoordCLM α i p ∂P at hproj
    rw [hproj, integral_residualCoordCLM_gaussianPrior_jointLaw cov τ α i]
    simp
  have hcondR : P[fun p : V d × V d => gaussianResidualMap α p | obsSigma d] =ᵐ[P]
      fun _ => (0 : V d) := by
    have h := MeasureTheory.condExp_indep_eq (μ := P) (f := fun p : V d × V d =>
        gaussianResidualMap α p) (m₁ := MeasurableSpace.comap
          (fun p : V d × V d => gaussianResidualMap α p) inferInstance) (m₂ := obsSigma d)
      hRmeas.comap_le hm hRstrong hindAlg
    filter_upwards [h] with p hp
    simpa [hRmean] using hp
  have hT_eq : (fun p : V d × V d => p.1) =
      (fun p => gaussianResidualMap α p) + α • (fun p => obsVar p) := by
    funext p
    exact (gaussianResidualMap_add_smul_obs α p).symm
  have hYint : Integrable (fun p : V d × V d => obsVar p) P := by
    have hcoord : ∀ i : Fin d, Integrable (fun p : V d × V d => obsVar p i) P := by
      intro i
      have hfun : (fun p : V d × V d => obsVar p i) =
          fun p => p.1 i + p.2 i := by
        funext p; simp [obsVar]
      rw [hfun]
      exact ((memLp_fst_eval_gaussianPrior_jointLaw cov τ i).integrable (by norm_num)).add
        ((memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) i).integrable (by norm_num))
    simpa [integrable_pi_iff] using hcoord
  have hYmeas : StronglyMeasurable[obsSigma d] (fun p : V d × V d => obsVar p) :=
    (comap_measurable (m := (inferInstance : MeasurableSpace (V d))) (obsVar (d := d))).stronglyMeasurable
  have hTint : Integrable (fun p : V d × V d => p.1) P := by
    have hcoord : ∀ i : Fin d, Integrable (fun p : V d × V d => p.1 i) P := fun i =>
      (memLp_fst_eval_gaussianPrior_jointLaw cov τ i).integrable (by norm_num)
    simpa [integrable_pi_iff] using hcoord
  have hcondT : P[fun p : V d × V d => p.1 | obsSigma d] =ᵐ[P]
      fun p => α • obsVar p := by
    have hadd := MeasureTheory.condExp_add (μ := P) (m := obsSigma d)
      hRint (hYint.smul α)
    have hsmul := MeasureTheory.condExp_smul (μ := P) (m := obsSigma d) α
      (fun p : V d × V d => obsVar p)
    have hYcond_eq := MeasureTheory.condExp_of_stronglyMeasurable (μ := P)
      (m := obsSigma d) hm hYmeas hYint
    have hYcond : P[fun p : V d × V d => obsVar p | obsSigma d] =ᵐ[P]
        fun p => obsVar p :=
      Filter.Eventually.of_forall fun p => congrFun hYcond_eq p
    calc
      P[fun p : V d × V d => p.1 | obsSigma d]
          = P[(fun p => gaussianResidualMap α p) + α • (fun p => obsVar p) | obsSigma d] := by
              rw [hT_eq]
      _ =ᵐ[P] P[fun p : V d × V d => gaussianResidualMap α p | obsSigma d] +
            P[α • (fun p : V d × V d => obsVar p) | obsSigma d] := hadd
      _ =ᵐ[P] fun p => (0 : V d) + α • obsVar p := by
            filter_upwards [hcondR, hsmul, hYcond] with p hR hS hY
            simp only [Pi.add_apply]
            simp only [Pi.smul_apply] at hS
            rw [hR, hS, hY]
      _ = fun p => α • obsVar p := by simp
  have hpost_eq_cond : ∀ᵐ p ∂P,
      posteriorMean (gaussianPrior cov τ) cov (obsVar p) =
        P[fun q : V d × V d => q.1 | obsSigma d] p := by
    filter_upwards with p
    rw [posteriorMean_comp_apply]
    rfl
  filter_upwards [hpost_eq_cond, hcondT] with p hp hc
  rw [hp, hc]

lemma integral_residualCoord_mul_residualCoord_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hα : α = τ ^ 2 / (1 + τ ^ 2))
    (i j : Fin d) :
    ∫ p : V d × V d, residualCoordCLM α i p * residualCoordCLM α j p
        ∂(jointLaw (gaussianPrior cov τ) cov) = α * cov i j := by
  let P := jointLaw (gaussianPrior cov τ) cov
  have hTi : MemLp (fun p : V d × V d => p.1 i) 2 P :=
    memLp_fst_eval_gaussianPrior_jointLaw cov τ i
  have hTj : MemLp (fun p : V d × V d => p.1 j) 2 P :=
    memLp_fst_eval_gaussianPrior_jointLaw cov τ j
  have hZi : MemLp (fun p : V d × V d => p.2 i) 2 P :=
    memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) i
  have hZj : MemLp (fun p : V d × V d => p.2 j) 2 P :=
    memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) j
  have hTT : Integrable (fun p : V d × V d => p.1 i * p.1 j) P :=
    hTi.integrable_mul hTj
  have hTZ : Integrable (fun p : V d × V d => p.1 i * p.2 j) P :=
    hTi.integrable_mul hZj
  have hZT : Integrable (fun p : V d × V d => p.2 i * p.1 j) P :=
    hZi.integrable_mul hTj
  have hZZ : Integrable (fun p : V d × V d => p.2 i * p.2 j) P :=
    hZi.integrable_mul hZj
  have hfun : (fun p : V d × V d =>
      residualCoordCLM α i p * residualCoordCLM α j p) =
      fun p => (((1 - α) * p.1 i - α * p.2 i)) *
        ((1 - α) * p.1 j - α * p.2 j) := by
    funext p; simp
  rw [hfun]
  have hsplit : (fun p : V d × V d =>
      (((1 - α) * p.1 i - α * p.2 i) * ((1 - α) * p.1 j - α * p.2 j))) =
      fun p => ((1 - α) ^ 2 * (p.1 i * p.1 j) -
          ((1 - α) * α) * (p.1 i * p.2 j)) -
        (((1 - α) * α) * (p.2 i * p.1 j) - α ^ 2 * (p.2 i * p.2 j)) := by
    funext p; ring
  rw [hsplit]
  have hA : Integrable (fun p : V d × V d =>
      (1 - α) ^ 2 * (p.1 i * p.1 j) -
        ((1 - α) * α) * (p.1 i * p.2 j)) P :=
    (hTT.const_mul _).sub (hTZ.const_mul _)
  have hB : Integrable (fun p : V d × V d =>
      ((1 - α) * α) * (p.2 i * p.1 j) - α ^ 2 * (p.2 i * p.2 j)) P :=
    (hZT.const_mul _).sub (hZZ.const_mul _)
  rw [MeasureTheory.integral_sub hA hB]
  rw [MeasureTheory.integral_sub (hTT.const_mul _) (hTZ.const_mul _)]
  rw [MeasureTheory.integral_sub (hZT.const_mul _) (hZZ.const_mul _)]
  simp only [MeasureTheory.integral_const_mul]
  rw [integral_fst_mul_fst_gaussianPrior_jointLaw cov τ hcovH hnn i j,
    integral_fst_mul_snd_gaussianPrior_jointLaw cov (gaussianPrior cov τ) i j,
    integral_snd_mul_fst_gaussianPrior_jointLaw cov (gaussianPrior cov τ) i j,
    integral_snd_mul_snd_gaussianPrior_jointLaw cov τ hcovH hnn i j]
  subst hα
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma sum_qform_cov_eq_trace {d : ℕ} (H cov : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) :
    (∑ i : Fin d, ∑ j : Fin d, H i j * cov i j) = (cov * H).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : H j i = H i j := by
    have h := congr_fun (congr_fun hH.eq i) j
    simpa [Matrix.transpose_apply] using h
  rw [hs, mul_comm (cov i j) (H i j)]

lemma priorQuadratic_gaussianPrior_eq {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hτ : τ ≠ 0) :
    priorQuadratic H cov (gaussianPrior cov τ) inferInstance =
      (τ ^ 2 / (1 + τ ^ 2)) * (cov * H).trace := by
  classical
  let α : ℝ := τ ^ 2 / (1 + τ ^ 2)
  let P := jointLaw (gaussianPrior cov τ) cov
  have hpost := posteriorMean_gaussianPrior_ae cov τ hcovH hnn hτ
  have hcongr : (∫ p : V d × V d,
      qform H (p.1 - posteriorMean (gaussianPrior cov τ) cov (obsVar p)) ∂P) =
      ∫ p : V d × V d, qform H (gaussianResidualMap α p) ∂P := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hpost] with p hp
    have hres : p.1 - posteriorMean (gaussianPrior cov τ) cov (obsVar p) =
        gaussianResidualMap α p := by
      rw [hp]
      ext i
      simp [gaussianResidualMap, residualCoordCLM_apply, obsVar]
      ring
    rw [hres]
  dsimp [priorQuadratic]
  change (∫ p : V d × V d,
      qform H (p.1 - posteriorMean (gaussianPrior cov τ) cov (obsVar p)) ∂P) =
    α * (cov * H).trace
  rw [hcongr]
  have hqexp : (fun p : V d × V d => qform H (gaussianResidualMap α p)) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * (gaussianResidualMap α p i * gaussianResidualMap α p j) := by
    funext p
    exact qform_expand H (gaussianResidualMap α p)
  rw [hqexp]
  haveI : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  have hpair_int : ∀ i j : Fin d, Integrable (fun p : V d × V d =>
      H i j * (gaussianResidualMap α p i * gaussianResidualMap α p j)) P := by
    intro i j
    have hRi : MemLp (fun p : V d × V d => gaussianResidualMap α p i) 2 P := by
      simpa [gaussianResidualMap] using
        (IsGaussian.memLp_dual P (residualCoordCLM α i) 2 (by simp))
    have hRj : MemLp (fun p : V d × V d => gaussianResidualMap α p j) 2 P := by
      simpa [gaussianResidualMap] using
        (IsGaussian.memLp_dual P (residualCoordCLM α j) 2 (by simp))
    exact (hRi.integrable_mul hRj).const_mul (H i j)
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ =>
    integrable_finset_sum Finset.univ fun j _ => hpair_int i j)]
  trans (∑ i : Fin d, ∑ j : Fin d, H i j * (α * cov i j))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hpair_int i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have hprod : ∫ p : V d × V d,
        gaussianResidualMap α p i * gaussianResidualMap α p j ∂P =
        ∫ p : V d × V d, residualCoordCLM α i p * residualCoordCLM α j p ∂P := rfl
    rw [hprod, integral_residualCoord_mul_residualCoord_gaussianPrior cov τ α
      hcovH hnn rfl i j]
  have hfac :
      (∑ i : Fin d, ∑ j : Fin d, H i j * (α * cov i j)) =
        α * ∑ i : Fin d, ∑ j : Fin d, H i j * cov i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    (∑ i : Fin d, ∑ j : Fin d, H i j * (α * cov i j))
        = α * ∑ i : Fin d, ∑ j : Fin d, H i j * cov i j := hfac
    _ = α * (cov * H).trace := by rw [sum_qform_cov_eq_trace H cov hH]

/-! ## Bayes upper bound for (3.9) -/

lemma memLp_fst_eval_jointLaw_of_prior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i : Fin d) :
    MemLp (fun p : V d × V d => p.1 i) 2 (jointLaw π cov) := by
  let ν := jointLaw π cov
  have hmeas : AEStronglyMeasurable (fun p : V d × V d => p.1 i) ν :=
    ((measurable_pi_apply i).comp measurable_fst).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂ν, ‖p.1 i‖ ≤ M := by
    filter_upwards [ae_mem_B2_fst π cov hπM] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm p.1 i).trans hp
  exact MemLp.of_bound hmeas M hbound

lemma memLp_posterior_eval_jointLaw_of_prior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i : Fin d) :
    MemLp (fun p : V d × V d => posteriorMean π cov (obsVar p) i) 2
      (jointLaw π cov) := by
  let ν := jointLaw π cov
  have hpm : Measurable (fun p : V d × V d => posteriorMean π cov (obsVar p)) :=
    (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
  have hmeas : AEStronglyMeasurable (fun p : V d × V d =>
      posteriorMean π cov (obsVar p) i) ν :=
    ((measurable_pi_apply i).comp hpm).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂ν, ‖posteriorMean π cov (obsVar p) i‖ ≤ M := by
    filter_upwards [posteriorMean_mem_B2_ae hM π cov hπM] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm (posteriorMean π cov (obsVar p)) i).trans hp
  exact MemLp.of_bound hmeas M hbound

lemma memLp_obsSubPosterior_eval {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (j : Fin d) :
    MemLp (fun p : V d × V d =>
      obsVar p j - posteriorMean π cov (obsVar p) j) 2 (jointLaw π cov) := by
  have h1 := memLp_fst_eval_jointLaw_of_prior cov π hM hπM j
  have h2 := memLp_snd_eval_jointLaw cov π j
  have h3 := memLp_posterior_eval_jointLaw_of_prior cov π hM hπM j
  have h := (h1.add h2).sub h3
  simpa [obsVar] using h

lemma integral_fst_coord_mul_obs_eq_posterior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i : Fin d)
    {h : V d → ℝ} (hh : Measurable h)
    (hint : Integrable (fun p : V d × V d => p.1 i * h (obsVar p))
      (jointLaw π cov)) :
    ∫ p : V d × V d, p.1 i * h (obsVar p) ∂(jointLaw π cov) =
      ∫ p : V d × V d,
        posteriorMean π cov (obsVar p) i * h (obsVar p) ∂(jointLaw π cov) := by
  classical
  letI := ‹IsProbabilityMeasure π›
  let ν := jointLaw π cov
  have hm : obsSigma d ≤ (Prod.instMeasurableSpace : MeasurableSpace (V d × V d)) :=
    (measurable_obsVar (d := d)).comap_le
  let f : V d × V d → ℝ := fun p => p.1 i
  let g : V d × V d → ℝ := fun p => h (obsVar p)
  have hf_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ f :=
    (measurable_pi_apply i).comp measurable_fst
  have hg_meas : @Measurable (V d × V d) ℝ Prod.instMeasurableSpace _ g :=
    hh.comp (measurable_obsVar (d := d))
  have hT_mem : ∀ᵐ p ∂ν, p.1 ∈ B2 d M := ae_mem_B2_fst π cov hπM
  have hf_bound : ∀ᵐ p ∂ν, ‖f p‖ ≤ M := by
    filter_upwards [hT_mem] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm p.1 i).trans hp
  have hf_int : Integrable f ν :=
    (integrable_const M).mono' hf_meas.aestronglyMeasurable hf_bound
  have hg_comap : Measurable[obsSigma d] g := by
    change Measurable[MeasurableSpace.comap (obsVar (d := d)) inferInstance]
      (fun p : V d × V d => h (obsVar p))
    exact hh.comp (comap_measurable (m := (inferInstance : MeasurableSpace (V d)))
      (obsVar (d := d)))
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_right
    (μ := ν) (m := obsSigma d) (f := f) (g := g)
    hg_comap.stronglyMeasurable.aestronglyMeasurable hint hf_int
  have hfcond_eq_g : ∀ᵐ p ∂ν, ν[f | obsSigma d] p = posteriorMean π cov (obsVar p) i := by
    have hvec_int : Integrable (fun p : V d × V d => p.1) ν :=
      integrable_fst_of_prior hM π cov hπM
    have hcoord := condExp_dot_eq (μ := ν) (m := obsSigma d) hm hvec_int
      (Pi.single i (1 : ℝ))
    filter_upwards [hcoord] with p hp
    have hp' : (ν[fun q : V d × V d => q.1 | obsSigma d] p) i = ν[f | obsSigma d] p := by
      simpa [f, dot_single_left, posteriorMeanRaw, obsSigma, ν] using hp
    calc
      ν[f | obsSigma d] p = (ν[fun q : V d × V d => q.1 | obsSigma d] p) i := hp'.symm
      _ = (posteriorMeanRaw π cov p) i := by rfl
      _ = posteriorMean π cov (obsVar p) i := by
        rw [← posteriorMean_comp_apply π cov p]
  have hprod_eq : (∫ p : V d × V d, f p * g p ∂ν) =
      ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν := by
    calc
      ∫ p : V d × V d, f p * g p ∂ν
          = ∫ p : V d × V d, ν[f * g | obsSigma d] p ∂ν := by
              exact (MeasureTheory.integral_condExp (μ := ν) (m := obsSigma d)
                (f := f * g) hm).symm
      _ = ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν :=
              MeasureTheory.integral_congr_ae hpull
  calc
    ∫ p : V d × V d, p.1 i * h (obsVar p) ∂(jointLaw π cov)
        = ∫ p : V d × V d, f p * g p ∂ν := rfl
    _ = ∫ p : V d × V d, (ν[f | obsSigma d] p) * g p ∂ν := hprod_eq
    _ = ∫ p : V d × V d,
          (posteriorMean π cov (obsVar p) i) * h (obsVar p) ∂ν := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hfcond_eq_g] with p hp
        change (ν[f | obsSigma d] p) * g p =
          (posteriorMean π cov (obsVar p) i) * h (obsVar p)
        rw [hp]

lemma integral_obsSubPosterior_orthogonal {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) (i j : Fin d) :
    ∫ p : V d × V d,
      (p.1 i - posteriorMean π cov (obsVar p) i) *
        (obsVar p j - posteriorMean π cov (obsVar p) j)
        ∂(jointLaw π cov) = 0 := by
  classical
  let ν := jointLaw π cov
  let m : V d × V d → V d := fun p => posteriorMean π cov (obsVar p)
  let Rj : V d → ℝ := fun y => y j - posteriorMean π cov y j
  have hRj_meas : Measurable Rj :=
    (measurable_pi_apply j).sub
      ((measurable_pi_apply j).comp (posteriorMean_measurable π cov))
  have hTi_mem : MemLp (fun p : V d × V d => p.1 i) 2 ν :=
    memLp_fst_eval_jointLaw_of_prior cov π hM hπM i
  have hMi_mem : MemLp (fun p : V d × V d => m p i) 2 ν :=
    memLp_posterior_eval_jointLaw_of_prior cov π hM hπM i
  have hRj_mem : MemLp (fun p : V d × V d => Rj (obsVar p)) 2 ν := by
    simpa [Rj, m] using memLp_obsSubPosterior_eval cov π hM hπM j
  have hTiRj : Integrable (fun p : V d × V d => p.1 i * Rj (obsVar p)) ν :=
    MemLp.integrable_mul hTi_mem hRj_mem
  have hMiRj : Integrable (fun p : V d × V d => m p i * Rj (obsVar p)) ν :=
    MemLp.integrable_mul hMi_mem hRj_mem
  have hsub_int : Integrable (fun p : V d × V d =>
      (p.1 i - m p i) * Rj (obsVar p)) ν :=
    (hTiRj.sub hMiRj).congr (Filter.Eventually.of_forall fun p => by
      simp [m, Rj]
      ring)
  have hpull := integral_fst_coord_mul_obs_eq_posterior cov π hM hπM i
    (h := Rj) hRj_meas (hint := hTiRj)
  have hdiff : (∫ p : V d × V d,
      (p.1 i - m p i) * Rj (obsVar p) ∂ν) =
      (∫ p : V d × V d, p.1 i * Rj (obsVar p) ∂ν) -
      ∫ p : V d × V d, m p i * Rj (obsVar p) ∂ν := by
    have hsub : (fun p : V d × V d => (p.1 i - m p i) * Rj (obsVar p)) =
        fun p => p.1 i * Rj (obsVar p) - m p i * Rj (obsVar p) := by
      funext p; ring
    rw [hsub]
    exact MeasureTheory.integral_sub hTiRj hMiRj
  have hpoint : (fun p : V d × V d => (p.1 i - m p i) * Rj (obsVar p)) =
      fun p => (p.1 i - m p i) * (obsVar p j - m p j) := by
    funext p; rfl
  rw [hpoint]
  rw [hdiff]
  rw [hpull]
  ring
lemma integrable_qform_snd {d : ℕ} (cov H : Matrix (Fin d) (Fin d) ℝ)
    (π : Measure (V d)) [IsProbabilityMeasure π] :
    Integrable (fun p : V d × V d => qform H p.2) (jointLaw π cov) := by
  have hnoise : Integrable (fun z : V d => qform H z) (noiseLaw cov) := by
    have hrewrite : (fun z : V d => qform H z) =
        fun z => ∑ i : Fin d, ∑ j : Fin d, H i j * (z i * z j) := by
      funext z
      exact qform_expand H z
    rw [hrewrite]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ =>
        (integrable_cross_noise cov i j).const_mul (H i j)
  simpa [jointLaw] using hnoise.comp_snd π

lemma integrable_qform_obsSubPosterior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (π : Measure (V d)) [IsProbabilityMeasure π]
    (H : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hπM : π (B2 d M) = 1) :
    Integrable (fun p : V d × V d =>
      qform H (obsVar p - posteriorMean π cov (obsVar p))) (jointLaw π cov) := by
  let ν := jointLaw π cov
  let R : V d × V d → V d := fun p => obsVar p - posteriorMean π cov (obsVar p)
  have hRmem : ∀ j : Fin d, MemLp (fun p : V d × V d => R p j) 2 ν := by
    intro j
    simpa [R, ν] using memLp_obsSubPosterior_eval cov π hM hπM j
  have hrewrite : (fun p : V d × V d => qform H (R p)) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j) := by
    funext p
    exact qform_expand H (R p)
  rw [hrewrite]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (MemLp.integrable_mul (hRmem i) (hRmem j)).const_mul (H i j)

lemma priorQuadratic_le_trace {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) [IsProbabilityMeasure π]
    (hπM : π (B2 d M) = 1) :
    priorQuadratic H cov π inferInstance ≤ (cov * H).trace := by
  classical
  letI := ‹IsProbabilityMeasure π›
  let ν := jointLaw π cov
  let m : V d × V d → V d := fun p => posteriorMean π cov (obsVar p)
  let D : V d × V d → V d := fun p => p.1 - m p
  let R : V d × V d → V d := fun p => obsVar p - m p
  let Z : V d × V d → V d := fun p => p.2
  have hsymm : ∀ i j, H i j = H j i := by
    intro i j
    have h := congr_fun (congr_fun hH.eq i) j
    simpa [Matrix.transpose_apply] using h.symm
  have hDq_int : Integrable (fun p : V d × V d => qform H (D p)) ν := by
    simpa [D, m, ν] using integrable_qform_sub_general H cov π hM hπM
  have hZq_int : Integrable (fun p : V d × V d => qform H (Z p)) ν := by
    simpa [Z, ν] using integrable_qform_snd cov H π
  have hRmem : ∀ j : Fin d, MemLp (fun p : V d × V d => R p j) 2 ν := by
    intro j
    simpa [R, m, ν] using memLp_obsSubPosterior_eval cov π hM hπM j
  have hRq_int : Integrable (fun p : V d × V d => qform H (R p)) ν := by
    have hrewrite : (fun p : V d × V d => qform H (R p)) =
        fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j) := by
      funext p
      exact qform_expand H (R p)
    rw [hrewrite]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ =>
        (MemLp.integrable_mul (hRmem i) (hRmem j)).const_mul (H i j)
  have hcross_int_ij : ∀ i j : Fin d, Integrable (fun p : V d × V d =>
      H i j * (D p i * R p j)) ν := by
    intro i j
    have hTi : MemLp (fun p : V d × V d => p.1 i) 2 ν :=
      memLp_fst_eval_jointLaw_of_prior cov π hM hπM i
    have hMi : MemLp (fun p : V d × V d => m p i) 2 ν :=
      memLp_posterior_eval_jointLaw_of_prior cov π hM hπM i
    have hTiRj : Integrable (fun p : V d × V d => p.1 i * R p j) ν :=
      MemLp.integrable_mul hTi (hRmem j)
    have hMiRj : Integrable (fun p : V d × V d => m p i * R p j) ν :=
      MemLp.integrable_mul hMi (hRmem j)
    have hDij : Integrable (fun p : V d × V d => D p i * R p j) ν := by
      refine (hTiRj.sub hMiRj).congr (Filter.Eventually.of_forall fun p => ?_)
      simp [D]
      ring
    exact hDij.const_mul (H i j)
  have hdot_fun : (fun p : V d × V d => dot (D p) (H *ᵥ R p)) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (D p i * R p j) := by
    funext p
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have horth_ij : ∀ i j : Fin d,
      ∫ p : V d × V d, D p i * R p j ∂ν = 0 := by
    intro i j
    simpa [ν, m, D, R] using
      integral_obsSubPosterior_orthogonal cov π hM hπM i j
  have hcross_zero : ∫ p : V d × V d, dot (D p) (H *ᵥ R p) ∂ν = 0 := by
    rw [hdot_fun]
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_int_ij i j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum Finset.univ
      (fun j _ => hcross_int_ij i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, horth_ij i j, mul_zero]
  have hdot_int : Integrable (fun p : V d × V d => dot (D p) (H *ᵥ R p)) ν := by
    rw [hdot_fun]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_int_ij i j
  have hpoint : ∀ p : V d × V d,
      qform H (Z p) =
        qform H (R p) - 2 * dot (D p) (H *ᵥ R p) + qform H (D p) := by
    intro p
    have hZeq : Z p = R p - D p := by
      funext i
      simp [Z, R, D, obsVar, m]
    rw [hZeq]
    have hsub := qform_sub_symm H hsymm (R p) (D p)
    have hcomm := dot_mulVec_comm_of_symm H hsymm (R p) (D p)
    rw [hsub, hcomm]
  have hint_eq : ∫ p : V d × V d, qform H (Z p) ∂ν =
      (∫ p : V d × V d, qform H (R p) ∂ν) -
        2 * ∫ p : V d × V d, dot (D p) (H *ᵥ R p) ∂ν +
        ∫ p : V d × V d, qform H (D p) ∂ν := by
    calc
      ∫ p : V d × V d, qform H (Z p) ∂ν
          = ∫ p : V d × V d,
              (qform H (R p) - 2 * dot (D p) (H *ᵥ R p) + qform H (D p)) ∂ν := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with p
              exact hpoint p
      _ = ∫ p : V d × V d,
              (qform H (R p) - 2 * dot (D p) (H *ᵥ R p)) ∂ν +
            ∫ p : V d × V d, qform H (D p) ∂ν := by
              exact MeasureTheory.integral_add
                (hRq_int.sub (hdot_int.const_mul 2)) hDq_int
      _ = ((∫ p : V d × V d, qform H (R p) ∂ν) -
              ∫ p : V d × V d, 2 * dot (D p) (H *ᵥ R p) ∂ν) +
            ∫ p : V d × V d, qform H (D p) ∂ν := by
              rw [MeasureTheory.integral_sub hRq_int (hdot_int.const_mul 2)]
      _ = (∫ p : V d × V d, qform H (R p) ∂ν) -
            2 * ∫ p : V d × V d, dot (D p) (H *ᵥ R p) ∂ν +
            ∫ p : V d × V d, qform H (D p) ∂ν := by
              rw [MeasureTheory.integral_const_mul]
  rw [hcross_zero] at hint_eq
  have hZD : (∫ p : V d × V d, qform H (D p) ∂ν) =
      (∫ p : V d × V d, qform H (Z p) ∂ν) -
        ∫ p : V d × V d, qform H (R p) ∂ν := by
    linarith
  have hZval : (∫ p : V d × V d, qform H (Z p) ∂ν) = (cov * H).trace := by
    dsimp [Z, ν]
    unfold jointLaw
    have hsnd := MeasureTheory.integral_fun_snd (μ := π) (ν := noiseLaw cov)
      (f := fun z : V d => qform H z)
    rw [hsnd]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_qform_noise cov H hcovH hnn hH]
  have hpq : priorQuadratic H cov π inferInstance =
      ∫ p : V d × V d, qform H (D p) ∂ν := by
    dsimp [priorQuadratic, D, m, ν]
  have hRnonneg : 0 ≤ ∫ p : V d × V d, qform H (R p) ∂ν := by
    exact MeasureTheory.integral_nonneg_of_ae (μ := ν) (f := fun p => qform H (R p))
      (Filter.Eventually.of_forall fun p => hHnonneg (R p))
  rw [hpq, hZD, hZval]
  linarith

/-! ## Truncated Gaussian prior for the lower bound (3.9) -/

noncomputable def truncatedGaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ) : Measure (V d) := by
  classical
  exact if gaussianPrior cov τ (B2 d M) = 0 then Measure.dirac (0 : V d)
    else ProbabilityTheory.cond (gaussianPrior cov τ) (B2 d M)

instance isProb_truncatedGaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ) :
    IsProbabilityMeasure (truncatedGaussianPrior cov τ M) := by
  classical
  unfold truncatedGaussianPrior
  split_ifs with h
  · infer_instance
  · exact ProbabilityTheory.cond_isProbabilityMeasure h

lemma truncatedGaussianPrior_support {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ) (hM : 0 ≤ M) :
    truncatedGaussianPrior cov τ M (B2 d M) = 1 := by
  classical
  unfold truncatedGaussianPrior
  split_ifs with h
  · rw [Measure.dirac_apply]
    simp [zero_mem_B2 hM]
  · have hs : MeasurableSet (B2 d M) := (isCompact_B2 d M).isClosed.measurableSet
    rw [ProbabilityTheory.cond_apply_self h (measure_ne_top _ _)]

lemma truncatedGaussianPrior_eq_cond_of_ne_zero {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ)
    (h : gaussianPrior cov τ (B2 d M) ≠ 0) :
    truncatedGaussianPrior cov τ M = ProbabilityTheory.cond (gaussianPrior cov τ) (B2 d M) := by
  classical
  unfold truncatedGaussianPrior
  simp [h]

lemma tendsto_tail_prob_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    Tendsto (fun M : ℝ => ∫ x : V d,
      Set.indicator {x : V d | M < eNorm x} (fun _ : V d => (1 : ℝ)) x
        ∂(gaussianPrior cov τ)) atTop (𝓝 0) := by
  classical
  have hmeas_set : ∀ M : ℝ, MeasurableSet {x : V d | M < eNorm x} := fun M =>
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hF_meas : ∀ᶠ M in (atTop : Filter ℝ), AEStronglyMeasurable
      (fun x : V d => Set.indicator {x : V d | M < eNorm x} (fun _ : V d => (1 : ℝ)) x)
      (gaussianPrior cov τ) := by
    filter_upwards with M
    exact ((measurable_const.indicator (hmeas_set M))).aestronglyMeasurable
  have h_bound : ∀ᶠ M in (atTop : Filter ℝ), ∀ᵐ x ∂(gaussianPrior cov τ),
      ‖Set.indicator {x : V d | M < eNorm x} (fun _ : V d => (1 : ℝ)) x‖ ≤ (1 : ℝ) := by
    filter_upwards with M
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : M < eNorm x
    · simp [hx]
    · simp [hx]
  have h_lim : ∀ᵐ x ∂(gaussianPrior cov τ),
      Tendsto (fun M : ℝ => Set.indicator {x : V d | M < eNorm x}
        (fun _ : V d => (1 : ℝ)) x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hev : ∀ᶠ M in (atTop : Filter ℝ), ¬ M < eNorm x := by
      filter_upwards [Filter.eventually_ge_atTop (eNorm x)] with M hM
      exact not_lt.mpr hM
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with M hM
    simp [hM]
  simpa using (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianPrior cov τ) (l := atTop) (bound := fun _ : V d => (1 : ℝ))
    (F := fun M x => Set.indicator {x : V d | M < eNorm x} (fun _ : V d => (1 : ℝ)) x)
    (f := fun _ : V d => (0 : ℝ)) hF_meas h_bound (integrable_const 1) h_lim)

lemma tendsto_tail_eNorm_sq_gaussianPrior {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hcovH : cov.IsHermitian) (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) :
    Tendsto (fun M : ℝ => ∫ x : V d,
      Set.indicator {x : V d | M < eNorm x} (fun x : V d => eNorm x ^ 2) x
        ∂(gaussianPrior cov τ)) atTop (𝓝 0) := by
  classical
  have hmeas_set : ∀ M : ℝ, MeasurableSet {x : V d | M < eNorm x} := fun M =>
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hF_meas : ∀ᶠ M in (atTop : Filter ℝ), AEStronglyMeasurable
      (fun x : V d => Set.indicator {x : V d | M < eNorm x}
        (fun x : V d => eNorm x ^ 2) x) (gaussianPrior cov τ) := by
    filter_upwards with M
    exact (((continuous_eNorm.pow 2).measurable).indicator (hmeas_set M)).aestronglyMeasurable
  have h_bound : ∀ᶠ M in (atTop : Filter ℝ), ∀ᵐ x ∂(gaussianPrior cov τ),
      ‖Set.indicator {x : V d | M < eNorm x} (fun x : V d => eNorm x ^ 2) x‖ ≤
        eNorm x ^ 2 := by
    filter_upwards with M
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : M < eNorm x
    · have hxmem : x ∈ {x : V d | M < eNorm x} := hx
      rw [Set.indicator_of_mem hxmem, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · have hxmem : x ∉ {x : V d | M < eNorm x} := hx
      rw [Set.indicator_of_notMem hxmem, norm_zero]
      exact sq_nonneg _
  have h_lim : ∀ᵐ x ∂(gaussianPrior cov τ),
      Tendsto (fun M : ℝ => Set.indicator {x : V d | M < eNorm x}
        (fun x : V d => eNorm x ^ 2) x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hev : ∀ᶠ M in (atTop : Filter ℝ), ¬ M < eNorm x := by
      filter_upwards [Filter.eventually_ge_atTop (eNorm x)] with M hM
      exact not_lt.mpr hM
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with M hM
    simp [hM]
  simpa using (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianPrior cov τ) (l := atTop) (bound := fun x : V d => eNorm x ^ 2)
    (F := fun M x => Set.indicator {x : V d | M < eNorm x}
      (fun x : V d => eNorm x ^ 2) x)
    (f := fun _ : V d => (0 : ℝ)) hF_meas h_bound
    (integrable_eNorm_sq_gaussianPrior cov τ) h_lim)

lemma gaussianPrior_real_B2_tendsto_one {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    Tendsto (fun M : ℝ => (gaussianPrior cov τ (B2 d M)).toReal) atTop (𝓝 1) := by
  have htail := tendsto_tail_prob_gaussianPrior cov τ
  have hcomp : Tendsto (fun M : ℝ => 1 - ∫ x : V d,
      Set.indicator {x : V d | M < eNorm x} (fun _ : V d => (1 : ℝ)) x
        ∂(gaussianPrior cov τ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub htail)
  refine hcomp.congr' ?_
  filter_upwards with M
  let s : Set (V d) := {x : V d | M < eNorm x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_eNorm.measurable
  have hs' : MeasurableSet (B2 d M) := (isCompact_B2 d M).isClosed.measurableSet
  have hcompl : s = (B2 d M)ᶜ := by
    ext x
    simp [s, B2]
  have hind : ∫ x : V d, Set.indicator s (fun _ : V d => (1 : ℝ)) x
      ∂(gaussianPrior cov τ) = (gaussianPrior cov τ s).toReal := by
    simpa [Measure.real] using
      (MeasureTheory.integral_indicator_one (μ := gaussianPrior cov τ) hs)
  rw [hind, hcompl]
  change 1 - (gaussianPrior cov τ).real (B2 d M)ᶜ =
    (gaussianPrior cov τ).real (B2 d M)
  rw [MeasureTheory.measureReal_compl hs']
  simp

lemma eventually_gaussianPrior_B2_ne_zero {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    ∀ᶠ M : ℝ in atTop, gaussianPrior cov τ (B2 d M) ≠ 0 := by
  have hlim := gaussianPrior_real_B2_tendsto_one cov τ
  have hev : ∀ᶠ M in (atTop : Filter ℝ),
      (1 / 2 : ℝ) < (gaussianPrior cov τ (B2 d M)).toReal := by
    have := hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℝ)))
    filter_upwards [this] with M hM
    linarith
  filter_upwards [hev] with M hM hzero
  rw [hzero] at hM
  simp at hM
  norm_num at hM

lemma restrict_jointLaw_truncated_eq_smul {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ)
    (hp : gaussianPrior cov τ (B2 d M) ≠ 0) :
    (jointLaw (gaussianPrior cov τ) cov).restrict {p : V d × V d | p.1 ∈ B2 d M} =
      gaussianPrior cov τ (B2 d M) •
        jointLaw (truncatedGaussianPrior cov τ M) cov := by
  classical
  let μ := gaussianPrior cov τ
  let s : Set (V d) := B2 d M
  let pENN : ENNReal := μ s
  have hp' : pENN ≠ 0 := hp
  have htop : pENN ≠ ⊤ := measure_ne_top _ _
  have hπ : truncatedGaussianPrior cov τ M = pENN⁻¹ • μ.restrict s := by
    rw [truncatedGaussianPrior_eq_cond_of_ne_zero cov τ M hp]
    rfl
  have hprod : (μ.restrict s).prod (noiseLaw cov) =
      (jointLaw μ cov).restrict {p : V d × V d | p.1 ∈ s} := by
    rw [Measure.restrict_prod_eq_prod_univ s]
    congr 1
    ext p
    simp [jointLaw, s]
  have hR : pENN • jointLaw (truncatedGaussianPrior cov τ M) cov =
      (μ.restrict s).prod (noiseLaw cov) := by
    rw [hπ]
    unfold jointLaw
    rw [Measure.prod_smul_left]
    rw [smul_smul, ENNReal.mul_inv_cancel hp' htop, one_smul]
  exact hprod.symm.trans hR.symm

lemma setIntegral_jointLaw_truncated {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ)
    (hp : gaussianPrior cov τ (B2 d M) ≠ 0) (f : V d × V d → ℝ) :
    ∫ p in {p : V d × V d | p.1 ∈ B2 d M}, f p
        ∂(jointLaw (gaussianPrior cov τ) cov) =
      (gaussianPrior cov τ (B2 d M)).toReal *
        ∫ p : V d × V d, f p ∂(jointLaw (truncatedGaussianPrior cov τ M) cov) := by
  change ∫ p : V d × V d, f p
      ∂((jointLaw (gaussianPrior cov τ) cov).restrict
        {p : V d × V d | p.1 ∈ B2 d M}) = _
  rw [restrict_jointLaw_truncated_eq_smul cov τ M hp,
    MeasureTheory.integral_smul_measure]
  simp [smul_eq_mul]

lemma priorQuadratic_le_integral_policy {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) [IsProbabilityMeasure π]
    (hπM : π (B2 d M) = 1)
    {g : V d → V d} (hg_meas : Measurable g)
    (hg_bound : ∀ y : V d, eNorm (g y) ≤ M) :
    priorQuadratic H cov π inferInstance ≤
      ∫ p : V d × V d, qform H (p.1 - g (obsVar p)) ∂(jointLaw π cov) := by
  classical
  letI := ‹IsProbabilityMeasure π›
  let ν := jointLaw π cov
  let m : V d × V d → V d := fun p => posteriorMean π cov (obsVar p)
  let D : V d × V d → V d := fun p => p.1 - m p
  let G : V d × V d → V d := fun p => g (obsVar p) - m p
  have hsymm : ∀ i j, H i j = H j i := by
    intro i j
    have h := congr_fun (congr_fun hH.eq i) j
    simpa [Matrix.transpose_apply] using h.symm
  have hDmem : ∀ i : Fin d, MemLp (fun p : V d × V d => D p i) 2 ν := by
    intro i
    have hT := memLp_fst_eval_jointLaw_of_prior cov π hM hπM i
    have hM' := memLp_posterior_eval_jointLaw_of_prior cov π hM hπM i
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun p => by simp [D, m]) (hT.sub hM')
  have hGmem : ∀ i : Fin d, MemLp (fun p : V d × V d => G p i) 2 ν := by
    intro i
    have hgmeas_i : Measurable (fun y : V d => g y i) :=
      (measurable_pi_apply i).comp hg_meas
    have hmeas : AEStronglyMeasurable (fun p : V d × V d => G p i) ν := by
      have hpm := (posteriorMean_measurable π cov).comp (measurable_obsVar (d := d))
      exact ((hgmeas_i.comp (measurable_obsVar (d := d))).sub
        ((measurable_pi_apply i).comp hpm)).aestronglyMeasurable
    have hbound : ∀ᵐ p ∂ν, ‖G p i‖ ≤ 2 * M := by
      filter_upwards [posteriorMean_mem_B2_ae hM π cov hπM] with p hp
      rw [Real.norm_eq_abs]
      have hg_i : |g (obsVar p) i| ≤ M := by
        have := (abs_coord_le_eNorm (g (obsVar p)) i).trans (hg_bound (obsVar p))
        simpa [Real.norm_eq_abs] using this
      have hm_i : |m p i| ≤ M := (abs_coord_le_eNorm (m p) i).trans hp
      have hsub : |g (obsVar p) i - m p i| ≤ |g (obsVar p) i| + |m p i| :=
        abs_sub _ _
      simp [G, m]
      linarith
    exact MemLp.of_bound hmeas (2 * M) hbound
  have hDq_int : Integrable (fun p : V d × V d => qform H (D p)) ν := by
    simpa [D, m, ν] using integrable_qform_sub_general H cov π hM hπM
  have hGq_int : Integrable (fun p : V d × V d => qform H (G p)) ν := by
    have hrewrite : (fun p : V d × V d => qform H (G p)) =
        fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (G p i * G p j) := by
      funext p
      exact qform_expand H (G p)
    rw [hrewrite]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ =>
        (MemLp.integrable_mul (hGmem i) (hGmem j)).const_mul (H i j)
  have hcross_ij : ∀ i j : Fin d, Integrable (fun p : V d × V d =>
      H i j * (D p i * G p j)) ν := by
    intro i j
    have hDiGj : Integrable (fun p : V d × V d => D p i * G p j) ν :=
      MemLp.integrable_mul (hDmem i) (hGmem j)
    exact hDiGj.const_mul (H i j)
  have horth_ij : ∀ i j : Fin d,
      ∫ p : V d × V d, D p i * G p j ∂ν = 0 := by
    intro i j
    let Gj : V d → ℝ := fun y => g y j - posteriorMean π cov y j
    have hGj_meas : Measurable Gj :=
      ((measurable_pi_apply j).comp hg_meas).sub
        ((measurable_pi_apply j).comp (posteriorMean_measurable π cov))
    have hTi := memLp_fst_eval_jointLaw_of_prior cov π hM hπM i
    have hMi := memLp_posterior_eval_jointLaw_of_prior cov π hM hπM i
    have hGjmem : MemLp (fun p : V d × V d => Gj (obsVar p)) 2 ν := by
      simpa [Gj, G, m] using hGmem j
    have hTiGj : Integrable (fun p : V d × V d => p.1 i * Gj (obsVar p)) ν :=
      MemLp.integrable_mul hTi hGjmem
    have hMiGj : Integrable (fun p : V d × V d => m p i * Gj (obsVar p)) ν :=
      MemLp.integrable_mul hMi hGjmem
    have hpull := integral_fst_coord_mul_obs_eq_posterior cov π hM hπM i
      (h := Gj) hGj_meas (hint := hTiGj)
    have hdiff : (∫ p : V d × V d, D p i * Gj (obsVar p) ∂ν) =
        (∫ p : V d × V d, p.1 i * Gj (obsVar p) ∂ν) -
          ∫ p : V d × V d, m p i * Gj (obsVar p) ∂ν := by
      have hsub : (fun p : V d × V d => D p i * Gj (obsVar p)) =
          fun p => p.1 i * Gj (obsVar p) - m p i * Gj (obsVar p) := by
        funext p
        simp [D]
        ring
      rw [hsub]
      exact MeasureTheory.integral_sub hTiGj hMiGj
    have hfun : (fun p : V d × V d => D p i * Gj (obsVar p)) =
        fun p => D p i * G p j := by
      funext p
      simp [Gj, G, m]
    rw [← hfun, hdiff, hpull]
    ring
  have hdot_fun : (fun p : V d × V d => dot (D p) (H *ᵥ G p)) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (D p i * G p j) := by
    funext p
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcross_zero : ∫ p : V d × V d, dot (D p) (H *ᵥ G p) ∂ν = 0 := by
    rw [hdot_fun]
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_ij i j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hcross_ij i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, horth_ij i j, mul_zero]
  have hdot_int : Integrable (fun p : V d × V d => dot (D p) (H *ᵥ G p)) ν := by
    rw [hdot_fun]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_ij i j
  have hpoint : ∀ p : V d × V d,
      qform H (p.1 - g (obsVar p)) =
        qform H (D p) - 2 * dot (D p) (H *ᵥ G p) + qform H (G p) := by
    intro p
    have hsub : p.1 - g (obsVar p) = D p - G p := by
      funext i
      simp [D, G, m]
    rw [hsub, qform_sub_symm H hsymm (D p) (G p)]
  have hint_eq : ∫ p : V d × V d, qform H (p.1 - g (obsVar p)) ∂ν =
      (∫ p : V d × V d, qform H (D p) ∂ν) -
        2 * ∫ p : V d × V d, dot (D p) (H *ᵥ G p) ∂ν +
        ∫ p : V d × V d, qform H (G p) ∂ν := by
    calc
      ∫ p : V d × V d, qform H (p.1 - g (obsVar p)) ∂ν
          = ∫ p : V d × V d,
              (qform H (D p) - 2 * dot (D p) (H *ᵥ G p) + qform H (G p)) ∂ν := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with p
              exact hpoint p
      _ = ∫ p : V d × V d,
              (qform H (D p) - 2 * dot (D p) (H *ᵥ G p)) ∂ν +
            ∫ p : V d × V d, qform H (G p) ∂ν := by
              exact MeasureTheory.integral_add
                (hDq_int.sub (hdot_int.const_mul 2)) hGq_int
      _ = ((∫ p : V d × V d, qform H (D p) ∂ν) -
              ∫ p : V d × V d, 2 * dot (D p) (H *ᵥ G p) ∂ν) +
            ∫ p : V d × V d, qform H (G p) ∂ν := by
              rw [MeasureTheory.integral_sub hDq_int (hdot_int.const_mul 2)]
      _ = (∫ p : V d × V d, qform H (D p) ∂ν) -
            2 * ∫ p : V d × V d, dot (D p) (H *ᵥ G p) ∂ν +
            ∫ p : V d × V d, qform H (G p) ∂ν := by
              rw [MeasureTheory.integral_const_mul]
  rw [hcross_zero] at hint_eq
  have hGnonneg : 0 ≤ ∫ p : V d × V d, qform H (G p) ∂ν :=
    MeasureTheory.integral_nonneg_of_ae (μ := ν) (f := fun p => qform H (G p))
      (Filter.Eventually.of_forall fun p => hHnonneg (G p))
  have hpq : priorQuadratic H cov π inferInstance =
      ∫ p : V d × V d, qform H (D p) ∂ν := by
    dsimp [priorQuadratic, D, m, ν]
  rw [hpq]
  linarith

noncomputable def clampToBall {d : ℕ} (M : ℝ) (v : V d) : V d :=
  if eNorm v ≤ M then v else 0

lemma measurable_clampToBall {d : ℕ} (M : ℝ) : Measurable (clampToBall (d := d) M) := by
  classical
  unfold clampToBall
  exact measurable_id.ite (measurableSet_le continuous_eNorm.measurable measurable_const)
    measurable_const

lemma eNorm_clampToBall_le {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (v : V d) :
    eNorm (clampToBall M v) ≤ M := by
  classical
  unfold clampToBall
  split_ifs with hv
  · exact hv
  · have h0 : eNorm (0 : V d) = 0 := by simp [eNorm]
    linarith

lemma clampToBall_eq_of_mem {d : ℕ} {M : ℝ} {v : V d} (hv : eNorm v ≤ M) :
    clampToBall M v = v := by
  classical
  unfold clampToBall
  simp [hv]

lemma priorQuadratic_eq_integral_clampedPolicy {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) [IsProbabilityMeasure π]
    (hπM : π (B2 d M) = 1) :
    priorQuadratic H cov π inferInstance =
      ∫ p : V d × V d,
        qform H (p.1 - clampToBall M (posteriorMean π cov (obsVar p)))
          ∂(jointLaw π cov) := by
  classical
  letI := ‹IsProbabilityMeasure π›
  have hbound := posteriorMean_mem_B2_ae hM π cov hπM
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hbound] with p hp
  have hcl := clampToBall_eq_of_mem hp
  rw [hcl]

lemma priorQuadratic_gaussianPrior_le_integral_policy {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    (τ : ℝ) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) (hτ : τ ≠ 0)
    {M : ℝ} (hM : 0 ≤ M)
    {g : V d → V d} (hg_meas : Measurable g)
    (hg_bound : ∀ y : V d, eNorm (g y) ≤ M) :
    priorQuadratic H cov (gaussianPrior cov τ) inferInstance ≤
      ∫ p : V d × V d, qform H (p.1 - g (obsVar p))
        ∂(jointLaw (gaussianPrior cov τ) cov) := by
  classical
  let α : ℝ := τ ^ 2 / (1 + τ ^ 2)
  let P := jointLaw (gaussianPrior cov τ) cov
  haveI : IsGaussian P := by
    unfold P jointLaw
    infer_instance
  let R : V d × V d → V d := fun p => gaussianResidualMap α p
  let G : V d × V d → V d := fun p => g (obsVar p) - α • obsVar p
  have hsymm : ∀ i j, H i j = H j i := by
    intro i j
    have h := congr_fun (congr_fun hH.eq i) j
    simpa [Matrix.transpose_apply] using h.symm
  have hRmem : ∀ i : Fin d, MemLp (fun p : V d × V d => R p i) 2 P := by
    intro i
    simpa [R, gaussianResidualMap] using
      (IsGaussian.memLp_dual P (residualCoordCLM α i) 2 (by simp))
  have hYmems : ∀ j : Fin d, MemLp (fun p : V d × V d => obsVar p j) 2 P := by
    intro j
    have h1 := memLp_fst_eval_gaussianPrior_jointLaw cov τ j
    have h2 := memLp_snd_eval_jointLaw cov (gaussianPrior cov τ) j
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun p => by simp [obsVar]) (h1.add h2)
  have hGmem : ∀ j : Fin d, MemLp (fun p : V d × V d => G p j) 2 P := by
    intro j
    have hgj_meas : Measurable (fun p : V d × V d => g (obsVar p) j) :=
      ((measurable_pi_apply j).comp hg_meas).comp (measurable_obsVar (d := d))
    have hbound : ∀ᵐ p ∂P, ‖g (obsVar p) j‖ ≤ M := by
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs]
      exact (abs_coord_le_eNorm (g (obsVar p)) j).trans (hg_bound (obsVar p))
    have hg_mem : MemLp (fun p : V d × V d => g (obsVar p) j) 2 P :=
      MemLp.of_bound hgj_meas.aestronglyMeasurable M hbound
    have hcon := (hYmems j).const_mul α
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun p => by
      simp [G, Pi.smul_apply, smul_eq_mul]) (hg_mem.sub hcon)
  have hRq_int : Integrable (fun p : V d × V d => qform H (R p)) P := by
    have hrewrite : (fun p : V d × V d => qform H (R p)) =
        fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j) := by
      funext p
      exact qform_expand H (R p)
    rw [hrewrite]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ =>
        (MemLp.integrable_mul (hRmem i) (hRmem j)).const_mul (H i j)
  have hGq_int : Integrable (fun p : V d × V d => qform H (G p)) P := by
    have hrewrite : (fun p : V d × V d => qform H (G p)) =
        fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (G p i * G p j) := by
      funext p
      exact qform_expand H (G p)
    rw [hrewrite]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ =>
        (MemLp.integrable_mul (hGmem i) (hGmem j)).const_mul (H i j)
  have hcross_ij : ∀ i j : Fin d, Integrable (fun p : V d × V d =>
      H i j * (R p i * G p j)) P := by
    intro i j
    exact (MemLp.integrable_mul (hRmem i) (hGmem j)).const_mul (H i j)
  have horth_ij : ∀ i j : Fin d,
      ∫ p : V d × V d, R p i * G p j ∂P = 0 := by
    intro i j
    let gj : V d → ℝ := fun y => g y j
    have hgj_meas : Measurable gj := (measurable_pi_apply j).comp hg_meas
    have hindep := indepFun_gaussianResidual_obs cov τ α hcovH hnn rfl
    have hindep_coord : (fun p : V d × V d => R p i) ⟂ᵢ[P]
        (fun p : V d × V d => gj (obsVar p)) := by
      simpa [R, gj] using hindep.comp (measurable_pi_apply i) hgj_meas
    have hR_meas : AEStronglyMeasurable (fun p : V d × V d => R p i) P :=
      (hRmem i).aestronglyMeasurable
    have hgjY_meas : AEStronglyMeasurable (fun p : V d × V d => gj (obsVar p)) P :=
      (hgj_meas.comp (measurable_obsVar (d := d))).aestronglyMeasurable
    have hRg_int : ∫ p : V d × V d, R p i * gj (obsVar p) ∂P = 0 := by
      rw [hindep_coord.integral_fun_mul_eq_mul_integral hR_meas hgjY_meas]
      have hRzero : ∫ p : V d × V d, R p i ∂P = 0 := by
        simpa [R, gaussianResidualMap] using
          integral_residualCoordCLM_gaussianPrior_jointLaw cov τ α i
      rw [hRzero, zero_mul]
    have hRY_int : ∫ p : V d × V d, R p i * obsVar p j ∂P = 0 := by
      simpa [R, gaussianResidualMap, obsVar, obsCoordCLM_apply] using
        integral_residualCoordCLM_mul_obsCoordCLM_gaussianPrior cov τ α hcovH hnn rfl i j
    have hgjY_mem : MemLp (fun p : V d × V d => gj (obsVar p)) 2 P :=
      MemLp.of_bound hgjY_meas M (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact (abs_coord_le_eNorm (g (obsVar p)) j).trans (hg_bound (obsVar p)))
    have hRg_able : Integrable (fun p : V d × V d => R p i * gj (obsVar p)) P :=
      MemLp.integrable_mul (hRmem i) hgjY_mem
    have hRY_able : Integrable (fun p : V d × V d => R p i * obsVar p j) P :=
      MemLp.integrable_mul (hRmem i) (hYmems j)
    have hRG_fun : (fun p : V d × V d => R p i * G p j) =
        fun p => R p i * gj (obsVar p) - α * (R p i * obsVar p j) := by
      funext p
      simp [G, gj, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hRG_fun]
    rw [MeasureTheory.integral_sub hRg_able (hRY_able.const_mul α)]
    rw [MeasureTheory.integral_const_mul, hRg_int, hRY_int]
    ring
  have hdot_fun : (fun p : V d × V d => dot (R p) (H *ᵥ G p)) =
      fun p => ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * G p j) := by
    funext p
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcross_zero : ∫ p : V d × V d, dot (R p) (H *ᵥ G p) ∂P = 0 := by
    rw [hdot_fun]
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_ij i j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hcross_ij i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, horth_ij i j, mul_zero]
  have hdot_int : Integrable (fun p : V d × V d => dot (R p) (H *ᵥ G p)) P := by
    rw [hdot_fun]
    exact integrable_finset_sum Finset.univ fun i _ =>
      integrable_finset_sum Finset.univ fun j _ => hcross_ij i j
  have hpoint : ∀ p : V d × V d,
      qform H (p.1 - g (obsVar p)) =
        qform H (R p) - 2 * dot (R p) (H *ᵥ G p) + qform H (G p) := by
    intro p
    have hsub : p.1 - g (obsVar p) = R p - G p := by
      funext i
      have hR : R p i = (1 - α) * p.1 i - α * p.2 i := by
        simp [R, gaussianResidualMap, residualCoordCLM_apply]
      have hY : obsVar p i = p.1 i + p.2 i := rfl
      rw [Pi.sub_apply, Pi.sub_apply, hR]
      simp [G, Pi.smul_apply, hY]
      ring
    rw [hsub, qform_sub_symm H hsymm (R p) (G p)]
  have hint_eq : ∫ p : V d × V d, qform H (p.1 - g (obsVar p)) ∂P =
      (∫ p : V d × V d, qform H (R p) ∂P) -
        2 * ∫ p : V d × V d, dot (R p) (H *ᵥ G p) ∂P +
        ∫ p : V d × V d, qform H (G p) ∂P := by
    calc
      ∫ p : V d × V d, qform H (p.1 - g (obsVar p)) ∂P
          = ∫ p : V d × V d,
              (qform H (R p) - 2 * dot (R p) (H *ᵥ G p) + qform H (G p)) ∂P := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with p
              exact hpoint p
      _ = ∫ p : V d × V d,
              (qform H (R p) - 2 * dot (R p) (H *ᵥ G p)) ∂P +
            ∫ p : V d × V d, qform H (G p) ∂P := by
              exact MeasureTheory.integral_add
                (hRq_int.sub (hdot_int.const_mul 2)) hGq_int
      _ = ((∫ p : V d × V d, qform H (R p) ∂P) -
              ∫ p : V d × V d, 2 * dot (R p) (H *ᵥ G p) ∂P) +
            ∫ p : V d × V d, qform H (G p) ∂P := by
              rw [MeasureTheory.integral_sub hRq_int (hdot_int.const_mul 2)]
      _ = (∫ p : V d × V d, qform H (R p) ∂P) -
            2 * ∫ p : V d × V d, dot (R p) (H *ᵥ G p) ∂P +
            ∫ p : V d × V d, qform H (G p) ∂P := by
              rw [MeasureTheory.integral_const_mul]
  rw [hcross_zero] at hint_eq
  have hGnonneg : 0 ≤ ∫ p : V d × V d, qform H (G p) ∂P :=
    MeasureTheory.integral_nonneg_of_ae (μ := P) (f := fun p => qform H (G p))
      (Filter.Eventually.of_forall fun p => hHnonneg (G p))
  have hpq_eq : priorQuadratic H cov (gaussianPrior cov τ) inferInstance =
      ∫ p : V d × V d, qform H (R p) ∂P := by
    dsimp [priorQuadratic, P]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [posteriorMean_gaussianPrior_ae cov τ hcovH hnn hτ] with p hp
    have hR_eq : p.1 - posteriorMean (gaussianPrior cov τ) cov (obsVar p) = R p := by
      rw [hp]
      funext i
      have hR : R p i = (1 - α) * p.1 i - α * p.2 i := by
        simp [R, gaussianResidualMap, residualCoordCLM_apply]
      have hY : obsVar p i = p.1 i + p.2 i := rfl
      rw [hR]
      simp [Pi.smul_apply, hY]
      ring
    rw [hR_eq]
  rw [hpq_eq]
  linarith

lemma qform_le_sum_abs_mul_eNorm_sq {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    (z : V d) :
    qform H z ≤ (∑ i : Fin d, ∑ j : Fin d, |H i j|) * eNorm z ^ 2 := by
  have hmem : z ∈ B2 d (eNorm z) := by
    dsimp [B2]
    exact le_rfl
  have habs := abs_qform_le H hmem
  have hnonneg : 0 ≤ qform H z := hHnonneg z
  exact (le_abs_self _).trans habs

lemma integrable_qform_sub_gaussianPolicy {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    {g : V d → V d} (hg_meas : Measurable g)
    (hg_bound : ∀ y : V d, eNorm (g y) ≤ M) :
    Integrable (fun p : V d × V d => qform H (p.1 - g (obsVar p)))
      (jointLaw (gaussianPrior cov τ) cov) := by
  classical
  let P := jointLaw (gaussianPrior cov τ) cov
  have hTmem : ∀ i : Fin d, MemLp (fun p : V d × V d => p.1 i) 2 P := fun i =>
    memLp_fst_eval_gaussianPrior_jointLaw cov τ i
  have hgY_mem : ∀ i : Fin d, MemLp (fun p : V d × V d => g (obsVar p) i) 2 P := by
    intro i
    have hmeas : AEStronglyMeasurable (fun p : V d × V d => g (obsVar p) i) P :=
      (((measurable_pi_apply i).comp hg_meas).comp
        (measurable_obsVar (d := d))).aestronglyMeasurable
    refine MemLp.of_bound hmeas M (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_eNorm (g (obsVar p)) i).trans (hg_bound (obsVar p))
  have hDiff_mem : ∀ i : Fin d, MemLp (fun p : V d × V d =>
      (p.1 - g (obsVar p)) i) 2 P := by
    intro i
    have hsub := (hTmem i).sub (hgY_mem i)
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun p => by simp) hsub
  have hrewrite : (fun p : V d × V d => qform H (p.1 - g (obsVar p))) =
      fun p => ∑ i : Fin d, ∑ j : Fin d,
        H i j * ((p.1 - g (obsVar p)) i * (p.1 - g (obsVar p)) j) := by
    funext p
    exact qform_expand H (p.1 - g (obsVar p))
  rw [hrewrite]
  exact integrable_finset_sum Finset.univ fun i _ =>
    integrable_finset_sum Finset.univ fun j _ =>
      (MemLp.integrable_mul (hDiff_mem i) (hDiff_mem j)).const_mul (H i j)

lemma integral_indicator_eNorm_fst_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ) (f : V d → ℝ) :
    ∫ p : V d × V d,
      Set.indicator {p : V d × V d | M < eNorm p.1} (fun p => f p.1) p
        ∂(jointLaw (gaussianPrior cov τ) cov) =
      ∫ t : V d, Set.indicator {t : V d | M < eNorm t} f t
        ∂(gaussianPrior cov τ) := by
  have hfun : (fun p : V d × V d =>
      Set.indicator {p : V d × V d | M < eNorm p.1} (fun p => f p.1) p) =
      fun p => Set.indicator {t : V d | M < eNorm t} f p.1 := by
    funext p
    by_cases h : M < eNorm p.1 <;> simp [h]
  rw [hfun]
  unfold jointLaw
  have h := MeasureTheory.integral_fun_fst (μ := gaussianPrior cov τ)
    (ν := noiseLaw cov) (f := fun t : V d => Set.indicator {t : V d | M < eNorm t} f t)
  rw [h]
  simp

lemma integrable_indicator_eNorm_sq_fst_jointLaw {d : ℕ}
    (cov : Matrix (Fin d) (Fin d) ℝ) (τ M : ℝ) :
    Integrable (fun p : V d × V d =>
      Set.indicator {p : V d × V d | M < eNorm p.1} (fun p => eNorm p.1 ^ 2) p)
      (jointLaw (gaussianPrior cov τ) cov) := by
  have hbase : Integrable (fun p : V d × V d => eNorm p.1 ^ 2)
      (jointLaw (gaussianPrior cov τ) cov) := by
    simpa [jointLaw] using (integrable_eNorm_sq_gaussianPrior cov τ).comp_fst (noiseLaw cov)
  have hmeas : MeasurableSet {p : V d × V d | M < eNorm p.1} :=
    measurableSet_lt measurable_const (continuous_eNorm.comp continuous_fst).measurable
  exact hbase.indicator hmeas

lemma gaussianPrior_priorQuadratic_le_truncated {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    (τ : ℝ) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) (hτ : τ ≠ 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hp : gaussianPrior cov τ (B2 d M) ≠ 0) :
    priorQuadratic H cov (gaussianPrior cov τ) inferInstance ≤
      (gaussianPrior cov τ (B2 d M)).toReal *
          priorQuadratic H cov (truncatedGaussianPrior cov τ M) inferInstance +
        4 * (∑ i : Fin d, ∑ j : Fin d, |H i j|) *
          ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
            (fun t : V d => eNorm t ^ 2) t ∂(gaussianPrior cov τ) := by
  classical
  let μ := gaussianPrior cov τ
  let π := truncatedGaussianPrior cov τ M
  let g : V d → V d := fun y => clampToBall M (posteriorMean π cov y)
  let P := jointLaw μ cov
  let F : V d × V d → ℝ := fun p => qform H (p.1 - g (obsVar p))
  haveI : IsProbabilityMeasure π := isProb_truncatedGaussianPrior cov τ M
  have hg_meas : Measurable g :=
    (measurable_clampToBall M).comp (posteriorMean_measurable π cov)
  have hg_bound : ∀ y : V d, eNorm (g y) ≤ M := fun y => eNorm_clampToBall_le hM _
  have hBayes : priorQuadratic H cov μ inferInstance ≤ ∫ p, F p ∂P :=
    priorQuadratic_gaussianPrior_le_integral_policy cov H hH hHnonneg τ hcovH hnn hτ
      hM hg_meas hg_bound
  have hπM : π (B2 d M) = 1 := truncatedGaussianPrior_support cov τ M hM
  have hπrisk : ∫ p : V d × V d, F p ∂(jointLaw π cov) =
      priorQuadratic H cov π inferInstance :=
    (priorQuadratic_eq_integral_clampedPolicy cov H hM π hπM).symm
  have hF_int : Integrable F P := by
    simpa [F, P, g] using integrable_qform_sub_gaussianPolicy cov H τ hM hg_meas hg_bound
  let s : Set (V d × V d) := {p | p.1 ∈ B2 d M}
  have hs : MeasurableSet s :=
    (isCompact_B2 d M).isClosed.measurableSet.preimage measurable_fst
  have hsplit : ∫ p : V d × V d, F p ∂P =
      (∫ p : V d × V d, Set.indicator s F p ∂P) +
        ∫ p : V d × V d, Set.indicator sᶜ F p ∂P := by
    rw [← MeasureTheory.integral_add (hF_int.indicator hs) (hF_int.indicator hs.compl)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ s <;> simp [hp]
  have hfirst : ∫ p : V d × V d, Set.indicator s F p ∂P =
      (gaussianPrior cov τ (B2 d M)).toReal *
        priorQuadratic H cov π inferInstance := by
    rw [MeasureTheory.integral_indicator hs]
    dsimp [s]
    rw [setIntegral_jointLaw_truncated cov τ M hp F]
    rw [hπrisk]
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  let tail : Set (V d × V d) := {p : V d × V d | M < eNorm p.1}
  have htail_eq : sᶜ = tail := by
    ext p
    simp [s, tail, B2, not_le]
  have htail_int : Integrable (fun p : V d × V d =>
      Set.indicator tail (fun p => (4 * S) * eNorm p.1 ^ 2) p) P := by
    have hbase := (integrable_indicator_eNorm_sq_fst_jointLaw cov τ M).const_mul (4 * S)
    refine hbase.congr (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tail
    · simp [tail, hp, mul_assoc]
    · simp [tail, hp]
  have hsecond_le : ∫ p : V d × V d, Set.indicator sᶜ F p ∂P ≤
      4 * S * ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
        (fun t : V d => eNorm t ^ 2) t ∂μ := by
    have hleft_int : Integrable (fun p : V d × V d => Set.indicator sᶜ F p) P :=
      hF_int.indicator hs.compl
    have hmono : ∫ p : V d × V d, Set.indicator sᶜ F p ∂P ≤
        ∫ p : V d × V d, Set.indicator tail (fun p => (4 * S) * eNorm p.1 ^ 2) p ∂P := by
      apply MeasureTheory.integral_mono_ae hleft_int htail_int
      filter_upwards with p
      by_cases hp : p ∈ s
      · have hp' : p ∉ tail := by
          intro ht
          have hlt : M < eNorm p.1 := ht
          have hle : eNorm p.1 ≤ M := hp
          linarith
        have hnot : p ∉ sᶜ := by simpa using hp
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp']
      · have hp_tail : p ∈ tail := by
          have hp' : p ∉ s := hp
          have hgt : M < eNorm p.1 := by
            simp [s, B2] at hp'
            exact hp'
          exact hgt
        have hmemtail : p ∈ sᶜ := hp
        rw [Set.indicator_of_mem hmemtail]
        rw [Set.indicator_of_mem hp_tail]
        have htri : eNorm (p.1 - g (obsVar p)) ≤ eNorm p.1 + eNorm (g (obsVar p)) := by
          unfold eNorm
          simpa using norm_sub_le (toE p.1) (toE (g (obsVar p)))
        have hg := hg_bound (obsVar p)
        have hbound : eNorm (p.1 - g (obsVar p)) ≤ 2 * eNorm p.1 := by
          have hlt : M < eNorm p.1 := hp_tail
          linarith
        have hq := qform_le_sum_abs_mul_eNorm_sq H hHnonneg (p.1 - g (obsVar p))
        have hsq : eNorm (p.1 - g (obsVar p)) ^ 2 ≤ (2 * eNorm p.1) ^ 2 := by
          have h0 := eNorm_nonneg (p.1 - g (obsVar p))
          have h1 := eNorm_nonneg p.1
          nlinarith
        have hSnonneg : 0 ≤ S := by positivity
        calc
          qform H (p.1 - g (obsVar p))
              ≤ S * eNorm (p.1 - g (obsVar p)) ^ 2 := hq
          _ ≤ S * (2 * eNorm p.1) ^ 2 := mul_le_mul_of_nonneg_left hsq hSnonneg
          _ = (4 * S) * eNorm p.1 ^ 2 := by ring
    calc
      ∫ p : V d × V d, Set.indicator sᶜ F p ∂P
          ≤ ∫ p : V d × V d,
              Set.indicator tail (fun p => (4 * S) * eNorm p.1 ^ 2) p ∂P := hmono
      _ = (4 * S) * ∫ p : V d × V d,
              Set.indicator tail (fun p => eNorm p.1 ^ 2) p ∂P := by
            rw [← MeasureTheory.integral_const_mul]
            apply MeasureTheory.integral_congr_ae
            filter_upwards with p
            by_cases hp : p ∈ tail <;> simp [hp]
      _ = (4 * S) * ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
              (fun t : V d => eNorm t ^ 2) t ∂μ := by
            rw [integral_indicator_eNorm_fst_jointLaw cov τ M (fun t => eNorm t ^ 2)]
  have hfinal : ∫ p : V d × V d, F p ∂P ≤
      (gaussianPrior cov τ (B2 d M)).toReal *
          priorQuadratic H cov π inferInstance +
        4 * S * ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
          (fun t : V d => eNorm t ^ 2) t ∂μ := by
    rw [hsplit]
    rw [hfirst]
    have hsq := hsecond_le
    dsimp [S] at hsq ⊢
    linarith
  exact le_trans hBayes hfinal

/-! ## Convergence of the restricted Bayes constant, proving (3.9) -/

lemma priorQuadratic_nonneg {d : ℕ}
    (H cov : Matrix (Fin d) (Fin d) ℝ)
    (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    {M : ℝ} (hM : 0 ≤ M) (π : Measure (V d)) [IsProbabilityMeasure π]
    (hπM : π (B2 d M) = 1) :
    0 ≤ priorQuadratic H cov π inferInstance := by
  classical
  letI := ‹IsProbabilityMeasure π›
  unfold priorQuadratic
  exact MeasureTheory.integral_nonneg_of_ae (μ := jointLaw π cov)
    (f := fun p : V d × V d =>
      qform H (p.1 - posteriorMean π cov (obsVar p)))
    (Filter.Eventually.of_forall fun p => hHnonneg _)

lemma bayesQuadratic_le_trace {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    {M : ℝ} (hM : 0 ≤ M) :
    bayesQuadratic H cov M ≤ (cov * H).trace := by
  classical
  unfold bayesQuadratic
  apply csSup_le (priorQuadraticValues_nonempty H cov hM)
  rintro x ⟨π, hπ, hπM, rfl⟩
  letI := hπ
  exact priorQuadratic_le_trace cov H hH hcovH hnn hHnonneg hM π hπM

lemma gaussianPrior_priorQuadratic_sub_tail_le_bayesQuadratic {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hHnonneg : ∀ x : V d, 0 ≤ qform H x)
    (τ : ℝ) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x)) (hτ : τ ≠ 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hp : gaussianPrior cov τ (B2 d M) ≠ 0) :
    priorQuadratic H cov (gaussianPrior cov τ) inferInstance -
        4 * (∑ i : Fin d, ∑ j : Fin d, |H i j|) *
          ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
            (fun t : V d => eNorm t ^ 2) t ∂(gaussianPrior cov τ) ≤
      bayesQuadratic H cov M := by
  classical
  let π := truncatedGaussianPrior cov τ M
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  let T : ℝ := ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
    (fun t : V d => eNorm t ^ 2) t ∂(gaussianPrior cov τ)
  haveI : IsProbabilityMeasure π := isProb_truncatedGaussianPrior cov τ M
  have hπM : π (B2 d M) = 1 := truncatedGaussianPrior_support cov τ M hM
  have hcomp := gaussianPrior_priorQuadratic_le_truncated cov H hH hHnonneg τ
    hcovH hnn hτ hM hp
  have hπmem : priorQuadratic H cov π inferInstance ∈
      priorQuadraticValues H cov M := ⟨π, inferInstance, hπM, rfl⟩
  have hπle : priorQuadratic H cov π inferInstance ≤ bayesQuadratic H cov M :=
    le_csSup (priorQuadraticValues_bddAbove H cov hM) hπmem
  have hπnonneg : 0 ≤ priorQuadratic H cov π inferInstance :=
    priorQuadratic_nonneg H cov hHnonneg hM π hπM
  have hp_le_one : (gaussianPrior cov τ (B2 d M)).toReal ≤ 1 := by
    have h := measureReal_mono (μ := gaussianPrior cov τ) (Set.subset_univ (B2 d M))
    simpa [Measure.real] using h
  have hmul : (gaussianPrior cov τ (B2 d M)).toReal *
      priorQuadratic H cov π inferInstance ≤
        priorQuadratic H cov π inferInstance :=
    mul_le_of_le_one_left hπnonneg hp_le_one
  linarith

lemma trace_mul_nonneg_of_psd {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hH : H.IsHermitian) (hHnonneg : ∀ x : V d, 0 ≤ qform H x) :
    0 ≤ (cov * H).trace := by
  rw [← integral_qform_noise cov H hcovH hnn hH]
  exact MeasureTheory.integral_nonneg_of_ae (μ := noiseLaw cov)
    (f := fun z : V d => qform H z)
    (Filter.Eventually.of_forall fun z => hHnonneg z)

theorem tendsto_bayesQuadratic_trace {d : ℕ}
    (cov H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hcovH : cov.IsHermitian)
    (hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x))
    (hHnonneg : ∀ x : V d, 0 ≤ qform H x) :
    Tendsto (fun M : ℝ => bayesQuadratic H cov M) atTop
      (𝓝 ((cov * H).trace)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← Filter.eventually_atTop]
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  let trace : ℝ := (cov * H).trace
  have hSnonneg : 0 ≤ S := by positivity
  have htrnonneg : 0 ≤ trace := trace_mul_nonneg_of_psd cov H hcovH hnn hH hHnonneg
  let B : ℝ := 2 * trace / ε
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 0)
  let τ : ℝ := max (N : ℝ) 1
  have hτge1 : (1 : ℝ) ≤ τ := le_max_right _ _
  have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτge1
  have hτne : τ ≠ 0 := hτpos.ne'
  have hNleτ : (N : ℝ) ≤ τ := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right B 0) hN
  have hτsq : (N : ℝ) ≤ τ ^ 2 := by
    have hτ1 : (1 : ℝ) ≤ τ := le_max_right _ _
    have hsq : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
    -- Since N ≤ τ and 1 ≤ τ, N ≤ N * τ ≤ τ * τ.
    have hmul : (N : ℝ) ≤ (N : ℝ) * τ := le_mul_of_one_le_right (le_of_lt hNpos) hτge1
    have hmul2 : (N : ℝ) * τ ≤ τ * τ :=
      mul_le_mul_of_nonneg_right hNleτ (le_of_lt hτpos)
    calc
      (N : ℝ) ≤ (N : ℝ) * τ := hmul
      _ ≤ τ * τ := hmul2
      _ = τ ^ 2 := by ring
  have hα_close : trace - (τ ^ 2 / (1 + τ ^ 2)) * trace < ε / 2 := by
    have hdenpos : 0 < 1 + τ ^ 2 := by positivity
    have hBlt : B < 1 + τ ^ 2 := by
      have hmax : max B 0 < (N : ℝ) := hN
      have hBN : B < (N : ℝ) := lt_of_le_of_lt (le_max_left B 0) hmax
      linarith
    have hratio : trace / (1 + τ ^ 2) < ε / 2 := by
      rw [div_lt_iff₀ hdenpos]
      have hmul : (ε / 2) * (2 * trace / ε) = trace := by
        field_simp [hε.ne']
      calc
        trace = (ε / 2) * (2 * trace / ε) := hmul.symm
        _ < (ε / 2) * (1 + τ ^ 2) := by
          exact mul_lt_mul_of_pos_left hBlt (by positivity)
    have heq : trace - (τ ^ 2 / (1 + τ ^ 2)) * trace = trace / (1 + τ ^ 2) := by
      field_simp [hdenpos.ne']
      ring
    linarith
  have hprior_eq : priorQuadratic H cov (gaussianPrior cov τ) inferInstance =
      (τ ^ 2 / (1 + τ ^ 2)) * trace := by
    simpa [trace] using priorQuadratic_gaussianPrior_eq cov τ H hH hcovH hnn hτne
  have htail_tend : Tendsto (fun M : ℝ =>
      4 * S * ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
        (fun t : V d => eNorm t ^ 2) t ∂(gaussianPrior cov τ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (4 * S : ℝ))).mul
      (tendsto_tail_eNorm_sq_gaussianPrior cov τ hcovH hnn)
    simpa using h
  have hM_nonneg : ∀ᶠ M : ℝ in atTop, 0 ≤ M :=
    Filter.eventually_ge_atTop 0
  have hM_hp : ∀ᶠ M : ℝ in atTop, gaussianPrior cov τ (B2 d M) ≠ 0 :=
    eventually_gaussianPrior_B2_ne_zero cov τ
  have hM_tail : ∀ᶠ M : ℝ in atTop,
      4 * S * ∫ t : V d, Set.indicator {t : V d | M < eNorm t}
        (fun t : V d => eNorm t ^ 2) t ∂(gaussianPrior cov τ) < ε / 2 := by
    have hpos : (0 : ℝ) < ε / 2 := by positivity
    exact htail_tend.eventually (Iio_mem_nhds hpos)
  filter_upwards [hM_nonneg, hM_hp, hM_tail] with M hM hpM htailM
  have hlower := gaussianPrior_priorQuadratic_sub_tail_le_bayesQuadratic cov H hH
    hHnonneg τ hcovH hnn hτne hM hpM
  have hupper := bayesQuadratic_le_trace cov H hH hcovH hnn hHnonneg hM
  have hlow : trace - ε < bayesQuadratic H cov M := by
    dsimp [S] at htailM hlower
    rw [hprior_eq] at hlower
    dsimp [trace] at hα_close ⊢
    linarith
  have hhigh : bayesQuadratic H cov M ≤ trace := by simpa [trace] using hupper
  rw [Real.dist_eq]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · linarith
  · linarith

/-! ## SAA attainment of the sharp constant (3.10) -/

lemma argmaxPolicy_eq_grad {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {z : V d}
    (hdiff : DifferentiableAt ℝ (support Ω) z) :
    argmaxPolicy hΩ hne z = grad (support Ω) z := by
  classical
  let w : V d := argmaxPolicy hΩ hne z
  let w₀ : V d := grad (support Ω) z
  have hw_mem : w ∈ Ω := argmaxPolicy_mem hΩ hne z
  have hwz : dot z w = support Ω z := argmaxPolicy_dot_eq_support hΩ hne z
  have hgrad_eq : ∀ u : V d, fderiv ℝ (support Ω) z u = dot u w₀ := by
    intro u
    rw [← grad_spec hdiff.hasFDerivAt u, dot_comm]
  have hle : ∀ u : V d, dot u w ≤ dot u w₀ := by
    intro u
    let g : ℝ → ℝ := fun t => support Ω (z + t • u)
    have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    have hg : HasDerivAt g (fderiv ℝ (support Ω) z u) 0 := by
      simpa [g, Function.comp_def] using
        hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hslope : Tendsto (slope g 0) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ (support Ω) z u)) :=
      hasDerivAt_iff_tendsto_slope.mp hg
    have hslope_pos : Tendsto (slope g 0) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ (support Ω) z u)) :=
      hslope.mono_left (nhdsWithin_mono 0 (by intro t ht; exact ne_of_gt ht))
    have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), dot u w ≤ slope g 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hsupp : dot (z + t • u) w ≤ support Ω (z + t • u) :=
        le_support hΩ hw_mem
      have hdot : dot (z + t • u) w = dot z w + t * dot u w := by
        rw [dot_add_left, dot_smul_left]
      have hg0 : g 0 = dot z w := by simp [g, hwz]
      have hgt : g t = support Ω (z + t • u) := rfl
      rw [slope_def_field, sub_zero, hg0, hgt]
      rw [le_div_iff₀ htpos]
      nlinarith
    calc
      dot u w ≤ fderiv ℝ (support Ω) z u := ge_of_tendsto hslope_pos hge
      _ = dot u w₀ := hgrad_eq u
  have heq_u : ∀ u : V d, dot u w = dot u w₀ := by
    intro u
    have h1 := hle u
    have h2 : -dot u w ≤ -dot u w₀ := by
      simpa only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using hle (-u)
    linarith
  have hw : w = w₀ := by
    ext i
    simpa [dot_single_left] using heq_u (Pi.single i (1 : ℝ))
  simpa [w, w₀] using hw

noncomputable def saaPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) {n : ℕ} (xs : Fin n → V d) : V d :=
  argmaxPolicy hΩ hne (sampleMean xs)

noncomputable def saaShiftPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) (n : ℕ) (y : V d) : V d :=
  argmaxPolicy hΩ hne (localMean μ n y)

noncomputable def saaRisk {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (f : V d → ℝ) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t : V d) : ℝ :=
  sampleRisk Ω f μ cov n t (saaPolicy hΩ hne μ)

lemma measurable_saaPolicy {d n : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) : Measurable (saaPolicy (d := d) (n := n) hΩ hne μ) := by
  unfold saaPolicy
  exact (argmaxPolicy_measurable hΩ hne).comp (sampleMeanCLM d n).continuous.measurable

lemma measurable_saaShiftPolicy {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) (n : ℕ) : Measurable (saaShiftPolicy hΩ hne μ n) :=
  argmaxPolicy_comp_localMean_measurable (d := d) (n := n) hΩ hne μ

lemma saaPolicy_mem {d n : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) (xs : Fin n → V d) : saaPolicy hΩ hne μ xs ∈ Ω :=
  argmaxPolicy_mem hΩ hne (sampleMean xs)

lemma saaShiftPolicy_mem {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) (n : ℕ) (y : V d) : saaShiftPolicy hΩ hne μ n y ∈ Ω :=
  argmaxPolicy_mem hΩ hne (localMean μ n y)

lemma localMean_sampleStat {d n : ℕ} (hn : 0 < n) (μ : V d) (xs : Fin n → V d) :
    localMean μ n (sampleStat μ xs) = sampleMean xs := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp only [localMean, sampleStat]
  rw [smul_smul, inv_mul_cancel₀ hsqrt, one_smul]
  abel

lemma localMean_add_localStep {d n : ℕ} (μ t z : V d) :
    localMean μ n t + localStep n z = localMean μ n (t + z) := by
  simp only [localMean, localStep, smul_add]
  abel

lemma saaPolicy_eq_saaShiftPolicy_sampleStat {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d) (xs : Fin n → V d) :
    saaPolicy hΩ hne μ xs = saaShiftPolicy hΩ hne μ n (sampleStat μ xs) := by
  unfold saaPolicy saaShiftPolicy
  rw [localMean_sampleStat hn]

lemma saaRisk_eq_shiftRisk {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (f : V d → ℝ) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (t : V d) :
    saaRisk hΩ hne f μ cov n t =
      shiftRisk Ω f μ cov n t (saaShiftPolicy hΩ hne μ n) := by
  have hfun : saaPolicy (n := n) hΩ hne μ =
      fun xs : Fin n → V d => saaShiftPolicy hΩ hne μ n (sampleStat μ xs) := by
    funext xs
    exact saaPolicy_eq_saaShiftPolicy_sampleStat hn hΩ hne μ xs
  have hpolicy : IsShiftPolicy Ω (saaShiftPolicy hΩ hne μ n) :=
    ⟨measurable_saaShiftPolicy hΩ hne μ n, saaShiftPolicy_mem hΩ hne μ n⟩
  unfold saaRisk
  rw [hfun]
  exact sampleRisk_comp_sampleStat_eq_shiftRisk hn Ω f μ t cov hpolicy

lemma saaRisk_eq_noiseIntegral {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (f : V d → ℝ) (μ : V d) (cov : Matrix (Fin d) (Fin d) ℝ) (t : V d) :
    saaRisk hΩ hne f μ cov n t =
      ∫ z : V d, (n : ℝ) *
        (f (localMean μ n t) -
          dot (localMean μ n t) (saaShiftPolicy hΩ hne μ n (t + z)))
        ∂(noiseLaw cov) := by
  rw [saaRisk_eq_shiftRisk hn hΩ hne f μ cov t]
  rfl

lemma argmaxPolicy_eq_grad_of_contDiffAt {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {z : V d} (hf : ContDiffAt ℝ 2 (support Ω) z) :
    argmaxPolicy hΩ hne z = grad (support Ω) z :=
  argmaxPolicy_eq_grad hΩ hne (hf.differentiableAt (by norm_num))

lemma support_grad_eq_support {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {z : V d} (hdiff : DifferentiableAt ℝ (support Ω) z) :
    dot z (grad (support Ω) z) = support Ω z := by
  rw [← argmaxPolicy_eq_grad hΩ hne hdiff]
  exact argmaxPolicy_dot_eq_support hΩ hne z

lemma saa_scaledRegret_eq_integral_hess {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z)) :
    (n : ℝ) *
        (support Ω (localMean μ n t) -
          dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z)))) =
      ∫ s in (0 : ℝ)..1,
        s * hessCLM (support Ω) (localMean μ n t + s • localStep n z) z z := by
  classical
  let f : V d → ℝ := support Ω
  let x : V d := localMean μ n t
  let h : V d := localStep n z
  let y : V d := x + h
  have hy : localMean μ n (t + z) = y := by
    simpa [x, h, y] using (localMean_add_localStep (n := n) μ t z).symm
  have hdiff_y : DifferentiableAt ℝ f y := by
    have hseg_y : ContDiffAt ℝ 2 f y := by
      simpa [f, y, x, h] using hseg 1 ⟨by norm_num, le_refl 1⟩
    exact hseg_y.differentiableAt (by norm_num)
  have harg : argmaxPolicy hΩ hne (localMean μ n (t + z)) = grad f y := by
    rw [hy]
    exact argmaxPolicy_eq_grad hΩ hne hdiff_y
  have hsupp_y : dot y (grad f y) = f y := by
    simpa [f] using support_grad_eq_support (Ω := Ω) hΩ hne hdiff_y
  let g : ℝ → ℝ := fun s => f (x + s • h)
  let q : ℝ → ℝ := fun s => fderiv ℝ f (x + s • h) h
  let F : ℝ → ℝ := fun s => s * q s - g s
  have hg_deriv : ∀ s, s ∈ Set.Icc (0 : ℝ) 1 ∨ True →
      True := by intro _ _; trivial
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (s * hessCLM f (x + s • h) h h) s := by
    intro s hs
    have hd : DifferentiableAt ℝ f (x + s • h) :=
      (hseg s hs).differentiableAt (by norm_num)
    have hq' : HasDerivAt q (hessCLM f (x + s • h) h h) s :=
      hasDerivAt_deriv_support_line f x h s (hseg s hs)
    have hg' : HasDerivAt g (q s) s :=
      hasDerivAt_support_line f x h s hd
    have hprod : HasDerivAt (fun r : ℝ => r * q r) (q s + s * hessCLM f (x + s • h) h h) s := by
      simpa using (hasDerivAt_id s).mul hq'
    have hsub := hprod.sub hg'
    convert hsub using 1
    ring
  have hhess_cont : ContinuousOn
      (fun s : ℝ => hessCLM f (x + s • h) h h) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hxline : ContinuousAt (fun r : ℝ => x + r • h) s := by fun_prop
    have hc : ContinuousAt (fun u : V d => hessCLM f u) (x + s • h) :=
      hessCLM_continuousAt_of_contDiffAt (hseg s hs)
    have hcomp : ContinuousAt (fun r : ℝ => hessCLM f (x + r • h)) s :=
      ContinuousAt.comp (f := fun r : ℝ => x + r • h)
        (g := fun u : V d => hessCLM f u) hc hxline
    exact ((hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  have hderiv_cont : ContinuousOn
      (fun s : ℝ => s * hessCLM f (x + s • h) h h) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_id.mul hhess_cont
  have hderiv_int : IntervalIntegrable
      (fun s : ℝ => s * hessCLM f (x + s • h) h h) volume (0 : ℝ) 1 :=
    hderiv_cont.intervalIntegrable_of_Icc (by norm_num)
  have hderiv_u : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (s * hessCLM f (x + s • h) h h) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    exact hF_deriv s hs'
  have hftc : ∫ s in (0 : ℝ)..1, s * hessCLM f (x + s • h) h h = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hderiv_int
  have hFval : F 1 - F 0 = f x - f y + fderiv ℝ f y h := by
    simp [F, g, q, y]
    ring
  have hq_y : fderiv ℝ f y h = dot h (grad f y) := by
    rw [← grad_spec hdiff_y.hasFDerivAt h, dot_comm]
  have hregret : support Ω x - dot x (argmaxPolicy hΩ hne (localMean μ n (t + z))) =
      f x - f y + dot h (grad f y) := by
    rw [harg]
    have hsub : y - x = h := by simp [y]
    have hexp : dot y (grad f y) - dot x (grad f y) = dot h (grad f y) := by
      rw [← dot_sub_left, hsub]
    rw [← hsupp_y]
    linarith
  have hmain : support Ω x - dot x (argmaxPolicy hΩ hne (localMean μ n (t + z))) =
      ∫ s in (0 : ℝ)..1, s * hessCLM f (x + s • h) h h := by
    rw [hregret, ← hq_y, ← hFval, ← hftc]
  calc
    (n : ℝ) * (support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))))
        = (n : ℝ) * (∫ s in (0 : ℝ)..1, s * hessCLM f (x + s • h) h h) := by
          simpa [x, h, f] using congrArg ((n : ℝ) * ·) hmain
    _ = ∫ s in (0 : ℝ)..1, (n : ℝ) * (s * hessCLM f (x + s • h) h h) := by
          rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in (0 : ℝ)..1, s * hessCLM f (x + s • h) z z := by
          apply intervalIntegral.integral_congr
          intro s _
          have hscale := hessCLM_localStep_scale f (x + s • h) z hn
          change (n : ℝ) * (s * hessCLM f (x + s • h) (localStep n z) (localStep n z)) =
            s * hessCLM f (x + s • h) z z
          rw [show (n : ℝ) * (s * hessCLM f (x + s • h) (localStep n z) (localStep n z)) =
            s * ((n : ℝ) * hessCLM f (x + s • h) (localStep n z) (localStep n z)) by ring]
          rw [hscale]
    _ = ∫ s in (0 : ℝ)..1,
        s * hessCLM (support Ω) (localMean μ n t + s • localStep n z) z z := by
          rfl

lemma integral_exp_sq_div4_gaussianReal :
    ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := (1 : NNReal))
    (f := fun x : ℝ => Real.exp (x ^ 2 / 4)) (by norm_num)]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 (1 : NNReal) x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x
    simp [gaussianPDFReal]
  have hpoint : ∀ x : ℝ,
      gaussianPDFReal 0 (1 : NNReal) x • Real.exp (x ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    rw [hpdf x, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 4)]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by norm_num]
  rw [show Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]]
  field_simp [hsqrt2, hsqrtpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma integrable_exp_sq_div4_gaussianReal :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := (1 : NNReal)) (by norm_num)]
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (Filter.Eventually.of_forall fun x => by simp [gaussianPDF])]
  have hpoint : ∀ x : ℝ,
      (gaussianPDF 0 (1 : NNReal) x).toReal • Real.exp (x ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    have hnn : 0 ≤ gaussianPDFReal 0 (1 : NNReal) x :=
      gaussianPDFReal_nonneg _ _ _
    simp only [gaussianPDF, ENNReal.toReal_ofReal hnn, smul_eq_mul]
    simp [gaussianPDFReal]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1 / 4))).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr ?_
  filter_upwards with x
  exact (hpoint x).symm

lemma eNorm_sq_eq_sum_sq {d : ℕ} (g : V d) :
    eNorm g ^ 2 = ∑ i : Fin d, (g i) ^ 2 := by
  rw [eNorm_sq]
  simp [dot, sq]

lemma exp_eNorm_sq_div4_eq_prod {d : ℕ} (g : V d) :
    Real.exp (eNorm g ^ 2 / 4) = ∏ i : Fin d, Real.exp ((g i) ^ 2 / 4) := by
  rw [eNorm_sq_eq_sum_sq, ← Real.exp_sum, Finset.sum_div]

lemma integral_exp_eNorm_sq_div4_stdGauss {d : ℕ} :
    ∫ g : V d, Real.exp (eNorm g ^ 2 / 4) ∂(stdGauss d) = (Real.sqrt 2) ^ d := by
  have hfun : (fun g : V d => Real.exp (eNorm g ^ 2 / 4)) =
      fun g => ∏ i : Fin d, Real.exp ((g i) ^ 2 / 4) := by
    funext g
    exact exp_eNorm_sq_div4_eq_prod g
  rw [stdGauss, hfun]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin d) (x : ℝ) => Real.exp (x ^ 2 / 4))
    (μ := fun _ : Fin d => gaussianReal 0 1)]
  simp [integral_exp_sq_div4_gaussianReal, Finset.prod_const]

lemma integrable_exp_eNorm_sq_div4_stdGauss {d : ℕ} :
    Integrable (fun g : V d => Real.exp (eNorm g ^ 2 / 4)) (stdGauss d) := by
  have hfun : (fun g : V d => Real.exp (eNorm g ^ 2 / 4)) =
      fun g => ∏ i : Fin d, Real.exp ((g i) ^ 2 / 4) := by
    funext g
    exact exp_eNorm_sq_div4_eq_prod g
  rw [hfun, stdGauss]
  exact Integrable.fintype_prod (fun _ => integrable_exp_sq_div4_gaussianReal)

lemma sq_le_exp_eighth {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (8 / Real.exp 1) * Real.exp (x / 8) := by
  have h := Real.add_one_le_exp (x / 8 - 1)
  have h' : x / 8 ≤ Real.exp (x / 8) / Real.exp 1 := by
    simpa [Real.exp_sub] using h
  calc
    x = 8 * (x / 8) := by ring
    _ ≤ 8 * (Real.exp (x / 8) / Real.exp 1) := by
      exact mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = (8 / Real.exp 1) * Real.exp (x / 8) := by ring

lemma integrable_eNorm_sq_stdGauss {d : ℕ} :
    Integrable (fun g : V d => eNorm g ^ 2) (stdGauss d) := by
  refine ((integrable_exp_eNorm_sq_div4_stdGauss (d := d)).const_mul
    (4 / Real.exp 1)).mono' ?_ ?_
  · exact (continuous_eNorm.pow 2).aestronglyMeasurable
  · filter_upwards with g
    have hsq : 0 ≤ eNorm g ^ 2 := sq_nonneg _
    have hdom : eNorm g ^ 2 ≤ (4 / Real.exp 1) * Real.exp (eNorm g ^ 2 / 4) := by
      have h := Real.add_one_le_exp (eNorm g ^ 2 / 4 - 1)
      have h' : eNorm g ^ 2 / 4 ≤ Real.exp (eNorm g ^ 2 / 4) / Real.exp 1 := by
        simpa [Real.exp_sub] using h
      calc
        eNorm g ^ 2 = 4 * (eNorm g ^ 2 / 4) := by ring
        _ ≤ 4 * (Real.exp (eNorm g ^ 2 / 4) / Real.exp 1) := by
          exact mul_le_mul_of_nonneg_left h' (by norm_num)
        _ = (4 / Real.exp 1) * Real.exp (eNorm g ^ 2 / 4) := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg hsq] using hdom

lemma integral_eNorm_sq_tail_stdGauss_le {d : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ g : V d, eNorm g ^ 2 * Set.indicator {g : V d | a < eNorm g} (fun _ => (1 : ℝ)) g
        ∂(stdGauss d) ≤
      (8 / Real.exp 1) * Real.exp (-(a ^ 2) / 8) * (Real.sqrt 2) ^ d := by
  have hmeas : MeasurableSet {g : V d | a < eNorm g} :=
    measurableSet_lt measurable_const continuous_eNorm.measurable
  let C : ℝ := (8 / Real.exp 1) * Real.exp (-(a ^ 2) / 8)
  have hlhs_int : Integrable (fun g : V d =>
      eNorm g ^ 2 * Set.indicator {g : V d | a < eNorm g} (fun _ => (1 : ℝ)) g)
      (stdGauss d) := by
    refine ((integrable_eNorm_sq_stdGauss (d := d)).indicator hmeas).congr ?_
    filter_upwards with g
    by_cases hg : g ∈ {g : V d | a < eNorm g}
    · simp [hg]
    · simp [hg]
  have hrhs_int : Integrable (fun g : V d => C * Real.exp (eNorm g ^ 2 / 4))
      (stdGauss d) :=
    (integrable_exp_eNorm_sq_div4_stdGauss (d := d)).const_mul C
  have hpoint : ∀ g : V d,
      eNorm g ^ 2 * Set.indicator {g : V d | a < eNorm g} (fun _ => (1 : ℝ)) g ≤
        C * Real.exp (eNorm g ^ 2 / 4) := by
    intro g
    by_cases hg : g ∈ {g : V d | a < eNorm g}
    · rw [Set.indicator_of_mem hg]
      have hx0 : 0 ≤ eNorm g ^ 2 := sq_nonneg _
      have hxgt : a ^ 2 < eNorm g ^ 2 := by
        have he := hg
        simp only [Set.mem_setOf_eq] at he
        nlinarith [eNorm_nonneg g]
      have h1 := sq_le_exp_eighth hx0
      have h2 : (1 : ℝ) ≤ Real.exp ((eNorm g ^ 2 - a ^ 2) / 8) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hexp : Real.exp (eNorm g ^ 2 / 8) * Real.exp ((eNorm g ^ 2 - a ^ 2) / 8) =
          Real.exp (-(a ^ 2) / 8) * Real.exp (eNorm g ^ 2 / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have h1b : Real.exp (eNorm g ^ 2 / 8) ≤
          Real.exp (eNorm g ^ 2 / 8) * Real.exp ((eNorm g ^ 2 - a ^ 2) / 8) := by
        calc
          Real.exp (eNorm g ^ 2 / 8) = Real.exp (eNorm g ^ 2 / 8) * 1 := by ring
          _ ≤ Real.exp (eNorm g ^ 2 / 8) *
              Real.exp ((eNorm g ^ 2 - a ^ 2) / 8) := by
                exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      calc
        eNorm g ^ 2 * 1 = eNorm g ^ 2 := by ring
        _ ≤ (8 / Real.exp 1) * Real.exp (eNorm g ^ 2 / 8) := h1
        _ ≤ (8 / Real.exp 1) *
            (Real.exp (eNorm g ^ 2 / 8) * Real.exp ((eNorm g ^ 2 - a ^ 2) / 8)) := by
              exact mul_le_mul_of_nonneg_left h1b (by positivity)
        _ = (8 / Real.exp 1) *
            (Real.exp (-(a ^ 2) / 8) * Real.exp (eNorm g ^ 2 / 4)) := by rw [hexp]
        _ = C * Real.exp (eNorm g ^ 2 / 4) := by
              simp only [C]
              ring
    · rw [Set.indicator_of_notMem hg]
      have hnonneg : 0 ≤ C * Real.exp (eNorm g ^ 2 / 4) := by positivity
      simpa using hnonneg
  calc
    ∫ g : V d, eNorm g ^ 2 *
        Set.indicator {g : V d | a < eNorm g} (fun _ => (1 : ℝ)) g ∂(stdGauss d)
        ≤ ∫ g : V d, C * Real.exp (eNorm g ^ 2 / 4) ∂(stdGauss d) :=
          MeasureTheory.integral_mono hlhs_int hrhs_int hpoint
    _ = C * ∫ g : V d, Real.exp (eNorm g ^ 2 / 4) ∂(stdGauss d) := by
          rw [MeasureTheory.integral_const_mul]
    _ = C * (Real.sqrt 2) ^ d := by rw [integral_exp_eNorm_sq_div4_stdGauss]
    _ = (8 / Real.exp 1) * Real.exp (-(a ^ 2) / 8) * (Real.sqrt 2) ^ d := by rfl

lemma stdGauss_tail_measure_toReal_le {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (stdGauss d {g : V d | a < eNorm g}).toReal ≤
      (Real.sqrt 2) ^ d * Real.exp (-(a ^ 2) / 4) := by
  let c : ℝ := Real.exp (a ^ 2 / 4)
  have hcpos : 0 < c := Real.exp_pos _
  let f : V d → ENNReal := fun g => ENNReal.ofReal (Real.exp (eNorm g ^ 2 / 4))
  have hfmeas : Measurable f := by
    unfold f
    exact (Real.continuous_exp.comp (continuous_eNorm.pow 2 |>.div_const 4)).measurable.ennreal_ofReal
  have hsubset : {g : V d | a < eNorm g} ⊆ {g : V d | ENNReal.ofReal c ≤ f g} := by
    intro g hg
    have hs : a ^ 2 < eNorm g ^ 2 := by
      have hg' := hg
      simp only [Set.mem_setOf_eq] at hg'
      nlinarith [eNorm_nonneg g]
    have he : Real.exp (a ^ 2 / 4) ≤ Real.exp (eNorm g ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact ENNReal.ofReal_le_ofReal he
  have hmono : (stdGauss d) {g : V d | a < eNorm g} ≤
      (stdGauss d) {g : V d | ENNReal.ofReal c ≤ f g} := measure_mono hsubset
  have hmark := MeasureTheory.meas_ge_le_lintegral_div (μ := stdGauss d) hfmeas.aemeasurable
    (ε := ENNReal.ofReal c)
    (by exact (ENNReal.ofReal_ne_zero_iff.mpr hcpos))
    (by simp)
  have hlint : ∫⁻ g : V d, f g ∂(stdGauss d) =
      ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_eNorm_sq_div4_stdGauss (d := d))
      (Filter.Eventually.of_forall fun g => (Real.exp_pos _).le)]
    rw [integral_exp_eNorm_sq_div4_stdGauss]
  have hle : (stdGauss d) {g : V d | a < eNorm g} ≤
      ENNReal.ofReal ((Real.sqrt 2) ^ d) / ENNReal.ofReal c := by
    refine (hmono.trans hmark).trans ?_
    rw [hlint]
  have hfin : ENNReal.ofReal ((Real.sqrt 2) ^ d) / ENNReal.ofReal c ≠ ⊤ := by
    exact ENNReal.div_ne_top (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hcpos)
  have hreal := ENNReal.toReal_mono hfin hle
  calc
    (stdGauss d {g : V d | a < eNorm g}).toReal
        ≤ (ENNReal.ofReal ((Real.sqrt 2) ^ d) / ENNReal.ofReal c).toReal := hreal
    _ = (Real.sqrt 2) ^ d / c := by
          rw [ENNReal.toReal_div]
          rw [ENNReal.toReal_ofReal hcpos.le]
          simp
    _ = (Real.sqrt 2) ^ d * Real.exp (-(a ^ 2) / 4) := by
          simp only [c]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring

lemma noiseLaw_tail_measure_toReal_le {d : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) (hhi : 0 < hi)
    {a : ℝ} (ha : 0 < a) :
    (noiseLaw cov {z : V d | a < eNorm z}).toReal ≤
      (Real.sqrt 2) ^ d * Real.exp (-(a ^ 2) / (4 * hi)) := by
  let φ : V d →L[ℝ] V d := mulVecCLM (CFC.sqrt cov)
  have hset : MeasurableSet {z : V d | a < eNorm z} :=
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hmap : noiseLaw cov {z : V d | a < eNorm z} =
      stdGauss d (φ ⁻¹' {z : V d | a < eNorm z}) := by
    rw [noiseLaw_map_sqrt]
    exact Measure.map_apply φ.continuous.measurable hset
  rw [hmap]
  have hsubset : φ ⁻¹' {z : V d | a < eNorm z} ⊆
      {g : V d | a / Real.sqrt hi < eNorm g} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hg ⊢
    by_contra hnot
    have hle : eNorm g ≤ a / Real.sqrt hi := le_of_not_gt hnot
    have hsqrtpos : 0 < Real.sqrt hi := Real.sqrt_pos.mpr hhi
    have hsqrt_le : Real.sqrt hi * eNorm g ≤ a := by
      calc
        Real.sqrt hi * eNorm g ≤ Real.sqrt hi * (a / Real.sqrt hi) := by
          exact mul_le_mul_of_nonneg_left hle hsqrtpos.le
        _ = a := by field_simp [hsqrtpos.ne']
    have hsqrt_sq : (Real.sqrt hi) ^ 2 = hi := Real.sq_sqrt hhi.le
    have hsq_le : (Real.sqrt hi * eNorm g) ^ 2 ≤ a ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg hsqrtpos.le (eNorm_nonneg g)) hsqrt_le 2
    have hz_sq : eNorm (φ g) ^ 2 ≤ hi * eNorm g ^ 2 := by
      simpa [φ] using noise_qform_le_hi hlo hcov g
    have hz_le_sq : eNorm (φ g) ^ 2 ≤ a ^ 2 := by
      nlinarith
    have haz : a ^ 2 < eNorm (φ g) ^ 2 := by
      nlinarith [eNorm_nonneg (φ g)]
    linarith
  have hmono : stdGauss d (φ ⁻¹' {z : V d | a < eNorm z}) ≤
      stdGauss d {g : V d | a / Real.sqrt hi < eNorm g} := measure_mono hsubset
  have hreal := ENNReal.toReal_mono (measure_ne_top (stdGauss d) _) hmono
  calc
    (stdGauss d (φ ⁻¹' {z : V d | a < eNorm z})).toReal
        ≤ (stdGauss d {g : V d | a / Real.sqrt hi < eNorm g}).toReal := hreal
    _ ≤ (Real.sqrt 2) ^ d * Real.exp (-((a / Real.sqrt hi) ^ 2) / 4) :=
          stdGauss_tail_measure_toReal_le (by positivity)
    _ = (Real.sqrt 2) ^ d * Real.exp (-(a ^ 2) / (4 * hi)) := by
          have hsqrt_sq : (Real.sqrt hi) ^ 2 = hi := Real.sq_sqrt hhi.le
          have harg : -((a / Real.sqrt hi) ^ 2) / 4 = -(a ^ 2) / (4 * hi) := by
            rw [div_pow, hsqrt_sq, neg_div, div_div]
            congr 1
            ring
          rw [harg]

lemma integral_noise_eNorm_sq_tail_le {d : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) (hhi : 0 < hi)
    {a : ℝ} (ha : 0 < a) :
    ∫ z : V d, eNorm z ^ 2 *
        Set.indicator {z : V d | a < eNorm z} (fun _ => (1 : ℝ)) z ∂(noiseLaw cov) ≤
      hi * ((8 / Real.exp 1) * Real.exp (-(a ^ 2) / (8 * hi)) * (Real.sqrt 2) ^ d) := by
  let φ : V d →L[ℝ] V d := mulVecCLM (CFC.sqrt cov)
  let hset : Set (V d) := {z : V d | a < eNorm z}
  have hset_meas : MeasurableSet hset :=
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hleft_meas : Measurable (fun z : V d =>
      eNorm z ^ 2 * Set.indicator hset (fun _ => (1 : ℝ)) z) :=
    (continuous_eNorm.pow 2).measurable.mul (measurable_const.indicator hset_meas)
  let hset2 : Set (V d) := {g : V d | a / Real.sqrt hi < eNorm g}
  have hset2_meas : MeasurableSet hset2 :=
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hrhs_int : Integrable
      (fun g : V d => hi * Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g)
      (stdGauss d) :=
    ((integrable_eNorm_sq_stdGauss (d := d)).indicator hset2_meas).const_mul hi
  have hsubset : φ ⁻¹' hset ⊆ hset2 := by
    intro g hg
    simp only [hset, hset2, Set.mem_preimage, Set.mem_setOf_eq] at hg ⊢
    by_contra hnot
    have hle : eNorm g ≤ a / Real.sqrt hi := le_of_not_gt hnot
    have hsqrtpos : 0 < Real.sqrt hi := Real.sqrt_pos.mpr hhi
    have hsqrt_le : Real.sqrt hi * eNorm g ≤ a := by
      calc
        Real.sqrt hi * eNorm g ≤ Real.sqrt hi * (a / Real.sqrt hi) :=
          mul_le_mul_of_nonneg_left hle hsqrtpos.le
        _ = a := by field_simp [hsqrtpos.ne']
    have hsqrt_sq : (Real.sqrt hi) ^ 2 = hi := Real.sq_sqrt hhi.le
    have hsq_le : (Real.sqrt hi * eNorm g) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hsqrtpos.le (eNorm_nonneg g)) hsqrt_le 2
    have hz_sq : eNorm (φ g) ^ 2 ≤ hi * eNorm g ^ 2 := by
      simpa [φ] using noise_qform_le_hi hlo hcov g
    have haz : a ^ 2 < eNorm (φ g) ^ 2 := by
      nlinarith [eNorm_nonneg (φ g)]
    nlinarith
  have hpoint : ∀ g : V d,
      eNorm (φ g) ^ 2 * Set.indicator hset (fun _ => (1 : ℝ)) (φ g) ≤
        hi * Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g := by
    intro g
    by_cases hg : φ g ∈ hset
    · have hg2 : g ∈ hset2 := hsubset hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg2]
      simpa [φ] using noise_qform_le_hi hlo hcov g
    · rw [Set.indicator_of_notMem hg]
      have hnonneg : 0 ≤ hi * Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g := by
        exact mul_nonneg hhi.le
          (Set.indicator_nonneg (fun x _ => sq_nonneg (eNorm x)) g)
      simpa using hnonneg
  have hint : ∫ z : V d, eNorm z ^ 2 *
        Set.indicator hset (fun _ => (1 : ℝ)) z ∂(noiseLaw cov) =
      ∫ g : V d, eNorm (φ g) ^ 2 *
        Set.indicator hset (fun _ => (1 : ℝ)) (φ g) ∂(stdGauss d) := by
    rw [noiseLaw_map_sqrt]
    exact MeasureTheory.integral_map (μ := stdGauss d) (φ := φ)
      (f := fun z : V d => eNorm z ^ 2 *
        Set.indicator hset (fun _ => (1 : ℝ)) z)
      φ.continuous.measurable.aemeasurable hleft_meas.aestronglyMeasurable
  rw [hint]
  have hmono : ∫ g : V d, eNorm (φ g) ^ 2 *
        Set.indicator hset (fun _ => (1 : ℝ)) (φ g) ∂(stdGauss d) ≤
      ∫ g : V d, hi * Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g
        ∂(stdGauss d) := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun g => by
        exact mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hrhs_int
      (Filter.Eventually.of_forall hpoint)
  calc
    ∫ g : V d, eNorm (φ g) ^ 2 *
        Set.indicator hset (fun _ => (1 : ℝ)) (φ g) ∂(stdGauss d)
        ≤ ∫ g : V d, hi * Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g
            ∂(stdGauss d) := hmono
    _ = hi * ∫ g : V d, Set.indicator hset2 (fun g : V d => eNorm g ^ 2) g
            ∂(stdGauss d) := by rw [MeasureTheory.integral_const_mul]
    _ = hi * ∫ g : V d, eNorm g ^ 2 *
            Set.indicator hset2 (fun _ => (1 : ℝ)) g ∂(stdGauss d) := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          filter_upwards with g
          by_cases hg : g ∈ hset2 <;> simp [hg]
    _ ≤ hi * ((8 / Real.exp 1) * Real.exp (-((a / Real.sqrt hi) ^ 2) / 8) *
            (Real.sqrt 2) ^ d) := by
          exact mul_le_mul_of_nonneg_left
            (integral_eNorm_sq_tail_stdGauss_le (d := d)
              (div_pos ha (Real.sqrt_pos.mpr hhi))) hhi.le
    _ = hi * ((8 / Real.exp 1) * Real.exp (-(a ^ 2) / (8 * hi)) * (Real.sqrt 2) ^ d) := by
          have hsqrt_sq : (Real.sqrt hi) ^ 2 = hi := Real.sq_sqrt hhi.le
          have harg : -((a / Real.sqrt hi) ^ 2) / 8 = -(a ^ 2) / (8 * hi) := by
            rw [div_pow, hsqrt_sq, neg_div, div_div]
            congr 1
            ring
          rw [harg]

noncomputable def saaExpectedGap {d n : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (cov H : Matrix (Fin d) (Fin d) ℝ) (t : V d) : ℝ :=
  saaRisk hΩ hne (support Ω) μ cov n t - (1 / 2 : ℝ) * (cov * H).trace

noncomputable def saaGapIntegrand {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t z : V d) : ℝ :=
  (n : ℝ) *
      (support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z)))) -
    (1 / 2 : ℝ) * qform H z

lemma saaExpectedGap_eq_integral {d n : ℕ} {Ω : Set (V d)} (hn : 0 < n)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (t : V d) :
    saaExpectedGap (n := n) hΩ hne μ cov H t =
      ∫ z : V d, saaGapIntegrand hΩ hne μ H n t z ∂(noiseLaw cov) := by
  classical
  let x : V d := localMean μ n t
  let w : V d → V d := fun z => argmaxPolicy hΩ hne (localMean μ n (t + z))
  have hl_cont : Continuous (fun z : V d => localMean μ n (t + z)) := by
    unfold localMean
    fun_prop
  have hw_meas : Measurable w :=
    (argmaxPolicy_measurable hΩ hne).comp hl_cont.measurable
  have hdot_int : Integrable (fun z : V d => dot x (w z)) (noiseLaw cov) :=
    integrable_dot_comp_of_mem_compact hΩ hne hw_meas
      (fun z => argmaxPolicy_mem hΩ hne _) x
  have hF_int : Integrable (fun z : V d =>
      (n : ℝ) * (support Ω x - dot x (w z))) (noiseLaw cov) := by
    have hconst : Integrable (fun _ : V d => (n : ℝ) * support Ω x) (noiseLaw cov) :=
      integrable_const _
    have h1 : Integrable (fun z : V d => (n : ℝ) * dot x (w z)) (noiseLaw cov) :=
      hdot_int.const_mul _
    simpa [mul_sub] using hconst.sub h1
  have hQ_int : Integrable (fun z : V d => (1 / 2 : ℝ) * qform H z)
      (noiseLaw cov) :=
    (integral_qform_noiseLe hhi hcov H hH).const_mul _
  have hrisk : saaRisk (n := n) hΩ hne (support Ω) μ cov t =
      ∫ z : V d, (n : ℝ) * (support Ω x - dot x (w z)) ∂(noiseLaw cov) := by
    rw [saaRisk_eq_noiseIntegral hn hΩ hne (support Ω) μ cov t]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    rfl
  have htr : (1 / 2 : ℝ) * (cov * H).trace =
      ∫ z : V d, (1 / 2 : ℝ) * qform H z ∂(noiseLaw cov) := by
    rw [← integral_qform_noise cov H (CovClass_isHermitian hcov)
      (CovClass_psd hlo hcov) hH]
    rw [MeasureTheory.integral_const_mul]
  have hsub := MeasureTheory.integral_sub hF_int hQ_int
  rw [saaExpectedGap, hrisk, htr, ← hsub]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  simp [saaGapIntegrand, x, w]

lemma saa_gap_integrand_eq_integral_hess_diff {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z)) :
    saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z =
      ∫ s in (0 : ℝ)..1,
        s * (hessCLM (support Ω) (localMean μ n t + s • localStep n z) z z -
          hessCLM (support Ω) μ z z) := by
  classical
  let f : V d → ℝ := support Ω
  let x : V d := localMean μ n t
  let a : ℝ → ℝ := fun s =>
    s * hessCLM f (x + s • localStep n z) z z
  let b : ℝ → ℝ := fun s => s * hessCLM f μ z z
  have ha_int : IntervalIntegrable a volume (0 : ℝ) 1 := by
    exact (continuousOn_id.mul
      (continuousOn_hessCLM_localStep (f := f) hseg z z)).intervalIntegrable_of_Icc
      (by norm_num)
  have hb_int : IntervalIntegrable b volume (0 : ℝ) 1 := by
    exact (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hconst : (∫ s in (0 : ℝ)..1, s) = (1 / 2 : ℝ) := by
    simp [integral_id]
  have hhalf : (1 / 2 : ℝ) * qform (hessianMatrix (support Ω) μ) z =
      ∫ s in (0 : ℝ)..1, b s := by
    rw [qform_hessianMatrix_eq]
    rw [show (1 / 2 : ℝ) = ∫ s in (0 : ℝ)..1, s by exact hconst.symm]
    rw [intervalIntegral.integral_mul_const]
  have hF := saa_scaledRegret_eq_integral_hess hn hΩ hne μ t z hseg
  have hsub : (∫ s in (0 : ℝ)..1, a s) - (∫ s in (0 : ℝ)..1, b s) =
      ∫ s in (0 : ℝ)..1, a s - b s :=
    (intervalIntegral.integral_sub ha_int hb_int).symm
  rw [saaGapIntegrand]
  change (n : ℝ) *
      (support Ω x - dot x (argmaxPolicy hΩ hne (localMean μ n (t + z)))) -
      (1 / 2 : ℝ) * qform (hessianMatrix (support Ω) μ) z =
    ∫ s in (0 : ℝ)..1,
      s * (hessCLM f (x + s • localStep n z) z z - hessCLM f μ z z)
  rw [hF, hhalf]
  change (∫ s in (0 : ℝ)..1, a s) - (∫ s in (0 : ℝ)..1, b s) =
    ∫ s in (0 : ℝ)..1,
      s * (hessCLM f (x + s • localStep n z) z z - hessCLM f μ z z)
  rw [hsub]
  apply intervalIntegral.integral_congr
  intro s _
  simp [a, b]
  ring

lemma abs_qform_sub_hessian_le {d : ℕ} (f : V d → ℝ) (μ z : V d) (t : V d) :
    |qform (hessianMatrix f z - hessianMatrix f μ) t| ≤
      hessDiffSum f μ z * eNorm t ^ 2 := by
  have h := abs_qform_le (hessianMatrix f z - hessianMatrix f μ)
    (t := t) (M := eNorm t) (by simp [B2])
  simpa [hessDiffSum, Matrix.sub_apply] using h

lemma hessDiffSum_nonneg {d : ℕ} (f : V d → ℝ) (μ z : V d) :
    0 ≤ hessDiffSum f μ z := by
  unfold hessDiffSum
  positivity

lemma abs_qform_hessian_le_sum {d : ℕ} (f : V d → ℝ) (μ z : V d) (t : V d) :
    |qform (hessianMatrix f z) t| ≤
      (∑ i : Fin d, ∑ j : Fin d, |hessianMatrix f z i j|) * eNorm t ^ 2 := by
  have h := abs_qform_le (hessianMatrix f z)
    (t := t) (M := eNorm t) (by simp [B2])
  simpa using h

lemma saa_gap_first_region_abs_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d) {L η : ℝ} (hL : 0 ≤ L) (hz : eNorm z ≤ L)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z))
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hessDiffSum (support Ω) μ (localMean μ n t + s • localStep n z) ≤ η) :
    |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| ≤
      (L ^ 2 / 2) * η := by
  classical
  let f : V d → ℝ := support Ω
  let g : ℝ → ℝ := fun s =>
    s * (hessCLM f (localMean μ n t + s • localStep n z) z z - hessCLM f μ z z)
  have hEq := saa_gap_integrand_eq_integral_hess_diff hn hΩ hne μ t z hseg
  have hg_int : IntervalIntegrable g volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn (fun s : ℝ =>
        hessCLM f (localMean μ n t + s • localStep n z) z z - hessCLM f μ z z)
        (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_hessCLM_localStep (f := f) hseg z z).sub continuousOn_const
    exact (continuousOn_id.mul hcont).intervalIntegrable_of_Icc (by norm_num)
  have habs : |∫ s in (0 : ℝ)..1, g s| ≤ ∫ s in (0 : ℝ)..1, |g s| :=
    intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |g s| ≤ s * (η * L ^ 2) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hq := abs_qform_sub_hessian_le f μ
      (localMean μ n t + s • localStep n z) z
    have hle1 : |g s| = s * |qform (hessianMatrix f
        (localMean μ n t + s • localStep n z) - hessianMatrix f μ) z| := by
      simp only [g]
      rw [← qform_hessianMatrix_eq f (localMean μ n t + s • localStep n z) z,
        ← qform_hessianMatrix_eq f μ z, ← qform_sub]
      rw [abs_mul, abs_of_nonneg hs0]
    have hz_sq : eNorm z ^ 2 ≤ L ^ 2 := by
      rw [sq_le_sq]
      simpa [abs_of_nonneg (eNorm_nonneg z), abs_of_nonneg hL] using hz
    have hdiff := hη s hs
    calc
      |g s| = s * |qform (hessianMatrix f
          (localMean μ n t + s • localStep n z) - hessianMatrix f μ) z| := hle1
      _ ≤ s * (hessDiffSum f μ (localMean μ n t + s • localStep n z) * eNorm z ^ 2) := by
            exact mul_le_mul_of_nonneg_left hq hs0
      _ ≤ s * (η * L ^ 2) := by
            have hnonneg : 0 ≤ η := (hessDiffSum_nonneg f μ _).trans hdiff
            gcongr
  have hint : ∫ s in (0 : ℝ)..1, |g s| ≤ ∫ s in (0 : ℝ)..1, s * (η * L ^ 2) := by
    have hrhs_int : IntervalIntegrable (fun s : ℝ => s * (η * L ^ 2)) volume (0 : ℝ) 1 :=
      (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
    exact intervalIntegral.integral_mono_on (by norm_num) hg_int.abs hrhs_int hpoint
  have hcalc : (∫ s in (0 : ℝ)..1, s * (η * L ^ 2)) = (L ^ 2 / 2) * η := by
    rw [intervalIntegral.integral_mul_const]
    have hc : (∫ s in (0 : ℝ)..1, s) = (1 / 2 : ℝ) := by
      simp [integral_id]
    rw [hc]
    ring
  rw [hEq]
  exact habs.trans (hint.trans_eq hcalc)

/-! ### Norm and Hessian bounds used in the uniform SAA proof -/

lemma eNorm_add_le {d : ℕ} (x y : V d) : eNorm (x + y) ≤ eNorm x + eNorm y := by
  simpa [eNorm, map_add] using norm_add_le (toE x) (toE y)

lemma eNorm_sub_le {d : ℕ} (x y : V d) : eNorm (x - y) ≤ eNorm x + eNorm y := by
  simpa [eNorm, map_sub, norm_neg, add_comm] using norm_add_le (toE x) (-toE y)

lemma abs_dot_le_eNorm_mul_eNorm {d : ℕ} (x y : V d) :
    |dot x y| ≤ eNorm x * eNorm y := by
  have hinner : dot x y = inner ℝ (toE x) (toE y) := by
    rw [dot, EuclideanSpace.inner_eq_star_dotProduct]
    simp [toE, EuclideanSpace.equiv, dotProduct, star_trivial, mul_comm]
  rw [hinner, eNorm, eNorm]
  exact abs_real_inner_le_norm _ _

lemma localMean_sub_eq_localStep {d : ℕ} (μ : V d) (n : ℕ) (t : V d) :
    localMean μ n t - μ = localStep n t := by
  simp [localMean, localStep]

lemma eNorm_localMean_sub {d n : ℕ} (hn : 0 < n) (μ t : V d) :
    eNorm (localMean μ n t - μ) = (Real.sqrt (n : ℝ))⁻¹ * eNorm t := by
  rw [localMean_sub_eq_localStep]
  exact eNorm_localStep hn t

lemma eNorm_localMean_le {d n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    (μ : V d) {t : V d} (ht : t ∈ B2 d M) :
    eNorm (localMean μ n t) ≤ eNorm μ + M / Real.sqrt (n : ℝ) := by
  have hsplit : localMean μ n t = μ + localStep n t := by
    simp [localMean, localStep]
  calc
    eNorm (localMean μ n t) = eNorm (μ + localStep n t) := by rw [hsplit]
    _ ≤ eNorm μ + eNorm (localStep n t) := eNorm_add_le _ _
    _ ≤ eNorm μ + M / Real.sqrt (n : ℝ) := by
          gcongr
          exact eNorm_localStep_le hn hM ht

lemma exists_hessianMatrix_sum_bound_on_ball {d : ℕ} {f : V d → ℝ} {μ : V d} {δ : ℝ}
    (hδ : 0 < δ)
    (hball : ∀ z : V d, dist z μ < δ → ContDiffAt ℝ 2 f z) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : V d, dist z μ ≤ r →
        (∑ i : Fin d, ∑ j : Fin d, |hessianMatrix f z i j|) ≤ C := by
  classical
  let r : ℝ := δ / 2
  have hrpos : 0 < r := by positivity
  let K : Set (V d) := Metric.closedBall μ r
  have hK : IsCompact K := isCompact_closedBall μ r
  let F : V d → ℝ := fun z =>
    ∑ i : Fin d, ∑ j : Fin d, |hessianMatrix f z i j|
  have hFcont : ContinuousOn F K := by
    intro z hz
    have hzδ : dist z μ < δ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [r]; linarith)
    have hcd : ContDiffAt ℝ 2 f z := hball z hzδ
    have hmat : ContinuousAt (fun y : V d => hessianMatrix f y) z :=
      hessianMatrix_continuousAt hcd
    let G : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A =>
      ∑ i : Fin d, ∑ j : Fin d, |A i j|
    have hG : Continuous G := by
      unfold G
      fun_prop
    have hcomp := hG.continuousAt.comp hmat
    exact (by simpa [F, G, Function.comp_def] using hcomp : ContinuousAt F z).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hFcont
  have hμK : μ ∈ K := by simp [K, Metric.mem_closedBall, r, hrpos.le]
  have hFnonneg : ∀ z : V d, 0 ≤ F z := by
    intro z
    unfold F
    positivity
  have hCnonneg : 0 ≤ C := by
    have h := hC μ hμK
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg μ)] at h
    exact (hFnonneg μ).trans h
  refine ⟨r, hrpos, C, hCnonneg, ?_⟩
  intro z hz
  have h := hC z (by simpa [K] using hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg z)] at h
  simpa [F] using h

lemma saa_scaledRegret_abs_le_of_hess_bound {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d) {C : ℝ} (hC : 0 ≤ C)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z))
    (hhess : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin d, ∑ j : Fin d,
        |hessianMatrix (support Ω) (localMean μ n t + s • localStep n z) i j|) ≤ C) :
    |(n : ℝ) * (support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))))| ≤
      C * eNorm z ^ 2 / 2 := by
  classical
  let f : V d → ℝ := support Ω
  let g : ℝ → ℝ := fun s =>
    s * hessCLM f (localMean μ n t + s • localStep n z) z z
  have hEq := saa_scaledRegret_eq_integral_hess hn hΩ hne μ t z hseg
  have hg_cont : ContinuousOn (fun s : ℝ =>
      hessCLM f (localMean μ n t + s • localStep n z) z z) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_hessCLM_localStep (f := f) hseg z z
  have hg_int : IntervalIntegrable g volume (0 : ℝ) 1 :=
    (continuousOn_id.mul hg_cont).intervalIntegrable_of_Icc (by norm_num)
  have hrhs_int : IntervalIntegrable
      (fun s : ℝ => s * (C * eNorm z ^ 2)) volume (0 : ℝ) 1 :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |g s| ≤ s * (C * eNorm z ^ 2) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hq : |hessCLM f (localMean μ n t + s • localStep n z) z z| ≤
        C * eNorm z ^ 2 := by
      rw [← qform_hessianMatrix_eq f (localMean μ n t + s • localStep n z) z]
      exact (abs_qform_hessian_le_sum f μ (localMean μ n t + s • localStep n z) z).trans
        (mul_le_mul_of_nonneg_right (hhess s hs) (sq_nonneg _))
    calc
      |g s| = |s| * |hessCLM f (localMean μ n t + s • localStep n z) z z| := by
        simp [g, abs_mul]
      _ = s * |hessCLM f (localMean μ n t + s • localStep n z) z z| := by
        rw [abs_of_nonneg hs0]
      _ ≤ s * (C * eNorm z ^ 2) := mul_le_mul_of_nonneg_left hq hs0
  have habs : |∫ s in (0 : ℝ)..1, g s| ≤ ∫ s in (0 : ℝ)..1, |g s| :=
    intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have hint : ∫ s in (0 : ℝ)..1, |g s| ≤ ∫ s in (0 : ℝ)..1, s * (C * eNorm z ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hg_int.abs hrhs_int hpoint
  have hcalc : (∫ s in (0 : ℝ)..1, s * (C * eNorm z ^ 2)) = C * eNorm z ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hc : (∫ s in (0 : ℝ)..1, s) = (1 / 2 : ℝ) := by
      simp [integral_id]
    rw [hc]
    ring
  rw [hEq]
  exact habs.trans (hint.trans_eq hcalc)

lemma saa_gap_second_region_abs_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d) {C : ℝ} (hC : 0 ≤ C)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z))
    (hhess : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin d, ∑ j : Fin d,
        |hessianMatrix (support Ω) (localMean μ n t + s • localStep n z) i j|) ≤ C)
    (hHhess : (∑ i : Fin d, ∑ j : Fin d,
      |hessianMatrix (support Ω) μ i j|) ≤ C) :
    |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| ≤
      C * eNorm z ^ 2 := by
  let H := hessianMatrix (support Ω) μ
  have hreg := saa_scaledRegret_abs_le_of_hess_bound hn hΩ hne μ t z hC hseg hhess
  have hq : |qform H z| ≤ C * eNorm z ^ 2 := by
    exact (abs_qform_hessian_le_sum (support Ω) μ μ z).trans
      (mul_le_mul_of_nonneg_right hHhess (sq_nonneg _))
  have hqhalf : |(1 / 2 : ℝ) * qform H z| ≤ (C * eNorm z ^ 2) / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |qform H z| ≤ (1 / 2 : ℝ) * (C * eNorm z ^ 2) := by gcongr
      _ = (C * eNorm z ^ 2) / 2 := by ring
  have hsub : |saaGapIntegrand hΩ hne μ H n t z| ≤
      |(n : ℝ) * (support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))))| +
      |(1 / 2 : ℝ) * qform H z| := by
    unfold saaGapIntegrand
    exact abs_sub _ _
  calc
    |saaGapIntegrand hΩ hne μ H n t z|
        ≤ |(n : ℝ) * (support Ω (localMean μ n t) -
          dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))))| +
          |(1 / 2 : ℝ) * qform H z| := hsub
    _ ≤ (C * eNorm z ^ 2) / 2 + (C * eNorm z ^ 2) / 2 := by
          exact add_le_add (by simpa [H] using hreg) hqhalf
    _ = C * eNorm z ^ 2 := by ring

lemma saa_regret_bounds {d n : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ t z : V d) {RΩ : ℝ} (hRΩ0 : 0 ≤ RΩ) (hRΩ : ∀ w ∈ Ω, eNorm w ≤ RΩ) :
    0 ≤ support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))) ∧
      support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z))) ≤
          2 * RΩ * eNorm (localMean μ n t) := by
  classical
  let y : V d := localMean μ n t
  let y' : V d := localMean μ n (t + z)
  let w₀ : V d := argmaxPolicy hΩ hne y
  let w₁ : V d := argmaxPolicy hΩ hne y'
  have hw₀ : w₀ ∈ Ω := argmaxPolicy_mem hΩ hne y
  have hw₁ : w₁ ∈ Ω := argmaxPolicy_mem hΩ hne y'
  have hmax : dot y w₁ ≤ dot y w₀ := argmaxPolicy_max hΩ hne y hw₁
  have hsupp : dot y w₀ = support Ω y := argmaxPolicy_dot_eq_support hΩ hne y
  have hnonneg : 0 ≤ support Ω y - dot y w₁ := by linarith
  have hEq : support Ω y - dot y w₁ = dot y (w₀ - w₁) := by
    rw [← hsupp, dot_sub_right]
  have hdot : |dot y (w₀ - w₁)| ≤ eNorm y * eNorm (w₀ - w₁) :=
    abs_dot_le_eNorm_mul_eNorm y (w₀ - w₁)
  have hdot_nonneg : 0 ≤ dot y (w₀ - w₁) := by
    rwa [hEq] at hnonneg
  have hwnorm : eNorm (w₀ - w₁) ≤ 2 * RΩ := by
    calc
      eNorm (w₀ - w₁) ≤ eNorm w₀ + eNorm w₁ := eNorm_sub_le w₀ w₁
      _ ≤ RΩ + RΩ := add_le_add (hRΩ w₀ hw₀) (hRΩ w₁ hw₁)
      _ = 2 * RΩ := by ring
  have hle : support Ω y - dot y w₁ ≤ 2 * RΩ * eNorm y := by
    calc
      support Ω y - dot y w₁ = |dot y (w₀ - w₁)| := by
        rw [hEq, abs_of_nonneg hdot_nonneg]
      _ ≤ eNorm y * eNorm (w₀ - w₁) := hdot
      _ ≤ eNorm y * (2 * RΩ) := mul_le_mul_of_nonneg_left hwnorm (eNorm_nonneg y)
      _ = 2 * RΩ * eNorm y := by ring
  simpa [y, y', w₀, w₁] using And.intro hnonneg hle

lemma saa_gap_first_region_uniform {d : ℕ} {Ω : Set (V d)}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ B2 d M, ∀ z : V d, eNorm z ≤ L →
      |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| ≤ ε := by
  classical
  obtain ⟨δ₀, hδ₀pos, hδ₀ball⟩ := Metric.eventually_nhds_iff.mp hsmooth
  have hfμ : ContDiffAt ℝ 2 (support Ω) μ := hsmooth.self_of_nhds
  have hdiff_cont : ContinuousAt (fun z : V d => hessDiffSum (support Ω) μ z) μ :=
    hessDiffSum_continuousAt hfμ
  have hdiff_tendsto : Tendsto (fun z : V d => hessDiffSum (support Ω) μ z) (𝓝 μ) (𝓝 0) := by
    simpa [ContinuousAt, hessDiffSum_self] using hdiff_cont
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  intro ε hε
  let η : ℝ := (2 * ε) / (L ^ 2 + 2)
  have hdenpos : 0 < L ^ 2 + 2 := by positivity
  have hηpos : 0 < η := by positivity
  have hdiff_ev : ∀ᶠ z in 𝓝 μ, hessDiffSum (support Ω) μ z < η :=
    hdiff_tendsto.eventually (Iio_mem_nhds hηpos)
  obtain ⟨ηr, hηrpos, hηrball⟩ := Metric.eventually_nhds_iff.mp hdiff_ev
  let ρ : ℝ := min δ₀ ηr
  have hρpos : 0 < ρ := lt_min hδ₀pos hηrpos
  have hlim : Tendsto (fun n : ℕ => (M + L) * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (M + L)
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, (M + L) * (Real.sqrt (n : ℝ))⁻¹ < ρ :=
    hlim.eventually (Iio_mem_nhds hρpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall_ev
  refine ⟨N + 1, ?_⟩
  intro n hn t ht z hz
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) hn
  have hnN : N ≤ n := le_trans (Nat.le_succ N) hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
  have hρn : (M + L) * (Real.sqrt (n : ℝ))⁻¹ < ρ := hN n hnN
  have hestep : eNorm (localStep n t) ≤ M / Real.sqrt (n : ℝ) :=
    eNorm_localStep_le hnpos hM ht
  have hezstep : eNorm (localStep n z) ≤ L / Real.sqrt (n : ℝ) := by
    calc
      eNorm (localStep n z) = (Real.sqrt (n : ℝ))⁻¹ * eNorm z := eNorm_localStep hnpos z
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * L := by
            exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hsqrt.le)
      _ = L / Real.sqrt (n : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  have hseg_dist : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dist (localMean μ n t + s • localStep n z) μ < ρ := by
    intro s hs
    have hpoint_sub : localMean μ n t + s • localStep n z - μ =
        localStep n t + s • localStep n z := by
      have hlm : localMean μ n t = μ + localStep n t := by
        simp [localMean, localStep]
      rw [hlm, add_assoc, add_sub_cancel_left]
    have hnear : eNorm (localMean μ n t + s • localStep n z - μ) < ρ := by
      rw [hpoint_sub]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hsmul : eNorm (s • localStep n z) ≤ L / Real.sqrt (n : ℝ) := by
        have heq : eNorm (s • localStep n z) = |s| * eNorm (localStep n z) := by
          simp [eNorm, map_smul, norm_smul, Real.norm_eq_abs]
        calc
          eNorm (s • localStep n z) = |s| * eNorm (localStep n z) := heq
          _ ≤ 1 * (L / Real.sqrt (n : ℝ)) := by
                exact mul_le_mul hsabs hezstep (eNorm_nonneg _) zero_le_one
          _ = L / Real.sqrt (n : ℝ) := by ring
      calc
        eNorm (localStep n t + s • localStep n z)
            ≤ eNorm (localStep n t) + eNorm (s • localStep n z) := eNorm_add_le _ _
        _ ≤ M / Real.sqrt (n : ℝ) + L / Real.sqrt (n : ℝ) := add_le_add hestep hsmul
        _ = (M + L) * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
        _ < ρ := hρn
    calc
      dist (localMean μ n t + s • localStep n z) μ
          = ‖localMean μ n t + s • localStep n z - μ‖ := dist_eq_norm _ _
      _ ≤ eNorm (localMean μ n t + s • localStep n z - μ) := norm_le_eNorm _
      _ < ρ := hnear
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z) := by
    intro s hs
    have hdistδ₀ : dist (localMean μ n t + s • localStep n z) μ < δ₀ :=
      (hseg_dist s hs).trans_le (min_le_left _ _)
    exact hδ₀ball hdistδ₀
  have hη : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hessDiffSum (support Ω) μ (localMean μ n t + s • localStep n z) ≤ η := by
    intro s hs
    have hdistη : dist (localMean μ n t + s • localStep n z) μ < ηr :=
      (hseg_dist s hs).trans_le (min_le_right _ _)
    exact le_of_lt (hηrball hdistη)
  have hfirst := saa_gap_first_region_abs_le hnpos hΩ hne μ t z hL hz hseg hη
  have hcalc : (L ^ 2 / 2) * η = (L ^ 2 / (L ^ 2 + 2)) * ε := by
    dsimp [η]
    field_simp [hdenpos.ne']
  have hratio : L ^ 2 / (L ^ 2 + 2) < 1 := by
    rw [div_lt_one hdenpos]
    linarith [sq_nonneg L]
  calc
    |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z|
        ≤ (L ^ 2 / 2) * η := hfirst
    _ = (L ^ 2 / (L ^ 2 + 2)) * ε := hcalc
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hratio.le hε.le
    _ = ε := by ring

lemma integrable_saaGapIntegrand {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d)
    {lo hi : ℝ} (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (t : V d) :
    Integrable (fun z : V d => saaGapIntegrand hΩ hne μ H n t z) (noiseLaw cov) := by
  classical
  let x : V d := localMean μ n t
  let w : V d → V d := fun z => argmaxPolicy hΩ hne (localMean μ n (t + z))
  have hl_cont : Continuous (fun z : V d => localMean μ n (t + z)) := by
    unfold localMean
    fun_prop
  have hw_meas : Measurable w :=
    (argmaxPolicy_measurable hΩ hne).comp hl_cont.measurable
  have hdot_int : Integrable (fun z : V d => dot x (w z)) (noiseLaw cov) :=
    integrable_dot_comp_of_mem_compact hΩ hne hw_meas
      (fun z => argmaxPolicy_mem hΩ hne _) x
  have hF_int : Integrable (fun z : V d =>
      (n : ℝ) * (support Ω x - dot x (w z))) (noiseLaw cov) := by
    have hconst : Integrable (fun _ : V d => (n : ℝ) * support Ω x) (noiseLaw cov) :=
      integrable_const _
    have h1 : Integrable (fun z : V d => (n : ℝ) * dot x (w z)) (noiseLaw cov) :=
      hdot_int.const_mul _
    simpa [mul_sub] using hconst.sub h1
  have hQ_int : Integrable (fun z : V d => (1 / 2 : ℝ) * qform H z) (noiseLaw cov) :=
    (integral_qform_noiseLe hhi hcov H hH).const_mul _
  have hsub := hF_int.sub hQ_int
  simpa [saaGapIntegrand, x, w] using hsub

lemma integrable_mul_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {A : Set α} (hA : MeasurableSet A) :
    Integrable (fun x => f x * Set.indicator A (fun _ => (1 : ℝ)) x) μ := by
  have hi : Integrable (A.indicator f) μ := hf.indicator hA
  refine hi.congr ?_
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

lemma abs_integral_le_sum_region_integrals {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ)
    {A B C : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hcover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    |∫ x, g x ∂μ| ≤
      ∫ x, |g x| * Set.indicator A (fun _ => (1 : ℝ)) x ∂μ +
      ∫ x, |g x| * Set.indicator B (fun _ => (1 : ℝ)) x ∂μ +
      ∫ x, |g x| * Set.indicator C (fun _ => (1 : ℝ)) x ∂μ := by
  classical
  let IA : α → ℝ := fun x => Set.indicator A (fun _ => (1 : ℝ)) x
  let IB : α → ℝ := fun x => Set.indicator B (fun _ => (1 : ℝ)) x
  let IC : α → ℝ := fun x => Set.indicator C (fun _ => (1 : ℝ)) x
  have hgA : Integrable (fun x => g x * IA x) μ := integrable_mul_indicator_one hg hA
  have hgB : Integrable (fun x => g x * IB x) μ := integrable_mul_indicator_one hg hB
  have hgC : Integrable (fun x => g x * IC x) μ := integrable_mul_indicator_one hg hC
  have hAB_int : Integrable (fun x => g x * IA x + g x * IB x) μ := hgA.add hgB
  have hcomb : (fun x => (g x * IA x + g x * IB x) + g x * IC x) = fun x => g x := by
    funext x
    rcases hcover x with hxA | hxB | hxC
    · have hxB' : x ∉ B := Set.disjoint_left.mp hAB hxA
      have hxC' : x ∉ C := Set.disjoint_left.mp hAC hxA
      simp [IA, IB, IC, hxA, hxB', hxC']
    · have hxA' : x ∉ A := Set.disjoint_right.mp hAB hxB
      have hxC' : x ∉ C := Set.disjoint_left.mp hBC hxB
      simp [IA, IB, IC, hxA', hxB, hxC']
    · have hxA' : x ∉ A := Set.disjoint_right.mp hAC hxC
      have hxB' : x ∉ B := Set.disjoint_right.mp hBC hxC
      simp [IA, IB, IC, hxA', hxB', hxC]
  have hIntegral : ∫ x, g x ∂μ =
      (∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ) + (∫ x, g x * IC x ∂μ) := by
    rw [← hcomb]
    rw [MeasureTheory.integral_add hAB_int hgC, MeasureTheory.integral_add hgA hgB]
  have h1 : |(∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ)| ≤
      |∫ x, g x * IA x ∂μ| + |∫ x, g x * IB x ∂μ| := abs_add_le _ _
  have h2 : |(∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ) +
      (∫ x, g x * IC x ∂μ)| ≤
      |(∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ)| +
        |∫ x, g x * IC x ∂μ| := abs_add_le _ _
  have hIA_abs : |∫ x, g x * IA x ∂μ| ≤
      ∫ x, |g x| * Set.indicator A (fun _ => (1 : ℝ)) x ∂μ := by
    have habsA_int : Integrable
        (fun x => |g x| * Set.indicator A (fun _ => (1 : ℝ)) x) μ :=
      integrable_mul_indicator_one hg.abs hA
    refine (abs_integral_le_integral_abs (μ := μ) (f := fun x => g x * IA x)).trans ?_
    apply MeasureTheory.integral_mono hgA.abs habsA_int
    intro x
    by_cases hx : x ∈ A <;> simp [IA, hx, abs_mul]
  have hIB_abs : |∫ x, g x * IB x ∂μ| ≤
      ∫ x, |g x| * Set.indicator B (fun _ => (1 : ℝ)) x ∂μ := by
    have habsB_int : Integrable
        (fun x => |g x| * Set.indicator B (fun _ => (1 : ℝ)) x) μ :=
      integrable_mul_indicator_one hg.abs hB
    refine (abs_integral_le_integral_abs (μ := μ) (f := fun x => g x * IB x)).trans ?_
    apply MeasureTheory.integral_mono hgB.abs habsB_int
    intro x
    by_cases hx : x ∈ B <;> simp [IB, hx, abs_mul]
  have hIC_abs : |∫ x, g x * IC x ∂μ| ≤
      ∫ x, |g x| * Set.indicator C (fun _ => (1 : ℝ)) x ∂μ := by
    have habsC_int : Integrable
        (fun x => |g x| * Set.indicator C (fun _ => (1 : ℝ)) x) μ :=
      integrable_mul_indicator_one hg.abs hC
    refine (abs_integral_le_integral_abs (μ := μ) (f := fun x => g x * IC x)).trans ?_
    apply MeasureTheory.integral_mono hgC.abs habsC_int
    intro x
    by_cases hx : x ∈ C <;> simp [IC, hx, abs_mul]
  calc
    |∫ x, g x ∂μ|
        = |(∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ) +
            (∫ x, g x * IC x ∂μ)| := by rw [hIntegral]
    _ ≤ |(∫ x, g x * IA x ∂μ) + (∫ x, g x * IB x ∂μ)| +
          |∫ x, g x * IC x ∂μ| := h2
    _ ≤ (|∫ x, g x * IA x ∂μ| + |∫ x, g x * IB x ∂μ|) +
          |∫ x, g x * IC x ∂μ| := by linarith [h1]
    _ ≤ (∫ x, |g x| * Set.indicator A (fun _ => (1 : ℝ)) x ∂μ +
          ∫ x, |g x| * Set.indicator B (fun _ => (1 : ℝ)) x ∂μ) +
          ∫ x, |g x| * Set.indicator C (fun _ => (1 : ℝ)) x ∂μ := by
            exact add_le_add (add_le_add hIA_abs hIB_abs) hIC_abs

noncomputable def saaGapRegion1 {d : ℕ} (L : ℝ) : Set (V d) :=
  {z : V d | eNorm z ≤ L}

noncomputable def saaGapRegion2 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) : Set (V d) :=
  {z : V d | L < eNorm z ∧ eNorm (localMean μ n (t + z) - μ) ≤ r}

noncomputable def saaGapRegion3 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) : Set (V d) :=
  {z : V d | L < eNorm z ∧ r < eNorm (localMean μ n (t + z) - μ)}

lemma measurableSet_saaGapRegion1 {d : ℕ} (L : ℝ) :
    MeasurableSet (saaGapRegion1 (d := d) L) :=
  measurableSet_le continuous_eNorm.measurable measurable_const

lemma continuous_eNorm_localMean_shift {d : ℕ} (μ : V d) (n : ℕ) (t : V d) :
    Continuous (fun z : V d => eNorm (localMean μ n (t + z) - μ)) := by
  have h : Continuous (fun z : V d => localMean μ n (t + z) - μ) := by
    unfold localMean
    fun_prop
  exact continuous_eNorm.comp h

lemma measurableSet_saaGapRegion2 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    MeasurableSet (saaGapRegion2 (d := d) μ n t L r) := by
  have hcont := continuous_eNorm_localMean_shift (d := d) μ n t
  exact (measurableSet_lt measurable_const continuous_eNorm.measurable).inter
    (measurableSet_le hcont.measurable measurable_const)

lemma measurableSet_saaGapRegion3 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    MeasurableSet (saaGapRegion3 (d := d) μ n t L r) := by
  have hcont := continuous_eNorm_localMean_shift (d := d) μ n t
  exact (measurableSet_lt measurable_const continuous_eNorm.measurable).inter
    (measurableSet_lt measurable_const hcont.measurable)

lemma disjoint_saaGapRegion1_region2 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    Disjoint (saaGapRegion1 (d := d) L) (saaGapRegion2 (d := d) μ n t L r) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  exact (not_lt_of_ge hz1) hz2.1

lemma disjoint_saaGapRegion1_region3 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    Disjoint (saaGapRegion1 (d := d) L) (saaGapRegion3 (d := d) μ n t L r) := by
  rw [Set.disjoint_left]
  intro z hz1 hz3
  exact (not_lt_of_ge hz1) hz3.1

lemma disjoint_saaGapRegion2_region3 {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    Disjoint (saaGapRegion2 (d := d) μ n t L r) (saaGapRegion3 (d := d) μ n t L r) := by
  rw [Set.disjoint_left]
  intro z hz2 hz3
  exact (not_lt_of_ge hz2.2) hz3.2

lemma cover_saaGapRegions {d : ℕ} (μ : V d) (n : ℕ) (t : V d) (L r : ℝ) :
    ∀ z : V d, z ∈ saaGapRegion1 (d := d) L ∨
      z ∈ saaGapRegion2 (d := d) μ n t L r ∨
      z ∈ saaGapRegion3 (d := d) μ n t L r := by
  intro z
  by_cases hL : eNorm z ≤ L
  · exact Or.inl hL
  · have hLz : L < eNorm z := lt_of_not_ge hL
    by_cases hr : eNorm (localMean μ n (t + z) - μ) ≤ r
    · exact Or.inr (Or.inl ⟨hLz, hr⟩)
    · exact Or.inr (Or.inr ⟨hLz, lt_of_not_ge hr⟩)

lemma integrable_eNorm_sq_noise {d : ℕ} {lo hi : ℝ} (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) :
    Integrable (fun z : V d => eNorm z ^ 2) (noiseLaw cov) := by
  have hq := integral_qform_noiseLe hhi hcov (1 : Matrix (Fin d) (Fin d) ℝ)
    Matrix.isHermitian_one
  have hfun : (fun z : V d => qform (1 : Matrix (Fin d) (Fin d) ℝ) z) =
      fun z : V d => eNorm z ^ 2 := by
    funext z
    rw [eNorm_sq]
    simp [qform, dot, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rwa [hfun] at hq

lemma eNorm_tail_of_localMean_gt {d n : ℕ} (hn : 0 < n) {M r : ℝ} {μ t z : V d}
    (ht : t ∈ B2 d M) (hMsmall : M ≤ r * Real.sqrt (n : ℝ) / 2)
    (hy : r < eNorm (localMean μ n (t + z) - μ)) :
    r * Real.sqrt (n : ℝ) / 2 < eNorm z := by
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hyt : r < (Real.sqrt (n : ℝ))⁻¹ * eNorm (t + z) := by
    simpa [eNorm_localMean_sub hn μ (t + z)] using hy
  have hmul : r * Real.sqrt (n : ℝ) < eNorm (t + z) := by
    have h1 : r * Real.sqrt (n : ℝ) < ((Real.sqrt (n : ℝ))⁻¹ * eNorm (t + z)) *
        Real.sqrt (n : ℝ) := by
      exact mul_lt_mul_of_pos_right hyt hsqrt
    have hsimp : ((Real.sqrt (n : ℝ))⁻¹ * eNorm (t + z)) * Real.sqrt (n : ℝ) =
        eNorm (t + z) := by
      field_simp [hsqrt.ne']
    linarith
  have htri : eNorm (t + z) ≤ eNorm t + eNorm z := eNorm_add_le t z
  have htM : eNorm t ≤ M := ht
  have hhalf : r * Real.sqrt (n : ℝ) / 2 ≤ r * Real.sqrt (n : ℝ) - M := by
    linarith
  linarith

lemma saa_gap_second_region_integral_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) {M L r C : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hC : 0 ≤ C)
    {t : V d} (ht : t ∈ B2 d M)
    (hxsmall : M / Real.sqrt (n : ℝ) ≤ r)
    (hsmooth_r : ∀ y : V d, dist y μ ≤ r → ContDiffAt ℝ 2 (support Ω) y)
    (hhessC : ∀ y : V d, dist y μ ≤ r →
      (∑ i : Fin d, ∑ j : Fin d, |hessianMatrix (support Ω) y i j|) ≤ C)
    (hHherm : (hessianMatrix (support Ω) μ).IsHermitian)
    {lo hi : ℝ} (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) :
    ∫ z : V d, |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| *
        Set.indicator (saaGapRegion2 (d := d) μ n t L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov) ≤
      C * (∫ z : V d, eNorm z ^ 2 *
        Set.indicator {z : V d | L < eNorm z} (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov)) := by
  classical
  have hM : 0 ≤ M := (eNorm_nonneg t).trans ht
  let H : Matrix (Fin d) (Fin d) ℝ := hessianMatrix (support Ω) μ
  let B : Set (V d) := saaGapRegion2 (d := d) μ n t L r
  let T : Set (V d) := {z : V d | L < eNorm z}
  have hBmeas : MeasurableSet B := measurableSet_saaGapRegion2 μ n t L r
  have hTmeas : MeasurableSet T := measurableSet_lt measurable_const continuous_eNorm.measurable
  have hg_int := integrable_saaGapIntegrand hn hΩ hne μ hhi hcov H hHherm t
  have hlhs_int : Integrable (fun z : V d =>
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator B (fun _ => (1 : ℝ)) z)
      (noiseLaw cov) :=
    integrable_mul_indicator_one hg_int.abs hBmeas
  have hrhs_int : Integrable (fun z : V d => eNorm z ^ 2 *
      Set.indicator T (fun _ => (1 : ℝ)) z) (noiseLaw cov) := by
    have hbase := integrable_eNorm_sq_noise hhi hcov
    have hi := hbase.indicator hTmeas
    refine hi.congr ?_
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ T <;> simp [hz]
  have hrhs_scaled_int : Integrable (fun z : V d =>
      C * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z)) (noiseLaw cov) :=
    hrhs_int.const_mul C
  have hpoint : ∀ z : V d,
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator B (fun _ => (1 : ℝ)) z ≤
        C * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z) := by
    intro z
    by_cases hzB : z ∈ B
    · have hzL : L < eNorm z := hzB.1
      have hzT : z ∈ T := hzL
      rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzT]
      have hx_e : eNorm (localMean μ n t - μ) ≤ r := by
        rw [localMean_sub_eq_localStep]
        exact (eNorm_localStep_le hn hM ht).trans hxsmall
      let x : V d := localMean μ n t
      let y : V d := localMean μ n (t + z)
      have hxball : dist x μ ≤ r := by
        rw [dist_eq_norm]
        exact (norm_le_eNorm _).trans hx_e
      have hyball : dist y μ ≤ r := by
        rw [dist_eq_norm]
        exact (norm_le_eNorm _).trans hzB.2
      have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          dist (x + s • localStep n z) μ ≤ r := by
        intro s hs
        have hp_eq : x + s • localStep n z = (1 - s) • x + s • y := by
          have hy_eq : y = x + localStep n z := by
            simpa [x, y] using (localMean_add_localStep (n := n) μ t z).symm
          rw [hy_eq]
          module
        have hba : 0 ≤ 1 - s := by linarith [hs.2]
        have hcomb := (convex_closedBall μ r) hxball hyball hba hs.1 (by ring)
        rw [hp_eq]
        simpa [Metric.mem_closedBall] using hcomb
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ContDiffAt ℝ 2 (support Ω) (localMean μ n t + s • localStep n z) := by
        intro s hs
        simpa [x] using hsmooth_r (x + s • localStep n z) (hseg_mem s hs)
      have hhess : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∑ i : Fin d, ∑ j : Fin d,
            |hessianMatrix (support Ω) (localMean μ n t + s • localStep n z) i j|) ≤ C := by
        intro s hs
        simpa [x] using hhessC (x + s • localStep n z) (hseg_mem s hs)
      have hHhess : (∑ i : Fin d, ∑ j : Fin d,
          |hessianMatrix (support Ω) μ i j|) ≤ C := by
        exact hhessC μ (by simpa using hr)
      have hsecond := saa_gap_second_region_abs_le hn hΩ hne μ t z hC hseg hhess hHhess
      simpa [H] using hsecond
    · rw [Set.indicator_of_notMem hzB]
      have hnonneg : 0 ≤ C * (eNorm z ^ 2 *
          Set.indicator T (fun _ => (1 : ℝ)) z) := by
        exact mul_nonneg hC (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) z))
      simpa using hnonneg
  calc
    ∫ z : V d, |saaGapIntegrand hΩ hne μ H n t z| *
        Set.indicator B (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)
        ≤ ∫ z : V d, C * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z)
            ∂(noiseLaw cov) :=
          MeasureTheory.integral_mono hlhs_int hrhs_scaled_int hpoint
    _ = C * (∫ z : V d, eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z
            ∂(noiseLaw cov)) := by
          rw [MeasureTheory.integral_const_mul]

lemma saa_gap_third_region_integral_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) {M L r C RΩ : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hC : 0 ≤ C)
    (hRΩ0 : 0 ≤ RΩ) (hRΩ : ∀ w ∈ Ω, eNorm w ≤ RΩ)
    {t : V d} (ht : t ∈ B2 d M)
    (hMsmall : M ≤ r * Real.sqrt (n : ℝ) / 2)
    (hhessC : (∑ i : Fin d, ∑ j : Fin d,
      |hessianMatrix (support Ω) μ i j|) ≤ C)
    (hHherm : (hessianMatrix (support Ω) μ).IsHermitian)
    {lo hi : ℝ} (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) :
    let a : ℝ := r * Real.sqrt (n : ℝ) / 2
    let T : Set (V d) := {z : V d | a < eNorm z}
    (∫ z : V d, |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| *
        Set.indicator (saaGapRegion3 (d := d) μ n t L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov)) ≤
      (2 * RΩ * (eNorm μ + M) * (n : ℝ)) * (noiseLaw cov T).toReal +
        (C / 2) * (∫ z : V d, eNorm z ^ 2 *
          Set.indicator T (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) := by
  classical
  intro a T
  have hM0 : 0 ≤ M := (eNorm_nonneg t).trans ht
  have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos hr hsqrtpos) (by norm_num)
  let H : Matrix (Fin d) (Fin d) ℝ := hessianMatrix (support Ω) μ
  let R3 : Set (V d) := saaGapRegion3 (d := d) μ n t L r
  have hR3_meas : MeasurableSet R3 := measurableSet_saaGapRegion3 μ n t L r
  have hT_meas : MeasurableSet T :=
    measurableSet_lt measurable_const continuous_eNorm.measurable
  have hg_int := integrable_saaGapIntegrand hn hΩ hne μ hhi hcov H hHherm t
  have hlhs_int : Integrable (fun z : V d =>
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator R3 (fun _ => (1 : ℝ)) z)
      (noiseLaw cov) :=
    integrable_mul_indicator_one hg_int.abs hR3_meas
  have hbase := integrable_eNorm_sq_noise hhi hcov
  have htailMoment_int : Integrable (fun z : V d =>
      eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z) (noiseLaw cov) := by
    have hi_int := hbase.indicator hT_meas
    refine hi_int.congr ?_
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ T <;> simp [hz]
  let Acoef : ℝ := 2 * RΩ * (eNorm μ + M) * (n : ℝ)
  have hconst_ind_int : Integrable (fun z : V d =>
      Acoef * Set.indicator T (fun _ => (1 : ℝ)) z) (noiseLaw cov) := by
    have hc : Integrable (fun _ : V d => Acoef) (noiseLaw cov) := integrable_const _
    have hi_int := hc.indicator hT_meas
    refine hi_int.congr ?_
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ T <;> simp [hz]
  have hq_ind_int : Integrable (fun z : V d =>
      (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z))
      (noiseLaw cov) := htailMoment_int.const_mul (C / 2)
  have hrhs_int : Integrable (fun z : V d =>
      Acoef * Set.indicator T (fun _ => (1 : ℝ)) z +
        (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z))
      (noiseLaw cov) := hconst_ind_int.add hq_ind_int
  have hpoint : ∀ z : V d,
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator R3 (fun _ => (1 : ℝ)) z ≤
        Acoef * Set.indicator T (fun _ => (1 : ℝ)) z +
          (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z) := by
    intro z
    by_cases hzR : z ∈ R3
    · have hztail : z ∈ T :=
        eNorm_tail_of_localMean_gt hn ht hMsmall hzR.2
      rw [Set.indicator_of_mem hzR, Set.indicator_of_mem hztail]
      have hreg := saa_regret_bounds (n := n) hΩ hne μ t z hRΩ0 hRΩ
      let R : ℝ := support Ω (localMean μ n t) -
        dot (localMean μ n t) (argmaxPolicy hΩ hne (localMean μ n (t + z)))
      have hRnn : 0 ≤ R := hreg.1
      have hRle : R ≤ 2 * RΩ * eNorm (localMean μ n t) := hreg.2
      have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast hn
      have hMdiv : M / Real.sqrt (n : ℝ) ≤ M := by
        have hmleq : M ≤ M * Real.sqrt (n : ℝ) :=
          le_mul_of_one_le_right hM0 hsqrt_ge_one
        rw [div_le_iff₀ hsqrtpos]
        simpa [mul_comm] using hmleq
      have hmun : eNorm (localMean μ n t) ≤ eNorm μ + M :=
        by linarith [eNorm_localMean_le hn hM0 μ ht, hMdiv]
      have hnR_abs : |(n : ℝ) * R| ≤ Acoef := by
        have habs : |(n : ℝ) * R| = (n : ℝ) * R := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hRnn]
        rw [habs]
        calc
          (n : ℝ) * R ≤ (n : ℝ) * (2 * RΩ * eNorm (localMean μ n t)) :=
            mul_le_mul_of_nonneg_left hRle (Nat.cast_nonneg n)
          _ ≤ (n : ℝ) * (2 * RΩ * (eNorm μ + M)) := by
                gcongr
          _ = Acoef := by dsimp [Acoef]; ring
      have hq_abs : |(1 / 2 : ℝ) * qform H z| ≤ (C / 2) * eNorm z ^ 2 := by
        have hq : |qform H z| ≤ C * eNorm z ^ 2 := by
          exact (abs_qform_hessian_le_sum (support Ω) μ μ z).trans
            (mul_le_mul_of_nonneg_right hhessC (sq_nonneg _))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc
          (1 / 2 : ℝ) * |qform H z| ≤ (1 / 2 : ℝ) * (C * eNorm z ^ 2) := by gcongr
          _ = (C / 2) * eNorm z ^ 2 := by ring
      have hsplit : |saaGapIntegrand hΩ hne μ H n t z| ≤
          |(n : ℝ) * R| + |(1 / 2 : ℝ) * qform H z| := by
        unfold saaGapIntegrand
        exact abs_sub _ _
      have hmain := hsplit.trans (add_le_add hnR_abs hq_abs)
      simpa using hmain
    · rw [Set.indicator_of_notMem hzR]
      have hnonneg : 0 ≤ Acoef * Set.indicator T (fun _ => (1 : ℝ)) z +
          (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z) := by
        have hA0 : 0 ≤ Acoef := by
          dsimp [Acoef]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hRΩ0)
              (add_nonneg (eNorm_nonneg μ) hM0)) (Nat.cast_nonneg n)
        have h1 : 0 ≤ Acoef * Set.indicator T (fun _ => (1 : ℝ)) z :=
          mul_nonneg hA0 (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
        have h2 : 0 ≤ (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z) :=
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) z))
        linarith
      simpa using hnonneg
  have hint := MeasureTheory.integral_mono hlhs_int hrhs_int hpoint
  have hsplit_int : ∫ z : V d,
      (Acoef * Set.indicator T (fun _ => (1 : ℝ)) z +
        (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z))
        ∂(noiseLaw cov) =
      (∫ z : V d, Acoef * Set.indicator T (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) +
        (∫ z : V d, (C / 2) * (eNorm z ^ 2 *
          Set.indicator T (fun _ => (1 : ℝ)) z) ∂(noiseLaw cov)) :=
    MeasureTheory.integral_add hconst_ind_int hq_ind_int
  have hfirst : ∫ z : V d, Acoef * Set.indicator T (fun _ => (1 : ℝ)) z
      ∂(noiseLaw cov) = Acoef * (noiseLaw cov T).toReal := by
    have hfun : (fun z : V d => Acoef * Set.indicator T (fun _ => (1 : ℝ)) z) =
        Set.indicator T (fun _ => Acoef) := by
      funext z
      by_cases hz : z ∈ T <;> simp [hz]
    rw [hfun, MeasureTheory.integral_indicator_const Acoef hT_meas]
    simp [smul_eq_mul, Measure.real_def, mul_comm]
  have hsecond : ∫ z : V d, (C / 2) * (eNorm z ^ 2 *
      Set.indicator T (fun _ => (1 : ℝ)) z) ∂(noiseLaw cov) =
      (C / 2) * (∫ z : V d, eNorm z ^ 2 *
        Set.indicator T (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) := by
    rw [MeasureTheory.integral_const_mul]
  calc
    ∫ z : V d, |saaGapIntegrand hΩ hne μ H n t z| *
        Set.indicator R3 (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)
        ≤ ∫ z : V d, (Acoef * Set.indicator T (fun _ => (1 : ℝ)) z +
            (C / 2) * (eNorm z ^ 2 * Set.indicator T (fun _ => (1 : ℝ)) z))
            ∂(noiseLaw cov) := hint
    _ = Acoef * (noiseLaw cov T).toReal +
        (C / 2) * (∫ z : V d, eNorm z ^ 2 *
          Set.indicator T (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) := by
          rw [hsplit_int, hfirst, hsecond]

lemma tendsto_exp_neg_nat_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have harg : Tendsto (fun n : ℕ => -c * (n : ℝ)) atTop atBot :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  exact Real.tendsto_exp_atBot.comp harg

lemma tendsto_nat_mul_exp_neg_nat_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have harg : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  have hcomp := hpow.comp harg
  have hscaled : Tendsto (fun n : ℕ => (1 / c) *
      ((c * (n : ℝ)) ^ 1 * Real.exp (-(c * (n : ℝ))))) atTop (𝓝 0) := by
    simpa using hcomp.const_mul (1 / c)
  refine hscaled.congr' ?_
  filter_upwards with n
  field_simp [hc.ne']

lemma tendsto_const_mul_nat_exp_neg_nat_mul_atTop {A c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => A * ((n : ℝ) * Real.exp (-c * (n : ℝ)))) atTop (𝓝 0) :=
  by simpa using (tendsto_nat_mul_exp_neg_nat_mul_atTop hc).const_mul A

lemma tendsto_const_mul_exp_neg_nat_mul_atTop {A c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => A * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) :=
  by simpa using (tendsto_exp_neg_nat_mul_atTop hc).const_mul A

lemma tendsto_exp_neg_sq_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / c)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => (-(1 / c)) * x ^ 2) atTop atBot :=
    Filter.tendsto_neg_const_mul_pow_atTop (n := 2) (by norm_num)
      (by
        have hc' : 0 < 1 / c := by positivity
        linarith)
  have hexp := Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr' ?_
  filter_upwards with x
  change Real.exp ((-(1 / c)) * x ^ 2) = Real.exp (-(x ^ 2) / c)
  rw [show (-(1 / c)) * x ^ 2 = -(x ^ 2) / c by
    rw [neg_div, div_eq_mul_inv]
    ring]

lemma covClass_nonempty {d : ℕ} {lo hi : ℝ} (hle : lo ≤ hi) :
    (CovClass (d := d) lo hi).Nonempty := by
  refine ⟨hi • (1 : Matrix (Fin d) (Fin d) ℝ), ?_, ?_⟩
  · simp [Matrix.IsHermitian]
  · intro x
    have hq : qform (hi • (1 : Matrix (Fin d) (Fin d) ℝ)) x = hi * dot x x := by
      rw [qform, Matrix.smul_mulVec, Matrix.one_mulVec, dot_smul_right]
    rw [hq]
    constructor <;> nlinarith [dot_self_nonneg x]

lemma two_iSup_nonneg_and_le {ι κ : Type*} [Nonempty ι] [Nonempty κ]
    (f : ι → κ → ℝ) {B : ℝ} (h0 : ∀ i k, 0 ≤ f i k) (hB : ∀ i k, f i k ≤ B) :
    0 ≤ (⨆ i, ⨆ k, f i k) ∧ (⨆ i, ⨆ k, f i k) ≤ B := by
  have hInnerBdd : ∀ i, BddAbove (Set.range (f i)) := fun i => by
    rw [bddAbove_def]
    refine ⟨B, ?_⟩
    rintro y ⟨k, rfl⟩
    exact hB i k
  have hInner0 : ∀ i, 0 ≤ (⨆ k, f i k) := fun i =>
    (h0 i (Classical.arbitrary κ)).trans
      (le_ciSup (hInnerBdd i) (Classical.arbitrary κ))
  have hInnerLe : ∀ i, (⨆ k, f i k) ≤ B := fun i => ciSup_le (hB i)
  have hOuterBdd : BddAbove (Set.range (fun i => ⨆ k, f i k)) := by
    rw [bddAbove_def]
    refine ⟨B, ?_⟩
    rintro y ⟨i, rfl⟩
    exact hInnerLe i
  constructor
  · exact (hInner0 (Classical.arbitrary ι)).trans
      (le_ciSup hOuterBdd (Classical.arbitrary ι))
  · exact ciSup_le hInnerLe

lemma saa_gap_first_region_integral_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (μ : V d)
    {lo hi L δ : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi)
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (t : V d)
    (hδ : 0 ≤ δ)
    (hfirst : ∀ z : V d, eNorm z ≤ L →
      |saaGapIntegrand hΩ hne μ H n t z| ≤ δ) :
    ∫ z : V d, |saaGapIntegrand hΩ hne μ H n t z| *
        Set.indicator (saaGapRegion1 (d := d) L) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov) ≤ δ := by
  let R1 : Set (V d) := saaGapRegion1 (d := d) L
  have hR1_meas : MeasurableSet R1 := measurableSet_saaGapRegion1 L
  have hg_int := integrable_saaGapIntegrand hn hΩ hne μ hhi hcov H hH t
  have hlhs_int : Integrable (fun z : V d =>
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator R1 (fun _ => (1 : ℝ)) z)
      (noiseLaw cov) := integrable_mul_indicator_one hg_int.abs hR1_meas
  have hrhs_int : Integrable (fun _ : V d => δ) (noiseLaw cov) := integrable_const δ
  have hpoint : ∀ z : V d,
      |saaGapIntegrand hΩ hne μ H n t z| * Set.indicator R1 (fun _ => (1 : ℝ)) z ≤ δ := by
    intro z
    by_cases hz : z ∈ R1
    · rw [Set.indicator_of_mem hz]
      simpa using hfirst z hz
    · rw [Set.indicator_of_notMem hz]
      simpa using hδ
  have hmono := MeasureTheory.integral_mono hlhs_int hrhs_int hpoint
  have hconst : ∫ _ : V d, δ ∂(noiseLaw cov) = δ := by
    rw [MeasureTheory.integral_const]
    simp
  exact hmono.trans_eq hconst

lemma saa_gap_second_region_integral_uniform_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) {M L r C : ℝ} (hL : 0 < L) (hr : 0 ≤ r) (hC : 0 ≤ C)
    {t : V d} (ht : t ∈ B2 d M)
    (hxsmall : M / Real.sqrt (n : ℝ) ≤ r)
    (hsmooth_r : ∀ y : V d, dist y μ ≤ r → ContDiffAt ℝ 2 (support Ω) y)
    (hhessC : ∀ y : V d, dist y μ ≤ r →
      (∑ i : Fin d, ∑ j : Fin d, |hessianMatrix (support Ω) y i j|) ≤ C)
    (hHherm : (hessianMatrix (support Ω) μ).IsHermitian)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) :
    ∫ z : V d, |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| *
        Set.indicator (saaGapRegion2 (d := d) μ n t L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov) ≤
      C * (hi * ((8 / Real.exp 1) * Real.exp (-(L ^ 2) / (8 * hi)) *
        (Real.sqrt 2) ^ d)) := by
  have h1 := saa_gap_second_region_integral_le (n := n) hn hΩ hne μ
    (M := M) (L := L) (r := r) (C := C) hL.le hr hC ht hxsmall hsmooth_r hhessC
    hHherm hhi.le hcov
  have h2 := integral_noise_eNorm_sq_tail_le (d := d) (lo := lo) (hi := hi)
    hlo hcov hhi hL
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)

lemma saa_gap_third_region_integral_uniform_le {d n : ℕ} (hn : 0 < n)
    {Ω : Set (V d)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (μ : V d) {M L r C RΩ : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hC : 0 ≤ C)
    (hRΩ0 : 0 ≤ RΩ) (hRΩ : ∀ w ∈ Ω, eNorm w ≤ RΩ)
    {t : V d} (ht : t ∈ B2 d M)
    (hMsmall : M ≤ r * Real.sqrt (n : ℝ) / 2)
    (hhessC : (∑ i : Fin d, ∑ j : Fin d,
      |hessianMatrix (support Ω) μ i j|) ≤ C)
    (hHherm : (hessianMatrix (support Ω) μ).IsHermitian)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov ∈ CovClass lo hi) :
    ∫ z : V d, |saaGapIntegrand hΩ hne μ (hessianMatrix (support Ω) μ) n t z| *
        Set.indicator (saaGapRegion3 (d := d) μ n t L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov) ≤
      (2 * RΩ * (eNorm μ + M) * (Real.sqrt 2) ^ d) *
          ((n : ℝ) * Real.exp (-(r ^ 2 / (16 * hi)) * (n : ℝ))) +
        ((C / 2) * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) *
          Real.exp (-(r ^ 2 / (32 * hi)) * (n : ℝ)) := by
  classical
  have hM0 : 0 ≤ M := (eNorm_nonneg t).trans ht
  have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let a : ℝ := r * Real.sqrt (n : ℝ) / 2
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have hbase := saa_gap_third_region_integral_le (n := n) hn hΩ hne μ
    (M := M) (L := L) (r := r) (C := C) (RΩ := RΩ) hL hr hC hRΩ0 hRΩ ht hMsmall
    hhessC hHherm (lo := lo) (hi := hi) hhi.le hcov
  dsimp only at hbase
  have hP := noiseLaw_tail_measure_toReal_le (d := d) (lo := lo) (hi := hi)
    hlo hcov hhi (a := r * Real.sqrt (n : ℝ) / 2) (by positivity)
  have hMom := integral_noise_eNorm_sq_tail_le (d := d) (lo := lo) (hi := hi)
    hlo hcov hhi (a := r * Real.sqrt (n : ℝ) / 2) (by positivity)
  have hA_nonneg : 0 ≤ 2 * RΩ * (eNorm μ + M) * (n : ℝ) := by
    have hμM : 0 ≤ eNorm μ + M := add_nonneg (eNorm_nonneg μ) hM0
    positivity
  have hterm1 : (2 * RΩ * (eNorm μ + M) * (n : ℝ)) *
      (noiseLaw cov {z : V d | r * Real.sqrt (n : ℝ) / 2 < eNorm z}).toReal ≤
      (2 * RΩ * (eNorm μ + M) * (n : ℝ)) *
        ((Real.sqrt 2) ^ d *
          Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (4 * hi))) :=
    mul_le_mul_of_nonneg_left hP hA_nonneg
  have hterm2 : (C / 2) *
      (∫ z : V d, eNorm z ^ 2 *
        Set.indicator {z : V d | r * Real.sqrt (n : ℝ) / 2 < eNorm z}
          (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) ≤
      (C / 2) * (hi * ((8 / Real.exp 1) *
        Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (8 * hi)) *
          (Real.sqrt 2) ^ d)) :=
    mul_le_mul_of_nonneg_left hMom (by positivity)
  have hcomb : (2 * RΩ * (eNorm μ + M) * (n : ℝ)) *
      (noiseLaw cov {z : V d | r * Real.sqrt (n : ℝ) / 2 < eNorm z}).toReal +
      (C / 2) * (∫ z : V d, eNorm z ^ 2 *
        Set.indicator {z : V d | r * Real.sqrt (n : ℝ) / 2 < eNorm z}
          (fun _ => (1 : ℝ)) z ∂(noiseLaw cov)) ≤
      (2 * RΩ * (eNorm μ + M) * (n : ℝ)) *
        ((Real.sqrt 2) ^ d *
          Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (4 * hi))) +
      (C / 2) * (hi * ((8 / Real.exp 1) *
        Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (8 * hi)) *
          (Real.sqrt 2) ^ d)) := add_le_add hterm1 hterm2
  have h4 : -((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (4 * hi) =
      -(r ^ 2 / (16 * hi)) * (n : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
    field_simp [hhi.ne']
    ring
  have h8 : -((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (8 * hi) =
      -(r ^ 2 / (32 * hi)) * (n : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
    field_simp [hhi.ne']
    ring
  have hrhs_le : (2 * RΩ * (eNorm μ + M) * (n : ℝ)) *
        ((Real.sqrt 2) ^ d *
          Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (4 * hi))) +
      (C / 2) * (hi * ((8 / Real.exp 1) *
        Real.exp (-((r * Real.sqrt (n : ℝ) / 2) ^ 2) / (8 * hi)) *
          (Real.sqrt 2) ^ d)) ≤
      (2 * RΩ * (eNorm μ + M) * (Real.sqrt 2) ^ d) *
          ((n : ℝ) * Real.exp (-(r ^ 2 / (16 * hi)) * (n : ℝ))) +
        ((C / 2) * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) *
          Real.exp (-(r ^ 2 / (32 * hi)) * (n : ℝ)) := by
    rw [h4, h8]
    ring_nf
    exact le_rfl
  exact hbase.trans (hcomb.trans hrhs_le)

lemma tendsto_saa_third_bound {d : ℕ} {r hi C RΩ M eμ : ℝ}
    (hhi : 0 < hi) (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      (2 * RΩ * (eμ + M) * (Real.sqrt 2) ^ d) *
          ((n : ℝ) * Real.exp (-(r ^ 2 / (16 * hi)) * (n : ℝ))) +
        ((C / 2) * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) *
          Real.exp (-(r ^ 2 / (32 * hi)) * (n : ℝ))) atTop (𝓝 0) := by
  have hc1 : 0 < r ^ 2 / (16 * hi) := by positivity
  have hc2 : 0 < r ^ 2 / (32 * hi) := by positivity
  have h1 := tendsto_const_mul_nat_exp_neg_nat_mul_atTop
    (A := 2 * RΩ * (eμ + M) * (Real.sqrt 2) ^ d) hc1
  have h2 := tendsto_const_mul_exp_neg_nat_mul_atTop
    (A := (C / 2) * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) hc2
  simpa using h1.add h2

noncomputable def saaUniformGapSup {d : ℕ} {Ω : Set (V d)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) (μ : V d) {lo hi : ℝ} (n : ℕ) (M : ℝ) : ℝ :=
  ⨆ (cov : {cov : Matrix (Fin d) (Fin d) ℝ // cov ∈ CovClass lo hi}),
    ⨆ (t : {t : V d // t ∈ B2 d M}),
      |saaExpectedGap (n := n) hΩ hne μ cov.1
        (hessianMatrix (support Ω) μ) t.1|

theorem tendsto_saaExpectedGap_sup_zero_uniform
    {d : ℕ} {Ω : Set (V d)} {μ : V d} {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z) :
    ∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ => saaUniformGapSup (lo := lo) (hi := hi) hΩ hne μ n M)
        atTop (𝓝 0) := by
  classical
  intro M hMpos
  have hM0 : 0 ≤ M := hMpos.le
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo hle
  have hlo0 : 0 ≤ lo := hlo.le
  have hhi0 : 0 ≤ hi := hhi_pos.le
  obtain ⟨δ0, hδ0pos, hδ0ball⟩ := Metric.eventually_nhds_iff.mp hsmooth
  obtain ⟨r0, hr0pos, C, hC, hhess0⟩ :=
    exists_hessianMatrix_sum_bound_on_ball (f := support Ω) hδ0pos hδ0ball
  let r : ℝ := min r0 (δ0 / 2)
  have hrpos : 0 < r := lt_min hr0pos (by positivity)
  have hsmooth_r : ∀ y : V d, dist y μ ≤ r → ContDiffAt ℝ 2 (support Ω) y := by
    intro y hy
    have hlt : dist y μ < δ0 :=
      lt_of_le_of_lt (hy.trans (min_le_right _ _)) (by linarith)
    exact hδ0ball hlt
  have hhessC : ∀ y : V d, dist y μ ≤ r →
      (∑ i : Fin d, ∑ j : Fin d, |hessianMatrix (support Ω) y i j|) ≤ C := by
    intro y hy
    exact hhess0 y (hy.trans (min_le_left _ _))
  have hHherm : (hessianMatrix (support Ω) μ).IsHermitian :=
    hessianMatrix_isHermitian hsmooth.self_of_nhds
  obtain ⟨R0, hR0⟩ := hΩ.exists_bound_of_continuousOn continuous_eNorm.continuousOn
  let RΩ : ℝ := max R0 0
  have hRΩ0 : 0 ≤ RΩ := le_max_right _ _
  have hRΩ : ∀ w ∈ Ω, eNorm w ≤ RΩ := by
    intro w hw
    have h := hR0 w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (eNorm_nonneg w)] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨cov0, hcov0⟩ := covClass_nonempty (d := d) hle
  haveI : Nonempty {cov : Matrix (Fin d) (Fin d) ℝ // cov ∈ CovClass lo hi} :=
    ⟨⟨cov0, hcov0⟩⟩
  haveI : Nonempty {t : V d // t ∈ B2 d M} := ⟨⟨0, zero_mem_B2 hM0⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let eps4 : ℝ := ε / 4
  have heps4_pos : 0 < eps4 := by dsimp [eps4]; positivity
  have heps4_nonneg : 0 ≤ eps4 := heps4_pos.le
  let secFun : ℝ → ℝ := fun L =>
    C * (hi * ((8 / Real.exp 1) * Real.exp (-(L ^ 2) / (8 * hi)) *
      (Real.sqrt 2) ^ d))
  have hsec_lim : Tendsto secFun atTop (𝓝 0) := by
    have hc : 0 < 8 * hi := by positivity
    have hbase : Tendsto (fun L : ℝ =>
        (C * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) *
          Real.exp (-(L ^ 2) / (8 * hi))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_sq_div_atTop hc).const_mul
        (C * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d))
    refine hbase.congr' ?_
    filter_upwards with L
    dsimp [secFun]
    ring
  have hsec_ev : ∀ᶠ L : ℝ in atTop, 0 < L ∧ secFun L < eps4 :=
    (eventually_gt_atTop (0 : ℝ)).and (hsec_lim.eventually (Iio_mem_nhds heps4_pos))
  obtain ⟨L, hLpos, hLlt⟩ := hsec_ev.exists
  have hL0 : 0 ≤ L := hLpos.le
  let thirdBound : ℕ → ℝ := fun n =>
    (2 * RΩ * (eNorm μ + M) * (Real.sqrt 2) ^ d) *
        ((n : ℝ) * Real.exp (-(r ^ 2 / (16 * hi)) * (n : ℝ))) +
      ((C / 2) * (hi * (8 / Real.exp 1) * (Real.sqrt 2) ^ d)) *
        Real.exp (-(r ^ 2 / (32 * hi)) * (n : ℝ))
  have hthird_lim : Tendsto thirdBound atTop (𝓝 0) :=
    tendsto_saa_third_bound (d := d) (r := r) (hi := hi) (C := C) (RΩ := RΩ)
      (M := M) (eμ := eNorm μ) hhi_pos hrpos
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp
    (hthird_lim.eventually (Iio_mem_nhds heps4_pos))
  obtain ⟨N1, hN1⟩ :=
    saa_gap_first_region_uniform (d := d) hΩ hne μ hsmooth hM0 hL0 eps4 heps4_pos
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hramp : Tendsto (fun n : ℕ => (r / 2) * Real.sqrt (n : ℝ)) atTop atTop :=
    hsqrt_top.const_mul_atTop (by positivity)
  have hMsmall_ev : ∀ᶠ n : ℕ in atTop, M ≤ r * Real.sqrt (n : ℝ) / 2 := by
    filter_upwards [Filter.tendsto_atTop.mp hramp M] with n hn
    have hrew : r * Real.sqrt (n : ℝ) / 2 = (r / 2) * Real.sqrt (n : ℝ) := by ring
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (hMsmall_ev.and (Filter.eventually_ge_atTop (1 : ℕ)))
  let N : ℕ := max (max N0 N1) N3
  refine ⟨N, ?_⟩
  intro n hn
  have hn01 : max N0 N1 ≤ n := le_trans (le_max_left _ _) hn
  have hN0n : N0 ≤ n := le_trans (le_max_left _ _) hn01
  have hN1n : N1 ≤ n := le_trans (le_max_right _ _) hn01
  have hN3n : N3 ≤ n := le_trans (le_max_right _ _) hn
  have hN0dat := hN0 n hN0n
  have h1le : (1 : ℕ) ≤ n := hN0dat.2
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) h1le
  have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hMsmall : M ≤ r * Real.sqrt (n : ℝ) / 2 := hN0dat.1
  have hxsmall : M / Real.sqrt (n : ℝ) ≤ r := by
    calc
      M / Real.sqrt (n : ℝ) ≤ (r * Real.sqrt (n : ℝ) / 2) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hMsmall hsqrtpos.le
      _ = r / 2 := by field_simp [hsqrtpos.ne']
      _ ≤ r := by linarith [hrpos]
  have hthird_lt : thirdBound n < eps4 := hN3 n hN3n
  have hpoint : ∀ (cov : {cov : Matrix (Fin d) (Fin d) ℝ // cov ∈ CovClass lo hi})
      (t : {t : V d // t ∈ B2 d M}),
      |saaExpectedGap (n := n) hΩ hne μ cov.1
        (hessianMatrix (support Ω) μ) t.1| ≤ 3 * eps4 := by
    intro cov tc
    have hcov : cov.1 ∈ CovClass lo hi := cov.2
    have ht : tc.1 ∈ B2 d M := tc.2
    let H : Matrix (Fin d) (Fin d) ℝ := hessianMatrix (support Ω) μ
    have hgap_eq := saaExpectedGap_eq_integral (n := n) hn_pos hΩ hne μ
      hlo0 hhi0 hcov H hHherm tc.1
    have hg_int := integrable_saaGapIntegrand (n := n) hn_pos hΩ hne μ
      hhi0 hcov H hHherm tc.1
    have hdecomp := abs_integral_le_sum_region_integrals hg_int
      (measurableSet_saaGapRegion1 (d := d) L)
      (measurableSet_saaGapRegion2 (d := d) μ n tc.1 L r)
      (measurableSet_saaGapRegion3 (d := d) μ n tc.1 L r)
      (cover_saaGapRegions (d := d) μ n tc.1 L r)
      (disjoint_saaGapRegion1_region2 (d := d) μ n tc.1 L r)
      (disjoint_saaGapRegion1_region3 (d := d) μ n tc.1 L r)
      (disjoint_saaGapRegion2_region3 (d := d) μ n tc.1 L r)
    have hI1 : ∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
        Set.indicator (saaGapRegion1 (d := d) L) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov.1) ≤ eps4 :=
      saa_gap_first_region_integral_le hn_pos hΩ hne μ hlo0 hhi0 hcov H hHherm tc.1
        heps4_nonneg (fun z hz => hN1 n hN1n tc.1 ht z hz)
    have hI2_le := saa_gap_second_region_integral_uniform_le (n := n) hn_pos
      hΩ hne μ (M := M) (L := L) (r := r) (C := C) hLpos hrpos.le hC ht hxsmall
      hsmooth_r hhessC hHherm hlo0 hhi_pos hcov
    have hI2_sec : ∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
        Set.indicator (saaGapRegion2 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov.1) ≤ secFun L := by
      simpa [secFun, H] using hI2_le
    have hI2 : ∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
        Set.indicator (saaGapRegion2 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov.1) ≤ eps4 := hI2_sec.trans hLlt.le
    have hI3_le := saa_gap_third_region_integral_uniform_le (n := n) hn_pos
      hΩ hne μ (M := M) (L := L) (r := r) (C := C) (RΩ := RΩ)
      hL0 hrpos hC hRΩ0 hRΩ ht hMsmall
      (hhessC μ (by simpa using hrpos.le)) hHherm hlo0 hhi_pos hcov
    have hI3_tb : ∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
        Set.indicator (saaGapRegion3 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov.1) ≤ thirdBound n := by
      simpa [H, thirdBound] using hI3_le
    have hI3 : ∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
        Set.indicator (saaGapRegion3 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
        ∂(noiseLaw cov.1) ≤ eps4 := hI3_tb.trans hthird_lt.le
    have hsum : (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
          Set.indicator (saaGapRegion1 (d := d) L) (fun _ => (1 : ℝ)) z
          ∂(noiseLaw cov.1)) +
        (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
          Set.indicator (saaGapRegion2 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
          ∂(noiseLaw cov.1)) +
        (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
          Set.indicator (saaGapRegion3 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
          ∂(noiseLaw cov.1)) ≤ 3 * eps4 := by
      linarith
    calc
      |saaExpectedGap (n := n) hΩ hne μ cov.1
          (hessianMatrix (support Ω) μ) tc.1|
          = |∫ z : V d, saaGapIntegrand hΩ hne μ H n tc.1 z ∂(noiseLaw cov.1)| := by
              rw [hgap_eq]
      _ ≤ (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
            Set.indicator (saaGapRegion1 (d := d) L) (fun _ => (1 : ℝ)) z
            ∂(noiseLaw cov.1)) +
          (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
            Set.indicator (saaGapRegion2 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
            ∂(noiseLaw cov.1)) +
          (∫ z : V d, |saaGapIntegrand hΩ hne μ H n tc.1 z| *
            Set.indicator (saaGapRegion3 (d := d) μ n tc.1 L r) (fun _ => (1 : ℝ)) z
            ∂(noiseLaw cov.1)) := hdecomp
      _ ≤ 3 * eps4 := hsum
  have hsup_bounds : 0 ≤ saaUniformGapSup (lo := lo) (hi := hi) hΩ hne μ n M ∧
      saaUniformGapSup (lo := lo) (hi := hi) hΩ hne μ n M ≤ 3 * eps4 := by
    simpa [saaUniformGapSup] using
      two_iSup_nonneg_and_le
        (fun (cov : {cov : Matrix (Fin d) (Fin d) ℝ // cov ∈ CovClass lo hi})
          (t : {t : V d // t ∈ B2 d M}) =>
          |saaExpectedGap (n := n) hΩ hne μ cov.1
            (hessianMatrix (support Ω) μ) t.1|)
        (by intro cov t; exact abs_nonneg _) hpoint
  have hlt : 3 * eps4 < ε := by dsimp [eps4]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_bounds.1]
  exact lt_of_le_of_lt hsup_bounds.2 hlt

theorem theorem_3_2
    {d : ℕ} {Ω : Set (V d)} {μ : V d} {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (hsmooth : ∀ᶠ z in 𝓝 μ, ContDiffAt ℝ 2 (support Ω) z)
    (_hμ : μ ≠ 0) :
    (∀ (cov : Matrix (Fin d) (Fin d) ℝ), cov ∈ CovClass lo hi →
      ∀ M : ℝ, 0 < M →
        Tendsto (fun n : ℕ => sampleMinimax Ω (support Ω) μ cov n M) atTop
          (𝓝 ((1 / 2 : ℝ) *
            bayesQuadratic (hessianMatrix (support Ω) μ) cov M))) ∧
    (∀ cov ∈ CovClass lo hi,
      Tendsto (fun M : ℝ =>
        (1 / 2 : ℝ) * bayesQuadratic (hessianMatrix (support Ω) μ) cov M)
        atTop (𝓝 ((1 / 2 : ℝ) *
          (cov * hessianMatrix (support Ω) μ).trace))) ∧
    (∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ =>
        saaUniformGapSup (lo := lo) (hi := hi) hΩ hne μ n M) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cov hcov M hM
    exact tendsto_sampleMinimax_eq_bayesQuadratic hlo hle hΩ hconv hne hsmooth hcov hM
  · intro cov hcov
    have hHherm : (hessianMatrix (support Ω) μ).IsHermitian :=
      hessianMatrix_isHermitian hsmooth.self_of_nhds
    have hcovH : cov.IsHermitian := CovClass_isHermitian hcov
    have hnn : ∀ x : V d, 0 ≤ dot x (cov *ᵥ x) := CovClass_psd hlo.le hcov
    have hHnonneg : ∀ x : V d, 0 ≤ qform (hessianMatrix (support Ω) μ) x :=
      support_hessian_nonneg hΩ hne hsmooth.self_of_nhds
    simpa using (tendsto_bayesQuadratic_trace cov (hessianMatrix (support Ω) μ)
      hHherm hcovH hnn hHnonneg).const_mul (1 / 2 : ℝ)
  · intro M hM
    exact tendsto_saaExpectedGap_sup_zero_uniform hlo hle hΩ hne hsmooth M hM

#print axioms theorem_3_2
