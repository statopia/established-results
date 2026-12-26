import Base

open Set BigOperators Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace LipschitzNN

lemma cube_uniqueDiffOn (d : ℕ) : UniqueDiffOn ℝ (cube d) := by
  let e : E d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hpre : cube d = ((e : E d → (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) := by
    ext x
    simp [cube, e, Set.pi]
  rw [hpre]
  exact e.uniqueDiffOn_preimage_iff.2
    (UniqueDiffOn.univ_pi (fun _ : Fin d => uniqueDiffOn_Icc_zero_one))

lemma coord_apply (d : ℕ) (i j : Fin d) :
    (coord d i).ofLp j = if j = i then 1 else 0 :=
  EuclideanSpace.single_apply i 1 j

lemma norm_coord (d : ℕ) (i : Fin d) : ‖coord d i‖ = 1 := by
  unfold coord
  rw [EuclideanSpace.norm_single]
  norm_num

lemma rayPlus_apply {d : ℕ} (y : E d) (l : Fin d) (v : ℝ) (i : Fin d) :
    (y + v • coord d l).ofLp i =
      y.ofLp i + (if i = l then v else 0) := by
  by_cases h : i = l
  · subst h
    simp [PiLp.add_apply, PiLp.smul_apply, coord_apply, smul_eq_mul]
  · simp [PiLp.add_apply, PiLp.smul_apply, coord_apply, h, smul_eq_mul]

lemma rayMinus_apply {d : ℕ} (y : E d) (l : Fin d) (v : ℝ) (i : Fin d) :
    (y - v • coord d l).ofLp i =
      if i = l then y.ofLp i - v else y.ofLp i := by
  by_cases h : i = l
  · subst h
    simp [PiLp.sub_apply, PiLp.smul_apply, coord_apply, smul_eq_mul]
  · simp [PiLp.sub_apply, PiLp.smul_apply, coord_apply, h, smul_eq_mul]

lemma rayPlus_mem_cube {d : ℕ} {y : E d} (hy : y ∈ cube d) {l : Fin d}
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : y.ofLp l + v ≤ 1) :
    y + v • coord d l ∈ cube d := by
  intro i
  rw [rayPlus_apply]
  by_cases h : i = l
  · subst h
    have hyl := hy i
    rw [if_pos rfl]
    exact ⟨by linarith [hyl.1], hv1⟩
  · rw [if_neg h, add_zero]
    exact hy i

lemma rayMinus_mem_cube {d : ℕ} {y : E d} (hy : y ∈ cube d) {l : Fin d}
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ y.ofLp l) :
    y - v • coord d l ∈ cube d := by
  intro i
  rw [rayMinus_apply]
  by_cases h : i = l
  · subst h
    have hyl := hy i
    simp only [if_true]
    exact ⟨by linarith [hv1], by linarith [hyl.2, hv0]⟩
  · simp [h, hy i]

lemma ray_mem_cube_abs {d : ℕ} {y : E d} (hy : y ∈ cube d) {l : Fin d}
    {δ v : ℝ} (hlo : δ ≤ y.ofLp l) (hhi : y.ofLp l ≤ 1 - δ)
    (hv : |v| ≤ δ) :
    y + v • coord d l ∈ cube d := by
  intro i
  by_cases h : i = l
  · subst h
    rw [rayPlus_apply, if_pos rfl]
    have hvlo : -δ ≤ v := (abs_le.mp hv).1
    have hvhi : v ≤ δ := (abs_le.mp hv).2
    constructor <;> linarith
  · rw [rayPlus_apply, if_neg h, add_zero]
    exact hy i

/-- Symmetric centered second difference along a coordinate. -/
noncomputable def centeredDelta (d : ℕ) (l : Fin d) (h : ℝ) (g : E d → ℝ) (y : E d) : ℝ :=
  g y - (1 / 2) * g (y - (h / 2) • coord d l) -
    (1 / 2) * g (y + (h / 2) • coord d l)

end LipschitzNN

namespace LipschitzNN

lemma partialDerivWithin_hasFDerivWithinAt {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m < u)
    (w : Fin m → Fin d) {x : E d} (hx : x ∈ cube d) :
    HasFDerivWithinAt (fun y => partialDerivWithin w f y)
      (fderivWithin ℝ (fun y => partialDerivWithin w f y) (cube d) x) (cube d) x := by
  have hdiff : DifferentiableWithinAt ℝ (fun y => partialDerivWithin w f y) (cube d) x := by
    unfold partialDerivWithin
    let cw : Fin m → E d := fun j => coord d (w j)
    let A : (E d [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E d) ℝ cw
    have hiter : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m f (cube d)) (cube d) :=
      hf.differentiableOn_iteratedFDerivWithin (m := m)
        (by exact_mod_cast hm) (cube_uniqueDiffOn d)
    exact (A.differentiable.comp_differentiableOn hiter) x hx
  exact hdiff.hasFDerivWithinAt

lemma partialDerivWithin_fderivWithin_apply {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m < u)
    (w : Fin m → Fin d) {x : E d} (hx : x ∈ cube d) (l : Fin d) :
    fderivWithin ℝ (fun y => partialDerivWithin w f y) (cube d) x (coord d l) =
      partialDerivWithin (Fin.cons l w) f x := by
  let cw : Fin m → E d := fun j => coord d (w j)
  let A : (E d [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E d) ℝ cw
  let G : E d → (E d [×m]→L[ℝ] ℝ) := fun y => iteratedFDerivWithin ℝ m f (cube d) y
  have hG : DifferentiableWithinAt ℝ G (cube d) x :=
    hf.differentiableOn_iteratedFDerivWithin (m := m)
      (by exact_mod_cast hm) (cube_uniqueDiffOn d) x hx
  have hAdiff : DifferentiableWithinAt ℝ A Set.univ (G x) :=
    A.differentiableWithinAt
  have hcomp : fderivWithin ℝ (fun y => partialDerivWithin w f y) (cube d) x =
      (fderivWithin ℝ A Set.univ (G x)).comp (fderivWithin ℝ G (cube d) x) := by
    change fderivWithin ℝ (A ∘ G) (cube d) x = _
    exact fderivWithin_comp (x := x) (g := A) (f := G) (s := cube d) (t := Set.univ)
      hAdiff hG (by intro y hy; trivial) ((cube_uniqueDiffOn d) x hx)
  rw [hcomp]
  have hAderiv : fderivWithin ℝ A Set.univ (G x) = A :=
    A.fderivWithin uniqueDiffWithinAt_univ
  rw [hAderiv]
  change fderivWithin ℝ G (cube d) x (coord d l) cw = _
  rw [fderivWithin_iteratedFDerivWithin]
  have hsym := (iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := f) (s := cube d)
    (x := x) (n := m) (m := Fin.cons (coord d l) cw))
  simpa [partialDerivWithin, Fin.tail_cons, cw] using hsym

lemma cont_partialDerivWithin {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m ≤ u) (w : Fin m → Fin d) :
    ContinuousOn (fun y => partialDerivWithin w f y) (cube d) := by
  unfold partialDerivWithin
  let cw : Fin m → E d := fun j => coord d (w j)
  let A : (E d [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E d) ℝ cw
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ m f (cube d)) (cube d) :=
    hf.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast hm)
      (cube_uniqueDiffOn d)
  exact A.continuous.comp_continuousOn hcont

lemma partialDerivWithin_ray_hasDerivAt {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m < u)
    (w : Fin m → Fin d) {y : E d} (hy : y ∈ cube d) {k : Fin d}
    {H : Fin d → ℝ} (hHpos : 0 < H k)
    (hlo : H k / 2 ≤ y.ofLp k) (hhi : y.ofLp k ≤ 1 - H k / 2)
    {t : ℝ} (ht : |t| < H k / 2) :
    HasDerivAt
      (fun s : ℝ => partialDerivWithin w f (y + s • coord d k))
      (partialDerivWithin (Fin.cons k w) f (y + t • coord d k)) t := by
  let g : E d → ℝ := fun z => partialDerivWithin w f z
  let φ : ℝ → E d := fun s => y + s • coord d k
  have hg : HasFDerivWithinAt g (fderivWithin ℝ g (cube d) (φ t)) (cube d) (φ t) :=
    partialDerivWithin_hasFDerivWithinAt hf hm w (ray_mem_cube_abs hy hlo hhi (le_of_lt ht))
  have hφ : HasDerivAt φ (coord d k) t := by
    simpa using (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const (coord d k))
  have hmap : MapsTo φ (Set.Ioo (-(H k / 2)) (H k / 2)) (cube d) := by
    intro s hs
    have hsabs : |s| < H k / 2 := by
      rw [abs_lt]
      exact ⟨hs.1, hs.2⟩
    exact ray_mem_cube_abs hy hlo hhi (le_of_lt hsabs)
  have hcomp : HasDerivWithinAt (g ∘ φ) (fderivWithin ℝ g (cube d) (φ t) (coord d k))
      (Set.Ioo (-(H k / 2)) (H k / 2)) t :=
    hg.comp_hasDerivWithinAt t hφ.hasDerivWithinAt hmap
  have htlo : -(H k / 2) < t := (abs_lt.mp ht).1
  have hthi : t < H k / 2 := (abs_lt.mp ht).2
  have hnhds : Set.Ioo (-(H k / 2)) (H k / 2) ∈ nhds t :=
    Ioo_mem_nhds htlo hthi
  have hderiv : HasDerivAt (g ∘ φ) (fderivWithin ℝ g (cube d) (φ t) (coord d k)) t :=
    hcomp.hasDerivAt hnhds
  rw [partialDerivWithin_fderivWithin_apply hf hm w
    (ray_mem_cube_abs hy hlo hhi (le_of_lt ht)) k] at hderiv
  simpa [g, φ] using hderiv

end LipschitzNN

namespace LipschitzNN

/-- The paper's weighted integral identity for a centered second difference. -/
private lemma centeredDelta_scalar_second_eq_integral_aux {g g' g'' : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u)
    (hcont : ContinuousOn g (Icc (-u) u))
    (hderiv : ∀ x ∈ Ioo (-u) u, HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Icc (-u) u))
    (hderiv' : ∀ x ∈ Ioo (-u) u, HasDerivAt g' (g'' x) x)
    (hcont'' : ContinuousOn g'' (Icc (-u) u)) :
    g 0 - (1 / 2) * g (-u) - (1 / 2) * g u =
      -(1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v := by
  have hcont_pos : ContinuousOn g (Icc 0 u) :=
    hcont.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont_neg : ContinuousOn g (Icc (-u) 0) :=
    hcont.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hcont'_pos : ContinuousOn g' (Icc 0 u) :=
    hcont'.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont'_neg : ContinuousOn g' (Icc (-u) 0) :=
    hcont'.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hcont''_pos : ContinuousOn g'' (Icc 0 u) :=
    hcont''.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont''_neg : ContinuousOn g'' (Icc (-u) 0) :=
    hcont''.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hint_neg : IntervalIntegrable
      (fun v : ℝ => (u + v) * g'' v) volume (-u) 0 := by
    have hfun : ContinuousOn (fun v : ℝ => (u + v) * g'' v) (Icc (-u) 0) :=
      (continuousOn_const.add continuousOn_id).mul hcont''_neg
    exact hfun.intervalIntegrable_of_Icc (by linarith)
  have hint_pos : IntervalIntegrable
      (fun v : ℝ => (u - v) * g'' v) volume 0 u := by
    have hfun : ContinuousOn (fun v : ℝ => (u - v) * g'' v) (Icc 0 u) :=
      (continuousOn_const.sub continuousOn_id).mul hcont''_pos
    exact hfun.intervalIntegrable_of_Icc hu.le
  let F : ℝ → ℝ := fun v => (u - v) * g' v + g v
  let G : ℝ → ℝ := fun v => (u + v) * g' v - g v
  have hF_deriv : ∀ v ∈ Ioo (0 : ℝ) u, HasDerivAt F ((u - v) * g'' v) v := by
    intro v hv
    have hvmem : v ∈ Ioo (-u) u := ⟨by linarith [hv.1], hv.2⟩
    have h1 : HasDerivAt (fun t : ℝ => u - t) (-1) v := by
      simpa using (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have h2 := h1.mul (hderiv' v hvmem)
    have h3 := hderiv v hvmem
    have htot := h2.add h3
    have hval : (-1) * g' v + (u - v) * g'' v + g' v = (u - v) * g'' v := by ring
    rw [hval] at htot
    exact htot
  have hG_deriv : ∀ v ∈ Ioo (-u) 0, HasDerivAt G ((u + v) * g'' v) v := by
    intro v hv
    have hvmem : v ∈ Ioo (-u) u := ⟨hv.1, by linarith [hv.2]⟩
    have h1 : HasDerivAt (fun t : ℝ => u + t) 1 v := by
      simpa using (hasDerivAt_const v u).add (hasDerivAt_id v)
    have h2 := h1.mul (hderiv' v hvmem)
    have h3 := hderiv v hvmem
    have htot := h2.sub h3
    have hval : 1 * g' v + (u + v) * g'' v - g' v = (u + v) * g'' v := by ring
    rw [hval] at htot
    exact htot
  have hFTC_pos : ∫ v in (0 : ℝ)..u, (u - v) * g'' v = g u - u * g' 0 - g 0 := by
    have hF_cont : ContinuousOn F (Icc 0 u) := by
      have h1 : ContinuousOn (fun v : ℝ => (u - v) * g' v) (Icc 0 u) :=
        (continuousOn_const.sub continuousOn_id).mul hcont'_pos
      exact h1.add hcont_pos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le
      hF_cont hF_deriv hint_pos
    rw [show F u - F 0 = g u - u * g' 0 - g 0 by simp [F]; ring] at hftc
    exact hftc
  have hG_cont : ContinuousOn G (Icc (-u) 0) := by
    have h1 : ContinuousOn (fun v : ℝ => (u + v) * g' v) (Icc (-u) 0) :=
      (continuousOn_const.add continuousOn_id).mul hcont'_neg
    exact h1.sub hcont_neg
  have hFTC_neg : ∫ v in (-u)..(0 : ℝ), (u + v) * g'' v =
      u * g' 0 - g 0 + g (-u) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      hG_cont hG_deriv hint_neg
    rw [show G 0 - G (-u) = u * g' 0 - g 0 + g (-u) by simp [G]] at hftc
    exact hftc
  have hcont_abs_neg : ContinuousOn (fun v : ℝ => (u - |v|) * g'' v) (Icc (-u) 0) := by
    have ha : Continuous (fun v : ℝ => u - |v|) := continuous_const.sub continuous_abs
    exact (ha.continuousOn).mul hcont''_neg
  have hcont_abs_pos : ContinuousOn (fun v : ℝ => (u - |v|) * g'' v) (Icc 0 u) := by
    have ha : Continuous (fun v : ℝ => u - |v|) := continuous_const.sub continuous_abs
    exact (ha.continuousOn).mul hcont''_pos
  have hint_abs_neg : IntervalIntegrable (fun v : ℝ => (u - |v|) * g'' v)
      volume (-u) 0 :=
    hcont_abs_neg.intervalIntegrable_of_Icc (by linarith)
  have hint_abs_pos : IntervalIntegrable (fun v : ℝ => (u - |v|) * g'' v)
      volume 0 u :=
    hcont_abs_pos.intervalIntegrable_of_Icc hu.le
  have hcongr_neg : ∫ v in (-u)..(0 : ℝ), (u - |v|) * g'' v =
      ∫ v in (-u)..(0 : ℝ), (u + v) * g'' v := by
    refine intervalIntegral.integral_congr ?_
    intro v hv
    have hvle : v ≤ 0 := by
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact hv.2
    dsimp only
    rw [abs_of_nonpos hvle]
    ring
  have hcongr_pos : ∫ v in (0 : ℝ)..u, (u - |v|) * g'' v =
      ∫ v in (0 : ℝ)..u, (u - v) * g'' v := by
    refine intervalIntegral.integral_congr ?_
    intro v hv
    have hv0 : 0 ≤ v := by
      rw [Set.uIcc_of_le hu.le] at hv
      exact hv.1
    dsimp only
    rw [abs_of_nonneg hv0]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_abs_neg hint_abs_pos
  calc
    g 0 - (1 / 2) * g (-u) - (1 / 2) * g u
        = -(1 / 2) * (g u + g (-u) - 2 * g 0) := by ring
    _ = -(1 / 2) * ((u * g' 0 - g 0 + g (-u)) +
          (g u - u * g' 0 - g 0)) := by ring
    _ = -(1 / 2) * ((∫ v in (-u)..(0 : ℝ), (u + v) * g'' v) +
          (∫ v in (0 : ℝ)..u, (u - v) * g'' v)) := by
          rw [hFTC_neg, hFTC_pos]
    _ = -(1 / 2) * ((∫ v in (-u)..(0 : ℝ), (u - |v|) * g'' v) +
          (∫ v in (0 : ℝ)..u, (u - |v|) * g'' v)) := by
          rw [hcongr_neg, hcongr_pos]
    _ = -(1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v := by
          rw [hsplit]
/-- Absolute version of the weighted scalar identity. -/
lemma centeredDelta_scalar_second_le {g g' g'' : ℝ → ℝ} {u M : ℝ}
    (hu : 0 < u)
    (hcont : ContinuousOn g (Icc (-u) u))
    (hderiv : ∀ x ∈ Ioo (-u) u, HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Icc (-u) u))
    (hderiv' : ∀ x ∈ Ioo (-u) u, HasDerivAt g' (g'' x) x)
    (hcont'' : ContinuousOn g'' (Icc (-u) u))
    (hbound : ∀ x ∈ Icc (-u) u, |g'' x| ≤ M) :
    |g 0 - (1 / 2) * g (-u) - (1 / 2) * g u| ≤ M * u ^ 2 / 2 := by
  have hM0 : 0 ≤ M := by
    have h0 := hbound 0 ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans h0
  have hEq := centeredDelta_scalar_second_eq_integral_aux hu hcont hderiv hcont' hderiv' hcont''
  have hweight_cont : Continuous (fun v : ℝ => u - |v|) :=
    continuous_const.sub continuous_abs
  have hcont_abs : ContinuousOn (fun v : ℝ => u - |v|) (Icc (-u) u) :=
    hweight_cont.continuousOn
  have hint_abs : IntervalIntegrable (fun v : ℝ => |(u - |v|) * g'' v|)
      volume (-u) u := by
    have hf : ContinuousOn (fun v : ℝ => |(u - |v|) * g'' v|) (Icc (-u) u) :=
      (hweight_cont.continuousOn.mul hcont'').abs
    exact hf.intervalIntegrable_of_Icc (by linarith)
  have hint_weight_abs : IntervalIntegrable (fun v : ℝ => (u - |v|) * M)
      volume (-u) u := by
    have hf : ContinuousOn (fun v : ℝ => (u - |v|) * M) (Icc (-u) u) :=
      hweight_cont.continuousOn.mul continuousOn_const
    exact hf.intervalIntegrable_of_Icc (by linarith)
  have hweight_nonneg : ∀ v ∈ Icc (-u) u, 0 ≤ u - |v| := by
    intro v hv
    have hvabs : |v| ≤ u := abs_le.mpr hv
    linarith
  have hint_bound : ∀ v ∈ Icc (-u) u, |(u - |v|) * g'' v| ≤ (u - |v|) * M := by
    intro v hv
    rw [abs_mul, abs_of_nonneg (hweight_nonneg v hv)]
    exact mul_le_mul_of_nonneg_left (hbound v hv) (hweight_nonneg v hv)
  have hint_le : ∫ v in (-u)..u, |(u - |v|) * g'' v| ≤
      ∫ v in (-u)..u, (u - |v|) * M :=
    intervalIntegral.integral_mono_on (by linarith) hint_abs hint_weight_abs hint_bound
  have hweight_integral : ∫ v in (-u)..u, (u - |v|) = u ^ 2 := by
    have hneg : ContinuousOn (fun v : ℝ => u + v) (Icc (-u) 0) :=
      ((continuous_const.add continuous_id).continuousOn).mono (by intro x hx; exact hx)
    have hpos : ContinuousOn (fun v : ℝ => u - v) (Icc 0 u) :=
      ((continuous_const.sub continuous_id).continuousOn).mono (by intro x hx; exact hx)
    have hi_neg : IntervalIntegrable (fun v : ℝ => u + v) volume (-u) 0 :=
      hneg.intervalIntegrable_of_Icc (by linarith)
    have hi_pos : IntervalIntegrable (fun v : ℝ => u - v) volume 0 u :=
      hpos.intervalIntegrable_of_Icc hu.le
    have hi_abs_neg : IntervalIntegrable (fun v : ℝ => u - |v|) volume (-u) 0 :=
      (hweight_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hi_abs_pos : IntervalIntegrable (fun v : ℝ => u - |v|) volume 0 u :=
      (hweight_cont.continuousOn).intervalIntegrable_of_Icc hu.le
    have hc_neg : ∫ v in (-u)..(0 : ℝ), (u - |v|) = ∫ v in (-u)..(0 : ℝ), (u + v) := by
      refine intervalIntegral.integral_congr ?_
      intro v hv
      have hvle : v ≤ 0 := by
        rw [Set.uIcc_of_le (by linarith)] at hv
        exact hv.2
      dsimp only
      rw [abs_of_nonpos hvle]
      ring
    have hc_pos : ∫ v in (0 : ℝ)..u, (u - |v|) = ∫ v in (0 : ℝ)..u, (u - v) := by
      refine intervalIntegral.integral_congr ?_
      intro v hv
      have hv0 : 0 ≤ v := by
        rw [Set.uIcc_of_le hu.le] at hv
        exact hv.1
      dsimp only
      rw [abs_of_nonneg hv0]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_abs_neg hi_abs_pos
    have hneg_eval : ∫ v in (-u)..(0 : ℝ), (u + v) = u ^ 2 / 2 := by
      have hi_id : IntervalIntegrable (fun v : ℝ => v) volume (-u) 0 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => u) (g := fun v : ℝ => v)
        intervalIntegrable_const hi_id]
      simp [intervalIntegral.integral_const, integral_id]
      ring
    have hpos_eval : ∫ v in (0 : ℝ)..u, (u - v) = u ^ 2 / 2 := by
      have hconst : IntervalIntegrable (fun _ : ℝ => u) volume 0 u := intervalIntegrable_const
      have hi_id : IntervalIntegrable (fun v : ℝ => v) volume 0 u :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => u) (g := fun v : ℝ => v)
        hconst hi_id]
      simp [intervalIntegral.integral_const, integral_id]
      ring
    calc
      ∫ v in (-u)..u, (u - |v|)
          = (∫ v in (-u)..(0 : ℝ), (u - |v|)) + (∫ v in (0 : ℝ)..u, (u - |v|)) := hsplit.symm
      _ = (∫ v in (-u)..(0 : ℝ), (u + v)) + (∫ v in (0 : ℝ)..u, (u - v)) := by
            rw [hc_neg, hc_pos]
      _ = u ^ 2 / 2 + u ^ 2 / 2 := by rw [hneg_eval, hpos_eval]
      _ = u ^ 2 := by ring
  have hint_const : ∫ v in (-u)..u, (u - |v|) * M = (u ^ 2) * M := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
  have hint_norm : |∫ v in (-u)..u, (u - |v|) * g'' v| ≤ (u ^ 2) * M := by
    calc
      |∫ v in (-u)..u, (u - |v|) * g'' v|
          ≤ ∫ v in (-u)..u, |(u - |v|) * g'' v| := by
              simpa [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm
                  (f := fun v : ℝ => (u - |v|) * g'' v) (a := -u) (b := u)
                  (μ := volume) (by linarith)
      _ ≤ ∫ v in (-u)..u, (u - |v|) * M := hint_le
      _ = u ^ 2 * M := hint_const
  rw [hEq]
  calc
    |- (1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v|
        = (1 / 2) * |∫ v in (-u)..u, (u - |v|) * g'' v| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2) * (u ^ 2 * M) := by gcongr
    _ = M * u ^ 2 / 2 := by ring


lemma nat_le_holderOrder_of_lt' {s : ℝ} {m : ℕ} (hm : (m : ℝ) < s) :
    m ≤ holderOrder s := by
  unfold holderOrder
  by_contra h
  push_neg at h
  have hge : Nat.ceil s ≤ m := by omega
  have hle : s ≤ (m : ℝ) := le_trans (Nat.le_ceil s) (by exact_mod_cast hge)
  linarith

lemma holderExp_pos_le {s : ℝ} (hs : 0 < s) :
    0 < holderExp s ∧ holderExp s ≤ 1 := by
  unfold holderExp holderOrder
  have hceil_ge : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  have hceil_lt : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs.le
  have hceil_pos : 1 ≤ Nat.ceil s := by
    have := Nat.ceil_pos.mpr hs
    omega
  have hcast : ((Nat.ceil s - 1 : ℕ) : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos]
    norm_num
  constructor
  · rw [hcast]; linarith
  · rw [hcast]; linarith

lemma norm_sub_eq_abs_coord {d : ℕ} {x z : E d} {ell : Fin d}
    (h : ∀ i : Fin d, i ≠ ell → x.ofLp i = z.ofLp i) :
    ‖x - z‖ = |x.ofLp ell - z.ofLp ell| := by
  have hxz : x - z = (x.ofLp ell - z.ofLp ell) • coord d ell := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, coord_apply, smul_eq_mul]
    by_cases hi : i = ell
    · subst hi
      simp
    · simp [hi, h i hi]
  rw [hxz, norm_smul, norm_coord, mul_one, Real.norm_eq_abs]

lemma partialDerivWithin_axis_increment_le {d : ℕ} {s B p : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {m : ℕ} (w : Fin m → Fin d)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hWs : (m : ℝ) + p < s)
    {ell : Fin d} {x z : E d} (hx : x ∈ cube d) (hz : z ∈ cube d)
    (hcol : ∀ i : Fin d, i ≠ ell → x.ofLp i = z.ofLp i) :
    |partialDerivWithin w f x - partialDerivWithin w f z| ≤
      B * |x.ofLp ell - z.ofLp ell| ^ p := by
  set t : ℝ := x.ofLp ell - z.ofLp ell with ht
  have hxz : x = z + t • coord d ell := by
    ext i
    rw [rayPlus_apply]
    by_cases hi : i = ell
    · rw [hi]
      simp only [if_true]
      dsimp [t]
      ring
    · simp [hi, hcol i hi]
  have hmle : m ≤ holderOrder s :=
    nat_le_holderOrder_of_lt' (by linarith)
  rcases lt_or_eq_of_le hmle with hlt | heq
  · -- Extra derivative exists: use the mean value theorem along the segment.
    have hm1 : m + 1 ≤ holderOrder s := by omega
    let φ : ℝ → ℝ := fun r => partialDerivWithin w f (z + r • coord d ell)
    let s0 : Set ℝ := Set.uIcc 0 t
    have hmem : ∀ r ∈ s0, z + r • coord d ell ∈ cube d := by
      intro r hr
      intro i
      rw [rayPlus_apply]
      by_cases hi : i = ell
      · subst hi
        have hzr := hz i
        have hxr := hx i
        have hr' : r ∈ Set.Icc (min 0 t) (max 0 t) := by simpa [s0, Set.uIcc] using hr
        simp only [if_true]
        rcases le_total 0 t with ht0 | ht0
        · rw [min_eq_left ht0, max_eq_right ht0] at hr'
          have htval : t = x.ofLp i - z.ofLp i := rfl
          constructor <;> linarith [hr'.1, hr'.2, hzr.1, hxr.2]
        · rw [min_eq_right ht0, max_eq_left ht0] at hr'
          have htval : t = x.ofLp i - z.ofLp i := rfl
          constructor <;> linarith [hr'.1, hr'.2, hzr.2, hxr.1]
      · rw [if_neg hi, add_zero]
        exact hz i
    have hderiv : ∀ r ∈ s0, HasDerivWithinAt φ
        (partialDerivWithin (Fin.cons ell w) f (z + r • coord d ell)) s0 r := by
      intro r hr
      let g : E d → ℝ := fun y => partialDerivWithin w f y
      let ψ : ℝ → E d := fun s => z + s • coord d ell
      have hg : HasFDerivWithinAt g (fderivWithin ℝ g (cube d) (ψ r)) (cube d) (ψ r) :=
        partialDerivWithin_hasFDerivWithinAt hf.2.1 hlt w (hmem r hr)
      have hψ : HasDerivAt ψ (coord d ell) r := by
        change HasDerivAt (fun s : ℝ => z + s • coord d ell) (coord d ell) r
        have h1 : HasDerivAt (fun s : ℝ => s • coord d ell) (coord d ell) r := by
          simpa using (hasDerivAt_id r).smul_const (coord d ell)
        simpa using h1.const_add z
      have hmap : MapsTo ψ s0 (cube d) := fun s hs0 => hmem s hs0
      have hcomp := hg.comp_hasDerivWithinAt r hψ.hasDerivWithinAt hmap
      have hrew : fderivWithin ℝ g (cube d) (ψ r) (coord d ell) =
          partialDerivWithin (Fin.cons ell w) f (ψ r) :=
        partialDerivWithin_fderivWithin_apply hf.2.1 hlt w (hmem r hr) ell
      rw [hrew] at hcomp
      simpa [φ, ψ, g] using hcomp
    have hbound : ∀ r ∈ s0, ‖partialDerivWithin (Fin.cons ell w) f (z + r • coord d ell)‖ ≤ B := by
      intro r hr
      rw [Real.norm_eq_abs]
      exact hf.2.2.1 (m + 1) hm1 (Fin.cons ell w) (z + r • coord d ell) (hmem r hr)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun r : ℝ => partialDerivWithin (Fin.cons ell w) f (z + r • coord d ell))
      (s := s0) (x := 0) (y := t) (C := B)
      hderiv hbound (convex_uIcc 0 t) (by simp [s0]) (by simp [s0])
    have hbd : |partialDerivWithin w f x - partialDerivWithin w f z| ≤ B * |t| := by
      have hφt : φ t = partialDerivWithin w f x := by
        dsimp [φ]
        rw [← hxz]
      have hφ0 : φ 0 = partialDerivWithin w f z := by simp [φ]
      have hmvt' := hmvt
      rw [hφt, hφ0] at hmvt'
      simpa [Real.norm_eq_abs, ht] using hmvt'
    by_cases ht0 : t = 0
    · rw [ht0] at hbd ⊢
      have hxz_eq : x = z := by
        rw [hxz, ht0]
        simp
      simp [hxz_eq, Real.zero_rpow hp0.ne']
    · have htpos : 0 < |t| := abs_pos.mpr ht0
      have htle1 : |t| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [hx ell |>.1, hz ell |>.2, ht]
        · linarith [hx ell |>.2, hz ell |>.1, ht]
      have hle_pow : |t| ≤ |t| ^ p := by
        have := Real.rpow_le_rpow_of_exponent_ge htpos htle1 hp1
        simpa using this
      calc
        |partialDerivWithin w f x - partialDerivWithin w f z| ≤ B * |t| := hbd
        _ ≤ B * |t| ^ p := mul_le_mul_of_nonneg_left hle_pow hf.1
  · -- Top Hölder order: apply the Hölder seminorm bound directly.
    subst heq
    have hp_lt : p < holderExp s := by
      unfold holderExp
      linarith
    have hholder := hf.2.2.2 w x hx z hz
    by_cases hxzeq : x = z
    · subst hxzeq
      have ht0 : t = 0 := by dsimp [t]; ring
      rw [ht0]
      simp [Real.zero_rpow hp0.ne']
    · have hb := hholder hxzeq
      rw [norm_sub_eq_abs_coord hcol] at hb
      have htne : t ≠ 0 := by
        intro ht0
        apply hxzeq
        rw [hxz, ht0]
        simp
      have htpos : 0 < |t| := abs_pos.mpr htne
      have htle1 : |t| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [hx ell |>.1, hz ell |>.2, ht]
        · linarith [hx ell |>.2, hz ell |>.1, ht]
      have hle_pow : |t| ^ holderExp s ≤ |t| ^ p :=
        Real.rpow_le_rpow_of_exponent_ge htpos htle1 (le_of_lt hp_lt)
      calc
        |partialDerivWithin w f x - partialDerivWithin w f z|
            ≤ B * |t| ^ holderExp s := by
              simpa [ht] using hb
        _ ≤ B * |t| ^ p := mul_le_mul_of_nonneg_left hle_pow hf.1

lemma centeredDelta_ge_one {d m : ℕ} {s B q : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) (w : Fin m → Fin d)
    {H : Fin d → ℝ} {ell : Fin d} (hHpos : 0 < H ell) (hHle : H ell ≤ 1)
    {y : E d} (hy : y ∈ cube d)
    (hlo : H ell / 2 ≤ y.ofLp ell) (hhi : y.ofLp ell ≤ 1 - H ell / 2)
    (hq0 : 0 < q) (hqle : q ≤ 1) (hWs : (m : ℝ) + q < s) :
    |centeredDelta d ell (H ell) (fun z => partialDerivWithin w f z) y| ≤
      B * (H ell) ^ q := by
  let h : ℝ := H ell
  let u : ℝ := h / 2
  let g : E d → ℝ := fun z => partialDerivWithin w f z
  have hh0 : 0 < h := hHpos
  have hu0 : 0 < u := by positivity
  have hypl : y + u • coord d ell ∈ cube d :=
    ray_mem_cube_abs hy hlo hhi (by rw [abs_of_pos hu0])
  have hyml : y - u • coord d ell ∈ cube d := by
    have := ray_mem_cube_abs hy hlo hhi (l := ell) (v := -u) (by rw [abs_neg, abs_of_pos hu0])
    simpa [sub_eq_add_neg, neg_smul] using this
  have hcol_plus : ∀ i : Fin d, i ≠ ell → (y + u • coord d ell).ofLp i = y.ofLp i := by
    intro i hi; rw [rayPlus_apply, if_neg hi, add_zero]
  have hcol_minus : ∀ i : Fin d, i ≠ ell → (y - u • coord d ell).ofLp i = y.ofLp i := by
    intro i hi; rw [rayMinus_apply]; simp [hi]
  have hplus := partialDerivWithin_axis_increment_le hf hs w hq0 hqle hWs hypl hy hcol_plus
  have hminus := partialDerivWithin_axis_increment_le hf hs w hq0 hqle hWs hyml hy hcol_minus
  have hplus_val : (y + u • coord d ell).ofLp ell - y.ofLp ell = u := by
    rw [rayPlus_apply, if_pos rfl]; ring
  have hminus_val : (y - u • coord d ell).ofLp ell - y.ofLp ell = -u := by
    rw [rayMinus_apply, if_pos rfl]; ring
  rw [hplus_val, abs_of_pos hu0] at hplus
  rw [hminus_val, abs_neg, abs_of_pos hu0] at hminus
  have hdelta : centeredDelta d ell h g y =
      (1 / 2) * (g y - g (y - u • coord d ell)) + (1 / 2) * (g y - g (y + u • coord d ell)) := by
    unfold centeredDelta
    dsimp [g, u]
    ring
  have hplus' : |g y - g (y + u • coord d ell)| ≤ B * u ^ q := by
    rw [abs_sub_comm]
    exact hplus
  have hminus' : |g y - g (y - u • coord d ell)| ≤ B * u ^ q := by
    rw [abs_sub_comm]
    exact hminus
  have hB : 0 ≤ B := hf.1
  have huq : 0 ≤ u ^ q := Real.rpow_nonneg hu0.le q
  have hbound : |centeredDelta d ell h g y| ≤ B * u ^ q := by
    rw [hdelta]
    calc
      |(1 / 2) * (g y - g (y - u • coord d ell)) +
          (1 / 2) * (g y - g (y + u • coord d ell))|
          ≤ |(1 / 2) * (g y - g (y - u • coord d ell))| +
            |(1 / 2) * (g y - g (y + u • coord d ell))| := abs_add_le _ _
      _ = (1 / 2) * |g y - g (y - u • coord d ell)| +
            (1 / 2) * |g y - g (y + u • coord d ell)| := by
            rw [abs_mul, abs_mul]
            norm_num
      _ ≤ (1 / 2) * (B * u ^ q) + (1 / 2) * (B * u ^ q) := by gcongr
      _ = B * u ^ q := by ring
  have hle : u ^ q ≤ h ^ q :=
    Real.rpow_le_rpow hu0.le (by dsimp [u]; linarith) hq0.le
  calc
    |centeredDelta d ell (H ell) g y| ≤ B * u ^ q := by simpa [h, g] using hbound
    _ ≤ B * h ^ q := by
      exact mul_le_mul_of_nonneg_left hle hB

lemma integral_two_mul_rpow {u p : ℝ} (hu : 0 ≤ u) (hp : 0 < p) :
    ∫ v in (0 : ℝ)..u, (2 * v) ^ p = (2 * u) ^ (p + 1) / (2 * (p + 1)) := by
  let F : ℝ → ℝ := fun v => (2 * v) ^ (p + 1) / (2 * (p + 1))
  have hq : 0 ≤ p + 1 := by linarith
  have hFcont : Continuous F := by
    unfold F
    exact (Real.continuous_rpow_const hq).comp (continuous_const.mul continuous_id) |>.div_const _
  have hFderiv : ∀ v ∈ Set.Ioo (0 : ℝ) u, HasDerivAt F ((2 * v) ^ p) v := by
    intro v hv
    have hvpos : 0 < 2 * v := by linarith [hv.1]
    have hlin : HasDerivAt (fun v : ℝ => 2 * v) 2 v := by
      simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
    have hpow : HasDerivAt (fun v : ℝ => (2 * v) ^ (p + 1))
        (2 * (p + 1) * (2 * v) ^ ((p + 1) - 1)) v :=
      hlin.rpow_const (Or.inl hvpos.ne')
    have hF' := hpow.div_const (2 * (p + 1))
    have hval : 2 * (p + 1) * (2 * v) ^ ((p + 1) - 1) / (2 * (p + 1)) = (2 * v) ^ p := by
      have hsub : (p + 1) - 1 = p := by ring
      rw [hsub]
      field_simp
    rw [hval] at hF'
    simpa [F] using hF'
  have hint : IntervalIntegrable (fun v : ℝ => (2 * v) ^ p) volume 0 u := by
    have hcont : Continuous (fun v : ℝ => (2 * v) ^ p) :=
      (Real.continuous_rpow_const hp.le).comp (continuous_const.mul continuous_id)
    exact hcont.continuousOn.intervalIntegrable_of_Icc hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    hFcont.continuousOn hFderiv hint
  rw [hftc]
  dsimp only [F]
  have h0 : (2 * (0 : ℝ)) ^ (p + 1) = 0 := by
    rw [show (2 * (0 : ℝ)) = 0 by norm_num]
    exact Real.zero_rpow (ne_of_gt (by linarith : 0 < p + 1))
  rw [h0]
  ring

lemma centeredDelta_gt_one {d m : ℕ} {s B q : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) (w : Fin m → Fin d)
    {H : Fin d → ℝ} {ell : Fin d} (hHpos : 0 < H ell) (hHle : H ell ≤ 1)
    {y : E d} (hy : y ∈ cube d)
    (hlo : H ell / 2 ≤ y.ofLp ell) (hhi : y.ofLp ell ≤ 1 - H ell / 2)
    (hqgt : 1 < q) (hq2 : q < 2) (hWs : (m : ℝ) + q < s) :
    |centeredDelta d ell (H ell) (fun z => partialDerivWithin w f z) y| ≤
      B * (H ell) ^ q := by
  let h : ℝ := H ell
  let u : ℝ := h / 2
  let g : E d → ℝ := fun z => partialDerivWithin w f z
  let g' : E d → ℝ := fun z => partialDerivWithin (Fin.cons ell w) f z
  let φ : ℝ → E d := fun v => y + v • coord d ell
  have hh0 : 0 < h := hHpos
  have hu0 : 0 < u := by positivity
  have hB : 0 ≤ B := hf.1
  have hm_lt : m < holderOrder s := by
    have h1 : (m : ℝ) + 1 < s := by linarith
    have h2 : m + 1 ≤ holderOrder s :=
      nat_le_holderOrder_of_lt' (by exact_mod_cast h1)
    omega
  have hm_le : m ≤ holderOrder s := le_of_lt hm_lt
  have hm1_le : m + 1 ≤ holderOrder s := by
    have h1 : ((m + 1 : ℕ) : ℝ) < s := by push_cast; linarith
    exact nat_le_holderOrder_of_lt' h1
  have hφcube : ∀ v ∈ Set.Icc (0 : ℝ) u, φ v ∈ cube d := by
    intro v hv
    refine ray_mem_cube_abs hy (l := ell) hlo hhi ?_
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hφcubeneg : ∀ v ∈ Set.Icc (0 : ℝ) u, φ (-v) ∈ cube d := by
    intro v hv
    refine ray_mem_cube_abs hy (l := ell) hlo hhi ?_
    rw [abs_neg, abs_of_nonneg hv.1]
    exact hv.2
  have hcontg : ContinuousOn (fun v : ℝ => g (φ v)) (Set.Icc 0 u) :=
    (cont_partialDerivWithin hf.2.1 hm_le w).comp (by fun_prop) hφcube
  have hcontgneg : ContinuousOn (fun v : ℝ => g (φ (-v))) (Set.Icc 0 u) :=
    (cont_partialDerivWithin hf.2.1 hm_le w).comp (by fun_prop) hφcubeneg
  have hcontg' : ContinuousOn (fun v : ℝ => g' (φ v)) (Set.Icc 0 u) :=
    (cont_partialDerivWithin hf.2.1 hm1_le (Fin.cons ell w)).comp (by fun_prop) hφcube
  have hcontg'neg : ContinuousOn (fun v : ℝ => g' (φ (-v))) (Set.Icc 0 u) :=
    (cont_partialDerivWithin hf.2.1 hm1_le (Fin.cons ell w)).comp (by fun_prop) hφcubeneg
  have hderiv1 : ∀ v ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (fun v : ℝ => g (φ v)) (g' (φ v)) v := by
    intro v hv
    have hvabs : |v| < h / 2 := by
      rw [abs_of_pos hv.1]
      exact hv.2
    simpa [g, g', φ, h] using
      (partialDerivWithin_ray_hasDerivAt hf.2.1 hm_lt w hy hHpos hlo hhi hvabs)
  have hderiv2 : ∀ v ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (fun v : ℝ => g (φ (-v))) (-g' (φ (-v))) v := by
    intro v hv
    have hvabs : |-v| < h / 2 := by
      rw [abs_neg, abs_of_pos hv.1]
      exact hv.2
    have h1 := partialDerivWithin_ray_hasDerivAt hf.2.1 hm_lt w hy hHpos hlo hhi (t := -v) hvabs
    have hneg : HasDerivAt (fun v : ℝ => -v) (-1) v := by
      simpa using (hasDerivAt_id v).neg
    have hcomp := h1.comp v hneg
    have hval : g' (y + -v • coord d ell) * (-1) = -g' (φ (-v)) := by
      simp [g', φ, neg_smul]
    rw [hval] at hcomp
    have hfun : ((fun s : ℝ => partialDerivWithin w f (y + s • coord d ell)) ∘ Neg.neg)
        = (fun v : ℝ => g (φ (-v))) := by
      funext v
      simp [g, φ, neg_smul]
    rw [hfun] at hcomp
    simpa [g, φ, neg_smul] using hcomp
  have hint1 : IntervalIntegrable (fun v : ℝ => g' (φ v)) volume 0 u :=
    hcontg'.intervalIntegrable_of_Icc hu0.le
  have hintgneg : IntervalIntegrable (fun v : ℝ => g' (φ (-v))) volume 0 u :=
    hcontg'neg.intervalIntegrable_of_Icc hu0.le
  have hint2 : IntervalIntegrable (fun v : ℝ => -g' (φ (-v))) volume 0 u :=
    hintgneg.neg
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0.le
    hcontg hderiv1 hint1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0.le
    hcontgneg hderiv2 hint2
  have hInt1 : ∫ v in (0 : ℝ)..u, g' (φ v) = g (φ u) - g (φ 0) := by
    simpa using hftc1
  have hInt2 : ∫ v in (0 : ℝ)..u, g' (φ (-v)) = g (φ 0) - g (φ (-u)) := by
    have h0 : φ (-(0 : ℝ)) = φ 0 := by simp
    have h2 := hftc2
    rw [h0] at h2
    have hneg := intervalIntegral.integral_neg (a := (0 : ℝ)) (b := u)
      (f := fun v : ℝ => g' (φ (-v))) (μ := volume)
    have hkey : ∫ v in (0 : ℝ)..u, g' (φ (-v)) =
        -(∫ v in (0 : ℝ)..u, -g' (φ (-v))) := by
      rw [hneg]; ring
    rw [hkey, h2]
    ring
  have hphi0 : φ 0 = y := by ext i; simp [φ]
  have hphiu : φ u = y + u • coord d ell := rfl
  have hphim : φ (-u) = y - u • coord d ell := by
    ext i
    simp [φ, sub_eq_add_neg, neg_smul]
  have hdelta : centeredDelta d ell h g y =
      -(1 / 2) * ∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v))) := by
    unfold centeredDelta
    have hsub := intervalIntegral.integral_sub hint1 hintgneg
    rw [hsub, hInt1, hInt2]
    have h1 : φ u = y + (h / 2) • coord d ell := by dsimp [φ, u]
    have h2 : φ (-u) = y - (h / 2) • coord d ell := by
      dsimp [φ, u]
      rw [neg_smul, sub_eq_add_neg]
    rw [hphi0, h1, h2]
    ring
  have hq1pos : 0 < q - 1 := by linarith
  have hq1le : q - 1 ≤ 1 := by linarith
  have hWs' : ((m + 1 : ℕ) : ℝ) + (q - 1) < s := by push_cast; linarith
  have hpt_bound : ∀ v ∈ Set.Icc (0 : ℝ) u,
      |g' (φ v) - g' (φ (-v))| ≤ B * (2 * v) ^ (q - 1) := by
    intro v hv
    have hcol : ∀ i : Fin d, i ≠ ell → (φ v).ofLp i = (φ (-v)).ofLp i := by
      intro i hi
      change (y + v • coord d ell).ofLp i = (y + (-v) • coord d ell).ofLp i
      rw [rayPlus_apply, rayPlus_apply]
      simp [hi]
    have hinc := partialDerivWithin_axis_increment_le hf hs (Fin.cons ell w)
      hq1pos hq1le hWs' (hφcube v hv) (hφcubeneg v hv) hcol
    have hdiff : (φ v).ofLp ell - (φ (-v)).ofLp ell = 2 * v := by
      change (y + v • coord d ell).ofLp ell - (y + (-v) • coord d ell).ofLp ell = 2 * v
      rw [rayPlus_apply, rayPlus_apply]
      simp
      ring
    rw [hdiff] at hinc
    have h2vnonneg : 0 ≤ 2 * v := by linarith [hv.1]
    rw [abs_of_nonneg h2vnonneg] at hinc
    simpa [g'] using hinc
  have hint_abs : IntervalIntegrable (fun v : ℝ => |g' (φ v) - g' (φ (-v))|) volume 0 u :=
    (hcontg'.sub hcontg'neg).abs.intervalIntegrable_of_Icc hu0.le
  have hint_rhs : IntervalIntegrable (fun v : ℝ => B * (2 * v) ^ (q - 1)) volume 0 u := by
    have hcont : ContinuousOn (fun v : ℝ => B * (2 * v) ^ (q - 1)) (Set.Icc 0 u) :=
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ q - 1)).comp
        (continuous_const.mul continuous_id))).continuousOn
    exact hcont.intervalIntegrable_of_Icc hu0.le
  have hint_le : ∫ v in (0 : ℝ)..u, |g' (φ v) - g' (φ (-v))| ≤
      ∫ v in (0 : ℝ)..u, B * (2 * v) ^ (q - 1) :=
    intervalIntegral.integral_mono_on hu0.le hint_abs hint_rhs hpt_bound
  have hint_norm : |∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v)))| ≤
      ∫ v in (0 : ℝ)..u, |g' (φ v) - g' (φ (-v))| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun v : ℝ => g' (φ v) - g' (φ (-v))) (a := (0 : ℝ)) (b := u)
        (μ := volume) hu0.le
  have hint_const : ∫ v in (0 : ℝ)..u, B * (2 * v) ^ (q - 1) =
      B * ((2 * u) ^ q / (2 * q)) := by
    rw [intervalIntegral.integral_const_mul]
    have := integral_two_mul_rpow (u := u) hu0.le (p := q - 1) hq1pos
    have h1 : (q - 1) + 1 = q := by ring
    rw [h1] at this
    rw [this]
  have hint_final : |∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v)))| ≤
      B * ((2 * u) ^ q / (2 * q)) := by
    calc
      |∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v)))|
          ≤ ∫ v in (0 : ℝ)..u, |g' (φ v) - g' (φ (-v))| := hint_norm
      _ ≤ ∫ v in (0 : ℝ)..u, B * (2 * v) ^ (q - 1) := hint_le
      _ = B * ((2 * u) ^ q / (2 * q)) := hint_const
  have hdelta_abs : |centeredDelta d ell h g y| =
      (1 / 2) * |∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v)))| := by
    rw [hdelta, abs_mul, abs_neg]
    norm_num
  have h2u : 2 * u = h := by dsimp [u]; ring
  rw [h2u] at hint_final
  have hBq : 0 ≤ B * h ^ q := mul_nonneg hB (Real.rpow_nonneg hh0.le q)
  have hQ : 1 < 4 * q := by linarith
  have hdiv : B * h ^ q / (4 * q) ≤ B * h ^ q := by
    have h := div_le_self hBq (le_of_lt hQ)
    have hden : 0 < 4 * q := by linarith
    simpa [hden.ne'] using h
  calc
    |centeredDelta d ell (H ell) g y| = |centeredDelta d ell h g y| := by
      simp [h]
    _ = (1 / 2) * |∫ v in (0 : ℝ)..u, (g' (φ v) - g' (φ (-v)))| := hdelta_abs
    _ ≤ (1 / 2) * (B * (h ^ q / (2 * q))) := by gcongr
    _ = B * h ^ q / (4 * q) := by
      have hqne : q ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ B * h ^ q := hdiv
    _ = B * (H ell) ^ q := by simp [h]

end LipschitzNN
