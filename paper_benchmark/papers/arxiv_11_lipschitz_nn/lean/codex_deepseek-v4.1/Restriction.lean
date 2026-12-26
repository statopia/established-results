import ScratchCheck

set_option maxHeartbeats 4000000
open Set
open scoped BigOperators

namespace LipschitzNN

/-! ## Restricting Hölder functions to coordinate slices -/

noncomputable def slicePiIncl {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := if h : i ∈ A then x (e.symm ⟨i, h⟩) else 0
  map_add' := by
    intro x y
    ext i
    by_cases h : i ∈ A <;> simp [h]
  map_smul' := by
    intro c x
    ext i
    by_cases h : i ∈ A <;> simp [h]

noncomputable def sliceCLM {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) : E r →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (slicePiIncl A e)).comp
      (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap)

noncomputable def sliceBase {d : ℕ} (A : Finset (Fin d)) (fixed : Fin d → ℝ) : E d :=
  WithLp.toLp 2 (fun i => if i ∈ A then 0 else fixed i)

noncomputable def sliceEmbed {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ) (x : E r) : E d :=
  sliceBase A fixed + sliceCLM A e x

lemma sliceEmbed_ofLp {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ) (x : E r) (i : Fin d) :
    (sliceEmbed A e fixed x).ofLp i =
      if h : i ∈ A then x.ofLp (e.symm ⟨i, h⟩) else fixed i := by
  classical
  by_cases hi : i ∈ A <;>
    simp [sliceEmbed, sliceBase, sliceCLM, slicePiIncl, EuclideanSpace.equiv, hi]

lemma sliceCLM_coord {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (j : Fin r) :
    sliceCLM A e (coord r j) = coord d (e j).1 := by
  have hcoord : ∀ (x : E r) (i : Fin d),
      (sliceCLM A e x).ofLp i =
        if h : i ∈ A then x.ofLp (e.symm ⟨i, h⟩) else 0 := by
    intro x i
    classical
    by_cases hi : i ∈ A <;>
      simp [sliceCLM, slicePiIncl, EuclideanSpace.equiv, hi]
  ext i
  classical
  rw [hcoord, coord_apply]
  by_cases hi : i ∈ A
  · have hiff : e.symm ⟨i, hi⟩ = j ↔ i = (e j).1 := by
      constructor
      · intro h
        have := congrArg (fun k => (e k).1) h
        simpa using this
      · intro h
        have hj : j = e.symm (e j) := by simp
        rw [hj]
        have hsub : (⟨i, hi⟩ : {i : Fin d // i ∈ A}) = e j := by
          apply Subtype.ext
          simpa using h
        simpa using congrArg e.symm hsub
    rw [dif_pos hi]
    by_cases h : e.symm ⟨i, hi⟩ = j
    · have h' : i = (e j).1 := hiff.mp h
      simp [coord_apply, h']
    · have h' : i ≠ (e j).1 := fun h' => h (hiff.mpr h')
      simp [coord_apply, h, h']
  · have hne : i ≠ (e j).1 := by
      intro h
      apply hi
      rw [h]
      exact (e j).2
    rw [dif_neg hi]
    simp [hne]

lemma sliceEmbed_mem_cube {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) {fixed : Fin d → ℝ}
    (hfixed : ∀ i, i ∉ A → 0 ≤ fixed i ∧ fixed i ≤ 1)
    {x : E r} (hx : x ∈ cube r) : sliceEmbed A e fixed x ∈ cube d := by
  intro i
  rw [sliceEmbed_ofLp]
  by_cases hi : i ∈ A
  · rw [dif_pos hi]
    exact hx (e.symm ⟨i, hi⟩)
  · rw [dif_neg hi]
    exact hfixed i hi

lemma sliceEmbed_preimage_cube {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ)
    (hfixed : ∀ i, i ∉ A → 0 ≤ fixed i ∧ fixed i ≤ 1) :
    sliceEmbed A e fixed ⁻¹' cube d = cube r := by
  ext x
  constructor
  · intro hx j
    have hi := hx (e j).1
    have hmem : (e j).1 ∈ A := (e j).2
    simpa [sliceEmbed_ofLp, hmem] using hi
  · intro hx
    exact sliceEmbed_mem_cube A e hfixed hx

noncomputable def sliceAffine {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ) : E r →ᴬ[ℝ] E d where
  toFun := sliceEmbed A e fixed
  linear := (sliceCLM A e).toLinearMap
  map_vadd' := by
    intro p v
    change sliceEmbed A e fixed (v + p) = sliceCLM A e v + sliceEmbed A e fixed p
    simp [sliceEmbed, map_add]
    abel
  cont := (continuous_const.add (sliceCLM A e).continuous)

lemma iteratedFDerivWithin_sliceEmbed {r d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ)
    (hfixed : ∀ i, i ∉ A → 0 ≤ fixed i ∧ fixed i ≤ 1)
    {x : E r} (hx : x ∈ cube r) {m : ℕ} (hm : m ≤ u) :
    iteratedFDerivWithin ℝ m (fun y => f (sliceEmbed A e fixed y)) (cube r) x =
      (iteratedFDerivWithin ℝ m f (cube d) (sliceEmbed A e fixed x)).compContinuousLinearMap
        (fun _ => sliceCLM A e) := by
  let g := sliceAffine A e fixed
  have hpre : g ⁻¹' cube d = cube r := by
    simpa [g, sliceAffine] using sliceEmbed_preimage_cube A e fixed hfixed
  have hfser := hf.ftaylorSeriesWithin (cube_uniqueDiffOn d)
  have hcomp := hfser.comp_continuousAffineMap g
  rw [hpre] at hcomp
  have hm' : (m : WithTop ℕ∞) ≤ (u : WithTop ℕ∞) := by exact_mod_cast hm
  have hiter : iteratedFDerivWithin ℝ m (fun y => f (sliceEmbed A e fixed y)) (cube r) x =
      (ftaylorSeriesWithin ℝ f (cube d) (g x) m).compContinuousLinearMap
        (fun _ => g.contLinear) := by
    change iteratedFDerivWithin ℝ m (f ∘ ⇑g) (cube r) x = _
    exact (hcomp.eq_iteratedFDerivWithin_of_uniqueDiffOn hm'
      (cube_uniqueDiffOn r) hx).symm
  have hxmem : sliceEmbed A e fixed x ∈ cube d := sliceEmbed_mem_cube A e hfixed hx
  have hfval : ftaylorSeriesWithin ℝ f (cube d) (g x) m =
      iteratedFDerivWithin ℝ m f (cube d) (g x) :=
    (hfser.eq_iteratedFDerivWithin_of_uniqueDiffOn hm' (cube_uniqueDiffOn d) hxmem).symm
  rw [hiter, hfval]
  rfl

lemma partialDerivWithin_sliceEmbed {r d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ)
    (hfixed : ∀ i, i ∉ A → 0 ≤ fixed i ∧ fixed i ≤ 1)
    {m : ℕ} (hm : m ≤ u) (w : Fin m → Fin r) {x : E r} (hx : x ∈ cube r) :
    partialDerivWithin w (fun y => f (sliceEmbed A e fixed y)) x =
      partialDerivWithin (fun j => (e (w j)).1) f (sliceEmbed A e fixed x) := by
  unfold partialDerivWithin
  rw [iteratedFDerivWithin_sliceEmbed hf A e fixed hfixed hx hm]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  exact sliceCLM_coord A e (w j)

lemma norm_sliceEmbed_sub {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ) (x y : E r) :
    ‖sliceEmbed A e fixed x - sliceEmbed A e fixed y‖ = ‖x - y‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hcoord : ∀ i : Fin d,
      (sliceEmbed A e fixed x - sliceEmbed A e fixed y).ofLp i =
        if h : i ∈ A then (x - y).ofLp (e.symm ⟨i, h⟩) else 0 := by
    intro i
    by_cases hi : i ∈ A
    · simp [sliceEmbed_ofLp, hi, PiLp.sub_apply]
    · simp [sliceEmbed_ofLp, hi, PiLp.sub_apply]
  calc
    (∑ i : Fin d, ‖(sliceEmbed A e fixed x - sliceEmbed A e fixed y).ofLp i‖ ^ 2)
        = ∑ i : Fin d, if h : i ∈ A then
            ‖(x - y).ofLp (e.symm ⟨i, h⟩)‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hcoord i]
          by_cases hi : i ∈ A <;> simp [hi]
    _ = ∑ i : {i : Fin d // i ∈ A}, ‖(x - y).ofLp (e.symm i)‖ ^ 2 := by
          let f : Fin d → ℝ := fun i =>
            if h : i ∈ A then ‖(x - y).ofLp (e.symm ⟨i, h⟩)‖ ^ 2 else 0
          change (∑ i : Fin d, f i) = _
          have hsubset : (∑ i ∈ A, f i) = ∑ i : Fin d, f i := by
            exact Finset.sum_subset (Finset.subset_univ A)
              (by intro i _ hi; simp [f, hi])
          rw [← hsubset, ← Finset.sum_coe_sort A f]
          refine Finset.sum_congr rfl ?_
          intro i _
          simp [f, i.2]
    _ = (∑ i : Fin r, ‖(x - y).ofLp i‖ ^ 2) := by
          exact Fintype.sum_equiv e.symm
            (fun i : {i : Fin d // i ∈ A} => ‖(x - y).ofLp (e.symm i)‖ ^ 2)
            (fun j : Fin r => ‖(x - y).ofLp j‖ ^ 2)
            (fun _ => rfl)

lemma restriction_inHolder {r d : ℕ} {s : ℝ} {B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) {fixed : Fin d → ℝ}
    (hfixed : ∀ i, i ∉ A → 0 ≤ fixed i ∧ fixed i ≤ 1) :
    InHolder r s B (fun y => f (sliceEmbed A e fixed y)) := by
  classical
  let g : E r → ℝ := fun y => f (sliceEmbed A e fixed y)
  refine ⟨hf.1, ?_, ?_, ?_⟩
  · let hmap := sliceAffine A e fixed
    have hpre : hmap ⁻¹' cube d = cube r := by
      simpa [sliceAffine] using sliceEmbed_preimage_cube A e fixed hfixed
    have hcomp := (hf.2.1.ftaylorSeriesWithin (cube_uniqueDiffOn d)).comp_continuousAffineMap hmap
    rw [hpre] at hcomp
    exact hcomp.contDiffOn
  · intro k hk w x hx
    have heq := partialDerivWithin_sliceEmbed hf.2.1 A e fixed hfixed hk w hx
    calc
      |partialDerivWithin w g x| = |partialDerivWithin (fun j => (e (w j)).1) f
          (sliceEmbed A e fixed x)| := by rw [heq]
      _ ≤ B := hf.2.2.1 k hk (fun j => (e (w j)).1)
            (sliceEmbed A e fixed x) (sliceEmbed_mem_cube A e hfixed hx)
  · intro w x hx y hy hxy
    have hx' := partialDerivWithin_sliceEmbed hf.2.1 A e fixed hfixed
      (Nat.le_refl (holderOrder s)) w hx
    have hy' := partialDerivWithin_sliceEmbed hf.2.1 A e fixed hfixed
      (Nat.le_refl (holderOrder s)) w hy
    have hembed_ne : sliceEmbed A e fixed x ≠ sliceEmbed A e fixed y := by
      intro h
      apply hxy
      have hsub : sliceEmbed A e fixed x - sliceEmbed A e fixed y = 0 := sub_eq_zero.mpr h
      have hnorm := norm_sliceEmbed_sub A e fixed x y
      rw [hsub, norm_zero] at hnorm
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
    calc
      |partialDerivWithin w g x - partialDerivWithin w g y|
          = |partialDerivWithin (fun j => (e (w j)).1) f (sliceEmbed A e fixed x) -
              partialDerivWithin (fun j => (e (w j)).1) f (sliceEmbed A e fixed y)| := by
                rw [hx', hy']
      _ ≤ B * ‖sliceEmbed A e fixed x - sliceEmbed A e fixed y‖ ^ holderExp s :=
            hf.2.2.2 (fun j => (e (w j)).1)
              (sliceEmbed A e fixed x) (sliceEmbed_mem_cube A e hfixed hx)
              (sliceEmbed A e fixed y) (sliceEmbed_mem_cube A e hfixed hy) hembed_ne
      _ = B * ‖x - y‖ ^ holderExp s := by rw [norm_sliceEmbed_sub]

end LipschitzNN
