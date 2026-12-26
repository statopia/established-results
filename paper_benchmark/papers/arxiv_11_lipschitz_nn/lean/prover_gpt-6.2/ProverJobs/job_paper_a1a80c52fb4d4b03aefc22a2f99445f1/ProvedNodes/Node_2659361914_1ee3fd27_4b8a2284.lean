import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1145379210_fecbce5f_6db3b234
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem holder_iterated_partial_eq_canonical_1ee3fd27 : ∀ (r : ℕ) (hr : 1 ≤ r) (s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (g : UnitCube r → ℝ) (hg : g ∈ HolderClass r s B)
    (L : List (Fin r)) (hL : L.length ≤ Nat.ceil s - 1),
    iteratedPartialExists L g ∧
      iteratedPartial L g = multiPartial (fun q : Fin r => L.count q) g := by
  /- @proof-region region.target-node.session.f105cb755e9e1d2a begin -/
  classical
  intro r hr s B hs hB g hg L hL
  let u := Nat.ceil s - 1
  change L.length ≤ u at hL
  change (∀ w : Fin r → ℕ, (∑ j : Fin r, w j) ≤ u →
      iteratedPartialExists (partialIndices w) g ∧ ∀ x, |multiPartial w g x| ≤ B) ∧
    (∀ w : Fin r → ℕ, (∑ j : Fin r, w j) = u →
      ∀ x y : UnitCube r, x ≠ y →
        |multiPartial w g x - multiPartial w g y| / Real.rpow (cubeDist x y) (s - (u : ℝ)) ≤ B) at hg
  have countCanonical (w : Fin r → ℕ) (q : Fin r) : (partialIndices w).count q = w q := by
    rw [partialIndices, List.count_flatMap]
    have aux (A : List (Fin r)) (hA : A.Nodup) :
        (A.map (List.count q ∘ fun j => List.replicate (w j) j)).sum =
          if q ∈ A then w q else 0 := by
      induction A with
      | nil => simp
      | cons a A ih =>
        rcases List.nodup_cons.mp hA with ⟨hna, hn⟩
        by_cases e : a = q
        · subst a
          simp [ih hn, hna, List.count_replicate]
        · simp [ih hn, e, Ne.symm e, List.count_replicate]
    rw [aux _ (List.nodup_finRange r), if_pos (List.mem_finRange q)]
  have sumCounts (A : List (Fin r)) : (∑ q : Fin r, A.count q) = A.length := by
    rw [← List.sum_toFinset_count_eq_length A]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    exact List.count_eq_zero.mpr (by simpa using hq)
  have canonicalPerm (A : List (Fin r)) : (partialIndices (fun q => A.count q)).Perm A := by
    exact List.perm_iff_count.mpr (countCanonical _)
  let I := Set.Icc (0 : ℝ) 1
  let ext (f : UnitCube r → ℝ) (z : Fin r → ℝ) : ℝ :=
    f (fun q => ⟨max 0 (min 1 (z q)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
  let X (x : UnitCube r) : Fin r → ℝ := fun q => (x q : ℝ)
  let shift (z : Fin r → ℝ) (p : Fin r × ℝ) : Fin r → ℝ :=
    fun q => z q + (if q = p.1 then p.2 else 0)
  let D (p : Fin r × ℝ) (F : (Fin r → ℝ) → ℝ) (z : Fin r → ℝ) :=
    (F (shift z p) - F z) / p.2
  let budget (A : List (Fin r × ℝ)) := (A.map (fun p => |p.2|)).sum
  let lo (A : List (Fin r × ℝ)) (q : Fin r) :=
    (A.map (fun p => if p.1 = q then min 0 p.2 else 0)).sum
  let hi (A : List (Fin r × ℝ)) (q : Fin r) :=
    (A.map (fun p => if p.1 = q then max 0 p.2 else 0)).sum
  let fits (A : List (Fin r × ℝ)) (z : Fin r → ℝ) :=
    ∀ q, 0 ≤ z q + lo A q ∧ z q + hi A q ≤ 1
  have ext_eq (f : UnitCube r → ℝ) (x : UnitCube r) : ext f (X x) = f x := by
    unfold ext
    apply congrArg f
    funext q
    apply Subtype.ext
    change max 0 (min 1 (x q : ℝ)) = (x q : ℝ)
    rw [min_eq_right (x q).property.2, max_eq_right (x q).property.1]
  have matchSteps (C : List (Fin r)) (A : List (Fin r × ℝ))
      (h : C.Perm (A.map Prod.fst)) :
      ∃ T : List (Fin r × ℝ), T.Perm A ∧ T.map Prod.fst = C := by
    induction C generalizing A with
    | nil =>
      cases A with
      | nil => exact ⟨[], List.Perm.nil, rfl⟩
      | cons p A => simpa using h.length_eq
    | cons i C ih =>
      have hi : i ∈ A.map Prod.fst := h.mem_iff.mp (by simp)
      rcases List.mem_map.mp hi with ⟨p, hp, hpi⟩
      have e := List.perm_cons_erase hp
      have hc := h.trans (e.map Prod.fst)
      change (i :: C).Perm (p.1 :: (A.erase p).map Prod.fst) at hc
      rw [hpi] at hc
      obtain ⟨T, hT, hmap⟩ := ih _ hc.cons_inv
      exact ⟨p :: T, (List.Perm.cons p hT).trans e.symm, by simp [hmap, hpi]⟩
  have sample (C : List (Fin r)) (A : List (Fin r × ℝ)) (z : Fin r → ℝ)
      (hp : (A.map Prod.fst).Perm C.reverse)
      (hn : ∀ p ∈ A, (p : Fin r × ℝ).2 ≠ 0) (hf : fits A z)
      (hC : iteratedPartialExists C g) :
      ∃ y : UnitCube r, A.foldr D (ext g) z = iteratedPartial C g y ∧
        ∀ q : Fin r, |(y q : ℝ) - z q| ≤ budget A := by
    obtain ⟨T, hT, he⟩ := matchSteps _ _ hp.symm
    have he' : (T.map Prod.fst).reverse = C := by rw [he, List.reverse_reverse]
    obtain ⟨y, hy, hb⟩ := mixed_box_difference_mean_value_fecbce5f r g z A T hT hn hf (he' ▸ hC)
    rw [he'] at hy
    exact ⟨y, hy, fun q => (hb q).2.2⟩
  have lo_nonpos (A : List (Fin r × ℝ)) (q : Fin r) : lo A q ≤ 0 := by
    induction A with
    | nil => rfl
    | cons p A ih =>
      change (if p.1 = q then min 0 p.2 else 0) + lo A q ≤ 0
      split <;> linarith [min_le_left 0 p.2]
  have hi_nonneg (A : List (Fin r × ℝ)) (q : Fin r) : 0 ≤ hi A q := by
    induction A with
    | nil => rfl
    | cons p A ih =>
      change 0 ≤ (if p.1 = q then max 0 p.2 else 0) + hi A q
      split <;> linarith [le_max_left 0 p.2]
  have fitPoint (A : List (Fin r × ℝ)) (z : Fin r → ℝ) (hf : fits A z) :
      ∀ q, z q ∈ I := by
    intro q
    obtain ⟨hl, hh⟩ := hf q
    exact ⟨by linarith [lo_nonpos A q], by linarith [hi_nonneg A q]⟩
  have fitTail (p : Fin r × ℝ) (A : List (Fin r × ℝ)) (z : Fin r → ℝ)
      (hf : fits (p :: A) z) : fits A z ∧ fits A (shift z p) := by
    have hl (q : Fin r) := (hf q).1
    have hh (q : Fin r) := (hf q).2
    constructor <;> intro q <;> specialize hl q <;> specialize hh q <;>
      change 0 ≤ z q + ((if p.1 = q then min 0 p.2 else 0) + lo A q) at hl <;>
      change z q + ((if p.1 = q then max 0 p.2 else 0) + hi A q) ≤ 1 at hh <;>
      by_cases e : p.1 = q
    all_goals
      first
      | subst q
        simp [shift] at hl hh ⊢
      | have e' : q ≠ p.1 := Ne.symm e
        simp [e, e', shift] at hl hh ⊢
      constructor <;> linarith [min_le_left (0 : ℝ) p.2, min_le_right (0 : ℝ) p.2,
        le_max_left (0 : ℝ) p.2, le_max_right (0 : ℝ) p.2]
  have fitAppend (A U : List (Fin r × ℝ)) (z : Fin r → ℝ) :
      fits (A ++ U) z ↔
        ∀ q, 0 ≤ z q + lo A q + lo U q ∧ z q + hi A q + hi U q ≤ 1 := by
    simp only [fits, lo, hi, List.map_append, List.sum_append, add_assoc]
  have boxWidth (A : List (Fin r × ℝ)) (q : Fin r) : hi A q - lo A q ≤ budget A := by
    induction A with
    | nil => simp [hi, lo, budget]
    | cons p A ih =>
      change ((if p.1 = q then max 0 p.2 else 0) + hi A q) -
        ((if p.1 = q then min 0 p.2 else 0) + lo A q) ≤ |p.2| + budget A
      by_cases e : p.1 = q
      · simp only [e, if_true]
        have hh : max 0 p.2 - min 0 p.2 = |p.2| := by simpa using max_sub_min_eq_abs 0 p.2
        linarith
      · simp only [e, if_false, zero_add]
        linarith [abs_nonneg p.2]
  have fitSmall (A : List (Fin r × ℝ)) (z : Fin r → ℝ) (i : Fin r) (δ : ℝ)
      (hf : fits A z) (hb : budget A < δ) (hδ : δ ≤ 1) :
      ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∃ η > 0, ∀ t : ℝ, 0 < t → t < η →
        fits (A ++ [(i,c*t)]) z ∧ budget (A ++ [(i,c*t)]) < δ := by
    obtain ⟨hl, hh⟩ := hf i
    have hw := boxWidth A i
    by_cases hhi : z i + hi A i < 1
    · refine ⟨1, Or.inl rfl, min (1 - (z i + hi A i)) (δ - budget A), lt_min (sub_pos.mpr hhi) (sub_pos.mpr hb), ?_⟩
      intro t ht hη
      have h₁ := lt_of_lt_of_le hη (min_le_left _ _)
      have h₂ := lt_of_lt_of_le hη (min_le_right _ _)
      constructor
      · apply (fitAppend _ _ _).2
        intro q
        by_cases e : i = q
        · subst q
          simp [lo, hi, min_eq_left ht.le, max_eq_right ht.le] at hl hh ⊢
          exact ⟨hl, by linarith⟩
        · simpa [lo, hi, e] using hf q
      · have h : budget A + t < δ := by linarith
        simpa [budget, List.map_append, List.sum_append, abs_of_pos ht] using h
    · have hlo : 0 < z i + lo A i := by linarith
      refine ⟨-1, Or.inr rfl, min (z i + lo A i) (δ - budget A), lt_min hlo (sub_pos.mpr hb), ?_⟩
      intro t ht hη
      have h₁ := lt_of_lt_of_le hη (min_le_left _ _)
      have h₂ := lt_of_lt_of_le hη (min_le_right _ _)
      constructor
      · apply (fitAppend _ _ _).2
        intro q
        by_cases e : i = q
        · subst q
          have ht' : -t ≤ 0 := by linarith
          simp [lo, hi, min_eq_right ht', max_eq_left ht'] at hl hh ⊢
          exact ⟨by linarith, hh⟩
        · simpa [lo, hi, e] using hf q
      · have h : budget A + t < δ := by linarith
        simpa [budget, List.map_append, List.sum_append, abs_of_pos ht] using h
  have shiftUpdate (x : UnitCube r) (i : Fin r) (h : ℝ)
      (ht : (x i : ℝ) + h ∈ I) :
      shift (X x) (i,h) = X (Function.update x i ⟨(x i : ℝ) + h, ht⟩) := by
    funext q
    by_cases e : q = i
    · subst q
      simp [X, shift]
    · simp [X, shift, e, Function.update_of_ne]
  have stepSlope (f : UnitCube r → ℝ) (x : UnitCube r) (i : Fin r) (h : ℝ)
      (ht : (x i : ℝ) + h ∈ I) :
      D (i,h) (ext f) (X x) = slope (coordSlice f i x) (x i : ℝ) ((x i : ℝ) + h) := by
    rw [slope_def_field]
    change (ext f (shift (X x) (i,h)) - ext f (X x)) / h = _
    rw [shiftUpdate x i h ht, ext_eq, ext_eq]
    have hs' : (x i : ℝ) + h - (x i : ℝ) = h := by ring
    have ht' : (x i : ℝ) + h ∈ Set.Icc (0 : ℝ) 1 := ht
    simp only [coordSlice, dif_pos ht', dif_pos (x i).property, hs']
    have up : Function.update x i (x i) = x := by
      funext q
      by_cases e : q = i <;> simp [e, Function.update_of_ne]
    rw [up]
  have foldLimit (A : List (Fin r × ℝ)) (z : Fin r → ℝ)
      (f : UnitCube r → ℝ) (i : Fin r)
      (hd : ∀ x : UnitCube r, DifferentiableWithinAt ℝ (coordSlice f i x) I (x i : ℝ))
      (c η : ℝ) (hc : c = 1 ∨ c = -1) (hη : 0 < η)
      (hf : ∀ t : ℝ, 0 < t → t < η → fits (A ++ [(i,c*t)]) z) :
      Filter.Tendsto (fun t : ℝ => A.foldr D (D (i,c*t) (ext f)) z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.foldr D (ext (coordPartial i f)) z)) := by
    induction A generalizing z with
    | nil =>
      have h₀ := hf (η / 2) (by linarith) (by linarith)
      let x : UnitCube r := fun q => ⟨z q, fitPoint _ _ h₀ q⟩
      have hx : X x = z := rfl
      rw [← hx]
      simp only [List.foldr_nil, ext_eq]
      have hv := hasDerivWithinAt_iff_tendsto_slope.mp (hd x).hasDerivWithinAt
      rw [Metric.tendsto_nhdsWithin_nhds] at hv ⊢
      intro ε hε
      obtain ⟨a, ha, hav⟩ := hv ε hε
      refine ⟨min a η, lt_min ha hη, ?_⟩
      intro t ht hta
      have ht' : 0 < t := ht
      rw [Real.dist_eq, sub_zero, abs_of_pos ht'] at hta
      have htη := lt_of_lt_of_le hta (min_le_right a η)
      have hw := (fitTail (i,c*t) [] z (hf t ht' htη)).2
      have htI : (x i : ℝ) + c*t ∈ I := by simpa [shift, x] using fitPoint _ _ hw i
      rw [stepSlope f x i (c*t) htI]
      apply hav
      · refine ⟨htI, ?_⟩
        simp only [Set.mem_singleton_iff]
        rcases hc with rfl | rfl <;> intro h <;> simp at h <;> linarith
      · rw [Real.dist_eq]
        have he : (x i : ℝ) + c*t - (x i : ℝ) = c*t := by ring
        rw [he]
        rcases hc with rfl | rfl <;> simpa [abs_of_pos ht'] using lt_of_lt_of_le hta (min_le_left a η)
    | cons p A ih =>
      have h₀ := ih z (fun t ht hlt => (fitTail p (A ++ [(i,c*t)]) z (hf t ht hlt)).1)
      have h₁ := ih (shift z p) (fun t ht hlt => (fitTail p (A ++ [(i,c*t)]) z (hf t ht hlt)).2)
      exact (h₁.sub h₀).div_const p.2
  let admiss (A : List (Fin r × ℝ)) (z : Fin r → ℝ) (δ : ℝ) :=
    fits A z ∧ budget A < δ ∧ ∀ p : Fin r × ℝ, p ∈ A → p.2 ≠ 0
  have removeSteps (K : List (Fin r)) (δ : ℝ) (hδ : δ ≤ 1) (z : Fin r → ℝ)
      (S : Set ℝ) (hS : IsClosed S) (hex : iteratedPartialExists K g)
      (Q : List (Fin r))
      (h : ∀ A : List (Fin r × ℝ), (A.map Prod.fst).Perm (Q ++ K.reverse) →
        admiss A z δ → A.foldr D (ext g) z ∈ S) :
      ∀ A : List (Fin r × ℝ), (A.map Prod.fst).Perm Q → admiss A z δ →
        A.foldr D (ext (iteratedPartial K g)) z ∈ S := by
    induction K generalizing Q with
    | nil => simpa [iteratedPartial] using h
    | cons i K ih =>
      obtain ⟨hexK, hdiff⟩ := hex
      have h' : ∀ U : List (Fin r × ℝ), (U.map Prod.fst).Perm ((Q ++ [i]) ++ K.reverse) →
          admiss U z δ → U.foldr D (ext g) z ∈ S := by
        intro U hU ha
        apply h U _ ha
        rw [List.reverse_cons]
        apply hU.trans
        rw [List.append_assoc]
        exact List.Perm.append_left Q List.perm_append_comm
      have hK := ih hexK (Q ++ [i]) h'
      intro A hp ha
      obtain ⟨hf, hb, hn⟩ := ha
      obtain ⟨c, hc, η, hη, hfit⟩ := fitSmall A z i δ hf hb hδ
      have hv := foldLimit A z (iteratedPartial K g) i hdiff c η hc hη
        (fun t h₁ h₂ => (hfit t h₁ h₂).1)
      let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
      letI : F.NeBot := nhdsGT_neBot _
      have ht : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
      have ht' : ∀ᶠ t in F, t < η :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hη)
      apply hS.mem_of_tendsto hv
      filter_upwards [ht, ht'] with t h₁ h₂
      have hu : admiss (A ++ [(i,c*t)]) z δ := by
        obtain ⟨hfit', hb'⟩ := hfit t h₁ h₂
        refine ⟨hfit', hb', ?_⟩
        intro p hp'
        rcases List.mem_append.mp hp' with hm | hm
        · exact hn p hm
        · simp only [List.mem_singleton] at hm
          subst p
          rcases hc with rfl | rfl <;> simp [h₁.ne']
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using
        hK (A ++ [(i,c*t)]) (by simpa only [List.map_append, List.map_cons, List.map_nil] using
          (List.Perm.append_right [i] hp)) hu
  let next (w : Fin r → ℕ) (i : Fin r) (q : Fin r) := w q + if i = q then 1 else 0
  have countNext (w : Fin r → ℕ) (i q : Fin r) :
      (i :: partialIndices w).count q = next w i q := by
    simp [List.count_cons, countCanonical, next]
  have sumNext (w : Fin r → ℕ) (i : Fin r) :
      (∑ q : Fin r, next w i q) = (∑ q : Fin r, w q) + 1 := by
    simp only [next, Finset.sum_add_distrib]
    simp [eq_comm]
  have boundSlope (w : Fin r → ℕ) (i : Fin r) (hw : (∑ q, w q) < u)
      (x : UnitCube r) (h δ : ℝ) (hδ : δ ≤ 1) (hh : h ≠ 0)
      (hb : |h| < δ) (ht : (x i : ℝ) + h ∈ I)
      (S : Set ℝ) (hS : IsClosed S)
      (hval : ∀ y : UnitCube r, (∀ q, |(y q : ℝ) - (x q : ℝ)| < δ) →
        multiPartial (next w i) g y ∈ S) :
      slope (coordSlice (multiPartial w g) i x) (x i : ℝ) ((x i : ℝ) + h) ∈ S := by
    let K := partialIndices w
    let C := partialIndices (next w i)
    have hpC (A : List (Fin r × ℝ)) (hp : (A.map Prod.fst).Perm ([i] ++ K.reverse)) :
        (A.map Prod.fst).Perm C.reverse := by
      apply hp.trans
      apply List.perm_iff_count.mpr
      intro q
      have hc : C.count q = (i :: K).count q := by rw [countNext]; exact countCanonical _ _
      simpa [List.count_cons, List.count_reverse, Nat.add_comm] using hc.symm
    have h₁ := (hg.1 w hw.le).1
    have h₂ := (hg.1 (next w i) (by rw [sumNext]; omega)).1
    have hf : fits [(i,h)] (X x) := by
      intro q
      by_cases e : i = q
      · subst q
        simp only [lo, hi, X, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Prod.fst, Prod.snd, if_pos rfl, add_zero]
        obtain ⟨hl, hu⟩ := ht
        by_cases hsign : 0 ≤ h
        · simp [min_eq_left hsign, max_eq_right hsign, (x i).property.1, hu]
        · have hsign' := (le_of_not_ge hsign : h ≤ 0)
          simp [min_eq_right hsign', max_eq_left hsign', hl, (x i).property.2]
      · have hq : 0 ≤ (x q : ℝ) ∧ (x q : ℝ) ≤ 1 := (x q).property
        simpa [lo, hi, e, X] using hq
    have ha : admiss [(i,h)] (X x) δ := by
      refine ⟨hf, by simpa [budget] using hb, ?_⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact hh
    rw [← stepSlope _ x i h ht]
    apply removeSteps K δ hδ (X x) S hS h₁ [i] _ [(i,h)] (by simp) ha
    intro A hp hA
    obtain ⟨y, hy, hd⟩ := sample C A (X x) (hpC A hp) hA.2.2 hA.1 h₂
    rw [hy]
    exact hval y (fun q => lt_of_le_of_lt (hd q) hA.2.1)
  have sliceBound (w : Fin r → ℕ) (hw : (∑ q, w q) < u)
      (x : UnitCube r) (i : Fin r) (v : Set.Icc (0 : ℝ) 1)
      (hv : |(v : ℝ) - (x i : ℝ)| < 1) :
      |multiPartial w g (Function.update x i v) - multiPartial w g x| ≤
        B * |(v : ℝ) - (x i : ℝ)| := by
    by_cases e : v = x i
    · subst v
      have up : Function.update x i (x i) = x := by
        funext q
        by_cases e : q = i <;> simp [e, Function.update_of_ne]
      simp [up]
    · let h := (v : ℝ) - (x i : ℝ)
      have hne : h ≠ 0 := sub_ne_zero.mpr (fun he => e (Subtype.ext he))
      have he : (x i : ℝ) + h = (v : ℝ) := by dsimp [h]; ring
      have ht : (x i : ℝ) + h ∈ I := he.symm ▸ v.property
      have hS : IsClosed {a : ℝ | |a| ≤ B} := isClosed_le continuous_abs continuous_const
      have hh := boundSlope w i hw x h 1 le_rfl hne hv ht _ hS
        (fun y _ => (hg.1 (next w i) (by rw [sumNext]; omega)).2 y)
      rw [← stepSlope _ x i h ht] at hh
      change |(ext _ (shift (X x) (i,h)) - ext _ (X x)) / h| ≤ B at hh
      have hup : (⟨(x i : ℝ) + h, ht⟩ : Set.Icc (0 : ℝ) 1) = v := Subtype.ext he
      rw [shiftUpdate x i h ht, hup, ext_eq, ext_eq, abs_div] at hh
      exact (div_le_iff₀ (abs_pos.mpr hne)).mp hh
  have lowerBound (w : Fin r → ℕ) (hw : (∑ q, w q) < u) (x y : UnitCube r)
      (hy : ∀ q, |(y q : ℝ) - (x q : ℝ)| < 1) :
      |multiPartial w g y - multiPartial w g x| ≤
        B * ∑ q : Fin r, |(y q : ℝ) - (x q : ℝ)| := by
    let mix (S : Finset (Fin r)) : UnitCube r := fun q => if q ∈ S then y q else x q
    have hm (S : Finset (Fin r)) : |multiPartial w g (mix S) - multiPartial w g x| ≤
        B * ∑ q ∈ S, |(y q : ℝ) - (x q : ℝ)| := by
      induction S using Finset.induction_on with
      | empty => simp [mix]
      | insert i S hi ih =>
        have hup : mix (insert i S) = Function.update (mix S) i (y i) := by
          funext q
          by_cases e : q = i
          · subst q
            simp [mix]
          · simp [mix, e, Function.update_of_ne]
        have hj : mix S i = x i := by simp [mix, hi]
        have h₁ := sliceBound w hw (mix S) i (y i) (by rw [hj]; exact hy i)
        rw [← hup, hj] at h₁
        rw [Finset.sum_insert hi, mul_add]
        calc
          _ = |(multiPartial w g (mix (insert i S)) - multiPartial w g (mix S)) +
              (multiPartial w g (mix S) - multiPartial w g x)| := by
                congr 1
                ring
          _ ≤ _ := (abs_add_le ..).trans (add_le_add h₁ ih)
    simpa [mix] using hm Finset.univ
  have exponentPos : 0 < s - (u : ℝ) := by
    have hceil : 0 < Nat.ceil s := Nat.ceil_pos.mpr hs
    have hu : u < Nat.ceil s := by dsimp [u]; omega
    exact sub_pos.mpr (Nat.lt_ceil.mp hu)
  have cubePos (x y : UnitCube r) (hne : y ≠ x) : 0 < cubeDist y x := by
    apply Real.sqrt_pos_of_pos
    apply Finset.sum_pos' (fun q _ => sq_nonneg _)
    by_contra! hh
    apply hne
    funext q
    apply Subtype.ext
    by_contra hq
    exact (not_lt_of_ge (hh q (Finset.mem_univ q))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  have valueNear (w : Fin r → ℕ) (hw : (∑ q, w q) ≤ u) (x : UnitCube r)
      (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ y : UnitCube r, (∀ q, |(y q : ℝ) - (x q : ℝ)| < δ) →
          |multiPartial w g y - multiPartial w g x| < ε := by
    by_cases htop : (∑ q, w q) = u
    · let a := s - (u : ℝ)
      have ha : 0 < a := exponentPos
      have hcont : ContinuousAt (fun t : ℝ => B * Real.rpow t a) 0 :=
        continuous_const.continuousAt.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
      obtain ⟨η, hη, hηval⟩ := Metric.continuousAt_iff.mp hcont ε hε
      let k := Real.sqrt (r : ℝ)
      have hk : 0 ≤ k := Real.sqrt_nonneg _
      let δ := min 1 (η / (k + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
      refine ⟨δ, hδ, min_le_left _ _, ?_⟩
      intro y hy
      by_cases e : y = x
      · simpa [e] using hε
      have hd : 0 < cubeDist y x := cubePos x y e
      have hdle : cubeDist y x ≤ k * δ := by
        unfold cubeDist
        calc
          _ ≤ Real.sqrt (∑ q : Fin r, δ ^ 2) := by
            apply Real.sqrt_le_sqrt (Finset.sum_le_sum (fun q _ => ?_))
            have hq := hy q
            have hn := abs_nonneg ((y q : ℝ) - (x q : ℝ))
            rw [← sq_abs]
            nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (show 0 ≤ δ + |(y q : ℝ) - (x q : ℝ)| by linarith)]
          _ = k * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
      have hkδ : δ * (k + 1) ≤ η := (le_div_iff₀ (by linarith : 0 < k + 1)).mp (min_le_right _ _)
      have hsmall : dist (cubeDist y x) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd]
        linarith
      have hpow := hηval hsmall
      have hz : Real.rpow 0 a = 0 := Real.zero_rpow ha.ne'
      rw [Real.dist_eq, hz, mul_zero, sub_zero] at hpow
      have hbound' : |multiPartial w g y - multiPartial w g x| ≤ B * Real.rpow (cubeDist y x) a := by
        have hv := hg.2 w htop y x e
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hd a)).mp hv
      exact hbound'.trans_lt (le_abs_self _ |>.trans_lt hpow)
    · have hlt : (∑ q, w q) < u := lt_of_le_of_ne hw htop
      let k := B * (r : ℝ)
      have hk : 0 ≤ k := mul_nonneg hB (by positivity)
      let δ := min 1 (ε / (k + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
      refine ⟨δ, hδ, min_le_left _ _, ?_⟩
      intro y hy
      have h₁ := lowerBound w hlt x y (fun q => (hy q).trans_le (min_le_left _ _))
      have hsum : (∑ q : Fin r, |(y q : ℝ) - (x q : ℝ)|) ≤ (r : ℝ) * δ := by
        calc
          _ ≤ ∑ _q : Fin r, δ := Finset.sum_le_sum (fun q _ => (hy q).le)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
      have h₂ := mul_le_mul_of_nonneg_left hsum hB
      have h₃ : δ * (k + 1) ≤ ε := (le_div_iff₀ (by linarith : 0 < k + 1)).mp (min_le_right _ _)
      dsimp [k] at h₃
      linarith only [h₁, h₂, h₃, hδ]
  have derivNext (w : Fin r → ℕ) (hw : (∑ q, w q) < u) (x : UnitCube r) (i : Fin r) :
      HasDerivWithinAt (coordSlice (multiPartial w g) i x) (multiPartial (next w i) g x)
        I (x i : ℝ) := by
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδ₁, hn⟩ := valueNear (next w i) (by rw [sumNext]; omega) x (ε/2) (by linarith)
    refine ⟨δ, hδ, ?_⟩
    intro t ht hb
    have htI : t ∈ I := ht.1
    have htne : t ≠ (x i : ℝ) := by simpa using ht.2
    let h := t - (x i : ℝ)
    let a := multiPartial (next w i) g x
    have he : (x i : ℝ) + h = t := by dsimp [h]; ring
    have hb' : |h| < δ := by simpa [Real.dist_eq, h] using hb
    have hslope := boundSlope w i hw x h δ hδ₁ (sub_ne_zero.mpr htne) hb'
      (he.symm ▸ htI) (Set.Icc (a - ε/2) (a + ε/2)) isClosed_Icc (by
        intro y hy
        have hval := hn y hy
        exact ⟨by linarith [(abs_lt.mp hval).1], by linarith [(abs_lt.mp hval).2]⟩)
    rw [he] at hslope
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hslope.1], by linarith [hslope.2]⟩
  induction L with
  | nil =>
    refine ⟨trivial, ?_⟩
    have hz : (partialIndices (fun q : Fin r => ([] : List (Fin r)).count q)) = [] :=
      List.length_eq_zero_iff.mp (canonicalPerm []).length_eq
    rw [multiPartial, hz]
  | cons i K ih =>
    have hK : K.length ≤ u := by simp at hL; omega
    obtain ⟨hex, he⟩ := ih hK
    have hw : (∑ q : Fin r, K.count q) < u := by rw [sumCounts]; simp at hL; omega
    have hc : (fun q : Fin r => (i :: K).count q) = next (fun q => K.count q) i := by
      funext q
      simp [next, List.count_cons]
    constructor
    · refine ⟨hex, ?_⟩
      rw [he]
      intro x
      exact (derivNext _ hw x i).differentiableWithinAt
    · rw [iteratedPartial, he, hc]
      funext x
      exact (derivNext _ hw x i).derivWithin (uniqueDiffOn_Icc zero_lt_one _ (x i).property)
  /- @proof-region region.target-node.session.f105cb755e9e1d2a end -/

end

end Statlib.Imported
