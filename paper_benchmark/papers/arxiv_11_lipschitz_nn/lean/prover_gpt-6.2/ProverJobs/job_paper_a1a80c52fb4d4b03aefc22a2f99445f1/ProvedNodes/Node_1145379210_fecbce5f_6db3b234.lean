import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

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
theorem mixed_box_difference_mean_value_fecbce5f : ∀ (r : ℕ) (g : UnitCube r → ℝ) (x : Fin r → ℝ)
    (A T : List (Fin r × ℝ))
    (hPerm : T.Perm A)
    (hStep : ∀ p : Fin r × ℝ, p ∈ A → p.2 ≠ 0)
    (hBox : ∀ q : Fin r,
      0 ≤ x q + (A.map (fun p : Fin r × ℝ => if p.1 = q then min 0 p.2 else 0)).sum ∧
      x q + (A.map (fun p : Fin r × ℝ => if p.1 = q then max 0 p.2 else 0)).sum ≤ 1)
    (hExists : iteratedPartialExists (T.map Prod.fst).reverse g),
    let G : (Fin r → ℝ) → ℝ := fun z =>
      g (fun q : Fin r => ⟨max 0 (min 1 (z q)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
    let D : (Fin r × ℝ) → ((Fin r → ℝ) → ℝ) → (Fin r → ℝ) → ℝ :=
      fun p F z => (F (fun q : Fin r => z q + (if q = p.1 then p.2 else 0)) - F z) / p.2
    ∃ y : UnitCube r,
      A.foldr D G x = iteratedPartial (T.map Prod.fst).reverse g y ∧
      ∀ q : Fin r,
        x q + (A.map (fun p : Fin r × ℝ => if p.1 = q then min 0 p.2 else 0)).sum ≤ (y q : ℝ) ∧
        (y q : ℝ) ≤ x q + (A.map (fun p : Fin r × ℝ => if p.1 = q then max 0 p.2 else 0)).sum ∧
        |(y q : ℝ) - x q| ≤ (A.map (fun p : Fin r × ℝ => |p.2|)).sum := by
  /- @proof-region region.target-node.session.3f187a445879639c begin -/
  intro r g x A T hPerm hStep hBox hExists
  let shift (i : Fin r) (t : ℝ) (z : Fin r → ℝ) : Fin r → ℝ :=
    fun q => z q + (if q = i then t else 0)
  let clamp (z : Fin r → ℝ) : UnitCube r := fun q =>
    ⟨max 0 (min 1 (z q)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let E (f : UnitCube r → ℝ) : (Fin r → ℝ) → ℝ := fun z => f (clamp z)
  let D (p : Fin r × ℝ) (F : (Fin r → ℝ) → ℝ) (z : Fin r → ℝ) : ℝ :=
    (F (shift p.1 p.2 z) - F z) / p.2
  let N (L : List (Fin r × ℝ)) (q : Fin r) : ℝ :=
    (L.map (fun p => if p.1 = q then min 0 p.2 else 0)).sum
  let P (L : List (Fin r × ℝ)) (q : Fin r) : ℝ :=
    (L.map (fun p => if p.1 = q then max 0 p.2 else 0)).sum
  let S (L : List (Fin r × ℝ)) : ℝ := (L.map (fun p => |p.2|)).sum
  let Fit (L : List (Fin r × ℝ)) (z : Fin r → ℝ) : Prop :=
    ∀ q, 0 ≤ z q + N L q ∧ z q + P L q ≤ 1
  change ∃ y : UnitCube r, A.foldr D (E g) x = iteratedPartial (T.map Prod.fst).reverse g y ∧
    ∀ q, x q + N A q ≤ (y q : ℝ) ∧ (y q : ℝ) ≤ x q + P A q ∧ |(y q : ℝ) - x q| ≤ S A
  change Fit A x at hBox
  have shift_swap (i j : Fin r) (s t : ℝ) (z : Fin r → ℝ) :
      shift i s (shift j t z) = shift j t (shift i s z) := by
    funext q
    dsimp [shift]
    ring
  have shift_zero (i : Fin r) (z : Fin r → ℝ) : shift i 0 z = z := by
    funext q
    simp [shift]
  letI : LeftCommutative D := ⟨by
    intro p p' F
    funext z
    dsimp [D]
    rw [shift_swap p'.1 p.1]
    simp only [div_sub_div_same, div_div]
    rw [mul_comm p'.2 p.2]
    congr 1
    ring⟩
  have hN (q : Fin r) : N T q = N A q := (hPerm.map _).sum_eq
  have hP (q : Fin r) : P T q = P A q := (hPerm.map _).sum_eq
  have hFitT : Fit T x := by
    intro q
    simpa only [hN q, hP q] using hBox q
  have hStepT (p : Fin r × ℝ) (hp : p ∈ T) : p.2 ≠ 0 := hStep p (hPerm.mem_iff.mp hp)
  have hSize (L : List (Fin r × ℝ)) (q : Fin r) :
      -S L ≤ N L q ∧ N L q ≤ 0 ∧ 0 ≤ P L q ∧ P L q ≤ S L := by
    induction L with
    | nil => simp [S, N, P]
    | cons p U ih =>
      obtain ⟨hl, hn, hp, hu⟩ := ih
      simp only [S, N, P, List.map_cons, List.sum_cons] at *
      have ha : 0 ≤ |p.2| := abs_nonneg _
      have hh : -|p.2| ≤ p.2 ∧ p.2 ≤ |p.2| := abs_le.mp (le_refl |p.2|)
      by_cases he : p.1 = q
      · rw [if_pos he, if_pos he]
        have hm : -|p.2| ≤ min 0 p.2 := le_min (by linarith) hh.1
        have hx : max 0 p.2 ≤ |p.2| := max_le ha hh.2
        have hm' : min 0 p.2 ≤ 0 := min_le_left _ _
        have hx' : 0 ≤ max 0 p.2 := le_max_left _ _
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [if_neg he, if_neg he]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have clamp_eq (z : Fin r → ℝ) (hz : Fit [] z) (q : Fin r) : (clamp z q : ℝ) = z q := by
    have h : 0 ≤ z q ∧ z q ≤ 1 := by simpa [N, P] using hz q
    change max 0 (min 1 (z q)) = z q
    rw [min_eq_right h.2, max_eq_right h.1]
  have cut (p : Fin r × ℝ) (U : List (Fin r × ℝ)) (z : Fin r → ℝ) (t : ℝ)
      (ht : t ∈ Set.Icc (min 0 p.2) (max 0 p.2)) (q : Fin r) :
      z q + N (p :: U) q ≤ shift p.1 t z q + N U q ∧
        shift p.1 t z q + P U q ≤ z q + P (p :: U) q := by
    obtain ⟨hl, hu⟩ := ht
    by_cases h : p.1 = q
    · have h' : q = p.1 := h.symm
      simp only [N, P, List.map_cons, List.sum_cons, shift, if_pos h, if_pos h']
      exact ⟨by linarith, by linarith⟩
    · have h' : q ≠ p.1 := fun he => h he.symm
      simp [N, P, shift, h, h']
  have fit_cut (p : Fin r × ℝ) (U : List (Fin r × ℝ)) (z : Fin r → ℝ) (t : ℝ)
      (ht : t ∈ Set.Icc (min 0 p.2) (max 0 p.2)) (hz : Fit (p :: U) z) :
      Fit U (shift p.1 t z) := by
    intro q
    exact ⟨(hz q).1.trans (cut p U z t ht q).1, (cut p U z t ht q).2.trans (hz q).2⟩
  have partial_append (V W : List (Fin r)) (f : UnitCube r → ℝ) :
      iteratedPartial (V ++ W) f = iteratedPartial V (iteratedPartial W f) := by
    induction V with
    | nil => rfl
    | cons i V ih => simp only [List.cons_append, iteratedPartial, ih]
  have exists_append (V W : List (Fin r)) (f : UnitCube r → ℝ) :
      iteratedPartialExists (V ++ W) f ↔
        iteratedPartialExists W f ∧ iteratedPartialExists V (iteratedPartial W f) := by
    induction V with
    | nil => simp [iteratedPartialExists]
    | cons i V ih =>
      simp only [List.cons_append, iteratedPartialExists, partial_append, ih, and_assoc]
  have fold_deriv (L : List (Fin r × ℝ)) (f : UnitCube r → ℝ) (i : Fin r)
      (hd : ∀ y : UnitCube r, DifferentiableWithinAt ℝ (coordSlice f i y)
        (Set.Icc 0 1) (y i : ℝ)) (J : Set ℝ) (z : Fin r → ℝ)
      (hz : ∀ u ∈ J, Fit L (shift i u z)) (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun u => L.foldr D (E f) (shift i u z))
        (L.foldr D (E (coordPartial i f)) (shift i t z)) J t := by
    induction L generalizing z with
    | nil =>
      let y := clamp (shift i t z)
      let a : ℝ → ℝ := fun u => z i + u
      have ha (u : ℝ) (hu : u ∈ J) : (clamp (shift i u z) i : ℝ) = a u := by
        rw [clamp_eq _ (hz u hu)]
        simp [shift, a]
      have hm : Set.MapsTo a J (Set.Icc 0 1) := by
        intro u hu
        rw [← ha u hu]
        exact (clamp (shift i u z) i).property
      have hda : HasDerivWithinAt a 1 J t := ((hasDerivAt_id t).const_add (z i)).hasDerivWithinAt
      have hy : (y i : ℝ) = a t := ha t ht
      have hf : HasDerivWithinAt (coordSlice f i y) (coordPartial i f y) (Set.Icc 0 1) (a t) := by
        simpa only [← hy] using (hd y).hasDerivWithinAt
      have hh : HasDerivWithinAt (coordSlice f i y ∘ a) (coordPartial i f y) J t := by
        simpa only [mul_one] using hf.comp t hda hm
      have heq (u : ℝ) (hu : u ∈ J) : E f (shift i u z) = (coordSlice f i y ∘ a) u := by
        change f (clamp (shift i u z)) = coordSlice f i y (a u)
        rw [coordSlice, dif_pos (hm hu)]
        congr 1
        funext q
        by_cases hqi : q = i
        · subst q
          rw [Function.update_self]
          exact Subtype.ext (ha u hu)
        · rw [Function.update_of_ne hqi]
          apply Subtype.ext
          change (clamp (shift i u z) q : ℝ) = (clamp (shift i t z) q : ℝ)
          rw [clamp_eq _ (hz u hu), clamp_eq _ (hz t ht)]
          simp [shift, hqi]
      exact hh.congr heq (heq t ht)
    | cons p U ih =>
      have h0 : (0 : ℝ) ∈ Set.Icc (min 0 p.2) (max 0 p.2) := ⟨min_le_left _ _, le_max_left _ _⟩
      have hp : p.2 ∈ Set.Icc (min 0 p.2) (max 0 p.2) := ⟨min_le_right _ _, le_max_right _ _⟩
      have hz0 (u : ℝ) (hu : u ∈ J) : Fit U (shift i u z) := by
        simpa only [shift_zero] using fit_cut p U (shift i u z) 0 h0 (hz u hu)
      have hzp (u : ℝ) (hu : u ∈ J) : Fit U (shift i u (shift p.1 p.2 z)) := by
        rw [shift_swap i p.1]
        exact fit_cut p U (shift i u z) p.2 hp (hz u hu)
      have hh := ((ih (shift p.1 p.2 z) hzp).sub (ih z hz0)).div_const p.2
      simpa only [List.foldr_cons, D, shift_swap i p.1] using hh
  have main (L : List (Fin r × ℝ)) (f : UnitCube r → ℝ) (z : Fin r → ℝ)
      (hnz : ∀ p ∈ L, p.2 ≠ 0) (hf : Fit L z)
      (he : iteratedPartialExists (L.map Prod.fst).reverse f) :
      ∃ y : UnitCube r, L.foldr D (E f) z = iteratedPartial (L.map Prod.fst).reverse f y ∧
        ∀ q, z q + N L q ≤ (y q : ℝ) ∧ (y q : ℝ) ≤ z q + P L q := by
    induction L generalizing f z with
    | nil =>
      refine ⟨clamp z, rfl, ?_⟩
      intro q
      simp [clamp_eq z hf q, N, P]
    | cons p U ih =>
      rw [List.map_cons, List.reverse_cons, exists_append] at he
      obtain ⟨⟨_, hd⟩, he⟩ := he
      let J := Set.Icc (min 0 p.2) (max 0 p.2)
      have hz (t : ℝ) (ht : t ∈ J) : Fit U (shift p.1 t z) := fit_cut p U z t ht hf
      let H : ℝ → ℝ := fun t => U.foldr D (E f) (shift p.1 t z)
      let H' : ℝ → ℝ := fun t => U.foldr D (E (coordPartial p.1 f)) (shift p.1 t z)
      have hh (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt H (H' t) J t :=
        fold_deriv U f p.1 hd J z hz t ht
      have hc : ContinuousOn H J := fun t ht => (hh t ht).continuousWithinAt
      have hp : p.2 ≠ 0 := hnz p List.mem_cons_self
      obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope H H' (min_lt_max.mpr hp.symm) hc
        (fun t ht => (hh t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      have hsec : H' t = (H p.2 - H 0) / p.2 := by
        rcases lt_or_gt_of_ne hp with h | h
        · rw [min_eq_right h.le, max_eq_left h.le, zero_sub] at hs
          rw [hs, ← neg_sub, neg_div_neg_eq]
        · simpa only [min_eq_left h.le, max_eq_right h.le, sub_zero] using hs
      have ht' : t ∈ J := Set.Ioo_subset_Icc_self ht
      obtain ⟨y, hy, hb⟩ := ih (coordPartial p.1 f) (shift p.1 t z)
        (fun p' hp' => hnz p' (List.mem_cons_of_mem p hp')) (hz t ht') he
      refine ⟨y, ?_, ?_⟩
      · rw [List.foldr_cons, List.map_cons, List.reverse_cons, partial_append]
        change D p (U.foldr D (E f)) z = iteratedPartial (U.map Prod.fst).reverse (coordPartial p.1 f) y
        rw [← hy]
        change D p (U.foldr D (E f)) z = H' t
        rw [hsec]
        simp only [D, H, shift_zero]
      · intro q
        exact ⟨(cut p U z t ht' q).1.trans (hb q).1, (hb q).2.trans (cut p U z t ht' q).2⟩
  obtain ⟨y, hy, hb⟩ := main T g x hStepT hFitT hExists
  refine ⟨y, ?_, ?_⟩
  · rw [← hPerm.foldr_eq (E g)]
    exact hy
  · intro q
    obtain ⟨hl, hu⟩ := hb q
    rw [hN q] at hl
    rw [hP q] at hu
    refine ⟨hl, hu, abs_le.mpr ⟨?_, ?_⟩⟩
    obtain ⟨hl', _, _, hu'⟩ := hSize A q
    · linarith
    · obtain ⟨_, _, _, hu'⟩ := hSize A q
      linarith
  /- @proof-region region.target-node.session.3f187a445879639c end -/

end

end Statlib.Imported
