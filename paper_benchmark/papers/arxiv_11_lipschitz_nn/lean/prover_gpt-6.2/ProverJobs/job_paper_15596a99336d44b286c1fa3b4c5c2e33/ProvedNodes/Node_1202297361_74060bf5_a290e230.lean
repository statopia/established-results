import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3139984701_f265f0de_8444b92b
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
theorem holder_class_coordinate_derivative_74060bf5 : ∀ (d : ℕ) (s : ℝ) (hs : 0 < s)
    (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1)
    (w : Fin d → ℕ) (hw : (∑ j : Fin d, w j) < Nat.ceil s - 1)
    (i : Fin d) (x : UnitCube d),
    HasDerivWithinAt (coordSlice (multiPartial w f) i x)
      (multiPartial (fun j : Fin d => w j + (if j = i then 1 else 0)) f x)
      (Set.Icc (0 : ℝ) 1) (x i : ℝ) := by
  /- @proof-region region.target-node.session.3e5a1e14c9acce95 begin -/
  have uniqueI : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have direct {d : ℕ} (f : UnitCube d → ℝ) (w : Fin d → ℕ) (i : Fin d)
      (he : partialIndices (fun j => w j + (if j = i then 1 else 0)) = i :: partialIndices w)
      (hd : iteratedPartialExists (partialIndices (fun j => w j + (if j = i then 1 else 0))) f)
      (x : UnitCube d) :
      HasDerivWithinAt (coordSlice (multiPartial w f) i x)
        (multiPartial (fun j => w j + (if j = i then 1 else 0)) f x)
        (Set.Icc 0 1) (x i : ℝ) := by
    rw [he] at hd
    change _ ∧ ∀ y : UnitCube d, DifferentiableWithinAt ℝ
      (coordSlice (multiPartial w f) i y) (Set.Icc 0 1) (y i : ℝ) at hd
    unfold multiPartial at ⊢
    rw [he]
    exact (hd.2 x).hasDerivWithinAt
  have indices_snoc (d : ℕ) (w : Fin (d + 1) → ℕ) :
      partialIndices w = (partialIndices (fun j : Fin d => w j.castSucc)).map Fin.castSucc ++
        List.replicate (w (Fin.last d)) (Fin.last d) := by
    unfold partialIndices
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    have aux (l : List (Fin d)) :
        l.flatMap (fun a => List.replicate (w a.castSucc) a.castSucc) =
          (l.flatMap (fun a => List.replicate (w a.castSucc) a)).map Fin.castSucc := by
      induction l with
      | nil => rfl
      | cons j js ih => simp [ih, List.map_replicate]
    rw [aux]
    simp
  let I := Set.Icc (0 : ℝ) 1
  let T := Set.Icc (0 : ℝ) 1
  let inc := fun {d : ℕ} (w : Fin d → ℕ) (i : Fin d) (j : Fin d) =>
    w j + (if j = i then 1 else 0)
  have sum_inc {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
      (∑ j, inc w i j) = (∑ j, w j) + 1 := by
    simp [inc, Finset.sum_add_distrib]
  have snoc_eta {d : ℕ} {α : Type} (w : Fin (d+1) → α) :
      Fin.snoc (fun j => w j.castSucc) (w (Fin.last d)) = w := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  have snoc_inc {d : ℕ} (w : Fin d → ℕ) (a : ℕ) (i : Fin d) :
      inc (Fin.snoc w a) i.castSucc = Fin.snoc (inc w i) a := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [inc, Ne.symm (Fin.castSucc_ne_last i)]
    · have he : k.castSucc = i.castSucc ↔ k = i := (Fin.castSucc_injective d).eq_iff
      simp [inc, he]
  have last_inc {d : ℕ} (w : Fin d → ℕ) (a : ℕ) :
      inc (Fin.snoc w a) (Fin.last d) = Fin.snoc w (a+1) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [inc, Fin.castSucc_ne_last]
  have sum_snoc {d : ℕ} (v : Fin d → ℕ) (a : ℕ) :
      (∑ j, Fin.snoc v a j) = (∑ j, v j) + a := by
    rw [Fin.sum_univ_castSucc]
    simp
  have update_snoc {d : ℕ} (z : UnitCube d) (y : T) (i : Fin d) (t : T) :
      Function.update (Fin.snoc (α := fun _ => T) z y) i.castSucc t =
        Fin.snoc (α := fun _ => T) (Function.update z i t) y := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last i))]
    · by_cases he : k = i
      · subst k; simp
      · simp [Function.update_of_ne he, Function.update_of_ne (fun h => he ((Fin.castSucc_injective d) h))]
  have update_last {d : ℕ} (z : UnitCube d) (y t : T) :
      Function.update (Fin.snoc (α := fun _ => T) z y) (Fin.last d) t = Fin.snoc (α := fun _ => T) z t := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Function.update_of_ne, Fin.castSucc_ne_last]
  have slice_snoc {d : ℕ} (g : UnitCube (d+1) → ℝ) (z : UnitCube d) (y : T)
      (i : Fin d) :
      coordSlice g i.castSucc (Fin.snoc z y) = coordSlice (fun z' => g (Fin.snoc z' y)) i z := by
    funext t
    unfold coordSlice
    by_cases ht : t ∈ I
    · rw [dif_pos ht, dif_pos ht, update_snoc]
    · rw [dif_neg ht, dif_neg ht]
  have iter_append {d : ℕ} (l m : List (Fin d)) (g : UnitCube d → ℝ) :
      iteratedPartial (l ++ m) g = iteratedPartial l (iteratedPartial m g) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [iteratedPartial, ih]
  have restrict_iter {d : ℕ} (l : List (Fin d)) (g : UnitCube (d+1) → ℝ) (y : T) :
      (fun z => iteratedPartial (l.map Fin.castSucc) g (Fin.snoc z y)) =
        iteratedPartial l (fun z => g (Fin.snoc z y)) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      funext z
      simp only [List.map_cons, iteratedPartial, coordPartial, slice_snoc, Fin.snoc_castSucc, ih]
  have restrict_exists {d : ℕ} (l : List (Fin d)) (m : List (Fin (d+1)))
      (g : UnitCube (d+1) → ℝ) (y : T)
      (h : iteratedPartialExists (l.map Fin.castSucc ++ m) g) :
      iteratedPartialExists l (fun z => iteratedPartial m g (Fin.snoc z y)) := by
    induction l with
    | nil => trivial
    | cons i l ih =>
      change _ ∧ _ at h ⊢
      refine ⟨ih h.1, fun z => ?_⟩
      have hh : DifferentiableWithinAt ℝ
          (coordSlice (iteratedPartial (l.map Fin.castSucc ++ m) g) i.castSucc (Fin.snoc z y))
          I ((Fin.snoc (α := fun _ => T) z y) i.castSucc : ℝ) := h.2 (Fin.snoc z y)
      rw [iter_append, slice_snoc, Fin.snoc_castSucc, restrict_iter] at hh
      exact hh
  have sum_cont {X J : Type} [TopologicalSpace X] (S : Finset J) (b : J → X → ℝ)
      (hb : ∀ j, Continuous (b j)) : Continuous (fun x => ∑ j ∈ S, b j x) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    | insert j S hj ih => simpa only [Finset.sum_insert hj] using (hb j).add ih
  have coord_cont : ∀ (d : ℕ) (g : UnitCube d → ℝ),
      (∀ (x : UnitCube d) (i : Fin d) (t : T),
        dist (g (Function.update x i t)) (g x) ≤ dist (t : ℝ) (x i : ℝ)) →
      Continuous g := by
    have aux : ∀ (d : ℕ) (g : UnitCube d → ℝ),
        (∀ (x : UnitCube d) (i : Fin d) (t : T),
          dist (g (Function.update x i t)) (g x) ≤ dist (t : ℝ) (x i : ℝ)) →
        ∀ x y : UnitCube d, dist (g x) (g y) ≤ ∑ i, dist (x i : ℝ) (y i : ℝ) := by
      intro d
      induction d with
      | zero =>
        intro g hg x y
        have h : x = y := by funext i; exact Fin.elim0 i
        subst y
        simp
      | succ d ih =>
        intro g hg x y
        let z : UnitCube d := fun j => x j.castSucc
        let z' : UnitCube d := fun j => y j.castSucc
        let r : T := x (Fin.last d)
        let r' : T := y (Fin.last d)
        have ex : Fin.snoc z r = x := snoc_eta x
        have ey : Fin.snoc z' r' = y := snoc_eta y
        have hl := ih (fun p => g (Fin.snoc p r)) (by
          intro p i t
          simpa only [update_snoc, Fin.snoc_castSucc] using hg (Fin.snoc p r) i.castSucc t) z z'
        have hr := hg (Fin.snoc z' r') (Fin.last d) r
        rw [update_last, Fin.snoc_last] at hr
        rw [Fin.sum_univ_castSucc, ← ex, ← ey]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (dist_triangle _ (g (Fin.snoc z' r)) _).trans (add_le_add hl hr)
    intro d g hg
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    have hc : Continuous (fun x : UnitCube d => ∑ i, dist (x i : ℝ) (y i : ℝ)) :=
      sum_cont _ _ (fun i => (continuous_subtype_val.comp (continuous_apply i)).dist continuous_const)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (g := fun x : UnitCube d => ∑ i, dist (x i : ℝ) (y i : ℝ))
      (fun _ => norm_nonneg _) ?_ ?_
    · intro x
      simpa only [dist_eq_norm] using aux d g hg x y
    · have hh := hc.continuousAt (x := y)
      unfold ContinuousAt at hh
      simpa only [dist_self, Finset.sum_const_zero] using hh
  have top_cont {d : ℕ} {s : ℝ} (hs : 0 < s) (f : UnitCube d → ℝ)
      (hf : f ∈ HolderClass d s 1) (w : Fin d → ℕ) (hw : (∑ i, w i) = Nat.ceil s - 1) :
      Continuous (multiPartial w f) := by
    let b := s - ((Nat.ceil s - 1 : ℕ) : ℝ)
    have hb : 0 < b := by
      have hp := Nat.ceil_pos.mpr hs
      have hlt : Nat.ceil s - 1 < Nat.ceil s := by omega
      exact sub_pos.mpr (Nat.lt_ceil.mp hlt)
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    have hc : Continuous (fun x : UnitCube d => (cubeDist x y) ^ b) := by
      apply (Real.continuous_rpow_const hb.le).comp
      apply Real.continuous_sqrt.comp
      apply sum_cont
      intro j
      exact ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).pow 2
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (g := fun x : UnitCube d => (cubeDist x y) ^ b)
      (fun _ => norm_nonneg _) ?_ ?_
    · intro x
      by_cases hxy : x = y
      · subst x; simp [cubeDist, Real.zero_rpow hb.ne']
      · have he : ∃ j, (x j : ℝ) ≠ (y j : ℝ) := by
          by_contra! h
          exact hxy (funext (fun j => Subtype.ext (h j)))
        obtain ⟨j, hj⟩ := he
        have hp : 0 < cubeDist x y := by
          apply Real.sqrt_pos.mpr
          have hle : ((x j : ℝ) - (y j : ℝ)) ^ 2 ≤ ∑ i, ((x i : ℝ) - (y i : ℝ)) ^ 2 :=
            Finset.single_le_sum (f := fun i => ((x i : ℝ) - (y i : ℝ)) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ j)
          exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)).trans_le hle
        have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hp b)).mp (hf.2 w hw x y hxy)
        simpa only [Real.norm_eq_abs, one_mul] using hh
    · have hh := hc.continuousAt (x := y)
      unfold ContinuousAt at hh
      simpa [cubeDist, Real.zero_rpow hb.ne'] using hh
  let D := fun {d : ℕ} (f : UnitCube d → ℝ) (w : Fin d → ℕ) (i : Fin d) =>
    ∀ x : UnitCube d, HasDerivWithinAt (coordSlice (multiPartial w f) i x)
      (multiPartial (inc w i) f x) I (x i : ℝ)
  have cont_lower {d : ℕ} (f : UnitCube d → ℝ) (w : Fin d → ℕ)
      (hD : ∀ i, D f w i) (hb : ∀ i x, |multiPartial (inc w i) f x| ≤ 1) :
      Continuous (multiPartial w f) := by
    apply coord_cont
    intro x i t
    let g := multiPartial w f
    let q := fun r : ℝ => if hr : r ∈ I then multiPartial (inc w i) f (Function.update x i ⟨r, hr⟩) else 0
    have hd : ∀ r ∈ I, HasDerivWithinAt (coordSlice g i x) (q r) I r := by
      intro r hr
      have hh := hD i (Function.update x i (⟨r, hr⟩ : T))
      have eq : coordSlice g i (Function.update x i (⟨r, hr⟩ : T)) = coordSlice g i x := by
        funext u
        simp only [coordSlice, Function.update_idem]
      change HasDerivWithinAt (coordSlice g i (Function.update x i (⟨r, hr⟩ : T))) _ I
        (↑(Function.update x i (⟨r, hr⟩ : T) i) : ℝ) at hh
      simpa only [q, dif_pos hr, eq, Function.update_self] using hh
    have hq : ∀ r ∈ I, ‖q r‖ ≤ 1 := by
      intro r hr
      simpa only [q, dif_pos hr, Real.norm_eq_abs] using hb i (Function.update x i (⟨r, hr⟩ : T))
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hq
      (convex_Icc (𝕜 := ℝ) 0 1) (x i).property t.property
    have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.property
    simpa only [coordSlice, dif_pos ht, dif_pos (x i).property, Function.update_eq_self,
      dist_eq_norm, one_mul] using h
  have swap {d : ℕ} (i : Fin d) (F A B C : UnitCube (d+1) → ℝ)
      (hF : ∀ x, HasDerivWithinAt (coordSlice F i.castSucc x) (A x) I (x i.castSucc : ℝ))
      (hG : ∀ x, HasDerivWithinAt (coordSlice F (Fin.last d) x) (B x) I (x (Fin.last d) : ℝ))
      (hB : ∀ x, HasDerivWithinAt (coordSlice B i.castSucc x) (C x) I (x i.castSucc : ℝ))
      (hC : Continuous C) (z : UnitCube d) (y : T) :
      HasDerivWithinAt (coordSlice A (Fin.last d) (Fin.snoc z y)) (C (Fin.snoc z y)) I (y : ℝ) := by
    let chart := fun (t r : T) => Fin.snoc (α := fun _ => T) (Function.update z i t) r
    let ext := fun (g : UnitCube (d+1) → ℝ) (p : ℝ × ℝ) =>
      if ht : p.1 ∈ I then if hr : p.2 ∈ I then g (chart ⟨p.1, ht⟩ ⟨p.2, hr⟩) else 0 else 0
    have value (g : UnitCube (d+1) → ℝ) (t r : T) : ext g (t, r) = g (chart t r) := by
      have ht : (t : ℝ) ∈ I := t.property
      have hr : (r : ℝ) ∈ I := r.property
      simp only [ext, dif_pos ht, dif_pos hr]
    have row (g : UnitCube (d+1) → ℝ) (t r : T) :
        (fun u : ℝ => ext g (u, r)) = coordSlice g i.castSucc (chart t r) := by
      funext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [show ext g (u, r) = g (chart ⟨u, hu⟩ r) from value g ⟨u, hu⟩ r]
        simp only [coordSlice, dif_pos hu, chart, update_snoc, Function.update_idem]
      · have hu' : u ∉ I := hu
        simp only [ext, chart, coordSlice, dif_neg hu, dif_neg hu']
    have col (g : UnitCube (d+1) → ℝ) (t r : T) :
        (fun u : ℝ => ext g (t, u)) = coordSlice g (Fin.last d) (chart t r) := by
      funext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [show ext g (t, u) = g (chart t ⟨u, hu⟩) from value g t ⟨u, hu⟩]
        simp only [coordSlice, dif_pos hu, chart, update_last]
      · have hu' : u ∉ I := hu
        have ht : (t : ℝ) ∈ I := t.property
        simp only [ext, chart, coordSlice, dif_pos ht, dif_neg hu, dif_neg hu']
    have hc : ContinuousOn (ext C) (Set.prod I I) := by
      apply continuousOn_iff_continuous_restrict.mpr
      let S := Set.prod I I
      let p₁ : S → T := fun p => ⟨p.val.1, p.property.1⟩
      let p₂ : S → T := fun p => ⟨p.val.2, p.property.2⟩
      have c₁ : Continuous p₁ := by
        apply Continuous.subtype_mk
        exact continuous_fst.comp continuous_subtype_val
      have c₂ : Continuous p₂ := by
        apply Continuous.subtype_mk
        exact continuous_snd.comp continuous_subtype_val
      have cchart : Continuous (fun p : S => chart (p₁ p) (p₂ p)) := by
        apply continuous_pi
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa only [chart, Fin.snoc_last] using c₂
        · have hh := (continuous_update i).comp (continuous_const.prodMk c₁ :
              Continuous (fun p : S => (z, p₁ p)))
          simpa only [chart, Fin.snoc_castSucc, Function.comp_def] using (continuous_apply j).comp hh
      rw [show S.restrict (ext C) = (fun p : S => C (chart (p₁ p) (p₂ p))) by
        funext p
        exact value C (p₁ p) (p₂ p)]
      exact hC.comp cchart
    have hh := closed_square_partial_swap_f265f0de (ext F) (ext A) (ext B) (ext C)
      (by
        intro t r ht hr
        let t' : T := ⟨t, ht⟩
        let r' : T := ⟨r, hr⟩
        change HasDerivWithinAt (fun u => ext F (u, r')) (ext A (t', r')) I t'
        rw [row F t' r', value A t' r']
        simpa only [chart, Fin.snoc_castSucc, Function.update_self] using hF (chart t' r'))
      (by
        intro t r ht hr
        let t' : T := ⟨t, ht⟩
        let r' : T := ⟨r, hr⟩
        change HasDerivWithinAt (fun u => ext F (t', u)) (ext B (t', r')) I r'
        rw [col F t' r', value B t' r']
        simpa only [chart, Fin.snoc_last] using hG (chart t' r'))
      (by
        intro t r ht hr
        let t' : T := ⟨t, ht⟩
        let r' : T := ⟨r, hr⟩
        change HasDerivWithinAt (fun u => ext B (u, r')) (ext C (t', r')) I t'
        rw [row B t' r', value C t' r']
        simpa only [chart, Fin.snoc_castSucc, Function.update_self] using hB (chart t' r'))
      hc (z i : ℝ) (y : ℝ) (z i).property y.property
    rw [col A (z i) y, value C (z i) y] at hh
    simpa only [chart, Function.update_eq_self] using hh
  have zero_indices (d : ℕ) : partialIndices (fun _ : Fin d => 0) = [] := by
    unfold partialIndices
    induction List.finRange d with
    | nil => rfl
    | cons j l ih => simpa using ih
  have general : ∀ (d n : ℕ) (f : UnitCube d → ℝ),
      (∀ w : Fin d → ℕ, (∑ j, w j) ≤ n →
        iteratedPartialExists (partialIndices w) f ∧ ∀ x, |multiPartial w f x| ≤ 1) →
      (∀ w : Fin d → ℕ, (∑ j, w j) = n → Continuous (multiPartial w f)) →
      ∀ w : Fin d → ℕ, (∑ j, w j) < n → ∀ i, D f w i := by
    intro d
    induction d with
    | zero => exact fun _ _ _ _ _ _ i => Fin.elim0 i
    | succ d ih =>
      intro n f hE hC
      let G := fun (v : Fin d → ℕ) (a : ℕ) => multiPartial (Fin.snoc v a) f
      let R := fun (a : ℕ) (y : T) (z : UnitCube d) =>
        iteratedPartial (List.replicate a (Fin.last d)) f (Fin.snoc z y)
      have indices (v : Fin d → ℕ) (a : ℕ) : partialIndices (Fin.snoc v a) =
          (partialIndices v).map Fin.castSucc ++ List.replicate a (Fin.last d) := by
        rw [indices_snoc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have restrict (v : Fin d → ℕ) (a : ℕ) (y : T) :
          (fun z => G v a (Fin.snoc z y)) = multiPartial v (R a y) := by
        unfold G multiPartial R
        rw [indices, iter_append, restrict_iter]
      have first (a : ℕ) (ha : a ≤ n)
          (htop : ∀ v : Fin d → ℕ, (∑ j, v j) + a = n → Continuous (G v a))
          (v : Fin d → ℕ) (hv : (∑ j, v j) + a < n) (i : Fin d) :
          D f (Fin.snoc v a) i.castSucc := by
        intro x
        let z : UnitCube d := fun j => x j.castSucc
        let y : T := x (Fin.last d)
        have ex : Fin.snoc z y = x := snoc_eta x
        have hh := ih (n-a) (R a y) (by
          intro v' hv'
          have he := hE (Fin.snoc v' a) (by rw [sum_snoc]; omega)
          refine ⟨?_, ?_⟩
          · rw [indices] at he
            exact restrict_exists _ _ f y he.1
          · intro z'
            rw [← restrict]
            exact he.2 (Fin.snoc z' y)) (by
          intro v' hv'
          rw [← restrict]
          have hc : Continuous (fun z' : UnitCube d => Fin.snoc (α := fun _ => T) z' y) := by
            apply continuous_pi
            intro k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : UnitCube d => y))
            · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun z' : UnitCube d => z' j))
          exact (htop v' (by omega)).comp hc) v (by omega) i z
        change HasDerivWithinAt (coordSlice (G v a) i.castSucc x) _ I _
        rw [snoc_inc, ← ex, slice_snoc, Fin.snoc_castSucc, restrict]
        rw [← restrict (inc v i) a y] at hh
        exact hh
      have first' (a : ℕ) (v : Fin d → ℕ) (hv : (∑ j, v j) + a < n) (i : Fin d) :
          D f (Fin.snoc v a) i.castSucc :=
        first a (by omega) (fun w hw => hC _ (by rwa [sum_snoc])) v hv i
      have pure (a : ℕ) (ha : a < n) : D f (Fin.snoc (fun _ : Fin d => 0) a) (Fin.last d) := by
        intro x
        refine direct f _ _ ?_ ?_ x
        · change partialIndices (inc _ _) = _
          rw [last_inc, indices, indices, zero_indices]
          simp only [List.map_nil, List.nil_append, List.replicate_succ]
        · apply (hE _ ?_).1
          change (∑ j, inc (Fin.snoc (fun _ : Fin d => 0) a) (Fin.last d) j) ≤ n
          rw [sum_inc, sum_snoc, Finset.sum_const_zero, zero_add]
          omega
      have layer : ∀ (k a : ℕ), n - a = k → a ≤ n →
          (∀ v : Fin d → ℕ, (∑ j, v j) + a ≤ n → Continuous (G v a)) ∧
          (∀ v : Fin d → ℕ, (∑ j, v j) + a < n → D f (Fin.snoc v a) (Fin.last d)) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihK =>
          intro a hk ha
          have last_a : ∀ v : Fin d → ℕ, (∑ j, v j) + a < n →
              D f (Fin.snoc v a) (Fin.last d) := by
            suffices h : ∀ m (v : Fin d → ℕ), (∑ j, v j) = m → m + a < n →
                D f (Fin.snoc v a) (Fin.last d) by
              intro v hv
              exact h _ v rfl hv
            intro m
            induction m using Nat.strong_induction_on with
            | h m ihM =>
              intro v hvm hv
              by_cases hzero : v = fun _ => 0
              · subst v
                exact pure a (by omega)
              · have hi : ∃ i, 0 < v i := by
                  by_contra! h
                  apply hzero
                  funext j
                  exact Nat.le_zero.mp (h j)
                obtain ⟨i, hi⟩ := hi
                let u : Fin d → ℕ := fun j => v j - (if j = i then 1 else 0)
                have he : inc u i = v := by
                  funext j
                  by_cases hj : j = i
                  · subst j
                    simp [inc, u, Nat.sub_add_cancel hi]
                  · simp [inc, u, hj]
                have hm := sum_inc u i
                rw [he, hvm] at hm
                have hF := first' a u (by omega) i
                have hG := ihM (∑ j, u j) (by omega) u rfl (by omega)
                have hB := first' (a+1) u (by omega) i
                have hC' := (ihK (n - (a+1)) (by omega) (a+1) rfl (by omega)).1 v (by omega)
                intro x
                let z : UnitCube d := fun j => x j.castSucc
                let y : T := x (Fin.last d)
                have ex : Fin.snoc z y = x := snoc_eta x
                change HasDerivWithinAt (coordSlice (G v a) (Fin.last d) x)
                  (multiPartial (inc (Fin.snoc v a) (Fin.last d)) f x) I _
                rw [last_inc, ← ex, Fin.snoc_last]
                exact swap i (G u a) (G v a) (G u (a+1)) (G v (a+1))
                  (by simpa only [D, G, snoc_inc, he] using hF)
                  (by simpa only [D, G, last_inc] using hG)
                  (by simpa only [D, G, snoc_inc, he] using hB) hC' z y
          refine ⟨?_, last_a⟩
          intro v hv
          by_cases hEq : (∑ j, v j) + a = n
          · exact hC _ (by rwa [sum_snoc])
          · have hlt : (∑ j, v j) + a < n := by omega
            apply cont_lower f (Fin.snoc v a)
            · intro i
              exact Fin.lastCases (last_a v hlt) (fun j => first' a v hlt j) i
            · intro i x
              exact (hE _ (by rw [sum_inc, sum_snoc]; omega)).2 x
      have last (a : ℕ) (v : Fin d → ℕ) (hv : (∑ j, v j) + a < n) :
          D f (Fin.snoc v a) (Fin.last d) :=
        (layer (n-a) a rfl (by omega)).2 v hv
      intro w hw i
      let v : Fin d → ℕ := fun j => w j.castSucc
      let a := w (Fin.last d)
      have he : Fin.snoc v a = w := snoc_eta w
      rw [← he, sum_snoc] at hw
      rw [← he]
      exact Fin.lastCases (last a v hw) (fun j => first' a v hw j) i
  intro d s hs f hf w hw i x
  exact general d (Nat.ceil s - 1) f hf.1 (fun v hv => top_cont hs f hf v hv) w hw i x
  /- @proof-region region.target-node.session.3e5a1e14c9acce95 end -/

end

end Statlib.Imported
