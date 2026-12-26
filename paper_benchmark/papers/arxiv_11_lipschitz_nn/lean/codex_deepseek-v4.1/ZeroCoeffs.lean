import ScannerLift
import ZeroTensorDetail
import Restriction
import CenteredDifference

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Active-coordinate slices and centered differences -/

/-- An equivalence between `Fin L.length` and the subtype of entries of a nodup list. -/
noncomputable def nodupFinListEquiv {d : ℕ} :
    (L : List (Fin d)) → L.Nodup → Fin L.length ≃ {j : Fin d // j ∈ L}
  | [], _ => by
      haveI : IsEmpty (Fin ([] : List (Fin d)).length) := by
        rw [List.length_nil]
        infer_instance
      haveI : IsEmpty {j : Fin d // j ∈ ([] : List (Fin d))} :=
        ⟨fun j => List.not_mem_nil j.2⟩
      exact Equiv.equivOfIsEmpty _ _
  | i :: is, hnd => by
      classical
      rcases List.nodup_cons.mp hnd with ⟨hi, htail⟩
      let eTail := nodupFinListEquiv is htail
      let eCast : Fin (i :: is).length ≃ Fin (is.length + 1) :=
        finCongr (List.length_cons)
      let eOpt : Fin (is.length + 1) ≃ Option (Fin is.length) :=
        finSuccEquiv is.length
      let eTailOpt : Option (Fin is.length) ≃ Option {j : Fin d // j ∈ is} :=
        Equiv.optionCongr eTail
      exact eCast.trans (eOpt.trans (eTailOpt.trans
        (listConsSubtypeEquiv i is hi).symm))

/-- The projection onto the coordinates in a finset `A`, ordered by an equivalence. -/
noncomputable def sliceProj {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (y : E d) : E r :=
  WithLp.toLp 2 (fun j => y.ofLp (e j).1)

lemma sliceProj_sliceEmbed {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (fixed : Fin d → ℝ) (x : E r) :
    sliceProj A e (sliceEmbed A e fixed x) = x := by
  ext j
  classical
  simp [sliceProj, sliceEmbed_ofLp]

lemma sliceProj_add_coord {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (y : E d) (j : Fin r) (t : ℝ) :
    sliceProj A e (y + t • coord d (e j).1) =
      sliceProj A e y + t • coord r j := by
  ext k
  classical
  simp [sliceProj, coord_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma sliceProj_sub_coord {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (y : E d) (j : Fin r) (t : ℝ) :
    sliceProj A e (y - t • coord d (e j).1) =
      sliceProj A e y - t • coord r j := by
  ext k
  classical
  simp [sliceProj, coord_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

lemma centeredDelta_sliceProj {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (j : Fin r) (h : ℝ)
    (g : E r → ℝ) (y : E d) :
    centeredDelta d (e j).1 h (fun z => g (sliceProj A e z)) y =
      centeredDelta r j h g (sliceProj A e y) := by
  unfold centeredDelta
  dsimp only
  rw [sliceProj_sub_coord, sliceProj_add_coord]

/-- Projecting a mixed active difference onto the active coordinates. -/
lemma deltaList_sliceProj {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) (H : Fin r → ℝ) :
    ∀ (L : List (Fin r)) (g : E r → ℝ) (y : E d),
      deltaList (fun i => if hi : i ∈ A then H (e.symm ⟨i, hi⟩) else 1)
          (L.map (fun j => (e j).1)) (fun z => g (sliceProj A e z)) y =
        deltaList H L g (sliceProj A e y)
  | [], g, y => rfl
  | j :: js, g, y => by
      have hje : (fun i => if hi : i ∈ A then H (e.symm ⟨i, hi⟩) else 1) (e j).1 = H j := by
        simp
      let G : E r → ℝ := deltaList H js g
      have ihfun :
          deltaList (fun i => if hi : i ∈ A then H (e.symm ⟨i, hi⟩) else 1)
              (List.map (fun j => (e j).1) js) (fun z => g (sliceProj A e z)) =
            fun z => G (sliceProj A e z) := by
        funext z
        exact deltaList_sliceProj A e H js g z
      simp only [List.map_cons, deltaList_cons, hje, ihfun]
      exact centeredDelta_sliceProj A e j (H j) G y

lemma list_map_finRange_perm_of_equiv {r d : ℕ} (A : Finset (Fin d))
    (e : Fin r ≃ {i : Fin d // i ∈ A}) {L : List (Fin d)} (hL : L.Nodup)
    (hmem : ∀ i : Fin d, i ∈ L ↔ i ∈ A) :
    (List.finRange r).map (fun j => (e j).1) |>.Perm L := by
  classical
  have hmapped_nodup : ((List.finRange r).map (fun j => (e j).1)).Nodup := by
    exact (List.nodup_finRange r).map (fun _ _ h => e.injective (Subtype.ext h))
  rw [List.perm_ext_iff_of_nodup hmapped_nodup hL]
  intro i
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact (hmem (e j).1).2 (e j).2
  · intro hi
    refine ⟨e.symm ⟨i, (hmem i).1 hi⟩, ?_⟩
    simp

noncomputable def activeFinset {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    Finset (Fin d) :=
  (activeList σ).toFinset

noncomputable def activeEquiv {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    Fin (activeList σ).length ≃ {i : Fin d // i ∈ activeFinset σ} := by
  classical
  let eList := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  let eSet : {i : Fin d // i ∈ activeList σ} ≃ {i : Fin d // i ∈ activeFinset σ} :=
    Equiv.subtypeEquivRight (fun i => by simp [activeFinset])
  exact eList.trans eSet

lemma activeEquiv_mem {d J : ℕ} (σ : Fin d → Option (Fin J))
    (j : Fin (activeList σ).length) :
    (activeEquiv σ j).1 ∈ activeList σ := by
  classical
  have h : (activeEquiv σ j).1 ∈ activeFinset σ := (activeEquiv σ j).2
  exact (List.mem_toFinset).mp h

lemma activeEquiv_isSome {d J : ℕ} (σ : Fin d → Option (Fin J))
    (j : Fin (activeList σ).length) :
    (σ (activeEquiv σ j).1).isSome = true := by
  have h := activeEquiv_mem σ j
  exact (List.mem_filter.mp h).2

lemma mem_inactiveList_of_not_mem_active {d J : ℕ} (σ : Fin d → Option (Fin J))
    {i : Fin d} (hi : i ∉ activeList σ) : i ∈ inactiveList σ := by
  classical
  have hfin : i ∈ List.finRange d := List.mem_finRange i
  simp only [activeList, inactiveList, List.mem_filter] at hi ⊢
  refine ⟨hfin, ?_⟩
  have hnot : ¬ Option.isSome (σ i) = true := fun h => hi ⟨hfin, h⟩
  cases hσ : σ i <;> simp [hσ] at hnot ⊢

lemma not_mem_inactiveList_of_mem_active {d J : ℕ} (σ : Fin d → Option (Fin J))
    {i : Fin d} (hi : i ∈ activeList σ) : i ∉ inactiveList σ := by
  classical
  intro h
  have h1 := (List.mem_filter.mp hi).2
  have h2 := (List.mem_filter.mp h).2
  simp only [Bool.not_eq_true'] at h2
  rw [h1] at h2
  simp at h2

noncomputable def boundaryFixed {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (i : Fin d) : ℝ :=
  if h : i ∈ inactiveList σ then (if ε ⟨i, h⟩ then (1 : ℝ) else 0) else 0

lemma boundaryFixed_mem_Icc {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (i : Fin d) :
    0 ≤ boundaryFixed σ ε i ∧ boundaryFixed σ ε i ≤ 1 := by
  unfold boundaryFixed
  split_ifs <;> simp

lemma boundaryTerm_eq_sliceProj {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (f : E d → ℝ) (y : E d) :
    boundaryTerm σ ε f y =
      f (sliceEmbed (activeFinset σ) (activeEquiv σ) (boundaryFixed σ ε)
        (sliceProj (activeFinset σ) (activeEquiv σ) y)) := by
  classical
  unfold boundaryTerm
  congr 1
  ext i
  by_cases hi : i ∈ activeFinset σ
  · rw [sliceEmbed_ofLp, dif_pos hi]
    have hmem : i ∈ activeList σ := by simpa [activeFinset] using hi
    have hnot : i ∉ inactiveList σ := not_mem_inactiveList_of_mem_active σ hmem
    simp [setOnList_apply, sliceProj, hnot]
  · rw [sliceEmbed_ofLp, dif_neg hi]
    have hmem : i ∈ inactiveList σ :=
      mem_inactiveList_of_not_mem_active σ (by simpa [activeFinset] using hi)
    simp [setOnList_apply, boundaryFixed, hmem]

/-- The mixed active coefficient at the active cell containing `x`. -/
noncomputable def zeroCoeff {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (f : E d → ℝ)
    (x : E d) (hx : x ∈ cube d) : ℝ :=
  deltaList (fun i => activeH σ i) (activeList σ) (boundaryTerm σ ε f)
    (activeMidPoint (activeList σ) σ x hx)

lemma activeH_pos {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    0 < activeH σ i := by
  unfold activeH
  cases σ i with
  | none => norm_num
  | some l => positivity

lemma activeH_le_one {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    activeH σ i ≤ 1 := by
  unfold activeH
  cases σ i with
  | none => norm_num
  | some l => exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma deltaList_active_eq_mixed {d J : ℕ} (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) (x : E d) (hx : x ∈ cube d)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) :
    zeroCoeff σ ε f x hx =
      mixedDelta (fun j : Fin (activeList σ).length =>
          activeH σ (activeEquiv σ j).1)
        (fun z => f (sliceEmbed (activeFinset σ) (activeEquiv σ)
          (boundaryFixed σ ε) z))
        (sliceProj (activeFinset σ) (activeEquiv σ)
          (activeMidPoint (activeList σ) σ x hx)) := by
  classical
  let r := (activeList σ).length
  let e := activeEquiv σ
  let H' : Fin r → ℝ := fun j => activeH σ (e j).1
  let g : E r → ℝ := fun z => f (sliceEmbed (activeFinset σ) e
    (boundaryFixed σ ε) z)
  let y := activeMidPoint (activeList σ) σ x hx
  have hmap := list_map_finRange_perm_of_equiv (activeFinset σ) e
    (activeList_nodup σ) (by intro i; simp [activeFinset])
  have hperm : ((List.finRange r).map (fun j => (e j).1)).Perm (activeList σ) := hmap
  have hfull : (fun i => if hi : i ∈ activeFinset σ then
      H' (e.symm ⟨i, hi⟩) else 1) = fun i => activeH σ i := by
    funext i
    by_cases hi : i ∈ activeFinset σ
    · simp only [dif_pos hi]
      change activeH σ (e (e.symm ⟨i, hi⟩)).1 = activeH σ i
      rw [e.apply_symm_apply]
    · simp only [dif_neg hi]
      have hmem : i ∈ inactiveList σ :=
        mem_inactiveList_of_not_mem_active σ (by simpa [activeFinset] using hi)
      have hσ : σ i = none := inactiveList_property σ hmem
      simp [activeH, hσ]
  have hdecomp : boundaryTerm σ ε f = fun z => g (sliceProj (activeFinset σ) e z) := by
    funext z
    exact boundaryTerm_eq_sliceProj σ ε f z
  rw [zeroCoeff, hdecomp]
  have hL : deltaList (fun i => activeH σ i)
      ((List.finRange r).map (fun j => (e j).1))
      (fun z => g (sliceProj (activeFinset σ) e z)) y =
      mixedDelta H' g (sliceProj (activeFinset σ) e y) := by
    unfold mixedDelta
    rw [← hfull]
    exact deltaList_sliceProj (activeFinset σ) e H' (List.finRange r) g y
  rw [← hL]
  rw [deltaList_perm (fun i => activeH σ i) hperm]

/-! ## Uniform mixed-coefficient estimates -/

noncomputable def zeroZeta (d : ℕ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))

noncomputable def zeroKappa (d : ℕ) (s : ℝ) : ℝ := zeroZeta d s / 2

noncomputable def zeroEta (d : ℕ) (s : ℝ) : ℝ :=
  1 / 2 + zeroZeta d s - zeroKappa d s

lemma zeroZeta_pos {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 < zeroZeta d s := by
  unfold zeroZeta
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hnum : 0 < s - (d : ℝ) / 2 - 1 := by linarith
  have hpos : 0 < (s - (d : ℝ) / 2 - 1) / (d : ℝ) := div_pos hnum hd0
  positivity

lemma zeroZeta_le_quarter (d : ℕ) (s : ℝ) : zeroZeta d s ≤ 1 / 4 := by
  unfold zeroZeta
  have hmin : min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ 1 / 2 :=
    min_le_left _ _
  linarith

lemma zeroKappa_pos {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 < zeroKappa d s := by
  unfold zeroKappa
  linarith [zeroZeta_pos hd hs]

lemma zeroKappa_lt_zeta {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : (d : ℝ) / 2 + 1 < s) :
    zeroKappa d s < zeroZeta d s := by
  unfold zeroKappa
  linarith [zeroZeta_pos hd hs]

lemma one_half_add_zeta_pos {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 < 1 / 2 + zeroZeta d s := by
  linarith [zeroZeta_pos hd hs]

lemma zeroEta_pos {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 < zeroEta d s := by
  unfold zeroEta
  linarith [zeroKappa_lt_zeta hd hs]

lemma zeroEta_le_two_sub_kappa (d : ℕ) (s : ℝ) :
    zeroEta d s ≤ 2 - zeroKappa d s := by
  unfold zeroEta
  have hζ : zeroZeta d s ≤ 1 / 2 := by
    unfold zeroZeta
    have hmin : min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ 1 / 2 :=
      min_le_left _ _
    linarith
  linarith

lemma zeta_sum_margin {d r : ℕ} {s : ℝ} (hd : 0 < d) (hr : r ≤ d)
    (hr1 : 1 ≤ r) (hs : (d : ℝ) / 2 + 1 < s) :
    (r : ℝ) / 2 + 1 + (r : ℝ) * zeroZeta d s < s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr1)
  have hζdef : zeroZeta d s ≤ (1 / 2 : ℝ) * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
    unfold zeroZeta
    gcongr
    exact min_le_right _ _
  have hdζ : (d : ℝ) * zeroZeta d s ≤ (s - (d : ℝ) / 2 - 1) / 2 := by
    calc
      (d : ℝ) * zeroZeta d s ≤ (d : ℝ) * ((1 / 2 : ℝ) *
          ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hζdef hd0.le
      _ = (s - (d : ℝ) / 2 - 1) / 2 := by field_simp [ne_of_gt hd0]
  have hrζ : (r : ℝ) * zeroZeta d s ≤ (d : ℝ) * zeroZeta d s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (zeroZeta_pos hd hs).le
  have hrd : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
  nlinarith

lemma zeroCoeff_general_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d)
    (β : Fin (activeList σ).length → ℝ)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ2 : ∀ j, β j ≤ 2)
    (hβs : (∑ j, β j) < s) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ (activeList σ).length *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ β j := by
  classical
  let r := (activeList σ).length
  let e := activeEquiv σ
  let H' : Fin r → ℝ := fun j => activeH σ (e j).1
  let g : E r → ℝ := fun z => f (sliceEmbed (activeFinset σ) e
    (boundaryFixed σ ε) z)
  let y := activeMidPoint (activeList σ) σ x hx
  let z0 := sliceProj (activeFinset σ) e y
  have hfH : InHolder r s 1 g := by
    exact restriction_inHolder hf (activeFinset σ) e
      (fun i _ => boundaryFixed_mem_Icc σ ε i)
  have hH0 : ∀ j, 0 < H' j := fun j => activeH_pos σ _
  have hH1 : ∀ j, H' j ≤ 1 := fun j => activeH_le_one σ _
  have hz0cube : z0 ∈ cube r := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hmid := (activeMidPoint_mem_cube (L := activeList σ) σ x hx) (e j).1
    simp only [sliceProj, z0, WithLp.ofLp_toLp]
    simpa [y] using hmid
  have hz0marg : ∀ j, H' j / 2 ≤ z0.ofLp j ∧ z0.ofLp j ≤ 1 - H' j / 2 := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hAct : ∀ i ∈ activeList σ, (σ i).isSome = true :=
      fun i hi => (List.mem_filter.mp hi).2
    have hm := activeMidPoint_margin (L := activeList σ) σ x hx hAct hmem
    simpa [z0, y, sliceProj, H'] using hm
  have hdif : zeroCoeff σ ε f x hx = mixedDelta H' g z0 := by
    simpa [r, e, H', g, y, z0] using deltaList_active_eq_mixed σ f x hx ε
  rw [hdif]
  have hs0 : 0 < s := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hbound := mixed_centered_difference_bound hfH hs0 hH0 hH1
    hz0cube hz0marg hβ0 hβ2 hβs
  simpa [H', r] using hbound

lemma zeroCoeff_one_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hcard : (activeList σ).length = 1)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ d *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  classical
  let r := (activeList σ).length
  have hβ0 : ∀ j : Fin r, (0 : ℝ) ≤ (2 : ℝ) := by intro j; norm_num
  have hβ2 : ∀ j : Fin r, (2 : ℝ) ≤ 2 := by intro j; norm_num
  have hsum : (∑ _j : Fin r, (2 : ℝ)) < s := by
    have hcardR : r = 1 := hcard
    rw [hcardR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb := zeroCoeff_general_bound hf hd hs σ ε x hx (fun _ => (2 : ℝ))
    hβ0 hβ2 hsum
  have hrle : (activeList σ).length ≤ d := by
    simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
      (List.finRange d)
  have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hrle
  have hprod :
      (∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ)) ≤
        ∏ j : Fin r,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
    refine Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
    intro j _
    have hpos := activeH_pos σ (activeEquiv σ j).1
    have hle := activeH_le_one σ (activeEquiv σ j).1
    have hζ : zeroZeta d s ≤ 1 / 2 := by
      unfold zeroZeta
      have hmin : min (1 / 2 : ℝ) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ 1 / 2 :=
        min_le_left _ _
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hpos hle (by linarith)
  have hprod_nonneg :
      0 ≤ ∏ j : Fin r,
        (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
  have hprod2_nonneg :
      0 ≤ ∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ) :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
  calc
    |zeroCoeff σ ε f x hx|
        ≤ (2 : ℝ) ^ r * ∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ) := hb
    _ ≤ (2 : ℝ) ^ d *
          ∏ j : Fin r,
            (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
      exact mul_le_mul hpow hprod hprod2_nonneg (by positivity)

lemma zeroCoeff_many_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hcard : 2 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ d *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  classical
  let r := (activeList σ).length
  let ζ := zeroZeta d s
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hcard
  let j0 : Fin r := ⟨0, hrpos⟩
  let β : Fin r → ℝ := fun j => (1 / 2 + ζ) + (if j = j0 then (1 : ℝ) else 0)
  have hβ0 : ∀ j, 0 ≤ β j := by
    intro j
    have hζ : 0 < ζ := zeroZeta_pos (by omega) hs
    dsimp [β]
    split_ifs <;> linarith
  have hβ2 : ∀ j, β j ≤ 2 := by
    intro j
    have hζ : ζ ≤ 1 / 4 := zeroZeta_le_quarter d s
    dsimp [β]
    split_ifs <;> linarith
  have hsumβ : (∑ j : Fin r, β j) = (r : ℝ) / 2 + 1 + (r : ℝ) * ζ := by
    dsimp [β]
    rw [Finset.sum_add_distrib]
    have hconst : (∑ j : Fin r, (1 / 2 + ζ)) = (r : ℝ) * (1 / 2 + ζ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hind : (∑ j : Fin r, (if j = j0 then (1 : ℝ) else 0)) = 1 := by
      simpa using (Finset.sum_ite_eq' (Finset.univ : Finset (Fin r)) j0
        (fun _ : Fin r => (1 : ℝ)))
    rw [hconst, hind]
    ring
  have hβs : (∑ j : Fin r, β j) < s := by
    rw [hsumβ]
    have hrle : r ≤ d := by
      dsimp [r]
      have : (activeList σ).length ≤ (List.finRange d).length :=
        List.length_filter_le _ _
      simpa using this
    exact zeta_sum_margin (by omega) hrle (by omega) hs
  have hb := zeroCoeff_general_bound hf hd hs σ ε x hx β hβ0 hβ2 hβs
  have hprod : (∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ β j) ≤
      ∏ j : Fin r,
        (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + ζ) := by
    refine Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
    intro j _
    have hpos := activeH_pos σ (activeEquiv σ j).1
    have hle := activeH_le_one σ (activeEquiv σ j).1
    have hbase : 0 ≤ 1 / 2 + ζ := (one_half_add_zeta_pos (by omega) hs).le
    have hpowle : activeH σ (activeEquiv σ j).1 ^ β j ≤
        activeH σ (activeEquiv σ j).1 ^ (1 / 2 + ζ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hpos hle
      dsimp [β]
      split_ifs <;> linarith
    exact hpowle
  have hrle : r ≤ d := by
    dsimp [r]
    have hle : (activeList σ).length ≤ (List.finRange d).length := by
      simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
        (List.finRange d)
    simpa using hle
  have hpowrd : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hrle
  have hprod_nonneg :
      0 ≤ ∏ j : Fin r,
        (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + ζ) :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
  calc
    |zeroCoeff σ ε f x hx|
        ≤ (2 : ℝ) ^ r * ∏ j : Fin r, (activeH σ (activeEquiv σ j).1) ^ β j := hb
    _ ≤ (2 : ℝ) ^ r * ∏ j : Fin r,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + ζ) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (2 : ℝ) ^ d * ∏ j : Fin r,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + ζ) := by
      exact mul_le_mul_of_nonneg_right hpowrd hprod_nonneg

lemma zeroCoeff_one_sharp {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hcard : (activeList σ).length = 1)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ (activeList σ).length *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (2 : ℝ) := by
  classical
  let r := (activeList σ).length
  have hβ0 : ∀ j : Fin r, (0 : ℝ) ≤ (2 : ℝ) := by intro j; norm_num
  have hβ2 : ∀ j : Fin r, (2 : ℝ) ≤ 2 := by intro j; norm_num
  have hsum : (∑ _j : Fin r, (2 : ℝ)) < s := by
    rw [show r = 1 by simpa [r] using hcard]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simpa [r] using zeroCoeff_general_bound hf hd hs σ ε x hx (fun _ => (2 : ℝ))
    hβ0 hβ2 hsum

lemma zeroCoeff_coord_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hcard : 2 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d)
    (j0 : Fin (activeList σ).length) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ (activeList σ).length *
        (activeH σ (activeEquiv σ j0).1) ^ (3 / 2 + zeroZeta d s) *
        ∏ j ∈ (Finset.univ : Finset (Fin (activeList σ).length)).erase j0,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  classical
  let r := (activeList σ).length
  let ζ := zeroZeta d s
  let H : Fin r → ℝ := fun j => activeH σ (activeEquiv σ j).1
  let β : Fin r → ℝ := fun j => (1 / 2 + ζ) + (if j = j0 then (1 : ℝ) else 0)
  have hβ0 : ∀ j, 0 ≤ β j := by
    intro j
    have hζ : 0 < ζ := zeroZeta_pos (by omega) hs
    dsimp [β]
    split_ifs <;> linarith
  have hβ2 : ∀ j, β j ≤ 2 := by
    intro j
    have hζ : ζ ≤ 1 / 4 := zeroZeta_le_quarter d s
    dsimp [β]
    split_ifs <;> linarith
  have hsumβ : (∑ j : Fin r, β j) = (r : ℝ) / 2 + 1 + (r : ℝ) * ζ := by
    dsimp [β]
    rw [Finset.sum_add_distrib]
    have hconst : (∑ j : Fin r, (1 / 2 + ζ)) = (r : ℝ) * (1 / 2 + ζ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hind : (∑ j : Fin r, (if j = j0 then (1 : ℝ) else 0)) = 1 := by
      simpa using (Finset.sum_ite_eq' (Finset.univ : Finset (Fin r)) j0
        (fun _ : Fin r => (1 : ℝ)))
    rw [hconst, hind]
    ring
  have hrle : r ≤ d := by
    dsimp [r]
    have : (activeList σ).length ≤ (List.finRange d).length := by
      simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
        (List.finRange d)
    simpa using this
  have hβs : (∑ j : Fin r, β j) < s := by
    rw [hsumβ]
    exact zeta_sum_margin (by omega) hrle (by omega) hs
  have hb := zeroCoeff_general_bound hf hd hs σ ε x hx β hβ0 hβ2 hβs
  have hprod_point : ∀ j : Fin r, H j ^ β j =
      H j ^ (1 / 2 + ζ) * (if j = j0 then H j else 1) := by
    intro j
    dsimp [β]
    by_cases hj : j = j0
    · simp only [if_pos hj]
      have hpow : H j ^ ((1 / 2 + ζ) + 1) =
          H j ^ (1 / 2 + ζ) * H j ^ (1 : ℝ) := by
        exact Real.rpow_add (activeH_pos σ (activeEquiv σ j).1) _ _
      rw [hpow, Real.rpow_one]
    · simp only [if_neg hj]
      ring_nf
  have hprodeq :
      (∏ j : Fin r, H j ^ β j) =
        (∏ j : Fin r, H j ^ (1 / 2 + ζ)) * H j0 := by
    simp_rw [hprod_point]
    rw [Finset.prod_mul_distrib]
    have hind : (∏ j : Fin r, (if j = j0 then H j else (1 : ℝ))) = H j0 := by
      simpa using (Finset.prod_ite_eq' (Finset.univ : Finset (Fin r)) j0
        (fun j : Fin r => H j))
    rw [hind]
  have hsplit :
      (∏ j : Fin r, H j ^ (1 / 2 + ζ)) * H j0 =
        H j0 ^ (1 / 2 + ζ) * H j0 *
          (∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ (1 / 2 + ζ)) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun j => H j ^ (1 / 2 + ζ))
      (Finset.mem_univ j0)]
    ring
  have hHpow : H j0 ^ (1 / 2 + ζ) * H j0 = H j0 ^ (3 / 2 + ζ) := by
    calc
      H j0 ^ (1 / 2 + ζ) * H j0
          = H j0 ^ (1 / 2 + ζ) * H j0 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = H j0 ^ ((1 / 2 + ζ) + 1) :=
          (Real.rpow_add (activeH_pos σ (activeEquiv σ j0).1) _ _).symm
      _ = H j0 ^ (3 / 2 + ζ) := by
          rw [show (1 / 2 + ζ) + 1 = 3 / 2 + ζ by ring]
  calc
    |zeroCoeff σ ε f x hx|
        ≤ (2 : ℝ) ^ r * ∏ j : Fin r, H j ^ β j := by
          simpa [r, H] using hb
    _ = (2 : ℝ) ^ r * (H j0 ^ (1 / 2 + ζ) * H j0 *
          ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ (1 / 2 + ζ)) := by
          rw [hprodeq, hsplit]
    _ = (2 : ℝ) ^ r * H j0 ^ (3 / 2 + ζ) *
          ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ (1 / 2 + ζ) := by
          rw [hHpow]
          ring

lemma zeroCoeff_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ d *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  have hpos : 0 < (activeList σ).length := by
    by_contra h
    have hzero : (activeList σ).length = 0 := Nat.eq_zero_of_not_pos h
    have hnil : activeList σ = [] := List.eq_nil_of_length_eq_zero hzero
    apply hne
    funext i
    have hnot : i ∉ activeList σ := by simp [hnil]
    have hinact : i ∈ inactiveList σ := mem_inactiveList_of_not_mem_active σ hnot
    have hsome := (List.mem_filter.mp hinact).2
    have hσ : ¬ (σ i).isSome = true := by simpa using hsome
    cases h : σ i with
    | none => rfl
    | some l => simp [h] at hσ
  cases Nat.eq_or_lt_of_le hpos with
  | inl heq => exact zeroCoeff_one_bound hf hd hs σ heq.symm ε x hx
  | inr hgt => exact zeroCoeff_many_bound hf hd hs σ (Nat.succ_le_of_lt hgt) ε x hx

end LipschitzNN
