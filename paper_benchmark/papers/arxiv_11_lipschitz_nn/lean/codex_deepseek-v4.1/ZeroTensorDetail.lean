import ZeroMultiscale
import TensorDetail
import CenteredDifference

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Active tensor decomposition for the multiscale zeroth-order interpolant -/

/-- The spatial mesh `h = 2^{-l}` assigned to an active coordinate. -/
noncomputable def activeH {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) : ℝ :=
  match σ i with
  | none => 1
  | some l => ((2 : ℝ) ^ l.val)⁻¹

/-- The coarse grid size `K = 2^l` assigned to an active coordinate. -/
noncomputable def activeK {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) : ℕ :=
  match σ i with
  | none => 1
  | some l => 2 ^ l.val

lemma activeK_pos {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    0 < activeK σ i := by
  unfold activeK
  cases σ i <;> simp

lemma activeH_eq_inv {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    activeH σ i = ((activeK σ i : ℕ) : ℝ)⁻¹ := by
  unfold activeH activeK
  cases σ i with
  | none => norm_num
  | some l => simp

/-- The closed grid cell containing coordinate `i`, with right endpoint included
in the last cell. -/
noncomputable def activeCell {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) : Fin (activeK σ i) :=
  Scan.cellOf (activeK σ i) (activeK_pos σ i) (x.ofLp i)
    (hx i).1 (hx i).2

lemma cellOf_congr {K : ℕ} (hK : 0 < K) {z w : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hzw : z = w) :
    Scan.cellOf K hK z hz0 hz1 = Scan.cellOf K hK w hw0 hw1 := by
  subst hzw
  rfl

lemma activeCell_spec {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) :
    ((activeCell σ x i hx : ℕ) : ℝ) / (activeK σ i : ℝ) ≤ x.ofLp i ∧
      x.ofLp i ≤ (((activeCell σ x i hx : ℕ) : ℝ) + 1) / (activeK σ i : ℝ) := by
  exact Scan.cellOf_spec (activeK σ i) (activeK_pos σ i) (x.ofLp i)
    (hx i).1 (hx i).2

/-- Midpoint of the active grid cell containing coordinate `i`. -/
noncomputable def activeMidCoord {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) : ℝ :=
  (((activeCell σ x i hx : ℕ) : ℝ) + (1 / 2 : ℝ)) / (activeK σ i : ℝ)

/-- Replace the active coordinates in `L` by their cell midpoints. -/
noncomputable def activeMidPoint {d J : ℕ} (L : List (Fin d))
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d) : E d :=
  WithLp.toLp 2 (fun j =>
    if j ∈ L then activeMidCoord σ x j hx else x.ofLp j)

@[simp] lemma activeMidPoint_apply_mem {d J : ℕ} {L : List (Fin d)}
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d)
    {j : Fin d} (hj : j ∈ L) :
    (activeMidPoint L σ x hx).ofLp j = activeMidCoord σ x j hx := by
  simp [activeMidPoint, hj]

@[simp] lemma activeMidPoint_apply_not_mem {d J : ℕ} {L : List (Fin d)}
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d)
    {j : Fin d} (hj : j ∉ L) :
    (activeMidPoint L σ x hx).ofLp j = x.ofLp j := by
  simp [activeMidPoint, hj]

@[simp] lemma activeMidPoint_nil {d J : ℕ}
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d) :
    activeMidPoint ([] : List (Fin d)) σ x hx = x := by
  ext j
  simp [activeMidPoint]

lemma activeMidCoord_mem_Icc {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) :
    0 ≤ activeMidCoord σ x i hx ∧ activeMidCoord σ x i hx ≤ 1 := by
  have hKpos : (0 : ℝ) < (activeK σ i : ℝ) := by exact_mod_cast activeK_pos σ i
  constructor
  · unfold activeMidCoord
    positivity
  · unfold activeMidCoord
    rw [div_le_one hKpos]
    have ha1 : ((activeCell σ x i hx : ℕ) : ℝ) + 1 ≤ (activeK σ i : ℝ) := by
      have hlt := (activeCell σ x i hx).isLt
      exact_mod_cast hlt
    linarith

lemma activeMidPoint_mem_cube {d J : ℕ} {L : List (Fin d)}
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d) :
    activeMidPoint L σ x hx ∈ cube d := by
  intro j
  by_cases hj : j ∈ L
  · simp [hj, activeMidCoord_mem_Icc σ x j hx]
  · simp [hj, hx j]

lemma activeMidPoint_margin {d J : ℕ} {L : List (Fin d)}
    (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d)
    (hAct : ∀ i ∈ L, (σ i).isSome = true) {j : Fin d} (hj : j ∈ L) :
    activeH σ j / 2 ≤ (activeMidPoint L σ x hx).ofLp j ∧
      (activeMidPoint L σ x hx).ofLp j ≤ 1 - activeH σ j / 2 := by
  have hsome : (σ j).isSome = true := hAct j hj
  cases hσ : σ j with
  | none => simp [hσ] at hsome
  | some l =>
      have hKpos : (0 : ℝ) < (activeK σ j : ℝ) := by exact_mod_cast activeK_pos σ j
      have hH : activeH σ j = ((activeK σ j : ℕ) : ℝ)⁻¹ := activeH_eq_inv σ j
      have hle1 : ((activeCell σ x j hx : ℕ) : ℝ) + 1 ≤ (activeK σ j : ℝ) := by
        have hlt := (activeCell σ x j hx).isLt
        exact_mod_cast hlt
      have hmid : (activeMidPoint L σ x hx).ofLp j =
          (((activeCell σ x j hx : ℕ) : ℝ) + (1 / 2 : ℝ)) / (activeK σ j : ℝ) := by
        simp [activeMidPoint, hj, activeMidCoord]
      constructor
      · rw [hmid, hH]
        have hleft : ((activeK σ j : ℝ)⁻¹ / 2) =
            (1 / 2 : ℝ) / (activeK σ j : ℝ) := by
          field_simp [ne_of_gt hKpos]
        rw [hleft]
        exact div_le_div_of_nonneg_right (by
          have ha0 : (0 : ℝ) ≤ (activeCell σ x j hx : ℕ) := by positivity
          linarith) hKpos.le
      · rw [hmid, hH, le_sub_iff_add_le]
        have hcomb :
            (((activeCell σ x j hx : ℕ) : ℝ) + (1 / 2 : ℝ)) / (activeK σ j : ℝ) +
                ((activeK σ j : ℝ)⁻¹ / 2) =
              (((activeCell σ x j hx : ℕ) : ℝ) + 1) / (activeK σ j : ℝ) := by
          have hhalf : ((activeK σ j : ℝ)⁻¹ / 2) =
              (1 / 2 : ℝ) / (activeK σ j : ℝ) := by
            field_simp [ne_of_gt hKpos]
          rw [hhalf]
          field_simp [ne_of_gt hKpos]
          ring
        rw [hcomb, div_le_one hKpos]
        exact hle1

lemma activeMidPoint_eq_upd_tail {d J : ℕ} {i : Fin d} {is : List (Fin d)}
    (hni : i ∉ is) (σ : Fin d → Option (Fin J)) (x : E d) (hx : x ∈ cube d) :
    activeMidPoint (i :: is) σ x hx =
      activeMidPoint is σ (updCoord i (activeMidCoord σ x i hx) x)
        (updCoord_mem_cube (activeMidCoord_mem_Icc σ x i hx).1
          (activeMidCoord_mem_Icc σ x i hx).2 hx) := by
  let y := updCoord i (activeMidCoord σ x i hx) x
  let hy : y ∈ cube d :=
    updCoord_mem_cube (activeMidCoord_mem_Icc σ x i hx).1
      (activeMidCoord_mem_Icc σ x i hx).2 hx
  ext j
  by_cases hji : j = i
  · subst j
    simp [activeMidPoint, hni]
  · have hne_i : i ≠ j := fun h => hji h.symm
    have hcoord_y : y.ofLp j = x.ofLp j :=
      updCoord_of_ne (i := i) (j := j) hji _ x
    by_cases hj : j ∈ is
    · have hmem : j ∈ (i :: is) := by simp [hj]
      have hcell : activeCell σ y j hy = activeCell σ x j hx := by
        unfold activeCell
        exact cellOf_congr (activeK_pos σ j) (hy j).1 (hy j).2
          (hx j).1 (hx j).2 hcoord_y
      have hmidcell : activeMidCoord σ y j hy = activeMidCoord σ x j hx := by
        unfold activeMidCoord
        rw [hcell]
      rw [activeMidPoint_apply_mem σ x hx hmem,
        activeMidPoint_apply_mem σ y hy hj]
      exact hmidcell.symm
    · have hnot : j ∉ (i :: is) := by simp [hji, hj]
      rw [activeMidPoint_apply_not_mem σ x hx hnot,
        activeMidPoint_apply_not_mem σ y hy hj]
      exact hcoord_y.symm

/-! ### Commutation of centered differences with coordinate operators -/

lemma opI_smul {d : ℕ} (i : Fin d) (K : ℕ) (c : ℝ) (f : E d → ℝ) :
    opI i K (fun x => c * f x) = fun x => c * opI i K f x := by
  funext x
  simp only [opI_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

lemma updCoord_add_eq_add_coord {d : ℕ} (i : Fin d) (t : ℝ) (x : E d) :
    updCoord i (x.ofLp i + t) x = x + t • coord d i := by
  have hx : updCoord i (x.ofLp i) x = x := by
    ext j
    by_cases hj : j = i <;> simp [updCoord, hj]
  calc
    updCoord i (x.ofLp i + t) x = updCoord i (x.ofLp i) x + t • coord d i := by
      rw [updCoord_add_coord]
    _ = x + t • coord d i := by rw [hx]

lemma updCoord_sub_eq_sub_coord {d : ℕ} (i : Fin d) (t : ℝ) (x : E d) :
    updCoord i (x.ofLp i - t) x = x - t • coord d i := by
  have hx : updCoord i (x.ofLp i) x = x := by
    ext j
    by_cases hj : j = i <;> simp [updCoord, hj]
  calc
    updCoord i (x.ofLp i - t) x = updCoord i (x.ofLp i) x - t • coord d i := by
      rw [updCoord_sub_coord]
    _ = x - t • coord d i := by rw [hx]

lemma opI_updCoord {d : ℕ} {i j : Fin d} (hij : j ≠ i) (K : ℕ) (v : ℝ)
    (f : E d → ℝ) :
    opI i K (fun z => f (updCoord j v z)) =
      fun y => opI i K f (updCoord j v y) := by
  funext y
  simp only [opI_apply]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [updCoord_comm hij.symm ((m : ℝ) / (K : ℝ)) v y]
  have hcoord : (updCoord j v y).ofLp i = y.ofLp i :=
    updCoord_of_ne (i := j) (j := i) hij.symm v y
  rw [hcoord]

lemma opI_shift_coord {d : ℕ} {i j : Fin d} (hij : j ≠ i) (K : ℕ) (t : ℝ)
    (f : E d → ℝ) :
    opI j K (fun z => f (z + t • coord d i)) =
      fun y => opI j K f (y + t • coord d i) := by
  funext y
  simp only [opI_apply]
  refine Finset.sum_congr rfl ?_
  intro m _
  have harg : updCoord j ((m : ℝ) / (K : ℝ)) y + t • coord d i =
      updCoord j ((m : ℝ) / (K : ℝ)) (y + t • coord d i) := by
    calc
      updCoord j ((m : ℝ) / (K : ℝ)) y + t • coord d i
          = updCoord i ((updCoord j ((m : ℝ) / (K : ℝ)) y).ofLp i + t)
              (updCoord j ((m : ℝ) / (K : ℝ)) y) := by
              exact (updCoord_add_eq_add_coord i t _).symm
      _ = updCoord i (y.ofLp i + t) (updCoord j ((m : ℝ) / (K : ℝ)) y) := by
              rw [updCoord_of_ne (i := j) (j := i) hij.symm]
      _ = updCoord j ((m : ℝ) / (K : ℝ)) (updCoord i (y.ofLp i + t) y) := by
              rw [updCoord_comm hij.symm]
      _ = updCoord j ((m : ℝ) / (K : ℝ)) (y + t • coord d i) := by
              rw [updCoord_add_eq_add_coord]
  have htent : ((K : ℝ) * (y + t • coord d i).ofLp j - (m : ℝ)) =
      ((K : ℝ) * y.ofLp j - (m : ℝ)) := by
    congr 1
    simp [PiLp.add_apply, PiLp.smul_apply, coord_apply, hij]
  rw [harg, htent]

lemma centeredDelta_sub {d : ℕ} (i : Fin d) (h : ℝ) (f g : E d → ℝ) (x : E d) :
    centeredDelta d i h (fun z => f z - g z) x =
      centeredDelta d i h f x - centeredDelta d i h g x := by
  simp only [centeredDelta_eq_sum_three, mul_sub, Finset.sum_sub_distrib]

lemma centeredDelta_const_mul {d : ℕ} (i : Fin d) (h c : ℝ) (f : E d → ℝ) (x : E d) :
    centeredDelta d i h (fun z => c * f z) x =
      c * centeredDelta d i h f x := by
  simp only [centeredDelta_eq_sum_three, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma opI_centeredDelta_comm {d : ℕ} {i j : Fin d} (hij : j ≠ i) (K : ℕ)
    (h : ℝ) (f : E d → ℝ) :
    opI j K (fun z => centeredDelta d i h f z) =
      fun y => centeredDelta d i h (opI j K f) y := by
  let g₁ : E d → ℝ := fun z => f (z - (h / 2) • coord d i)
  let g₂ : E d → ℝ := fun z => f (z + (h / 2) • coord d i)
  have hcd : (fun z => centeredDelta d i h f z) =
      fun z => f z - (1 / 2) * g₁ z - (1 / 2) * g₂ z := by
    funext z
    simp [centeredDelta, g₁, g₂]
  have hg₁ : g₁ = fun z => f (z + (-(h / 2)) • coord d i) := by
    funext z
    simp [g₁, sub_eq_add_neg]
  have hg₂ : g₂ = fun z => f (z + (h / 2) • coord d i) := rfl
  calc
    opI j K (fun z => centeredDelta d i h f z)
        = opI j K (fun z => f z - (1 / 2) * g₁ z - (1 / 2) * g₂ z) := by rw [hcd]
    _ = (fun y => opI j K f y - (1 / 2) * opI j K g₁ y - (1 / 2) * opI j K g₂ y) := by
          funext y
          simp only [opI_sub, opI_smul]
    _ = (fun y => opI j K f y -
          (1 / 2) * opI j K f (y + (-(h / 2)) • coord d i) -
          (1 / 2) * opI j K f (y + (h / 2) • coord d i)) := by
          have hg₁' : opI j K g₁ =
              opI j K (fun z => f (z + (-(h / 2)) • coord d i)) := by rw [hg₁]
          have hg₂' : opI j K g₂ =
              opI j K (fun z => f (z + (h / 2) • coord d i)) := by rw [hg₂]
          rw [hg₁', hg₂', opI_shift_coord hij K (-(h / 2)) f,
            opI_shift_coord hij K (h / 2) f]
    _ = (fun y => centeredDelta d i h (opI j K f) y) := by
          funext y
          simp [centeredDelta, sub_eq_add_neg]

lemma opDelta_centeredDelta_comm {d : ℕ} {i j : Fin d} (hij : j ≠ i) (l : ℕ)
    (h : ℝ) (f : E d → ℝ) :
    opDelta j l (fun z => centeredDelta d i h f z) =
      fun y => centeredDelta d i h (opDelta j l f) y := by
  funext y
  unfold opDelta opILevel
  have h1 := congrFun (opI_centeredDelta_comm (d := d) hij (2 ^ (l + 1)) h f) y
  have h2 := congrFun (opI_centeredDelta_comm (d := d) hij (2 ^ l) h f) y
  calc
    opI j (2 ^ (l + 1)) (fun z => centeredDelta d i h f z) y -
        opI j (2 ^ l) (fun z => centeredDelta d i h f z) y
      = centeredDelta d i h (opI j (2 ^ (l + 1)) f) y -
          centeredDelta d i h (opI j (2 ^ l) f) y := by rw [h1, h2]
    _ = centeredDelta d i h
          (fun z => opI j (2 ^ (l + 1)) f z - opI j (2 ^ l) f z) y := by
          rw [centeredDelta_sub]

lemma optOpList_centeredDelta_comm {d J : ℕ} :
    ∀ (L : List (Fin d)) (σ : Fin d → Option (Fin J)),
      ∀ (i : Fin d) (h : ℝ) (f : E d → ℝ), i ∉ L →
        (fun y => centeredDelta d i h (fun z => optOpList L σ f z) y) =
          optOpList L σ (fun z => centeredDelta d i h f z)
  | [], σ, i, h, f, _ => by
      funext y
      rfl
  | j :: js, σ, i, h, f, hi => by
      have hji : i ≠ j := by
        intro hEq
        subst hEq
        exact hi (by simp)
      have htail : i ∉ js := fun hmem => hi (List.mem_cons_of_mem j hmem)
      have ih := optOpList_centeredDelta_comm js σ i h f htail
      funext y
      simp only [optOpList]
      rw [← ih]
      cases hσ : σ j with
      | none =>
          exact congrFun (opI_centeredDelta_comm (d := d) (j := j) (i := i)
            hji.symm 1 h (optOpList js σ f)).symm y
      | some l =>
          exact congrFun (opDelta_centeredDelta_comm (d := d) (j := j) (i := i)
            hji.symm l.val h (optOpList js σ f)).symm y

/-! ### The active tensor identity -/

noncomputable def activeTent {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) : ℝ :=
  Scan.tentV (activeH σ i) (activeCell σ x i hx).val (x.ofLp i)

lemma activeTent_eq_half_tent {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (i : Fin d) (hx : x ∈ cube d) :
    activeTent σ x i hx =
      activeH σ i / 2 * tent (2 * x.ofLp i / activeH σ i -
        (2 * (activeCell σ x i hx : ℕ) + 1)) := by
  unfold activeTent
  have hHpos : 0 < activeH σ i := by
    rw [activeH_eq_inv]
    have hKpos : (0 : ℝ) < (activeK σ i : ℝ) := by exact_mod_cast activeK_pos σ i
    exact inv_pos.mpr hKpos
  exact tentV_eq_half_mul_tent hHpos _ _

lemma opDelta_tent_factor {d J : ℕ} (σ : Fin d → Option (Fin J))
    (l : Fin J) (i : Fin d) (hσ : σ i = some l) (f : E d → ℝ)
    (x : E d) (hx : x ∈ cube d) :
    opDelta i l.val f x =
      (2 / activeH σ i) *
        centeredDelta d i (activeH σ i) f
          (updCoord i (activeMidCoord σ x i hx) x) *
        activeTent σ x i hx := by
  have hK : activeK σ i = 2 ^ l.val := by simp [activeK, hσ]
  have hKpos : (0 : ℝ) < (activeK σ i : ℝ) := by exact_mod_cast activeK_pos σ i
  have hH : activeH σ i = 1 / (activeK σ i : ℝ) := by
    rw [activeH_eq_inv, one_div]
  have hspec := activeCell_spec σ x i hx
  have hcent := opDelta_cell_eq_centered (d := d) (i := i) (K := activeK σ i)
    (activeK_pos σ i) f (hx i).1 (hx i).2 (activeCell σ x i hx) hspec.1 hspec.2
  have harg : (((2 * activeK σ i : ℕ) : ℝ) * x.ofLp i -
        (2 * (activeCell σ x i hx : ℝ) + 1)) =
      2 * x.ofLp i / activeH σ i - (2 * (activeCell σ x i hx : ℕ) + 1) := by
    rw [hH]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [ne_of_gt hKpos]
  have htent : tent (((2 * activeK σ i : ℕ) : ℝ) * x.ofLp i -
        (2 * (activeCell σ x i hx : ℝ) + 1)) = 2 * activeK σ i * activeTent σ x i hx := by
    rw [activeTent_eq_half_tent]
    rw [harg, hH]
    field_simp [ne_of_gt hKpos]
  have hOp : opDelta i l.val f x = opI i (2 * activeK σ i) f x - opI i (activeK σ i) f x := by
    unfold opDelta opILevel
    rw [hK]
    have hpow : 2 ^ (l.val + 1) = 2 * 2 ^ l.val := by rw [pow_succ]; ring
    rw [hpow]
  have htwo : (2 / activeH σ i) = 2 * (activeK σ i : ℝ) := by
    rw [hH]
    field_simp [ne_of_gt hKpos]
  rw [hOp, hcent, htent, htwo]
  rw [← hH]
  simp only [activeMidCoord]
  ring

lemma prod_cons_subtype {d : ℕ} {i : Fin d} {is : List (Fin d)}
    (hi : i ∉ is) (f : Fin d → ℝ) :
    (∏ j : {j : Fin d // j ∈ i :: is}, f j.1) =
      f i * ∏ j : {j : Fin d // j ∈ is}, f j.1 := by
  classical
  let e := listConsSubtypeEquiv (d := d) i is hi
  calc
    (∏ j : {j : Fin d // j ∈ i :: is}, f j.1)
        = ∏ o : Option {j : Fin d // j ∈ is}, f ((e.symm o).1) := by
          exact (Equiv.prod_comp e.symm
            (fun j : {j : Fin d // j ∈ i :: is} => f j.1)).symm
    _ = f i * ∏ j : {j : Fin d // j ∈ is}, f j.1 := by
          rw [Fintype.prod_option]
          simp [e, listConsSubtypeEquiv]

lemma opDeltaList_active_eq_centered {d J : ℕ} :
    ∀ (L : List (Fin d)) (σ : Fin d → Option (Fin J)),
      L.Nodup → (∀ i ∈ L, (σ i).isSome = true) →
      ∀ (f : E d → ℝ) (x : E d) (hx : x ∈ cube d),
        optOpList L σ f x =
          (∏ i : {i // i ∈ L}, (2 / activeH σ i.1)) *
            deltaList (fun i => activeH σ i) L f (activeMidPoint L σ x hx) *
            ∏ i : {i // i ∈ L}, activeTent σ x i.1 hx
  | [], σ, _, _, f, x, hx => by
      classical
      haveI : IsEmpty {j : Fin d // j ∈ ([] : List (Fin d))} :=
        ⟨fun j => List.not_mem_nil j.2⟩
      simp [optOpList, activeMidPoint_nil]
  | i :: is, σ, hnd, hAct, f, x, hx => by
      classical
      rcases List.nodup_cons.mp hnd with ⟨hi, hndTail⟩
      have hsome_i : (σ i).isSome = true := hAct i (by simp)
      cases hσ : σ i with
      | none => simp [hσ] at hsome_i
      | some l =>
          have hActTail : ∀ j ∈ is, (σ j).isSome = true :=
            fun j hj => hAct j (by simp [hj])
          let mid := activeMidCoord σ x i hx
          let y := updCoord i mid x
          have hy : y ∈ cube d :=
            updCoord_mem_cube (activeMidCoord_mem_Icc σ x i hx).1
              (activeMidCoord_mem_Icc σ x i hx).2 hx
          simp only [optOpList, optOp, hσ]
          rw [opDelta_tent_factor σ l i hσ (optOpList is σ f) x hx]
          have hcomm : centeredDelta d i (activeH σ i)
                (fun z => optOpList is σ f z) y =
              optOpList is σ (fun z => centeredDelta d i (activeH σ i) f z) y := by
            exact congrFun (optOpList_centeredDelta_comm is σ i (activeH σ i)
              f hi) y
          rw [hcomm]
          have ih := opDeltaList_active_eq_centered is σ hndTail hActTail
            (fun z => centeredDelta d i (activeH σ i) f z) y hy
          have hmidEq : activeMidPoint is σ y hy = activeMidPoint (i :: is) σ x hx :=
            (activeMidPoint_eq_upd_tail hi σ x hx).symm
          rw [ih, hmidEq]
          have htent_eq :
              (∏ j : {j // j ∈ is}, activeTent σ y j.1 hy) =
                (∏ j : {j // j ∈ is}, activeTent σ x j.1 hx) := by
            refine Finset.prod_congr rfl ?_
            intro j _
            have hji : j.1 ≠ i := by
              intro hEq
              exact hi (by simpa [hEq] using j.2)
            unfold activeTent
            have hcoord : y.ofLp j.1 = x.ofLp j.1 :=
              updCoord_of_ne (i := i) (j := j.1) (fun h : j.1 = i => hji h) _ x
            have hcell : activeCell σ y j.1 hy = activeCell σ x j.1 hx := by
              unfold activeCell
              exact cellOf_congr (activeK_pos σ j.1) (hy j.1).1 (hy j.1).2
                (hx j.1).1 (hx j.1).2 hcoord
            rw [hcell, hcoord]
          rw [htent_eq]
          have hdelta :
              deltaList (fun k => activeH σ k) is
                  (fun z => centeredDelta d i (activeH σ i) f z)
                  (activeMidPoint (i :: is) σ x hx) =
                deltaList (fun k => activeH σ k) (i :: is) f
                  (activeMidPoint (i :: is) σ x hx) := by
            have hp : (is ++ [i]).Perm (i :: is) := by
              simpa using (List.perm_append_comm (l₁ := is) (l₂ := [i])).symm
            have hperm := congrFun (deltaList_perm (fun k => activeH σ k) hp f)
              (activeMidPoint (i :: is) σ x hx)
            rw [← hperm, deltaList_append]
            rfl
          rw [← hdelta]
          rw [prod_cons_subtype hi (fun j => 2 / activeH σ j),
            prod_cons_subtype hi (fun j => activeTent σ x j hx)]
          ring

/-- Inactive-coordinate expansion of an active tensor component. -/
lemma optOpList_inactive_tensor_expand {d J : ℕ} (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    optOpList (List.finRange d) σ f x =
      ∑ ε : ({i : Fin d // i ∈ inactiveList σ} → Bool),
        ((∏ i : {i // i ∈ activeList σ}, (2 / activeH σ i.1)) *
          deltaList (fun i => activeH σ i) (activeList σ) (boundaryTerm σ ε f)
            (activeMidPoint (activeList σ) σ x hx) *
          ∏ i : {i // i ∈ activeList σ}, activeTent σ x i.1 hx) *
        boundaryProduct σ ε x := by
  classical
  rw [optOpList_inactive_expand σ f hx]
  refine Finset.sum_congr rfl ?_
  intro ε _
  congr 1
  have hAct : ∀ i ∈ activeList σ, (σ i).isSome = true :=
    fun i hi => (List.mem_filter.mp hi).2
  exact opDeltaList_active_eq_centered (activeList σ) σ (activeList_nodup σ) hAct
    (boundaryTerm σ ε f) x hx

end LipschitzNN
