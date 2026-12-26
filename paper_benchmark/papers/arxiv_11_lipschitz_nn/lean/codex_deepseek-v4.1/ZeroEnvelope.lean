import ZeroCoeffs

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Finite coefficient envelopes and geometric summability for the zero-order terms -/

/-- The geometric weight contributed by one option-valued coordinate. -/
noncomputable def zeroCoordWeight {J : ℕ} (β : ℝ) : Option (Fin J) → ℝ
  | none => 1
  | some l => (((2 : ℝ) ^ l.val)⁻¹) ^ β

lemma zeroCoordWeight_nonneg {J : ℕ} {β : ℝ} (o : Option (Fin J)) :
    0 ≤ zeroCoordWeight β o := by
  cases o with
  | none => simp [zeroCoordWeight]
  | some l => exact Real.rpow_nonneg (by positivity) _

/-- The product of the active mesh weights at exponent `β`. -/
noncomputable def zeroWeightProduct {d J : ℕ} (σ : Fin d → Option (Fin J)) (β : ℝ) : ℝ :=
  ∏ j : Fin (activeList σ).length,
    (activeH σ (activeEquiv σ j).1) ^ β

lemma zeroWeightProduct_eq_coord {d J : ℕ} (σ : Fin d → Option (Fin J)) (β : ℝ) :
    zeroWeightProduct σ β =
      ∏ i : Fin d, zeroCoordWeight (J := J) β (σ i) := by
  classical
  let F : Finset (Fin d) := Finset.univ.filter (fun i => (σ i).isSome)
  have hF : F = activeFinset σ := by
    ext i
    simp [F, activeFinset, activeList]
  have hleft : zeroWeightProduct σ β =
      ∏ i ∈ F, (activeH σ i) ^ β := by
    unfold zeroWeightProduct
    rw [hF]
    calc
      (∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ β)
          = ∏ i : {i : Fin d // i ∈ activeFinset σ},
              (activeH σ i.1) ^ β := by
            exact Equiv.prod_comp (activeEquiv σ)
              (fun i : {i : Fin d // i ∈ activeFinset σ} =>
                (activeH σ i.1) ^ β)
      _ = ∏ i ∈ activeFinset σ, (activeH σ i) ^ β :=
            Finset.prod_coe_sort (activeFinset σ) (fun i => (activeH σ i) ^ β)
  rw [hleft, Finset.prod_filter]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hi : (σ i).isSome
  · simp only [if_pos hi]
    cases hσ : σ i with
    | none => simp [hσ] at hi
    | some l => simp [zeroCoordWeight, activeH, hσ]
  · simp only [if_neg hi]
    cases hσ : σ i with
    | none => simp [zeroCoordWeight, hσ]
    | some l => simp [hσ] at hi

/-- The pointwise coefficient factor for nonempty active patterns, extended by zero at the
all-inactive pattern. -/
noncomputable def zeroCoeffWeightAt {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) : ℝ :=
  if σ = (fun _ => none) then 0 else zeroWeightProduct σ (1 / 2 + zeroZeta d s)

/-- The outer scale `c_σ = ∏ H_j^κ`. -/
noncomputable def zeroScale {d J : ℕ} (s : ℝ) (σ : Fin d → Option (Fin J)) : ℝ :=
  zeroWeightProduct σ (zeroKappa d s)

/-- The envelope factor `∏ H_j^η`. -/
noncomputable def zeroEnvelopeFactor {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) : ℝ :=
  zeroWeightProduct σ (zeroEta d s)

lemma zeroWeightProduct_nonneg {d J : ℕ} (σ : Fin d → Option (Fin J)) (β : ℝ) :
    0 ≤ zeroWeightProduct σ β := by
  unfold zeroWeightProduct
  exact Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le β)

lemma zeroCoeffWeightAt_nonneg {d J : ℕ} (s : ℝ) (σ : Fin d → Option (Fin J)) :
    0 ≤ zeroCoeffWeightAt s σ := by
  unfold zeroCoeffWeightAt
  split_ifs
  · exact le_rfl
  · exact zeroWeightProduct_nonneg σ _

lemma zeroScale_nonneg {d J : ℕ} (s : ℝ) (σ : Fin d → Option (Fin J)) :
    0 ≤ zeroScale s σ := zeroWeightProduct_nonneg σ _

lemma zeroScale_pos {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J)) :
    0 < zeroScale s σ := by
  unfold zeroScale zeroWeightProduct
  exact Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (activeH_pos σ _) _)

lemma zeroScale_le_one {d J : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) (σ : Fin d → Option (Fin J)) :
    zeroScale s σ ≤ 1 := by
  have hκ0 : 0 ≤ zeroKappa d s := (zeroKappa_pos (by omega) hs).le
  unfold zeroScale zeroWeightProduct
  refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
  intro j _
  have hHpos := activeH_pos σ (activeEquiv σ j).1
  have hHle := activeH_le_one σ (activeEquiv σ j).1
  exact Real.rpow_le_one hHpos.le hHle hκ0

lemma zeroCoeff_le_weight {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| ≤
      (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
  simpa [zeroWeightProduct] using zeroCoeff_bound hf hd hs σ hne ε x hx

/-- Dividing an envelope by the outer scale yields the sharper active-mesh factor. -/
lemma zeroCoeff_div_scale_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d) :
    |zeroCoeff σ ε f x hx| / zeroScale s σ ≤
      (2 : ℝ) ^ d * zeroEnvelopeFactor s σ := by
  have hscale0 : 0 < zeroScale s σ := zeroScale_pos σ
  have hbound := zeroCoeff_le_weight hf hd hs σ hne ε x hx
  have hproddiv : zeroWeightProduct σ (1 / 2 + zeroZeta d s) / zeroScale s σ =
      zeroEnvelopeFactor s σ := by
    simp only [zeroWeightProduct, zeroScale, zeroEnvelopeFactor]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hHpos := activeH_pos σ (activeEquiv σ j).1
    have hκpos : 0 < zeroKappa d s := zeroKappa_pos (by omega) hs
    rw [← Real.rpow_sub hHpos]
    congr 1
  calc
    |zeroCoeff σ ε f x hx| / zeroScale s σ
        ≤ ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s)) /
            zeroScale s σ := div_le_div_of_nonneg_right hbound hscale0.le
    _ = (2 : ℝ) ^ d * zeroEnvelopeFactor s σ := by
      rw [mul_div_assoc, hproddiv]

/-- After division by the outer scale, a coefficient on at least two active coordinates
retains one distinguished active mesh factor in addition to the common envelope. -/
lemma zeroCoeff_div_scale_sharp_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hcard : 2 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (x : E d) (hx : x ∈ cube d)
    (j0 : Fin (activeList σ).length) :
    |zeroCoeff σ ε f x hx| / zeroScale s σ ≤
      (2 : ℝ) ^ d * activeH σ (activeEquiv σ j0).1 * zeroEnvelopeFactor s σ := by
  classical
  let r := (activeList σ).length
  let H : Fin r → ℝ := fun j => activeH σ (activeEquiv σ j).1
  let ζ := zeroZeta d s
  let κ := zeroKappa d s
  let η := zeroEta d s
  let P := ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ (1 / 2 + ζ)
  let Q := ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ η
  have hscale0 : 0 < zeroScale s σ := zeroScale_pos σ
  have hbound := zeroCoeff_coord_bound hf hd hs σ hcard ε x hx j0
  have hscale_split : zeroScale s σ = H j0 ^ κ * (∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0,
      H j ^ κ) := by
    unfold zeroScale zeroWeightProduct
    change (∏ j : Fin r, H j ^ κ) = H j0 ^ κ *
      ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ κ
    rw [Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun j => H j ^ κ)
      (Finset.mem_univ j0)]
  have henv_split : zeroEnvelopeFactor s σ = H j0 ^ η * Q := by
    unfold zeroEnvelopeFactor zeroWeightProduct
    change (∏ j : Fin r, H j ^ η) = H j0 ^ η *
      ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ η
    rw [Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun j => H j ^ η)
      (Finset.mem_univ j0)]
  have hPQ : (∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ (1 / 2 + ζ)) /
      (∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ κ) = Q := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hHpos := activeH_pos σ (activeEquiv σ j).1
    rw [← Real.rpow_sub hHpos]
    congr 1
  have hHpow : H j0 ^ (3 / 2 + ζ) / H j0 ^ κ = H j0 * H j0 ^ η := by
    have hHpos := activeH_pos σ (activeEquiv σ j0).1
    calc
      H j0 ^ (3 / 2 + ζ) / H j0 ^ κ = H j0 ^ (3 / 2 + ζ - κ) :=
        (Real.rpow_sub hHpos _ _).symm
      _ = H j0 ^ (1 + η) := by
        congr 1
        dsimp [η, zeroEta, ζ, κ, zeroKappa]
        ring
      _ = H j0 ^ (1 : ℝ) * H j0 ^ η := Real.rpow_add hHpos _ _
      _ = H j0 * H j0 ^ η := by rw [Real.rpow_one]
  have hratio :
      (H j0 ^ (3 / 2 + ζ) * P) / (H j0 ^ κ *
          (∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ κ)) =
        H j0 * zeroEnvelopeFactor s σ := by
    rw [mul_div_mul_comm]
    rw [hHpow, hPQ, henv_split]
    ring
  have hpowrd : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ d := by
    dsimp [r]
    apply pow_le_pow_right₀ (by norm_num)
    have hle : (activeList σ).length ≤ (List.finRange d).length := by
      simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
        (List.finRange d)
    simpa using hle
  calc
    |zeroCoeff σ ε f x hx| / zeroScale s σ
        ≤ ((2 : ℝ) ^ r * (H j0 ^ (3 / 2 + ζ) * P)) / zeroScale s σ := by
          apply div_le_div_of_nonneg_right
          · simpa [r, H, P, ζ, mul_assoc] using hbound
          · exact hscale0.le
    _ = (2 : ℝ) ^ r * (H j0 * zeroEnvelopeFactor s σ) := by
          rw [hscale_split]
          rw [mul_div_assoc]
          rw [show (H j0 ^ (3 / 2 + ζ) * P) /
              (H j0 ^ κ * ∏ j ∈ (Finset.univ : Finset (Fin r)).erase j0, H j ^ κ) =
              H j0 * zeroEnvelopeFactor s σ by
            simpa [H, P, ζ, κ, η, Q] using hratio]
    _ ≤ (2 : ℝ) ^ d * (H j0 * zeroEnvelopeFactor s σ) := by
          exact mul_le_mul_of_nonneg_right hpowrd
            (mul_nonneg (activeH_pos σ _).le (zeroWeightProduct_nonneg σ _))
    _ = (2 : ℝ) ^ d * activeH σ (activeEquiv σ j0).1 * zeroEnvelopeFactor s σ := by
          dsimp [H]
          ring

lemma sum_coordWeight_eq_pow {d J : ℕ} (β : ℝ) :
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, zeroCoordWeight (J := J) β (σ i)) =
      (∑ o : Option (Fin J), zeroCoordWeight (J := J) β o) ^ d := by
  classical
  calc
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, zeroCoordWeight (J := J) β (σ i))
        = ∏ i : Fin d, ∑ o : Option (Fin J), zeroCoordWeight (J := J) β o :=
          (Fintype.prod_sum (fun (_ : Fin d) (o : Option (Fin J)) =>
            zeroCoordWeight β o)).symm
    _ = (∑ o : Option (Fin J), zeroCoordWeight (J := J) β o) ^ d := by
          simp [Finset.prod_const]

lemma sum_zeroCoeffWeightAt_eq {d J : ℕ} (s : ℝ) (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ σ : Fin d → Option (Fin J), zeroCoeffWeightAt s σ) =
      (∑ o : Option (Fin J), zeroCoordWeight (J := J) (1 / 2 + zeroZeta d s) o) ^ d - 1 := by
  classical
  let β := 1 / 2 + zeroZeta d s
  let f : (Fin d → Option (Fin J)) → ℝ :=
    fun σ => ∏ i : Fin d, zeroCoordWeight (J := J) β (σ i)
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  have hterm : ∀ σ, zeroCoeffWeightAt s σ =
      if σ = σ0 then 0 else f σ := by
    intro σ
    by_cases h : σ = σ0
    · simp [zeroCoeffWeightAt, h, σ0]
    · have h' : σ ≠ (fun _ => none) := by simpa [σ0] using h
      simp only [zeroCoeffWeightAt, if_neg h', f, if_neg h]
      rw [zeroWeightProduct_eq_coord]
  have hf0 : f σ0 = 1 := by
    simp [f, σ0, zeroCoordWeight]
  have hzero : zeroCoeffWeightAt s σ0 = 0 := by simp [zeroCoeffWeightAt, σ0]
  have hsubZ : (∑ σ ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).erase σ0,
        zeroCoeffWeightAt s σ) = ∑ σ, zeroCoeffWeightAt s σ :=
    Finset.sum_erase (s := (Finset.univ : Finset (Fin d → Option (Fin J))))
      (f := zeroCoeffWeightAt s) (a := σ0) hzero
  have hsub : (∑ σ ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).erase σ0,
        zeroCoeffWeightAt s σ) =
      ∑ σ ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).erase σ0, f σ := by
    refine Finset.sum_congr rfl ?_
    intro σ hσ
    have hne : σ ≠ σ0 := (Finset.mem_erase.mp hσ).1
    simp [hterm, hne]
  have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin d → Option (Fin J))) f
    (Finset.mem_univ σ0)
  rw [hf0] at herase
  rw [← hsubZ, hsub]
  rw [← sum_coordWeight_eq_pow (d := d) (J := J) β]
  change (∑ σ ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).erase σ0, f σ) =
    (∑ σ : Fin d → Option (Fin J), f σ) - 1
  rw [← herase]
  ring

lemma coordWeightSum_le_geom {J : ℕ} {β : ℝ} (hβ0 : 0 < β) :
    (∑ o : Option (Fin J), zeroCoordWeight (J := J) β o) ≤
      1 + 1 / (1 - (1 / 2 : ℝ) ^ β) := by
  classical
  let r : ℝ := (1 / 2 : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ0
  have hden : 0 < 1 - r := by linarith
  rw [Fintype.sum_option]
  simp only [zeroCoordWeight]
  have hterm : ∀ l : Fin J,
      (((2 : ℝ) ^ l.val)⁻¹) ^ β = r ^ l.val := by
    intro l
    have hbase : (((2 : ℝ) ^ l.val)⁻¹) = (1 / 2 : ℝ) ^ (l.val : ℝ) := by
      rw [Real.rpow_natCast]
      rw [← inv_pow]
      norm_num
    rw [hbase]
    calc
      ((1 / 2 : ℝ) ^ (l.val : ℝ)) ^ β
          = (1 / 2 : ℝ) ^ ((l.val : ℝ) * β) := by
            exact (Real.rpow_mul (x := (1 / 2 : ℝ)) (by norm_num) (l.val : ℝ) β).symm
      _ = (1 / 2 : ℝ) ^ (β * (l.val : ℝ)) := by ring_nf
      _ = ((1 / 2 : ℝ) ^ β) ^ (l.val : ℝ) := by
            exact Real.rpow_mul (x := (1 / 2 : ℝ)) (by norm_num) β (l.val : ℝ)
      _ = r ^ l.val := Real.rpow_natCast r l.val
  simp_rw [hterm]
  have hfin : (∑ l : Fin J, r ^ l.val) = ∑ l ∈ Finset.range J, r ^ l := by
    exact Fin.sum_univ_eq_sum_range (fun l => r ^ l) J
  rw [hfin]
  have hrne : r ≠ 1 := ne_of_lt hr1
  have hgeom : (∑ l ∈ Finset.range J, r ^ l) = (r ^ J - 1) / (r - 1) :=
    geom_sum_eq hrne J
  rw [hgeom]
  have hrew : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
    field_simp [sub_ne_zero.mpr (ne_of_lt hr1), sub_ne_zero.mpr (ne_of_gt hden)]
    ring
  rw [hrew]
  have hnum : 1 - r ^ J ≤ 1 := by
    have hp : 0 ≤ r ^ J := pow_nonneg hr0 J
    linarith
  have hle : (1 - r ^ J) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right hnum hden.le
  linarith

/-- The finite sum of all nonempty zero-order coefficient envelopes is bounded uniformly
in the depth parameter `J`. -/
lemma sum_zeroCoeffWeightAt_le_uniform {d J : ℕ} (s : ℝ) (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ σ : Fin d → Option (Fin J), zeroCoeffWeightAt s σ) ≤
      (1 + 1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 + zeroZeta d s))) ^ d - 1 := by
  rw [sum_zeroCoeffWeightAt_eq s hd hs]
  have hβ0 : 0 < 1 / 2 + zeroZeta d s := one_half_add_zeta_pos (by omega) hs
  have hcoord := coordWeightSum_le_geom (J := J) hβ0
  have hbase0 : 0 ≤ ∑ o : Option (Fin J),
      zeroCoordWeight (J := J) (1 / 2 + zeroZeta d s) o := by
    exact Finset.sum_nonneg (fun o _ => zeroCoordWeight_nonneg o)
  have hpow := pow_le_pow_left₀ hbase0 hcoord d
  linarith

/-- A single uniform constant absorbing the geometric zero-order coefficient sum. -/
noncomputable def zeroSummableConst (d : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ d *
    ((1 + 1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 + zeroZeta d s))) ^ d - 1)

lemma zeroSummableConst_nonneg (d : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) : 0 ≤ zeroSummableConst d s := by
  have h := sum_zeroCoeffWeightAt_le_uniform (J := 0) s hd hs
  have hsJ : 0 ≤ ∑ σ : Fin d → Option (Fin 0), zeroCoeffWeightAt s σ :=
    Finset.sum_nonneg (fun σ _ => zeroCoeffWeightAt_nonneg s σ)
  unfold zeroSummableConst
  exact mul_nonneg (by positivity) (by linarith)

lemma sum_zeroCoeffBoundProduct_le {d J : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ σ : Fin d → Option (Fin J),
      if σ = (fun _ => none) then 0 else
        (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s)) ≤
      zeroSummableConst d s := by
  have h := sum_zeroCoeffWeightAt_le_uniform (J := J) s hd hs
  unfold zeroSummableConst
  have hsum : (∑ σ : Fin d → Option (Fin J),
      if σ = (fun _ => none) then 0 else
        (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s)) =
      (2 : ℝ) ^ d * ∑ σ : Fin d → Option (Fin J), zeroCoeffWeightAt s σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _
    unfold zeroCoeffWeightAt
    split_ifs <;> ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end LipschitzNN
