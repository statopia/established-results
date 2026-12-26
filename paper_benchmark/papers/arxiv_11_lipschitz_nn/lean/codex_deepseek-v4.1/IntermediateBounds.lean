import IntermediateR1

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Combined intermediate coefficient bounds and rescaling -/

noncomputable def intermediateH (J : ℕ) : ℝ :=
  (((2 : ℕ) ^ J : ℕ) : ℝ)⁻¹

lemma intermediateH_pos (J : ℕ) : 0 < intermediateH J := by
  unfold intermediateH
  positivity

lemma intermediateH_le_one (J : ℕ) : intermediateH J ≤ 1 := by
  unfold intermediateH
  have h1 : (1 : ℝ) ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow J 2 (by norm_num)
  exact inv_le_one_of_one_le₀ h1

noncomputable def detailMax {d J : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) : ℝ := by
  classical
  exact (Finset.univ : Finset ((Fin (alphaQ α) → Fin (2 ^ J)) × DetailCell σ)).sup'
    Finset.univ_nonempty
    (fun kb => |detailCoeff α f (2 ^ J) η σ ε kb.1 kb.2|)

lemma le_detailMax {d J : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    |detailCoeff α f (2 ^ J) η σ ε k b| ≤ detailMax α f η σ ε := by
  classical
  exact Finset.le_sup'
    (s := (Finset.univ : Finset ((Fin (alphaQ α) → Fin (2 ^ J)) × DetailCell σ)))
    (f := fun kb : (Fin (alphaQ α) → Fin (2 ^ J)) × DetailCell σ =>
      |detailCoeff α f (2 ^ J) η σ ε kb.1 kb.2|)
    (Finset.mem_univ (k, b))

lemma detailMax_nonneg {d J : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    0 ≤ detailMax α f η σ ε := by
  exact le_trans (abs_nonneg _)
    (le_detailMax α f η σ ε (fun _ => ⟨0, Nat.two_pow_pos J⟩)
      (fun i => ⟨0, Nat.two_pow_pos (sigmaLevel (σ i))⟩))

/-- The weighted centered-difference estimate for every intermediate multi-index. -/
lemma detailCoeff_bound_intermediate {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    let h := intermediateH J
    h ^ ((multiOrder α : ℝ) - 1 - (alphaQ α : ℝ) / 2) *
        |detailCoeff α f (2 ^ J) η σ ε k b| ≤
      (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
  classical
  intro h
  let r := multiOrder α
  let q := alphaQ α
  by_cases hr_eq : r = 1
  · have hα : multiOrder α = 1 := hr_eq
    have hq : q = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
    have hb := detailCoeff_bound_r1 hf hd hs α hα η hη σ ε k b
    have hexp : (r : ℝ) - 1 - (q : ℝ) / 2 = -(1 : ℝ) / 2 := by
      simp [r, q, hr_eq, hq]
      norm_num
    simpa [h, intermediateH, r, q, zeroWeightProduct, hexp] using hb
  · have hr2 : 2 ≤ r := by omega
    have hb := detailCoeff_bound_ge_two hf hd hs α hr2 (by simpa [r] using hrd)
      (by simpa [r] using hrs) η σ ε k b
    simpa [h, intermediateH, r, q, zeroWeightProduct] using hb

/-- Combined weighted estimate for the finite detail sup. -/
lemma detailMax_weighted_bound {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    let h := intermediateH J
    let r := multiOrder α
    let q := alphaQ α
    h ^ ((r : ℝ) - 1 - (q : ℝ) / 2) * detailMax α f η σ ε ≤
      (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
  classical
  intro h r q
  obtain ⟨kb, -, hkb⟩ :=
    Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset ((Fin (alphaQ α) → Fin (2 ^ J)) × DetailCell σ)))
      (H := Finset.univ_nonempty)
      (f := fun kb : (Fin (alphaQ α) → Fin (2 ^ J)) × DetailCell σ =>
        |detailCoeff α f (2 ^ J) η σ ε kb.1 kb.2|)
  have hsup : detailMax α f η σ ε =
      |detailCoeff α f (2 ^ J) η σ ε kb.1 kb.2| := by
    simpa [detailMax] using hkb
  calc
    h ^ ((r : ℝ) - 1 - (q : ℝ) / 2) * detailMax α f η σ ε
        = h ^ ((r : ℝ) - 1 - (q : ℝ) / 2) *
            |detailCoeff α f (2 ^ J) η σ ε kb.1 kb.2| := by rw [hsup]
    _ ≤ (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) :=
          detailCoeff_bound_intermediate hf hd hs α hr1 hrd hrs η hη σ ε kb.1 kb.2

/-! ### Scaled coefficients, envelopes, and cell counts -/

noncomputable def intermediateScale {d J : ℕ} (s : ℝ) (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : ℝ :=
  zeroWeightProduct σ (zeroKappa d s)

noncomputable def intermediateEnvelopeFactor {d J : ℕ} (s : ℝ) (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : ℝ :=
  zeroWeightProduct σ (zeroEta d s)

noncomputable def intermediateCoeff {d : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (J : ℕ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) : ℝ :=
  (((2 : ℝ) ^ (alphaQ α))⁻¹) * (intermediateH J) ^ (multiOrder α : ℝ) /
      intermediateScale s α σ * detailCoeff α f (2 ^ J) η σ ε k b

noncomputable def intermediateEnvelope {d : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (J : ℕ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) : ℝ :=
  (((2 : ℝ) ^ (alphaQ α))⁻¹) * (intermediateH J) ^ (multiOrder α : ℝ) /
      intermediateScale s α σ * detailMax α f η σ ε

noncomputable def intermediateCellCount {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : ℝ :=
  (((((2 : ℕ) ^ J : ℕ) : ℝ) ^ (alphaQ α))) *
    ∏ j : Fin (activeList σ).length,
      (activeH σ (activeEquiv σ j).1)⁻¹

lemma zeroWeightProduct_pos {d J : ℕ} (σ : Fin d → Option (Fin J)) (β : ℝ) :
    0 < zeroWeightProduct σ β := by
  unfold zeroWeightProduct
  exact Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (activeH_pos σ _) β)

lemma intermediateScale_pos {d J : ℕ} {s : ℝ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    0 < intermediateScale s α σ :=
  zeroWeightProduct_pos σ _

lemma intermediateScale_nonneg {d J : ℕ} {s : ℝ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    0 ≤ intermediateScale s α σ :=
  (intermediateScale_pos α σ).le

lemma intermediateScale_le_one {d J : ℕ} {s : ℝ} {α : MultiIndex d}
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateScale s α σ ≤ 1 := by
  have hκ0 : 0 ≤ zeroKappa d s := (zeroKappa_pos (by omega) hs).le
  unfold intermediateScale zeroWeightProduct
  refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
  intro j _
  exact Real.rpow_le_one (activeH_pos σ _).le (activeH_le_one σ _) hκ0

lemma intermediateCoeff_factor_nonneg {d : ℕ} {s : ℝ} (α : MultiIndex d)
    (J : ℕ) (σ : Fin (alphaM α) → Option (Fin J)) :
    0 ≤ (((2 : ℝ) ^ (alphaQ α))⁻¹) * (intermediateH J) ^ (multiOrder α : ℝ) /
      intermediateScale s α σ := by
  exact div_nonneg
    (mul_nonneg (inv_nonneg.mpr (by positivity))
      (Real.rpow_nonneg (intermediateH_pos J).le (multiOrder α : ℝ)))
    (intermediateScale_pos α σ).le

lemma abs_intermediateCoeff {d : ℕ} {s : ℝ} (α : MultiIndex d) (f : E d → ℝ)
    (J : ℕ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    |intermediateCoeff α f J s η σ ε k b| =
      (((2 : ℝ) ^ (alphaQ α))⁻¹) * (intermediateH J) ^ (multiOrder α : ℝ) /
        intermediateScale s α σ *
        |detailCoeff α f (2 ^ J) η σ ε k b| := by
  rw [intermediateCoeff, abs_mul,
    abs_of_nonneg (intermediateCoeff_factor_nonneg α J σ)]

lemma intermediateEnvelope_nonneg {d : ℕ} {s : ℝ} (α : MultiIndex d) (f : E d → ℝ)
    (J : ℕ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    0 ≤ intermediateEnvelope α f J s η σ ε := by
  unfold intermediateEnvelope
  exact mul_nonneg (intermediateCoeff_factor_nonneg α J σ)
    (detailMax_nonneg α f η σ ε)

lemma abs_intermediateCoeff_le_envelope {d : ℕ} {s : ℝ}
    (α : MultiIndex d) (f : E d → ℝ) (J : ℕ)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J)) (b : DetailCell σ) :
    |intermediateCoeff α f J s η σ ε k b| ≤ intermediateEnvelope α f J s η σ ε := by
  rw [abs_intermediateCoeff, intermediateEnvelope]
  exact mul_le_mul_of_nonneg_left
    (le_detailMax α f η σ ε k b) (intermediateCoeff_factor_nonneg α J σ)

lemma zeroWeightProduct_div_scale_eq_envelope {M J : ℕ}
    (σ : Fin M → Option (Fin J)) (d : ℕ) (s : ℝ) :
    zeroWeightProduct σ (1 / 2 + zeroZeta d s) /
        zeroWeightProduct σ (zeroKappa d s) =
      zeroWeightProduct σ (zeroEta d s) := by
  simp only [zeroWeightProduct]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  have hHpos := activeH_pos σ (activeEquiv σ j).1
  rw [← Real.rpow_sub hHpos]
  rfl

lemma intermediateCellCount_nonneg {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    0 ≤ intermediateCellCount α σ := by
  unfold intermediateCellCount
  exact mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun j _ => inv_nonneg.mpr (activeH_pos σ _).le))

lemma intermediateCellCount_pos {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    0 < intermediateCellCount α σ := by
  unfold intermediateCellCount
  exact mul_pos (by positivity)
    (Finset.prod_pos (fun j _ => inv_pos.mpr (activeH_pos σ _)))

lemma intermediateCellCount_eq_inv_pow_mul {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateCellCount α σ =
      (intermediateH J)⁻¹ ^ (alphaQ α) *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1)⁻¹ := by
  classical
  unfold intermediateCellCount
  simp [intermediateH]

lemma intermediateEnvelope_le_weighted {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    intermediateEnvelope α f J s η σ ε ≤
      (2 : ℝ) ^ (d - alphaQ α) *
        (intermediateH J) ^ (1 + (alphaQ α : ℝ) / 2) *
          intermediateEnvelopeFactor s α σ := by
  classical
  let h := intermediateH J
  let r := multiOrder α
  let q := alphaQ α
  let ζ := zeroZeta d s
  have hhpos : 0 < h := intermediateH_pos J
  have hqle : q ≤ d := by
    have hq := alphaQ_le_multiOrder α
    omega
  have hweighted := detailMax_weighted_bound hf hd hs α hr1 hrd hrs η hη σ ε
  have hpow_mul : h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
      (h ^ ((r : ℝ) - 1 - (q : ℝ) / 2) * detailMax α f η σ ε) =
      detailMax α f η σ ε := by
    rw [← mul_assoc, ← Real.rpow_add hhpos]
    have hex : 1 + (q : ℝ) / 2 - (r : ℝ) +
        ((r : ℝ) - 1 - (q : ℝ) / 2) = 0 := by ring
    rw [hex, Real.rpow_zero, one_mul]
  have hmax : detailMax α f η σ ε ≤ h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
      ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + ζ)) := by
    calc
      detailMax α f η σ ε
          = h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
              (h ^ ((r : ℝ) - 1 - (q : ℝ) / 2) * detailMax α f η σ ε) := by
                rw [hpow_mul]
      _ ≤ h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
            ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + ζ)) := by
              exact mul_le_mul_of_nonneg_left
                (by simpa [h, r, q, ζ] using hweighted)
                (Real.rpow_nonneg hhpos.le _)
  have hprod : zeroWeightProduct σ (1 / 2 + ζ) /
      intermediateScale s α σ = intermediateEnvelopeFactor s α σ := by
    simpa [ζ, intermediateScale, intermediateEnvelopeFactor] using
      zeroWeightProduct_div_scale_eq_envelope (J := J) σ d s
  have hfactor : 0 ≤ (((2 : ℝ) ^ q)⁻¹) * h ^ (r : ℝ) /
      intermediateScale s α σ := by
    simpa [q, h, r] using intermediateCoeff_factor_nonneg (s := s) α J σ
  have hmain : intermediateEnvelope α f J s η σ ε ≤
      (((2 : ℝ) ^ q)⁻¹) * h ^ (r : ℝ) / intermediateScale s α σ *
        (h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
          ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + ζ))) := by
    exact mul_le_mul_of_nonneg_left hmax (by simpa [intermediateScale, h, q, r] using hfactor)
  have hrearr : (((2 : ℝ) ^ q)⁻¹) * h ^ (r : ℝ) / intermediateScale s α σ *
      (h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
        ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + ζ))) =
      ((2 : ℝ) ^ d * ((2 : ℝ) ^ q)⁻¹) *
        h ^ (1 + (q : ℝ) / 2) *
          (zeroWeightProduct σ (1 / 2 + ζ) / intermediateScale s α σ) := by
    field_simp [(intermediateScale_pos α σ).ne']
    rw [← Real.rpow_add hhpos]
    conv_rhs => rw [mul_comm]
    congr 1
    ring
  have hpowtwo : (2 : ℝ) ^ d * ((2 : ℝ) ^ q)⁻¹ = (2 : ℝ) ^ (d - q) := by
    rw [pow_sub₀ (2 : ℝ) (by norm_num) hqle]
  calc
    intermediateEnvelope α f J s η σ ε
        ≤ (((2 : ℝ) ^ q)⁻¹) * h ^ (r : ℝ) / intermediateScale s α σ *
            (h ^ (1 + (q : ℝ) / 2 - (r : ℝ)) *
              ((2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + ζ))) := by
              simpa [intermediateScale, h, q, r] using hmain
    _ = ((2 : ℝ) ^ d * ((2 : ℝ) ^ q)⁻¹) * h ^ (1 + (q : ℝ) / 2) *
          (zeroWeightProduct σ (1 / 2 + ζ) / intermediateScale s α σ) := by
            simpa [intermediateScale, h, q, r] using hrearr
    _ = (2 : ℝ) ^ (d - q) * h ^ (1 + (q : ℝ) / 2) *
          intermediateEnvelopeFactor s α σ := by
            rw [hpowtwo, hprod]

lemma intermediateEnvelopeFactor_nonneg {d J : ℕ} (s : ℝ) (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    0 ≤ intermediateEnvelopeFactor s α σ :=
  zeroWeightProduct_nonneg σ _

lemma intermediateEnvelopeFactor_le_one {d J : ℕ} {s : ℝ} {α : MultiIndex d}
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateEnvelopeFactor s α σ ≤ 1 := by
  have hη : 0 ≤ zeroEta d s := (zeroEta_pos (by omega) hs).le
  unfold intermediateEnvelopeFactor zeroWeightProduct
  refine Finset.prod_le_one
    (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
  intro j _
  exact Real.rpow_le_one (activeH_pos σ _).le (activeH_le_one σ _) hη

lemma intermediateH_le_activeH {m J : ℕ} (σ : Fin m → Option (Fin J)) (i : Fin m) :
    intermediateH J ≤ activeH σ i := by
  simpa [intermediateH] using activeH_ge_inv_two_pow σ i

lemma intermediateCellCount_mul_h_rpow {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateCellCount α σ * (intermediateH J) ^ (alphaQ α : ℝ) =
      ∏ j : Fin (activeList σ).length,
        (activeH σ (activeEquiv σ j).1)⁻¹ := by
  classical
  rw [intermediateCellCount_eq_inv_pow_mul]
  rw [Real.rpow_natCast]
  have hne : intermediateH J ≠ 0 := (intermediateH_pos J).ne'
  calc
    ((intermediateH J)⁻¹ ^ (alphaQ α) *
          ∏ j : Fin (activeList σ).length,
            (activeH σ (activeEquiv σ j).1)⁻¹) *
        (intermediateH J) ^ (alphaQ α)
        = ((intermediateH J)⁻¹ ^ (alphaQ α) *
            (intermediateH J) ^ (alphaQ α)) *
            ∏ j : Fin (activeList σ).length,
              (activeH σ (activeEquiv σ j).1)⁻¹ := by ring
    _ = ((intermediateH J)⁻¹ * intermediateH J) ^ (alphaQ α) *
          ∏ j : Fin (activeList σ).length,
            (activeH σ (activeEquiv σ j).1)⁻¹ := by
          rw [mul_pow]
    _ = ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1)⁻¹ := by
          rw [inv_mul_cancel₀ hne, one_pow, one_mul]

lemma intermediateCellCount_mul_h_ge_one {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    1 ≤ intermediateCellCount α σ * (intermediateH J) ^ (alphaQ α : ℝ) := by
  classical
  rw [intermediateCellCount_mul_h_rpow]
  calc
    1 = ∏ _j : Fin (activeList σ).length, (1 : ℝ) := by simp
    _ ≤ ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1)⁻¹ := by
          refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
          intro j _
          exact (one_le_inv₀ (activeH_pos σ _)).mpr (activeH_le_one σ _)

lemma intermediateEnvelope_sq_mul_cellCount_div_h_sq_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 /
        (intermediateH J) ^ 2 ≤ (4 : ℝ) ^ (d - alphaQ α) := by
  classical
  let h := intermediateH J
  let q := alphaQ α
  let B := (2 : ℝ) ^ (d - q)
  let E := intermediateEnvelopeFactor s α σ
  let P := (∏ j : Fin (activeList σ).length,
    activeH σ (activeEquiv σ j).1)⁻¹
  have hhpos : 0 < h := intermediateH_pos J
  have hle1 : h ≤ 1 := intermediateH_le_one J
  have hN0 : 0 ≤ intermediateCellCount α σ := intermediateCellCount_nonneg α σ
  have hA0 : 0 ≤ intermediateEnvelope α f J s η σ ε :=
    intermediateEnvelope_nonneg α f J η σ ε
  have hB0 : 0 ≤ B := by positivity
  have hE0 : 0 ≤ E := intermediateEnvelopeFactor_nonneg s α σ
  have hwt := intermediateEnvelope_le_weighted hf hd hs α hr1 hrd hrs η hη σ ε
  have hA2 : (intermediateEnvelope α f J s η σ ε) ^ 2 ≤
      (B * h ^ (1 + (q : ℝ) / 2) * E) ^ 2 := by
    exact pow_le_pow_left₀ hA0 (by simpa [B, E, h, q] using hwt) 2
  have hstep : intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 /
        h ^ 2 ≤ intermediateCellCount α σ * (B * h ^ (1 + (q : ℝ) / 2) * E) ^ 2 /
          h ^ 2 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA2 hN0) (sq_nonneg _)
  have hNpow : intermediateCellCount α σ * h ^ (q : ℝ) = P := by
    simpa [h, q] using intermediateCellCount_mul_h_rpow α σ
  have hsq : (h ^ (1 + (q : ℝ) / 2)) ^ 2 = h ^ (2 + (q : ℝ)) := by
    rw [sq, ← Real.rpow_add hhpos]
    congr 1
    ring
  have hcalc : intermediateCellCount α σ * (B * h ^ (1 + (q : ℝ) / 2) * E) ^ 2 /
        h ^ 2 = B ^ 2 * P * E ^ 2 := by
    have hRHS : (B * h ^ (1 + (q : ℝ) / 2) * E) ^ 2 =
        B ^ 2 * h ^ (2 + (q : ℝ)) * E ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
    rw [hRHS]
    have hdiv : h ^ (2 + (q : ℝ)) / h ^ 2 = h ^ (q : ℝ) := by
      rw [Real.rpow_add hhpos]
      rw [Real.rpow_two]
      field_simp [hhpos.ne']
    calc
      intermediateCellCount α σ * (B ^ 2 * h ^ (2 + (q : ℝ)) * E ^ 2) / h ^ 2
          = (intermediateCellCount α σ * h ^ (q : ℝ)) * (B ^ 2 * E ^ 2) := by
              calc
                intermediateCellCount α σ * (B ^ 2 * h ^ (2 + (q : ℝ)) * E ^ 2) / h ^ 2
                    = intermediateCellCount α σ * B ^ 2 *
                        (h ^ (2 + (q : ℝ)) / h ^ 2) * E ^ 2 := by
                          field_simp [hhpos.ne']
                _ = intermediateCellCount α σ * B ^ 2 * h ^ (q : ℝ) * E ^ 2 := by
                          rw [hdiv]
                _ = (intermediateCellCount α σ * h ^ (q : ℝ)) *
                      (B ^ 2 * E ^ 2) := by ring
      _ = B ^ 2 * P * E ^ 2 := by
              rw [hNpow]
              ring
  have hPE : P * E ^ 2 = ∏ j : Fin (activeList σ).length,
      (activeH σ (activeEquiv σ j).1) ^ (zeroZeta d s) := by
    unfold P E intermediateEnvelopeFactor zeroWeightProduct
    rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hHpos := activeH_pos σ (activeEquiv σ j).1
    rw [← Real.rpow_neg_one]
    rw [sq, ← Real.rpow_add hHpos]
    rw [← Real.rpow_add hHpos]
    congr 1
    unfold zeroEta zeroKappa
    ring
  have hPle : P * E ^ 2 ≤ 1 := by
    rw [hPE]
    have hζ : 0 ≤ zeroZeta d s := (zeroZeta_pos (by omega) hs).le
    refine Finset.prod_le_one
      (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _) ?_
    intro j _
    exact Real.rpow_le_one (activeH_pos σ _).le (activeH_le_one σ _) hζ
  have hB2 : B ^ 2 = (4 : ℝ) ^ (d - q) := by
    dsimp [B]
    rw [← pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    conv_rhs => rw [← pow_mul]
    congr 1
    ring
  calc
    intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 /
        (intermediateH J) ^ 2
        ≤ intermediateCellCount α σ * (B * h ^ (1 + (q : ℝ) / 2) * E) ^ 2 /
            h ^ 2 := by simpa [h] using hstep
    _ = B ^ 2 * P * E ^ 2 := hcalc
    _ = B ^ 2 * (P * E ^ 2) := by ring
    _ ≤ B ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left hPle (sq_nonneg B)
    _ = (4 : ℝ) ^ (d - q) := hB2

lemma intermediateEnvelope_sq_mul_cellCount_div_sq_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (t : ℝ) (ht0 : 0 < t) (hht : intermediateH J ≤ t) :
    intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 / t ^ 2 ≤
      (4 : ℝ) ^ (d - alphaQ α) := by
  have hhpos : 0 < intermediateH J := intermediateH_pos J
  have hratio0 : 0 ≤ intermediateH J / t := div_nonneg hhpos.le ht0.le
  have hratio1 : intermediateH J / t ≤ 1 := by
    exact (div_le_one ht0).mpr hht
  have hratio2 : (intermediateH J / t) ^ 2 ≤ 1 := by
    have hsq0 : 0 ≤ (intermediateH J / t) ^ 2 := sq_nonneg _
    nlinarith
  have hbase0 : 0 ≤ intermediateCellCount α σ *
      (intermediateEnvelope α f J s η σ ε) ^ 2 / (intermediateH J) ^ 2 :=
    div_nonneg
      (mul_nonneg (intermediateCellCount_nonneg α σ)
        (sq_nonneg _))
      (sq_nonneg _)
  have hbase := intermediateEnvelope_sq_mul_cellCount_div_h_sq_le
    hf hd hs α hr1 hrd hrs η hη σ ε
  calc
    intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 / t ^ 2
        = (intermediateH J / t) ^ 2 *
            (intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 /
              (intermediateH J) ^ 2) := by
            field_simp [ht0.ne', hhpos.ne']
    _ ≤ 1 * (intermediateCellCount α σ * (intermediateEnvelope α f J s η σ ε) ^ 2 /
          (intermediateH J) ^ 2) :=
          mul_le_mul_of_nonneg_right hratio2 hbase0
    _ ≤ (4 : ℝ) ^ (d - alphaQ α) := by simpa using hbase

lemma intermediateEnvelope_div_h_three_halves_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) :
    intermediateEnvelope α f J s η σ ε /
        (intermediateH J) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (d - alphaQ α) := by
  classical
  let h := intermediateH J
  let q := alphaQ α
  let B := (2 : ℝ) ^ (d - q)
  let E := intermediateEnvelopeFactor s α σ
  have hhpos : 0 < h := intermediateH_pos J
  have hle1 : h ≤ 1 := intermediateH_le_one J
  have hqpos : 0 < q := alphaQ_pos α hr1
  have hexp : 0 ≤ (q : ℝ) / 2 - 1 / 2 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
    linarith
  have hpowle : h ^ ((q : ℝ) / 2 - 1 / 2) ≤ 1 :=
    Real.rpow_le_one hhpos.le hle1 hexp
  have hE1 : E ≤ 1 := intermediateEnvelopeFactor_le_one (α := α) (J := J) (s := s) hd hs σ
  have hE0 : 0 ≤ E := intermediateEnvelopeFactor_nonneg s α σ
  have hwt := intermediateEnvelope_le_weighted hf hd hs α hr1 hrd hrs η hη σ ε
  have h32pos : 0 < h ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hhpos _
  have hpowrat : h ^ (1 + (q : ℝ) / 2) / h ^ (3 / 2 : ℝ) =
      h ^ ((q : ℝ) / 2 - 1 / 2) := by
    rw [← Real.rpow_sub hhpos]
    congr 1
    ring
  have hdiv : (B * h ^ (1 + (q : ℝ) / 2) * E) / h ^ (3 / 2 : ℝ) =
      B * (h ^ (1 + (q : ℝ) / 2) / h ^ (3 / 2 : ℝ)) * E := by
    field_simp [h32pos.ne']
  have hB0 : 0 ≤ B := by positivity
  calc
    intermediateEnvelope α f J s η σ ε / (intermediateH J) ^ (3 / 2 : ℝ)
        ≤ (B * h ^ (1 + (q : ℝ) / 2) * E) / h ^ (3 / 2 : ℝ) := by
          exact div_le_div_of_nonneg_right (by simpa [B, E, h, q] using hwt) h32pos.le
    _ = B * (h ^ (1 + (q : ℝ) / 2) / h ^ (3 / 2 : ℝ)) * E := hdiv
    _ = B * h ^ ((q : ℝ) / 2 - 1 / 2) * E := by rw [hpowrat]
    _ ≤ B * 1 * 1 := by
          gcongr
    _ = B := by ring

lemma intermediateEnvelope_div_t_three_halves_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (t : ℝ) (ht0 : 0 < t) (hht : intermediateH J ≤ t) :
    intermediateEnvelope α f J s η σ ε / t ^ (3 / 2 : ℝ) ≤
      (2 : ℝ) ^ (d - alphaQ α) := by
  have hhpos : 0 < intermediateH J := intermediateH_pos J
  have hbase := intermediateEnvelope_div_h_three_halves_le
    hf hd hs α hr1 hrd hrs η hη σ ε
  have hratio0 : 0 ≤ intermediateH J / t := div_nonneg hhpos.le ht0.le
  have hratio1 : intermediateH J / t ≤ 1 := (div_le_one ht0).mpr hht
  have hratio : (intermediateH J / t) ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hratio0 hratio1 (by norm_num)
  have hA0 : 0 ≤ intermediateEnvelope α f J s η σ ε /
      (intermediateH J) ^ (3 / 2 : ℝ) := by
    exact div_nonneg (intermediateEnvelope_nonneg α f J η σ ε)
      (Real.rpow_pos_of_pos hhpos _).le
  have hEq : (intermediateH J / t) ^ (3 / 2 : ℝ) *
      (intermediateEnvelope α f J s η σ ε / (intermediateH J) ^ (3 / 2 : ℝ)) =
      intermediateEnvelope α f J s η σ ε / t ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hhpos.le ht0.le]
    field_simp [Real.rpow_pos_of_pos hhpos (3 / 2 : ℝ) |>.ne',
      Real.rpow_pos_of_pos ht0 (3 / 2 : ℝ) |>.ne']
  rw [← hEq]
  calc
    (intermediateH J / t) ^ (3 / 2 : ℝ) *
        (intermediateEnvelope α f J s η σ ε / (intermediateH J) ^ (3 / 2 : ℝ))
        ≤ 1 * (intermediateEnvelope α f J s η σ ε /
            (intermediateH J) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio hA0
    _ ≤ (2 : ℝ) ^ (d - alphaQ α) := by simpa using hbase

lemma two_pow_J_le_intermediateCellCount {d J : ℕ} (α : MultiIndex d)
    (hq : 1 ≤ alphaQ α) (σ : Fin (alphaM α) → Option (Fin J)) :
    (2 : ℝ) ^ J ≤ intermediateCellCount α σ := by
  classical
  let K : ℝ := (2 : ℝ) ^ J
  let P := (∏ j : Fin (activeList σ).length,
    activeH σ (activeEquiv σ j).1)⁻¹
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hKpos : 0 < K := by positivity
  have hP1 : 1 ≤ P := by
    have hprod : (∏ j : Fin (activeList σ).length,
        activeH σ (activeEquiv σ j).1) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (activeH_pos σ _).le)
        (fun j _ => activeH_le_one σ _)
    exact (one_le_inv₀ (Finset.prod_pos (fun j _ => activeH_pos σ _))).mpr hprod
  have hqK : K ≤ K ^ (alphaQ α) := by
    calc
      K = K ^ 1 := by rw [pow_one]
      _ ≤ K ^ (alphaQ α) := pow_le_pow_right₀ hK1 hq
  have hN : intermediateCellCount α σ = K ^ (alphaQ α) * P := by
    rw [intermediateCellCount_eq_inv_pow_mul]
    simp [K, P, intermediateH]
  calc
    (2 : ℝ) ^ J = K := rfl
    _ ≤ K ^ (alphaQ α) := hqK
    _ ≤ K ^ (alphaQ α) * P := le_mul_of_one_le_right (by positivity) hP1
    _ = intermediateCellCount α σ := hN.symm

end LipschitzNN
