import IntermediateBridge
import ZeroOrderFinal

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators Classical

namespace LipschitzNN

/-! ## Uniform weighted sums of intermediate envelope terms -/

/-- The finite set of multi-indices of bounded coordinate size. -/
noncomputable def boundedMultiIndexFinset (d U : ℕ) : Finset (MultiIndex d) := by
  classical
  exact (Finset.univ : Finset (Fin d → Fin (U + 1))).image
    (fun a i => (a i).val)

lemma mem_boundedMultiIndexFinset {d U : ℕ} {α : MultiIndex d}
    (hα : ∀ i, α i ≤ U) : α ∈ boundedMultiIndexFinset d U := by
  classical
  refine Finset.mem_image.mpr ?_
  let a : Fin d → Fin (U + 1) := fun i => ⟨α i, Nat.lt_succ_of_le (hα i)⟩
  refine ⟨a, Finset.mem_univ _, ?_⟩
  funext i
  rfl

lemma card_boundedMultiIndexFinset_le (d U : ℕ) :
    (boundedMultiIndexFinset d U).card ≤ (U + 1) ^ d := by
  classical
  calc
    (boundedMultiIndexFinset d U).card
        ≤ (Finset.univ : Finset (Fin d → Fin (U + 1))).card :=
          Finset.card_image_le
    _ = (U + 1) ^ d := by
          simp [Fintype.card_fun]

/-- All multi-indices that occur in the intermediate Taylor components. -/
noncomputable def intermediateAlphaFinset (d : ℕ) (U : ℕ) : Finset (MultiIndex d) :=
  (boundedMultiIndexFinset d U).filter
    (fun α => 1 ≤ multiOrder α ∧ multiOrder α ≤ d ∧ multiOrder α ≤ U)

lemma mem_intermediateAlphaFinset {d U : ℕ} {α : MultiIndex d}
    (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ U) : α ∈ intermediateAlphaFinset d U := by
  classical
  refine Finset.mem_filter.mpr ⟨?_, ⟨hr1, hrd, hrs⟩⟩
  apply mem_boundedMultiIndexFinset
  intro i
  calc
    α i ≤ ∑ j : Fin d, α j := Finset.single_le_sum (fun j _ => Nat.zero_le (α j))
      (Finset.mem_univ i)
    _ = multiOrder α := rfl
    _ ≤ U := hrs

lemma card_intermediateAlphaFinset_le (d U : ℕ) :
    (intermediateAlphaFinset d U).card ≤ (U + 1) ^ d :=
  (Finset.card_filter_le _ _).trans (card_boundedMultiIndexFinset_le d U)

/-- Count of admissible parity branches, bounded by all Boolean assignments. -/
lemma card_intermediateEtaIndex_le {d : ℕ} (α : MultiIndex d) :
    Fintype.card {η : Fin (alphaQ α) → Bool // alphaEtaValid α η} ≤ 2 ^ alphaQ α := by
  classical
  have hinj : Function.Injective
      (fun η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η} => η.1) :=
    Subtype.val_injective
  have h := Fintype.card_le_of_injective
    (fun η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η} => η.1) hinj
  simpa using h

lemma sum_inactive_eta_weightProduct_le {m J : ℕ} {s : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) (hm : m ≤ d) :
    (∑ σ : Fin m → Option (Fin J),
      (2 : ℝ) ^ (inactiveList σ).length *
        zeroWeightProduct σ (zeroEta d s)) ≤
      zeroPinnedWeightSumConst d (zeroEta d s) := by
  classical
  let β := zeroEta d s
  let base : ℝ := 2 + 1 / (1 - (1 / 2 : ℝ) ^ β)
  have hβ : 0 < β := zeroEta_pos (by omega) hs
  have hsum := sum_all_inactive_mul_weightProduct (d := m) (J := J) β
  have hcoord := zeroPinnedCoordWeight_sum_le (J := J) hβ
  have hcoord0 : 0 ≤ ∑ o : Option (Fin J), zeroPinnedCoordWeight J β o := by
    refine Finset.sum_nonneg ?_
    intro o _
    cases o with
    | none => simp [zeroPinnedCoordWeight]
    | some l =>
        simpa [zeroPinnedCoordWeight] using
          zeroCoordWeight_nonneg (J := J) (β := β) (some l)
  have hpow := pow_le_pow_left₀ hcoord0 hcoord m
  have hrpow0 : 0 ≤ (1 / 2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hrpow1 : (1 / 2 : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ β := by linarith
  have hbase_ge_two : 2 ≤ base := by
    dsimp [base]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one hden.le)
  have hmd := pow_le_pow_right₀ (show (1 : ℝ) ≤ base by linarith) hm
  calc
    (∑ σ : Fin m → Option (Fin J),
      (2 : ℝ) ^ (inactiveList σ).length *
        zeroWeightProduct σ (zeroEta d s))
        = (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) ^ m := by
          simpa [β] using hsum
    _ ≤ base ^ m := hpow
    _ ≤ base ^ d := hmd
    _ = zeroPinnedWeightSumConst d (zeroEta d s) := by
          simp [base, zeroPinnedWeightSumConst, β]

lemma sum_intermediateEnvelope_fixedAlpha_le
    {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr1 : 1 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s) :
    (∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
      ∑ σ : Fin (alphaM α) → Option (Fin J),
        ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
          ∑ _τ : ThetaBranch α,
            intermediateEnvelope α f J s η.1 σ ε) ≤
      (2 : ℝ) ^ (2 * d) * zeroPinnedWeightSumConst d (zeroEta d s) := by
  classical
  let q := alphaQ α
  let m := alphaM α
  let B := (2 : ℝ) ^ (d - q)
  let Q := zeroPinnedWeightSumConst d (zeroEta d s)
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact zeroPinnedWeightSumConst_nonneg (zeroEta_pos (by omega) hs)
  have hmle : m ≤ d := by
    have hq : q ≤ d := by
      have := alphaQ_le_multiOrder α
      omega
    have hsum : m + q = d := alphaM_add_alphaQ_eq α
    omega
  have hB0 : 0 ≤ B := by positivity
  have hh0 : 0 ≤ intermediateH J := (intermediateH_pos J).le
  have hh1 : intermediateH J ≤ 1 := intermediateH_le_one J
  have hqle : q ≤ d := by
    have := alphaQ_le_multiOrder α
    omega
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact one_le_pow₀ (by norm_num)
  have hbase : (∑ σ : Fin m → Option (Fin J),
      ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
        intermediateEnvelopeFactor s α σ) =
      ∑ σ : Fin m → Option (Fin J),
        (2 : ℝ) ^ (inactiveList σ).length * intermediateEnvelopeFactor s α σ := by
    refine Finset.sum_congr rfl ?_
    intro σ _
    exact sum_over_bool_subtype_const σ (intermediateEnvelopeFactor s α σ)
  have hσbound :
      (∑ σ : Fin m → Option (Fin J),
        ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
          intermediateEnvelopeFactor s α σ) ≤ Q := by
    rw [hbase]
    simpa [Q, intermediateEnvelopeFactor] using
      (sum_inactive_eta_weightProduct_le (J := J) (s := s) (d := d) (m := m)
        hd hs hmle)
  have hinner : ∀ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
      (∑ σ : Fin m → Option (Fin J),
        ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
          ∑ _τ : ThetaBranch α,
            intermediateEnvelope α f J s η.1 σ ε) ≤
        (2 : ℝ) ^ q * B * Q := by
    intro η
    calc
      (∑ σ : Fin m → Option (Fin J),
        ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
          ∑ _τ : ThetaBranch α,
            intermediateEnvelope α f J s η.1 σ ε)
          = (2 : ℝ) ^ q *
              ∑ σ : Fin m → Option (Fin J),
                ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                  intermediateEnvelope α f J s η.1 σ ε := by
            have hsumτ : ∀ σ : Fin m → Option (Fin J),
                (∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                  ∑ _τ : ThetaBranch α,
                    intermediateEnvelope α f J s η.1 σ ε) =
                (2 : ℝ) ^ q *
                  ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                    intermediateEnvelope α f J s η.1 σ ε := by
              intro σ
              calc
                (∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                  ∑ _τ : ThetaBranch α,
                    intermediateEnvelope α f J s η.1 σ ε)
                    = ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                        (2 : ℝ) ^ q *
                          intermediateEnvelope α f J s η.1 σ ε := by
                      refine Finset.sum_congr rfl ?_
                      intro ε _
                      rw [Finset.sum_const]
                      simp [Finset.card_univ, card_thetaBranch, nsmul_eq_mul, q]
                _ = (2 : ℝ) ^ q *
                      ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                        intermediateEnvelope α f J s η.1 σ ε := by
                      exact (Finset.mul_sum Finset.univ
                        (fun ε : ({i : Fin m // i ∈ inactiveList σ} → Bool) =>
                          intermediateEnvelope α f J s η.1 σ ε)
                        ((2 : ℝ) ^ q)).symm
            calc
              (∑ σ : Fin m → Option (Fin J),
                ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                  ∑ _τ : ThetaBranch α,
                    intermediateEnvelope α f J s η.1 σ ε)
                  = ∑ σ : Fin m → Option (Fin J),
                      (2 : ℝ) ^ q *
                        ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                          intermediateEnvelope α f J s η.1 σ ε := by
                    refine Finset.sum_congr rfl ?_
                    intro σ _
                    exact hsumτ σ
              _ = (2 : ℝ) ^ q *
                    ∑ σ : Fin m → Option (Fin J),
                      ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                        intermediateEnvelope α f J s η.1 σ ε := by
                    rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ q * (B *
            ∑ σ : Fin m → Option (Fin J),
              ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                intermediateEnvelopeFactor s α σ) := by
            apply mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              (∑ σ : Fin m → Option (Fin J),
                ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                  intermediateEnvelope α f J s η.1 σ ε)
                  ≤ ∑ σ : Fin m → Option (Fin J),
                      ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                        B * intermediateEnvelopeFactor s α σ := by
                    refine Finset.sum_le_sum ?_
                    intro σ _
                    refine Finset.sum_le_sum ?_
                    intro ε _
                    have hwt := intermediateEnvelope_le_weighted
                      hf hd hs α hr1 hrd hrs η.1 η.2 σ ε
                    have hpowle : (intermediateH J) ^ (1 + (q : ℝ) / 2) ≤ 1 := by
                      apply Real.rpow_le_one hh0 hh1
                      have hq0 : (0 : ℝ) ≤ q := by positivity
                      linarith
                    calc
                      intermediateEnvelope α f J s η.1 σ ε
                          ≤ B * (intermediateH J) ^ (1 + (q : ℝ) / 2) *
                              intermediateEnvelopeFactor s α σ := by
                            simpa [B, q] using hwt
                      _ ≤ B * 1 * intermediateEnvelopeFactor s α σ := by
                            exact mul_le_mul_of_nonneg_right
                              (mul_le_mul_of_nonneg_left hpowle hB0)
                              (intermediateEnvelopeFactor_nonneg s α σ)
                      _ = B * intermediateEnvelopeFactor s α σ := by ring
              _ = B *
                    ∑ σ : Fin m → Option (Fin J),
                      ∑ ε : ({i : Fin m // i ∈ inactiveList σ} → Bool),
                        intermediateEnvelopeFactor s α σ := by
                    simp_rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ q * (B * Q) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hσbound hB0) (by positivity)
      _ = (2 : ℝ) ^ q * B * Q := by ring
  have heta_le : (Fintype.card {η : Fin (alphaQ α) → Bool // alphaEtaValid α η} : ℝ) ≤
      (2 : ℝ) ^ q := by
    have hcard := card_intermediateEtaIndex_le (d := d) α
    exact_mod_cast hcard
  calc
    (∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
      ∑ σ : Fin (alphaM α) → Option (Fin J),
        ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
          ∑ _τ : ThetaBranch α,
            intermediateEnvelope α f J s η.1 σ ε)
        ≤ ∑ _η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
            ((2 : ℝ) ^ q * B * Q) :=
          Finset.sum_le_sum (fun η _ => hinner η)
    _ = ((Fintype.card {η : Fin (alphaQ α) → Bool // alphaEtaValid α η} : ℕ) : ℝ) *
          ((2 : ℝ) ^ q * B * Q) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ q * B * Q) := by
          exact mul_le_mul_of_nonneg_right heta_le (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * d) * Q := by
          calc
            (2 : ℝ) ^ q * ((2 : ℝ) ^ q * B * Q)
                = ((2 : ℝ) ^ q * (2 : ℝ) ^ q) * (2 : ℝ) ^ (d - q) * Q := by
                    dsimp [B]
                    ring
            _ = (2 : ℝ) ^ ((q + q) + (d - q)) * Q := by
                  rw [← pow_add, ← pow_add]
            _ = (2 : ℝ) ^ (d + q) * Q := by
                  have hqd : q + (d - q) = d := Nat.add_sub_of_le hqle
                  have hexp : q + q + (d - q) = d + q := by
                    calc
                      q + q + (d - q) = q + (q + (d - q)) := by
                        rw [Nat.add_assoc]
                      _ = q + d := by rw [hqd]
                      _ = d + q := Nat.add_comm _ _
                  rw [hexp]
            _ ≤ (2 : ℝ) ^ (2 * d) * Q := by
                  apply mul_le_mul_of_nonneg_right _ hQ0
                  exact pow_le_pow_right₀ (by norm_num) (by omega)

noncomputable def intermediateEnvelopeSumBound (d : ℕ) (s : ℝ) : ℝ :=
  ((holderOrder s + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) *
    zeroPinnedWeightSumConst d (zeroEta d s)

lemma intermediateEnvelopeSumBound_nonneg {d : ℕ} {s : ℝ}
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 ≤ intermediateEnvelopeSumBound d s := by
  unfold intermediateEnvelopeSumBound
  have h1 : 0 ≤ ((holderOrder s + 1 : ℕ) : ℝ) ^ d := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (2 * d) := by positivity
  have h3 : 0 ≤ zeroPinnedWeightSumConst d (zeroEta d s) :=
    zeroPinnedWeightSumConst_nonneg (d := d) (zeroEta_pos (by omega) hs)
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma sum_intermediateEnvelope_le_bound
    {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ α ∈ intermediateAlphaFinset d (holderOrder s),
      ∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
        ∑ σ : Fin (alphaM α) → Option (Fin J),
          ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
            ∑ _τ : ThetaBranch α,
              intermediateEnvelope α f J s η.1 σ ε) ≤
      intermediateEnvelopeSumBound d s := by
  classical
  let C := (2 : ℝ) ^ (2 * d) * zeroPinnedWeightSumConst d (zeroEta d s)
  have hC0 : 0 ≤ C := by
    exact mul_nonneg (by positivity)
      (zeroPinnedWeightSumConst_nonneg (d := d) (zeroEta_pos (by omega) hs))
  have hterm : ∀ α ∈ intermediateAlphaFinset d (holderOrder s),
      (∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
        ∑ σ : Fin (alphaM α) → Option (Fin J),
          ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
            ∑ _τ : ThetaBranch α,
              intermediateEnvelope α f J s η.1 σ ε) ≤ C := by
    intro α hα
    have hmem := Finset.mem_filter.mp hα
    have hr := hmem.2
    exact sum_intermediateEnvelope_fixedAlpha_le hf hd hs α hr.1 hr.2.1 hr.2.2
  calc
    (∑ α ∈ intermediateAlphaFinset d (holderOrder s),
      ∑ η : {η : Fin (alphaQ α) → Bool // alphaEtaValid α η},
        ∑ σ : Fin (alphaM α) → Option (Fin J),
          ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
            ∑ _τ : ThetaBranch α,
              intermediateEnvelope α f J s η.1 σ ε)
        ≤ ∑ _α ∈ intermediateAlphaFinset d (holderOrder s), C :=
          Finset.sum_le_sum hterm
    _ = (((intermediateAlphaFinset d (holderOrder s)).card : ℕ) : ℝ) * C := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((holderOrder s + 1) ^ d : ℕ) : ℝ) * C := by
          have hcardR :
              (((intermediateAlphaFinset d (holderOrder s)).card : ℕ) : ℝ) ≤
                (((holderOrder s + 1) ^ d : ℕ) : ℝ) := by
            exact_mod_cast card_intermediateAlphaFinset_le d (holderOrder s)
          exact mul_le_mul_of_nonneg_right hcardR hC0
    _ = intermediateEnvelopeSumBound d s := by
          simp [C, intermediateEnvelopeSumBound, Nat.cast_pow, mul_assoc]

end LipschitzNN
