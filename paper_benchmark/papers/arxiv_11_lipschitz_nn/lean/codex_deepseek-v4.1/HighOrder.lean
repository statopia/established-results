import AtBridge
import PadBalance
import XAlpha
import NetTools

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

noncomputable def highHat (t : ℝ) : ℝ := max (1 - |t|) 0
noncomputable def highV0 (t : ℝ) : ℝ := max t 0 - max (t - 1) 0
noncomputable def highV1 (t : ℝ) : ℝ := max (-t) 0 - max (-t - 1) 0

lemma highHat_eq_tent (t : ℝ) : highHat t = tent t := rfl

lemma highV0_nonneg (t : ℝ) : 0 ≤ highV0 t := by
  unfold highV0
  have h1 : 0 ≤ max t 0 := le_max_right _ _
  have h2 : max (t - 1) 0 ≤ max t 0 := by
    apply max_le
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_max_right _ _
  linarith

lemma highV1_nonneg (t : ℝ) : 0 ≤ highV1 t := by
  unfold highV1
  have h1 : 0 ≤ max (-t) 0 := le_max_right _ _
  have h2 : max (-t - 1) 0 ≤ max (-t) 0 := by
    apply max_le
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_max_right _ _
  linarith

lemma highV0_le_one (t : ℝ) : highV0 t ≤ 1 := by
  unfold highV0
  by_cases h0 : 0 ≤ t
  · by_cases h1 : t ≤ 1
    · rw [max_eq_left h0, max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left h0, max_eq_left (by linarith)]
      ring_nf; norm_num
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num

lemma highV1_le_one (t : ℝ) : highV1 t ≤ 1 := by
  have h := highV0_le_one (-t)
  simpa [highV1, highV0, sub_eq_add_neg] using h

lemma highV0_or_V1_zero (t : ℝ) : highV0 t = 0 ∧ highV1 t = 0 ∨
    (highV0 t ≠ 0 ∧ highV1 t = 0) ∨ (highV0 t = 0 ∧ highV1 t ≠ 0) := by
  by_cases hpos : 0 < t
  · right; left
    constructor
    · unfold highV0
      rw [max_eq_left (le_of_lt hpos)]
      by_cases h1 : 0 ≤ t - 1
      · rw [max_eq_left h1]
        norm_num
      · rw [max_eq_right (by linarith)]
        simpa using (ne_of_gt hpos)
    · unfold highV1
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      norm_num
  · have hle : t ≤ 0 := le_of_not_gt hpos
    rcases lt_or_eq_of_le hle with htneg | rfl
    · right; right
      constructor
      · unfold highV0
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        norm_num
      · unfold highV1
        rw [max_eq_left (by linarith)]
        by_cases h1 : 0 ≤ -t - 1
        · rw [max_eq_left h1]
          norm_num
        · rw [max_eq_right (by linarith)]
          exact ne_of_gt (by linarith)
    · left
      simp [highV0, highV1]

lemma highV0_mul_V1 (t : ℝ) : highV0 t * highV1 t = 0 := by
  rcases highV0_or_V1_zero t with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

lemma high_hat_mul_pow_eq (t : ℝ) (n : ℕ) (hn : 0 < n) :
    highHat t * t ^ n = highHat t * ((highV0 t) ^ n + (-1 : ℝ) ^ n * (highV1 t) ^ n) := by
  by_cases hht : highHat t = 0
  · simp [hht]
  · unfold highHat at hht
    have hlt : 1 - |t| > 0 := by
      by_contra hle
      have hnonpos : 1 - |t| ≤ 0 := le_of_not_gt hle
      have hm : max (1 - |t|) 0 = 0 := max_eq_right hnonpos
      exact hht hm
    have habs : |t| < 1 := by linarith
    have hneg : -1 < t := by
      have := (abs_lt.mp habs).1
      linarith
    have h1t : t < 1 := (abs_lt.mp habs).2
    by_cases ht0 : 0 ≤ t
    · have hv0 : highV0 t = t := by
        unfold highV0
        rw [max_eq_left ht0, max_eq_right (by linarith)]
        ring
      have hv1 : highV1 t = 0 := by
        unfold highV1
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        norm_num
      rw [hv0, hv1, zero_pow (ne_of_gt hn)]
      simp
    · have htneg : t < 0 := lt_of_not_ge ht0
      have hv0 : highV0 t = 0 := by
        unfold highV0
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        norm_num
      have hv1 : highV1 t = -t := by
        unfold highV1
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      rw [hv0, hv1, zero_pow (ne_of_gt hn)]
      have hpow : (-1 : ℝ) ^ n * (-t) ^ n = t ^ n := by
        rw [show (-t) ^ n = (-1 : ℝ) ^ n * t ^ n by
          rw [← neg_one_mul, mul_pow]]
        rw [← mul_assoc, ← pow_add]
        have heven : (-1 : ℝ) ^ (n + n) = 1 := by
          rw [show n + n = 2 * n by omega, pow_mul]
          norm_num
        rw [heven, one_mul]
      simp [hpow]

lemma high_sum_active_card_le (α : MultiIndex d) :
    Fintype.card {i : Fin d // 0 < α i} ≤ d := by
  simpa using Fintype.card_subtype_le (fun i : Fin d => 0 < α i)

noncomputable def highActiveCard {d : ℕ} (α : MultiIndex d) : ℕ :=
  Fintype.card {i : Fin d // 0 < α i}

noncomputable def highBranchCount {d : ℕ} (α : MultiIndex d) : ℕ :=
  2 ^ highActiveCard α

lemma highBranchCount_pos {d : ℕ} (α : MultiIndex d) : 0 < highBranchCount α := by
  unfold highBranchCount
  positivity

lemma card_active_to_bool {d : ℕ} (α : MultiIndex d) :
    Fintype.card ({i : Fin d // 0 < α i} → Bool) = highBranchCount α := by
  simp [highBranchCount, highActiveCard]

noncomputable def highBranchEquiv {d : ℕ} (α : MultiIndex d) :
    ({i : Fin d // 0 < α i} → Bool) ≃ Fin (highBranchCount α) := by
  classical
  let e := Fintype.equivFin ({i : Fin d // 0 < α i} → Bool)
  let ec : Fin (Fintype.card ({i : Fin d // 0 < α i} → Bool)) ≃
      Fin (highBranchCount α) := Equiv.cast (congrArg Fin (card_active_to_bool α))
  exact e.trans ec

noncomputable def highDecode {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α)) :
    {i : Fin d // 0 < α i} → Bool :=
  (highBranchEquiv α).symm g

noncomputable def highParity {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α)) :
    Fin d → Bool := by
  classical
  exact fun i => if h : 0 < α i then highDecode α g ⟨i, h⟩ else false

lemma highParity_inactive {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α))
    {i : Fin d} (h : ¬ 0 < α i) : highParity α g i = false := by
  simp [highParity, h]

noncomputable def highSign {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α)) : ℝ :=
  ∏ i : Fin d, if highParity α g i then (-1 : ℝ) ^ (α i) else 1

lemma highSign_abs {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α)) :
    |highSign α g| = 1 := by
  classical
  unfold highSign
  rw [Finset.abs_prod]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      |(if highParity α g i then (-1 : ℝ) ^ (α i) else 1)| = 1 := by
    intro i _
    split_ifs <;> simp
  rw [Finset.prod_eq_one h]

lemma highSign_sq {d : ℕ} (α : MultiIndex d) (g : Fin (highBranchCount α)) :
    highSign α g ^ 2 = 1 := by
  have habs := highSign_abs α g
  have h := sq_abs (highSign α g)
  rw [habs] at h
  simpa using h.symm

lemma repeatIndex_active {d : ℕ} (α : MultiIndex d) (t : Fin (multiOrder α)) :
    0 < α (repeatIndex α t) := by
  classical
  let p := (finSigmaFinEquiv (m := d) (n := α)).symm t
  change 0 < α p.1
  exact lt_of_le_of_lt (Nat.zero_le _) p.2.isLt

end LipschitzNN

namespace LipschitzNN

noncomputable def highL1 (d K : ℕ) (τ : GridNode d K) : Layer (d * 4) d where
  W := Matrix.of fun r j =>
    let p := finProdFinEquiv.symm r
    let i : Fin d := p.1
    let k : Fin 4 := p.2
    if j = i then
      match k.val with
      | 0 => (K : ℝ)
      | 1 => -(K : ℝ)
      | 2 => (K : ℝ)
      | _ => -(K : ℝ)
    else 0
  b := fun r =>
    let p := finProdFinEquiv.symm r
    let i : Fin d := p.1
    let k : Fin 4 := p.2
    match k.val with
    | 0 => -(τ i : ℝ)
    | 1 => (τ i : ℝ)
    | 2 => -(τ i : ℝ) - 1
    | _ => (τ i : ℝ) - 1

lemma highL1_apply_coord (d K : ℕ) (τ : GridNode d K) (x : Fin d → ℝ)
    (i : Fin d) (k : Fin 4) :
    (highL1 d K τ).apply x (finProdFinEquiv (i, k)) =
      match k.val with
      | 0 => (K : ℝ) * x i - (τ i : ℝ)
      | 1 => -((K : ℝ) * x i) + (τ i : ℝ)
      | 2 => (K : ℝ) * x i - (τ i : ℝ) - 1
      | _ => -((K : ℝ) * x i) + (τ i : ℝ) - 1 := by
  classical
  rw [Layer.apply]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · have hp : finProdFinEquiv.symm (finProdFinEquiv (i, k)) = (i, k) := by simp
    simp only [highL1, Matrix.of_apply, hp]
    fin_cases k <;> simp <;> ring
  · intro j _ hj
    have hp : finProdFinEquiv.symm (finProdFinEquiv (i, k)) = (i, k) := by simp
    have hW : (highL1 d K τ).W (finProdFinEquiv (i, k)) j =
        (if j = i then
          match k.val with
          | 0 => (K : ℝ)
          | 1 => -(K : ℝ)
          | 2 => (K : ℝ)
          | _ => -(K : ℝ) else 0) := by
      simp only [highL1, Matrix.of_apply, finProdFinEquiv_symm_pair]
    rw [hW]
    simp [hj]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

noncomputable def highL2 (d : ℕ) : Layer (d * 3) (d * 4) where
  W := Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    let i : Fin d := pr.1
    let k : Fin 3 := pr.2
    let j : Fin d := pc.1
    let l : Fin 4 := pc.2
    if j = i then
      match k.val, l.val with
      | 0, 0 => -1
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 2 => -1
      | 2, 1 => 1
      | 2, 3 => -1
      | _, _ => 0
    else 0
  b := fun r =>
    let k : Fin 3 := (finProdFinEquiv.symm r).2
    if k.val = 0 then 1 else 0

lemma highL2_apply_coord (d : ℕ) (y : Fin (d * 4) → ℝ) (i : Fin d) (k : Fin 3) :
    (highL2 d).apply y (finProdFinEquiv (i, k)) =
      match k.val with
      | 0 => 1 - y (finProdFinEquiv (i, 0)) - y (finProdFinEquiv (i, 1))
      | 1 => y (finProdFinEquiv (i, 0)) - y (finProdFinEquiv (i, 2))
      | _ => y (finProdFinEquiv (i, 1)) - y (finProdFinEquiv (i, 3)) := by
  classical
  rw [Layer.apply]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun c : Fin (d * 4) => (highL2 d).W (finProdFinEquiv (i, k)) c * y c)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [highL2, Matrix.of_apply, finProdFinEquiv_symm_pair]
    fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring
  · intro j _ hj
    simp only [highL2, Matrix.of_apply, finProdFinEquiv_symm_pair]
    simp [hj]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

end LipschitzNN

namespace LipschitzNN

lemma highHat_nonneg (t : ℝ) : 0 ≤ highHat t := by
  simp [highHat]

lemma highHat_le_one (t : ℝ) : highHat t ≤ 1 := by
  unfold highHat
  exact max_le (by linarith [abs_nonneg t]) (by norm_num)

lemma relu_highHat_formula (t : ℝ) :
    max (1 - max t 0 - max (-t) 0) 0 = highHat t := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0)]
    unfold highHat
    rw [abs_of_nonneg ht]
    congr 1
    ring
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith : 0 ≤ -t)]
    unfold highHat
    rw [abs_of_neg hlt]
    congr 1
    ring

lemma highV0_relu_formula (t : ℝ) :
    max (max t 0 - max (t - 1) 0) 0 = highV0 t := by
  unfold highV0
  have hle : max (t - 1) 0 ≤ max t 0 := by
    apply max_le
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_max_right _ _
  rw [max_eq_left (sub_nonneg.mpr hle)]

lemma highV1_relu_formula (t : ℝ) :
    max (max (-t) 0 - max (-t - 1) 0) 0 = highV1 t := by
  unfold highV1
  have hle : max (-t - 1) 0 ≤ max (-t) 0 := by
    apply max_le
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_max_right _ _
  rw [max_eq_left (sub_nonneg.mpr hle)]

lemma highV0_eq_max_sub (t : ℝ) :
    highV0 t = max t 0 - max (t - 1) 0 := rfl

lemma highV1_eq_max_sub (t : ℝ) :
    highV1 t = max (-t) 0 - max (-t - 1) 0 := rfl

noncomputable def highFeat (d K : ℕ) (τ : GridNode d K) : ActNet d (d * 3) :=
  ActNet.comp (ActNet.start (highL1 d K τ)) (ActNet.start (highL2 d))

lemma highFeat_eval_coord (d K : ℕ) (τ : GridNode d K) (x : Fin d → ℝ)
    (i : Fin d) (k : Fin 3) :
    ActNet.evalVec (highFeat d K τ) x (finProdFinEquiv (i, k)) =
      match k.val with
      | 0 => highHat ((K : ℝ) * x i - (τ i : ℝ))
      | 1 => highV0 ((K : ℝ) * x i - (τ i : ℝ))
      | _ => highV1 ((K : ℝ) * x i - (τ i : ℝ)) := by
  classical
  let t : ℝ := (K : ℝ) * x i - (τ i : ℝ)
  have hL1 : ActNet.evalVec (ActNet.start (highL1 d K τ)) x =
      reluVec ((highL1 d K τ).apply x) := rfl
  simp only [highFeat, ActNet.evalVec_comp, hL1, ActNet.evalVec_relu]
  have hL1coord : ∀ m : Fin 4,
      reluVec ((highL1 d K τ).apply x) (finProdFinEquiv (i, m)) =
        match m.val with
        | 0 => max t 0
        | 1 => max (-t) 0
        | 2 => max (t - 1) 0
        | _ => max (-t - 1) 0 := by
    intro m
    rw [reluVec, highL1_apply_coord]
    fin_cases m <;> simp [t] <;> ring
  have h2 := highL2_apply_coord d (reluVec ((highL1 d K τ).apply x)) i k
  have hstart : ActNet.evalVec (ActNet.start (highL2 d))
      (reluVec ((highL1 d K τ).apply x)) (finProdFinEquiv (i, k)) =
      reluVec ((highL2 d).apply (reluVec ((highL1 d K τ).apply x)))
        (finProdFinEquiv (i, k)) := rfl
  rw [hstart, reluVec, h2]
  fin_cases k
  · simp only [Fin.val_zero]
    rw [hL1coord 0, hL1coord 1]
    change max (1 - max t 0 - max (-t) 0) 0 = highHat t
    exact relu_highHat_formula t
  · simp only [Fin.val_one]
    rw [hL1coord 0, hL1coord 2]
    change max (max t 0 - max (t - 1) 0) 0 = highV0 t
    exact highV0_relu_formula t
  · simp only [Fin.val_two]
    rw [hL1coord 1, hL1coord 3]
    change max (max (-t) 0 - max (-t - 1) 0) 0 = highV1 t
    exact highV1_relu_formula t

lemma highFeat_range (d K : ℕ) (τ : GridNode d K) (x : Fin d → ℝ)
    (i : Fin d) (k : Fin 3) :
    0 ≤ ActNet.evalVec (highFeat d K τ) x (finProdFinEquiv (i, k)) ∧
      ActNet.evalVec (highFeat d K τ) x (finProdFinEquiv (i, k)) ≤ 1 := by
  rw [highFeat_eval_coord]
  fin_cases k
  · simp only [Fin.val_zero]
    exact ⟨highHat_nonneg _, highHat_le_one _⟩
  · simp only [Fin.val_one]
    exact ⟨highV0_nonneg _, highV0_le_one _⟩
  · simp only [Fin.val_two]
    exact ⟨highV1_nonneg _, highV1_le_one _⟩

end LipschitzNN

namespace LipschitzNN

noncomputable def highFactorFeature (d u : ℕ) (α : MultiIndex d)
    (g : Fin (highBranchCount α)) (p : Fin (2 ^ Nat.clog 2 (d + u))) :
    Option (Fin (d * 3)) := by
  classical
  exact
    if hp : p.val < d then
      some (finProdFinEquiv ((⟨p.val, hp⟩ : Fin d), (0 : Fin 3)))
    else if h : p.val - d < multiOrder α then
      let i : Fin d := repeatIndex α ⟨p.val - d, h⟩
      let bit : Bool := highParity α g i
      some (finProdFinEquiv (i, (if bit then (2 : Fin 3) else (1 : Fin 3))))
    else none

lemma highFactorFeature_lt_d {d u : ℕ} (α : MultiIndex d)
    (g : Fin (highBranchCount α)) (p : Fin (2 ^ Nat.clog 2 (d + u)))
    (hp : p.val < d) :
    highFactorFeature d u α g p =
      some (finProdFinEquiv ((⟨p.val, hp⟩ : Fin d), (0 : Fin 3))) := by
  classical
  simp [highFactorFeature, hp]

noncomputable def highBranchLayer (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) :
    Layer (highBranchCount α * 2 ^ Nat.clog 2 (d + u)) (d * 3) where
  W := Matrix.of fun r c =>
    let p := finProdFinEquiv.symm r
    let g : Fin (highBranchCount α) := p.1
    let q : Fin (2 ^ Nat.clog 2 (d + u)) := p.2
    match highFactorFeature d u α g q with
    | some f => if c = f then 1 else 0
    | none => 0
  b := fun r =>
    let p := finProdFinEquiv.symm r
    let g : Fin (highBranchCount α) := p.1
    let q : Fin (2 ^ Nat.clog 2 (d + u)) := p.2
    match highFactorFeature d u α g q with
    | some _ => 0
    | none => 1

lemma highBranchLayer_apply (d u K : ℕ) (α : MultiIndex d) (τ : GridNode d K)
    (y : Fin (d * 3) → ℝ) (g : Fin (highBranchCount α))
    (q : Fin (2 ^ Nat.clog 2 (d + u))) :
    (highBranchLayer d u K α τ).apply y (finProdFinEquiv (g, q)) =
      match highFactorFeature d u α g q with
      | some f => y f
      | none => 1 := by
  classical
  have hW : ∀ c : Fin (d * 3),
      (highBranchLayer d u K α τ).W (finProdFinEquiv (g, q)) c =
        match highFactorFeature d u α g q with
        | some f => if c = f then 1 else 0
        | none => 0 := by
    intro c
    unfold highBranchLayer
    dsimp only [Matrix.of_apply]
    rw [finProdFinEquiv_symm_pair]
  have hb : (highBranchLayer d u K α τ).b (finProdFinEquiv (g, q)) =
      match highFactorFeature d u α g q with
      | some _ => 0
      | none => 1 := by
    unfold highBranchLayer
    dsimp only
    rw [finProdFinEquiv_symm_pair]
  rw [Layer.apply]
  change (∑ c, (highBranchLayer d u K α τ).W (finProdFinEquiv (g, q)) c * y c) +
      (highBranchLayer d u K α τ).b (finProdFinEquiv (g, q)) = _
  rw [hb]
  simp_rw [hW]
  cases hf : highFactorFeature d u α g q with
  | none => simp
  | some f =>
      simp only [Pi.zero_apply, add_zero]
      rw [Finset.sum_eq_single f]
      · simp
      · intro c _ hc
        simp [hc]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ f))

lemma highBranchLayer_range (d u K : ℕ) (α : MultiIndex d) (τ : GridNode d K)
    (y : Fin (d * 3) → ℝ) (hy : ∀ c, 0 ≤ y c ∧ y c ≤ 1)
    (g : Fin (highBranchCount α)) (q : Fin (2 ^ Nat.clog 2 (d + u))) :
    0 ≤ (highBranchLayer d u K α τ).apply y (finProdFinEquiv (g, q)) ∧
      (highBranchLayer d u K α τ).apply y (finProdFinEquiv (g, q)) ≤ 1 := by
  rw [highBranchLayer_apply]
  cases highFactorFeature d u α g q with
  | none => constructor <;> norm_num
  | some f => exact hy f

end LipschitzNN

namespace LipschitzNN

noncomputable def highPadBits (n : ℕ) : ℕ := Nat.clog 2 n

noncomputable def highPadPower (n : ℕ) : ℕ := 2 ^ highPadBits n

noncomputable def highPadLog (n : ℕ) : ℕ :=
  Nat.clog 2 (6 * (highPadPower n - 1))

noncomputable def highLocalAct (d u K : ℕ) (α : MultiIndex d) (τ : GridNode d K) (M : ℕ) :
    ActNet d (highBranchCount α) :=
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  ActNet.comp
    (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ))
    (ActNet.append (ActNet.par (highBranchCount α) (prodCore B m))
      (projScalarLayer (highBranchCount α)))

noncomputable def highReadoutLayer (d K : ℕ) (α : MultiIndex d) : Layer 1 (highBranchCount α) where
  W := Matrix.of fun _ g =>
    highSign α g * ((K : ℝ)⁻¹) ^ multiOrder α
  b := 0

noncomputable def highLocalBaseNet (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) : Net d 1 :=
  ActNet.finish (highLocalAct d u K α τ M) (highReadoutLayer d K α)

end LipschitzNN

namespace LipschitzNN

noncomputable def highBranchInput (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) :
    Fin (highPadPower (d + u)) → ℝ :=
  fun q =>
    match highFactorFeature d u α g q with
    | some f => ActNet.evalVec (highFeat d K τ) x f
    | none => 1

lemma highBranchInput_eq_blockPart (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) :
    highBranchInput d u K α τ x g =
      blockPart g ((highBranchLayer d u K α τ).apply
        (ActNet.evalVec (highFeat d K τ) x)) := by
  funext q
  unfold highBranchInput blockPart
  exact (highBranchLayer_apply d u K α τ (ActNet.evalVec (highFeat d K τ) x) g q).symm

lemma highLocalAct_eval_branch (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) :
    let m := highPadBits (d + u)
    let B := M + highPadLog (d + u)
    ActNet.evalVec (highLocalAct d u K α τ M) x g =
      ActNet.evalVec (prodCore B m) (highBranchInput d u K α τ x g) 0 := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let nb := highBranchCount α
  let y := ActNet.evalVec (highFeat d K τ) x
  let z := (highBranchLayer d u K α τ).apply y
  have hprep : ActNet.evalVec
      (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ)) x = reluVec z := by
    simp only [z, y, ActNet.evalVec_append]
  have hz_nonneg : ∀ q, 0 ≤ z q := by
    intro q
    unfold z
    set p := finProdFinEquiv.symm q with hp
    rcases p with ⟨g0, q0⟩
    have hq : q = finProdFinEquiv (g0, q0) := by
      have h := congrArg finProdFinEquiv hp
      rw [finProdFinEquiv_symm_eta] at h
      exact h.symm
    rw [hq, highBranchLayer_apply]
    cases highFactorFeature d u α g0 q0 with
    | none => norm_num
    | some f =>
        have hfr := (highFeat_range d K τ x (finProdFinEquiv.symm f).1
          (finProdFinEquiv.symm f).2).1
        simpa only [Prod.mk.eta, finProdFinEquiv_symm_eta] using hfr
  have hrelu : reluVec z = z := by
    funext q
    simp [reluVec, max_eq_left (hz_nonneg q)]
  have hpar : ActNet.evalVec
      (ActNet.par nb (prodCore B m)) (reluVec z) =
        blockJoin (fun g => ActNet.evalVec (prodCore B m)
          (blockPart g (reluVec z))) := by
    have hx : reluVec z = blockJoin (fun g => blockPart g (reluVec z)) :=
      (blockJoin_eta (reluVec z)).symm
    conv_lhs => rw [hx]
    exact ActNet.evalVec_par (prodCore B m) (fun g => blockPart g (reluVec z))
  have hrange : ∀ q,
      (highBranchInput d u K α τ x g) q ∈ Set.Icc (0 : ℝ) 1 := by
    intro q
    unfold highBranchInput
    cases highFactorFeature d u α g q with
    | none => constructor <;> norm_num
    | some f =>
        have hfr := highFeat_range d K τ x (finProdFinEquiv.symm f).1
          (finProdFinEquiv.symm f).2
        simpa only [Prod.mk.eta, finProdFinEquiv_symm_eta, Set.mem_Icc] using hfr
  have hnonneg : 0 ≤ ActNet.evalVec (prodCore B m)
      (highBranchInput d u K α τ x g) 0 := by
    have hB : 1 ≤ B := by
      dsimp [B]
      omega
    exact (prodCore_mem_unit hB m (highBranchInput d u K α τ x g) hrange).1
  unfold highLocalAct
  simp only [ActNet.evalVec_comp, hprep]
  rw [ActNet.evalVec_append]
  change reluVec ((projScalarLayer nb).apply
    (ActNet.evalVec (ActNet.par nb (prodCore B m)) (reluVec z))) g = _
  simp only [reluVec, projScalarLayer_apply]
  rw [hpar, blockJoin_apply]
  rw [hrelu, ← highBranchInput_eq_blockPart d u K α τ x g]
  change max (ActNet.evalVec (prodCore B m)
    (highBranchInput d u K α τ x g) 0) 0 = _
  exact max_eq_left hnonneg

end LipschitzNN

namespace LipschitzNN

noncomputable def highCoord (d K : ℕ) (τ : GridNode d K) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  (K : ℝ) * x i - (τ i : ℝ)

lemma prod_fin_range_eq {n : ℕ} (F : Fin n → ℝ) :
    (∏ i : Fin n, F i) =
      ∏ i ∈ Finset.range n, if hi : i < n then F ⟨i, hi⟩ else 1 := by
  have h := Fin.prod_univ_eq_prod_range
    (fun i => if hi : i < n then F ⟨i, hi⟩ else 1) n
  simpa using h

lemma highBranchInput_lt_d (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (p : Fin (highPadPower (d + u))) (hp : p.val < d) :
    highBranchInput d u K α τ x g p =
      highHat (highCoord d K τ x ⟨p.val, hp⟩) := by
  classical
  unfold highBranchInput
  have hf : highFactorFeature d u α g p =
      some (finProdFinEquiv ((⟨p.val, hp⟩ : Fin d), (0 : Fin 3))) :=
    highFactorFeature_lt_d α g p hp
  simp only [hf]
  rw [highFeat_eval_coord]
  rfl

lemma highBranchInput_mid (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (j : ℕ) (hj : j < multiOrder α)
    (hjP : d + j < highPadPower (d + u)) :
    highBranchInput d u K α τ x g ⟨d + j, hjP⟩ =
      let i := repeatIndex α ⟨j, hj⟩
      if highParity α g i then highV1 (highCoord d K τ x i)
      else highV0 (highCoord d K τ x i) := by
  classical
  unfold highBranchInput highFactorFeature
  have hnot : ¬ (d + j < d) := by omega
  have hsub : d + j - d = j := by omega
  simp only [hnot, dite_false, hsub, hj, dite_true]
  set i := repeatIndex α ⟨j, hj⟩ with hi
  set bit := highParity α g i with hbit
  have hfeat : finProdFinEquiv (i, (if bit then (2 : Fin 3) else (1 : Fin 3))) =
      finProdFinEquiv (i, (if bit = true then (2 : Fin 3) else 1)) := rfl
  rw [show (finProdFinEquiv (i, if bit then (2 : Fin 3) else (1 : Fin 3))) =
      finProdFinEquiv (i, (if bit then (2 : Fin 3) else (1 : Fin 3))) by rfl]
  rw [highFeat_eval_coord]
  cases bit <;> simp [highCoord]

lemma highBranchInput_tail (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (p : Fin (highPadPower (d + u))) (hp : d + multiOrder α ≤ p.val) :
    highBranchInput d u K α τ x g p = 1 := by
  classical
  unfold highBranchInput highFactorFeature
  have h1 : ¬ (p.val < d) := by omega
  have h2 : ¬ (p.val - d < multiOrder α) := by omega
  simp [h1, h2]

end LipschitzNN

namespace LipschitzNN

lemma prod_range_prefix_highBranch (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (hP : d ≤ highPadPower (d + u)) :
    (∏ p ∈ Finset.range d,
      if hp : p < highPadPower (d + u) then
        highBranchInput d u K α τ x g ⟨p, hp⟩ else 1) =
      ∏ i : Fin d, highHat (highCoord d K τ x i) := by
  classical
  rw [prod_fin_range_eq (fun i : Fin d => highHat (highCoord d K τ x i))]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp_d : p < d := Finset.mem_range.mp hp
  have hp_P : p < highPadPower (d + u) := lt_of_lt_of_le hp_d hP
  simp only [hp_P, dite_true]
  rw [highBranchInput_lt_d d u K α τ x g ⟨p, hp_P⟩ hp_d]
  simp only [hp_d, dite_true]

lemma prod_range_middle_highBranch (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (hP : d + multiOrder α ≤ highPadPower (d + u)) :
    (∏ p ∈ Finset.range (multiOrder α),
      if hp : d + p < highPadPower (d + u) then
        highBranchInput d u K α τ x g ⟨d + p, hp⟩ else 1) =
      ∏ i : Fin d,
        (if highParity α g i then highV1 (highCoord d K τ x i)
          else highV0 (highCoord d K τ x i)) ^ α i := by
  classical
  let F : Fin d → ℝ := fun i =>
    if highParity α g i then highV1 (highCoord d K τ x i)
      else highV0 (highCoord d K τ x i)
  have hrange : (∏ p ∈ Finset.range (multiOrder α),
      if hp : d + p < highPadPower (d + u) then
        highBranchInput d u K α τ x g ⟨d + p, hp⟩ else 1) =
      ∏ j : Fin (multiOrder α), F (repeatIndex α j) := by
    rw [prod_fin_range_eq (fun j : Fin (multiOrder α) => F (repeatIndex α j))]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp_r : p < multiOrder α := Finset.mem_range.mp hp
    have hp_P : d + p < highPadPower (d + u) := by omega
    simp only [hp_P, dite_true]
    rw [highBranchInput_mid d u K α τ x g p hp_r hp_P]
    simp only [hp_r, dite_true, F]
  rw [hrange]
  exact prod_repeatIndex α F

lemma prod_range_tail_highBranch (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (hP : d + multiOrder α ≤ highPadPower (d + u)) :
    (∏ p ∈ Finset.range (highPadPower (d + u) - d - multiOrder α),
      if hp : d + (multiOrder α + p) < highPadPower (d + u) then
        highBranchInput d u K α τ x g ⟨d + (multiOrder α + p), hp⟩ else 1) = 1 := by
  classical
  refine Finset.prod_eq_one ?_
  intro p hp
  have hp_range : p < highPadPower (d + u) - d - multiOrder α :=
    Finset.mem_range.mp hp
  have hp_P : d + (multiOrder α + p) < highPadPower (d + u) := by omega
  simp only [hp_P, dite_true]
  apply highBranchInput_tail
  show d + multiOrder α ≤ d + (multiOrder α + p)
  omega

lemma prod_highBranchInput_eq (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (g : Fin (highBranchCount α))
    (hru : multiOrder α ≤ u) :
    (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g q) =
      (∏ i : Fin d, highHat (highCoord d K τ x i)) *
        ∏ i : Fin d,
          (if highParity α g i then highV1 (highCoord d K τ x i)
            else highV0 (highCoord d K τ x i)) ^ α i := by
  classical
  let P := highPadPower (d + u)
  let r := multiOrder α
  let G : ℕ → ℝ := fun i =>
    if hi : i < highPadPower (d + u) then
      highBranchInput d u K α τ x g ⟨i, hi⟩ else 1
  have hP0 : d + u ≤ P := Nat.le_pow_clog (b := 2) (by norm_num) (d + u)
  have hdr : d + r ≤ P := by
    dsimp [P, r]
    exact le_trans (Nat.add_le_add_left hru d) hP0
  have hP_arith : P = d + (r + (P - d - r)) := by omega
  rw [prod_fin_range_eq (fun q : Fin P => highBranchInput d u K α τ x g q)]
  change (∏ i ∈ Finset.range P, G i) = _
  have hsplit : (∏ i ∈ Finset.range P, G i) =
      (∏ i ∈ Finset.range d, G i) *
        ((∏ i ∈ Finset.range r, G (d + i)) *
          (∏ i ∈ Finset.range (P - d - r), G (d + (r + i)))) := by
    have hdP : d ≤ P := by omega
    have hrdP : r ≤ P - d := by omega
    have h1 : (∏ i ∈ Finset.range P, G i) =
        (∏ i ∈ Finset.range d, G i) * ∏ i ∈ Finset.range (P - d), G (d + i) := by
      have h := Finset.prod_range_add G d (P - d)
      simpa [Nat.add_sub_cancel' hdP] using h
    have h2 : (∏ i ∈ Finset.range (P - d), G (d + i)) =
        (∏ i ∈ Finset.range r, G (d + i)) *
          ∏ i ∈ Finset.range (P - d - r), G (d + (r + i)) := by
      have h := Finset.prod_range_add (fun x => G (d + x)) r (P - d - r)
      simpa [Nat.add_sub_cancel' hrdP] using h
    rw [h1, h2]
  rw [hsplit]
  have hpref : (∏ p ∈ Finset.range d, G p) =
      ∏ i : Fin d, highHat (highCoord d K τ x i) := by
    have hdP : d ≤ highPadPower (d + u) := by
      have h := Nat.le_pow_clog (b := 2) (by norm_num) (d + u)
      omega
    simpa [G, P] using prod_range_prefix_highBranch d u K α τ x g hdP
  have hmid : (∏ p ∈ Finset.range r, G (d + p)) =
      ∏ i : Fin d,
        (if highParity α g i then highV1 (highCoord d K τ x i)
          else highV0 (highCoord d K τ x i)) ^ α i := by
    have hdr' : d + multiOrder α ≤ highPadPower (d + u) := by
      simpa [P, r] using hdr
    simpa [G, P, r] using prod_range_middle_highBranch d u K α τ x g hdr' 
  have htail : (∏ p ∈ Finset.range (P - d - r), G (d + (r + p))) = 1 := by
    have hdr' : d + multiOrder α ≤ highPadPower (d + u) := by
      simpa [P, r] using hdr
    simpa [G, P, r] using prod_range_tail_highBranch d u K α τ x g hdr' 
  rw [hpref, hmid, htail]
  ring

end LipschitzNN

namespace LipschitzNN

noncomputable def highEncode {d : ℕ} (α : MultiIndex d)
    (b : {i : Fin d // 0 < α i} → Bool) : Fin (highBranchCount α) :=
  highBranchEquiv α b

lemma highDecode_highEncode {d : ℕ} (α : MultiIndex d)
    (b : {i : Fin d // 0 < α i} → Bool) :
    highDecode α (highEncode α b) = b := by
  exact (highBranchEquiv α).symm_apply_apply b

lemma highParity_highEncode {d : ℕ} (α : MultiIndex d)
    (b : {i : Fin d // 0 < α i} → Bool) (i : Fin d) (hi : 0 < α i) :
    highParity α (highEncode α b) i = b ⟨i, hi⟩ := by
  simp [highParity, hi, highDecode_highEncode]

lemma highSign_highEncode {d : ℕ} (α : MultiIndex d)
    (b : {i : Fin d // 0 < α i} → Bool) :
    highSign α (highEncode α b) =
      ∏ i : {i : Fin d // 0 < α i},
        if b i then (-1 : ℝ) ^ α i.1 else 1 := by
  classical
  unfold highSign
  symm
  let f : Fin d → ℝ := fun i => if highParity α (highEncode α b) i then (-1 : ℝ) ^ α i else 1
  have hfilter : (∏ i : Fin d, f i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => 0 < α i), f i := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl ?_
    intro i _
    by_cases hi : 0 < α i
    · simp [f, hi]
    · have hp : highParity α (highEncode α b) i = false := highParity_inactive α _ hi
      simp [f, hi, hp]
  rw [hfilter]
  rw [Finset.prod_subtype (p := fun i : Fin d => 0 < α i)
    (s := Finset.univ.filter (fun i : Fin d => 0 < α i)) (fun x => by simp) f]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hi := i.2
  simp [f, highParity_highEncode α b i.1 hi]

end LipschitzNN

namespace LipschitzNN

lemma prod_highParity_pow_eq {d : ℕ} (α : MultiIndex d)
    (b : {i : Fin d // 0 < α i} → Bool) (W0 W1 : Fin d → ℝ) :
    (∏ i : Fin d,
      (if highParity α (highEncode α b) i then W1 i else W0 i) ^ α i) =
      ∏ a : {i : Fin d // 0 < α i},
        (if b a then W1 a.1 else W0 a.1) ^ α a.1 := by
  classical
  let f : Fin d → ℝ := fun i =>
    (if highParity α (highEncode α b) i then W1 i else W0 i) ^ α i
  have hfilter : (∏ i : Fin d, f i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => 0 < α i), f i := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl ?_
    intro i _
    by_cases hi : 0 < α i
    · simp [f, hi]
    · have hz : α i = 0 := Nat.eq_zero_of_not_pos hi
      have hp : highParity α (highEncode α b) i = false :=
        highParity_inactive α (highEncode α b) hi
      simp [f, hi, hp, hz]
  rw [hfilter]
  rw [Finset.prod_subtype (p := fun i : Fin d => 0 < α i)
    (s := Finset.univ.filter (fun i : Fin d => 0 < α i)) (fun x => by simp) f]
  refine Finset.prod_congr rfl ?_
  intro a _
  have hi : 0 < α a.1 := a.2
  simp [f, highParity_highEncode α b a.1 hi]

lemma sum_highSign_highParity_pow {d : ℕ} (α : MultiIndex d)
    (W0 W1 : Fin d → ℝ) :
    (∑ g : Fin (highBranchCount α), highSign α g *
      ∏ i : Fin d,
        (if highParity α g i then W1 i else W0 i) ^ α i) =
      ∏ i : Fin d,
        if 0 < α i then W0 i ^ α i + (-1 : ℝ) ^ α i * W1 i ^ α i else 1 := by
  classical
  let G : Fin (highBranchCount α) → ℝ := fun g =>
    highSign α g * ∏ i : Fin d,
      (if highParity α g i then W1 i else W0 i) ^ α i
  rw [← Equiv.sum_comp (highBranchEquiv α) G]
  let f : {i : Fin d // 0 < α i} → Bool → ℝ := fun a bit =>
    (if bit then (-1 : ℝ) ^ α a.1 else 1) *
      (if bit then W1 a.1 else W0 a.1) ^ α a.1
  have hterm : ∀ b : {i : Fin d // 0 < α i} → Bool,
      G (highBranchEquiv α b) = ∏ a : {i : Fin d // 0 < α i}, f a (b a) := by
    intro b
    change highSign α (highEncode α b) *
      (∏ i : Fin d,
        (if highParity α (highEncode α b) i then W1 i else W0 i) ^ α i) = _
    rw [highSign_highEncode α b]
    rw [prod_highParity_pow_eq α b W0 W1]
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  -- Now convert active-subtype product to Fin d product with if.
  let h : Fin d → ℝ := fun i =>
    if hi : 0 < α i then
      (∑ bit : Bool, f ⟨i, hi⟩ bit)
    else 1
  have ht : (∏ a : {i : Fin d // 0 < α i}, ∑ bit : Bool, f a bit) =
      ∏ i : Fin d, h i := by
    symm
    change (∏ i : Fin d, h i) = _
    have hfilter : (∏ i : Fin d, h i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => 0 < α i), h i := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : 0 < α i
      · simp [h, hi]
      · simp [h, hi]
    rw [hfilter]
    rw [Finset.prod_subtype (p := fun i : Fin d => 0 < α i)
      (s := Finset.univ.filter (fun i : Fin d => 0 < α i)) (fun x => by simp) h]
    refine Finset.prod_congr rfl ?_
    intro a _
    simp [h, a.2]
  rw [ht]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hi : 0 < α i
  · simp only [h, dite_true, hi]
    rw [Fintype.sum_bool]
    simp [f]
    ring
  · simp [h, hi]

end LipschitzNN

namespace LipschitzNN

lemma sum_highBranchInput_eq (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (hru : multiOrder α ≤ u) :
    (∑ g : Fin (highBranchCount α), highSign α g *
      ∏ q : Fin (highPadPower (d + u)),
        highBranchInput d u K α τ x g q) =
      ∏ i : Fin d,
        highHat (highCoord d K τ x i) * (highCoord d K τ x i) ^ α i := by
  classical
  have hprod : ∀ g : Fin (highBranchCount α),
      highSign α g * (∏ q : Fin (highPadPower (d + u)),
        highBranchInput d u K α τ x g q) =
      highSign α g * ((∏ i : Fin d, highHat (highCoord d K τ x i)) *
        ∏ i : Fin d,
          (if highParity α g i then highV1 (highCoord d K τ x i)
            else highV0 (highCoord d K τ x i)) ^ α i) := by
    intro g
    rw [prod_highBranchInput_eq d u K α τ x g hru]
  simp_rw [hprod]
  let H : ℝ := ∏ i : Fin d, highHat (highCoord d K τ x i)
  let W0 : Fin d → ℝ := fun i => highV0 (highCoord d K τ x i)
  let W1 : Fin d → ℝ := fun i => highV1 (highCoord d K τ x i)
  have hpull : (∑ g : Fin (highBranchCount α), highSign α g *
      (H * ∏ i : Fin d,
        (if highParity α g i then W1 i else W0 i) ^ α i)) =
      H * ∑ g : Fin (highBranchCount α), highSign α g *
        ∏ i : Fin d,
          (if highParity α g i then W1 i else W0 i) ^ α i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    ring
  change (∑ g : Fin (highBranchCount α), highSign α g *
      (H * ∏ i : Fin d,
        (if highParity α g i then W1 i else W0 i) ^ α i)) = _
  rw [hpull]
  have hsum := sum_highSign_highParity_pow α W0 W1
  rw [hsum]
  have hterm : ∀ i : Fin d,
      highHat (highCoord d K τ x i) * (highCoord d K τ x i) ^ α i =
      highHat (highCoord d K τ x i) *
        (if 0 < α i then W0 i ^ α i + (-1 : ℝ) ^ α i * W1 i ^ α i else 1) := by
    intro i
    by_cases hi : 0 < α i
    · simp only [hi, dite_true]
      have h := high_hat_mul_pow_eq (highCoord d K τ x i) (α i) hi
      simpa [W0, W1] using h
    · have hz : α i = 0 := Nat.eq_zero_of_not_pos hi
      simp [hi, hz]
  calc
    H * (∏ i : Fin d,
          if 0 < α i then W0 i ^ α i + (-1 : ℝ) ^ α i * W1 i ^ α i else 1)
        = ∏ i : Fin d,
            highHat (highCoord d K τ x i) *
              (if 0 < α i then W0 i ^ α i + (-1 : ℝ) ^ α i * W1 i ^ α i else 1) := by
          dsimp [H]
          rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin d,
          highHat (highCoord d K τ x i) * (highCoord d K τ x i) ^ α i := by
          refine Finset.prod_congr rfl ?_
          intro i _
          exact (hterm i).symm

end LipschitzNN

namespace LipschitzNN

lemma highLocalBaseNet_eval (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : E d) :
    let m := highPadBits (d + u)
    let B := M + highPadLog (d + u)
    Net.eval (highLocalBaseNet d u K α τ M) x =
      ((K : ℝ)⁻¹) ^ multiOrder α *
        ∑ g : Fin (highBranchCount α), highSign α g *
          ActNet.evalVec (prodCore B m)
            (highBranchInput d u K α τ (fun i => x.ofLp i) g) 0 := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let xv : Fin d → ℝ := fun i => x.ofLp i
  let nb := highBranchCount α
  have hcore : ∀ g : Fin (highBranchCount α),
      ActNet.evalVec (highLocalAct d u K α τ M) xv g =
        ActNet.evalVec (prodCore B m) (highBranchInput d u K α τ xv g) 0 :=
    fun g => highLocalAct_eval_branch d u K α τ M hM xv g
  unfold highLocalBaseNet
  rw [Net.eval, ActNet.evalVec_finish]
  unfold highReadoutLayer
  rw [Layer.apply]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply, add_zero]
  simp only [Matrix.of_apply]
  let hcoef : ℝ := ((K : ℝ)⁻¹) ^ multiOrder α
  have hpull : (∑ g : Fin (highBranchCount α),
      (highSign α g * hcoef) *
        ActNet.evalVec (highLocalAct d u K α τ M) xv g) =
      hcoef * ∑ g : Fin (highBranchCount α), highSign α g *
        ActNet.evalVec (prodCore B m)
          (highBranchInput d u K α τ xv g) 0 := by
    calc
      (∑ g : Fin (highBranchCount α),
          (highSign α g * hcoef) *
            ActNet.evalVec (highLocalAct d u K α τ M) xv g)
          = ∑ g : Fin (highBranchCount α), hcoef *
              (highSign α g * ActNet.evalVec (highLocalAct d u K α τ M) xv g) := by
            refine Finset.sum_congr rfl ?_
            intro g _
            ring
      _ = hcoef * ∑ g : Fin (highBranchCount α),
            highSign α g * ActNet.evalVec (highLocalAct d u K α τ M) xv g := by
            rw [Finset.mul_sum]
      _ = hcoef * ∑ g : Fin (highBranchCount α), highSign α g *
            ActNet.evalVec (prodCore B m)
              (highBranchInput d u K α τ xv g) 0 := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro g _
            rw [hcore g]
  exact hpull

end LipschitzNN
