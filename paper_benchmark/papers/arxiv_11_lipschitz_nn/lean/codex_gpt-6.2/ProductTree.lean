import Product

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

def leafCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => leafCount k + leafCount k

theorem leafCount_eq (k : ℕ) : leafCount k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [leafCount, ih, pow_succ]; omega

noncomputable def productTree (m : ℕ) : (k : ℕ) → Network (leafCount k) 1
  | 0 => .identity 1
  | k + 1 => (multiplyNetwork m).comp ((productTree m k).parallel (productTree m k) rfl)

theorem productTree_depth (m k : ℕ) :
    (productTree m k).depth = k * (m + 1) := by
  induction k with
  | zero => simp [productTree, Network.identity, Network.depth]
  | succ k ih =>
    rw [productTree, Network.depth_comp, Network.depth_parallel,
      multiplyNetwork_depth, ih, Nat.succ_mul, add_comm]

theorem productTree_width (m k : ℕ) :
    (productTree m k).width ≤ 9 * leafCount k := by
  induction k with
  | zero => simp [productTree, leafCount, Network.identity, Network.width]
  | succ k ih =>
    have hp := Network.width_parallel_le (productTree m k) (productTree m k) rfl
    have hcomp := Network.width_comp_le (multiplyNetwork m)
      ((productTree m k).parallel (productTree m k) rfl)
    have hm := multiplyNetwork_width m
    have hk : 0 < leafCount k := by rw [leafCount_eq]; positivity
    simp only [productTree, leafCount]
    exact hcomp.trans (max_le (by omega) (by omega))

theorem productTree_ssnp (m k : ℕ) :
    ((productTree m k).ssnp : ℝ) ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ k := by
  induction k with
  | zero =>
    simp only [productTree, Network.identity, Network.ssnp, Network.splitProductFrom, pow_zero]
    exact (show (splitFactor _ _ _ : ℝ) ≤ (spectral (1 : Matrix (Fin 1) (Fin 1) ℝ) : ℝ)
      from splitFactor_le_spectral _ _ _).trans (spectral_one_le _)
  | succ k ih =>
    let T := productTree m k
    have hp : (((T.parallel T rfl).ssnp : ℝ≥0) : ℝ) ≤ T.ssnp :=
      NNReal.coe_le_coe.mpr (T.ssnp_parallel_self_le)
    have hc := NNReal.coe_le_coe.mpr ((multiplyNetwork m).ssnp_comp_le (T.parallel T rfl))
    push_cast at hc
    rw [productTree, pow_succ']
    exact hc.trans (mul_le_mul (multiplyNetwork_ssnp m) (hp.trans ih) (by positivity) (by positivity))

private theorem vec1_eq (v : Vec 1) : v = ![v 0] := by
  funext i
  fin_cases i
  rfl

theorem productTree_range {m k : ℕ} (x : Vec (leafCount k))
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (productTree m k).scalar x ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero =>
    simpa [productTree, Network.identity, Network.scalar, Network.eval, Affine.eval] using hx (0 : Fin 1)
  | succ k ih =>
    let T := productTree m k
    let a := T.scalar (firstVec (p := leafCount k) (q := leafCount k) x)
    let b := T.scalar (secondVec (p := leafCount k) (q := leafCount k) x)
    have ha : a ∈ Set.Icc (0 : ℝ) 1 := ih _ (fun i => hx _)
    have hb : b ∈ Set.Icc (0 : ℝ) 1 := ih _ (fun i => hx _)
    have he : (T.parallel T rfl).eval x = ![a, b] := by
      rw [Network.eval_parallel]
      funext i
      fin_cases i <;> rfl
    change ((multiplyNetwork m).comp (T.parallel T rfl)).eval x 0 ∈ Set.Icc (0 : ℝ) 1
    rw [Network.eval_comp, he]
    change (multiplyNetwork m).scalar ![a, b] ∈ Set.Icc (0 : ℝ) 1
    rw [multiplyNetwork_eval _ ha hb]
    obtain ⟨hn, hu, _⟩ := multiplyApprox_bounds (m + 1) ha hb
    exact ⟨hn, hu.trans (mul_le_one₀ ha.2 hb.1 hb.2)⟩

private theorem productTree_eval_succ (m k : ℕ) (x : Vec (leafCount (k + 1)))
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (productTree m (k + 1)).scalar x =
      multiplyApprox (m + 1) ((productTree m k).scalar
        (firstVec (p := leafCount k) (q := leafCount k) x))
        ((productTree m k).scalar
          (secondVec (p := leafCount k) (q := leafCount k) x)) := by
  let T := productTree m k
  let a := T.scalar (firstVec (p := leafCount k) (q := leafCount k) x)
  let b := T.scalar (secondVec (p := leafCount k) (q := leafCount k) x)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := productTree_range _ (fun i => hx _)
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := productTree_range _ (fun i => hx _)
  have he : (T.parallel T rfl).eval x = ![a, b] := by
    rw [Network.eval_parallel]
    funext i
    fin_cases i <;> rfl
  change ((multiplyNetwork m).comp (T.parallel T rfl)).eval x 0 = multiplyApprox _ a b
  rw [Network.eval_comp, he]
  exact multiplyNetwork_eval _ ha hb

theorem productTree_zero {m k : ℕ} (x : Vec (leafCount k))
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hz : ∃ i, x i = 0) :
    (productTree m k).scalar x = 0 := by
  induction k with
  | zero =>
    obtain ⟨i, hi⟩ := hz
    fin_cases i
    simpa [productTree, Network.identity, Network.scalar, Network.eval, Affine.eval] using hi
  | succ k ih =>
    rw [productTree_eval_succ m k x hx]
    obtain ⟨i, hi⟩ := hz
    revert hi
    refine Fin.addCases (m := leafCount k) (n := leafCount k) ?_ ?_ i
    · intro j hj
      have h : (productTree m k).scalar
          (firstVec (p := leafCount k) (q := leafCount k) x) = 0 :=
        ih _ (fun _ => hx _) ⟨j, hj⟩
      rw [h, multiplyApprox_zero_left]
    · intro j hj
      have h : (productTree m k).scalar
          (secondVec (p := leafCount k) (q := leafCount k) x) = 0 :=
        ih _ (fun _ => hx _) ⟨j, hj⟩
      rw [h, multiplyApprox_zero_right]

private theorem prod_mem_Icc {p : ℕ} {x : Vec p} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i, x i) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ => (hx i).1), ?_⟩
  simpa using Finset.prod_le_prod (fun i _ => (hx i).1) (fun i _ => (hx i).2)

theorem productTree_error {m k : ℕ} (x : Vec (leafCount k))
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∏ i, x i) - (productTree m k).scalar x ∧
      (∏ i, x i) - (productTree m k).scalar x ≤
        (2 ^ k - 1 : ℝ) * mesh (m + 1) ^ 2 := by
  induction k with
  | zero =>
    simp [productTree, leafCount, Network.identity, Network.scalar, Network.eval, Affine.eval]
  | succ k ih =>
    let T := productTree m k
    let x₁ := firstVec (p := leafCount k) (q := leafCount k) x
    let x₂ := secondVec (p := leafCount k) (q := leafCount k) x
    let a := T.scalar x₁
    let b := T.scalar x₂
    let p := ∏ i, x₁ i
    let q := ∏ i, x₂ i
    have ha : a ∈ Set.Icc (0 : ℝ) 1 := productTree_range _ (fun i => hx _)
    have hb : b ∈ Set.Icc (0 : ℝ) 1 := productTree_range _ (fun i => hx _)
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := prod_mem_Icc (fun i => hx _)
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := prod_mem_Icc (fun i => hx _)
    obtain ⟨hl₁, hu₁⟩ := ih x₁ (fun i => hx _)
    obtain ⟨hl₂, hu₂⟩ := ih x₂ (fun i => hx _)
    obtain ⟨_, hab, herr⟩ := multiplyApprox_bounds (m + 1) ha hb
    rw [productTree_eval_succ m k x hx]
    have hprod : (∏ i, x i) = p * q := Fin.prod_univ_add x
    rw [hprod]
    change 0 ≤ p * q - multiplyApprox (m + 1) a b ∧
      p * q - multiplyApprox (m + 1) a b ≤ (2 ^ (k + 1) - 1 : ℝ) * mesh (m + 1) ^ 2
    have hdiff : p * q - a * b = (p - a) * q + a * (q - b) := by ring
    have hlo : 0 ≤ p * q - a * b :=
      sub_nonneg.mpr (mul_le_mul (sub_nonneg.mp hl₁) (sub_nonneg.mp hl₂) hb.1 hp.1)
    have hhi : p * q - a * b ≤ (p - a) + (q - b) := by
      rw [hdiff]
      exact add_le_add (mul_le_of_le_one_right hl₁ hq.2) (mul_le_of_le_one_left hl₂ ha.2)
    change p - a ≤ _ at hu₁
    change q - b ≤ _ at hu₂
    constructor
    · linarith
    · rw [pow_succ]
      linarith

theorem productTree_width_succ (m k : ℕ) :
    (productTree m (k + 1)).width ≤ 9 * leafCount k := by
  induction k with
  | zero =>
    have h := Network.width_comp_le (multiplyNetwork m)
      ((productTree m 0).parallel (productTree m 0) rfl)
    have hP := (productTree m 0).width_parallel_le (productTree m 0) rfl
    have h0 : (productTree m 0).width = 1 := rfl
    have hm := multiplyNetwork_width m
    change (productTree m 1).width ≤ _
    change (productTree m 1).width ≤ _ at h
    rw [leafCount]
    omega
  | succ k ih =>
    have h := Network.width_comp_le (multiplyNetwork m)
      ((productTree m (k+1)).parallel (productTree m (k+1)) rfl)
    have hp := (productTree m (k+1)).width_parallel_le (productTree m (k+1)) rfl
    have hm := multiplyNetwork_width m
    have hk : 0 < leafCount k := by rw [leafCount_eq]; positivity
    change ((multiplyNetwork m).comp
      ((productTree m (k + 1)).parallel (productTree m (k + 1)) rfl)).width ≤
      9 * leafCount (k + 1)
    exact h.trans (max_le (by simp [leafCount]; omega) (by simp [leafCount]; omega))

end LipschitzApproximation
