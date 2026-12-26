import HighOrder

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma highPadPower_pos (n : ℕ) : 0 < highPadPower n := by
  unfold highPadPower
  positivity

lemma highPad_error_le (M n : ℕ) :
    6 * (((highPadPower n : ℕ) : ℝ) - 1) *
        (1 / 2 : ℝ) ^ (2 * (M + highPadLog n)) ≤
      (1 / 2 : ℝ) ^ (2 * M) := by
  let P := highPadPower n
  let q : ℕ := 6 * (P - 1)
  let L := highPadLog n
  have hP1 : 1 ≤ P := highPadPower_pos n
  have hqc : (q : ℝ) = 6 * ((P : ℝ) - 1) := by
    dsimp [q]
    have hsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
      rw [Nat.cast_sub hP1]
      norm_num
    rw [Nat.cast_mul, hsub]
    norm_num
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hq_le : q ≤ 2 ^ L := by
    dsimp [q, L]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hq_le
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ L := by positivity
  have hL_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ L := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le L)
    simpa using h
  have hL_le_twoL : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (2 * L) := by
    calc
      (2 : ℝ) ^ L = (2 : ℝ) ^ L * 1 := by ring
      _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ L :=
            mul_le_mul_of_nonneg_left hL_ge_one hpow_nonneg
      _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_add]; congr 1; omega
  have hq_le_twoL : (q : ℝ) ≤ (2 : ℝ) ^ (2 * L) := hq_real.trans hL_le_twoL
  have hinv : (1 / 2 : ℝ) ^ (2 * L) = ((2 : ℝ) ^ (2 * L))⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  have hq_times : (q : ℝ) * (1 / 2 : ℝ) ^ (2 * L) ≤ 1 := by
    rw [hinv]
    calc
      (q : ℝ) * ((2 : ℝ) ^ (2 * L))⁻¹
          ≤ (2 : ℝ) ^ (2 * L) * ((2 : ℝ) ^ (2 * L))⁻¹ :=
            mul_le_mul_of_nonneg_right hq_le_twoL (inv_nonneg.mpr (by positivity))
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hsplit : (1 / 2 : ℝ) ^ (2 * (M + L)) =
      (1 / 2 : ℝ) ^ (2 * M) * (1 / 2 : ℝ) ^ (2 * L) := by
    rw [← pow_add]
    congr 1
    omega
  rw [← hqc]
  change (q : ℝ) * (1 / 2 : ℝ) ^ (2 * (M + L)) ≤ (1 / 2 : ℝ) ^ (2 * M)
  rw [hsplit]
  calc
    (q : ℝ) * ((1 / 2 : ℝ) ^ (2 * M) * (1 / 2 : ℝ) ^ (2 * L))
        = (1 / 2 : ℝ) ^ (2 * M) * ((q : ℝ) * (1 / 2 : ℝ) ^ (2 * L)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (2 * M) * 1 :=
          mul_le_mul_of_nonneg_left hq_times (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * M) := mul_one _

lemma highBranchInput_range (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) (q : Fin (highPadPower (d + u))) :
    0 ≤ highBranchInput d u K α τ x g q ∧
      highBranchInput d u K α τ x g q ≤ 1 := by
  classical
  unfold highBranchInput
  cases hf : highFactorFeature d u α g q with
  | none => simp
  | some f =>
      have hfr := highFeat_range d K τ x (finProdFinEquiv.symm f).1
        (finProdFinEquiv.symm f).2
      simpa only [hf, Prod.mk.eta, finProdFinEquiv_symm_eta] using hfr

lemma highBranchInput_nonneg (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) (q : Fin (highPadPower (d + u))) :
    0 ≤ highBranchInput d u K α τ x g q :=
  (highBranchInput_range d u K α τ x g q).1

lemma highBranchInput_le_one (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) (q : Fin (highPadPower (d + u))) :
    highBranchInput d u K α τ x g q ≤ 1 :=
  (highBranchInput_range d u K α τ x g q).2

lemma Psi_eq_prod_highHat (d K : ℕ) (τ : GridNode d K) (x : E d) :
    Psi d K τ x = ∏ i : Fin d, highHat (highCoord d K τ (fun j => x.ofLp j) i) := by
  classical
  simp [Psi, highCoord, highHat_eq_tent]

lemma highPadPower_ge_add (d u : ℕ) : d + u ≤ highPadPower (d + u) := by
  unfold highPadPower
  exact Nat.le_pow_clog (by norm_num : 1 < 2) (d + u)

lemma highPadPower_ge_d (d u : ℕ) : d ≤ highPadPower (d + u) :=
  (Nat.le_add_right d u).trans (highPadPower_ge_add d u)

lemma highLocalBaseNet_zero_of_Psi_zero (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : E d)
    (hPsi : Psi d K τ x = 0) :
    Net.eval (highLocalBaseNet d u K α τ M) x = 0 := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  have hprod0 : (∏ i : Fin d, highHat (highCoord d K τ (fun j => x.ofLp j) i)) = 0 := by
    rw [← Psi_eq_prod_highHat]
    exact hPsi
  obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hP : d ≤ highPadPower (d + u) := highPadPower_ge_d d u
  let q0 : Fin (highPadPower (d + u)) := ⟨i.val, lt_of_lt_of_le i.isLt hP⟩
  have hzeroInput : ∀ g : Fin (highBranchCount α),
      ∃ q : Fin (highPadPower (d + u)),
        highBranchInput d u K α τ (fun j => x.ofLp j) g q = 0 := by
    intro g
    refine ⟨q0, ?_⟩
    rw [highBranchInput_lt_d d u K α τ (fun j => x.ofLp j) g q0 i.isLt]
    simpa [q0] using hi0
  rw [highLocalBaseNet_eval d u K α τ M hM x]
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hsumzero : (∑ g : Fin (highBranchCount α), highSign α g *
      ActNet.evalVec (prodCore B m)
        (highBranchInput d u K α τ (fun j => x.ofLp j) g) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    obtain ⟨q, hq⟩ := hzeroInput g
    have hpq : (fun j => x.ofLp j) = (fun j => x.ofLp j) := rfl
    have hz := prodCore_zero (B := B) hB m
      (highBranchInput d u K α τ (fun j => x.ofLp j) g)
      (fun q => highBranchInput_range d u K α τ (fun j => x.ofLp j) g q)
      ⟨q, hq⟩
    rw [hz, mul_zero]
  rw [hsumzero, mul_zero]

lemma highCoord_eq_mul_sub_grid (d K : ℕ) (τ : GridNode d K)
    (x : E d) (i : Fin d) (hK : 0 < K) :
    highCoord d K τ (fun j => x.ofLp j) i =
      (K : ℝ) * (x.ofLp i - (gridPoint d K τ).ofLp i) := by
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  rw [highCoord, gridPoint_apply]
  field_simp [hKne]

lemma prod_highCoord_pow (d K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : E d) (hK : 0 < K) :
    (∏ i : Fin d, (highCoord d K τ (fun j => x.ofLp j) i) ^ α i) =
      (K : ℝ) ^ multiOrder α *
        monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
  classical
  calc
    (∏ i : Fin d, (highCoord d K τ (fun j => x.ofLp j) i) ^ α i)
        = ∏ i : Fin d, (K : ℝ) ^ α i *
            (x.ofLp i - (gridPoint d K τ).ofLp i) ^ α i := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [highCoord_eq_mul_sub_grid d K τ x i hK, mul_pow]
    _ = (∏ i : Fin d, (K : ℝ) ^ α i) *
          (∏ i : Fin d, (x.ofLp i - (gridPoint d K τ).ofLp i) ^ α i) :=
        Finset.prod_mul_distrib
    _ = (K : ℝ) ^ multiOrder α *
          monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
        rw [Finset.prod_pow_eq_pow_sum]
        rfl

lemma highLocal_exact (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : E d) (hK : 0 < K)
    (hru : multiOrder α ≤ u) :
    ((K : ℝ)⁻¹) ^ multiOrder α *
        (∑ g : Fin (highBranchCount α), highSign α g *
          ∏ q : Fin (highPadPower (d + u)),
            highBranchInput d u K α τ (fun i => x.ofLp i) g q) =
      Psi d K τ x *
        monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
  classical
  let r := multiOrder α
  let H : ℝ := ∏ i : Fin d,
    highHat (highCoord d K τ (fun j => x.ofLp j) i)
  have hsum := sum_highBranchInput_eq d u K α τ (fun i => x.ofLp i) hru
  have hcancel : ((K : ℝ)⁻¹) ^ r * (K : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
    rw [inv_mul_cancel₀ hKne, one_pow]
  calc
    ((K : ℝ)⁻¹) ^ r *
        (∑ g : Fin (highBranchCount α), highSign α g *
          ∏ q : Fin (highPadPower (d + u)),
            highBranchInput d u K α τ (fun i => x.ofLp i) g q)
        = ((K : ℝ)⁻¹) ^ r *
            ((∏ i : Fin d,
                highHat (highCoord d K τ (fun j => x.ofLp j) i)) *
              ∏ i : Fin d,
                (highCoord d K τ (fun j => x.ofLp j) i) ^ α i) := by
          rw [hsum, Finset.prod_mul_distrib]
    _ = ((K : ℝ)⁻¹) ^ r *
          (H * ((K : ℝ) ^ r *
            monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i))) := by
        rw [prod_highCoord_pow d K α τ x hK]
    _ = H * monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
        calc
          ((K : ℝ)⁻¹) ^ r *
              (H * ((K : ℝ) ^ r *
                monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i)))
              = (((K : ℝ)⁻¹) ^ r * (K : ℝ) ^ r) *
                  (H * monoPow α
                    (fun i => x.ofLp i - (gridPoint d K τ).ofLp i)) := by ring
          _ = H * monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
                rw [hcancel, one_mul]
    _ = Psi d K τ x *
          monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i) := by
        rw [Psi_eq_prod_highHat]

lemma exists_repeatIndex_of_pos {d : ℕ} (α : MultiIndex d) {i : Fin d}
    (hi : 0 < α i) : ∃ j : Fin (multiOrder α), repeatIndex α j = i := by
  classical
  let e : (Σ k : Fin d, Fin (α k)) ≃ Fin (multiOrder α) :=
    finSigmaFinEquiv (m := d) (n := α)
  refine ⟨e ⟨i, ⟨0, hi⟩⟩, ?_⟩
  exact congrArg Sigma.fst
    (Equiv.symm_apply_apply (finSigmaFinEquiv (m := d) (n := α)) _)

lemma highBranchExact_at_most_one (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (x : Fin d → ℝ) (hru : multiOrder α ≤ u)
    {g₁ g₂ : Fin (highBranchCount α)}
    (h₁ : (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g₁ q) ≠ 0)
    (h₂ : (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g₂ q) ≠ 0) : g₁ = g₂ := by
  classical
  have hpar : ∀ i : Fin d, 0 < α i → highParity α g₁ i = highParity α g₂ i := by
    intro i hi
    obtain ⟨j, hj⟩ := exists_repeatIndex_of_pos α hi
    let P := highPadPower (d + u)
    have hP : d + u ≤ P := highPadPower_ge_add d u
    have hjP : d + j.val < P := by
      have hjlt : j.val < multiOrder α := j.isLt
      have hjmul : j.val < u := lt_of_lt_of_le hjlt hru
      omega
    let q0 : Fin P := ⟨d + j.val, hjP⟩
    have hf1 : highBranchInput d u K α τ x g₁ q0 ≠ 0 := by
      have hall := (Finset.prod_ne_zero_iff.mp h₁) q0 (Finset.mem_univ _)
      exact hall
    have hf2 : highBranchInput d u K α τ x g₂ q0 ≠ 0 := by
      have hall := (Finset.prod_ne_zero_iff.mp h₂) q0 (Finset.mem_univ _)
      exact hall
    rw [show q0 = (⟨d + j.val, hjP⟩ : Fin P) by rfl] at hf1 hf2
    rw [highBranchInput_mid d u K α τ x g₁ j.val j.isLt hjP] at hf1
    rw [highBranchInput_mid d u K α τ x g₂ j.val j.isLt hjP] at hf2
    simp only [hj] at hf1 hf2
    by_contra hne
    cases hb1 : highParity α g₁ i <;> cases hb2 : highParity α g₂ i
    · exact hne (hb1.trans hb2.symm)
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hf1 hf2
      have hmul : highV0 (highCoord d K τ x i) * highV1 (highCoord d K τ x i) = 0 :=
        highV0_mul_V1 _
      exact False.elim (mul_ne_zero hf1 hf2 hmul)
    · simp only [hb1, hb2, ↓reduceIte] at hf1 hf2
      have hmul : highV1 (highCoord d K τ x i) * highV0 (highCoord d K τ x i) = 0 := by
        rw [mul_comm]
        exact highV0_mul_V1 _
      exact False.elim (mul_ne_zero hf1 hf2 hmul)
    · exact hne (hb1.trans hb2.symm)
  have hd : highDecode α g₁ = highDecode α g₂ := by
    funext s
    have hp := hpar s.1 s.2
    simpa [highParity, s.2] using hp
  have hg := congrArg (highBranchEquiv α) hd
  simpa [highDecode] using hg

lemma highBranchApprox_zero_of_exact_zero (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α))
    (hzero : (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g q) = 0) :
    ActNet.evalVec (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
      (highBranchInput d u K α τ x g) 0 = 0 := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  obtain ⟨q, _, hq⟩ := Finset.prod_eq_zero_iff.mp hzero
  exact prodCore_zero (B := B) (le_trans hM (Nat.le_add_right M _)) m
    (highBranchInput d u K α τ x g)
    (fun q => highBranchInput_range d u K α τ x g q) ⟨q, hq⟩

lemma highBranchApprox_range (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) :
    0 ≤ ActNet.evalVec
      (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
      (highBranchInput d u K α τ x g) 0 ∧
    ActNet.evalVec
      (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
      (highBranchInput d u K α τ x g) 0 ≤ 1 := by
  let B := M + highPadLog (d + u)
  have hB : 1 ≤ B := le_trans hM (Nat.le_add_right M _)
  exact prodCore_mem_unit hB (highPadBits (d + u))
    (highBranchInput d u K α τ x g)
    (fun q => highBranchInput_range d u K α τ x g q)

lemma highBranchExact_approx_error (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : Fin d → ℝ)
    (g : Fin (highBranchCount α)) :
    |ActNet.evalVec
        (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
        (highBranchInput d u K α τ x g) 0 -
      ∏ q : Fin (highPadPower (d + u)),
        highBranchInput d u K α τ x g q| ≤
      (1 / 2 : ℝ) ^ (2 * M) := by
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  have hB : 1 ≤ B := le_trans hM (Nat.le_add_right M _)
  have herr := prodCore_error (B := B) hB m
    (highBranchInput d u K α τ x g)
    (fun q => highBranchInput_range d u K α τ x g q)
  have hpow : ((2 : ℝ) ^ m) = ((highPadPower (d + u) : ℕ) : ℝ) := by
    simp [m, highPadPower, highPadBits]
  have hpad := highPad_error_le M (d + u)
  calc
    |ActNet.evalVec
        (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
        (highBranchInput d u K α τ x g) 0 -
      ∏ q : Fin (highPadPower (d + u)),
        highBranchInput d u K α τ x g q|
        ≤ 6 * ((2 : ℝ) ^ m - 1) * (1 / 2 : ℝ) ^ (2 * B) := herr
    _ = 6 * (((highPadPower (d + u) : ℕ) : ℝ) - 1) *
          (1 / 2 : ℝ) ^ (2 * (M + highPadLog (d + u))) := by
        rw [hpow]
    _ ≤ (1 / 2 : ℝ) ^ (2 * M) := hpad

lemma highBranchApprox_at_most_one (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : Fin d → ℝ) (hru : multiOrder α ≤ u)
    {g₁ g₂ : Fin (highBranchCount α)}
    (h₁ : ActNet.evalVec
      (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
      (highBranchInput d u K α τ x g₁) 0 ≠ 0)
    (h₂ : ActNet.evalVec
      (prodCore (M + highPadLog (d + u)) (highPadBits (d + u)))
      (highBranchInput d u K α τ x g₂) 0 ≠ 0) : g₁ = g₂ := by
  have he1 : (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g₁ q) ≠ 0 := by
    intro hz
    exact h₁ (highBranchApprox_zero_of_exact_zero d u K α τ M hM x g₁ hz)
  have he2 : (∏ q : Fin (highPadPower (d + u)),
      highBranchInput d u K α τ x g₂ q) ≠ 0 := by
    intro hz
    exact h₂ (highBranchApprox_zero_of_exact_zero d u K α τ M hM x g₂ hz)
  exact highBranchExact_at_most_one d u K α τ x hru he1 he2

lemma sum_signed_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (a b : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i, |s i| = 1)
    (hzero : ∀ i, a i = 0 → b i = 0)
    (herr : ∀ i, |b i - a i| ≤ ε)
    (huniq : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) :
    |(∑ i, s i * b i) - (∑ i, s i * a i)| ≤ ε := by
  classical
  have hdiff : (∑ i, s i * b i) - (∑ i, s i * a i) =
      ∑ i, s i * (b i - a i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hdiff]
  by_cases hex : ∃ i0, a i0 ≠ 0
  · obtain ⟨i0, hi0⟩ := hex
    have hsingle : (∑ i, s i * (b i - a i)) = s i0 * (b i0 - a i0) := by
      refine Finset.sum_eq_single i0 ?_ ?_
      · intro i _ hne
        have ha0 : a i = 0 := by
          by_contra ha
          exact hne (huniq i i0 ha hi0)
        have hb0 : b i = 0 := hzero i ha0
        simp [ha0, hb0]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i0))
    rw [hsingle, abs_mul, hs i0, one_mul]
    exact herr i0
  · have hall : ∀ i, a i = 0 := by
      intro i
      by_contra hi
      exact hex ⟨i, hi⟩
    have hsum0 : (∑ i, s i * (b i - a i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hall i, hzero i (hall i)]
      simp
    rw [hsum0, abs_zero]
    exact hε

lemma highLocalBaseNet_range (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : E d)
    (hru : multiOrder α ≤ u) :
    |Net.eval (highLocalBaseNet d u K α τ M) x| ≤
      ((K : ℝ)⁻¹) ^ multiOrder α := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  rw [highLocalBaseNet_eval d u K α τ M hM x]
  let E : Fin (highBranchCount α) → ℝ := fun g =>
    ActNet.evalVec (prodCore B m)
      (highBranchInput d u K α τ (fun i => x.ofLp i) g) 0
  have hcoe_nonneg : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
  rw [abs_mul, abs_of_nonneg hcoe_nonneg]
  have hsum_abs : |∑ g : Fin (highBranchCount α), highSign α g * E g| ≤ 1 := by
    by_cases hex : ∃ g0, E g0 ≠ 0
    · obtain ⟨g0, hg0⟩ := hex
      have hsingle : (∑ g : Fin (highBranchCount α), highSign α g * E g) =
          highSign α g0 * E g0 := by
        refine Finset.sum_eq_single g0 ?_ ?_
        · intro g _ hne
          have hgzero : E g = 0 := by
            by_contra hne'
            exact hne (highBranchApprox_at_most_one d u K α τ M hM (fun i => x.ofLp i)
              hru hne' hg0)
          simp [hgzero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ g0))
      have hrange := (highBranchApprox_range d u K α τ M hM (fun i => x.ofLp i) g0).2
      have hnn := (highBranchApprox_range d u K α τ M hM (fun i => x.ofLp i) g0).1
      rw [hsingle, abs_mul, highSign_abs, abs_of_nonneg hnn, one_mul]
      exact hrange
    · have hall : ∀ g, E g = 0 := by
        intro g
        by_contra hg
        exact hex ⟨g, hg⟩
      have hsum0 : (∑ g : Fin (highBranchCount α), highSign α g * E g) = 0 := by
        apply Finset.sum_eq_zero
        intro g _
        simp [hall g]
      rw [hsum0, abs_zero]
      norm_num
  exact mul_le_of_le_one_right hcoe_nonneg hsum_abs

lemma highLocalBaseNet_error (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) (x : E d)
    (hK : 0 < K) (hru : multiOrder α ≤ u) :
    |Net.eval (highLocalBaseNet d u K α τ M) x -
      (((K : ℝ)⁻¹) ^ multiOrder α *
        ∑ g : Fin (highBranchCount α), highSign α g *
          ∏ q : Fin (highPadPower (d + u)),
            highBranchInput d u K α τ (fun i => x.ofLp i) g q)| ≤
      ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let z : Fin (highBranchCount α) → Fin (highPadPower (d + u)) → ℝ :=
    fun g => highBranchInput d u K α τ (fun i => x.ofLp i) g
  let E : Fin (highBranchCount α) → ℝ := fun g =>
    ActNet.evalVec (prodCore B m) (z g) 0
  let D : Fin (highBranchCount α) → ℝ := fun g => ∏ q, z g q
  have hs : ∀ g : Fin (highBranchCount α), |highSign α g| = 1 := highSign_abs α
  have hzero : ∀ g, D g = 0 → E g = 0 := fun g hg =>
    highBranchApprox_zero_of_exact_zero d u K α τ M hM (fun i => x.ofLp i) g hg
  have herr : ∀ g, |E g - D g| ≤ (1 / 2 : ℝ) ^ (2 * M) := fun g =>
    highBranchExact_approx_error d u K α τ M hM (fun i => x.ofLp i) g
  have huniq : ∀ g₁ g₂, D g₁ ≠ 0 → D g₂ ≠ 0 → g₁ = g₂ := fun g₁ g₂ h₁ h₂ =>
    highBranchExact_at_most_one d u K α τ (fun i => x.ofLp i) hru h₁ h₂
  have hsumerr : |(∑ g : Fin (highBranchCount α), highSign α g * E g) -
      (∑ g : Fin (highBranchCount α), highSign α g * D g)| ≤
      (1 / 2 : ℝ) ^ (2 * M) :=
    sum_signed_error_le (highSign α) D E (by positivity) hs hzero herr huniq
  rw [highLocalBaseNet_eval d u K α τ M hM x]
  let hcoef := ((K : ℝ)⁻¹) ^ multiOrder α
  have hcoef_nonneg : 0 ≤ hcoef := by positivity
  calc
    |hcoef * (∑ g : Fin (highBranchCount α), highSign α g * E g) -
      hcoef * (∑ g : Fin (highBranchCount α), highSign α g * D g)|
        = hcoef * |(∑ g : Fin (highBranchCount α), highSign α g * E g) -
            (∑ g : Fin (highBranchCount α), highSign α g * D g)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hcoef_nonneg]
    _ ≤ hcoef * (1 / 2 : ℝ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_left hsumerr hcoef_nonneg

end LipschitzNN
