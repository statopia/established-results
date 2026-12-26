import PatchProduct
import Serial
import GridOverlap

open scoped BigOperators NNReal

namespace LipschitzApproximation

noncomputable def gridMonomial {d K : ℕ} (α : MultiIndex d) (a : Node d K → ℝ) (x : Point d) : ℝ :=
  ∑ τ, a τ * gridWeight τ x * monomial α (x - gridPoint τ)

private theorem highGrid_budget {d K r : ℕ} (hK : 0 < K) (hr : d + 1 ≤ r) :
    ((K : ℝ) + 1)^d * (2 : ℝ)^d * (K : ℝ) * (1 / (K : ℝ))^r ≤ (4 : ℝ)^d := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hkp : (0 : ℝ) < K := by positivity
  have hsmall : (K : ℝ)^d * K * (1 / (K : ℝ))^r ≤ 1 := by
    rw [← pow_succ, div_pow, one_pow, mul_one_div, div_le_one₀ (by positivity)]
    exact pow_le_pow_right₀ hk hr
  have hbig : (K : ℝ) + 1 ≤ 2 * K := by linarith
  calc
    _ ≤ ((2 : ℝ)*K)^d * (2 : ℝ)^d * (K : ℝ) * (1 / (K : ℝ))^r := by
      gcongr
    _ = (4 : ℝ)^d * ((K : ℝ)^d * K * (1 / (K : ℝ))^r) := by
      rw [mul_pow, show (4 : ℝ) = 2*2 by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall

theorem highGrid_ssnn {d K : ℕ} (hK : 0 < K) (α : MultiIndex d) (hr : d + 1 ≤ order α)
    (a : Node d K → ℝ) (ha : ∀ τ, |a τ| ≤ 1) (m : ℕ) :
    let r := order α
    let k := Nat.clog 2 (d+r)
    ∃ N : Network d 1,
      N.depth = ((K+1)^d * 2^d) * (3+k*(m+1)) ∧
      N.width ≤ (1+d) + max (4*d) (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ Real.exp (patchConstant d r * (4 : ℝ)^d) ∧
      ∀ x ∈ cube d,
        |gridMonomial α a x - N.scalar x.ofLp| ≤
          (4 : ℝ)^d * (1 / (K : ℝ))^r * (2^k - 1) * mesh (m+1)^2 := by
  classical
  dsimp only
  let r := order α
  let k := Nat.clog 2 (d+r)
  let h := 1 / (K : ℝ)
  let W := max (4*d) (9*leafCount k)
  let L := 2 + k * (m+1)
  let I := Node d K × (Fin d → Bool)
  let b (i : I) := a i.1 * h^r * signWeight α i.2
  let e := (h^r) * (2^k - 1 : ℝ) * mesh (m+1)^2
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hhl : h ≤ 1 := by dsimp [h]; exact one_div_le_one_div_of_le zero_lt_one hk |>.trans_eq (by norm_num)
  have hb (i : I) : |b i| ≤ h^r := by
    dsimp [b]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh _)]
    exact (mul_le_of_le_one_right (by positivity) (abs_signWeight_le α i.2)).trans
      (mul_le_of_le_one_left (pow_nonneg hh _) (ha i.1))
  have hb1 (i : I) : |b i| ≤ 1 := (hb i).trans (pow_le_one₀ hh hhl)
  have hε : 0 ≤ (2^k - 1 : ℝ) := sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
  have hC : 0 ≤ patchConstant d r := by unfold patchConstant; positivity
  have hp : ∀ i : I, ∃ A : Network d 1,
      A.depth = L ∧ A.width ≤ W ∧
      (A.ssnp : ℝ) ≤ patchConstant d r * (K : ℝ) * |b i| ∧
      ∀ x : Point d,
        |A.scalar x.ofLp - b i * (∏ j, patchFactors i.1 α i.2 x j)| ≤
          |b i| * (2^k - 1 : ℝ) * mesh (m+1)^2 ∧
        |A.scalar x.ofLp| ≤ |b i| ∧
        (gridWeight i.1 x = 0 → A.scalar x.ofLp = 0) :=
    fun i => signedPatch_ssnn hK i.1 α i.2 (a i.1) m
  choose N hNdepth hNwidth hNnorm hNeval using hp
  let enum : List I := (Finset.univ : Finset I).toList
  let As := enum.map N
  have hAs (A : Network d 1) (hA : A ∈ As) : 0 < A.depth ∧ A.width ≤ W ∧ 0 ≤ (1 : ℝ) := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    rw [hNdepth i]
    exact ⟨by dsimp [L]; omega, hNwidth i, zero_le_one⟩
  have hM (A : Network d 1) (hA : A ∈ As) (x : Vec d) (_ : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
      |A.scalar x| ≤ 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact ((hNeval i (WithLp.toLp 2 x)).2.1).trans (hb1 i)
  obtain ⟨S, hSd, hSw, hSs, hSe⟩ := serialSum As (fun _ => 1) hAs hM
  have hcard : Fintype.card I = (K+1)^d * 2^d := by simp [I]
  refine ⟨S, ?_, hSw, ?_, ?_⟩
  · rw [hSd]
    simp only [As, List.map_map, Function.comp_def, enum, Finset.sum_map_toList, hNdepth,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp [L, k, r]
    congr 1
    omega
  · refine hSs.trans (Real.exp_le_exp.mpr ?_)
    simp only [As, List.map_map, Function.comp_def, enum, Finset.sum_map_toList]
    calc
      _ ≤ ∑ _ : I, patchConstant d r * (K : ℝ) * h^r := by
        apply Finset.sum_le_sum
        intro i _
        exact (hNnorm i).trans (mul_le_mul_of_nonneg_left (hb i)
          (mul_nonneg hC (Nat.cast_nonneg _)))
      _ = patchConstant d r * (((K : ℝ) + 1)^d * (2 : ℝ)^d * (K : ℝ) * h^r) := by
        simp [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (highGrid_budget hK hr) hC
  · intro x hx
    have hSx := hSe x.ofLp (fun i => hx i)
    simp only [As, List.map_map, Function.comp_def, enum, Finset.sum_map_toList] at hSx
    have htarget : gridMonomial α a x = ∑ i : I, b i * ∏ j, patchFactors i.1 α i.2 x j := by
      rw [gridMonomial, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro τ _
      rw [mul_assoc, localPatch_as_products hK, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ε _
      dsimp [b, h, r]
      ring
    let act : Finset I := (activeNodes (K := K) x) ×ˢ Finset.univ
    have hact : act.card ≤ (4:ℕ)^d := by
      change ((activeNodes (K := K) x) ×ˢ (Finset.univ : Finset (Fin d → Bool))).card ≤ _
      rw [Finset.card_product, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc
        _ ≤ 2^d * 2^d := Nat.mul_le_mul_right (2^d) (activeNodes_card_le (K := K) hx)
        _ = 4^d := by norm_num [← mul_pow]
    let f (i : I) := b i * (∏ j, patchFactors i.1 α i.2 x j) - (N i).scalar x.ofLp
    have hz (i : I) (hi : i ∉ act) : f i = 0 := by
      have hi' : i.1 ∉ activeNodes (K := K) x := by
        intro h
        exact hi (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      have hz' : gridWeight i.1 x = 0 := le_antisymm
        (le_of_not_gt (fun h => hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        (gridWeight_nonneg _ _)
      have hprod : (∏ j, patchFactors i.1 α i.2 x j) = 0 := by
        rw [patchFactors, Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        change gridWeight i.1 x * _ = 0
        rw [hz', zero_mul]
      simp only [f, hprod, mul_zero, (hNeval i x).2.2 hz', sub_zero]
    have he' (i : I) : |f i| ≤ e := by
      unfold f
      rw [abs_sub_comm]
      exact ((hNeval i x).1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb i) hε) (sq_nonneg _))
    rw [htarget, hSx, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (s₁ := act) (Finset.subset_univ _) (fun i _ hi => hz i hi)]
    calc
      _ ≤ ∑ i ∈ act, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ act, e := Finset.sum_le_sum fun i _ => he' i
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcast : (act.card : ℝ) ≤ (4 : ℝ)^d := by exact_mod_cast hact
        refine (mul_le_mul_of_nonneg_right hcast
          (mul_nonneg (mul_nonneg (pow_nonneg hh _) hε) (sq_nonneg _))).trans ?_
        change (4 : ℝ)^d * (h^r * (2^k - 1) * mesh (m+1)^2) ≤
          (4 : ℝ)^d * h^r * (2^k - 1) * mesh (m+1)^2
        simp [mul_assoc]

theorem highTaylorTerm_ssnn {d K : ℕ} (hK : 0 < K) {s : ℝ} (f : Point d → ℝ)
    (hf : HolderOnCube s 1 f) (α : MultiIndex d)
    (hr : d + 1 ≤ order α) (hα : order α ≤ degree s) (m : ℕ) :
    let r := order α
    let k := Nat.clog 2 (d+r)
    ∃ N : Network d 1,
      N.depth = ((K+1)^d * 2^d) * (3+k*(m+1)) ∧
      N.width ≤ (1+d) + max (4*d) (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ Real.exp (patchConstant d r * (4 : ℝ)^d) ∧
      ∀ x ∈ cube d,
        |taylorTerm K α f x - N.scalar x.ofLp| ≤
          (4 : ℝ)^d * (1 / (K : ℝ))^r * (2^k - 1) * mesh (m+1)^2 := by
  let a (τ : Node d K) := partialWithin α f (gridPoint τ) / multiFactorial α
  have ha (τ : Node d K) : |a τ| ≤ 1 := by
    have hm : 0 < multiFactorial α := Finset.prod_pos fun i _ => Nat.factorial_pos (α i)
    have hm' : (1 : ℝ) ≤ multiFactorial α := by exact_mod_cast hm
    change |partialWithin α f (gridPoint τ) / (multiFactorial α : ℝ)| ≤ 1
    rw [abs_div, show |(multiFactorial α : ℝ)| = (multiFactorial α : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_one₀ (by positivity)).mpr
      ((hf.2.1 α hα _ (gridPoint_mem_cube hK τ)).trans hm')
  exact highGrid_ssnn hK α hr a ha m

end LipschitzApproximation
