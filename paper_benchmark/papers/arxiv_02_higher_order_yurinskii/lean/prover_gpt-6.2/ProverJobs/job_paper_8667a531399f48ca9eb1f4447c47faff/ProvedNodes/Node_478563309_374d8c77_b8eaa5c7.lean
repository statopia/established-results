import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem hermite_coefficients_square_bound_374d8c77 : ∀ (d ell b : ℕ)
    (c : {a : Fin d → ℕ // a ∈ yurinskiiMultiIndices d ell} → ℝ)
    (q : Fin d → ℝ),
    let h : ℕ := ell + b
    let C : ℝ := if ell = 0 then 1 else (2 : ℝ) ^ h
    let w : (Fin d → ℕ) → ℝ := fun theta =>
      ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
        if a.val + u = theta then
          c a * yurinskiiMonomial u q /
            ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))
        else 0
    (∑ theta ∈ yurinskiiMultiIndices d h,
        (yurinskiiMultiFactorial theta : ℝ) * (w theta) ^ (2 : ℕ)) ≤
      C ^ (2 : ℕ) * (yurinskiiNormTwo q ^ b / Real.sqrt (b.factorial : ℝ)) ^ (2 : ℕ) *
        (∑ a ∈ (yurinskiiMultiIndices d ell).attach,
          (c a) ^ (2 : ℕ) / (yurinskiiMultiFactorial a.val : ℝ)) := by
  /- @proof-region region.target-node.session.5e36414ee5118d4d begin -/
  classical
  intro d ell b c q h C w
  have mem_degree (r : ℕ) (a : Fin d → ℕ) :
      a ∈ yurinskiiMultiIndices d r ↔ yurinskiiDegree a = r := by
    unfold yurinskiiMultiIndices
    constructor
    · intro ha
      exact (Finset.mem_filter.mp ha).2
    · intro ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ?_, ha⟩
      have bound (j : Fin d) : a j < r + 1 := by
        have hj : a j ≤ ∑ i : Fin d, a i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change (∑ i : Fin d, a i) = r at ha
        omega
      exact ⟨fun j => ⟨a j, bound j⟩, Finset.mem_univ _, rfl⟩
  have fac_pos (a : Fin d → ℕ) : (0 : ℝ) < (yurinskiiMultiFactorial a : ℝ) := by
    unfold yurinskiiMultiFactorial
    push_cast
    exact Finset.prod_pos fun j _ => by positivity
  have norm_sum :
      (∑ u ∈ yurinskiiMultiIndices d b,
        (yurinskiiMonomial u q) ^ 2 / (yurinskiiMultiFactorial u : ℝ)) =
      (yurinskiiNormTwo q ^ b / Real.sqrt (b.factorial : ℝ)) ^ 2 := by
    have ind : yurinskiiMultiIndices d b = (Finset.univ : Finset (Fin d)).piAntidiag b := by
      ext u
      rw [mem_degree, Finset.mem_piAntidiag]
      simp [yurinskiiDegree]
    have expansion := Finset.sum_pow_eq_sum_piAntidiag
      (Finset.univ : Finset (Fin d)) (fun j => (q j) ^ 2) b
    rw [← ind] at expansion
    have sqnorm : yurinskiiNormTwo q ^ 2 = ∑ j : Fin d, (q j) ^ 2 := by
      unfold yurinskiiNormTwo
      exact Real.sq_sqrt (by positivity)
    rw [div_pow, ← pow_mul, mul_comm b 2, pow_mul, sqnorm, Real.sq_sqrt (by positivity),
      expansion, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) u
    have hd := (mem_degree b u).mp hu
    change (∑ j : Fin d, u j) = b at hd
    rw [hd] at hnat
    have hm : (yurinskiiMultiFactorial u : ℝ) *
        (Nat.multinomial (Finset.univ : Finset (Fin d)) u : ℝ) = (b.factorial : ℝ) := by
      exact_mod_cast hnat
    have hmon : yurinskiiMonomial u q ^ 2 = ∏ j : Fin d, (q j ^ 2) ^ u j := by
      unfold yurinskiiMonomial
      simp only [← Finset.prod_pow, ← pow_mul]
      congr 1
      funext j
      rw [mul_comm]
    rw [hmon]
    have hp : (b.factorial : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt (fac_pos u), hp]
    linear_combination -(∏ j : Fin d, (q j ^ 2) ^ u j) * hm
  let A := {a : Fin d → ℕ // a ∈ yurinskiiMultiIndices d ell}
  let P := A × (Fin d → ℕ)
  let S : Finset P := (yurinskiiMultiIndices d ell).attach ×ˢ yurinskiiMultiIndices d b
  let addIdx (p : P) : Fin d → ℕ := p.1.val + p.2
  let fiber (θ : Fin d → ℕ) := S.filter fun p => addIdx p = θ
  let den (p : P) : ℝ := (yurinskiiMultiFactorial p.1.val : ℝ) * (yurinskiiMultiFactorial p.2 : ℝ)
  let num (p : P) : ℝ := c p.1 * yurinskiiMonomial p.2 q
  let energy (p : P) : ℝ := num p ^ 2 / den p
  let ratio (θ : Fin d → ℕ) (p : P) : ℝ := (yurinskiiMultiFactorial θ : ℝ) / den p
  have den_pos (p : P) : 0 < den p := mul_pos (fac_pos _) (fac_pos _)
  have add_mem (p : P) (hp : p ∈ S) : addIdx p ∈ yurinskiiMultiIndices d h := by
    have ha := (mem_degree ell p.1.val).mp p.1.property
    have hu := (mem_degree b p.2).mp (Finset.mem_product.mp hp).2
    apply (mem_degree h _).mpr
    change (∑ j : Fin d, (p.1.val j + p.2 j)) = ell + b
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hu
  have w_fiber (θ : Fin d → ℕ) : w θ = ∑ p ∈ fiber θ, num p / den p := by
    unfold fiber
    rw [Finset.sum_filter, Finset.sum_product]
  have ratio_prod (θ : Fin d → ℕ) (p : P) (hp : p ∈ fiber θ) :
      ratio θ p = ∏ j : Fin d, ((θ j).choose (p.1.val j) : ℝ) := by
    have ht := (Finset.mem_filter.mp hp).2
    have ht' (j : Fin d) : p.1.val j + p.2 j = θ j := congrFun ht j
    have hc (j : Fin d) : ((θ j).choose (p.1.val j) : ℝ) =
        ((θ j).factorial : ℝ) / ((p.1.val j).factorial * (p.2 j).factorial : ℝ) := by
      simpa only [ht' j] using (Nat.cast_add_choose ℝ (a := p.1.val j) (b := p.2 j))
    simp only [hc, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    unfold ratio den yurinskiiMultiFactorial
    push_cast
    rfl
  have fiber_cs (θ : Fin d → ℕ) :
      (yurinskiiMultiFactorial θ : ℝ) * (w θ) ^ 2 ≤
        (∑ p ∈ fiber θ, ratio θ p) * (∑ p ∈ fiber θ, energy p) := by
    let f (p : P) : ℝ := 1 / Real.sqrt (den p)
    let g (p : P) : ℝ := num p / Real.sqrt (den p)
    have hf (p : P) : f p ^ 2 = 1 / den p := by
      simp only [f, div_pow, one_pow, Real.sq_sqrt (den_pos p).le]
    have hg (p : P) : g p ^ 2 = energy p := by
      simp only [g, energy, div_pow, Real.sq_sqrt (den_pos p).le]
    have hfg (p : P) : f p * g p = num p / den p := by
      rw [show f p * g p = (1 * num p) / Real.sqrt (den p) ^ 2 by
        simp only [f, g, div_mul_div_comm, pow_two]]
      rw [one_mul, Real.sq_sqrt (den_pos p).le]
    have H := Finset.sum_mul_sq_le_sq_mul_sq (fiber θ) f g
    simp only [hf, hg, hfg, ← w_fiber θ] at H
    calc
      _ ≤ (yurinskiiMultiFactorial θ : ℝ) *
          ((∑ p ∈ fiber θ, 1 / den p) * ∑ p ∈ fiber θ, energy p) :=
        mul_le_mul_of_nonneg_left H (fac_pos θ).le
      _ = _ := by
        have hratio : (yurinskiiMultiFactorial θ : ℝ) * (∑ p ∈ fiber θ, 1 / den p) =
            ∑ p ∈ fiber θ, ratio θ p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          unfold ratio
          rw [← mul_div_assoc, mul_one]
        rw [← mul_assoc, hratio]
  have ratio_bound (θ : Fin d → ℕ) (hθ : θ ∈ yurinskiiMultiIndices d h) :
      (∑ p ∈ fiber θ, ratio θ p) ≤ C ^ 2 := by
    have ht (p : P) (hp : p ∈ fiber θ) : addIdx p = θ := (Finset.mem_filter.mp hp).2
    have inject (p : P) (hp : p ∈ fiber θ) (p' : P) (hp' : p' ∈ fiber θ)
        (e : p.1.val = p'.1.val) : p = p' := by
      apply Prod.ext (Subtype.ext e)
      funext j
      have eq := congrFun ((ht p hp).trans (ht p' hp').symm) j
      change p.1.val j + p.2 j = p'.1.val j + p'.2 j at eq
      rw [e] at eq
      exact Nat.add_left_cancel eq
    by_cases hz : ell = 0
    · have zer (p : P) (j : Fin d) : p.1.val j = 0 := by
        have ha := (mem_degree ell p.1.val).mp p.1.property
        change (∑ i : Fin d, p.1.val i) = ell at ha
        have le : p.1.val j ≤ ∑ i : Fin d, p.1.val i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      by_cases hn : ∃ p, p ∈ fiber θ
      · obtain ⟨p, hp⟩ := hn
        rw [Finset.sum_eq_single p]
        · rw [ratio_prod θ p hp]
          simp [zer, C, hz]
        · intro p' hp' hne
          exact (hne (inject p' hp' p hp (funext fun j => (zer p' j).trans (zer p j).symm))).elim
        · exact fun hn' => (hn' hp).elim
      · have he : fiber θ = ∅ := by
          ext p
          simp only [Finset.notMem_empty, iff_false]
          exact fun hp => hn ⟨p, hp⟩
        rw [he, Finset.sum_empty]
        positivity
    · let J := (j : Fin d) → Fin (θ j + 1)
      let embed (p : P) (hp : p ∈ fiber θ) : J := fun j =>
        ⟨p.1.val j, by
          have eq : p.1.val j + p.2 j = θ j := congrFun (ht p hp) j
          omega⟩
      let e (p : P) : J := if hp : p ∈ fiber θ then embed p hp else fun _ => 0
      have he (p : P) (hp : p ∈ fiber θ) : e p = embed p hp := by simp [e, hp]
      have einj : Set.InjOn e (↑(fiber θ) : Set P) := by
        intro p hp p' hp' eq
        change p ∈ fiber θ at hp
        change p' ∈ fiber θ at hp'
        rw [he p hp, he p' hp'] at eq
        exact inject p hp p' hp' (funext fun j => congrArg Fin.val (congrFun eq j))
      let chooseProd (x : J) : ℝ := ∏ j : Fin d, ((θ j).choose (x j).val : ℝ)
      have sum_choose (j : Fin d) :
          (∑ x : Fin (θ j + 1), ((θ j).choose x.val : ℝ)) = 2 ^ θ j := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ((θ j).choose k : ℝ)) (θ j + 1)]
        exact_mod_cast Nat.sum_range_choose (θ j)
      calc
        _ = ∑ p ∈ fiber θ, chooseProd (e p) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [ratio_prod θ p hp, he p hp]
        _ = ∑ x ∈ (fiber θ).image e, chooseProd x := (Finset.sum_image einj).symm
        _ ≤ ∑ x : J, chooseProd x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
            unfold chooseProd
            positivity)
        _ = (2 : ℝ) ^ h := by
          unfold chooseProd
          rw [← Fintype.prod_sum (fun (j : Fin d) (x : Fin (θ j + 1)) =>
            ((θ j).choose x.val : ℝ))]
          simp only [sum_choose, Finset.prod_pow_eq_pow_sum]
          rw [show (∑ j : Fin d, θ j) = h from (mem_degree h θ).mp hθ]
        _ ≤ C ^ 2 := by
          have hb : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num) (n := h)
          simpa only [C, if_neg hz, pow_two, mul_one] using
            mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 ^ h)
  have hsum : (∑ θ ∈ yurinskiiMultiIndices d h, ∑ p ∈ fiber θ, energy p) =
      ∑ p ∈ S, energy p := by
    unfold fiber
    rw [Finset.sum_fiberwise_eq_sum_filter, Finset.filter_true_of_mem add_mem]
  have hsplit : (∑ p ∈ S, energy p) =
      (∑ a ∈ (yurinskiiMultiIndices d ell).attach, c a ^ 2 / (yurinskiiMultiFactorial a.val : ℝ)) *
      (yurinskiiNormTwo q ^ b / Real.sqrt (b.factorial : ℝ)) ^ 2 := by
    rw [← norm_sum, Finset.sum_mul]
    unfold S
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [energy, num, den, mul_pow, div_mul_div_comm]
  calc
    _ ≤ ∑ θ ∈ yurinskiiMultiIndices d h, C ^ 2 * (∑ p ∈ fiber θ, energy p) := by
      apply Finset.sum_le_sum
      intro θ hθ
      exact (fiber_cs θ).trans (mul_le_mul_of_nonneg_right (ratio_bound θ hθ)
        (Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (den_pos p).le))
    _ = _ := by rw [← Finset.mul_sum, hsum, hsplit]; ring
  /- @proof-region region.target-node.session.5e36414ee5118d4d end -/

end Statlib.Imported

