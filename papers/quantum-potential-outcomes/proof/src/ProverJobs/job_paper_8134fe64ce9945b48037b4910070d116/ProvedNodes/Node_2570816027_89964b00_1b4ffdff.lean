import Lean
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Vocabulary
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Base

namespace PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem complete_randomization_average_arm_terms_89964b00 : ∀ (n : ℕ) (hn : 2 ≤ n) {H : Type*} [Fintype H] [DecidableEq H]
    (k : H → ℕ) (g : H) (hg : 2 ≤ k g) (x w : Fin n → ℝ),
    let assigned : (Fin n → H) → H → Finset (Fin n) :=
      fun a h => Finset.univ.filter (fun i : Fin n => a i = h)
    let allocations : Finset (Fin n → H) :=
      Finset.univ.filter (fun a : Fin n → H =>
        ∀ h : H, (assigned a h).card = k h)
    allocations.Nonempty →
      let m := (k g : ℝ)
      (allocations.card : ℝ)⁻¹ *
        (∑ a ∈ allocations,
          let units := assigned a g
          let xbar := (∑ i ∈ units, x i) / m
          (∑ i ∈ units, (x i - xbar) ^ (2 : ℕ)) / (m - 1) +
            (∑ i ∈ units, w i) / m) =
        atePopCov x x + atePopMean w := by
  /- @proof-region region.target-node.session.e7dd3f63347007e7 begin -/
  classical
  intro n hn H _ _ k g hg x w assigned allocations hA m
  have hmem (a : Fin n → H) : a ∈ allocations ↔ ∀ h, (assigned a h).card = k h := by
    simp [allocations]
  have hunit (a : Fin n → H) (h : H) (i : Fin n) : i ∈ assigned a h ↔ a i = h := by
    simp [assigned]
  have hperm (e : Equiv.Perm (Fin n)) (a : Fin n → H) (h : H) :
      (assigned (a ∘ e) h).card = (assigned a h).card := by
    apply Finset.card_bij' (fun i _ => e i) (fun i _ => e.symm i)
    · intro i hi
      exact (hunit a h _).2 ((hunit (a ∘ e) h i).1 hi)
    · intro i hi
      apply (hunit (a ∘ e) h _).2
      change a (e (e.symm i)) = h
      rw [e.apply_symm_apply]
      exact (hunit a h i).1 hi
    · intro i hi
      exact e.symm_apply_apply i
    · intro i hi
      exact e.apply_symm_apply i
  have hclosed (e : Equiv.Perm (Fin n)) (a : Fin n → H) (ha : a ∈ allocations) :
      a ∘ e ∈ allocations := by
    exact (hmem _).2 (fun h => (hperm e a h).trans ((hmem a).1 ha h))
  have hrelabel (e : Equiv.Perm (Fin n)) (f : (Fin n → H) → ℝ) :
      (∑ a ∈ allocations, f (a ∘ e)) = ∑ a ∈ allocations, f a := by
    refine Finset.sum_bij' (fun a _ => a ∘ e) (fun a _ => a ∘ e.symm)
      (hclosed e) (hclosed e.symm) ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      funext i
      change a (e (e.symm i)) = a i
      rw [e.apply_symm_apply]
    · intro a ha
      funext i
      change a (e.symm (e i)) = a i
      rw [e.symm_apply_apply]
  let Z (a : Fin n → H) (i : Fin n) : ℝ := if a i = g then 1 else 0
  let U (i : Fin n) : ℝ := ∑ a ∈ allocations, Z a i
  let V (i j : Fin n) : ℝ := ∑ a ∈ allocations, Z a i * Z a j
  have hU (i j : Fin n) : U i = U j := by
    let e := Equiv.swap i j
    have hs : e j = i := Equiv.swap_apply_right i j
    calc
      U i = ∑ a ∈ allocations, Z (a ∘ e) j := by
        exact Finset.sum_congr rfl (fun a _ => by change Z a i = Z a (e j); rw [hs])
      _ = U j := hrelabel e (fun a => Z a j)
  have hV (i j p q : Fin n) (hij : i ≠ j) (hpq : p ≠ q) : V i j = V p q := by
    let e₁ := Equiv.swap p i
    have he₁ : e₁ p = i := Equiv.swap_apply_left p i
    have hqi : e₁ q ≠ i := by
      intro h
      exact (Ne.symm hpq) (e₁.injective (h.trans he₁.symm))
    let e₂ := Equiv.swap (e₁ q) j
    let e := e₁.trans e₂
    have he : e p = i := by
      change e₂ (e₁ p) = i
      rw [he₁]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hqi) hij
    have he' : e q = j := Equiv.swap_apply_left (e₁ q) j
    calc
      V i j = ∑ a ∈ allocations, Z (a ∘ e) p * Z (a ∘ e) q := by
        exact Finset.sum_congr rfl (fun a _ => by
          change Z a i * Z a j = Z a (e p) * Z a (e q)
          rw [he, he'])
      _ = V p q := hrelabel e (fun a => Z a p * Z a q)
  have hfilter (a : Fin n → H) (f : Fin n → ℝ) :
      (∑ i ∈ assigned a g, f i) = ∑ i : Fin n, Z a i * f i := by
    change (∑ i ∈ Finset.univ.filter (fun i => a i = g), f i) = _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by by_cases hi : a i = g <;> simp [Z, hi])
  have hZ (a : Fin n → H) (ha : a ∈ allocations) : (∑ i, Z a i) = m := by
    simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, (hmem a).1 ha g] using
      (hfilter a (fun _ => 1)).symm
  have hcn : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (2 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hg
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  have hA0 : (allocations.card : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < allocations.card := by exact_mod_cast Finset.card_pos.mpr hA
    exact ne_of_gt hp
  have hUval (i : Fin n) : U i = (allocations.card : ℝ) * m / n := by
    apply (eq_div_iff hn0).2
    calc
      U i * (n : ℝ) = ∑ j : Fin n, U i := by
        rw [Finset.sum_const, nsmul_eq_mul, hcn, mul_comm]
      _ = ∑ j : Fin n, U j := Finset.sum_congr rfl (fun j _ => hU i j)
      _ = ∑ a ∈ allocations, ∑ j : Fin n, Z a j := Finset.sum_comm
      _ = (allocations.card : ℝ) * m := by
        rw [Finset.sum_congr rfl hZ, Finset.sum_const, nsmul_eq_mul]
  have hrow (a : Fin n → H) (ha : a ∈ allocations) (i : Fin n) :
      (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, Z a i * Z a j) = (m - 1) * Z a i := by
    have hs := Finset.sum_erase_add Finset.univ (fun j => Z a i * Z a j) (Finset.mem_univ i)
    have ht : (∑ j, Z a i * Z a j) = Z a i * m := by
      rw [← Finset.mul_sum, hZ a ha]
    change (∑ j ∈ Finset.univ.erase i, Z a i * Z a j) + Z a i * Z a i = _ at hs
    rw [ht] at hs
    have hz : Z a i * Z a i = Z a i := by by_cases hi : a i = g <;> simp [Z, hi]
    rw [hz] at hs
    linarith
  have hVval (i j : Fin n) (hij : i ≠ j) :
      V i j = (allocations.card : ℝ) * m * (m - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    let T := (Finset.univ : Finset (Fin n)).erase i
    have hT : (T.card : ℝ) = (n : ℝ) - 1 := by
      dsimp [T]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), hcn, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have hcount : ((n : ℝ) - 1) * V i j = (m - 1) * U i := calc
      ((n : ℝ) - 1) * V i j = ∑ q ∈ T, V i j := by rw [Finset.sum_const, nsmul_eq_mul, hT]
      _ = ∑ q ∈ T, V i q := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hV i j i q hij (Ne.symm (Finset.mem_erase.mp hq).1)
      _ = ∑ a ∈ allocations, ∑ q ∈ T, Z a i * Z a q := Finset.sum_comm
      _ = (m - 1) * U i := by
        rw [Finset.sum_congr rfl (fun a ha => hrow a ha i)]
        exact (Finset.mul_sum allocations (fun a => Z a i) (m - 1)).symm
    calc
      V i j = ((m - 1) * U i) / ((n : ℝ) - 1) := by
        apply (eq_div_iff hn1).2
        rw [mul_comm]
        exact hcount
      _ = _ := by rw [hUval]; field_simp
  let D (i j : Fin n) : ℝ := (x i - x j) ^ (2 : ℕ)
  have hD (i : Fin n) : D i i = 0 := by simp [D]
  have hvar (B : Finset (Fin n)) (r : ℝ) (hr : (B.card : ℝ) = r) (hr0 : r ≠ 0) :
      (∑ i ∈ B, ∑ j ∈ B, D i j) =
        2 * r * ∑ i ∈ B, (x i - (∑ j ∈ B, x j) / r) ^ (2 : ℕ) := by
    let b := (∑ j ∈ B, x j) / r
    let y (i : Fin n) := x i - b
    have hc : ∀ c : ℝ, (∑ _i ∈ B, c) = r * c := by
      intro c
      rw [Finset.sum_const, nsmul_eq_mul, hr]
    have hy : (∑ i ∈ B, y i) = 0 := by
      dsimp only [y]
      rw [Finset.sum_sub_distrib, hc]
      dsimp only [b]
      field_simp <;> ring
    let Q := ∑ i ∈ B, y i ^ (2 : ℕ)
    have hinner (i : Fin n) : (∑ j ∈ B, D i j) = r * y i ^ (2 : ℕ) + Q := by
      calc
        (∑ j ∈ B, D i j) = ∑ j ∈ B, ((y i ^ 2 + y j ^ 2) - (2 * y i) * y j) := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [D, y]
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, ← Finset.mul_sum, hy]
          simp [Q]
    change (∑ i ∈ B, ∑ j ∈ B, D i j) = 2 * r * Q
    calc
      (∑ i ∈ B, ∑ j ∈ B, D i j) = ∑ i ∈ B, (r * y i ^ 2 + Q) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
      _ = _ := by
        rw [Finset.sum_add_distrib, hc, ← Finset.mul_sum]
        change r * Q + r * Q = 2 * r * Q
        ring
  have hdrop (i : Fin n) (f : Fin n → ℝ) (hf : f i = 0) :
      (∑ j : Fin n, f j) = ∑ j ∈ Finset.univ.erase i, f j := by
    simpa only [hf, add_zero] using (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).symm
  have hsample (a : Fin n → H) (ha : a ∈ allocations) :
      (∑ i ∈ assigned a g, (x i - (∑ j ∈ assigned a g, x j) / m) ^ (2 : ℕ)) / (m - 1) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z a i * Z a j * D i j) /
          (2 * m * (m - 1)) := by
    have hc : ((assigned a g).card : ℝ) = m := by
      rw [(hmem a).1 ha g]
    have hd : (∑ i ∈ assigned a g, ∑ j ∈ assigned a g, D i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z a i * Z a j * D i j := by
      rw [hfilter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hfilter, Finset.mul_sum]
      calc
        (∑ j : Fin n, Z a i * (Z a j * D i j)) = ∑ j : Fin n, Z a i * Z a j * D i j := by
          exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
        _ = _ := hdrop i _ (by simp [hD])
    rw [← hd, hvar _ m hc hm0]
    let S := ∑ i ∈ assigned a g, (x i - (∑ j ∈ assigned a g, x j) / m) ^ (2 : ℕ)
    change S / (m - 1) = 2 * m * S / (2 * m * (m - 1))
    field_simp
  have hpopm : atePopMean w = (∑ i : Fin n, w i) / (n : ℝ) := by
    unfold atePopMean
    rfl
  have hpopv : atePopCov x x = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j) /
      (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    have hd : (∑ i : Fin n, ∑ j : Fin n, D i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j :=
      Finset.sum_congr rfl (fun i _ => hdrop i (D i) (hD i))
    have hc : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by rw [hcn]
    rw [← hd, hvar _ n hc hn0]
    unfold atePopCov atePopMean
    simp only [← pow_two]
    let S := ∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ (2 : ℕ)
    first
    | change S / ((n : ℝ) - 1) = 2 * (n : ℝ) * S / (2 * (n : ℝ) * ((n : ℝ) - 1))
    | change S / (↑(n - 1) : ℝ) = 2 * (n : ℝ) * S / (2 * (n : ℝ) * ((n : ℝ) - 1))
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    field_simp
  let c₁ : ℝ := (allocations.card : ℝ) * m / n
  let c₂ : ℝ := (allocations.card : ℝ) * m * (m - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  let W := ∑ i : Fin n, w i
  let Q := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, D i j
  have hmeanSum : (∑ a ∈ allocations, ∑ i ∈ assigned a g, w i) = c₁ * W := by
    calc
      (∑ a ∈ allocations, ∑ i ∈ assigned a g, w i) =
          ∑ a ∈ allocations, ∑ i : Fin n, Z a i * w i :=
        Finset.sum_congr rfl (fun a _ => hfilter a w)
      _ = ∑ i : Fin n, ∑ a ∈ allocations, Z a i * w i := Finset.sum_comm
      _ = ∑ i : Fin n, c₁ * w i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_mul]
        exact congrArg (fun t : ℝ => t * w i) (hUval i)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hpairSum : (∑ a ∈ allocations, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        Z a i * Z a j * D i j) = c₂ * Q := by
    calc
      (∑ a ∈ allocations, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z a i * Z a j * D i j) =
          ∑ i : Fin n, ∑ a ∈ allocations, ∑ j ∈ Finset.univ.erase i, Z a i * Z a j * D i j :=
        Finset.sum_comm
      _ = ∑ i : Fin n, c₂ * ∑ j ∈ Finset.univ.erase i, D i j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul]
        have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        exact congrArg (fun t : ℝ => t * D i j) (hVval i j hij)
      _ = _ := (Finset.mul_sum _ _ _).symm
  let sample (a : Fin n → H) :=
    (∑ i ∈ assigned a g, (x i - (∑ j ∈ assigned a g, x j) / m) ^ (2 : ℕ)) / (m - 1)
  have hSampleSum : (∑ a ∈ allocations, sample a) = (c₂ * Q) / (2 * m * (m - 1)) := by
    calc
      (∑ a ∈ allocations, sample a) = ∑ a ∈ allocations,
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z a i * Z a j * D i j) /
            (2 * m * (m - 1)) := Finset.sum_congr rfl hsample
      _ = _ := by rw [← Finset.sum_div, hpairSum]
  have hcancelV : (allocations.card : ℝ)⁻¹ * ((c₂ * Q) / (2 * m * (m - 1))) =
      Q / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp only [c₂]
    field_simp
  have hcancelM : (allocations.card : ℝ)⁻¹ * ((c₁ * W) / m) = W / (n : ℝ) := by
    dsimp only [c₁]
    field_simp
  change (allocations.card : ℝ)⁻¹ *
    (∑ a ∈ allocations, (sample a + (∑ i ∈ assigned a g, w i) / m)) = _
  rw [Finset.sum_add_distrib, hSampleSum, ← Finset.sum_div, hmeanSum, mul_add,
    hcancelV, hcancelM, hpopv, hpopm]
  /- @proof-region region.target-node.session.e7dd3f63347007e7 end -/

end

end Statlib.Imported

