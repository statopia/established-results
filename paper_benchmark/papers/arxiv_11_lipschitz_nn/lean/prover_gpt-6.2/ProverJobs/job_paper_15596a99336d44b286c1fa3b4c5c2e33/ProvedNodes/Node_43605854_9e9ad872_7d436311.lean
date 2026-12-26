import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1817259388_f02ce40f_45814894
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2649033708_746fc86b_30013395

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem taylor_coefficient_rescaling_9e9ad872 : ∀ (d J : ℕ) (hd : 2 ≤ d) (hJ : 1 ≤ J)
    (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1)
    (r : ℕ) (hr : 1 ≤ r) (hr_le : r ≤ min d (Nat.ceil s - 1))
    (α : Fin d → ℕ) (hα : (∑ i : Fin d, α i) = r)
    (η : TaylorDyadic.Parity α) (lam : TaylorDyadic.Group α J),
    let K : ℕ := 2 ^ J
    let h : ℝ := TaylorDyadic.mesh J
    let q : ℕ := Fintype.card (TaylorDyadic.Active α)
    let H : lam.1 → ℝ := fun j => TaylorDyadic.mesh (lam.2.1 j).val
    let g : UnitCube d → ℝ := fun y =>
      multiPartial α f y / (∏ i : Fin d, ((α i).factorial : ℝ))
    let dStar : ℝ := TaylorDyadic.groupMax (α := α) (J := J) g η lam
    let κ : ℝ := lowOrderKappa d s
    let cLam : ℝ := ∏ j : lam.1, Real.rpow (H j) κ
    let nLam : ℝ := (K : ℝ) ^ q * (∏ j : lam.1, (H j)⁻¹)
    let e : TaylorDyadic.Cells lam → ℝ := fun kb =>
      (((2 : ℝ) ^ q)⁻¹ * h ^ r / cLam) *
        TaylorDyadic.groupCoefficient (α := α) (J := J) g η lam kb
    let aLam : ℝ := sSup (Set.range (fun kb : TaylorDyadic.Cells lam => |e kb|))
    0 < cLam ∧ cLam ≤ 1 ∧
      ∀ t : ℝ, (t = h ∨ ∃ j : lam.1, t = H j) →
        Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2) * dStar ≤
          (2 : ℝ) ^ d * (∏ j : lam.1, Real.rpow (H j) (1 / 2 + 2 * κ)) ∧
        nLam * aLam ^ (2 : ℕ) / t ^ (2 : ℕ) ≤ (4 : ℝ) ^ (d - q) ∧
        aLam / Real.rpow t (3 / 2) ≤ (2 : ℝ) ^ (d - q) := by
  /- @proof-region region.target-node.session.a1a5c8b118856a95 begin -/
  classical
  intro d J hd hJ s hs f hf r hr hr_le α hα η lam K h q H g dStar κ cLam nLam e aLam
  have hmpos (l : ℕ) : 0 < TaylorDyadic.mesh l := by
    unfold TaylorDyadic.mesh
    positivity
  have hmle (l : ℕ) : TaylorDyadic.mesh l ≤ 1 := by
    unfold TaylorDyadic.mesh
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num) (n := l)
  have hh : 0 < h := hmpos J
  have hH (j : lam.1) : 0 < H j := hmpos _
  have hHle (j : lam.1) : H j ≤ 1 := hmle _
  have hk : 0 ≤ κ := by
    dsimp [κ, lowOrderKappa]
    exact le_min (by norm_num) (div_nonneg (by linarith) (by positivity))
  have hc : 0 < cLam := Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (hH j) _)
  have hc1 : cLam ≤ 1 := by
    dsimp [cLam]
    exact Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hH j).le _) (fun j _ =>
      Real.rpow_le_one (hH j).le (hHle j) hk)
  have hhH (j : lam.1) : h ≤ H j := by
    change ((2 : ℝ) ^ J)⁻¹ ≤ ((2 : ℝ) ^ (lam.2.1 j).val)⁻¹
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (lam.2.1 j).isLt.le
  let coeff := TaylorDyadic.groupCoefficient g η lam
  let kb0 : TaylorDyadic.Cells lam :=
    (fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, by positivity⟩)
  letI : Nonempty (TaylorDyadic.Cells lam) := ⟨kb0⟩
  have weighted : Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2) * dStar ≤
      (2 : ℝ) ^ d * (∏ j : lam.1, Real.rpow (H j) (1 / 2 + 2 * κ)) := by
    let M := Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2)
    have hM : 0 < M := Real.rpow_pos_of_pos hh _
    rw [mul_comm]
    apply (le_div_iff₀ hM).1
    change sSup (Set.range (fun kb : TaylorDyadic.Cells lam => |coeff kb|)) ≤ _
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨kb, rfl⟩
    apply (le_div_iff₀ hM).2
    let L : Fin d → ℝ := fun i =>
      if hi : 0 < α i then ((kb.1 ⟨i, hi⟩).val : ℝ) * h
      else
        let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
        if hj : j ∈ lam.1 then ((kb.2 ⟨j, hj⟩).val : ℝ) * H ⟨j, hj⟩
        else ((lam.2.2 ⟨j, hj⟩).val : ℝ)
    have cell (l : ℕ) (k : Fin (2 ^ l)) :
        0 ≤ (k.val : ℝ) * TaylorDyadic.mesh l ∧
        (k.val : ℝ) * TaylorDyadic.mesh l + TaylorDyadic.mesh l ≤ 1 := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (hmpos l).le, ?_⟩
      unfold TaylorDyadic.mesh
      rw [← add_one_mul, ← div_eq_mul_inv]
      apply (div_le_one (by positivity)).2
      exact_mod_cast k.isLt
    have hb := holder_cube_weighted_dyadic_difference_746fc86b d hd s hs f hf α
      (hα.symm ▸ hr) (hα.symm ▸ hr_le) η lam.1 h hh (hmle J) H
      (fun j => ⟨hhH j, hHle j⟩) L (by
        dsimp only [L]
        intro i
        split_ifs with hi hj
        · exact cell J (kb.1 ⟨i, hi⟩)
        · exact cell _ (kb.2 ⟨_, hj⟩)
        · constructor
          · positivity
          · rw [add_zero]
            exact_mod_cast Nat.le_of_lt_succ (lam.2.2 ⟨_, hj⟩).isLt)
    dsimp only at hb
    rw [hα] at hb
    let sg : ℝ := (-1 : ℝ) ^ (∑ i : TaylorDyadic.Active α,
      (α i.val + (η.val i).val) * (kb.1 i).val)
    let v (ν : TaylorDyadic.Active α → Fin 2) : ℝ :=
      (-1 : ℝ) ^ (∑ i : TaylorDyadic.Active α, (η.val i).val * (ν i).val)
    let c (μ : lam.1 → Fin 3) : ℝ :=
      ∏ j : lam.1, if μ j = 1 then 1 else -1 / 2
    let x (ν : TaylorDyadic.Active α → Fin 2) (μ : lam.1 → Fin 3) : UnitCube d :=
      fun i => Set.projIcc 0 1 zero_le_one (L i +
        (if hi : 0 < α i then ((ν ⟨i, hi⟩).val : ℝ) * h
         else
           let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
           if hj : j ∈ lam.1 then ((μ ⟨j, hj⟩).val : ℝ) * H ⟨j, hj⟩ / 2 else 0))
    change M * |∑ ν, ∑ μ, v ν * c μ * g (x ν μ)| ≤ _ at hb
    have hcoeff : coeff kb = sg * (∑ ν, ∑ μ, v ν * c μ * g (x ν μ)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      unfold coeff TaylorDyadic.groupCoefficient TaylorDyadic.activeCoefficient
      apply Finset.sum_congr rfl
      intro μ _
      change c μ * (sg * (∑ ν, v ν * g _)) = sg * (∑ ν, v ν * c μ * g (x ν μ))
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      have hx : x ν μ = fun i : Fin d => if hi : 0 < α i then
          Set.projIcc 0 1 zero_le_one
            ((((kb.1 ⟨i, hi⟩).val : ℝ) + ((ν ⟨i, hi⟩).val : ℝ)) * h)
        else
          let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
          if hj : j ∈ lam.1 then Set.projIcc 0 1 zero_le_one
            ((((kb.2 ⟨j, hj⟩).val : ℝ) + ((μ ⟨j, hj⟩).val : ℝ) / 2) * H ⟨j, hj⟩)
          else Set.projIcc 0 1 zero_le_one ((lam.2.2 ⟨j, hj⟩).val : ℝ) := by
        funext i
        dsimp only [x, L]
        split_ifs <;> congr 1 <;> ring
      rw [hx]
      ring
    change |coeff kb| * M ≤ _
    rw [hcoeff, abs_mul]
    have hsg : |sg| = 1 := by simp [sg, abs_pow]
    rw [hsg, one_mul, mul_comm]
    exact hb
  have hqd : q ≤ d := by
    simpa only [q, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : TaylorDyadic.Active α => i.val)
        (fun _ _ hij => Subtype.ext hij)
  have hq : 0 < q := by
    have ha : ∃ i : Fin d, 0 < α i := by
      by_contra! hn
      have hz : (∑ i, α i) = 0 := Finset.sum_eq_zero (fun i _ => by have := hn i; omega)
      omega
    obtain ⟨i, hi⟩ := ha
    letI : Nonempty (TaylorDyadic.Active α) := ⟨⟨i, hi⟩⟩
    exact Fintype.card_pos
  have hrange : BddAbove (Set.range (fun kb : TaylorDyadic.Cells lam => |coeff kb|)) :=
    (Set.finite_range _).bddAbove
  have hdStar (kb : TaylorDyadic.Cells lam) : |coeff kb| ≤ dStar :=
    le_csSup hrange ⟨kb, rfl⟩
  have ha0 : 0 ≤ aLam := by
    have hb : BddAbove (Set.range (fun kb : TaylorDyadic.Cells lam => |e kb|)) :=
      (Set.finite_range _).bddAbove
    exact (abs_nonneg (e kb0)).trans (le_csSup hb ⟨kb0, rfl⟩)
  let M := Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2)
  let U := Real.rpow h ((q : ℝ) / 2)
  let P := ∏ j : lam.1, Real.rpow (H j) (1 / 2 : ℝ)
  let B : ℝ := 2 ^ (d - q)
  have hU : 0 < U := Real.rpow_pos_of_pos hh _
  have hP : 0 < P := Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (hH j) _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hP1 : P ≤ 1 := by
    exact Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hH j).le _) (fun j _ =>
      Real.rpow_le_one (hH j).le (hHle j) (by norm_num))
  have hM : h ^ r = h * U * M := by
    calc
      h ^ r = h ^ ((1 : ℝ) + (q : ℝ) / 2 + ((r : ℝ) - 1 - (q : ℝ) / 2)) := by
        rw [show (1 : ℝ) + (q : ℝ) / 2 + ((r : ℝ) - 1 - (q : ℝ) / 2) = r by ring,
          Real.rpow_natCast]
      _ = h * U * M := by
        change _ = h * h ^ ((q : ℝ) / 2) * h ^ ((r : ℝ) - 1 - (q : ℝ) / 2)
        rw [Real.rpow_add hh, Real.rpow_add hh, Real.rpow_one]
  have hProd : (∏ j : lam.1, Real.rpow (H j) (1 / 2 + 2 * κ)) = P * cLam ^ 2 := by
    dsimp only [P, cLam]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change (H j) ^ ((1 / 2 : ℝ) + 2 * κ) = (H j) ^ (1 / 2 : ℝ) * ((H j) ^ κ) ^ (2 : ℕ)
    rw [two_mul, Real.rpow_add (hH j), Real.rpow_add (hH j), pow_two]
  have hdPow : (2 : ℝ) ^ d = B * (2 : ℝ) ^ q := by
    dsimp only [B]
    rw [← pow_add, Nat.sub_add_cancel hqd]
  have hlinear : aLam ≤ B * h * U * P := by
    have hm := weighted
    change M * dStar ≤ _ at hm
    rw [hdPow, hProd] at hm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨kb, rfl⟩
    change |(2 ^ q)⁻¹ * h ^ r / cLam * coeff kb| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ q)⁻¹ * h ^ r / cLam)]
    calc
      _ ≤ ((2 : ℝ) ^ q)⁻¹ * h ^ r / cLam * dStar := by
        gcongr
        exact hdStar kb
      _ = (((2 : ℝ) ^ q)⁻¹ * (h * U) / cLam) * (M * dStar) := by rw [hM]; ring
      _ ≤ (((2 : ℝ) ^ q)⁻¹ * (h * U) / cLam) * ((B * (2 : ℝ) ^ q) * (P * cLam ^ 2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = B * h * U * P * cLam := by field_simp
      _ ≤ B * h * U * P := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ B * h * U * P)
  have hcount : nLam * U ^ 2 * P ^ 2 = 1 := by
    have hsq (y a : ℝ) (hy : 0 < y) : (y ^ a) ^ (2 : ℕ) = y ^ (a + a) := by
      rw [pow_two, Real.rpow_add hy]
    have hpow (y : ℝ) (hy : 0 < y) : (Real.rpow y (1 / 2 : ℝ)) ^ (2 : ℕ) = y := by
      change (y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = y
      rw [hsq y _ hy, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hU2 : U ^ (2 : ℕ) = h ^ q := by
      change (h ^ ((q : ℝ) / 2)) ^ (2 : ℕ) = h ^ q
      rw [hsq h _ hh, show (q : ℝ) / 2 + (q : ℝ) / 2 = q by ring, Real.rpow_natCast]
    have hP2 : P ^ (2 : ℕ) = ∏ j : lam.1, H j := by
      dsimp only [P]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun j _ => hpow _ (hH j))
    have hK : h = ((K : ℝ))⁻¹ := by simp [h, K, TaylorDyadic.mesh]
    rw [hU2, hP2, hK, inv_pow]
    dsimp only [nLam]
    have hinv : (∏ j : lam.1, (H j)⁻¹) = (∏ j : lam.1, H j)⁻¹ :=
      Finset.prod_inv_distrib (s := Finset.univ) H
    rw [hinv]
    have hKq : ((K : ℝ) ^ q) ≠ 0 := by dsimp [K]; positivity
    have hprod : (∏ j : lam.1, H j) ≠ 0 :=
      (Finset.prod_pos (fun j _ => hH j)).ne'
    field_simp
  have hn0 : 0 ≤ nLam := by
    dsimp only [nLam]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun j _ => inv_nonneg.mpr (hH j).le))
  have hquad : nLam * aLam ^ 2 ≤ (4 : ℝ) ^ (d - q) * h ^ 2 := by
    calc
      _ ≤ nLam * (B * h * U * P) ^ 2 := by gcongr
      _ = B ^ 2 * h ^ 2 * (nLam * U ^ 2 * P ^ 2) := by ring
      _ = _ := by rw [hcount, mul_one]; dsimp only [B]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hread : aLam ≤ B * Real.rpow h (3 / 2 : ℝ) := by
    have hU1 : U ≤ Real.rpow h (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hh (hmle J)
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    calc
      _ ≤ B * h * U * P := hlinear
      _ ≤ B * h * Real.rpow h (1 / 2 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU1 (mul_nonneg hB.le hh.le)) hP1 hP.le
          (mul_nonneg (mul_nonneg hB.le hh.le) (Real.rpow_nonneg hh.le _))
      _ = _ := by
        change B * h * h ^ (1 / 2 : ℝ) * 1 = B * h ^ (3 / 2 : ℝ)
        rw [mul_one, mul_assoc, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hh, Real.rpow_one]
  have scales (t : ℝ) (ht : t = h ∨ ∃ j : lam.1, t = H j) :
      nLam * aLam ^ (2 : ℕ) / t ^ (2 : ℕ) ≤ (4 : ℝ) ^ (d - q) ∧
      aLam / Real.rpow t (3 / 2) ≤ B := by
    have ht' : h ≤ t := by rcases ht with rfl | ⟨j, rfl⟩; exacts [le_rfl, hhH j]
    have ht0 : 0 < t := hh.trans_le ht'
    constructor
    · apply (div_le_iff₀ (sq_pos_of_pos ht0)).2
      exact hquad.trans (by gcongr)
    · apply (div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)).2
      exact hread.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le ht' (by norm_num)) hB.le)
  exact ⟨hc, hc1, fun t ht => ⟨weighted, scales t ht⟩⟩
  /- @proof-region region.target-node.session.a1a5c8b118856a95 end -/

end

end Statlib.Imported
