import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1202297361_74060bf5_a290e230
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1365797048_93d9a5a9_0305af23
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
theorem holder_cube_weighted_dyadic_difference_746fc86b : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1)
    (α : Fin d → ℕ) (hrlo : 1 ≤ ∑ i : Fin d, α i)
    (hrhi : (∑ i : Fin d, α i) ≤ min d (Nat.ceil s - 1))
    (η : TaylorDyadic.Parity α) (S : Finset (TaylorDyadic.Inactive α))
    (h : ℝ) (hhpos : 0 < h) (hhle : h ≤ 1)
    (H : ↥S → ℝ) (hH : ∀ j : ↥S, h ≤ H j ∧ H j ≤ 1)
    (L : Fin d → ℝ)
    (hrect :
      let w : Fin d → ℝ := fun i =>
        if hi : 0 < α i then h
        else
          let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
          if hj : j ∈ S then H ⟨j, hj⟩ else 0
      ∀ i : Fin d, 0 ≤ L i ∧ L i + w i ≤ 1),
    let r : ℕ := ∑ i : Fin d, α i
    let q : ℕ := Fintype.card (TaylorDyadic.Active α)
    let x (ν : TaylorDyadic.Active α → Fin 2) (μ : ↥S → Fin 3) : UnitCube d :=
      fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (L i +
        (if hi : 0 < α i then ((ν ⟨i, hi⟩).val : ℝ) * h
         else
           let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
           if hj : j ∈ S then ((μ ⟨j, hj⟩).val : ℝ) * H ⟨j, hj⟩ / 2 else 0))
    let g (y : UnitCube d) : ℝ :=
      multiPartial α f y / (∏ i : Fin d, ((α i).factorial : ℝ))
    let c (a : Fin 3) : ℝ := if a = 1 then 1 else -1 / 2
    let D : ℝ := ∑ ν : TaylorDyadic.Active α → Fin 2, ∑ μ : ↥S → Fin 3,
      (-1 : ℝ) ^ (∑ i : TaylorDyadic.Active α, (η.val i).val * (ν i).val) *
        (∏ j : ↥S, c (μ j)) * g (x ν μ)
    Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2) * |D| ≤
      (2 : ℝ) ^ d * (∏ j : ↥S, Real.rpow (H j) (1 / 2 + 2 * lowOrderKappa d s)) := by
  /- @proof-region region.target-node.session.a89fe16e715f0e0b begin -/
  classical
  intro d hd s hs f hf α hrlo hrhi η S h hhpos hhle H hH L hrect r q x g c D
  let p := Fintype.card ↥S
  let b : ℝ := 1 / 2 + 2 * lowOrderKappa d s
  have hHpos (j : ↥S) : 0 < H j := hhpos.trans_le (hH j).1
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : 2 < s := by linarith
  have hr_u : r ≤ Nat.ceil s - 1 := hrhi.trans (min_le_right _ _)
  have hr_d : r ≤ d := hrhi.trans (min_le_left _ _)
  have hg (y : UnitCube d) : |g y| ≤ 1 := by
    have hden : (1 : ℝ) ≤ ∏ i : Fin d, ((α i).factorial : ℝ) := by
      apply Finset.one_le_prod
      intro i
      exact_mod_cast Nat.factorial_pos (α i)
    have hmp := (hf.1 α hr_u).2 y
    dsimp [g]
    rw [abs_div, abs_of_pos (by linarith : 0 < ∏ i : Fin d, ((α i).factorial : ℝ))]
    exact (div_le_iff₀ (by linarith)).2 (by simpa only [one_mul] using hmp.trans hden)
  have hqp : q + p ≤ d := by
    let e : TaylorDyadic.Active α ⊕ ↥S → Fin d := Sum.elim Subtype.val (fun j => j.val.val)
    have he : Function.Injective e := by
      intro i j hij
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (Subtype.ext hij)
        | inr j =>
          have heq : i.val = j.val.val := hij
          have hp := i.property
          rw [heq, j.val.property] at hp
          omega
      | inr i =>
        cases j with
        | inl j =>
          have heq : i.val.val = j.val := hij
          have hp := j.property
          rw [← heq, i.val.property] at hp
          omega
        | inr j => exact congrArg Sum.inr (Subtype.ext (Subtype.ext hij))
    simpa only [Fintype.card_sum, Fintype.card_fin, p, q] using Fintype.card_le_of_injective e he
  have hqr : q ≤ r := by
    change Fintype.card {i : Fin d // 0 < α i} ≤ ∑ i : Fin d, α i
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    split <;> omega
  have hqpos : 0 < q := by
    by_contra! hn
    have hz (i : Fin d) : α i = 0 := by
      by_contra hi
      haveI : Nonempty (TaylorDyadic.Active α) := ⟨⟨i, Nat.pos_of_ne_zero hi⟩⟩
      have : 0 < Fintype.card (TaylorDyadic.Active α) := Fintype.card_pos
      exact (not_lt_of_ge hn) this
    simp [hz] at hrlo
  let δ : ℝ := s - (d : ℝ) / 2 - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdpos : 0 < (d : ℝ) := by linarith
  have hbpos : 0 < b := by
    have : 0 < lowOrderKappa d s := by
      unfold lowOrderKappa
      exact lt_min (by norm_num) (div_pos hδ (by positivity))
    dsimp [b]; linarith
  have hb1 : b < 1 := by
    have hk : lowOrderKappa d s ≤ 1 / 8 := min_le_left _ _
    dsimp [b]; linarith
  have hmargin : 1 + (q : ℝ) / 2 + (p : ℝ) * b < s := by
    have hpR : (p : ℝ) ≤ d := by exact_mod_cast (show p ≤ d by omega)
    have hqpR : (q : ℝ) + p ≤ d := by exact_mod_cast hqp
    have hk : lowOrderKappa d s ≤ δ / (4 * (d : ℝ)) := min_le_right _ _
    have hpK : (p : ℝ) * lowOrderKappa d s ≤ δ / 4 := calc
      _ ≤ (p : ℝ) * (δ / (4 * (d : ℝ))) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (d : ℝ) * (δ / (4 * (d : ℝ))) := mul_le_mul_of_nonneg_right hpR (by positivity)
      _ = δ / 4 := by field_simp
    dsimp [b]
    dsimp [δ] at hδ hpK
    linarith
  have hceil : 2 < Nat.ceil s := Nat.lt_ceil.mpr (by simpa using hs2)
  have hu2 : 2 ≤ Nat.ceil s - 1 := by omega
  have hu_s : ((Nat.ceil s - 1 : ℕ) : ℝ) < s := Nat.lt_ceil.mp (by omega)
  let K : ℝ := ∏ i : Fin d, ((α i).factorial : ℝ)
  have hK : 1 ≤ K := by
    apply Finset.one_le_prod
    intro i
    exact_mod_cast Nat.factorial_pos (α i)
  have hKpos : 0 < K := by linarith
  let T : Finset (Fin d) := S.image Subtype.val
  have hTp : T.card = p := by
    change (S.image Subtype.val).card = Fintype.card ↥S
    rw [Fintype.card_coe, Finset.card_image_of_injective S Subtype.val_injective]
  let e0 : ↥S → ↥T := fun j => ⟨j.val.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩
  have he0 : Function.Bijective e0 := by
    constructor
    · intro i j hij
      have hij' : (e0 i).val = (e0 j).val := congrArg (fun k : ↥T => k.val) hij
      exact Subtype.ext (Subtype.ext hij')
    · intro j
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨k, hk⟩, Subtype.ext he⟩
  let e : ↥S ≃ ↥T := Equiv.ofBijective e0 he0
  have he (i : ↥S) : (e i).val = i.val.val := rfl
  have he' (i : ↥T) : (e.symm i).val.val = i.val := by rw [← he, e.apply_symm_apply]
  let HT : ↥T → ℝ := fun i => H (e.symm i)
  let Y (M : Fin d → ℝ) (μ : ↥S → Fin 3) : UnitCube d := fun i =>
    Set.projIcc (0 : ℝ) 1 zero_le_one (M i +
      (if hi : i ∈ T then ((μ (e.symm ⟨i, hi⟩)).val : ℝ) * HT ⟨i, hi⟩ / 2 else 0))
  let P (w : Fin d → ℕ) (M : Fin d → ℝ) : ℝ :=
    ∑ μ : ↥S → Fin 3, (∏ j : ↥S, c (μ j)) * (multiPartial w f (Y M μ) / K)
  have hP (w : Fin d → ℕ) (hw : (∑ i : Fin d, w i) ≤ Nat.ceil s - 1)
      (M : Fin d → ℝ) (hM : ∀ i : Fin d, 0 ≤ M i ∧
        M i + (if hi : i ∈ T then HT ⟨i, hi⟩ else 0) ≤ 1)
      (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
      (hbud : (p : ℝ) * β < s - ((∑ i : Fin d, w i) : ℝ)) :
      |P w M| ≤ (2 : ℝ)^p * ∏ j : ↥S, Real.rpow (H j) β := by
    let E : (↥T → Fin 3) ≃ (↥S → Fin 3) :=
      { toFun := fun μ j => μ (e j)
        invFun := fun μ i => μ (e.symm i)
        left_inv := by intro μ; funext i; simp
        right_inv := by intro μ; funext i; simp }
    have hchild := holder_mixed_centered_rectangle_93d9a5a9 d s (by linarith) f hf w hw T HT
      (fun j => hHpos (e.symm j)) M hM β hβ hβ1 (by rwa [hTp])
    have hwprod : (∏ j : ↥T, Real.rpow (HT j) β) = ∏ j : ↥S, Real.rpow (H j) β := by
      rw [← e.prod_comp (fun j => Real.rpow (HT j) β)]
      simp [HT]
    have hsum : (∑ μ : ↥S → Fin 3, (∏ j : ↥S, c (μ j)) * multiPartial w f (Y M μ)) =
        ∑ μ : ↥T → Fin 3, (∏ j : ↥T, c (μ j)) * multiPartial w f
          (fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (M i +
            (if hi : i ∈ T then ((μ ⟨i, hi⟩).val : ℝ) * HT ⟨i, hi⟩ / 2 else 0))) := by
      rw [← E.sum_comp (fun μ => (∏ j : ↥S, c (μ j)) * multiPartial w f (Y M μ))]
      apply Finset.sum_congr rfl
      intro μ hμ
      change (∏ j : ↥S, c (μ (e j))) * multiPartial w f (Y M (E μ)) = _
      rw [e.prod_comp (fun j => c (μ j))]
      congr 2
      funext i
      simp [Y, E]
    have hun : |∑ μ : ↥S → Fin 3, (∏ j : ↥S, c (μ j)) * multiPartial w f (Y M μ)| ≤
        (2 : ℝ)^p * ∏ j : ↥S, Real.rpow (H j) β := by
      rw [hsum]
      simpa only [hTp, hwprod, c] using hchild
    have hdiv : P w M = (∑ μ : ↥S → Fin 3,
        (∏ j : ↥S, c (μ j)) * multiPartial w f (Y M μ)) / K := by
      simp only [P, Finset.sum_div, mul_div_assoc]
    rw [hdiv, abs_div, abs_of_pos hKpos]
    exact (div_le_self (abs_nonneg _) hK).trans hun
  have hTzero (i : ↥T) : α i.val = 0 := by
    rw [← he' i]
    exact (e.symm i).val.property
  let M (v : TaylorDyadic.Active α → ℝ) (i : Fin d) : ℝ :=
    if hi : 0 < α i then v ⟨i, hi⟩ else L i
  have hM (v : TaylorDyadic.Active α → ℝ)
      (hv : ∀ j : TaylorDyadic.Active α, L j.val ≤ v j ∧ v j ≤ L j.val + h) (i : Fin d) :
      0 ≤ M v i ∧ M v i + (if hi : i ∈ T then HT ⟨i, hi⟩ else 0) ≤ 1 := by
    by_cases hi : 0 < α i
    · have hnt : i ∉ T := fun ht => (Nat.ne_of_gt hi) (hTzero ⟨i, ht⟩)
      have hl := hrect i
      simp only [dif_pos hi] at hl
      simp only [M, dif_pos hi, dif_neg hnt, add_zero]
      exact ⟨hl.1.trans (hv ⟨i,hi⟩).1, (hv ⟨i,hi⟩).2.trans hl.2⟩
    · let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
      have hl := hrect i
      simp only [dif_neg hi] at hl
      change 0 ≤ L i ∧ L i + (if hj : j ∈ S then H ⟨j,hj⟩ else 0) ≤ 1 at hl
      by_cases hj : j ∈ S
      · have ht : i ∈ T := (e ⟨j,hj⟩).property
        have heq : e.symm (⟨i,ht⟩ : ↥T) = (⟨j,hj⟩ : ↥S) := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact Subtype.ext rfl
        simpa only [M, dif_neg hi, dif_pos ht, HT, heq, dif_pos hj] using hl
      · have ht : i ∉ T := by
          intro ht
          have heq : (e.symm (⟨i,ht⟩ : ↥T)).val = j := Subtype.ext (he' ⟨i,ht⟩)
          exact hj (heq ▸ (e.symm (⟨i,ht⟩ : ↥T)).property)
        simpa only [M, dif_neg hi, dif_neg ht, dif_neg hj] using hl
  let vν (ν : TaylorDyadic.Active α → Fin 2) (j : TaylorDyadic.Active α) : ℝ :=
    L j.val + ((ν j).val : ℝ) * h
  have hvν (ν : TaylorDyadic.Active α → Fin 2) (j : TaylorDyadic.Active α) :
      L j.val ≤ vν ν j ∧ vν ν j ≤ L j.val + h := by
    have hn : ((ν j).val : ℝ) ≤ 1 := by exact_mod_cast (show (ν j).val ≤ 1 by omega)
    dsimp [vν]
    constructor
    · linarith [mul_nonneg (show 0 ≤ ((ν j).val : ℝ) by positivity) hhpos.le]
    · linarith [mul_le_mul_of_nonneg_right hn hhpos.le]
  have hY (ν : TaylorDyadic.Active α → Fin 2) (μ : ↥S → Fin 3) : Y (M (vν ν)) μ = x ν μ := by
    funext i
    by_cases hi : 0 < α i
    · have ht : i ∉ T := fun ht => (Nat.ne_of_gt hi) (hTzero ⟨i, ht⟩)
      simp [Y, M, vν, x, hi, ht]
    · let j : TaylorDyadic.Inactive α := ⟨i, Nat.eq_zero_of_not_pos hi⟩
      by_cases hj : j ∈ S
      · have ht : i ∈ T := (e ⟨j,hj⟩).property
        have heq : e.symm (⟨i,ht⟩ : ↥T) = (⟨j,hj⟩ : ↥S) := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact Subtype.ext rfl
        simp [Y, M, x, hi, ht, HT, heq, ← show j = ⟨i, Nat.eq_zero_of_not_pos hi⟩ from rfl, hj]
      · have ht : i ∉ T := by
          intro ht
          have heq : (e.symm (⟨i,ht⟩ : ↥T)).val = j := Subtype.ext (he' ⟨i,ht⟩)
          exact hj (heq ▸ (e.symm (⟨i,ht⟩ : ↥T)).property)
        simp [Y, M, x, hi, ht, ← show j = ⟨i, Nat.eq_zero_of_not_pos hi⟩ from rfl, hj]
  have hD : D = ∑ ν : TaylorDyadic.Active α → Fin 2,
      (-1 : ℝ) ^ (∑ i : TaylorDyadic.Active α, (η.val i).val * (ν i).val) * P α (M (vν ν)) := by
    dsimp only [D, P, g, K]
    apply Finset.sum_congr rfl
    intro ν hν
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ hμ
    rw [hY, mul_assoc]
  have halloc (m : ℕ) (hm : m ≤ Nat.ceil s - 1)
      (ha : 0 ≤ (m : ℝ) - 1 - (q : ℝ) / 2) :
      ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ (p : ℝ) * β < s - (m : ℝ) ∧
        β ≤ b ∧ (p : ℝ) * (b - β) ≤ (m : ℝ) - 1 - (q : ℝ) / 2 := by
    let a : ℝ := (m : ℝ) - 1 - (q : ℝ) / 2
    have hms : (m : ℝ) < s := (by exact_mod_cast hm : (m : ℝ) ≤ _).trans_lt hu_s
    by_cases hp : p = 0
    · refine ⟨0, le_rfl, by norm_num, ?_, hbpos.le, ?_⟩
      · simp; linarith
      · simpa [hp] using ha
    · have hpR : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp)
      by_cases h : (p : ℝ) * b ≤ a
      · exact ⟨0, le_rfl, by norm_num, by simp; linarith, hbpos.le, by simpa using h⟩
      · let β := b - a / (p : ℝ)
        have hbβ : β ≤ b := sub_le_self _ (div_nonneg ha hpR.le)
        have hmul : (p : ℝ) * (a / (p : ℝ)) = a := by field_simp
        have hβmul : (p : ℝ) * β = (p : ℝ) * b - a := by rw [show β = b - a / (p : ℝ) from rfl, mul_sub, hmul]
        refine ⟨β, ?_, hbβ.trans_lt hb1, ?_, hbβ, ?_⟩
        · exact (nonneg_of_mul_nonneg_right (by rw [hβmul]; linarith) hpR)
        · rw [hβmul]; dsimp [a]; linarith
        · rw [mul_sub, hβmul]; dsimp [a]; linarith
  have hscale (a β : ℝ) (hβ : β ≤ b) (ha : (p : ℝ) * (b - β) ≤ a) :
      Real.rpow h a * (∏ j : ↥S, Real.rpow (H j) β) ≤ ∏ j : ↥S, Real.rpow (H j) b := by
    have hbound : Real.rpow h a ≤ ∏ j : ↥S, Real.rpow (H j) (b - β) := calc
      _ ≤ Real.rpow h ((p : ℝ) * (b - β)) := Real.rpow_le_rpow_of_exponent_ge hhpos hhle ha
      _ = ∏ _j : ↥S, Real.rpow h (b - β) := by
        change h ^ ((p : ℝ) * (b - β)) = _
        rw [mul_comm, Real.rpow_mul hhpos.le, Real.rpow_natCast, Finset.prod_const]
        simp [p]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hhpos.le _)
        (fun j _ => Real.rpow_le_rpow hhpos.le (hH j).1 (sub_nonneg.mpr hβ))
    calc
      _ ≤ (∏ j : ↥S, Real.rpow (H j) (b - β)) * (∏ j : ↥S, Real.rpow (H j) β) := by
        exact mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hHpos j).le _)
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j hj
        change (H j) ^ (b - β) * (H j) ^ β = (H j) ^ b
        rw [← Real.rpow_add (hHpos j)]
        congr 1
        ring
  have hfinish (a β : ℝ) (hβ : β ≤ b) (ha : (p : ℝ) * (b - β) ≤ a)
      (hbnd : Real.rpow h a * |D| ≤ (2 : ℝ)^(q+p) * (Real.rpow h a * ∏ j : ↥S, Real.rpow (H j) β)) :
      Real.rpow h a * |D| ≤ (2 : ℝ)^d * ∏ j : ↥S, Real.rpow (H j) b := by
    exact hbnd.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hqp) (hscale a β hβ ha)
      (mul_nonneg (Real.rpow_nonneg hhpos.le _) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hHpos j).le _))
      (by positivity))
  by_cases hr1 : r = 1
  · have hq1 : q = 1 := by omega
    have hqu : Fintype.card (TaylorDyadic.Active α) = 1 := hq1
    obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hqu
    have hα1 : α j₀.val = 1 := by
      have hle : α j₀.val ≤ r := Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ _)
      have hp := j₀.property
      omega
    have hη : η.val j₀ = 1 := η.property j₀ hα1
    let i₀ : Fin d := j₀.val
    let w : Fin d → ℕ := fun i => α i + if i = i₀ then 1 else 0
    have hw : (∑ i : Fin d, w i) = 2 := by
      simp [w, Finset.sum_add_distrib, show (∑ i, α i) = 1 from hr1]
    let B (k : Fin d → ℕ) (t : ℝ) : ℝ := P k (M (fun _ => t))
    have hi₀ : 0 < α i₀ := j₀.property
    have ht₀ : i₀ ∉ T := fun ht => (Nat.ne_of_gt hi₀) (hTzero ⟨i₀, ht⟩)
    have hzero (i : Fin d) (hi : i ≠ i₀) : ¬ 0 < α i := by
      intro hp
      exact hi (congrArg (fun j : TaylorDyadic.Active α => j.val) (hj₀ ⟨i,hp⟩))
    have hends : 0 ≤ L i₀ ∧ L i₀ + h ≤ 1 := by
      have h := hrect i₀
      simpa only [dif_pos hi₀] using h
    have hval (μ : ↥S → Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        Y (M (fun _ => t)) μ i₀ = ⟨t, ht⟩ := by
      simp only [Y, M, dif_pos hi₀, dif_neg ht₀, add_zero]
      exact Set.projIcc_of_mem zero_le_one ht
    have hslice (μ : ↥S → Fin 3) (t u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        multiPartial α f (Y (M (fun _ => u)) μ) =
          coordSlice (multiPartial α f) i₀ (Y (M (fun _ => t)) μ) u := by
      simp only [coordSlice, dif_pos hu]
      congr 1
      funext i
      by_cases hi : i = i₀
      · subst i
        simp only [Function.update_self, hval μ u hu]
      · simp [Function.update, hi, Y, M, hzero i hi]
    have hB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivWithinAt (B α) (B w t) (Set.Icc (0 : ℝ) 1) t := by
      dsimp only [B, P]
      apply HasDerivWithinAt.fun_sum
      intro μ hμ
      let z := Y (M (fun _ => t)) μ
      have hz : (z i₀ : ℝ) = t := congrArg Subtype.val (hval μ t ht)
      have hd := holder_class_coordinate_derivative_74060bf5 d s (by linarith) f hf α
        (show (∑ i, α i) < Nat.ceil s - 1 by change r < _; omega) i₀ z
      rw [hz] at hd
      have hd' : HasDerivWithinAt (fun u => multiPartial α f (Y (M (fun _ => u)) μ))
          (multiPartial w f z) (Set.Icc (0 : ℝ) 1) t := hd.congr (hslice μ t) (hslice μ t t ht)
      exact (hd'.div_const K).const_mul (∏ j : ↥S, c (μ j))
    let E₂ : Fin 2 ≃ (TaylorDyadic.Active α → Fin 2) :=
      { toFun := fun k _ => k
        invFun := fun ν => ν j₀
        left_inv := fun _ => rfl
        right_inv := by intro ν; funext j; change ν j₀ = ν j; rw [hj₀ j] }
    have hpar (k : Fin 2) : (∑ j : TaylorDyadic.Active α, (η.val j).val * k.val) = k.val := by
      rw [Finset.sum_eq_single j₀]
      · simp [hη]
      · intro j hj hne
        exact (hne (hj₀ j)).elim
      · simp
    have hD' : D = B α (L i₀) - B α (L i₀ + h) := by
      rw [hD, ← E₂.sum_comp, Fin.sum_univ_two]
      change (-1 : ℝ) ^ (∑ j : TaylorDyadic.Active α, (η.val j).val * (0 : Fin 2).val) * P α (M (vν (fun _ => 0))) +
        (-1 : ℝ) ^ (∑ j : TaylorDyadic.Active α, (η.val j).val * (1 : Fin 2).val) * P α (M (vν (fun _ => 1))) = _
      rw [hpar, hpar]
      have heq (k : Fin 2) : vν (fun _ => k) = fun _ => L i₀ + (k.val : ℝ) * h := by
        funext j
        rw [hj₀ j]
      rw [heq, heq]
      norm_num [B, sub_eq_add_neg]
    have hsub : Set.Icc (L i₀) (L i₀ + h) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨hends.1.trans ht.1, ht.2.trans hends.2⟩
    obtain ⟨t, ht, hSlope⟩ := exists_hasDerivAt_eq_slope (B α) (B w)
      (show L i₀ < L i₀ + h by linarith)
      (fun t ht => (hB t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht => (hB t ⟨hends.1.trans ht.1.le, ht.2.le.trans hends.2⟩).hasDerivAt
        (Icc_mem_nhds (hends.1.trans_lt ht.1) (ht.2.trans_le hends.2)))
    have habs : |D| = h * |B w t| := by
      have hlen : L i₀ + h - L i₀ = h := by ring
      rw [hlen] at hSlope
      have ht' := (eq_div_iff hhpos.ne').mp hSlope
      rw [hD', abs_sub_comm, ← ht', abs_mul, abs_of_pos hhpos, mul_comm]
    obtain ⟨β, hβ, hβ1, hbud, hβb, hβa⟩ := halloc 2 hu2 (by rw [hq1]; norm_num)
    have hBt : |B w t| ≤ (2 : ℝ)^p * ∏ j : ↥S, Real.rpow (H j) β := by
      refine hP w (by rw [hw]; exact hu2) (M (fun _ => t)) (hM (fun _ => t) ?_) β hβ hβ1 ?_
      · intro j
        rw [hj₀ j]
        exact ⟨ht.1.le, ht.2.le⟩
      · have hwR : (∑ i : Fin d, (w i : ℝ)) = (2 : ℝ) := by exact_mod_cast hw
        rw [hwR]
        exact hbud
    have hpow : Real.rpow h (-(1/2 : ℝ)) * h = Real.rpow h (1/2 : ℝ) := calc
      _ = h ^ (-(1/2 : ℝ)) * h ^ (1 : ℝ) := by rw [Real.rpow_one]; rfl
      _ = h ^ (-(1/2 : ℝ) + 1) := (Real.rpow_add hhpos _ _).symm
      _ = _ := by norm_num
    have hexp : (r : ℝ) - 1 - (q : ℝ) / 2 = -(1/2 : ℝ) := by rw [hr1, hq1]; norm_num
    have hβa' : (p : ℝ) * (b - β) ≤ 1/2 := by rw [hq1] at hβa; norm_num at hβa ⊢; linarith
    change Real.rpow h ((r : ℝ) - 1 - (q : ℝ) / 2) * |D| ≤ _ * ∏ j : ↥S, Real.rpow (H j) b
    rw [hexp, habs, ← mul_assoc, hpow]
    calc
      _ ≤ Real.rpow h (1/2 : ℝ) * ((2 : ℝ)^p * ∏ j : ↥S, Real.rpow (H j) β) :=
        mul_le_mul_of_nonneg_left hBt (Real.rpow_nonneg hhpos.le _)
      _ = (2 : ℝ)^p * (Real.rpow h (1/2 : ℝ) * ∏ j : ↥S, Real.rpow (H j) β) := by ring
      _ ≤ (2 : ℝ)^d * ∏ j : ↥S, Real.rpow (H j) b := by
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (show p ≤ d by omega)) (hscale _ _ hβb hβa')
          (mul_nonneg (Real.rpow_nonneg hhpos.le _) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hHpos j).le _))
          (by positivity)
  · have hr2 : 2 ≤ r := by omega
    have hqrR : (q : ℝ) ≤ r := by exact_mod_cast hqr
    have hr2R : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    let a : ℝ := (r : ℝ) - 1 - (q : ℝ) / 2
    have ha : 0 ≤ a := by dsimp [a]; linarith
    obtain ⟨β, hβ, hβ1, hbud, hβb, hβa⟩ := halloc r hr_u ha
    have hsum : |D| ≤ (2 : ℝ)^(q+p) * ∏ j : ↥S, Real.rpow (H j) β := by
      rw [hD]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ν : TaylorDyadic.Active α → Fin 2, ((2 : ℝ)^p * ∏ j : ↥S, Real.rpow (H j) β) := by
          apply Finset.sum_le_sum
          intro ν hν
          simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
            hP α hr_u (M (vν ν)) (hM (vν ν) (hvν ν)) β hβ hβ1 (by simpa [r] using hbud)
        _ = _ := by
          rw [Finset.sum_const]
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, q]
          ring
    change Real.rpow h a * |D| ≤ (2 : ℝ)^d * ∏ j : ↥S, Real.rpow (H j) b
    apply hfinish a β hβb hβa
    calc
      _ ≤ Real.rpow h a * ((2 : ℝ)^(q+p) * ∏ j : ↥S, Real.rpow (H j) β) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hhpos.le _)
      _ = _ := by ring
  /- @proof-region region.target-node.session.a89fe16e715f0e0b end -/

end

end Statlib.Imported
