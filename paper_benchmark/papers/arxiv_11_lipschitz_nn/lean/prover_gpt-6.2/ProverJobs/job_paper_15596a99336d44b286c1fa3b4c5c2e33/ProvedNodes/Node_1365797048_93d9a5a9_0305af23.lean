import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1202297361_74060bf5_a290e230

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
theorem holder_mixed_centered_rectangle_93d9a5a9 : ∀ (d : ℕ) (s : ℝ) (hs : 0 < s)
    (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s 1)
    (w : Fin d → ℕ) (hw : (∑ i : Fin d, w i) ≤ Nat.ceil s - 1)
    (T : Finset (Fin d)) (H : T → ℝ) (hH : ∀ j : T, 0 < H j)
    (L : Fin d → ℝ)
    (hrect : ∀ i : Fin d, 0 ≤ L i ∧
      L i + (if hi : i ∈ T then H ⟨i, hi⟩ else 0) ≤ 1)
    (beta : ℝ) (hbeta_nonneg : 0 ≤ beta) (hbeta_lt : beta < 1)
    (hbudget : (T.card : ℝ) * beta < s - ((∑ i : Fin d, w i) : ℝ)),
    let sample : (T → Fin 3) → UnitCube d := fun mu i =>
      Set.projIcc (0 : ℝ) 1 zero_le_one
        (L i + (if hi : i ∈ T then ((mu ⟨i, hi⟩).val : ℝ) * H ⟨i, hi⟩ / 2 else 0))
    let c : Fin 3 → ℝ := fun b => if b = 1 then 1 else -1 / 2
    |∑ mu : T → Fin 3, (∏ j : T, c (mu j)) * multiPartial w f (sample mu)| ≤
      (2 : ℝ) ^ T.card * (∏ j : T, Real.rpow (H j) beta) := by
  /- @proof-region region.target-node.session.0f9e4f779f0cc08e begin -/
  classical
  intro d s hs f hf
  let u := Nat.ceil s - 1
  let order (w : Fin d → ℕ) := ∑ i, w i
  have hbound (w : Fin d → ℕ) (hw : order w ≤ u) (x : UnitCube d) :
      |multiPartial w f x| ≤ 1 := (hf.1 w hw).2 x
  let inc (w : Fin d → ℕ) (i : Fin d) (j : Fin d) := w j + if j = i then 1 else 0
  have hinc (w : Fin d → ℕ) (i : Fin d) : order (inc w i) = order w + 1 := by
    simp [order, inc, Finset.sum_add_distrib]
  have hsceil : s ≤ (u : ℝ) + 1 := by
    have he : u + 1 = Nat.ceil s := by
      have hp := Nat.ceil_pos.mpr hs
      dsimp [u]
      omega
    have he' : (u : ℝ) + 1 = (Nat.ceil s : ℝ) := by exact_mod_cast he
    rw [he']
    exact Nat.le_ceil s
  let I := Set.Icc (0 : ℝ) 1
  have hderiv (w : Fin d → ℕ) (hw : order w < u) (i : Fin d) (x : UnitCube d)
      (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (coordSlice (multiPartial w f) i x)
        (multiPartial (inc w i) f (Function.update x i ⟨t, ht⟩)) I t := by
    have hd := holder_class_coordinate_derivative_74060bf5 d s hs f hf w hw i
      (Function.update x i ⟨t, ht⟩)
    have he : ((Function.update x i ⟨t, ht⟩ i : I) : ℝ) = t := by simp
    rw [he] at hd
    have hEq : ∀ z ∈ I, coordSlice (multiPartial w f) i x z =
        coordSlice (multiPartial w f) i (Function.update x i ⟨t, ht⟩) z := by
      intro z hz
      simp [coordSlice, show z ∈ Set.Icc (0 : ℝ) 1 from hz, Function.update_idem]
    exact hd.congr hEq (hEq t ht)
  have hdist (i : Fin d) (x : UnitCube d) (a b : I) :
      cubeDist (Function.update x i a) (Function.update x i b) = |(a : ℝ) - b| := by
    unfold cubeDist
    rw [Finset.sum_eq_single i]
    · simp [Real.sqrt_sq_eq_abs]
    · intro j _ hj
      simp [Function.update, hj]
    · simp
  have hslice (w : Fin d → ℕ) (hw : order w ≤ u) (i : Fin d) (x : UnitCube d)
      (a b : I) (tau : ℝ) (htau : tau ≤ 1) (hbudget : tau < s - (order w : ℝ)) :
      |multiPartial w f (Function.update x i a) - multiPartial w f (Function.update x i b)| ≤
        |(a : ℝ) - b| ^ tau := by
    by_cases hab : a = b
    · subst b
      simp only [sub_self, abs_zero]
      positivity
    have hab' : (a : ℝ) ≠ (b : ℝ) := fun h => hab (Subtype.ext h)
    have hp : 0 < |(a : ℝ) - b| := abs_pos.mpr (sub_ne_zero.mpr hab')
    have hle : |(a : ℝ) - b| ≤ 1 := abs_le.mpr ⟨by linarith [a.2.1, b.2.2],
      by linarith [a.2.2, b.2.1]⟩
    rcases lt_or_eq_of_le hw with hlt | he
    · let g' (t : ℝ) := if ht : t ∈ I then
          multiPartial (inc w i) f (Function.update x i ⟨t, ht⟩) else 0
      have hderivbound : ∀ t ∈ I, ‖g' t‖ ≤ 1 := by
        intro t ht
        simp only [g', dif_pos ht, Real.norm_eq_abs]
        apply hbound
        rw [hinc]
        omega
      have hd : ∀ t ∈ I, HasDerivWithinAt (coordSlice (multiPartial w f) i x) (g' t) I t := by
        intro t ht
        simpa only [g', dif_pos ht] using hderiv w hlt i x t ht
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hd hderivbound (convex_Icc _ _) b.2 a.2
      have hh' : |multiPartial w f (Function.update x i a) -
          multiPartial w f (Function.update x i b)| ≤ |(a : ℝ) - b| := by
        simpa [Real.norm_eq_abs, coordSlice, a.2, b.2] using hh
      exact hh'.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hp hle htau)
    · have hne : Function.update x i a ≠ Function.update x i b := by
        intro h
        apply hab
        simpa using congrFun h i
      have hh := hf.2 w he _ _ hne
      rw [hdist] at hh
      have hh' := (div_le_iff₀ (Real.rpow_pos_of_pos hp (s - (u : ℝ)))).mp hh
      rw [one_mul] at hh'
      apply hh'.trans
      exact Real.rpow_le_rpow_of_exponent_ge hp hle (by simpa [he] using hbudget.le)
  let c : Fin 3 → ℝ := fun b => if b = 1 then 1 else -1 / 2
  let point (T : Finset (Fin d)) (H : T → ℝ) (L : Fin d → ℝ) (mu : T → Fin 3) :
      UnitCube d := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one
        (L i + if hi : i ∈ T then (mu ⟨i, hi⟩).val * H ⟨i, hi⟩ / 2 else 0)
  let weight (T : Finset (Fin d)) (mu : T → Fin 3) := ∏ j : T, c (mu j)
  let tensor (w : Fin d → ℕ) (T : Finset (Fin d)) (H : T → ℝ) (L : Fin d → ℝ) :=
    ∑ mu : T → Fin 3, weight T mu * multiPartial w f (point T H L mu)
  have hc : (∑ b : Fin 3, |c b|) = 2 := by
    rw [Fin.sum_univ_three]
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [c, h21]
  have hweight (T : Finset (Fin d)) : (∑ mu : T → Fin 3, |weight T mu|) = (2 : ℝ)^T.card := by
    have he := Finset.sum_prod_piFinset (ι := T) (Finset.univ : Finset (Fin 3))
      (fun _ b => |c b|)
    rw [Fintype.piFinset_univ] at he
    simpa [weight, Finset.abs_prod, hc, Fintype.card_coe] using he
  have hpoint (T : Finset (Fin d)) (H : T → ℝ) (hH : ∀ j, 0 < H j)
      (L : Fin d → ℝ)
      (hrect : ∀ i, 0 ≤ L i ∧ L i + (if hi : i ∈ T then H ⟨i, hi⟩ else 0) ≤ 1)
      (mu : T → Fin 3) (i : Fin d) :
      (point T H L mu i : ℝ) = L i +
        (if hi : i ∈ T then (mu ⟨i, hi⟩).val * H ⟨i, hi⟩ / 2 else 0) := by
    dsimp only [point]
    rw [Set.projIcc_of_mem]
    by_cases hi : i ∈ T
    · simp only [dif_pos hi]
      have h := hH ⟨i, hi⟩
      have hn : (mu ⟨i, hi⟩).val ≤ 2 := by have := (mu ⟨i, hi⟩).isLt; omega
      have hn' : ((mu ⟨i, hi⟩).val : ℝ) ≤ 2 := by exact_mod_cast hn
      have hz : 0 ≤ ((mu ⟨i, hi⟩).val : ℝ) := by positivity
      have hr := (hrect i).2
      rw [dif_pos hi] at hr
      exact ⟨by nlinarith [(hrect i).1, mul_nonneg hz h.le],
        by nlinarith [mul_le_mul_of_nonneg_right hn' h.le]⟩
    · have hr := (hrect i).2
      rw [dif_neg hi, add_zero] at hr
      simpa [hi] using (show L i ∈ I from ⟨(hrect i).1, hr⟩)
  have hraw (w : Fin d → ℕ) (hw : order w ≤ u) (T : Finset (Fin d))
      (H : T → ℝ) (L : Fin d → ℝ) : |tensor w T H L| ≤ (2 : ℝ)^T.card := by
    unfold tensor
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hweight T]
    apply Finset.sum_le_sum
    intro mu _
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound w hw (point T H L mu)) (abs_nonneg _)
  have hcenter (A : Fin 3 → ℝ) (C : ℝ)
      (h0 : |A 1 - A 0| ≤ C) (h2 : |A 1 - A 2| ≤ C) :
      |∑ b, c b * A b| ≤ C := by
    rw [Fin.sum_univ_three]
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [c, if_neg h21, if_neg h01, if_pos rfl, one_mul]
    obtain ⟨h0l, h0u⟩ := abs_le.mp h0
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have splitProd (T : Finset (Fin d)) (i : Fin d) (hi : i ∈ T) (g : T → ℝ) :
      (∏ j : T, g j) = g ⟨i, hi⟩ * ∏ j : T.erase i, g ⟨j.val, (Finset.mem_erase.mp j.2).2⟩ := by
    let G : Fin d → ℝ := fun j => if hj : j ∈ T then g ⟨j, hj⟩ else 1
    have hG : ∀ j : T, G j = g j := fun j => dif_pos j.2
    have hG' : ∀ j : T.erase i, G j = g ⟨j.val, (Finset.mem_erase.mp j.2).2⟩ :=
      fun j => dif_pos (Finset.mem_erase.mp j.2).2
    simp only [← hG, ← hG', Finset.prod_coe_sort, ← Finset.prod_erase_mul T G hi, mul_comm]
  let split (T : Finset (Fin d)) (i : Fin d) (hi : i ∈ T) :
      (T → Fin 3) ≃ (Fin 3 × (T.erase i → Fin 3)) :=
    { toFun := fun mu => (mu ⟨i, hi⟩, fun j => mu ⟨j.val, (Finset.mem_erase.mp j.2).2⟩)
      invFun := fun p j => if h : j.val = i then p.1 else p.2 ⟨j.val, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
      left_inv := by
        intro mu
        funext j
        by_cases hj : j.val = i
        · simp only [dif_pos hj]
          congr 1
          exact Subtype.ext hj.symm
        · simp only [dif_neg hj]
      right_inv := by
        intro p
        apply Prod.ext
        · simp
        · funext j
          have hj := (Finset.mem_erase.mp j.2).1
          simp [hj] }
  have aux : ∀ (w : Fin d → ℕ), order w ≤ u → ∀ (T : Finset (Fin d)) (H : T → ℝ),
      (∀ j, 0 < H j) → ∀ (L : Fin d → ℝ),
      (∀ i, 0 ≤ L i ∧ L i + (if hi : i ∈ T then H ⟨i, hi⟩ else 0) ≤ 1) →
      ∀ beta : ℝ, 0 ≤ beta → beta < 1 → (T.card : ℝ) * beta < s - (order w : ℝ) →
      |tensor w T H L| ≤ (2 : ℝ) ^ T.card * ∏ j : T, (H j) ^ beta := by
    suffices main : ∀ n : ℕ, ∀ (w : Fin d → ℕ), order w ≤ u →
        ∀ (T : Finset (Fin d)), T.card = n → ∀ (H : T → ℝ),
        (∀ j, 0 < H j) → ∀ (L : Fin d → ℝ),
        (∀ i, 0 ≤ L i ∧ L i + (if hi : i ∈ T then H ⟨i, hi⟩ else 0) ≤ 1) →
        ∀ beta : ℝ, 0 ≤ beta → beta < 1 → (T.card : ℝ) * beta < s - (order w : ℝ) →
        |tensor w T H L| ≤ (2 : ℝ) ^ T.card * ∏ j : T, (H j) ^ beta by
      intro w hw T
      exact main T.card w hw T rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw T hn H hH L hrect beta hb hb' hbudget
      by_cases hT : T = ∅
      · subst T
        simpa using hraw w hw ∅ H L
      have hne : (Finset.univ : Finset T).Nonempty := by
        have hpos : 0 < T.card := Nat.pos_of_ne_zero (fun h => hT (Finset.card_eq_zero.mp h))
        apply Finset.card_pos.mp
        simpa [Fintype.card_coe] using hpos
      obtain ⟨j0, _, hmin⟩ := Finset.exists_min_image Finset.univ H hne
      let i : Fin d := j0.val
      have hi : i ∈ T := j0.2
      let S := T.erase i
      let H' (j : S) := H ⟨j.val, (Finset.mem_erase.mp j.2).2⟩
      let W := H j0
      have hW : 0 < W := hH j0
      have hH' : ∀ j, 0 < H' j := fun j => hH _
      have hmin' : ∀ j, W ≤ H' j := fun j => hmin _ (Finset.mem_univ _)
      have hcard : S.card + 1 = T.card := by
        dsimp [S]
        rw [Finset.card_erase_of_mem hi]
        have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨i, hi⟩)
        omega
      have hcardR : (S.card : ℝ) + 1 = (T.card : ℝ) := by exact_mod_cast hcard
      have hrecti : L i + W ≤ 1 := by simpa only [dif_pos hi] using (hrect i).2
      let L' (t : ℝ) := Function.update L i t
      have hrect' (t : ℝ) (ht : t ∈ I) (k : Fin d) :
          0 ≤ L' t k ∧ L' t k + (if hk : k ∈ S then H' ⟨k, hk⟩ else 0) ≤ 1 := by
        by_cases hk : k = i
        · subst k
          simpa [L', S] using ht
        · have hm : k ∈ S ↔ k ∈ T := by simp [S, hk]
          by_cases hkt : k ∈ T
          · have hks := hm.mpr hkt
            simpa only [L', Function.update_of_ne hk, dif_pos hks, dif_pos hkt, H'] using hrect k
          · have hks : k ∉ S := fun h => hkt (hm.mp h)
            simpa only [L', Function.update_of_ne hk, dif_neg hks, dif_neg hkt] using hrect k
      let a (b : Fin 3) : ℝ := L i + (b.val : ℝ) * W / 2
      have ha (b : Fin 3) : a b ∈ I := by
        have he := hpoint T H hH L hrect (fun _ => b) i
        simp only [dif_pos hi] at he
        rw [show a b = (point T H L (fun _ => b) i : ℝ) from he.symm]
        exact (point T H L (fun _ => b) i).2
      have haDiff (b : Fin 3) : |a 1 - a b| ≤ W := by
        have hb0 : (0 : ℝ) ≤ b.val := by positivity
        have hb2n : b.val ≤ 2 := by have := b.isLt; omega
        have hb2 : (b.val : ℝ) ≤ 2 := by exact_mod_cast hb2n
        have hv : (1 : Fin 3).val = 1 := rfl
        simp only [a, hv, Nat.cast_one]
        exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right hb2 hW.le],
          by nlinarith [mul_nonneg hb0 hW.le]⟩
      let e := split T i hi
      have hpoints (t : ℝ) (ht : t ∈ I) (mu : S → Fin 3) :
          point S H' (L' t) mu = Function.update (point S H' L mu) i ⟨t, ht⟩ := by
        funext k
        apply Subtype.ext
        rw [hpoint S H' hH' (L' t) (hrect' t ht)]
        by_cases hk : k = i
        · subst k
          simp [L', S]
        · rw [Function.update_of_ne hk, hpoint S H' hH' L (hrect' (L i) (by
              exact ⟨(hrect i).1, by linarith⟩) |> fun hh k => by
                simpa [L'] using hh k)]
          simp [L', Function.update_of_ne hk]
      have hpt_split (mu : T → Fin 3) :
          point T H L mu = point S H' (L' (a (e mu).1)) (e mu).2 := by
        funext k
        apply Subtype.ext
        rw [hpoint T H hH L hrect, hpoint S H' hH' _ (hrect' _ (ha _))]
        by_cases hk : k = i
        · subst k
          simp [e, split, a, L', S, hi, W, i]
        · have hm : k ∈ S ↔ k ∈ T := by simp [S, hk]
          by_cases hkt : k ∈ T
          · have hks := hm.mpr hkt
            simp only [dif_pos hkt, dif_pos hks, L', Function.update_of_ne hk]
            rfl
          · have hks : k ∉ S := fun h => hkt (hm.mp h)
            simp [hkt, hks, L', Function.update_of_ne hk]
      have hsplit : tensor w T H L = ∑ b : Fin 3, c b * tensor w S H' (L' (a b)) := by
        calc
          tensor w T H L = ∑ p : Fin 3 × (S → Fin 3),
              c p.1 * (weight S p.2 * multiPartial w f (point S H' (L' (a p.1)) p.2)) := by
            unfold tensor
            apply Fintype.sum_equiv e
            intro mu
            rw [hpt_split mu]
            simp only [weight]
            rw [splitProd T i hi]
            exact mul_assoc _ _ _
          _ = _ := by rw [Fintype.sum_prod_type]; simp [tensor, Finset.mul_sum]
      have hprod (gamma : ℝ) (hg : 0 ≤ gamma) :
          W ^ ((S.card : ℝ) * gamma) ≤ ∏ j : S, H' j ^ gamma := by
        calc
          _ = (W ^ gamma) ^ S.card := by
            rw [mul_comm, Real.rpow_mul hW.le, Real.rpow_natCast]
          _ = ∏ _ : S, W ^ gamma := by simp [Fintype.card_coe]
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hW.le _)
            (fun j _ => Real.rpow_le_rpow hW.le (hmin' j) hg)
      have hprodT : (∏ j : T, H j ^ beta) = W ^ beta * ∏ j : S, H' j ^ beta :=
        splitProd T i hi (fun j => H j ^ beta)
      have htwo : (2 : ℝ) ^ S.card ≤ 2 ^ T.card := by
        rw [← hcard, pow_succ]
        have hnon : 0 ≤ (2 : ℝ)^S.card := by positivity
        linarith
      let tau := (T.card : ℝ) * beta
      by_cases hsmall : tau ≤ 1
      · have htau : 0 ≤ tau := by dsimp [tau]; positivity
        have hdiff (b : Fin 3) :
            |tensor w S H' (L' (a 1)) - tensor w S H' (L' (a b))| ≤
              (2 : ℝ)^S.card * W ^ tau := by
          simp only [tensor, ← Finset.sum_sub_distrib, ← mul_sub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← hweight S, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro mu _
          rw [abs_mul, hpoints _ (ha 1), hpoints _ (ha b)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (hslice w hw i (point S H' L mu) ⟨a 1, ha 1⟩ ⟨a b, ha b⟩
            tau hsmall hbudget).trans (Real.rpow_le_rpow (abs_nonneg _) (haDiff b) htau)
        rw [hsplit]
        refine (hcenter _ _ (hdiff 0) (hdiff 2)).trans ?_
        have hWprod : W ^ tau ≤ ∏ j : T, H j ^ beta := by
          rw [hprodT, show tau = beta + (S.card : ℝ) * beta by
            dsimp [tau]; rw [← hcardR]; ring, Real.rpow_add hW]
          exact mul_le_mul_of_nonneg_left (hprod beta hb) (Real.rpow_nonneg hW.le _)
        exact mul_le_mul htwo hWprod (Real.rpow_nonneg hW.le _) (by positivity)
      · have htau : 1 < tau := lt_of_not_ge hsmall
        have hlt : order w < u := by
          by_contra! h
          have h' : (u : ℝ) ≤ (order w : ℝ) := by exact_mod_cast h
          have hbgt : tau < s - (order w : ℝ) := hbudget
          linarith
        have hwi : order (inc w i) ≤ u := by rw [hinc]; omega
        have hp : 0 < (S.card : ℝ) := by
          by_contra! h
          have hz : (S.card : ℝ) = 0 := le_antisymm h (by positivity)
          have ht : (T.card : ℝ) = 1 := by linarith
          have ht' : tau = beta := by simp [tau, ht]
          linarith
        let gamma := (tau - 1) / (S.card : ℝ)
        have hg : 0 ≤ gamma := div_nonneg (by linarith) hp.le
        have heq : (S.card : ℝ) * gamma = tau - 1 := by
          dsimp [gamma]
          field_simp
        have hgamma : gamma ≤ beta := by
          have hcalc : tau = (S.card : ℝ) * beta + beta := by
            dsimp [tau]; rw [← hcardR]; ring
          by_contra! hh
          have hh' := mul_lt_mul_of_pos_left hh hp
          linarith
        have hbudget' : (S.card : ℝ) * gamma < s - (order (inc w i) : ℝ) := by
          rw [heq, hinc, Nat.cast_add, Nat.cast_one]
          have h : tau < s - (order w : ℝ) := hbudget
          linarith
        let A (v : Fin d → ℕ) (t : ℝ) := tensor v S H' (L' t)
        let C := (2 : ℝ)^S.card * ∏ j : S, H' j ^ gamma
        have hC : 0 ≤ C := by
          dsimp [C]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH' j).le _)
        have hAbound : ∀ t ∈ I, ‖A (inc w i) t‖ ≤ C := by
          intro t ht
          rw [Real.norm_eq_abs]
          exact ih S.card (by omega) (inc w i) hwi S rfl H' hH' (L' t) (hrect' t ht)
            gamma hg (hgamma.trans_lt hb') hbudget'
        have hAderiv : ∀ t ∈ I, HasDerivWithinAt (A w) (A (inc w i) t) I t := by
          intro t ht
          simp only [A, tensor]
          apply HasDerivWithinAt.fun_sum
          intro mu _
          have hd := hderiv w hlt i (point S H' L mu) t ht
          rw [← hpoints t ht mu] at hd
          have hgEq : ∀ z ∈ I, multiPartial w f (point S H' (L' z) mu) =
              coordSlice (multiPartial w f) i (point S H' L mu) z := by
            intro z hz
            rw [hpoints z hz mu]
            simp only [coordSlice, dif_pos (show z ∈ Set.Icc (0 : ℝ) 1 from hz)]
          exact (hd.congr hgEq (hgEq t ht)).const_mul (weight S mu)
        have hdiff (b : Fin 3) : |A w (a 1) - A w (a b)| ≤ C * W := by
          have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            hAderiv hAbound (convex_Icc _ _) (ha b) (ha 1)
          simp only [Real.norm_eq_abs] at hh
          exact hh.trans (mul_le_mul_of_nonneg_left (haDiff b) hC)
        rw [hsplit]
        refine (hcenter (fun b => A w (a b)) _ (hdiff 0) (hdiff 2)).trans ?_
        let delta := beta - gamma
        have hdelta : 0 ≤ delta := sub_nonneg.mpr hgamma
        have hpow : beta + (S.card : ℝ) * delta = 1 := by
          dsimp [delta]
          rw [mul_sub, heq]
          have hcalc : tau = (S.card : ℝ) * beta + beta := by
            dsimp [tau]; rw [← hcardR]; ring
          linarith
        have hscale : W * (∏ j : S, H' j ^ gamma) ≤ ∏ j : T, H j ^ beta := by
          calc
            _ = W ^ beta * (W ^ ((S.card : ℝ) * delta) * ∏ j : S, H' j ^ gamma) := by
              rw [← mul_assoc, ← Real.rpow_add hW, hpow, Real.rpow_one]
            _ ≤ W ^ beta * ((∏ j : S, H' j ^ delta) * ∏ j : S, H' j ^ gamma) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hW.le _)
              apply mul_le_mul_of_nonneg_right (hprod delta hdelta)
              exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH' j).le _
            _ = _ := by
              rw [hprodT, ← Finset.prod_mul_distrib]
              congr 1
              apply Finset.prod_congr rfl
              intro j _
              rw [← Real.rpow_add (hH' j), show delta + gamma = beta by dsimp [delta]; ring]
        calc
          C * W = (2 : ℝ)^S.card * (W * ∏ j : S, H' j ^ gamma) := by dsimp [C]; ring
          _ ≤ _ := mul_le_mul htwo hscale
            (mul_nonneg hW.le (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH' j).le _))
            (by positivity)
  intro w hw T H hH L hrect beta hb hb' hbudget
  apply aux w hw T H hH L hrect beta hb hb'
  simpa [order, Nat.cast_sum] using hbudget
  /- @proof-region region.target-node.session.0f9e4f779f0cc08e end -/

end

end Statlib.Imported
