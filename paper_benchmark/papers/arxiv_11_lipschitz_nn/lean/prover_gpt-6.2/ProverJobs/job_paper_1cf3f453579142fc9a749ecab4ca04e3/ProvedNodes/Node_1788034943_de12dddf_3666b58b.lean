import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1076251473_e3ba7be1_33a2773c
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_4152489741_13e2bf46_6fe31ab9
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_671409732_eb02419e_44389252


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem tree_zero_product_de12dddf : ∀ (n M : ℕ) (hn : 2 ≤ n) (hM : 1 ≤ M),
    let m : ℕ := Nat.clog 2 n
    let b : ℕ := Nat.ceil (Real.logb 2 (90 * ((21 / 10 : ℝ) ^ m - 1)))
    let Gamma : ℝ := (6 * Real.sqrt (2 * Real.exp 1)) ^ m
    let L : ℕ := m * (M + b) + 1
    ∃ P : ReLUNet n L,
      (∀ k : Fin (L + 2), P.p k.val ≤ 10 * n) ∧
      P.ssnp ≤ Gamma ∧
      ∀ x : UnitCube n,
        let z : Fin n → ℝ := fun i => (x i : ℝ)
        P.eval z ∈ Set.Icc (0 : ℝ) 1 ∧
          ((∃ i : Fin n, z i = 0) → P.eval z = 0) ∧
          |P.eval z - (∏ i : Fin n, z i)| ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
  /- @proof-region region.target-node.session.dfb480f12ab6d7f5 begin -/
  intro n M hn hM m b Gamma L
  have hnPow : n ≤ 2 ^ m := Nat.le_pow_clog (by decide) n
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0] at hnPow
    norm_num at hnPow
    omega
  let B := M + b
  obtain ⟨N, hNw, hNs, hN⟩ := binary_zero_product_eb02419e B (by dsimp [B]; omega)
  let C : ℝ := 3 * Real.sqrt (2 * Real.exp 1)
  have hC : 0 ≤ C := by positivity
  let e : ℝ := 6 * (2 : ℝ) ^ (-(2 * (B : ℤ)))
  have he : 0 ≤ e := by positivity
  let A : ℝ := (21 / 10 : ℝ) ^ m - 1
  have hA : 1 ≤ A := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 21 / 10 by norm_num) (show 1 ≤ m by omega)
    norm_num at h
    dsimp [A]
    linarith
  have hA' : (2 : ℝ) ^ m - 1 ≤ A := by
    dsimp [A]
    gcongr <;> norm_num
  have hb : 90 * A ≤ (2 : ℝ) ^ b := by
    have hb' : Real.logb 2 (90 * A) ≤ (b : ℝ) := Nat.le_ceil _
    have h := (Real.logb_le_iff_le_rpow (by norm_num) (show 0 < 90 * A by linarith)).mp hb'
    rwa [Real.rpow_natCast] at h
  have hErr : ((2 : ℝ) ^ m - 1) * e ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
    have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hb2 : 6 * A ≤ ((2 : ℝ) ^ b) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ (2 : ℝ) ^ b by positivity)]
    have hbexp : (2 : ℝ) ^ (-(2 * (b : ℤ))) = (((2 : ℝ) ^ b) ^ 2)⁻¹ := by
      rw [zpow_neg, show 2 * (b : ℤ) = ((b * 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul]
    have hBexp : -(2 * (B : ℤ)) = -(2 * (M : ℤ)) + -(2 * (b : ℤ)) := by
      push_cast [B]
      ring
    dsimp [e]
    rw [hBexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hbexp]
    calc
      _ ≤ A * (6 * ((2 : ℝ) ^ (-(2 * (M : ℤ))) * (((2 : ℝ) ^ b) ^ 2)⁻¹)) := by gcongr
      _ = (2 : ℝ) ^ (-(2 * (M : ℤ))) * ((6 * A) / ((2 : ℝ) ^ b) ^ 2) := by
        rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).2 (by simpa using hb2))
  let r := m - 1
  have hr : r + 1 = m := by dsimp [r]; omega
  let Q : ℕ := 2 ^ (r + 1)
  have hnQ : n ≤ Q := by simpa [Q, hr] using hnPow
  have hQ : 1 < Q := by omega
  have hrn : 2 ^ r < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hQw : Q ≤ 10 * n := by dsimp [Q]; rw [pow_succ]; omega
  obtain ⟨V, _, hVw, hVs, hV⟩ := nonnegative_cube_padding_13e2bf46 n Q (by omega) hnQ hQ
  let d : Fin (r + 1 + 1) → ℕ := Fin.cases n (fun _ => 2)
  let q : Fin (r + 1 + 1) → ℕ := Fin.cases Q (fun _ => 1)
  let D : Fin (r + 1 + 1) → ℕ := Fin.cases 1 (fun _ => B)
  let t : Fin (r + 1 + 1) → ℕ := Fin.cases 1 (fun i => 2 ^ (r - i.val))
  have hq0 : q 0 ≠ 1 := by change Q ≠ 1; omega
  have hqS (i : Fin (r + 1)) : q i.succ = 1 := by simp only [q, Fin.cases_succ]
  let nets : (j : Fin (r + 1 + 1)) →
      if q j = 1 then ReLUNet (d j) (D j) else VectorReLUNet (d j) (q j) (D j) :=
    Fin.cases (cast (if_neg hq0).symm V)
      (fun i => cast (if_pos (hqS i)).symm N)
  have ht : ∀ j, 0 < t j := Fin.cases (by simp [t]) (fun i => by simp [t])
  have hcompat : ∀ i : Fin (r + 1), t i.castSucc * q i.castSucc = t i.succ * d i.succ := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
      rw [h0]
      change t 0 * q 0 = t (0 : Fin (r + 1)).succ * d (0 : Fin (r + 1)).succ
      simp only [t, q, d, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.sub_zero, one_mul, Q, pow_succ]
    · simp only [← Fin.succ_castSucc, t, q, d, Fin.cases_succ, Fin.val_castSucc, Fin.val_succ,
        mul_one]
      rw [show r - j.val = (r - (j.val + 1)) + 1 by omega, pow_succ]
  let dim : Fin (r + 1 + 2) → ℕ := Fin.cases (t 0 * d 0) (fun j => t j * q j)
  let hInput : ∀ j : Fin (r + 1 + 1), dim j.castSucc = t j * d j :=
    Fin.cases rfl (fun i => hcompat i)
  let data : (j : Fin (r + 1 + 1)) →
        ((Fin (d j) → ℝ) → Fin (q j) → ℝ) × ((ℕ → ℕ) × ℝ) :=
      fun j => if h : q j = 1 then
        let S : ReLUNet (d j) (D j) := cast (if_pos h) (nets j)
        (fun x _ => S.eval x, (S.p, S.ssnp))
      else
        let V' : VectorReLUNet (d j) (q j) (D j) := cast (if_neg h) (nets j)
        (V'.eval, (V'.p, V'.ssnp))
  let step : (j : Fin (r + 1 + 1)) → (Fin (dim j.castSucc) → ℝ) →
        (Fin (dim j.succ) → ℝ) := fun j x i =>
      let out := finProdFinEquiv.symm (Fin.cast (show dim j.succ = t j * q j from rfl) i)
      (data j).1 (fun k => x (Fin.cast (hInput j).symm (finProdFinEquiv (out.1, k)))) out.2
  let W : ℕ := Finset.univ.sup fun j : Fin (r + 1 + 1) =>
      t j * (Finset.univ.sup fun k : Fin (D j + 2) => (data j).2.1 k.val)
  let G : ℝ := ∏ j : Fin (r + 1 + 1), (data j).2.2
  have hdim : dim (Fin.last (r + 1 + 1)) = 1 := by
    change dim (Fin.last (r + 1)).succ = 1
    change t (Fin.last r).succ * q (Fin.last r).succ = 1
    simp only [t, q, Fin.cases_succ, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  have hL : (∑ j : Fin (r + 1 + 1), D j) = L := by
    rw [Fin.sum_univ_succ]
    simp [D, L, B, ← hr, Nat.add_comm]
  have hass := split_stage_assembly_e3ba7be1 (r + 1) d q D t nets ht hcompat
  change (if h : dim (Fin.last (r + 1 + 1)) = 1 then
    ∃ S : ReLUNet (dim 0) (∑ j, D j),
      (∀ k : Fin ((∑ j, D j) + 2), S.p k.val ≤ W) ∧ S.ssnp ≤ G ∧
        ∀ x, S.eval x = Fin.dfoldl (r + 1 + 1) (fun i => Fin (dim i) → ℝ) step x
          (Fin.cast h.symm (0 : Fin 1))
    else _) at hass
  rw [dif_pos hdim] at hass
  have hd0 : (data 0) = (V.eval, (V.p, V.ssnp)) := by
    simp only [data, dif_neg hq0, nets, Fin.cases_zero, cast_cast]
    rfl
  have hdS (i : Fin (r + 1)) : (data i.succ) = (fun x _ => N.eval x, (N.p, N.ssnp)) := by
    simp only [data, dif_pos (hqS i), nets, Fin.cases_succ, cast_cast]
    rfl
  have hW : W ≤ 10 * n := by
    apply Finset.sup_le_iff.mpr
    intro j _
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hd0]
      change 1 * (Finset.univ.sup fun k : Fin 3 => V.p k.val) ≤ 10 * n
      rw [one_mul]
      exact (Finset.sup_le_iff.mpr fun k _ => hVw k).trans hQw
    · rw [hdS]
      have ht' : t i.succ ≤ 2 ^ r := by
        simp only [t, Fin.cases_succ]
        exact pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
      have hsup : (Finset.univ.sup fun k : Fin (D i.succ + 2) => N.p k.val) ≤ 9 :=
        Finset.sup_le_iff.mpr fun k _ => hNw k
      exact (Nat.mul_le_mul ht' hsup).trans (by omega)
  have hG : G ≤ Gamma := by
    have hns : 0 ≤ N.ssnp := by
      apply Finset.prod_nonneg
      intro k _
      apply Real.sSup_nonneg
      rintro a ⟨I, J, _, _, rfl⟩
      unfold ReLUNet.submatrixNorm
      split <;> positivity
    dsimp only [G]
    rw [Fin.prod_univ_succ, hd0]
    simp only [hdS]
    have hprod : (∏ _ : Fin (r + 1), N.ssnp) ≤ ∏ _ : Fin (r + 1), C :=
      Finset.prod_le_prod (fun _ _ => hns) (fun _ _ => hNs)
    calc
      _ ≤ 1 * (∏ _ : Fin (r + 1), N.ssnp) := mul_le_mul_of_nonneg_right hVs (by positivity)
      _ ≤ C ^ m := by simpa [Finset.prod_const, hr] using hprod
      _ ≤ Gamma := by
        apply pow_le_pow_left₀ hC
        dsimp [C]
        nlinarith [Real.sqrt_nonneg (2 * Real.exp 1)]
  let EI (j : Fin (r + 1 + 1)) : Fin (t j) × Fin (d j) ≃ Fin (dim j.castSucc) :=
    finProdFinEquiv.trans (finCongr (hInput j).symm)
  let EO (j : Fin (r + 1 + 1)) : Fin (t j) × Fin (q j) ≃ Fin (dim j.succ) :=
    finProdFinEquiv.trans (finCongr rfl)
  have hstep (j : Fin (r + 1 + 1)) (x : Fin (dim j.castSucc) → ℝ)
      (a : Fin (t j)) (b' : Fin (q j)) :
      step j x (EO j (a,b')) = (data j).1 (fun k => x (EI j (a,k))) b' := by
    have hback : finProdFinEquiv.symm (Fin.cast (show dim j.succ = t j * q j from rfl)
        (EO j (a,b'))) = (a,b') := (EO j).symm_apply_apply (a,b')
    unfold step
    dsimp only
    rw [hback]
    rfl
  have hprod {a : ℕ} (f g : Fin a → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
      (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (he' : ∀ i, |f i - g i| ≤ e) :
      |(∏ i, f i) - (∏ i, g i)| ≤ a * e := by
    have hs (s : Finset (Fin a)) : |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ s.card * e := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
        let F := ∏ k ∈ s, f k
        let H := ∏ k ∈ s, g k
        have hF0 : 0 ≤ F := Finset.prod_nonneg fun k _ => (hf k).1
        have hF1 : F ≤ 1 := Finset.prod_le_one (fun k _ => (hf k).1) (fun k _ => (hf k).2)
        change |f i * F - g i * H| ≤ (↑(s.card + 1) : ℝ) * e
        rw [show f i * F - g i * H = (f i - g i) * F + g i * (F - H) by ring]
        calc
          _ ≤ |(f i - g i) * F| + |g i * (F - H)| := abs_add_le _ _
          _ ≤ e + (s.card : ℝ) * e := by
            rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg (hg i).1]
            apply add_le_add
            · exact (mul_le_of_le_one_right (abs_nonneg _) hF1).trans (he' i)
            · exact (mul_le_of_le_one_left (abs_nonneg _) (hg i).2).trans ih
          _ = _ := by push_cast; ring
    simpa only [Finset.card_univ, Fintype.card_fin] using hs Finset.univ
  have hgate (j : Fin (r + 1)) (x : Fin (dim j.succ.castSucc) → ℝ)
      (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
      (∀ i, step j.succ x i ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∃ i, x i = 0) → ∃ i, step j.succ x i = 0) ∧
      |(∏ i, step j.succ x i) - (∏ i, x i)| ≤ (t j.succ : ℝ) * e := by
    let inp (a : Fin (t j.succ)) (k : Fin 2) := x (EI j.succ (a,k))
    let f (a : Fin (t j.succ)) := N.eval (inp a)
    let g (a : Fin (t j.succ)) := inp a 0 * inp a 1
    have hf (a : Fin (t j.succ)) := hN (fun k => ⟨inp a k, hx _⟩)
    have hstep' (a : Fin (t j.succ)) (b' : Fin 1) : step j.succ x (EO j.succ (a,b')) = f a := by
      rw [hstep, hdS]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨⟨a,b'⟩,rfl⟩ := (EO j.succ).surjective i
      rw [hstep']
      exact (hf a).1
    · rintro ⟨i,hi⟩
      obtain ⟨⟨a,k⟩,rfl⟩ := (EI j.succ).surjective i
      refine ⟨EO j.succ (a, (0 : Fin 1)), (hstep' a 0).trans ((hf a).2.1 ?_)⟩
      change inp a k = 0 at hi
      fin_cases k <;> tauto
    · rw [← (EO j.succ).prod_comp, ← (EI j.succ).prod_comp,
        Fintype.prod_prod_type, Fintype.prod_prod_type]
      change |(∏ a : Fin (t j.succ), ∏ k : Fin 1, step j.succ x (EO j.succ (a,k))) -
        (∏ a : Fin (t j.succ), ∏ k : Fin 2, inp a k)| ≤ _
      simp only [hstep', Fin.prod_univ_one, Fin.prod_univ_two]
      change |(∏ i, f i) - (∏ i, g i)| ≤ _
      apply hprod f g (fun a => (hf a).1) _ (fun a => (hf a).2.2)
      intro a
      exact ⟨mul_nonneg (hx _).1 (hx _).1, mul_le_one₀ (hx _).2 (hx _).1 (hx _).2⟩
  have hpad (x : Fin (dim 0) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
      (∀ i, step 0 x i ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∃ i, x i = 0) → ∃ i, step 0 x i = 0) ∧
      (∏ i, step 0 x i) = (∏ i, x i) := by
    let w : Fin n → ℝ := fun k => x (EI 0 ((0 : Fin 1),k))
    have hw (k : Fin n) := hx (EI 0 ((0 : Fin 1),k))
    have hpad' (a : Fin 1) (k : Fin Q) :
        step 0 x (EO 0 (a,k)) = if h : k.val < n then w ⟨k.val,h⟩ else 1 := by
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      rw [hstep, hd0]
      exact hV w (fun i => (hw i).1) k
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨⟨a,k⟩,rfl⟩ := (EO 0).surjective i
      rw [hpad']
      split
      · exact hw _
      · exact ⟨by norm_num, le_rfl⟩
    · rintro ⟨i,hi⟩
      obtain ⟨⟨a,k⟩,rfl⟩ := (EI 0).surjective i
      have ha' : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
      have ha := ha' a
      subst a
      let k' := Fin.castLE hnQ k
      refine ⟨EO 0 ((0 : Fin 1),k'), ?_⟩
      rw [hpad', dif_pos (show k'.val < n from k.isLt)]
      exact hi
    · calc
        (∏ i, step 0 x i) = ∏ p, step 0 x (EO 0 p) := ((EO 0).prod_comp (step 0 x)).symm
        _ = (∏ p, x (EI 0 p)) := ?_
        _ = ∏ i, x i := (EI 0).prod_comp x
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      change (∏ a : Fin 1, ∏ k : Fin Q, step 0 x (EO 0 (a,k))) =
        (∏ a : Fin 1, ∏ k : Fin n, x (EI 0 (a,k)))
      simp only [Fin.prod_univ_one, hpad']
      change (∏ k : Fin Q, if h : k.val < n then w ⟨k.val,h⟩ else 1) = ∏ k, w k
      let f : Fin Q → ℝ := fun k => if h : k.val < n then w ⟨k.val,h⟩ else 1
      let emb := Fin.castLEEmb hnQ
      have hsub : (∏ k ∈ Finset.univ.map emb, f k) = ∏ k : Fin Q, f k := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro k _ hk
        have hkn : ¬ k.val < n := by
          intro hkn
          exact hk (Finset.mem_map.mpr ⟨⟨k.val,hkn⟩, Finset.mem_univ _, rfl⟩)
        exact dif_neg hkn
      change (∏ k : Fin Q, f k) = ∏ k, w k
      rw [← hsub, Finset.prod_map]
      apply Finset.prod_congr rfl
      intro k _
      exact dif_pos k.isLt
  have hfold (a : ℕ) (α : Fin (a + 1) → Type)
      (f : (i : Fin a) → α i.castSucc → α i.succ)
      (I : (i : Fin (a + 1)) → α i → Prop) (x : α 0)
      (h0 : I 0 x) (hs : ∀ i y, I i.castSucc y → I i.succ (f i y)) :
      I (Fin.last a) (Fin.dfoldl a α f x) := by
    induction a with
    | zero => rw [Fin.dfoldl_zero]; exact h0
    | succ a ih =>
      rw [Fin.dfoldl_succ_last]
      change I (Fin.last a).succ _
      apply hs
      apply ih (α ∘ Fin.castSucc) (fun i y => f i.castSucc y)
        (fun i y => I i.castSucc y) x h0
      intro i y hy
      exact hs i.castSucc y hy
  have hdim0 : dim 0 = n := by simp [dim, t, d]
  have hdim1 : dim (0 : Fin (r + 1 + 1)).succ = Q := by
    change t 0 * q 0 = Q
    change 1 * Q = Q
    exact one_mul Q
  have hdiff (j : Fin (r + 1)) :
      (dim j.succ.castSucc : ℝ) - (dim j.succ.succ : ℝ) = (t j.succ : ℝ) := by
    rw [hInput j.succ]
    change ((t j.succ * 2 : ℕ) : ℝ) - ((t j.succ * q j.succ : ℕ) : ℝ) = _
    rw [hqS, mul_one]
    push_cast
    ring
  obtain ⟨S, hSw, hSs, hSe⟩ := hass
  have hsem : ∀ x : UnitCube (dim 0),
      let z : Fin (dim 0) → ℝ := fun i => (x i : ℝ)
      S.eval z ∈ Set.Icc (0 : ℝ) 1 ∧
        ((∃ i, z i = 0) → S.eval z = 0) ∧
        |S.eval z - (∏ i, z i)| ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
    intro x z
    let α := fun i : Fin (r + 1 + 1) => Fin (dim i.succ) → ℝ
    let I (i : Fin (r + 1 + 1)) (y : α i) : Prop :=
      (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∃ k, z k = 0) → ∃ k, y k = 0) ∧
      |(∏ k, y k) - (∏ k, z k)| ≤ ((Q : ℝ) - (dim i.succ : ℝ)) * e
    have hi₀ : I 0 (step 0 z) := by
      obtain ⟨hc, hz, hp⟩ := hpad z (fun i => (x i).property)
      refine ⟨hc, hz, ?_⟩
      dsimp only [I]
      rw [hp, hdim1, sub_self, sub_self, abs_zero, zero_mul]
    have hiS (j : Fin (r + 1)) (y : α j.castSucc) (hy : I j.castSucc y) :
        I j.succ (step j.succ y) := by
      obtain ⟨hc, hz, hp⟩ := hgate j y hy.1
      refine ⟨hc, fun h => hz (hy.2.1 h), ?_⟩
      have he' := hy.2.2
      change |(∏ k, y k) - ∏ k, z k| ≤ ((Q : ℝ) - (dim j.succ.castSucc : ℝ)) * e at he'
      change |(∏ k, step j.succ y k) - ∏ k, z k| ≤ ((Q : ℝ) - (dim j.succ.succ : ℝ)) * e
      calc
        _ ≤ |(∏ k, step j.succ y k) - ∏ k, y k| + |(∏ k, y k) - ∏ k, z k| := by
          convert abs_add_le ((∏ k, step j.succ y k) - ∏ k, y k) ((∏ k, y k) - ∏ k, z k) using 2 <;> ring
        _ ≤ (t j.succ : ℝ) * e + ((Q : ℝ) - (dim j.succ.castSucc : ℝ)) * e := add_le_add hp he'
        _ = _ := by rw [← hdiff j]; ring
    let y : α (Fin.last (r + 1)) := Fin.dfoldl (r + 1) α (fun j => step j.succ) (step 0 z)
    have hy : I (Fin.last (r + 1)) y := hfold (r + 1) α (fun j => step j.succ) I _ hi₀ hiS
    let k₀ := Fin.cast hdim.symm (0 : Fin 1)
    have hval : S.eval z = y k₀ := by
      rw [hSe, Fin.dfoldl_succ]
      rfl
    rw [hval]
    refine ⟨hy.1 k₀, ?_, ?_⟩
    · intro hz
      obtain ⟨k,hk⟩ := hy.2.1 hz
      have hkk : k = k₀ := (finCongr hdim).injective (Subsingleton.elim (_ : Fin 1) _)
      rwa [hkk] at hk
    · have hp := hy.2.2
      change |(∏ k, y k) - ∏ k, z k| ≤ ((Q : ℝ) - (dim (Fin.last (r + 1 + 1)) : ℝ)) * e at hp
      have hyp : (∏ k, y k) = y k₀ := by
        calc
          (∏ k, y k) = ∏ k : Fin 1, y ((finCongr hdim).symm k) :=
            (((finCongr hdim).symm).prod_comp y).symm
          _ = y k₀ := Fin.prod_univ_one _
      rw [hyp, hdim] at hp
      exact hp.trans (by simpa [Q, hr] using hErr)
  have hout : ∃ P : ReLUNet (dim 0) (∑ j, D j),
      (∀ k : Fin ((∑ j, D j) + 2), P.p k.val ≤ 10 * n) ∧ P.ssnp ≤ Gamma ∧
      ∀ x : UnitCube (dim 0),
        let z : Fin (dim 0) → ℝ := fun i => (x i : ℝ)
        P.eval z ∈ Set.Icc (0 : ℝ) 1 ∧
          ((∃ i, z i = 0) → P.eval z = 0) ∧
          |P.eval z - (∏ i, z i)| ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) :=
    ⟨S, fun k => (hSw k).trans hW, hSs.trans hG, hsem⟩
  rwa [hdim0, hL] at hout
  /- @proof-region region.target-node.session.dfb480f12ab6d7f5 end -/

end Statlib.Imported
