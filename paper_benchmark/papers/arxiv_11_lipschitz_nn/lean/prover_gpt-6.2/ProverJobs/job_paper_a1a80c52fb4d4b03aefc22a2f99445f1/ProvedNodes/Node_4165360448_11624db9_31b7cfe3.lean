import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2659361914_1ee3fd27_4b8a2284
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
theorem mixed_midpoint_defect_11624db9 : ∀ (r : ℕ) (hr : 1 ≤ r) (s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (g : UnitCube r → ℝ) (hg : g ∈ HolderClass r s B)
    (h m : Fin r → ℝ)
    (hh : ∀ q : Fin r, 0 < h q ∧ h q ≤ 1)
    (hm : ∀ q : Fin r, h q / 2 ≤ m q ∧ m q ≤ 1 - h q / 2)
    (beta : Fin r → ℝ) (hbeta : ∀ q : Fin r, 0 ≤ beta q ∧ beta q ≤ 2)
    (hsum : (∑ q : Fin r, beta q) < s),
    let offset (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 0 else 1
    let weight (i : Fin 3) : ℝ := if i = 1 then 1 else -(1 : ℝ) / 2
    let point (nu : Fin r → Fin 3) : UnitCube r := fun q =>
      ⟨m q + offset (nu q) * h q / 2, by
        have hnonneg : 0 ≤ h q := le_of_lt (hh q).1
        have hlo := (hm q).1
        have hhi := (hm q).2
        by_cases h0 : nu q = 0
        · simp only [offset, h0, if_true, Set.mem_Icc]
          constructor <;> linarith
        · by_cases h1 : nu q = 1
          · have h10 : (1 : Fin 3) ≠ 0 := by decide
            simp only [offset, h0, h1, h10, if_false, if_true, Set.mem_Icc]
            constructor <;> linarith
          · simp only [offset, h0, h1, if_false, Set.mem_Icc]
            constructor <;> linarith⟩
    |∑ nu : Fin r → Fin 3, (∏ q : Fin r, weight (nu q)) * g (point nu)| ≤
      (2 : ℝ) ^ r * B * (∏ q : Fin r, Real.rpow (h q) (beta q)) := by
  /- @proof-region region.target-node.session.9e584a7b0f668967 begin -/
  classical
  intro r hr s B hs hB g hg h m hh hm beta hbeta hsum offset weight point
  let u : ℕ := Nat.ceil s - 1
  have hg₀ : ∀ x : UnitCube r, |g x| ≤ B := by
    have hzero : partialIndices (fun _ : Fin r => (0 : ℕ)) = [] := by
      simp [partialIndices]
    have hbound := (hg.1 (fun _ : Fin r => (0 : ℕ)) (by simp)).2
    simpa [multiPartial, hzero, iteratedPartial] using hbound
  have hceil : 0 < Nat.ceil s := Nat.ceil_pos.mpr hs
  have hu : ∀ n : ℕ, n ≤ u ↔ (n : ℝ) < s := by
    intro n
    rw [← Nat.lt_ceil]
    dsimp [u]
    omega
  have hus : s ≤ (u : ℝ) + 1 := by
    have he : u + 1 = Nat.ceil s := by dsimp [u]; omega
    have hc := Nat.le_ceil s
    rw [← he] at hc
    exact_mod_cast hc
  have hcount : ∀ L : List (Fin r), (∑ q : Fin r, L.count q) = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.length_cons]
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp [eq_comm]
  let v (L : List (Fin r)) := iteratedPartial L g
  have hv (L : List (Fin r)) (hL : L.length ≤ u) :
      v L = multiPartial (fun q : Fin r => L.count q) g :=
    (holder_iterated_partial_eq_canonical_1ee3fd27 r hr s B hs hB g hg L hL).2
  have hvbound (L : List (Fin r)) (hL : L.length ≤ u) (x : UnitCube r) :
      |v L x| ≤ B := by
    rw [hv L hL]
    exact (hg.1 _ (by rw [hcount]; exact hL)).2 x
  let line (i : Fin r) (x : UnitCube r) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : UnitCube r :=
    Function.update x i ⟨t, ht⟩
  have hder (L : List (Fin r)) (i : Fin r) (hL : (i :: L).length ≤ u)
      (x : UnitCube r) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (coordSlice (v L) i x) (v (i :: L) (line i x t ht))
        (Set.Icc 0 1) t := by
    let y := line i x t ht
    have hyt : (y i : ℝ) = t := by simp [y, line]
    have hex := (holder_iterated_partial_eq_canonical_1ee3fd27 r hr s B hs hB g hg (i :: L) hL).1.2 y
    have hd := hex.hasDerivWithinAt
    change HasDerivWithinAt (coordSlice (v L) i y) (v (i :: L) y) _ (y i : ℝ) at hd
    rw [hyt] at hd
    have he : coordSlice (v L) i y = coordSlice (v L) i x := by
      funext z
      by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [coordSlice, hz, y, line, Function.update_idem]
    rw [he] at hd
    exact hd
  have hmv (F D : ℝ → ℝ) (a b : ℝ) (hab : a < b)
      (hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (D t) (Set.Icc a b) t) :
      ∃ c ∈ Set.Ioo a b, F b - F a = (b - a) * D c := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F D hab
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    exact ⟨c, hc, by rw [he, mul_comm (b - a), div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  have hdist (i : Fin r) (x : UnitCube r) (a b : ℝ)
      (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      cubeDist (line i x b hb) (line i x a ha) = |b - a| := by
    unfold cubeDist
    have hh' : (∑ j : Fin r, (((line i x b hb j : ℝ) - (line i x a ha j : ℝ)) ^ 2)) = (b - a)^2 := by
      rw [Finset.sum_eq_single i]
      · simp [line]
      · intro j _ hj
        simp [line, Function.update_of_ne hj]
      · simp
    rw [hh', Real.sqrt_sq_eq_abs]
  have hinc (L : List (Fin r)) (i : Fin r) (x : UnitCube r) (p a b : ℝ)
      (hp : 0 ≤ p) (hp1 : p ≤ 1) (hls : (L.length : ℝ) + p < s)
      (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
      |v L (line i x b hb) - v L (line i x a ha)| ≤ B * (b - a) ^ p := by
    rcases hab.eq_or_lt with he | hab
    · subst b
      simp only [sub_self, abs_zero]
      positivity
    have hδ : 0 < b - a := sub_pos.mpr hab
    have hδ₁ : b - a ≤ 1 := by linarith [ha.1, hb.2]
    have hL : L.length ≤ u := (hu _).2 (by linarith)
    by_cases htop : L.length = u
    · have hne : line i x b hb ≠ line i x a ha := by
        intro he
        have h := congrArg (fun z : UnitCube r => (z i : ℝ)) he
        simp [line] at h
        linarith
      have he := hg.2 (fun q => L.count q) (by rw [hcount, htop])
        (line i x b hb) (line i x a ha) hne
      rw [← hv L hL, hdist, abs_of_pos hδ] at he
      have hpb : p ≤ s - (u : ℝ) := by rw [htop] at hls; linarith
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos hδ _)).1 he).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hpb) hB)
    · have hnext : (i :: L).length ≤ u := by simp only [List.length_cons]; omega
      obtain ⟨c, hc, he⟩ := hmv (coordSlice (v L) i x)
        (fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then v (i :: L) (line i x t ht) else 0)
        a b hab (by
          intro t ht
          have ht' := Set.Icc_subset_Icc ha.1 hb.2 ht
          simpa only [dif_pos ht'] using (hder L i hnext x t ht').mono (Set.Icc_subset_Icc ha.1 hb.2))
      have hc' := Set.Icc_subset_Icc ha.1 hb.2 (show c ∈ Set.Icc a b from ⟨hc.1.le, hc.2.le⟩)
      simp only [coordSlice, dif_pos ha, dif_pos hb, dif_pos hc'] at he
      change v L (line i x b hb) - v L (line i x a ha) = (b - a) * v (i :: L) (line i x c hc') at he
      rw [he, abs_mul, abs_of_pos hδ, mul_comm B]
      exact (mul_le_mul_of_nonneg_left (hvbound _ hnext _) hδ.le).trans
        (mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hp1) hB)
  let J := Set.Icc (0 : ℝ) 1
  let Y (i : Fin r) (k : Fin 3) := point (fun _ => k) i
  have Y0 (i : Fin r) : (Y i 0 : ℝ) = m i - h i / 2 := by
    change m i + offset 0 * h i / 2 = _
    simp [offset]; ring
  have Y1 (i : Fin r) : (Y i 1 : ℝ) = m i := by
    have hn : (1 : Fin 3) ≠ 0 := by decide
    simp [Y, point, offset, hn]
  have Y2 (i : Fin r) : (Y i 2 : ℝ) = m i + h i / 2 := by
    have hn : (2 : Fin 3) ≠ 0 := by decide
    have hn' : (2 : Fin 3) ≠ 1 := by decide
    simp [Y, point, offset, hn, hn']
  have hw (f : Fin 3 → ℝ) :
      (∑ k : Fin 3, weight k * f k) = -((f 2 - f 1) - (f 1 - f 0)) / 2 := by
    rw [Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [weight, h01, h21, if_false, if_true]
    ring
  have hmid (i : Fin r) (F D : ℝ → ℝ)
      (hd : ∀ t ∈ J, HasDerivWithinAt F (D t) J t) :
      ∃ c, c ∈ J ∧ c + h i / 2 ∈ J ∧
      (∑ k : Fin 3, weight k * F (Y i k : ℝ)) =
        -(h i / 2 * (D (c + h i / 2) - D c)) / 2 := by
    let a := h i / 2
    have ha : 0 < a := by dsimp [a]; linarith [(hh i).1]
    have hlo : 0 ≤ m i - a := by dsimp [a]; linarith [(hm i).1]
    have hhi : m i + a ≤ 1 := by dsimp [a]; linarith [(hm i).2]
    have hsub : Set.Icc (m i - a) (m i) ⊆ J :=
      Set.Icc_subset_Icc hlo (by linarith)
    have hmap : Set.MapsTo (fun t : ℝ => t + a) (Set.Icc (m i - a) (m i)) J := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, he⟩ := hmv (fun t => F (t + a) - F t) (fun t => D (t + a) - D t)
      (m i - a) (m i) (by linarith) (by
        intro t ht
        have ht' := hmap ht
        have hs' := (hasDerivWithinAt_id t (Set.Icc (m i - a) (m i))).add_const a
        have hh' := ((hd (t + a) ht').comp t hs' hmap).sub ((hd t (hsub ht)).mono hsub)
        simpa only [Function.comp_apply, id_eq, mul_one] using hh')
    have hc' : c ∈ Set.Icc (m i - a) (m i) := ⟨hc.1.le, hc.2.le⟩
    refine ⟨c, hsub hc', hmap hc', ?_⟩
    rw [hw, Y0, Y1, Y2]
    change -((F (m i + a) - F (m i)) - (F (m i) - F (m i - a))) / 2 = _
    rw [show m i - a + a = m i by ring, show m i - (m i - a) = a by ring] at he
    rw [he]
  have hfraction (L : List (Fin r)) (i : Fin r) (x : UnitCube r) (p : ℝ)
      (hp : 0 ≤ p) (hp2 : p ≤ 2) (hls : (L.length : ℝ) + p < s) :
      |∑ k : Fin 3, weight k * v L (Function.update x i (Y i k))| ≤ B * (h i) ^ p := by
    let a := h i / 2
    have ha : 0 < a := by dsimp [a]; linarith [(hh i).1]
    have hah : a ≤ h i := by dsimp [a]; linarith [(hh i).1]
    have hval : ∀ k : Fin 3, coordSlice (v L) i x (Y i k : ℝ) =
        v L (Function.update x i (Y i k)) := by
      intro k
      simp [coordSlice, (Y i k).property]
    simp_rw [← hval]
    by_cases hp1 : p ≤ 1
    · have hl := hinc L i x p (Y i 0 : ℝ) (Y i 1 : ℝ) hp hp1 hls
        (Y i 0).property (Y i 1).property (by rw [Y0, Y1]; linarith [(hh i).1])
      have hr' := hinc L i x p (Y i 1 : ℝ) (Y i 2 : ℝ) hp hp1 hls
        (Y i 1).property (Y i 2).property (by rw [Y1, Y2]; linarith [(hh i).1])
      change |v L (Function.update x i (Y i 1)) - v L (Function.update x i (Y i 0))| ≤ _ at hl
      change |v L (Function.update x i (Y i 2)) - v L (Function.update x i (Y i 1))| ≤ _ at hr'
      rw [Y0, Y1, show m i - (m i - h i / 2) = a by dsimp [a]; ring] at hl
      rw [Y1, Y2, show m i + h i / 2 - m i = a by dsimp [a]; ring] at hr'
      rw [hw, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [hval]
      have hb := abs_sub_le (v L (Function.update x i (Y i 2)) - v L (Function.update x i (Y i 1)))
        0 (v L (Function.update x i (Y i 1)) - v L (Function.update x i (Y i 0)))
      rw [sub_zero, zero_sub, abs_neg] at hb
      have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hah hp) hB
      linarith
    · have hn : (i :: L).length ≤ u := by
        apply (hu _).2
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      let D (t : ℝ) := if ht : t ∈ J then v (i :: L) (line i x t ht) else 0
      obtain ⟨c, hc, hca, he⟩ := hmid i (coordSlice (v L) i x) D (by
        intro t ht
        simpa only [D, dif_pos ht] using hder L i hn x t ht)
      have hbd := hinc (i :: L) i x (p - 1) c (c + a) (by linarith) (by linarith) (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith) hc hca (by linarith)
      rw [show c + a - c = a by ring] at hbd
      have hbd' : |D (c + a) - D c| ≤ B * a ^ (p - 1) := by
        have hca' : c + a ∈ J := hca
        simpa only [D, dif_pos hca', dif_pos hc] using hbd
      rw [he, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change |a| * |D (c + a) - D c| / 2 ≤ _
      rw [abs_of_pos ha]
      have heq : a * (B * a ^ (p - 1)) = B * a ^ p := by
        have e := Real.rpow_add ha 1 (p - 1)
        rw [show 1 + (p - 1) = p by ring, Real.rpow_one] at e
        rw [e]
        ring
      have hmul := (mul_le_mul_of_nonneg_left hbd' ha.le).trans_eq heq
      have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hah hp) hB
      have hpnon : 0 ≤ B * (h i) ^ p := mul_nonneg hB (Real.rpow_nonneg (hh i).1.le _)
      linarith
  let A (S : Finset (Fin r)) (nu : Fin r → Fin 3) (j : Fin r) : ℝ :=
    if j ∈ S then weight (nu j) else if nu j = 1 then 1 else 0
  let P (S : Finset (Fin r)) (nu : Fin r → Fin 3) (x : UnitCube r) : UnitCube r :=
    fun j => if j ∈ S then Y j (nu j) else x j
  let T (S : Finset (Fin r)) (f : UnitCube r → ℝ) (x : UnitCube r) : ℝ :=
    ∑ nu : Fin r → Fin 3, (∏ j : Fin r, A S nu j) * f (P S nu x)
  have Tempty (f : UnitCube r → ℝ) (x : UnitCube r) : T ∅ f x = f x := by
    dsimp [T]
    rw [Finset.sum_eq_single (fun _ : Fin r => (1 : Fin 3))]
    · simp [A, P]
    · intro nu _ hne
      have : ∃ j, nu j ≠ 1 := by
        by_contra! hn
        exact hne (funext hn)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj]), zero_mul]
    · simp
  let extend (i : Fin r) (k : Fin 3) (z : {j : Fin r // j ≠ i} → Fin 3) : Fin r → Fin 3 :=
    fun j => if hj : j = i then k else z ⟨j, hj⟩
  have hsplit (i : Fin r) (f : (Fin r → Fin 3) → ℝ) :
      (∑ nu, f nu) = ∑ k : Fin 3, ∑ z : {j : Fin r // j ≠ i} → Fin 3, f (extend i k z) := by
    let e : (Fin r → Fin 3) ≃ Fin 3 × ({j : Fin r // j ≠ i} → Fin 3) :=
      { toFun := fun nu => (nu i, fun j => nu j)
        invFun := fun p => extend i p.1 p.2
        left_inv := by
          intro nu
          funext j
          by_cases hj : j = i <;> simp [extend, hj]
        right_inv := by
          rintro ⟨k, z⟩
          apply Prod.ext
          · simp [extend]
          · funext j
            simp [extend, j.property] }
    rw [← Fintype.sum_prod_type (fun p : Fin 3 × ({j : Fin r // j ≠ i} → Fin 3) => f (extend i p.1 p.2))]
    exact Fintype.sum_equiv e _ _ (fun nu => congrArg f (e.left_inv nu).symm)
  have Tinsert (S : Finset (Fin r)) (i : Fin r) (hi : i ∉ S)
      (f : UnitCube r → ℝ) (x : UnitCube r) :
      T (insert i S) f x = ∑ k : Fin 3, weight k * T S f (Function.update x i (Y i k)) := by
    unfold T
    rw [hsplit i]
    apply Finset.sum_congr rfl
    intro k _
    rw [hsplit i, Finset.sum_eq_single (1 : Fin 3)]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hP : P (insert i S) (extend i k z) x =
          P S (extend i 1 z) (Function.update x i (Y i k)) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [P, extend, hi]
        · simp [P, extend, hj, Function.update_of_ne hj]
      have hA : ∀ j : Fin r, j ≠ i → A (insert i S) (extend i k z) j = A S (extend i 1 z) j := by
        intro j hj
        simp [A, extend, hj]
      rw [hP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (A S (extend i 1 z)) (Finset.mem_univ i)]
      have hprod : (∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, A (insert i S) (extend i k z) j) =
          ∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, A S (extend i 1 z) j :=
        Finset.prod_congr rfl (fun j hj => hA j (Finset.mem_erase.mp hj).1)
      rw [hprod]
      have hleft : A (insert i S) (extend i k z) i = weight k := by simp [A, extend]
      have hright : A S (extend i 1 z) i = 1 := by simp [A, extend, hi]
      rw [hleft, hright, one_mul]
      ring
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro z _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, extend, hi, hl]), zero_mul]
    · simp
  have Tder (S : Finset (Fin r)) (i : Fin r) (hi : i ∉ S) (L : List (Fin r))
      (hL : (i :: L).length ≤ u) (x : UnitCube r) (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (coordSlice (T S (v L)) i x) (T S (v (i :: L)) (line i x t ht)) J t := by
    have hP (nu : Fin r → Fin 3) (z : ℝ) (hz : z ∈ J) :
        P S nu (line i x z hz) = line i (P S nu x) z hz := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [P, line, hi]
      · simp [P, line, Function.update_of_ne hj]
    unfold T
    simp_rw [hP]
    refine (HasDerivWithinAt.fun_sum (fun nu _ =>
      (hder L i hL (P S nu x) t ht).const_mul (∏ j : Fin r, A S nu j))).congr ?_ ?_
    · intro z hz
      have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
      simp only [coordSlice, dif_pos hz']
      change (∑ nu, (∏ j, A S nu j) * v L (P S nu (line i x z hz))) =
        ∑ nu, (∏ j, A S nu j) * v L (line i (P S nu x) z hz)
      simp only [hP]
    · have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
      simp only [coordSlice, dif_pos ht']
      change (∑ nu, (∏ j, A S nu j) * v L (P S nu (line i x t ht))) =
        ∑ nu, (∏ j, A S nu j) * v L (line i (P S nu x) t ht)
      simp only [hP]
  have hwa : (∑ k : Fin 3, |weight k|) = 2 := by
    rw [Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [weight, h01, h21]
  have Ttwo (S : Finset (Fin r)) (i : Fin r) (hi : i ∉ S) (L : List (Fin r))
      (hL : (i :: i :: L).length ≤ u) (x : UnitCube r) :
      ∃ y : UnitCube r, T (insert i S) (v L) x =
        -((h i / 2)^2 * T S (v (i :: i :: L)) y) / 2 := by
    let a := h i / 2
    have ha : 0 < a := by dsimp [a]; linarith [(hh i).1]
    have hL' : (i :: L).length ≤ u := by simp only [List.length_cons] at *; omega
    let D := coordSlice (T S (v (i :: L))) i x
    have Dder (t : ℝ) (ht : t ∈ J) :
        HasDerivWithinAt D (T S (v (i :: i :: L)) (line i x t ht)) J t :=
      Tder S i hi (i :: L) hL x t ht
    obtain ⟨c, hc, hca, he⟩ := hmid i (coordSlice (T S (v L)) i x) D (by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
      simpa only [D, coordSlice, dif_pos ht'] using Tder S i hi L hL' x t ht)
    have hca' : c + a ∈ J := hca
    have hsub : Set.Icc c (c + a) ⊆ J := Set.Icc_subset_Icc hc.1 hca'.2
    obtain ⟨z, hz, hzE⟩ := hmv D
      (fun t => if ht : t ∈ J then T S (v (i :: i :: L)) (line i x t ht) else 0)
      c (c + a) (by linarith) (by
        intro t ht
        have ht' := hsub ht
        simpa only [dif_pos ht'] using (Dder t ht').mono hsub)
    have hz' := hsub (show z ∈ Set.Icc c (c + a) from ⟨hz.1.le, hz.2.le⟩)
    rw [dif_pos hz', show c + a - c = a by ring] at hzE
    refine ⟨line i x z hz', ?_⟩
    rw [Tinsert S i hi]
    have hval (k : Fin 3) : coordSlice (T S (v L)) i x (Y i k : ℝ) =
        T S (v L) (Function.update x i (Y i k)) := by simp [coordSlice, (Y i k).property]
    simp_rw [← hval]
    rw [he]
    change -(a * (D (c + a) - D c)) / 2 = _
    rw [hzE]
    change -(a * (a * _)) / 2 = -(a ^ 2 * _) / 2
    ring
  have endpoint (gamma : Fin r → ℝ) (hgamma : ∀ q, 0 ≤ gamma q ∧ gamma q ≤ 2)
      (hone : ∀ i j, 0 < gamma i → gamma i < 2 → 0 < gamma j → gamma j < 2 → i = j)
      (S : Finset (Fin r)) (L : List (Fin r))
      (hb : (L.length : ℝ) + (∑ i ∈ S, gamma i) < s) (x : UnitCube r) :
      |T S (v L) x| ≤ (2 : ℝ)^S.card * B * ∏ i ∈ S, (h i) ^ (gamma i) := by
    induction S using Finset.strongInductionOn generalizing L x with
    | _ S ih =>
      by_cases hn : S.Nonempty
      · by_cases he : ∃ i ∈ S, gamma i = 0 ∨ gamma i = 2
        · obtain ⟨i, hi, hgi⟩ := he
          let U := S.erase i
          have hiU : i ∉ U := Finset.notMem_erase i S
          have hUS : U ⊂ S := Finset.erase_ssubset hi
          have hIS : insert i U = S := Finset.insert_erase hi
          rw [← hIS, Finset.sum_insert hiU] at hb
          rw [← hIS, Finset.card_insert_of_notMem hiU, Finset.prod_insert hiU, pow_succ]
          let C := (2 : ℝ)^U.card * B * ∏ q ∈ U, (h q) ^ (gamma q)
          have hC : 0 ≤ C := by
            dsimp [C]
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun q _ => Real.rpow_nonneg (hh q).1.le _)
          rcases hgi with h0 | h2
          · rw [h0, Real.rpow_zero, one_mul]
            have hrest : (L.length : ℝ) + (∑ j ∈ U, gamma j) < s := by rw [h0, zero_add] at hb; exact hb
            rw [Tinsert U i hiU]
            calc
              _ ≤ ∑ k : Fin 3, |weight k * T U (v L) (Function.update x i (Y i k))| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin 3, |weight k| * C := by
                apply Finset.sum_le_sum
                intro k _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (ih U hUS L hrest _) (abs_nonneg _)
              _ = _ := by rw [← Finset.sum_mul, hwa]; dsimp [C]; ring
          · rw [h2] at hb ⊢
            have hsumU : 0 ≤ ∑ j ∈ U, gamma j := Finset.sum_nonneg (fun j _ => (hgamma j).1)
            have hrest : ((i :: i :: L).length : ℝ) + (∑ j ∈ U, gamma j) < s := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith
            have hlen : (i :: i :: L).length ≤ u := (hu _).2 (by linarith)
            obtain ⟨y, hy⟩ := Ttwo U i hiU L hlen x
            have hhbound : |T U (v (i :: i :: L)) y| ≤ C := ih U hUS _ hrest y
            rw [hy, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
            have he' := mul_le_mul_of_nonneg_left hhbound (sq_nonneg (h i / 2))
            have he'' : (h i / 2)^2 * C / 2 ≤ 2 * (h i)^2 * C := by
              have hp := mul_nonneg (sq_nonneg (h i)) hC
              linarith only [hp, show (h i / 2)^2 * C / 2 = (h i)^2 * C / 8 by ring,
                show 2 * (h i)^2 * C = 2 * ((h i)^2 * C) by ring]
            calc
              _ ≤ (h i / 2)^2 * C / 2 := div_le_div_of_nonneg_right he' (by norm_num)
              _ ≤ 2 * (h i)^2 * C := he''
              _ = _ := by dsimp [C]; ring
        · obtain ⟨i, hi⟩ := hn
          have hfr (j : Fin r) (hj : j ∈ S) : 0 < gamma j ∧ gamma j < 2 := by
            have hne : ¬(gamma j = 0 ∨ gamma j = 2) := fun h' => he ⟨j, hj, h'⟩
            exact ⟨lt_of_le_of_ne (hgamma j).1 (fun h' => hne (Or.inl h'.symm)),
              lt_of_le_of_ne (hgamma j).2 (fun h' => hne (Or.inr h'))⟩
          have hS : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj =>
            hone j i (hfr j hj).1 (hfr j hj).2 (hfr i hi).1 (hfr i hi).2⟩
          subst S
          simp only [Finset.sum_singleton] at hb
          rw [show ({i} : Finset (Fin r)) = insert i ∅ by rfl,
            Tinsert ∅ i (by simp)]
          simp only [Tempty, Finset.card_insert_of_notMem (show i ∉ (∅ : Finset (Fin r)) by simp),
            Finset.card_empty, zero_add, pow_one, Finset.prod_insert (show i ∉ (∅ : Finset (Fin r)) by simp),
            Finset.prod_empty, mul_one]
          have hpos := mul_nonneg hB (Real.rpow_nonneg (hh i).1.le (gamma i))
          linarith [hfraction L i x (gamma i) (hgamma i).1 (hgamma i).2 hb]
      · have hS := Finset.not_nonempty_iff_eq_empty.mp hn
        subst S
        simp only [Finset.sum_empty, add_zero] at hb
        simpa [Tempty] using hvbound L ((hu _).2 hb) x
  let Frac (b : Fin r → ℝ) := Finset.univ.filter (fun i => 0 < b i ∧ b i < 2)
  let cost (b : Fin r → ℝ) := ∑ i : Fin r, b i * Real.log (h i)
  have round (n : ℕ) (b : Fin r → ℝ) (hn : (Frac b).card = n)
      (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2) :
      ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧
        (∀ i j, 0 < c i → c i < 2 → 0 < c j → c j < 2 → i = j) ∧
        (∑ i, c i) = (∑ i, b i) ∧ cost c ≤ cost b := by
    induction n using Nat.strong_induction_on generalizing b with
    | h n ih =>
      by_cases hd : ∃ i j : Fin r, i ≠ j ∧ i ∈ Frac b ∧ j ∈ Frac b
      · obtain ⟨i, j, hij, hi, hj, hlog⟩ : ∃ i j : Fin r,
            i ≠ j ∧ i ∈ Frac b ∧ j ∈ Frac b ∧ Real.log (h i) ≤ Real.log (h j) := by
          obtain ⟨i, j, hne, hi, hj⟩ := hd
          rcases le_total (Real.log (h i)) (Real.log (h j)) with hle | hle
          · exact ⟨i, j, hne, hi, hj, hle⟩
          · exact ⟨j, i, hne.symm, hj, hi, hle⟩
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        let d := min (2 - b i) (b j)
        have hd0 : 0 ≤ d := le_min (by linarith [hi'.2]) (by linarith [hj'.1])
        have hdi : d ≤ 2 - b i := min_le_left _ _
        have hdj : d ≤ b j := min_le_right _ _
        let b' (q : Fin r) := b q + (if q = i then d else 0) - (if q = j then d else 0)
        have eI : b' i = b i + d := by simp [b', hij]
        have eJ : b' j = b j - d := by simp [b', hij.symm]
        have eO (q : Fin r) (hqi : q ≠ i) (hqj : q ≠ j) : b' q = b q := by simp [b', hqi, hqj]
        have hb' (q : Fin r) : 0 ≤ b' q ∧ b' q ≤ 2 := by
          by_cases hqi : q = i
          · subst q; rw [eI]; constructor <;> linarith [(hb i).1]
          by_cases hqj : q = j
          · subst q; rw [eJ]; constructor <;> linarith [(hb j).2]
          · rw [eO q hqi hqj]; exact hb q
        have hsub : Frac b' ⊆ Frac b := by
          intro q hq
          by_cases hqi : q = i
          · simpa only [hqi] using hi
          by_cases hqj : q = j
          · simpa only [hqj] using hj
          · simpa only [Frac, Finset.mem_filter, eO q hqi hqj] using hq
        have hne : Frac b' ≠ Frac b := by
          intro he
          rcases min_choice (2 - b i) (b j) with heI | heJ
          · have hi'' : i ∈ Frac b' := he ▸ hi
            have hx := (Finset.mem_filter.mp hi'').2.2
            change b' i < 2 at hx
            rw [eI, show d = 2 - b i from heI] at hx
            linarith
          · have hj'' : j ∈ Frac b' := he ▸ hj
            have hx := (Finset.mem_filter.mp hj'').2.1
            change 0 < b' j at hx
            rw [eJ, show d = b j from heJ] at hx
            linarith
        have hsmall : (Frac b').card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        obtain ⟨c, hc, hcf, hcs, hcc⟩ := ih _ hsmall b' rfl hb'
        have hs' : (∑ q, b' q) = ∑ q, b q := by
          simp only [b', Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel_right]
        have hc' : cost b' ≤ cost b := by
          have hcost : cost b' = cost b + d * Real.log (h i) - d * Real.log (h j) := by
            dsimp [cost, b']
            simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hterm (q k : Fin r) :
                (if q = k then d else 0) * Real.log (h q) =
                  if q = k then d * Real.log (h q) else 0 := by split <;> simp_all
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [hcost]
          linarith [mul_le_mul_of_nonneg_left hlog hd0]
        exact ⟨c, hc, hcf, hcs.trans hs', hcc.trans hc'⟩
      · refine ⟨b, hb, ?_, rfl, le_rfl⟩
        intro i j hi hi' hj hj'
        by_contra hne
        exact hd ⟨i, j, hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj'⟩⟩
  obtain ⟨gamma, hgbox, hgone, hgs, hgc⟩ := round _ beta rfl hbeta
  have hgs' : (∑ i, gamma i) < s := hgs ▸ hsum
  let x₀ : UnitCube r := point (fun _ => 1)
  have hEnd := endpoint gamma hgbox hgone Finset.univ [] (by simpa using hgs') x₀
  have hT : T Finset.univ (v []) x₀ =
      ∑ nu : Fin r → Fin 3, (∏ q : Fin r, weight (nu q)) * g (point nu) := by
    unfold T
    apply Finset.sum_congr rfl
    intro nu _
    have hx : P Finset.univ nu x₀ = point nu := by
      funext q
      simp only [P, Finset.mem_univ, if_true]
      rfl
    rw [hx]
    simp only [A, Finset.mem_univ, if_true, v, iteratedPartial]
  rw [hT, Finset.card_univ, Fintype.card_fin] at hEnd
  have hprodpos (b : Fin r → ℝ) : 0 < ∏ q : Fin r, (h q) ^ (b q) :=
    Finset.prod_pos fun q _ => Real.rpow_pos_of_pos (hh q).1 _
  have hlogprod (b : Fin r → ℝ) : Real.log (∏ q : Fin r, (h q) ^ (b q)) = cost b := by
    rw [Real.log_prod (fun q _ => (Real.rpow_pos_of_pos (hh q).1 (b q)).ne')]
    apply Finset.sum_congr rfl
    intro q _
    exact Real.log_rpow (hh q).1 _
  have hprodle : (∏ q : Fin r, (h q) ^ (gamma q)) ≤ ∏ q : Fin r, (h q) ^ (beta q) := by
    apply (Real.log_le_log_iff (hprodpos gamma) (hprodpos beta)).1
    rwa [hlogprod, hlogprod]
  exact hEnd.trans (mul_le_mul_of_nonneg_left hprodle (by positivity))
  /- @proof-region region.target-node.session.9e584a7b0f668967 end -/

end

end Statlib.Imported
