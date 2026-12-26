import Tent

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private def probeWeight {n m : ℕ} (j : Fin m → Fin n) (s : Vec m)
    (R : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun a b => if b = j a then R * s a else 0

private def probeHidden {n m : ℕ} (j : Fin m → Fin n) (s β : Vec m) (R : ℝ) :
    Affine (1+n) ((1+n)+m) :=
  ⟨Fin.append (1 : Matrix (Fin (1+n)) (Fin (1+n)) ℝ)
      (fun i => Fin.append ![0] (probeWeight j s R i)),
    Fin.append 0 (fun i => R * β i)⟩

private def probeRead {n m : ℕ} (v : Vec m) (b : ℝ) : Affine ((1+n)+m) (2+n) :=
  ⟨Fin.append
      ![Fin.append ((1 : Matrix (Fin (1+n)) (Fin (1+n)) ℝ) 0) 0, Fin.append 0 v]
      (fun i : Fin n => Fin.append ((1 : Matrix (Fin (1+n)) (Fin (1+n)) ℝ) (Fin.natAdd 1 i)) 0),
    (Fin.append ![0, b] 0)⟩

private theorem probeHidden_mulVec {n m : ℕ} (j : Fin m → Fin n) (s β : Vec m) (R : ℝ)
    (x : Vec (1+n)) :
    (probeHidden j s β R).weight *ᵥ x = Fin.append x fun i => R * s i * secondVec x (j i) := by
  funext i
  refine Fin.addCases (m := 1+n) (n := m) ?_ ?_ i
  · intro k
    simp [Matrix.mulVec, probeHidden, dotProduct, Matrix.one_apply]
  · intro k
    simp [Matrix.mulVec, dotProduct, probeHidden, Fin.sum_univ_add, probeWeight, secondVec,
      Finset.sum_ite_eq']

private theorem probeHidden_eval {n m : ℕ} (j : Fin m → Fin n) (s β : Vec m) {R : ℝ}
    (hR : 0 ≤ R) (H : ℝ) (z : Vec n) (hH : 0 ≤ H) (hz : ∀ i, 0 ≤ z i) :
    (fun i => relu ((probeHidden j s β R).eval (Fin.append ![H] z) i)) =
      Fin.append (Fin.append ![H] z) (fun i => R * relu (s i * z (j i) + β i)) := by
  simp only [Affine.eval, probeHidden_mulVec]
  funext i
  refine Fin.addCases (m := 1+n) (n := m) ?_ ?_ i
  · intro k
    refine Fin.addCases (m := 1) (n := n) ?_ ?_ k
    · intro k
      fin_cases k
      simp [probeHidden, relu_of_nonneg hH]
    · intro k
      simp [probeHidden, relu_of_nonneg (hz k)]
  · intro k
    simp only [Pi.add_apply, probeHidden, Fin.append_right, secondVec, Fin.append_right]
    rw [mul_assoc, ← mul_add]
    exact relu_smul ⟨R, hR⟩ _

private theorem probeRead_mulVec {n m : ℕ} (v : Vec m) (b : ℝ) (x : Vec ((1+n)+m)) :
    (probeRead v b).weight *ᵥ x =
      Fin.append ![firstVec x 0, ∑ i, v i * secondVec x i] (secondVec (firstVec x)) := by
  funext i
  refine Fin.addCases (m := 2) (n := n) ?_ ?_ i
  · intro k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, probeRead, Fin.sum_univ_add, firstVec, secondVec, Matrix.one_apply]
  · intro k
    simp [Matrix.mulVec, dotProduct, probeRead, Fin.sum_univ_add, firstVec, secondVec, Matrix.one_apply]

private theorem probeRead_eval {n m : ℕ} (v : Vec m) (b H : ℝ) (z : Vec n) (y : Vec m) :
    (probeRead v b).eval (Fin.append (Fin.append ![H] z) y) =
      Fin.append ![H, b + ∑ i, v i * y i] z := by
  rw [Affine.eval, probeRead_mulVec]
  funext i
  refine Fin.addCases (m := 2) (n := n) ?_ ?_ i
  · intro k
    fin_cases k
    · simp [probeRead, firstVec, secondVec]
      exact Fin.append_left ![H] z 0
    · simp [probeRead, firstVec, secondVec, add_comm]
  · intro k
    simp [probeRead, firstVec, secondVec]

private theorem masked_sum_squares {n : ℕ} (I : Finset (Fin n)) (x : Vec n) :
    ∑ i, (maskVec I x i)^2 ≤ ∑ i, (x i)^2 := by
  exact Finset.sum_le_sum fun j _ => by
    by_cases hj : j ∈ I <;> simp [maskVec, hj, sq_nonneg]

private theorem probeHidden_factor {n m : ℕ} (j : Fin m → Fin n) (s β : Vec m) (R : ℝ)
    (hs : ∀ i, (s i)^2 = 1)
    (hop : ∀ a b, a ≠ b → j a = j b → s a = -s b ∧ β a = -β b) :
    (splitFactor (probeHidden j s β R).weight (probeHidden j s β R).selections
        (fullSelection (1+n)) : ℝ) ≤ Real.sqrt (1+R^2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.sqrt_nonneg _)
  intro I hI J hJ x
  have ha := Affine.mem_selections.mp hI
  have hJu : J = Finset.univ := by simpa [fullSelection] using hJ
  subst J
  have hinj : Set.InjOn j (↑(secondSelection I) : Set (Fin m)) := by
    intro a hA b hB he
    by_contra hne
    have hop' := hop a b hne he
    apply ha _ (mem_secondSelection.mp hA) _ (mem_secondSelection.mp hB)
      (fun h => hne ((Fin.natAddEmb (1+n)).injective h))
    refine ⟨?_, ?_⟩
    · intro k
      refine Fin.addCases (m := 1) (n := n) ?_ ?_ k
      · intro l
        simp [probeHidden]
      · intro l
        by_cases hl : l = j b
        · simp [probeHidden, probeWeight, ← he, hl.trans he.symm, hop'.1]
        · simp [probeHidden, probeWeight, he, hl]
    · simp [probeHidden, hop'.2]
  rw [masked_mulVec, show maskVec Finset.univ x = x by ext i; simp [maskVec], probeHidden_mulVec,
    Real.sq_sqrt (by positivity), Fin.sum_univ_add]
  have hbase :
      ∑ i : Fin (1+n), (maskVec I (Fin.append x (fun a => R * s a * secondVec x (j a)))
          (Fin.castAdd m i))^2 ≤ ∑ i, (x i)^2 := by
    simpa [maskVec] using masked_sum_squares (firstSelection I) x
  have hprobes :
      ∑ i : Fin m, (maskVec I (Fin.append x (fun a => R * s a * secondVec x (j a)))
          (Fin.natAdd (1+n) i))^2 ≤ R^2 * ∑ i : Fin n, (secondVec x i)^2 := by
    calc
      _ = R^2 * ∑ i ∈ secondSelection I, (secondVec x (j i))^2 := by
        rw [Finset.mul_sum, secondSelection, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : Fin.natAdd (1+n) i ∈ I
        · simp [maskVec, hi, mul_pow, hs]
        · simp [maskVec, hi]
      _ = R^2 * ∑ i ∈ (secondSelection I).image j, (secondVec x i)^2 := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun a _ _ => sq_nonneg _)) (sq_nonneg _)
  have hx :
      ∑ i : Fin n, (secondVec x i)^2 ≤ ∑ i : Fin (1+n), (x i)^2 := by
    rw [Fin.sum_univ_add]
    simpa only [secondVec] using le_add_of_nonneg_left
      (Finset.sum_nonneg (fun i _ => sq_nonneg (x (Fin.castAdd n i))))
  rw [add_mul, one_mul]
  exact add_le_add hbase (hprobes.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _)))

private theorem probeRead_factor {n m : ℕ} (j : Fin m → Fin n) (s β : Vec m) (R : ℝ)
    (v : Vec m) (b : ℝ)
    (hv : ∀ I, (probeHidden j s β R).admissible I →
      ∑ i : Fin m, (maskVec (secondSelection I) v i)^2 ≤ 1) :
    (splitFactor (probeRead (n := n) v b).weight (fullSelection (2+n))
        (probeHidden j s β R).selections : ℝ) ≤ 1 := by
  apply splitFactor_le_of_sq _ _ _ zero_le_one
  intro I hI J hJ x
  have hIu : I = Finset.univ := by simpa [fullSelection] using hI
  subst I
  rw [masked_mulVec, show ∀ y : Vec (2+n), maskVec Finset.univ y = y by
    intro y; ext i; simp [maskVec], probeRead_mulVec]
  have he (i : Fin m) : v i * secondVec (maskVec J x) i =
      maskVec (secondSelection J) v i * secondVec x i := by
    by_cases hi : Fin.natAdd (1+n) i ∈ J <;> simp [maskVec, secondVec, hi]
  simp_rw [he]
  rw [Fin.sum_univ_add (a := 2) (b := n), Fin.sum_univ_two, Fin.sum_univ_add (a := 1+n) (b := m),
    one_pow, one_mul]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc :
      (∑ i : Fin m, maskVec (secondSelection J) v i * secondVec x i)^2 ≤
        ∑ i : Fin m, (secondVec x i)^2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (maskVec (secondSelection J) v)
      (secondVec x)).trans (by
      simpa using mul_le_mul_of_nonneg_right (hv J (Affine.mem_selections.mp hJ))
        (Finset.sum_nonneg fun i _ => sq_nonneg (secondVec x i)))
  have hb :
      (firstVec (maskVec J x) 0)^2 + ∑ i : Fin n, (secondVec (firstVec (maskVec J x)) i)^2
        ≤ ∑ i : Fin (1+n), (x (Fin.castAdd m i))^2 := by
    have he' : firstVec (maskVec J x) = maskVec (firstSelection J) (firstVec x) := by
      funext i
      simp [maskVec, firstVec]
    rw [he']
    have hu := masked_sum_squares (firstSelection J) (firstVec x)
    rw [Fin.sum_univ_add (a := 1) (b := n), Fin.sum_univ_one] at hu
    exact hu
  change (∑ i : Fin m, maskVec (secondSelection J) v i * secondVec x i)^2 ≤
    ∑ i : Fin m, (x (Fin.natAdd (1+n) i))^2 at hc
  linarith

private noncomputable def probeUpdate {n m : ℕ} (maximum : Bool)
    (j : Fin m → Fin n) (s β w : Vec m) (R b : ℝ) : Network (1+n) (1+n) :=
  (maxMinCarry maximum n).comp
    (.hidden (probeHidden j s β R) (.output (probeRead (fun i => w i / R) b)))

private theorem probeUpdate_eval {n m : ℕ} (maximum : Bool)
    (j : Fin m → Fin n) (s β w : Vec m) {R : ℝ} (b : ℝ)
    (hR : 0 ≤ R) (hzero : R = 0 → ∀ i, w i = 0)
    {H : ℝ} {z : Vec n} (hH : 0 ≤ H) (hz : ∀ i, 0 ≤ z i) :
    (probeUpdate maximum j s β w R b).eval (Fin.append ![H] z) =
      let v := b + ∑ i, w i * relu (s i * z (j i) + β i)
      Fin.append ![if maximum then max H v else min H v] z := by
  rw [probeUpdate, Network.eval_comp]
  simp only [Network.eval]
  rw [probeHidden_eval j s β hR H z hH hz, probeRead_eval, maxMinCarry_eval _ _ _ _ _ hz]
  have he (i : Fin m) : w i / R * (R * relu (s i * z (j i) + β i)) =
      w i * relu (s i * z (j i) + β i) := by
    by_cases h : R = 0
    · simp [hzero h i]
    · rw [← mul_assoc, div_mul_cancel₀ _ h]
  simp_rw [he]

private theorem probeUpdate_depth {n m : ℕ} (maximum : Bool)
    (j : Fin m → Fin n) (s β w : Vec m) (R b : ℝ) :
    (probeUpdate maximum j s β w R b).depth = 2 := by
  rw [probeUpdate, Network.depth_comp]
  rfl

private theorem probeUpdate_width {n m : ℕ} (maximum : Bool)
    (j : Fin m → Fin n) (s β w : Vec m) (R b : ℝ) :
    (probeUpdate maximum j s β w R b).width ≤ max (1+n+m) (4+n) := by
  apply (Network.width_comp_le _ _).trans
  apply max_le (le_max_of_le_right (maxMinCarry_width_le _ _))
  simp only [Network.width]
  omega

private theorem probeUpdate_ssnp {n m : ℕ} (maximum : Bool)
    (j : Fin m → Fin n) (s β w : Vec m) (R b : ℝ)
    (hs : ∀ i, (s i)^2 = 1)
    (hop : ∀ a b, a ≠ b → j a = j b → s a = -s b ∧ β a = -β b)
    (hw : ∀ I, (probeHidden j s β R).admissible I →
      ∑ i : Fin m, (maskVec (secondSelection I) w i)^2 ≤ R^2) :
    ((probeUpdate maximum j s β w R b).ssnp : ℝ) ≤ Real.sqrt (1+R^2) := by
  have hn (I : Finset (Fin (1+n+m))) (hI : (probeHidden j s β R).admissible I) :
      ∑ i : Fin m, (maskVec (secondSelection I) (fun i => w i / R) i)^2 ≤ 1 := by
    by_cases h0 : R = 0
    · simp [h0, maskVec]
    · have he (i : Fin m) :
          maskVec (secondSelection I) (fun i => w i / R) i =
            maskVec (secondSelection I) w i / R := by
        by_cases hi : i ∈ secondSelection I <;> simp [maskVec, hi]
      simp_rw [he, div_pow]
      rw [← Finset.sum_div]
      exact (div_le_one (sq_pos_of_ne_zero h0)).mpr (hw I hI)
  have hmax : ((maxMinCarry maximum n).ssnp : ℝ) ≤ 1 := by
    exact_mod_cast maxMinCarry_ssnp maximum n
  let A : Network (1+n) (2+n) :=
    .hidden (probeHidden j s β R) (.output (probeRead (fun i => w i / R) b))
  have hA : (A.ssnp : ℝ) ≤ Real.sqrt (1+R^2) := by
    simp only [A, Network.ssnp, Network.splitProductFrom, NNReal.coe_mul]
    exact (mul_le_mul (probeHidden_factor j s β R hs hop)
      (probeRead_factor j s β R _ b hn) (by positivity) (Real.sqrt_nonneg _)).trans
        (mul_one _).le
  exact (Network.ssnp_comp_le_real _ _).trans
    ((mul_le_mul hmax hA (by positivity) zero_le_one).trans (one_mul _).le)

noncomputable def multivariateReset {n : ℕ} (r β : Vec n) : Network (1+n) (1+n) :=
  probeUpdate false id (fun _ => -1) β r (Real.sqrt (∑ i, (r i)^2)) 0

theorem multivariateReset_eval {n : ℕ} (r β : Vec n) {H : ℝ} {z : Vec n}
    (hH : 0 ≤ H) (hz : ∀ i, 0 ≤ z i) :
    (multivariateReset r β).eval (Fin.append ![H] z) =
      Fin.append ![min H (∑ i, r i * relu (β i - z i))] z := by
  have hzero (h : Real.sqrt (∑ i, (r i)^2) = 0) (i : Fin n) : r i = 0 := by
    have he := (Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ => sq_nonneg (r j))).mp h
    have hi := Finset.single_le_sum (f := fun j => (r j)^2)
      (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i)
    nlinarith
  rw [multivariateReset, probeUpdate_eval false id _ _ _ _ (Real.sqrt_nonneg _) hzero hH hz]
  simp [sub_eq_add_neg, add_comm]

theorem multivariateReset_size {n : ℕ} (r β : Vec n) :
    (multivariateReset r β).depth = 2 ∧ (multivariateReset r β).width ≤ max (1+n+n) (4+n) :=
  ⟨probeUpdate_depth _ _ _ _ _ _ _, probeUpdate_width _ _ _ _ _ _ _⟩

theorem multivariateReset_ssnp {n : ℕ} (r β : Vec n) :
    ((multivariateReset r β).ssnp : ℝ) ≤ Real.sqrt (1 + ∑ i, (r i)^2) := by
  have h := probeUpdate_ssnp false id (fun _ => -1) β r (Real.sqrt (∑ i, (r i)^2)) 0
    (fun _ => by norm_num) (fun _ _ hne he => (hne he).elim)
    (fun I _ => by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (r i))]
      exact masked_sum_squares (secondSelection I) r)
  simpa only [multivariateReset, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (r i))]
    using h

private def maskColumn (n : ℕ) : Fin (2+n) → Fin (1+n) :=
  Fin.append ![0, 0] (Fin.natAdd 1)

private def maskSign (n : ℕ) : Vec (2+n) :=
  Fin.append ![1, -1] (fun _ => -1)

private def maskBias {n : ℕ} (t : ℝ) (β : Vec n) : Vec (2+n) :=
  Fin.append ![-t, t] β

private def maskRead {n : ℕ} (c : ℝ) (M : Vec n) : Vec (2+n) :=
  Fin.append ![-c, -c] (fun i => -M i)

private noncomputable def maskScale {n : ℕ} (c : ℝ) (M : Vec n) : ℝ :=
  Real.sqrt (c^2 + ∑ i, (M i)^2)

private theorem maskScale_sq {n : ℕ} (c : ℝ) (M : Vec n) :
    (maskScale c M)^2 = c^2 + ∑ i, (M i)^2 :=
  Real.sq_sqrt (by positivity)

private theorem maskColumn_eq {n : ℕ} {a b : Fin (2+n)}
    (hne : a ≠ b) (h : maskColumn n a = maskColumn n b) :
    (a = Fin.castAdd n 0 ∧ b = Fin.castAdd n 1) ∨
      (a = Fin.castAdd n 1 ∧ b = Fin.castAdd n 0) := by
  revert hne h
  refine Fin.addCases (m := 2) (n := n) ?_ ?_ a <;> intro i <;>
    refine Fin.addCases (m := 2) (n := n) ?_ ?_ b <;> intro k hn hk
  · fin_cases i <;> fin_cases k <;> simp_all
  · fin_cases i <;> exfalso <;>
      have he := congrArg Fin.val hk <;> simp [maskColumn] at he <;> omega
  · fin_cases k <;> exfalso <;>
      have he := congrArg Fin.val hk <;> simp [maskColumn] at he
  · have he : i = k := by simpa [maskColumn] using hk
    exact (hn (he ▸ rfl)).elim

private theorem maskOpposite {n : ℕ} (t : ℝ) (β : Vec n) {a b : Fin (2+n)}
    (hne : a ≠ b) (h : maskColumn n a = maskColumn n b) :
    maskSign n a = -maskSign n b ∧ maskBias t β a = -maskBias t β b := by
  rcases maskColumn_eq hne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [maskSign, maskBias]

noncomputable def multivariateMaskedTent {n : ℕ} (c t h : ℝ) (M β : Vec n) :
    Network (1+(1+n)) (1+(1+n)) :=
  probeUpdate true (maskColumn n) (maskSign n) (maskBias t β) (maskRead c M)
    (maskScale c M) (c*h/2)

theorem multivariateMaskedTent_eval {n : ℕ} (c t h : ℝ) (M β : Vec n)
    {H x : ℝ} {z : Vec n} (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i) :
    (multivariateMaskedTent c t h M β).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![max H (c * tentCandidate t h x - ∑ i, M i * relu (β i - z i))]
        (Fin.append ![x] z) := by
  have hzero (he : maskScale c M = 0) (i : Fin (2+n)) : maskRead c M i = 0 := by
    have hs := maskScale_sq c M
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have hn : 0 ≤ ∑ j, (M j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : c = 0 := by nlinarith
    refine Fin.addCases (m := 2) (n := n) ?_ ?_ i
    · intro j
      fin_cases j <;> simp [maskRead, hc]
    · intro j
      have hm := Finset.single_le_sum (f := fun k => (M k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hj : M j = 0 := by nlinarith
      simp [maskRead, hj]
  have hnonneg (i : Fin (1+n)) : 0 ≤ Fin.append ![x] z i := by
    refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
    · intro j
      fin_cases j
      simpa only [Fin.append_left, Matrix.cons_val_zero] using hx
    · intro j
      simpa only [Fin.append_right] using hz j
  have hR : 0 ≤ maskScale c M := Real.sqrt_nonneg _
  rw [multivariateMaskedTent, probeUpdate_eval _ _ _ _ _ _ hR hzero hH hnonneg]
  have hv : Fin.append ![x] z (0 : Fin (1+n)) = x := Fin.append_left ![x] z 0
  simp only [if_true, Fin.sum_univ_add, Fin.sum_univ_two, maskRead, maskSign, maskBias, maskColumn,
    Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one, hv,
    one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg, Finset.sum_neg_distrib]
  congr 3
  unfold tentCandidate
  ring

theorem multivariateMaskedTent_size {n : ℕ} (c t h : ℝ) (M β : Vec n) :
    (multivariateMaskedTent c t h M β).depth = 2 ∧
      (multivariateMaskedTent c t h M β).width ≤ max (4+2*n) (5+n) := by
  refine ⟨probeUpdate_depth _ _ _ _ _ _ _, (probeUpdate_width _ _ _ _ _ _ _).trans ?_⟩
  omega

theorem multivariateMaskedTent_ssnp {n : ℕ} (c t h : ℝ) (M β : Vec n) :
    ((multivariateMaskedTent c t h M β).ssnp : ℝ) ≤ Real.sqrt (1 + c^2 + ∑ i, (M i)^2) := by
  have hs (i : Fin (2+n)) : (maskSign n i)^2 = 1 := by
    refine Fin.addCases (m := 2) (n := n) ?_ ?_ i
    · intro j
      fin_cases j <;> norm_num [maskSign]
    · intro j
      norm_num [maskSign]
  have hw (I) (hI : (probeHidden (maskColumn n) (maskSign n) (maskBias t β)
        (maskScale c M)).admissible I) :
      ∑ i, (maskVec (secondSelection I) (maskRead c M) i)^2 ≤ (maskScale c M)^2 := by
    let a : Fin (2+n) := Fin.castAdd n 0
    let b : Fin (2+n) := Fin.castAdd n 1
    have hp : ¬ (a ∈ secondSelection I ∧ b ∈ secondSelection I) := by
      rintro ⟨ha, hb⟩
      apply hI _ (mem_secondSelection.mp ha) _ (mem_secondSelection.mp hb)
      · intro he
        have hab : a = b := (Fin.natAddEmb (1+(1+n))).injective he
        exact (show (0 : ℕ) ≠ 1 by decide) (congrArg Fin.val hab)
      · constructor
        · intro k
          refine Fin.addCases (m := 1) (n := 1+n) ?_ ?_ k
          · intro l
            simp [probeHidden]
          · intro l
            by_cases hl : l = 0 <;>
              simp [probeHidden, probeWeight, maskColumn, maskSign, a, b, hl]
        · simp [probeHidden, maskBias, a, b]
    rw [maskScale_sq, Fin.sum_univ_add, Fin.sum_univ_two]
    apply add_le_add
    · by_cases ha : a ∈ secondSelection I <;> by_cases hb : b ∈ secondSelection I
      · exact (hp ⟨ha, hb⟩).elim
      all_goals simp [maskVec, maskRead, ← show a = Fin.castAdd n 0 from rfl,
        ← show b = Fin.castAdd n 1 from rfl, ha, hb, a, b, sq_nonneg]
    · apply Finset.sum_le_sum
      intro i _
      by_cases hi : Fin.natAdd 2 i ∈ secondSelection I <;> simp [maskVec, maskRead, hi, sq_nonneg]
  have he := probeUpdate_ssnp true (maskColumn n) (maskSign n) (maskBias t β) (maskRead c M)
    (maskScale c M) (c*h/2) hs (fun _ _ => maskOpposite t β) hw
  simpa only [multivariateMaskedTent, maskScale_sq, ← add_assoc] using he

theorem multivariateReset_current {n : ℕ} (r β : Vec n) {H : ℝ} {z : Vec n}
    (hH : 0 ≤ H) (hz : ∀ i, 0 ≤ z i) (hcell : ∀ i, β i ≤ z i) :
    (multivariateReset r β).eval (Fin.append ![H] z) = Fin.append ![0] z := by
  rw [multivariateReset_eval r β hH hz]
  simp [relu, fun i => max_eq_right (sub_nonpos.mpr (hcell i)), min_eq_right hH]

theorem multivariateReset_preserves {n : ℕ} (r α β : Vec n) {B H : ℝ} {z : Vec n}
    (hH : H ∈ Set.Icc 0 B) (hz : ∀ i, 0 ≤ z i) (hr : ∀ i, 0 ≤ r i)
    (hgap : ∀ i, B ≤ r i * (β i - α i)) (hpast : ∃ i, z i ≤ α i) :
    (multivariateReset r β).eval (Fin.append ![H] z) = Fin.append ![H] z := by
  rw [multivariateReset_eval r β hH.1 hz]
  obtain ⟨i, hi⟩ := hpast
  have h : H ≤ ∑ j, r j * relu (β j - z j) :=
    hH.2.trans ((hgap i).trans ((mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hi _).trans (le_max_left _ _)) (hr i)).trans
      (Finset.single_le_sum (f := fun j => r j * relu (β j - z j))
        (fun j _ => mul_nonneg (hr j) (le_max_right _ _))
        (Finset.mem_univ i))))
  rw [min_eq_left h]

theorem multivariateMaskedTent_current {n : ℕ} (c t h : ℝ) (M β : Vec n)
    {H x : ℝ} {z : Vec n} (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hcell : ∀ i, β i ≤ z i) :
    (multivariateMaskedTent c t h M β).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![max H (c * tentCandidate t h x)] (Fin.append ![x] z) := by
  rw [multivariateMaskedTent_eval c t h M β hH hx hz]
  simp [relu, fun i => max_eq_right (sub_nonpos.mpr (hcell i))]

theorem multivariateMaskedTent_preserves {n : ℕ} (c t h : ℝ) (M α β : Vec n)
    {H x : ℝ} {z : Vec n} (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hM : ∀ i, 0 ≤ M i) (hgap : ∀ i, c * tentCandidate t h x ≤ M i * (β i - α i))
    (hpast : ∃ i, z i ≤ α i) :
    (multivariateMaskedTent c t h M β).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![H] (Fin.append ![x] z) := by
  rw [multivariateMaskedTent_eval c t h M β hH hx hz]
  obtain ⟨i, hi⟩ := hpast
  have h : c * tentCandidate t h x ≤ ∑ j, M j * relu (β j - z j) :=
    (hgap i).trans ((mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hi _).trans (le_max_left _ _)) (hM i)).trans
      (Finset.single_le_sum (f := fun j => M j * relu (β j - z j))
        (fun j _ => mul_nonneg (hM j) (le_max_right _ _))
        (Finset.mem_univ i)))
  rw [max_eq_left ((sub_nonpos.mpr h).trans hH)]

end LipschitzApproximation
