import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

theorem paper_1cf3f453579142fc9a749ecab4ca04e3
    (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s) :
    let u : ℕ := Nat.ceil s - 1
    ∃ (A c : ℝ) (W : ℕ) (Gamma : ℝ),
      1 ≤ A ∧ 0 < c ∧ 0 < W ∧ 1 ≤ Gamma ∧
        ∀ (J : ℕ), 0 < J →
          let K : ℕ := 2 ^ J
          ∀ (f : UnitCube d → ℝ), f ∈ HolderClass d s 1 →
            ∀ (alpha : Fin d → ℕ),
              let r : ℕ := ∑ j : Fin d, alpha j
              d + 1 ≤ r → r ≤ u →
                ∀ (L : ℕ), A * (K : ℝ) ^ d ≤ (L : ℝ) →
                  ∃ Phi : (Fin d → ℝ) → ℝ, Phi ∈ SSNN d L W Gamma ∧
                    ∀ x : UnitCube d,
                      |Phi (fun j => (x j : ℝ)) -
                          taylorComponent K (pow_pos (by decide : 0 < (2 : ℕ)) J) alpha f x| ≤
                        (2 : ℝ) ^ (d + 2) * (K : ℝ) ^ (-(r : ℤ)) *
                          Real.rpow 2 (-c * (L : ℝ) / (K : ℝ) ^ d)
:= by
  /- @proof-region region.root.088ae50415ee begin -/
  let u := Nat.ceil s - 1
  change ∃ (A c : ℝ) (W : ℕ) (Gamma : ℝ), _
  by_cases hu : u < d + 1
  · refine ⟨1, 1, 1, 1, le_rfl, by norm_num, by decide, le_rfl, ?_⟩
    intro J hJ K f hf alpha r hrd hru
    exact False.elim (by omega)
  let n := d + u
  let m := Nat.clog 2 n
  let b := Nat.ceil (Real.logb 2 (90 * ((21 / 10 : ℝ) ^ m - 1)))
  let C : ℝ := 2 ^ (d + 2) * Real.sqrt (n : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ m
  let w := 10 * n * 2 ^ d
  let B : ℝ := (3 / 2 : ℝ) ^ d * (m * (b + 1) + 4 : ℕ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw : 0 < w := by dsimp [w, n]; positivity
  have hB : 1 ≤ B := by
    have h₁ : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h₂ : (1 : ℝ) ≤ (↑(m * (b + 1) + 4) : ℝ) := by exact_mod_cast (show 1 ≤ m * (b + 1) + 4 by omega)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  refine ⟨2 * B, 1 / B, w + d + 1, Real.exp (C * (3 / 2 : ℝ) ^ d), by linarith,
    by positivity, by omega, ?_, ?_⟩
  · exact Real.one_le_exp (by positivity)
  intro J hJ K f hf alpha r hrd hru L hL
  have hK : 2 ≤ K := by
    dsimp [K]
    cases J with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      have : 0 < (2 : ℕ) ^ j := by positivity
      omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let h : ℝ := 1 / (K : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh₂ : h ≤ 1 / 2 := by dsimp [h]; exact one_div_le_one_div_of_le (by norm_num) hKR
  let a : (Fin d → Fin (K + 1)) → ℝ := fun tau =>
    multiPartial alpha f (gridVertex K (by omega) tau) / ((∏ j, Nat.factorial (alpha j) : ℕ) : ℝ)
  have ha (tau : Fin d → Fin (K + 1)) : |a tau| ≤ 1 := by
    have hfac : (1 : ℕ) ≤ ∏ j : Fin d, Nat.factorial (alpha j) := by
      have hp : 0 < ∏ j : Fin d, Nat.factorial (alpha j) := Finset.prod_pos (fun j _ => Nat.factorial_pos _)
      omega
    have hfac' : (1 : ℝ) ≤ ((∏ j : Fin d, Nat.factorial (alpha j) : ℕ) : ℝ) := by exact_mod_cast hfac
    have hpartial := (hf.1 alpha hru).2 (gridVertex K (by omega) tau)
    dsimp [a]
    rw [abs_div, abs_of_pos (by linarith : 0 < ((∏ j : Fin d, Nat.factorial (alpha j) : ℕ) : ℝ))]
    apply (div_le_iff₀ (by linarith)).2
    simpa only [one_mul] using hpartial.trans hfac'
  classical
  let V := Fin d → Fin (K + 1)
  let t := (K + 1) ^ d
  let e : Fin t ≃ V := (Fintype.equivFinOfCardEq (by
    dsimp [V, t]; rw [Fintype.card_fun]; simp)).symm
  have ht : 0 < t := by dsimp [t]; positivity
  have overlap (x : UnitCube d) :
      (Finset.univ.filter (fun i : Fin t => 0 < gridHat K (e i) x)).card ≤ 2 ^ d := by
    let k (j : Fin d) := ⌊(K : ℝ) * (x j : ℝ)⌋₊
    have hcoord (i : Fin t) (hi : 0 < gridHat K (e i) x) (j : Fin d) :
        (e i j).val = k j ∨ (e i j).val = k j + 1 := by
      have hp : 0 < max (1 - |(K : ℝ) * (x j : ℝ) - ((e i j).val : ℝ)|) 0 := by
        by_contra! hn
        have hz : max (1 - |(K : ℝ) * (x j : ℝ) - ((e i j).val : ℝ)|) 0 = 0 :=
          le_antisymm hn (le_max_right _ _)
        have : gridHat K (e i) x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
        linarith
      have hab : |(K : ℝ) * (x j : ℝ) - ((e i j).val : ℝ)| < 1 := by
        by_contra! hn
        rw [max_eq_right (by linarith)] at hp
        linarith
      have hlo : (k j : ℝ) ≤ (K : ℝ) * (x j : ℝ) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (x j).2.1)
      have hhi : (K : ℝ) * (x j : ℝ) < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
      obtain ⟨hl, hr⟩ := abs_lt.mp hab
      have hl' : k j < (e i j).val + 1 := by exact_mod_cast (show (k j : ℝ) < ((e i j).val : ℝ) + 1 by linarith)
      have hr' : (e i j).val < k j + 2 := by exact_mod_cast (show ((e i j).val : ℝ) < (k j : ℝ) + 2 by linarith)
      omega
    let enc (i : Fin t) (j : Fin d) : Fin 2 := if (e i j).val = k j then 0 else 1
    calc
      _ ≤ (Finset.univ : Finset (Fin d → Fin 2)).card := by
        apply Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _)
        intro i hi i' hi' heq
        have hip : 0 < gridHat K (e i) x := by simpa using hi
        have hip' : 0 < gridHat K (e i') x := by simpa using hi'
        apply e.injective
        funext j
        apply Fin.ext
        have hj := congrFun heq j
        rcases hcoord i hip j with h₀ | h₁ <;> rcases hcoord i' hip' j with h₀' | h₁'
        · exact h₀.trans h₀'.symm
        · simp [enc, h₀, h₁'] at hj
        · simp [enc, h₁, h₀'] at hj
        · exact h₁.trans h₁'.symm
      _ = 2 ^ d := by simp
  let P : ℝ := B * (K : ℝ) ^ d
  have hP : 0 < P := by dsimp [P]; positivity
  have hL' : 2 * P ≤ (L : ℝ) := by dsimp [P]; rw [← mul_assoc]; exact hL
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < (L : ℝ) by linarith)
  let q : ℝ := (L : ℝ) / (2 * P)
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * P)).2
    simpa using hL'
  let M := ⌊q⌋₊
  have hM : 1 ≤ M := Nat.le_floor (by simpa using hq)
  have hMq : (M : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hqM : q < (M : ℝ) + 1 := Nat.lt_floor_add_one q
  let D := m * (M + b) + 3
  let E := D + 1
  have hD : 0 < D := by dsimp [D]; omega
  have hE : 0 < E := by dsimp [E]; omega
  let g (i : Fin t) := C * |a (e i)| * h ^ (r - 1)
  let v (i : Fin t) := gridVertex K (by omega) (e i)
  let term (i : Fin t) (x : UnitCube d) : ℝ :=
    a (e i) * gridHat K (e i) x * ∏ j, ((x j : ℝ) - (v i j : ℝ)) ^ alpha j
  let ind (x : UnitCube d) (i : Fin t) : ℝ := if 0 < gridHat K (e i) x then 1 else 0
  let err : ℝ := (2 : ℝ) ^ (-(2 * (M : ℤ)))
  have hg (i : Fin t) : 0 ≤ g i := by dsimp [g]; positivity
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hbranch (i : Fin t) : ∃ N : ReLUNet d D,
      (∀ k : Fin (D + 2), N.p k.val ≤ w) ∧ N.ssnp ≤ g i ∧
      N.eval (fun j => (v i j : ℝ)) = 0 ∧
      ∀ x : UnitCube d,
        |N.eval (fun j => (x j : ℝ))| ≤ |a (e i)| * h ^ r * ind x i ∧
        |N.eval (fun j => (x j : ℝ)) - term i x| ≤ |a (e i)| * h ^ r * err * ind x i :=
    signed_nodal_branch_3c20dfa7 d K u M (by omega) hK (by omega) hM (e i) alpha (a (e i)) (by omega) hru
  choose N hNw hNg hNz hNb using hbranch
  let y (x : UnitCube d) : Fin d → ℝ := fun j => (x j : ℝ)
  let T (i : Fin t) (x : UnitCube d) := (N i).eval (y x)
  have hup (i : Fin t) : ∃ U : VectorReLUNet (d + 1) (d + 1) E,
      (∀ k : Fin (E + 2), U.p k.val ≤ w + d + 1) ∧ U.ssnp ≤ 1 + g i ∧
      ∀ (x : UnitCube d) (S : ℝ), 0 ≤ S → 0 ≤ S + T i x →
        U.eval (Fin.snoc (y x) S) = Fin.snoc (y x) (S + T i x) :=
    balanced_accumulator_update_0753a64e d D w hd hD (N i) (hNw i) (g i) (hg i) (hNg i) ⟨v i, hNz i⟩
  choose U hUw hUg hUeval using hup
  obtain ⟨R, hRw, hRg, hReval⟩ := serial_vector_relu_assembly_114ca97f d E t (w + d + 1)
    hd hE ht (by omega) U hUw (fun i => 1 + g i) (fun i => by have := hg i; linarith) hUg
  have support_sum (x : UnitCube d) (s₀ : Finset (Fin t)) (F : Fin t → ℝ) (z : ℝ)
      (hz : 0 ≤ z) (hF : ∀ i, |F i| ≤ z * ind x i) :
      |∑ i ∈ s₀, F i| ≤ (2 : ℝ) ^ d * z := by
    have hcard : (s₀.filter fun i => 0 < gridHat K (e i) x).card ≤ 2 ^ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _))).trans (overlap x)
    calc
      _ ≤ ∑ i ∈ s₀, |F i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s₀, z * ind x i := Finset.sum_le_sum (fun i _ => hF i)
      _ = ∑ i ∈ s₀.filter (fun i => 0 < gridHat K (e i) x), z := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < gridHat K (e i) x <;> simp [ind, hi]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hz
  have hsmall : (2 : ℝ) ^ d * h ^ r ≤ 1 / 2 := by
    have hpow (j : ℕ) : h ^ j ≤ 1 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right ih hh.le]
    have hr' : r = d + (r - d) := by omega
    have hr'' : r - d = (r - d - 1) + 1 := by omega
    calc
      (2 : ℝ) ^ d * h ^ r = (2 * h) ^ d * h ^ (r - d) := by
        conv_lhs => rw [show h ^ r = h ^ d * h ^ (r - d) by rw [← pow_add, ← hr']]
        rw [mul_pow, mul_assoc]
      _ ≤ 1 * (1 / 2) := by
        apply mul_le_mul
        · simpa using pow_le_pow_left₀ (show 0 ≤ 2 * h by positivity) (show 2 * h ≤ 1 by linarith) d
        · rw [hr'', pow_succ]
          exact (mul_le_mul_of_nonneg_right (hpow _) hh.le).trans (by simpa using hh₂)
        · positivity
        · norm_num
      _ = _ := one_mul _
  let S (x : UnitCube d) (p : Finset (Fin t)) : ℝ := 1 + ∑ i ∈ p, T i x
  have hS (x : UnitCube d) (p : Finset (Fin t)) : 1 / 2 ≤ S x p := by
    have hsum := support_sum x p (fun i => T i x) (h ^ r) (by positivity) (fun i => by
      calc
        _ ≤ |a (e i)| * h ^ r * ind x i := (hNb i x).1
        _ ≤ _ := by
          have hind : 0 ≤ ind x i := by dsimp [ind]; split <;> norm_num
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ha (e i)) (by positivity : 0 ≤ h ^ r)) hind)
    have hlo := (abs_le.mp (hsum.trans hsmall)).1
    dsimp [S]
    linarith
  have hfold (x : UnitCube d) (l : List (Fin t)) (hl : l.Nodup) (p : Finset (Fin t))
      (hp : ∀ i ∈ l, i ∉ p) :
      l.foldl (fun z i => (U i).eval z) (Fin.snoc (y x) (S x p)) =
        Fin.snoc (y x) (S x (p ∪ l.toFinset)) := by
    induction l generalizing p with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hil, hl'⟩ := List.nodup_cons.mp hl
      have hip : i ∉ p := hp i (by simp)
      have hSi : S x (insert i p) = S x p + T i x := by
        dsimp [S]; rw [Finset.sum_insert hip]; ring
      rw [List.foldl_cons, hUeval i x (S x p) (by linarith [hS x p]) (by rw [← hSi]; linarith [hS x (insert i p)]), ← hSi]
      rw [ih hl' (insert i p) (fun j hj => by
        intro hj'
        simp only [Finset.mem_insert] at hj'
        rcases hj' with rfl | hj'
        · exact hil hj
        · exact hp j (by simp [hj]) hj')]
      congr 2
      simp only [List.toFinset_cons, Finset.union_insert]
      ext j
      simp [or_assoc, or_left_comm, or_comm]
  have hRsum (x : UnitCube d) : R.eval (y x) = ∑ i : Fin t, T i x := by
    have hfull := hfold x (List.finRange t) (List.nodup_finRange t) ∅ (by simp)
    simp only [List.toFinset_finRange, Finset.empty_union] at hfull
    have hzero : S x ∅ = 1 := by simp [S]
    rw [hzero] at hfull
    rw [hReval, hfull, Fin.snoc_last]
    dsimp [S]
    ring
  have hKh : (K : ℝ) * h = 1 := by
    dsimp [h]; field_simp
  have hmesh : (t : ℝ) * h ^ (r - 1) ≤ (3 / 2 : ℝ) ^ d := by
    have hr' : r - 1 = d + (r - 1 - d) := by omega
    have heq : (t : ℝ) * h ^ (r - 1) = (1 + h) ^ d * h ^ (r - 1 - d) := by
      rw [show h ^ (r - 1) = h ^ d * h ^ (r - 1 - d) by rw [← pow_add, ← hr'],
        ← mul_assoc, show (t : ℝ) = ((K : ℝ) + 1) ^ d by simp [t], ← mul_pow]
      rw [add_mul, hKh, one_mul]
    rw [heq]
    calc
      _ ≤ (3 / 2 : ℝ) ^ d * 1 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith) d)
        (pow_le_one₀ hh.le (by linarith)) (by positivity) (by positivity)
      _ = _ := mul_one _
  have hnorm : R.ssnp ≤ Real.exp (C * (3 / 2 : ℝ) ^ d) := by
    apply hRg.trans
    calc
      _ ≤ ∏ i : Fin t, Real.exp (g i) := Finset.prod_le_prod
        (fun i _ => by have := hg i; linarith) (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (g i))
      _ = Real.exp (∑ i : Fin t, g i) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ ∑ _i : Fin t, C * h ^ (r - 1) := by
            apply Finset.sum_le_sum
            intro i _
            dsimp [g]
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ha (e i)) hC) (by positivity : 0 ≤ h ^ (r - 1))
          _ = C * ((t : ℝ) * h ^ (r - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmesh hC
  have htaylor (x : UnitCube d) : (∑ i : Fin t, term i x) =
      taylorComponent K (by omega) alpha f x := by
    unfold taylorComponent
    exact e.sum_comp (fun τ : V => a τ * gridHat K τ x * ∏ j : Fin d,
      ((x j : ℝ) - (gridVertex K (by omega) τ j : ℝ)) ^ alpha j)
  have herror (x : UnitCube d) : |R.eval (y x) - taylorComponent K (by omega) alpha f x| ≤
      (2 : ℝ) ^ d * (h ^ r * err) := by
    rw [hRsum, ← htaylor, ← Finset.sum_sub_distrib]
    apply support_sum x Finset.univ (fun i => T i x - term i x) (h ^ r * err) (by positivity)
    intro i
    calc
      _ ≤ |a (e i)| * h ^ r * err * ind x i := (hNb i x).2
      _ ≤ _ := by
        have hind : 0 ≤ ind x i := by dsimp [ind]; split <;> norm_num
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha (e i))
            (by positivity : 0 ≤ h ^ r)) herr) hind
  have hdepth : t * E ≤ L := by
    have ht' : (t : ℝ) ≤ (3 / 2 : ℝ) ^ d * (K : ℝ) ^ d := by
      rw [← mul_pow, show (t : ℝ) = ((K : ℝ) + 1) ^ d by simp [t]]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hE' : (E : ℝ) ≤ (↑(m * (b + 1) + 4) : ℝ) * ((M : ℝ) + 1) := by
      dsimp [E, D]
      push_cast
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (b : ℝ) * (M : ℝ) by positivity]
    have hMq' : (M : ℝ) * (2 * P) ≤ L := (le_div_iff₀ (by positivity : 0 < 2 * P)).1 hMq
    have hreal : (↑(t * E) : ℝ) ≤ (L : ℝ) := calc
      _ ≤ ((3 / 2 : ℝ) ^ d * (K : ℝ) ^ d) * ((↑(m * (b + 1) + 4) : ℝ) * ((M : ℝ) + 1)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul ht' hE' (by positivity) (by positivity)
      _ = P * ((M : ℝ) + 1) := by dsimp [P, B]; ring
      _ ≤ _ := by nlinarith
    exact_mod_cast hreal
  have hrate : err ≤ 4 * Real.rpow 2 (-(1 / B) * (L : ℝ) / (K : ℝ) ^ d) := by
    have hq' : -2 * q = -(1 / B) * (L : ℝ) / (K : ℝ) ^ d := by
      dsimp [q, P]; ring
    have hpow : (2 : ℝ) ^ (-2 * q + 2) = 4 * Real.rpow 2 (-(1 / B) * (L : ℝ) / (K : ℝ) ^ d) := by
      rw [Real.rpow_add (by norm_num), hq']
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num [← Real.rpow_natCast 2 2]]
      exact mul_comm _ _
    rw [← hpow]
    calc
      err = (2 : ℝ) ^ (-2 * (M : ℝ)) := by
        dsimp [err]
        rw [← Real.rpow_intCast]
        push_cast
        congr 1 <;> ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hfinal (x : UnitCube d) : |R.eval (y x) - taylorComponent K (by omega) alpha f x| ≤
      (2 : ℝ) ^ (d + 2) * (K : ℝ) ^ (-(r : ℤ)) *
        Real.rpow 2 (-(1 / B) * (L : ℝ) / (K : ℝ) ^ d) := by
    have hhpow : h ^ r = (K : ℝ) ^ (-(r : ℤ)) := by rw [zpow_neg, zpow_natCast]; simp [h, one_div]
    apply (herror x).trans
    calc
      _ ≤ (2 : ℝ) ^ d * (h ^ r * (4 * Real.rpow 2 (-(1 / B) * (L : ℝ) / (K : ℝ) ^ d))) := by gcongr
      _ = _ := by rw [hhpow, pow_add]; norm_num; ring
  have pad_one (F : ℕ) (A : ReLUNet d F) (W : ℕ) (hW : 1 ≤ W)
      (hAw : ∀ k : Fin (F + 2), A.p k.val ≤ W) :
      ∃ A' : ReLUNet d (F + 1),
        (∀ k : Fin (F + 3), A'.p k.val ≤ W) ∧ A'.ssnp ≤ A.ssnp ∧
        ∀ x : Fin d → ℝ, 0 ≤ A.eval x + 1 → A'.eval x = A.eval x := by
    let p (k : ℕ) := if k ≤ F + 1 then A.p k else 1
    have hp (k : ℕ) (hk : k ≤ F + 1) : p k = A.p k := if_pos hk
    have hp' (k : ℕ) (hk : F + 1 < k) : p k = 1 := if_neg (by omega)
    have hpout : p (F + 1) = 1 := (hp _ (by omega)).trans A.outputWidth
    let c (k : ℕ) (hk : k ≤ F + 1) : Fin (p k) ≃ Fin (A.p k) := finCongr (hp k hk)
    let A' : ReLUNet d (F + 1) := {
      p := p
      inputWidth := (hp _ (by omega)).trans A.inputWidth
      outputWidth := hp' _ (by omega)
      positiveWidth := fun k => by
        by_cases hk : k.val ≤ F + 1
        · rw [hp _ hk]; exact A.positiveWidth ⟨k.val, by omega⟩
        · rw [hp' _ (by omega)]; decide
      weight := fun k i j => if hk : k.val ≤ F then
        A.weight ⟨k.val, by omega⟩ (c _ (by omega) i) (c _ (by omega) j) else 1
      bias := fun k i => if hk : k.val ≤ F then
        A.bias ⟨k.val, by omega⟩ (c _ (by omega) i) + (if k.val = F then 1 else 0) else -1 }
    have hwidth (k : Fin (F + 3)) : A'.p k.val ≤ W := by
      change p k.val ≤ W
      by_cases hk : k.val ≤ F + 1
      · rw [hp _ hk]; exact hAw ⟨k.val, by omega⟩
      · rwa [hp' _ (by omega)]
    refine ⟨A', hwidth, ?_, ?_⟩
    · have adm_map (k : ℕ) (hk : k ≤ F + 1) (I : Finset (Fin (p k)))
          (ha' : A'.admissible k I) (hne : I ≠ ∅) :
          A.admissible k (I.map (c k hk).toEmbedding) := by
        cases k with
        | zero =>
          change I = Finset.univ at ha'
          change I.map _ = Finset.univ
          rw [ha', Finset.map_univ_equiv]
        | succ k =>
          by_cases hlt : k < F
          · simp only [ReLUNet.admissible, dif_pos hlt]
            have hlt' : k < F + 1 := by omega
            simp only [ReLUNet.admissible, dif_pos hlt'] at ha'
            intro i j hi hj hij hpair
            obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
            apply ha' i₀ j₀ hi₀ hj₀ (fun he => hij (congrArg _ he))
            have hle : k ≤ F := hlt.le
            have hne' : k ≠ F := by omega
            apply Prod.ext
            · funext j
              have hw := congrFun (congrArg Prod.fst hpair) (c k (by omega) j)
              simpa [A', dif_pos hle] using hw
            · have hb := congrArg Prod.snd hpair
              simpa [A', dif_pos hle, hne'] using hb
          · have heq : k = F := by omega
            subst k
            simp only [ReLUNet.admissible, dif_neg (Nat.lt_irrefl _)]
            have hsub : Subsingleton (Fin (p (F + 1))) := by rw [hpout]; infer_instance
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hI : I = Finset.univ := Finset.eq_univ_of_forall fun j => by
              rw [Subsingleton.elim j i]; exact hi
            rw [hI, Finset.map_univ_equiv]
      let matNorm {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
          (I : Finset (Fin a)) (J : Finset (Fin b)) : ℝ :=
        if I = ∅ ∨ J = ∅ then 0 else
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
            (M.submatrix (fun i : {i : Fin a // i ∈ I} => i.val)
              (fun j : {j : Fin b // j ∈ J} => j.val)))‖
      have transport (a b a₀ b₀ : ℕ) (ha : a = a₀) (hb : b = b₀)
          (M : Matrix (Fin a₀) (Fin b₀) ℝ) (I : Finset (Fin a)) (J : Finset (Fin b)) :
          matNorm (M.submatrix (finCongr ha) (finCongr hb)) I J =
            matNorm M (I.map (finCongr ha).toEmbedding) (J.map (finCongr hb).toEmbedding) := by
        subst a₀
        subst b₀
        have hI : I.map (finCongr (rfl : a = a)).toEmbedding = I := by ext i; simp [Finset.mem_map]
        have hJ : J.map (finCongr (rfl : b = b)).toEmbedding = J := by ext i; simp [Finset.mem_map]
        rw [hI, hJ]
        rfl
      have layer_nonneg {F₀ : ℕ} (Z : ReLUNet d F₀) (k : Fin (F₀ + 1)) :
          0 ≤ Z.layerSSNP k := by
        apply Real.sSup_nonneg
        rintro v ⟨I, J, _, _, rfl⟩
        unfold ReLUNet.submatrixNorm
        split <;> positivity
      have layer_le (k : Fin (F + 1)) : A'.layerSSNP k.castSucc ≤ A.layerSSNP k := by
        let V := {z : ℝ | ∃ I J, A.admissible (k.val + 1) I ∧ A.admissible k.val J ∧ z = A.submatrixNorm k I J}
        have hbdd : BddAbove V := by
          apply Set.Finite.bddAbove
          apply (Set.finite_range (fun q : Finset (Fin (A.p (k.val + 1))) × Finset (Fin (A.p k.val)) =>
            A.submatrixNorm k q.1 q.2)).subset
          rintro v ⟨I, J, _, _, rfl⟩
          exact ⟨(I,J), rfl⟩
        unfold ReLUNet.layerSSNP
        change sSup _ ≤ sSup V
        by_cases hS : ({z : ℝ | ∃ I J, A'.admissible (k.castSucc.val + 1) I ∧
            A'.admissible k.castSucc.val J ∧ z = A'.submatrixNorm k.castSucc I J} : Set ℝ).Nonempty
        · apply csSup_le hS
          rintro z ⟨I,J,hI,hJ,rfl⟩
          by_cases h : I = ∅ ∨ J = ∅
          · rw [ReLUNet.submatrixNorm, if_pos h]
            exact layer_nonneg A k
          · push_neg at h
            have hk : k.val ≤ F := by omega
            let I₀ := I.map (c (k.val + 1) (by omega)).toEmbedding
            let J₀ := J.map (c k.val (by omega)).toEmbedding
            have heq : A'.submatrixNorm k.castSucc I J = A.submatrixNorm k I₀ J₀ := by
              change matNorm (A'.weight k.castSucc) I J = matNorm (A.weight k) I₀ J₀
              have hw' : A'.weight k.castSucc =
                  (A.weight k).submatrix (c (k.val+1) (by omega)) (c k.val (by omega)) := by
                funext i j
                change (if h : k.val ≤ F then _ else _) = _
                simp only [dif_pos hk]
                rfl
              rw [hw']
              exact transport _ _ _ _ (hp (k.val+1) (by omega)) (hp k.val (by omega)) _ _ _
            rw [heq]
            exact le_csSup hbdd ⟨I₀, J₀, adm_map _ (by simpa using Nat.succ_le_succ hk) _ hI
              (Finset.nonempty_iff_ne_empty.mp h.1), adm_map _ (by simpa using hk.trans (Nat.le_succ F)) _ hJ
              (Finset.nonempty_iff_ne_empty.mp h.2), rfl⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
          exact layer_nonneg A k
      have last_le : A'.layerSSNP (Fin.last (F + 1)) ≤ 1 := by
        let k := Fin.last (F + 1)
        let V := {z : ℝ | ∃ I J, A'.admissible (k.val + 1) I ∧ A'.admissible k.val J ∧ z = A'.submatrixNorm k I J}
        change sSup V ≤ 1
        by_cases hv : V.Nonempty
        · apply csSup_le hv
          rintro z ⟨I, J, _, _, rfl⟩
          change matNorm (A'.weight k) I J ≤ 1
          unfold matNorm
          split
          · norm_num
          · rename_i hn
            push_neg at hn
            have hi1 : p (F + 1 + 1) = 1 := hp' _ (by omega)
            have hI : Subsingleton (Fin (A'.p (k.val + 1))) := by
              change Subsingleton (Fin (p (F + 1 + 1)))
              rw [hi1]; infer_instance
            have hJ : Subsingleton (Fin (A'.p k.val)) := by
              change Subsingleton (Fin (p (F + 1)))
              rw [hpout]; infer_instance
            obtain ⟨i₀, hi₀⟩ := hn.1
            obtain ⟨j₀, hj₀⟩ := hn.2
            let i : {i // i ∈ I} := ⟨i₀, hi₀⟩
            let j : {j // j ∈ J} := ⟨j₀, hj₀⟩
            let M₀ := (A'.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
            have hw₁ (i' : {i // i ∈ I}) (j' : {j // j ∈ J}) : M₀ i' j' = 1 := by
              change (if hk : F + 1 ≤ F then _ else _) = _
              rw [dif_neg (by omega : ¬ F + 1 ≤ F)]
            have hUi : (Finset.univ : Finset {i // i ∈ I}) = {i} := by
              ext i'; have he : i' = i := Subtype.ext (Subsingleton.elim _ _)
              simp [he]
            have hUj : (Finset.univ : Finset {j // j ∈ J}) = {j} := by
              ext j'; have he : j' = j := Subtype.ext (Subsingleton.elim _ _)
              simp [he]
            let f₀ := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M₀)
            change ‖f₀‖ ≤ 1
            apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
            intro z
            have hz : (f₀ z).ofLp i = z.ofLp j := by
              change ((Matrix.toEuclideanLin M₀) z).ofLp i = _
              rw [Matrix.ofLp_toEuclideanLin_apply]
              change (∑ j' : {j // j ∈ J}, M₀ i j' * z.ofLp j') = _
              rw [hUj, Finset.sum_singleton, hw₁, one_mul]
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hUi, hUj, Finset.sum_singleton, Finset.sum_singleton, hz, one_mul]
        · rw [Set.not_nonempty_iff_eq_empty.mp hv, Real.sSup_empty]
          norm_num
      unfold ReLUNet.ssnp
      rw [Fin.prod_univ_castSucc]
      exact (mul_le_of_le_one_right (Finset.prod_nonneg (fun k _ => layer_nonneg A' k.castSucc)) last_le).trans
        (Finset.prod_le_prod (fun k _ => layer_nonneg A' k.castSucc) (fun k _ => layer_le k))
    · intro x hx
      have hAffine (k : ℕ) (hk : k ≤ F) (z : Fin (p k) → ℝ) (i : Fin (p (k + 1))) :
          A'.affine ⟨k, by omega⟩ z i =
            A.affine ⟨k, by omega⟩ (fun j => z ((c k (by omega)).symm j)) (c (k+1) (by omega) i) +
              (if k = F then 1 else 0) := by
        unfold ReLUNet.affine
        dsimp only [A']
        simp only [dif_pos hk]
        have hs := (c k (by omega)).sum_comp
          (fun j => A.weight ⟨k, by omega⟩ (c (k + 1) (by omega) i) j * z ((c k (by omega)).symm j))
        simp only [Equiv.symm_apply_apply] at hs
        exact (congrArg (fun z₀ : ℝ => z₀ + (A.bias ⟨k, by omega⟩ (c (k+1) (by omega) i) +
          (if k = F then 1 else 0))) hs).trans (add_assoc _ _ _).symm
      have hHidden (k : ℕ) (hk : k ≤ F) (i : Fin (p k)) :
          A'.hiddenEval x k (by omega) i = A.hiddenEval x k hk (c k (by omega) i) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold ReLUNet.hiddenEval
          rw [hAffine k (by omega)]
          have hvec : (fun j => A'.hiddenEval x k (by omega) ((c k (by omega)).symm j)) =
              A.hiddenEval x k (by omega) := by
            funext j
            rw [ih (by omega), Equiv.apply_symm_apply]
          rw [hvec, if_neg (by omega : k ≠ F), add_zero]
      have hlast (i : Fin (p (F + 1))) : A'.hiddenEval x (F + 1) (by omega) i = A.eval x + 1 := by
        unfold ReLUNet.hiddenEval
        rw [hAffine F le_rfl, if_pos rfl]
        have hvec : (fun j => A'.hiddenEval x F (by omega) ((c F (by omega)).symm j)) =
            A.hiddenEval x F le_rfl := by
          funext j
          rw [hHidden F le_rfl, Equiv.apply_symm_apply]
        have heq : c (F+1) (by omega) i = Fin.cast A.outputWidth.symm (0 : Fin 1) := by
          have hsub : Subsingleton (Fin (A.p (F+1))) := by rw [A.outputWidth]; infer_instance
          exact Subsingleton.elim _ _
        rw [hvec, heq]
        exact max_eq_left hx
      conv_lhs => unfold ReLUNet.eval ReLUNet.affine
      dsimp only [A']
      simp only [dif_neg (by omega : ¬ F + 1 ≤ F), one_mul]
      change (∑ j : Fin (p (F + 1)), A'.hiddenEval x (F + 1) (by omega) j) + -1 = A.eval x
      simp_rw [hlast]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hpout, one_nsmul]
      ring
  have pad (F j : ℕ) (A : ReLUNet d F) (hAw : ∀ k : Fin (F + 2), A.p k.val ≤ w + d + 1)
      (hpos : ∀ x : UnitCube d, 0 ≤ A.eval (y x) + 1) :
      ∃ A' : ReLUNet d (F + j),
        (∀ k : Fin (F + j + 2), A'.p k.val ≤ w + d + 1) ∧ A'.ssnp ≤ A.ssnp ∧
        ∀ x : UnitCube d, A'.eval (y x) = A.eval (y x) := by
    induction j with
    | zero => exact ⟨A, hAw, le_rfl, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨A₀, hA₀w, hA₀g, hA₀eval⟩ := ih
      obtain ⟨A₁, hA₁w, hA₁g, hA₁eval⟩ := pad_one _ A₀ _ (by omega) hA₀w
      refine ⟨A₁, hA₁w, hA₁g.trans hA₀g, fun x => ?_⟩
      rw [hA₁eval (y x) (by rw [hA₀eval]; exact hpos x), hA₀eval]
  have hRpos (x : UnitCube d) : 0 ≤ R.eval (y x) + 1 := by
    rw [hRsum]
    have hx := hS x Finset.univ
    dsimp [S] at hx
    linarith
  obtain ⟨R', hR'w, hR'g, hR'eval⟩ := pad (t * E) (L - t * E) R hRw hRpos
  have hLdepth : t * E + (L - t * E) = L := by omega
  have hex : ∃ N : ReLUNet d L, (∀ k : Fin (L + 2), N.p k.val ≤ w + d + 1) ∧
      N.ssnp ≤ Real.exp (C * (3 / 2 : ℝ) ^ d) ∧ ∀ x : UnitCube d, N.eval (y x) = R.eval (y x) := by
    generalize hm : t * E + (L - t * E) = L₀ at R' hR'w hR'g hR'eval
    rw [hm] at hLdepth
    subst L₀
    exact ⟨R', hR'w, hR'g.trans hnorm, hR'eval⟩
  obtain ⟨N', hN'w, hN'g, hN'eval⟩ := hex
  refine ⟨N'.eval, ⟨hLpos, Real.exp_pos _, N', hN'w, hN'g, rfl⟩, fun x => ?_⟩
  change |N'.eval (y x) - _| ≤ _
  rw [hN'eval]
  exact hfinal x
  /- @proof-region region.root.088ae50415ee end -/

end Statlib.Imported
