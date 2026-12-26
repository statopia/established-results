import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1076251473_e3ba7be1_33a2773c
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1788034943_de12dddf_3666b58b
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_2193715434_7847048f_2d9bb3d1


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem signed_nodal_branch_3c20dfa7 : ∀ (d K u M : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K) (hu : 1 ≤ u) (hM : 1 ≤ M)
    (tau : Fin d → Fin (K + 1)) (alpha : Fin d → ℕ) (a : ℝ),
    let r : ℕ := ∑ i : Fin d, alpha i
    1 ≤ r → r ≤ u →
      let h : ℝ := 1 / (K : ℝ)
      let v : UnitCube d := gridVertex K (by omega) tau
      let H : UnitCube d → ℝ := gridHat K tau
      let t : UnitCube d → ℝ := fun x =>
        a * H x * (∏ i : Fin d, ((x i : ℝ) - (v i : ℝ)) ^ (alpha i))
      let n : ℕ := d + u
      let m : ℕ := Nat.clog 2 n
      let b : ℕ := Nat.ceil (Real.logb 2 (90 * ((21 / 10 : ℝ) ^ m - 1)))
      let Gamma : ℝ := (6 * Real.sqrt (2 * Real.exp 1)) ^ m
      let Cstar : ℝ := (2 : ℝ) ^ (d + 2) * Real.sqrt (n : ℝ) * Gamma
      let D : ℕ := m * (M + b) + 3
      ∃ N : ReLUNet d D,
        (∀ k : Fin (D + 2), N.p k.val ≤ 10 * n * 2 ^ d) ∧
        N.ssnp ≤ Cstar * |a| * h ^ (r - 1) ∧
        let T : UnitCube d → ℝ := fun x => N.eval (fun i => (x i : ℝ))
        T v = 0 ∧
          ∀ x : UnitCube d,
            let ind : ℝ := if 0 < H x then 1 else 0
            |T x| ≤ |a| * h ^ r * ind ∧
            |T x - t x| ≤ |a| * h ^ r * (2 : ℝ) ^ (-(2 * (M : ℤ))) * ind := by
  /- @proof-region region.target-node.session.b9ae16b0fafec464 begin -/
  intro d K u M hd hK hu hM tau alpha a r hr hru h v H t n m b Gamma Cstar D
  let L : ℕ := m * (M + b) + 1
  obtain ⟨P, hPw, hPs, hPe⟩ : ∃ P : ReLUNet n L,
      (∀ k : Fin (L + 2), P.p k.val ≤ 10 * n) ∧ P.ssnp ≤ Gamma ∧
      ∀ x : UnitCube n, P.eval (fun i => (x i : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
        ((∃ i : Fin n, (x i : ℝ) = 0) → P.eval (fun i => (x i : ℝ)) = 0) ∧
        |P.eval (fun i => (x i : ℝ)) - ∏ i : Fin n, (x i : ℝ)| ≤
          (2 : ℝ) ^ (-(2 * (M : ℤ))) := tree_zero_product_de12dddf n M (by dsimp [n]; omega) hM
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hh : 0 < h := one_div_pos.mpr hKpos
  have hKh : (K : ℝ) * h = 1 := by dsimp [h]; field_simp
  have hD : D = 2 + L := by dsimp [D, L]; omega
  classical
  let A := {i : Fin d // 0 < alpha i}
  let Q : ℕ := 2 ^ Fintype.card A
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hQd : Q ≤ 2 ^ d := by
    have hc : Fintype.card A ≤ d := by
      simpa using Fintype.card_le_of_injective (fun i : A => i.val) Subtype.val_injective
    exact Nat.pow_le_pow_right (by decide) hc
  let E : (A → Fin 2) ≃ Fin Q := Fintype.equivFinOfCardEq (by simp [Q])
  let J := Fin d ⊕ ((Σ i : Fin d, Fin (alpha i)) ⊕ Fin (u-r))
  let F : J ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp only [J, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    change d + (r + (u-r)) = d + u
    omega)
  let bit (e : Fin Q) (i : Fin d) : Fin 2 :=
    if hi : 0 < alpha i then E.symm e ⟨i, hi⟩ else 0
  let route : Fin Q × Fin n → Option (Fin d × Fin 3) := fun (e,j) =>
    match F.symm j with
    | .inl i => some (i, 0)
    | .inr (.inl ij) => some (ij.1, if bit e ij.1 = 0 then 1 else 2)
    | .inr (.inr _) => none
  obtain ⟨V, hVw, hVs, hVe⟩ := routed_grid_factor_prep_7847048f d K Q n
    (by omega) hK hQ (by omega) tau route
  let U (x : Fin d → ℝ) (i : Fin d) := (K : ℝ) * x i - ((tau i).val : ℝ)
  let hat (y : ℝ) := max (1 - |y|) 0
  let clip (y : ℝ) := max y 0 - max (y - 1) 0
  let part (e : Fin Q) (x : Fin d → ℝ) (i : Fin d) :=
    clip (if bit e i = 0 then U x i else - U x i)
  let Z (x : Fin d → ℝ) (e : Fin Q) (j : Fin n) : ℝ :=
    match F.symm j with
    | .inl i => hat (U x i)
    | .inr (.inl ij) => part e x ij.1
    | .inr (.inr _) => 1
  have hVZ (x : Fin d → ℝ) (e : Fin Q) (j : Fin n) :
      V.eval x (finProdFinEquiv (e,j)) = Z x e j := by
    rw [hVe]
    dsimp only [route, Z]
    cases F.symm j with
    | inl i => simp [U, hat]
    | inr k =>
      cases k with
      | inl ij => by_cases hb : bit e ij.1 = 0 <;> simp [hb, part, U, clip]
      | inr k => rfl
  have hclip (y : ℝ) : clip y ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ clip y ∧ clip y ≤ 1
    dsimp [clip]
    constructor
    · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    · by_cases hy : y ≤ 0
      · rw [max_eq_right hy, max_eq_right (show y-1 ≤ 0 by linarith)]
        norm_num
      · rw [max_eq_left (le_of_not_ge hy)]
        linarith [le_max_left (y-1) (0 : ℝ)]
  have hclip0 (y : ℝ) (hy : y ≤ 0) : clip y = 0 := by
    simp [clip, max_eq_right hy, max_eq_right (show y-1 ≤ 0 by linarith)]
  have hclipId (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : clip y = y := by
    simp [clip, max_eq_left hy, max_eq_right (show y-1 ≤ 0 by linarith)]
  have hZ (x : Fin d → ℝ) (e : Fin Q) (j : Fin n) : Z x e j ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [Z]
    cases F.symm j with
    | inl i => exact ⟨le_max_right _ _, max_le (by linarith [abs_nonneg (U x i)]) zero_le_one⟩
    | inr ij =>
      cases ij with
      | inl ij => exact hclip _
      | inr j => exact ⟨zero_le_one, le_rfl⟩
  have hHat (x : UnitCube d) : H x = ∏ i : Fin d, hat (U (fun j => (x j : ℝ)) i) := rfl
  have hZHat (x : Fin d → ℝ) (e : Fin Q) (i : Fin d) :
      Z x e (F (.inl i)) = hat (U x i) := by simp [Z]
  have hZPart (x : Fin d → ℝ) (e : Fin Q) (i : Fin d) (j : Fin (alpha i)) :
      Z x e (F (.inr (.inl ⟨i,j⟩))) = part e x i := by simp [Z]
  have hZProd (x : UnitCube d) (e : Fin Q) :
      (∏ j : Fin n, Z (fun i => (x i : ℝ)) e j) =
        H x * ∏ i : Fin d, part e (fun j => (x j : ℝ)) i ^ alpha i := by
    rw [← Fintype.prod_equiv F (fun j => Z (fun i => (x i : ℝ)) e (F j)) _ (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, hHat]
    simp [Z]
  let chosen (x : Fin d → ℝ) : Fin Q := E (fun i => if U x i.val < 0 then 1 else 0)
  have hbitChosen (x : Fin d → ℝ) (i : Fin d) (hi : 0 < alpha i) :
      bit (chosen x) i = if U x i < 0 then 1 else 0 := by simp [bit, chosen, hi]
  have hother (x : Fin d → ℝ) (e : Fin Q) (he : e ≠ chosen x) : ∃ j, Z x e j = 0 := by
    have hex : ∃ i : A, E.symm e i ≠ (if U x i.val < 0 then 1 else 0) := by
      by_contra! hc
      exact he (E.symm.injective (by funext i; simpa [chosen] using hc i))
    obtain ⟨i, hi⟩ := hex
    have hb : bit e i.val ≠ (if U x i.val < 0 then 1 else 0) := by simpa [bit, i.property] using hi
    refine ⟨F (.inr (.inl ⟨i.val, ⟨0,i.property⟩⟩)), ?_⟩
    rw [hZPart]
    by_cases hx : U x i.val < 0
    · rw [if_pos hx] at hb
      have hzero : bit e i.val = 0 := by
        generalize bit e i.val = k at hb ⊢
        fin_cases k
        · rfl
        · exact (hb rfl).elim
      rw [show part e x i.val = clip (U x i.val) by simp [part, hzero]]
      exact hclip0 _ hx.le
    · rw [if_neg hx] at hb
      rw [show part e x i.val = clip (- U x i.val) by simp [part, hb]]
      exact hclip0 _ (neg_nonpos.mpr (le_of_not_gt hx))
  let sgn (e : Fin Q) (i : Fin d) : ℝ := if bit e i = 0 then 1 else -1
  let Sgn (e : Fin Q) : ℝ := ∏ i : Fin d, sgn e i ^ alpha i
  have hSgn (e : Fin Q) : |Sgn e| = 1 := by
    rw [show |Sgn e| = ∏ i : Fin d, |sgn e i ^ alpha i| by
      exact map_prod (absHom : ℝ →*₀ ℝ) _ _]
    simp only [abs_pow]
    apply Finset.prod_eq_one
    intro i _
    by_cases hb : bit e i = 0 <;> simp [sgn, hb]
  let c (e : Fin Q) : ℝ := a * h ^ r * Sgn e
  have hc (e : Fin Q) : |c e| = |a| * h ^ r := by
    simp only [c, abs_mul, hSgn, mul_one, abs_of_nonneg (pow_nonneg hh.le _)]
  let Zcube (x : Fin d → ℝ) (e : Fin Q) : UnitCube n := fun j => ⟨Z x e j, hZ x e j⟩
  have hP (x : Fin d → ℝ) (e : Fin Q) := hPe (Zcube x e)
  have hP0 (x : Fin d → ℝ) (e : Fin Q) (hz : ∃ j, Z x e j = 0) : P.eval (Z x e) = 0 :=
    (hP x e).2.1 hz
  let T0 (x : Fin d → ℝ) : ℝ := ∑ e : Fin Q, c e * P.eval (Z x e)
  have hT0 (x : Fin d → ℝ) : T0 x = c (chosen x) * P.eval (Z x (chosen x)) := by
    apply Finset.sum_eq_single (chosen x)
    · intro e _ he
      rw [hP0 x e (hother x e he), mul_zero]
    · simp
  have hdisp (x : UnitCube d) (i : Fin d) :
      (x i : ℝ) - (v i : ℝ) = h * U (fun j => (x j : ℝ)) i := by
    change (x i : ℝ) - ((tau i).val : ℝ) / K = h * ((K : ℝ) * (x i : ℝ) - ((tau i).val : ℝ))
    rw [div_eq_mul_one_div]
    change (x i : ℝ) - ((tau i).val : ℝ) * h = _
    rw [mul_sub, ← mul_assoc, mul_comm h (K : ℝ), hKh, one_mul, mul_comm h]
  have hnonpos (x : UnitCube d) (hx : ¬ 0 < H x) : H x = 0 ∧
      ∀ e, ∃ j, Z (fun i => (x i : ℝ)) e j = 0 := by
    have hzero : ∃ i : Fin d, hat (U (fun j => (x j : ℝ)) i) = 0 := by
      by_contra! hz
      apply hx
      rw [hHat]
      exact Finset.prod_pos (fun i _ => lt_of_le_of_ne (le_max_right _ _) (Ne.symm (hz i)))
    obtain ⟨i, hi⟩ := hzero
    exact ⟨by rw [hHat]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi,
      fun e => ⟨F (.inl i), (hZHat _ _ _).trans hi⟩⟩
  have htexact (x : UnitCube d) (hx : 0 < H x) :
      let y : Fin d → ℝ := fun i => (x i : ℝ)
      t x = c (chosen y) * ∏ j : Fin n, Z y (chosen y) j := by
    let y : Fin d → ℝ := fun i => (x i : ℝ)
    let e := chosen y
    change t x = c e * ∏ j : Fin n, Z y e j
    have hsmall (i : Fin d) : |U y i| < 1 := by
      by_contra! hbad
      have hz : hat (U y i) = 0 := max_eq_right (by linarith)
      have hHz : H x = 0 := by rw [hHat]; exact Finset.prod_eq_zero (Finset.mem_univ i) hz
      linarith
    have hcoord (i : Fin d) :
        U y i ^ alpha i = sgn e i ^ alpha i * part e y i ^ alpha i := by
      by_cases hi : 0 < alpha i
      · have hb := hbitChosen y i hi
        rw [← mul_pow]
        congr 1
        have hs := abs_lt.mp (hsmall i)
        by_cases hneg : U y i < 0
        · have hb' : bit e i ≠ 0 := by rw [show bit e i = _ from hb, if_pos hneg]; decide
          simp only [sgn, part, if_neg hb']
          rw [hclipId _ (by linarith) (by linarith)]
          ring
        · have hb' : bit e i = 0 := hb.trans (if_neg hneg)
          simp only [sgn, part, if_pos hb', one_mul]
          exact (hclipId _ (le_of_not_gt hneg) hs.2.le).symm
      · simp [show alpha i = 0 by omega]
    rw [show t x = a * H x * ∏ i : Fin d, ((x i : ℝ) - (v i : ℝ)) ^ alpha i from rfl,
      hZProd x e]
    simp only [hdisp, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    change a * H x * (h ^ r * ∏ i : Fin d, U y i ^ alpha i) = c e * (H x * ∏ i, part e y i ^ alpha i)
    simp_rw [hcoord]
    rw [Finset.prod_mul_distrib]
    change a * H x * (h ^ r * (Sgn e * ∏ i, part e y i ^ alpha i)) = _
    dsimp only [c]
    ring
  have hTzero : T0 (fun i => (v i : ℝ)) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < alpha i := by
      by_contra! hbad
      have hr0 : r = 0 := Finset.sum_eq_zero (fun i _ => by have := hbad i; omega)
      omega
    let y : Fin d → ℝ := fun i => (v i : ℝ)
    have hy : U y i = 0 := by
      have hd0 := hdisp v i
      change (v i : ℝ) - (v i : ℝ) = h * U y i at hd0
      exact (mul_eq_zero.mp (by linarith only [hd0])).resolve_left hh.ne'
    rw [hT0 y, hP0 y (chosen y) ⟨F (.inr (.inl ⟨i, ⟨0, hi⟩⟩)), by
      rw [hZPart]; simp [part, hy, hclip0]⟩, mul_zero]
  have hTb (x : UnitCube d) :
      let y : Fin d → ℝ := fun i => (x i : ℝ)
      let ind : ℝ := if 0 < H x then 1 else 0
      |T0 y| ≤ |a| * h ^ r * ind ∧
        |T0 y - t x| ≤ |a| * h ^ r * (2 : ℝ) ^ (-(2 * (M : ℤ))) * ind := by
    let y : Fin d → ℝ := fun i => (x i : ℝ)
    let e := chosen y
    change |T0 y| ≤ _ ∧ |T0 y - t x| ≤ _
    by_cases hx : 0 < H x
    · rw [if_pos hx, hT0 y, htexact x hx]
      change |c e * P.eval (Z y e)| ≤ _ ∧ |c e * P.eval (Z y e) - c e * ∏ j, Z y e j| ≤ _
      rw [← mul_sub, abs_mul (c e) (P.eval (Z y e)), abs_mul (c e), hc,
        abs_of_nonneg (hP y e).1.1]
      simp only [mul_one]
      exact ⟨mul_le_of_le_one_right (by positivity) (hP y e).1.2,
        mul_le_mul_of_nonneg_left (hP y e).2.2 (by positivity)⟩
    · obtain ⟨hh0, hz⟩ := hnonpos x hx
      have ht0 : t x = 0 := by simp [t, hh0]
      rw [if_neg hx, hT0 y, hP0 y (chosen y) (hz _), ht0]
      simp
  let R : ReLUNet Q 0 :=
    { p := fun k => if k = 0 then Q else 1
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun k => by split <;> omega
      weight := fun k _ j => c (Fin.cast (if_pos (Fin.val_eq_zero k)) j)
      bias := fun _ _ => 0 }
  have hRw (k : Fin 2) : R.p k.val ≤ Q := by
    change (if k.val = 0 then Q else 1) ≤ Q
    split <;> omega
  have hRe (z : Fin Q → ℝ) : R.eval z = ∑ e, c e * z e := by
    change (∑ e : Fin Q, c e * z e) + 0 = _
    rw [add_zero]
  have hpNonneg {d' L' : ℕ} (S : ReLUNet d' L') : 0 ≤ S.ssnp := by
    apply Finset.prod_nonneg
    intro k _
    apply Real.sSup_nonneg
    rintro _ ⟨I,J,_,_,rfl⟩
    unfold ReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hvNonneg {d' q' L' : ℕ} (S : VectorReLUNet d' q' L') : 0 ≤ S.ssnp := by
    apply Finset.prod_nonneg
    intro k _
    apply Real.sSup_nonneg
    rintro _ ⟨I,J,_,_,rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  let B : ℝ := |a| * h ^ r
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (pow_nonneg hh.le _)
  have hRs : R.ssnp ≤ B * Real.sqrt (Q : ℝ) := by
    unfold ReLUNet.ssnp
    rw [Fin.prod_univ_one]
    apply csSup_le
    · exact ⟨_, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
    · rintro _ ⟨I,J,hI,hJ,rfl⟩
      have hI' : I = Finset.univ := hI
      have hJ' : J = Finset.univ := hJ
      subst I; subst J
      unfold ReLUNet.submatrixNorm
      split
      · positivity
      · let I' := {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))}
        let J' := {j : Fin Q // j ∈ (Finset.univ : Finset (Fin Q))}
        letI : Unique I' := ⟨⟨⟨0, Finset.mem_univ _⟩⟩, fun _ => Subsingleton.elim _ _⟩
        let W : Matrix I' J' ℝ := fun _ j => c j.val
        have hW : (R.weight 0).submatrix (fun i : I' => i.val) (fun j : J' => j.val) = W := rfl
        suffices hnorm : ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖ ≤ B * Real.sqrt (Q : ℝ) by
          rw [← hW] at hnorm
          exact hnorm
        apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (Real.sqrt_nonneg _))
        intro z
        change ‖(Matrix.toEuclideanLin W) z‖ ≤ _
        rw [Matrix.toEuclideanLin_apply, EuclideanSpace.norm_eq, Fintype.sum_unique, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        change Real.sqrt ((∑ j : J', c j.val * z.ofLp j) ^ 2) ≤ _
        have hc2 (j : Fin Q) : c j ^ 2 = B ^ 2 := by rw [← sq_abs, hc]
        have hcs : (∑ j : J', c j.val ^ 2) = (Q : ℝ) * B ^ 2 := by
          rw [← Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun j : Fin Q => c j ^ 2)]
          simp [hc2]
        have hhcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : J' => c j.val) z.ofLp
        rw [hcs] at hhcs
        refine (Real.sqrt_le_sqrt hhcs).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hB]
        ring
  let ds : Fin 3 → ℕ := Fin.cases d (Fin.cases n (fun _ => Q))
  let qs : Fin 3 → ℕ := Fin.cases (Q * n) (fun _ => 1)
  let ls : Fin 3 → ℕ := Fin.cases 2 (Fin.cases L (fun _ => 0))
  let ts : Fin 3 → ℕ := Fin.cases 1 (Fin.cases Q (fun _ => 1))
  have hqn : Q * n ≠ 1 := by
    have := Nat.mul_le_mul_right n (show 1 ≤ Q by omega)
    omega
  let Ns : (j : Fin 3) → if qs j = 1 then ReLUNet (ds j) (ls j) else VectorReLUNet (ds j) (qs j) (ls j) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_))
    · exact cast (if_neg hqn).symm V
    · exact cast (if_pos rfl).symm P
    · exact cast (if_pos rfl).symm R
  have hts (j : Fin 3) : 0 < ts j := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) j
    · exact Nat.zero_lt_succ 0
    · exact hQ
    · exact Nat.zero_lt_succ 0
  have hcompat (i : Fin 2) : ts i.castSucc * qs i.castSucc = ts i.succ * ds i.succ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 * (Q * n) = Q * n
      exact one_mul _
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change Q * 1 = 1 * Q
      rw [one_mul, mul_one]
  let dim : Fin 4 → ℕ := Fin.cases (ts 0 * ds 0) (fun j => ts j * qs j)
  let hInput : ∀ j : Fin 3, dim j.castSucc = ts j * ds j := Fin.cases rfl hcompat
  let data : (j : Fin 3) → ((Fin (ds j) → ℝ) → Fin (qs j) → ℝ) × ((ℕ → ℕ) × ℝ) :=
    fun j => if h : qs j = 1 then
      let S : ReLUNet (ds j) (ls j) := cast (if_pos h) (Ns j)
      (fun x _ => S.eval x, (S.p, S.ssnp))
    else
      let S : VectorReLUNet (ds j) (qs j) (ls j) := cast (if_neg h) (Ns j)
      (S.eval, (S.p, S.ssnp))
  have hd0 : data 0 = (V.eval, (V.p, V.ssnp)) := by
    dsimp only [data]
    rw [dif_neg (show qs 0 ≠ 1 from hqn)]
    let eq0 : (if Q*n = 1 then ReLUNet d 2 else VectorReLUNet d (Q*n) 2) =
        VectorReLUNet d (Q*n) 2 := if_neg hqn
    have heq : cast eq0 (cast eq0.symm V) = V := by simp
    change ((cast eq0 (cast eq0.symm V)).eval,
      ((cast eq0 (cast eq0.symm V)).p, (cast eq0 (cast eq0.symm V)).ssnp)) = _
    rw [heq]
  have hd1 : data 1 = (fun x _ => P.eval x, (P.p, P.ssnp)) := by rfl
  have hd2 : data 2 = (fun x _ => R.eval x, (R.p, R.ssnp)) := by rfl
  let step : (j : Fin 3) → (Fin (dim j.castSucc) → ℝ) → (Fin (dim j.succ) → ℝ) := fun j x i =>
    let out := finProdFinEquiv.symm (Fin.cast (show dim j.succ = ts j * qs j from rfl) i)
    (data j).1 (fun k => x (Fin.cast (hInput j).symm (finProdFinEquiv (out.1, k)))) out.2
  let run := Fin.dfoldl 3 (fun i => Fin (dim i) → ℝ) step
  let W : ℕ := Finset.univ.sup fun j : Fin 3 =>
    ts j * (Finset.univ.sup fun k : Fin (ls j + 2) => (data j).2.1 k.val)
  let G : ℝ := ∏ j : Fin 3, (data j).2.2
  have hOut : dim (Fin.last 3) = 1 := rfl
  have hAs := split_stage_assembly_e3ba7be1 2 ds qs ls ts Ns hts hcompat
  change (if h' : dim (Fin.last 3) = 1 then
    ∃ S : ReLUNet (dim 0) (∑ j, ls j),
      (∀ k : Fin ((∑ j, ls j) + 2), S.p k.val ≤ W) ∧ S.ssnp ≤ G ∧
      ∀ x : Fin (dim 0) → ℝ, S.eval x = run x (Fin.cast h'.symm (0 : Fin 1))
    else _) at hAs
  rw [dif_pos hOut] at hAs
  obtain ⟨S, hSw, hSs, hSe⟩ := hAs
  have hin : dim 0 = d := one_mul d
  have hdepth : (∑ j, ls j) = D := by
    rw [Fin.sum_univ_three]
    change 2 + L + 0 = D
    omega
  let W0 := 10 * n * 2 ^ d
  have hmulW : Q * n ≤ W0 := by
    calc
      Q * n ≤ 2 ^ d * (10 * n) := Nat.mul_le_mul hQd (by omega)
      _ = W0 := Nat.mul_comm _ _
  have hwidth : W ≤ W0 := by
    apply Finset.sup_le
    intro j _
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) j
    · change 1 * (Finset.univ.sup fun k : Fin 4 => (data 0).2.1 k.val) ≤ W0
      rw [one_mul, hd0]
      apply Finset.sup_le
      intro k _
      refine (hVw k).trans (max_le ?_ hmulW)
      have hd' : 4*d ≤ 10*n := by dsimp [n]; omega
      exact hd'.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · change Q * (Finset.univ.sup fun k : Fin (L+2) => (data 1).2.1 k.val) ≤ W0
      rw [hd1]
      calc
        _ ≤ Q * (10*n) := Nat.mul_le_mul_left Q (Finset.sup_le fun k _ => hPw k)
        _ ≤ 2^d * (10*n) := Nat.mul_le_mul_right _ hQd
        _ = W0 := Nat.mul_comm _ _
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change 1 * (Finset.univ.sup fun k : Fin 2 => (data 2).2.1 k.val) ≤ W0
      rw [one_mul, hd2]
      exact (Finset.sup_le fun k _ => hRw k).trans
        ((Nat.le_mul_of_pos_right Q (by omega : 0 < n)).trans hmulW)
  have hG : G ≤ Cstar * |a| * h ^ (r-1) := by
    change (∏ j : Fin 3, (data j).2.2) ≤ _
    rw [Fin.prod_univ_three, hd0, hd1, hd2]
    change V.ssnp * P.ssnp * R.ssnp ≤ _
    have hGamma : 0 ≤ Gamma := (hpNonneg P).trans hPs
    have hPrep : 0 ≤ 4 * (K : ℝ) * Real.sqrt ((Q*n : ℕ) : ℝ) := by positivity
    calc
      _ ≤ (4 * (K : ℝ) * Real.sqrt ((Q*n : ℕ) : ℝ)) * Gamma * (B * Real.sqrt (Q : ℝ)) :=
        mul_le_mul (mul_le_mul hVs hPs (hpNonneg P) hPrep) hRs (hpNonneg R) (mul_nonneg hPrep hGamma)
      _ = 4 * (Q : ℝ) * Real.sqrt (n : ℝ) * Gamma * |a| * h ^ (r-1) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg Q)]
        have hsq := Real.sq_sqrt (Nat.cast_nonneg Q : (0 : ℝ) ≤ (Q : ℝ))
        have hpower : (K : ℝ) * h ^ r = h ^ (r-1) := by
          conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ, mul_left_comm, hKh, mul_one]
        dsimp only [B]
        calc
          _ = 4 * (Real.sqrt (Q : ℝ)) ^ 2 * Real.sqrt (n : ℝ) * Gamma * |a| * ((K : ℝ) * h ^ r) := by ring
          _ = _ := by rw [hsq, hpower]
      _ ≤ _ := by
        have hqReal : (Q : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hQd
        have hcoeff : 4 * (Q : ℝ) ≤ (2 : ℝ) ^ (d+2) := by rw [pow_add]; norm_num; linarith
        dsimp only [Cstar]
        gcongr
  have hfpL {k : ℕ} (p : Fin 1) (i : Fin k) :
      Fin.cast (one_mul k) (finProdFinEquiv (p,i)) = i := by
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    apply Fin.ext
    simp [finProdFinEquiv]
  have hfpR {k : ℕ} (p : Fin k) (i : Fin 1) :
      Fin.cast (mul_one k) (finProdFinEquiv (p,i)) = p := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simp [finProdFinEquiv]
  have h1dim : dim 1 = Q*n := one_mul _
  have h2dim : dim 2 = Q := mul_one _
  let pack (x : Fin d → ℝ) : Fin (dim 0) → ℝ := fun i => x (Fin.cast hin i)
  have hstep0 (x : Fin d → ℝ) (e : Fin Q) (j : Fin n) :
      step 0 (pack x) (Fin.cast h1dim.symm (finProdFinEquiv (e,j))) = Z x e j := by
    dsimp only [step]
    have hi : (finProdFinEquiv.symm
        (Fin.cast (show dim 1 = ts 0 * qs 0 from rfl)
          (Fin.cast h1dim.symm (finProdFinEquiv (e,j))))).2 = finProdFinEquiv (e,j) := by
      generalize hi : finProdFinEquiv (e,j) = i
      have h' : Fin.cast h1dim.symm i = finProdFinEquiv ((0 : Fin 1), i) := by
        apply Fin.ext
        have hv := congrArg (fun k : Fin (Q*n) => k.val) (hfpL 0 i).symm
        exact hv
      rw [h']
      change (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1), i))).2 = i
      rw [Equiv.symm_apply_apply]
    change (data 0).1 _ _ = _
    rw [hd0]
    change V.eval _ _ = _
    convert hVZ x e j using 2
    · funext i
      change x (Fin.cast hin (Fin.cast (hInput 0).symm (finProdFinEquiv (_,i)))) = x i
      exact congrArg x (hfpL _ i)
  have hstep1 (x : Fin d → ℝ) (e : Fin Q) :
      step 1 (step 0 (pack x)) (Fin.cast h2dim.symm e) = P.eval (Z x e) := by
    have hout : finProdFinEquiv.symm (Fin.cast h2dim.symm e) = (e, (0 : Fin 1)) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hv := congrArg (fun k : Fin Q => k.val) (hfpR e 0).symm
      exact hv
    dsimp only [step] at ⊢
    change (data 1).1 (fun j => step 0 (pack x) (Fin.cast (hInput 1).symm
      (finProdFinEquiv ((finProdFinEquiv.symm (Fin.cast h2dim.symm e)).1, j)))) _ = _
    rw [hout, hd1]
    change P.eval (fun j => step 0 (pack x) (Fin.cast h1dim.symm (finProdFinEquiv (e,j)))) = _
    congr 1
    funext j
    exact hstep0 x e j
  have hstep2 (x : Fin d → ℝ) :
      step 2 (step 1 (step 0 (pack x))) (Fin.cast hOut.symm (0 : Fin 1)) = T0 x := by
    dsimp only [step]
    change (data 2).1 _ _ = _
    rw [hd2]
    change R.eval _ = _
    have hin2 (e : Fin Q) : Fin.cast (hInput 2).symm
        (finProdFinEquiv ((0 : Fin 1), e)) = Fin.cast h2dim.symm e := by
      apply Fin.ext
      have hv := congrArg (fun k : Fin Q => k.val) (hfpL 0 e)
      exact hv
    have he : (finProdFinEquiv.symm (0 : Fin (1*1))).1 = (0 : Fin 1) := Subsingleton.elim _ _
    change R.eval (fun e => step 1 (step 0 (pack x))
      (Fin.cast (hInput 2).symm (finProdFinEquiv ((finProdFinEquiv.symm (0 : Fin (1*1))).1, e)))) = _
    simp only [he, hin2, hstep1]
    exact hRe _
  have hEval (x : Fin d → ℝ) : S.eval (pack x) = T0 x := by
    rw [hSe]
    dsimp only [run]
    rw [Fin.dfoldl_succ, Fin.dfoldl_succ, Fin.dfoldl_succ, Fin.dfoldl_zero]
    exact hstep2 x
  have htransport {df Df : ℕ} (hi : df = d) (hl : Df = D) (S' : ReLUNet df Df)
      (hw : ∀ k : Fin (Df+2), S'.p k.val ≤ W0) (hs : S'.ssnp ≤ Cstar * |a| * h^(r-1))
      (he : ∀ x : Fin d → ℝ, S'.eval (fun i => x (Fin.cast hi i)) = T0 x) :
      ∃ N : ReLUNet d D, (∀ k : Fin (D+2), N.p k.val ≤ W0) ∧
        N.ssnp ≤ Cstar * |a| * h^(r-1) ∧ ∀ x, N.eval x = T0 x := by
    subst df; subst Df
    exact ⟨S', hw, hs, he⟩
  obtain ⟨N, hNw, hNs, hNe⟩ := htransport hin hdepth S
    (fun k => (hSw k).trans hwidth) (hSs.trans hG) hEval
  refine ⟨N, hNw, hNs, ?_, ?_⟩
  · change N.eval (fun i => (v i : ℝ)) = 0
    exact (hNe _).trans hTzero
  · intro x
    let y : Fin d → ℝ := fun i => (x i : ℝ)
    change |N.eval y| ≤ _ ∧ |N.eval y - t x| ≤ _
    rw [hNe]
    exact hTb x
  /- @proof-region region.target-node.session.b9ae16b0fafec464 end -/

end Statlib.Imported
