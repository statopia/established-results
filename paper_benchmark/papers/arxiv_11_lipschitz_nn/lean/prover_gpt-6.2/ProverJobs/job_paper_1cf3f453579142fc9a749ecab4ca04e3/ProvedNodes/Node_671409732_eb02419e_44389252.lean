import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1076251473_e3ba7be1_33a2773c
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_807826274_5ffcbf06_74a91a5f


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem binary_zero_product_eb02419e : ∀ (B : ℕ) (hB : 1 ≤ B),
    ∃ N : ReLUNet 2 B,
      (∀ k : Fin (B + 2), N.p k.val ≤ 9) ∧
      N.ssnp ≤ 3 * Real.sqrt (2 * Real.exp 1) ∧
      ∀ x : UnitCube 2,
        let z : Fin 2 → ℝ := fun i => (x i : ℝ)
        N.eval z ∈ Set.Icc (0 : ℝ) 1 ∧
          ((z 0 = 0 ∨ z 1 = 0) → N.eval z = 0) ∧
          |N.eval z - z 0 * z 1| ≤ 6 * (2 : ℝ) ^ (-(2 * (B : ℤ))) := by
  /- @proof-region region.target-node.session.4facc9fcd1d368f0 begin -/
  intro B hB
  let h : ℝ := 1 / (2 : ℝ) ^ B
  let f : ℝ → ℝ := fun t =>
    let j : ℝ := (Int.floor (t / h) : ℝ)
    (2 * j + 1) * t * h - j * (j + 1) * h ^ (2 : ℕ)
  obtain ⟨Q, hQw, hQn, hQeval⟩ := dyadic_square_split_net_5ffcbf06 B hB
  change ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → Q.eval (fun _ : Fin 1 => t) = f t at hQeval
  have hh : 0 < h := by dsimp [h]; positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hpow : h ^ (2 : ℕ) = (2 : ℝ) ^ (-(2 * (B : ℤ))) := by
    rw [zpow_neg, show 2 * (B : ℤ) = ((B * 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]
    simp [h, div_pow]
  let rem : ℝ → ℝ := fun r => r - (Int.floor r : ℝ)
  have hr (r : ℝ) : 0 ≤ rem r ∧ rem r < 1 := by
    exact ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
  have hf (r : ℝ) : f (r * h) = (r * h)^2 + h^2 * rem r * (1 - rem r) := by
    change (2 * (Int.floor (r * h / h) : ℝ) + 1) * (r * h) * h -
      (Int.floor (r * h / h) : ℝ) * ((Int.floor (r * h / h) : ℝ) + 1) * h^2 =
      (r * h)^2 + h^2 * (r - (Int.floor r : ℝ)) * (1 - (r - (Int.floor r : ℝ)))
    rw [mul_div_cancel_right₀ r hh.ne']
    ring
  have hψ (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      let ψ := 2 * (f ((x + y) / 2) - f (x / 2) - f (y / 2))
      ψ ∈ Set.Icc (0 : ℝ) 1 ∧ ((x = 0 ∨ y = 0) → ψ = 0) ∧
        |ψ - x * y| ≤ 6 * (2 : ℝ) ^ (-(2 * (B : ℤ))) := by
    let a := x / 2 / h
    let b := y / 2 / h
    let u := rem a
    let v := rem b
    have ha : a * h = x / 2 := by dsimp [a]; field_simp
    have hb : b * h = y / 2 := by dsimp [b]; field_simp
    have hab : (a + b) * h = (x + y) / 2 := by rw [add_mul, ha, hb]; ring
    have ha0 : 0 ≤ a := by dsimp [a]; exact div_nonneg (div_nonneg hx.1 (by norm_num)) hh.le
    have hb0 : 0 ≤ b := by dsimp [b]; exact div_nonneg (div_nonneg hy.1 (by norm_num)) hh.le
    obtain ⟨hu0, hu1⟩ := hr a
    obtain ⟨hv0, hv1⟩ := hr b
    have hfloor (e : ℝ) (he : 0 ≤ e) : (0 : ℝ) ≤ (Int.floor e : ℝ) := by
      have : (0 : ℤ) ≤ Int.floor e := Int.floor_nonneg.mpr he
      exact_mod_cast this
    have hua : u ≤ a := sub_le_self _ (hfloor a ha0)
    have hvb : v ≤ b := sub_le_self _ (hfloor b hb0)
    have hu : u = a - (Int.floor a : ℝ) := rfl
    have hv : v = b - (Int.floor b : ℝ) := rfl
    have hprod : u * v ≤ a * b := mul_le_mul hua hvb hv0 ha0
    have hform : ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ e ≤ a * b ∧
        x * y - 2 * (f ((x + y) / 2) - f (x / 2) - f (y / 2)) = 4 * h^2 * e := by
      have hxy : x * y = 4 * h^2 * (a * b) := by
        have hx' : x = 2 * (a * h) := by linarith [ha]
        have hy' : y = 2 * (b * h) := by linarith [hb]
        calc x * y = (2 * (a * h)) * (2 * (b * h)) := congrArg₂ (· * ·) hx' hy'
          _ = _ := by ring
      have hform' : x * y - 2 * (f ((x + y) / 2) - f (x / 2) - f (y / 2)) =
          2 * h^2 * (u * (1 - u) + v * (1 - v) - rem (a + b) * (1 - rem (a + b))) := by
        rw [← hab, ← ha, ← hb, hf, hf, hf, hxy]
        change _ = 2 * h^2 * (rem a * (1 - rem a) + rem b * (1 - rem b) - _)
        ring
      by_cases hc : u + v < 1
      · have hs : Int.floor (a + b) = Int.floor a + Int.floor b := by
          apply Int.floor_eq_iff.mpr
          push_cast
          change 0 ≤ u at hu0
          change 0 ≤ v at hv0
          rw [hu, hv] at hc
          rw [hu] at hu0
          rw [hv] at hv0
          constructor <;> linarith
        have heq : rem (a + b) = u + v := by
          change a + b - (Int.floor (a + b) : ℝ) = u + v
          rw [hs, hu, hv]; push_cast; ring
        refine ⟨u * v, mul_nonneg hu0 hv0, ?_, hprod, ?_⟩
        · exact mul_le_one₀ hu1.le hv0 hv1.le
        · rw [hform', heq]; ring
      · have hs : Int.floor (a + b) = Int.floor a + Int.floor b + 1 := by
          apply Int.floor_eq_iff.mpr
          push_cast
          have hc' : 1 ≤ u + v := le_of_not_gt hc
          change u < 1 at hu1
          change v < 1 at hv1
          rw [hu, hv] at hc'
          rw [hu] at hu1
          rw [hv] at hv1
          constructor <;> linarith
        have heq : rem (a + b) = u + v - 1 := by
          change a + b - (Int.floor (a + b) : ℝ) = u + v - 1
          rw [hs, hu, hv]; push_cast; ring
        have hnu : 0 ≤ 1 - u := sub_nonneg.mpr hu1.le
        have hnv : 0 ≤ 1 - v := sub_nonneg.mpr hv1.le
        refine ⟨(1-u)*(1-v), mul_nonneg hnu hnv, ?_, ?_, ?_⟩
        · exact mul_le_one₀ (by linarith only [hu0]) hnv (by linarith only [hv0])
        · exact (mul_le_mul (show 1-u ≤ v by linarith [le_of_not_gt hc])
            (show 1-v ≤ u by linarith [le_of_not_gt hc]) hnv hv0).trans (by rw [mul_comm]; exact hprod)
        · rw [hform', heq]; ring
    obtain ⟨e, he0, he1, heab, heq⟩ := hform
    let ψ := 2 * (f ((x + y) / 2) - f (x / 2) - f (y / 2))
    change ψ ∈ Set.Icc (0 : ℝ) 1 ∧ _ ∧ _
    change x * y - ψ = 4 * h^2 * e at heq
    have hscale : 0 ≤ 4 * h^2 := by positivity
    have hxy : x * y = 4 * h^2 * (a * b) := by
      calc x * y = (2 * (a * h)) * (2 * (b * h)) := by rw [ha, hb]; ring
        _ = _ := by ring
    have hlo : 0 ≤ ψ := by linarith [mul_le_mul_of_nonneg_left heab hscale]
    have hhi : ψ ≤ x * y := by linarith [mul_nonneg hscale he0]
    refine ⟨⟨hlo, hhi.trans (mul_le_one₀ hx.2 hy.1 hy.2)⟩, ?_, ?_⟩
    · rintro (hz | hz)
      · simp [ψ, hz, hf0]
      · simp [ψ, hz, hf0]
    · rw [abs_of_nonpos (sub_nonpos.mpr hhi), ← hpow]
      change -(ψ - x * y) ≤ 6 * h^2
      linarith [mul_le_mul_of_nonneg_left he1 hscale, sq_nonneg h]
  let M : Matrix (Fin 3) (Fin 2) ℝ := fun i j =>
    if i = 0 ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 / 2 else 0
  let P : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => if j = 0 then 2 else -2
  let A : VectorReLUNet 2 3 0 := {
    p := fun k => if k = 0 then 2 else 3
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by intro k; split <;> decide
    weight := fun k => by
      have hk : k = 0 := by apply Fin.ext; have := k.isLt; change k.val = 0; omega
      subst k
      exact M
    bias := fun _ _ => 0 }
  let C : ReLUNet 3 0 := {
    p := fun k => if k = 0 then 3 else 1
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by intro k; split <;> decide
    weight := fun k => by
      have hk : k = 0 := by apply Fin.ext; have := k.isLt; change k.val = 0; omega
      subst k
      exact P
    bias := fun _ _ => 0 }
  have hAeval (z : Fin 2 → ℝ) : A.eval z = ![(z 0 + z 1) / 2, z 0 / 2, z 1 / 2] := by
    funext i
    change (∑ j : Fin 2, M i j * z j) + 0 = _
    fin_cases i <;> simp [Fin.sum_univ_two, M] <;> ring
  have hCeval (z : Fin 3 → ℝ) : C.eval z = 2 * (z 0 - z 1 - z 2) := by
    change (∑ j : Fin 3, P 0 j * z j) + 0 = _
    simp [Fin.sum_univ_three, P]
    ring
  have hnorm {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hR : ∀ z : Fin n → ℝ, (∑ i, (∑ j, R i j * z j) ^ 2) ≤ c^2 * ∑ j, (z j)^2) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (R.submatrix (fun i : {i : Fin m // i ∈ (Finset.univ : Finset (Fin m))} => i.val)
          (fun j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))} => j.val)))‖ ≤ c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro z
    let v : Fin n → ℝ := fun j => z.ofLp ⟨j, Finset.mem_univ _⟩
    let s : Fin m → ℝ := fun i => ∑ j, R i j * v j
    have hv (j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))}) : z.ofLp j = v j.val := rfl
    have hs (i : {i : Fin m // i ∈ (Finset.univ : Finset (Fin m))}) :
        ((R.submatrix Subtype.val Subtype.val).mulVec z.ofLp) i = s i.val := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hv, s]
      exact (Finset.sum_subtype Finset.univ (fun _ : Fin n => Iff.rfl) (fun j => R i.val j * v j)).symm
    change ‖(Matrix.toEuclideanLin (R.submatrix Subtype.val Subtype.val)) z‖ ≤ c * ‖z‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, hs, hv]
    rw [← Finset.sum_subtype Finset.univ (fun _ : Fin m => Iff.rfl) (fun i => (s i)^2),
      ← Finset.sum_subtype Finset.univ (fun _ : Fin n => Iff.rfl) (fun j => (v j)^2)]
    exact hR v
  have hA : A.ssnp ≤ Real.sqrt 3 / 2 := by
    rw [VectorReLUNet.ssnp, Fin.prod_univ_one, VectorReLUNet.layerSSNP]
    apply csSup_le
    · exact ⟨_, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
    · rintro _ ⟨I, J, hI, hJ, rfl⟩
      change I = Finset.univ at hI
      change J = Finset.univ at hJ
      subst I; subst J
      unfold VectorReLUNet.submatrixNorm
      split
      · positivity
      · exact hnorm M _ (by positivity) (by
          intro z
          have hs : (Real.sqrt 3 / 2)^2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          rw [hs]
          simp only [Fin.sum_univ_three, Fin.sum_univ_two]
          change ((1/2)*z 0 + (1/2)*z 1)^2 + ((1/2)*z 0 + 0*z 1)^2 +
            (0*z 0 + (1/2)*z 1)^2 ≤ (3/4)*(z 0 ^ 2 + z 1 ^ 2)
          nlinarith only [sq_nonneg (z 0 - z 1)])
  have hC : C.ssnp ≤ 2 * Real.sqrt 3 := by
    rw [ReLUNet.ssnp, Fin.prod_univ_one, ReLUNet.layerSSNP]
    apply csSup_le
    · exact ⟨_, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
    · rintro _ ⟨I, J, hI, hJ, rfl⟩
      change I = Finset.univ at hI
      change J = Finset.univ at hJ
      subst I; subst J
      unfold ReLUNet.submatrixNorm
      split
      · positivity
      · exact hnorm P _ (by positivity) (by
          intro z
          have hs : (2 * Real.sqrt 3)^2 = 12 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          rw [hs]
          simp only [Fin.sum_univ_one, Fin.sum_univ_three]
          change (2*z 0 + (-2)*z 1 + (-2)*z 2)^2 ≤ 12*(z 0^2 + z 1^2 + z 2^2)
          nlinarith only [sq_nonneg (z 0 + z 1), sq_nonneg (z 0 + z 2), sq_nonneg (z 1 - z 2)])
  let d : Fin 3 → ℕ := ![2, 1, 3]
  let q : Fin 3 → ℕ := ![3, 1, 1]
  let D : Fin 3 → ℕ := ![0, B, 0]
  let t : Fin 3 → ℕ := ![1, 3, 1]
  let T : (j : Fin 3) → if q j = 1 then ReLUNet (d j) (D j) else
      VectorReLUNet (d j) (q j) (D j) :=
    Fin.cases A (Fin.cases Q (Fin.cases C (fun i => Fin.elim0 i)))
  have ht : ∀ j : Fin 3, 0 < t j := by intro j; fin_cases j <;> decide
  have hc : ∀ i : Fin 2, t i.castSucc * q i.castSucc = t i.succ * d i.succ := by
    intro i; fin_cases i <;> rfl
  let dim : Fin 4 → ℕ := Fin.cases (t 0 * d 0) (fun j => t j * q j)
  let inp : ∀ j : Fin 3, dim j.castSucc = t j * d j := Fin.cases rfl (fun i => hc i)
  let data : (j : Fin 3) → ((Fin (d j) → ℝ) → Fin (q j) → ℝ) × ((ℕ → ℕ) × ℝ) :=
    fun j => if hj : q j = 1 then
      let S : ReLUNet (d j) (D j) := cast (if_pos hj) (T j)
      (fun x _ => S.eval x, (S.p, S.ssnp))
    else
      let V : VectorReLUNet (d j) (q j) (D j) := cast (if_neg hj) (T j)
      (V.eval, (V.p, V.ssnp))
  let step : (j : Fin 3) → (Fin (dim j.castSucc) → ℝ) → (Fin (dim j.succ) → ℝ) :=
    fun j x i =>
      let out := finProdFinEquiv.symm (Fin.cast (show dim j.succ = t j * q j from rfl) i)
      (data j).1 (fun k => x (Fin.cast (inp j).symm (finProdFinEquiv (out.1, k)))) out.2
  let W := Finset.univ.sup fun j : Fin 3 =>
    t j * (Finset.univ.sup fun k : Fin (D j + 2) => (data j).2.1 k.val)
  let G := ∏ j : Fin 3, (data j).2.2
  have hL : (∑ j, D j) = B := by
    rw [Fin.sum_univ_three]
    change 0 + B + 0 = B
    simp
  have assembled : ∃ S : ReLUNet 2 (∑ j, D j),
      (∀ k : Fin ((∑ j, D j) + 2), S.p k.val ≤ W) ∧ S.ssnp ≤ G ∧
      ∀ z : Fin 2 → ℝ, S.eval z = Fin.dfoldl 3 (fun i => Fin (dim i) → ℝ) step z (0 : Fin 1) := by
    exact split_stage_assembly_e3ba7be1 2 d q D t T ht hc
  rw [hL] at assembled
  obtain ⟨S, hSw, hSn, hSe⟩ := assembled
  have hW : W ≤ 9 := by
    apply Finset.sup_le_iff.mpr
    intro j _
    fin_cases j
    · change 1 * (Finset.univ.sup fun k : Fin 2 => A.p k.val) ≤ 9
      rw [one_mul]
      apply Finset.sup_le_iff.mpr
      intro k _
      change (if k.val = 0 then 2 else 3) ≤ 9
      split <;> decide
    · change 3 * (Finset.univ.sup fun k : Fin (B + 2) => Q.p k.val) ≤ 9
      have hw : (Finset.univ.sup fun k : Fin (B + 2) => Q.p k.val) ≤ 3 :=
        Finset.sup_le_iff.mpr (fun k _ => hQw k)
      omega
    · change 1 * (Finset.univ.sup fun k : Fin 2 => C.p k.val) ≤ 9
      rw [one_mul]
      apply Finset.sup_le_iff.mpr
      intro k _
      change (if k.val = 0 then 3 else 1) ≤ 9
      split <;> decide
  refine ⟨S, fun k => (hSw k).trans hW, ?_, ?_⟩
  · apply hSn.trans
    dsimp only [G]
    rw [Fin.prod_univ_three]
    change A.ssnp * Q.ssnp * C.ssnp ≤ _
    have hn {d L : ℕ} (R : ReLUNet d L) : 0 ≤ R.ssnp := by
      unfold ReLUNet.ssnp
      apply Finset.prod_nonneg
      intro k _
      unfold ReLUNet.layerSSNP
      apply Real.sSup_nonneg
      rintro _ ⟨I, J, _, _, rfl⟩
      unfold ReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
    calc
      A.ssnp * Q.ssnp * C.ssnp ≤
          (Real.sqrt 3 / 2 * Real.sqrt (2 * Real.exp 1)) * (2 * Real.sqrt 3) := by
        exact mul_le_mul (mul_le_mul hA hQn (hn Q) (by positivity)) hC (hn C) (by positivity)
      _ = _ := by
        calc
          _ = (Real.sqrt 3)^2 * Real.sqrt (2 * Real.exp 1) := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · intro x
    let z : Fin 2 → ℝ := fun i => (x i : ℝ)
    have h₀ : z 0 ∈ Set.Icc (0 : ℝ) 1 := (x 0).property
    have h₁ : z 1 ∈ Set.Icc (0 : ℝ) 1 := (x 1).property
    have heval : S.eval z = 2 * (f ((z 0 + z 1) / 2) - f (z 0 / 2) - f (z 1 / 2)) := by
      rw [hSe z, Fin.dfoldl_succ, Fin.dfoldl_succ, Fin.dfoldl_succ, Fin.dfoldl_zero]
      have hs0 (v : Fin 2 → ℝ) (i : Fin 3) : step 0 v i = A.eval v i := by
        fin_cases i <;> (unfold step; change A.eval _ _ = A.eval v _)
        all_goals
          apply congrArg (fun w => A.eval w _)
          funext k
          fin_cases k <;> (apply congrArg v; apply Fin.ext; dsimp [Fin.cast, finProdFinEquiv, t, d, q])
      have hs1 (v : Fin 3 → ℝ) (i : Fin 3) : step 1 v i = Q.eval (fun _ : Fin 1 => v i) := by
        fin_cases i <;> (unfold step; change Q.eval _ = Q.eval _)
        all_goals
          apply congrArg Q.eval
          funext k
          fin_cases k <;> (apply congrArg v; apply Fin.ext; dsimp [Fin.cast, finProdFinEquiv, t, d, q])
      have hs2 (v : Fin 3 → ℝ) : step 2 v (0 : Fin 1) = C.eval v := by
        unfold step
        change C.eval _ = C.eval v
        apply congrArg C.eval
        funext j
        fin_cases j <;> (apply congrArg v; apply Fin.ext; dsimp [Fin.cast, finProdFinEquiv, t, d, q])
      change step 2 (step 1 (step 0 z)) (0 : Fin 1) = _
      rw [hs2, funext (hs1 (step 0 z)), funext (hs0 z), hCeval, hAeval]
      change 2 * (Q.eval (fun _ : Fin 1 => (z 0 + z 1) / 2) -
        Q.eval (fun _ : Fin 1 => z 0 / 2) - Q.eval (fun _ : Fin 1 => z 1 / 2)) = _
      obtain ⟨hl₀, hu₀⟩ := h₀
      obtain ⟨hl₁, hu₁⟩ := h₁
      change 0 ≤ z 0 at hl₀
      change z 0 ≤ 1 at hu₀
      change 0 ≤ z 1 at hl₁
      change z 1 ≤ 1 at hu₁
      rw [hQeval ((z 0 + z 1) / 2) ⟨by linarith only [hl₀, hl₁], by linarith only [hu₀, hu₁]⟩,
        hQeval (z 0 / 2) ⟨by linarith only [hl₀], by linarith only [hu₀]⟩,
        hQeval (z 1 / 2) ⟨by linarith only [hl₁], by linarith only [hu₁]⟩]
    change S.eval z ∈ Set.Icc (0 : ℝ) 1 ∧
      ((z 0 = 0 ∨ z 1 = 0) → S.eval z = 0) ∧
      |S.eval z - z 0 * z 1| ≤ 6 * (2 : ℝ) ^ (-(2 * (B : ℤ)))
    rw [heval]
    exact hψ (z 0) (z 1) h₀ h₁
  /- @proof-region region.target-node.session.4facc9fcd1d368f0 end -/

end Statlib.Imported
