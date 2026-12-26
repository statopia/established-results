import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem routed_grid_factor_prep_7847048f : ∀ (d K Q n : ℕ) (hd : 0 < d) (hK : 2 ≤ K) (hQ : 0 < Q) (hn : 0 < n)
    (tau : Fin d → Fin (K + 1))
    (route : Fin Q × Fin n → Option (Fin d × Fin 3)),
    ∃ V : VectorReLUNet d (Q * n) 2,
      (∀ layer : Fin 4, V.p layer.val ≤ max (4 * d) (Q * n)) ∧
      V.ssnp ≤ 4 * (K : ℝ) * Real.sqrt ((Q * n : ℕ) : ℝ) ∧
      ∀ (x : Fin d → ℝ) (e : Fin Q) (j : Fin n),
        V.eval x (finProdFinEquiv (e, j)) =
          (match route (e, j) with
          | none => 1
          | some (i, k) =>
              let U : ℝ := (K : ℝ) * x i - ((tau i).val : ℝ)
              if k = 0 then max (1 - |U|) 0
              else if k = 1 then max U 0 - max (U - 1) 0
              else max (-U) 0 - max (-U - 1) 0) := by
  /- @proof-region region.target-node.session.e2b54ea3470f235d begin -/
  classical
  intro d K Q n hd hK hQ hn tau route
  let a : Fin d × Fin 4 ≃ Fin (d * 4) := finProdFinEquiv
  let b : Fin d × Fin 3 ≃ Fin (d * 3) := finProdFinEquiv
  let c : Fin Q × Fin n ≃ Fin (Q * n) := finProdFinEquiv
  let p : ℕ → ℕ := fun m => match m with
    | 0 => d
    | 1 => d * 4
    | 2 => d * 3
    | _ => Q * n
  let δ {s : ℕ} (i j : Fin s) : ℝ := if i = j then 1 else 0
  have hδ {s : ℕ} (i : Fin s) (z : Fin s → ℝ) :
      (∑ j, δ i j * z j) = z i := by
    simp [δ, ite_mul, Finset.sum_ite_eq]
  let A : Matrix (Fin (d * 4)) (Fin d) ℝ := fun u j =>
    (if (a.symm u).2 = 0 ∨ (a.symm u).2 = 2 then (K : ℝ) else -(K : ℝ)) *
      δ (a.symm u).1 j
  let A₀ : Fin (d * 4) → ℝ := fun u =>
    (if (a.symm u).2 = 0 ∨ (a.symm u).2 = 2 then -((tau (a.symm u).1).val : ℝ)
     else ((tau (a.symm u).1).val : ℝ)) - (if 2 ≤ (a.symm u).2.val then 1 else 0)
  let B : Matrix (Fin (d * 3)) (Fin (d * 4)) ℝ := fun u j =>
    let i := (b.symm u).1
    let k := (b.symm u).2
    if k = 0 then -δ (a (i, 0)) j - δ (a (i, 1)) j
    else if k = 1 then δ (a (i, 0)) j - δ (a (i, 2)) j
    else δ (a (i, 1)) j - δ (a (i, 3)) j
  let B₀ : Fin (d * 3) → ℝ := fun u => if (b.symm u).2 = 0 then 1 else 0
  let C : Matrix (Fin (Q * n)) (Fin (d * 3)) ℝ := fun u j =>
    match route (c.symm u) with
    | none => 0
    | some v => δ (b v) j
  let C₀ : Fin (Q * n) → ℝ := fun u =>
    match route (c.symm u) with
    | none => 1
    | some _ => 0
  let w : (m : ℕ) → Matrix (Fin (p (m + 1))) (Fin (p m)) ℝ
    | 0 => A
    | 1 => B
    | 2 => C
    | _ + 3 => 0
  let bias : (m : ℕ) → Fin (p (m + 1)) → ℝ
    | 0 => A₀
    | 1 => B₀
    | 2 => C₀
    | _ + 3 => 0
  let V : VectorReLUNet d (Q * n) 2 :=
    { p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by
        intro k
        fin_cases k
        · exact hd
        · change 0 < d * 4; positivity
        · change 0 < d * 3; positivity
        · change 0 < Q * n; positivity
      weight := fun k => w k.val
      bias := fun k => bias k.val }
  let act {s t : ℕ} (M : Matrix (Fin s) (Fin t) ℝ) (z : Fin t → ℝ) (u : Fin s) :=
    ∑ j, M u j * z j
  have hA (z : Fin d → ℝ) (i : Fin d) (k : Fin 4) :
      act A z (a (i,k)) = (if k = 0 ∨ k = 2 then (K : ℝ) else -(K : ℝ)) * z i := by
    simp only [act, A, Equiv.symm_apply_apply]
    simp only [mul_assoc, ← Finset.mul_sum, hδ]
  have hB (z : Fin (d * 4) → ℝ) (i : Fin d) (k : Fin 3) :
      act B z (b (i,k)) = (if k = 0 then -z (a (i,0)) - z (a (i,1))
        else if k = 1 then z (a (i,0)) - z (a (i,2)) else z (a (i,1)) - z (a (i,3))) := by
    simp only [act, B, Equiv.symm_apply_apply]
    split_ifs <;> simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hδ]
  have hC (z : Fin (d * 3) → ℝ) (u : Fin (Q * n)) :
      act C z u = match route (c.symm u) with
        | none => 0
        | some v => z (b v) := by
    dsimp only [act, C]
    cases h : route (c.symm u) <;> simp [h, hδ]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · change d ≤ max (4 * d) (Q * n)
      exact le_trans (by omega) (le_max_left _ _)
    · change d * 4 ≤ max (4 * d) (Q * n)
      exact le_trans (by omega) (le_max_left _ _)
    · change d * 3 ≤ max (4 * d) (Q * n)
      exact le_trans (by omega) (le_max_left _ _)
    · exact le_max_right _ _
  · have sub_bound {s t : ℕ} (M : Matrix (Fin s) (Fin t) ℝ) (D : ℝ) (hD : 0 ≤ D)
        (hm : ∀ z : Fin t → ℝ, (∑ i, act M z i ^ 2) ≤ D ^ 2 * ∑ j, z j ^ 2)
        (I : Finset (Fin s)) (J : Finset (Fin t)) :
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (M.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))‖ ≤ D := by
      apply ContinuousLinearMap.opNorm_le_bound _ hD
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      let z : Fin t → ℝ := fun j => if hj : j ∈ J then x.ofLp ⟨j,hj⟩ else 0
      have hz (j : {j // j ∈ J}) : z j.val = x.ofLp j := by
        simp [z, j.property]
      have hinsum : (∑ j, z j ^ 2) = ∑ j : {j // j ∈ J}, (x.ofLp j) ^ 2 := by
        calc
          (∑ j, z j ^ 2) = ∑ j ∈ J, z j ^ 2 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            simp [z, hj]
          _ = _ := by
            rw [Finset.sum_subtype (F := inferInstance) J (fun _ => Iff.rfl)]
            simp only [hz]
      have hout (i : {i // i ∈ I}) :
          ((Matrix.toEuclideanLin (M.submatrix
            (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))) x).ofLp i =
              act M z i.val := by
        rw [Matrix.ofLp_toEuclideanLin_apply]
        change (∑ j : {j // j ∈ J}, M i.val j.val * x.ofLp j) = ∑ j, M i.val j * z j
        calc
          _ = ∑ j ∈ J, M i.val j * z j := by
            rw [Finset.sum_subtype (F := inferInstance) J (fun _ => Iff.rfl)]
            simp only [hz]
          _ = _ := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            simp [z, hj]
      change (∑ i : {i // i ∈ I}, ((Matrix.toEuclideanLin
        (M.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))) x).ofLp i ^ 2) ≤ _
      simp only [hout, ← hinsum]
      calc
        _ = ∑ i ∈ I, act M z i ^ 2 := (Finset.sum_subtype I (fun _ => Iff.rfl) _).symm
        _ ≤ ∑ i, act M z i ^ 2 := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
        _ ≤ _ := hm z
    have reindex {m l : ℕ} (e' : Fin d × Fin l ≃ Fin m) (f : Fin m → ℝ) :
        (∑ u, f u) = ∑ i : Fin d, ∑ k : Fin l, f (e' (i,k)) := by
      calc
        _ = ∑ v : Fin d × Fin l, f (e' v) :=
          Fintype.sum_equiv e'.symm _ _ (fun u => by rw [e'.apply_symm_apply])
        _ = _ := Fintype.sum_prod_type _
    have hAA (z : Fin d → ℝ) :
        (∑ i, act A z i ^ 2) ≤ (2 * (K : ℝ)) ^ 2 * ∑ i, z i ^ 2 := by
      rw [reindex a, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hk (k : Fin 4) : act A z (a (i,k)) ^ 2 = ((K : ℝ) * z i) ^ 2 := by
        rw [hA]
        split_ifs <;> ring
      simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring_nf
      exact le_rfl
    have hBB (z : Fin (d * 4) → ℝ) :
        (∑ i, act B z i ^ 2) ≤ (2 : ℝ) ^ 2 * ∑ j, z j ^ 2 := by
      rw [reindex b, reindex a, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, hB]
      simp only [if_true, if_neg (show (1 : Fin 3) ≠ 0 by decide),
        if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)]
      nlinarith only [sq_nonneg (z (a (i,0)) - z (a (i,1))),
        sq_nonneg (z (a (i,0)) + z (a (i,2))), sq_nonneg (z (a (i,1)) + z (a (i,3))),
        sq_nonneg (z (a (i,2))), sq_nonneg (z (a (i,3)))]
    have hCC (z : Fin (d * 3) → ℝ) :
        (∑ i, act C z i ^ 2) ≤ (Real.sqrt ((Q * n : ℕ) : ℝ)) ^ 2 * ∑ j, z j ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ ((Q * n : ℕ) : ℝ))]
      calc
        _ ≤ ∑ _i : Fin (Q * n), ∑ j, z j ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [hC]
          cases route (c.symm i) with
          | none =>
              change (0 : ℝ) ^ 2 ≤ ∑ j, z j ^ 2
              simpa only [zero_pow (by decide : 2 ≠ 0)] using
                (Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (z j)))
          | some v => exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ (b v))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let D : Fin 3 → ℝ := fun k => match k.val with
      | 0 => 2 * (K : ℝ)
      | 1 => 2
      | _ => Real.sqrt ((Q * n : ℕ) : ℝ)
    have hD (k : Fin 3) : 0 ≤ D k := by
      fin_cases k
      · change 0 ≤ 2 * (K : ℝ); positivity
      · change (0 : ℝ) ≤ 2; norm_num
      · exact Real.sqrt_nonneg _
    have hw (k : Fin 3) : ∀ z : Fin (V.p k.val) → ℝ,
        (∑ i, act (V.weight k) z i ^ 2) ≤ D k ^ 2 * ∑ j, z j ^ 2 := by
      fin_cases k
      · exact hAA
      · exact hBB
      · exact hCC
    have hsub (k : Fin 3) (I : Finset (Fin (V.p (k.val + 1))))
        (J : Finset (Fin (V.p k.val))) :
        0 ≤ V.submatrixNorm k I J ∧ V.submatrixNorm k I J ≤ D k := by
      unfold VectorReLUNet.submatrixNorm
      split_ifs
      · exact ⟨le_rfl, hD k⟩
      · exact ⟨norm_nonneg _, sub_bound (V.weight k) (D k) (hD k) (hw k) I J⟩
    let S (m : ℕ) : Finset (Fin (V.p m)) := if m = 0 ∨ m = 3 then Finset.univ else ∅
    have hS (m : Fin 4) : V.admissible m.val (S m.val) := by
      fin_cases m <;> simp [VectorReLUNet.admissible, S]
    have hLayer (k : Fin 3) : 0 ≤ V.layerSSNP k ∧ V.layerSSNP k ≤ D k := by
      unfold VectorReLUNet.layerSSNP
      let T : Set ℝ := {a' | ∃ (I : Finset (Fin (V.p (k.val + 1))))
        (J : Finset (Fin (V.p k.val))), V.admissible (k.val + 1) I ∧
          V.admissible k.val J ∧ a' = V.submatrixNorm k I J}
      change 0 ≤ sSup T ∧ sSup T ≤ D k
      have htop : ∀ a' ∈ T, a' ≤ D k := by
        rintro _ ⟨I, J, _, _, rfl⟩
        exact (hsub k I J).2
      have hk : k.val < 3 := k.isLt
      have hmem : V.submatrixNorm k (S (k.val + 1)) (S k.val) ∈ T :=
        ⟨_, _, hS ⟨k.val + 1, by omega⟩, hS ⟨k.val, by omega⟩, rfl⟩
      have hb : BddAbove T := bddAbove_def.mpr ⟨D k, htop⟩
      exact ⟨le_trans (hsub k _ _).1 (le_csSup hb hmem), csSup_le ⟨_, hmem⟩ htop⟩
    calc
      V.ssnp ≤ ∏ k : Fin 3, D k :=
        Finset.prod_le_prod (fun k _ => (hLayer k).1) (fun k _ => (hLayer k).2)
      _ = _ := by
        simp only [Fin.prod_univ_succ]
        change (2 * (K : ℝ)) * (2 * (Real.sqrt ((Q * n : ℕ) : ℝ) * 1)) = _
        ring
  · intro x e j
    let U : Fin d → ℝ := fun i => (K : ℝ) * x i - ((tau i).val : ℝ)
    let z₁ : Fin (d * 4) → ℝ := V.hiddenEval x 1 (by decide)
    let z₂ : Fin (d * 3) → ℝ := V.hiddenEval x 2 (by decide)
    have hz₁ (i : Fin d) (k : Fin 4) : z₁ (a (i,k)) =
        max ((if k = 0 ∨ k = 2 then U i else -U i) - (if 2 ≤ k.val then 1 else 0)) 0 := by
      change max (act A x (a (i,k)) + A₀ (a (i,k))) 0 = _
      rw [hA]
      simp only [A₀, Equiv.symm_apply_apply]
      congr 1
      split_ifs <;> dsimp [U] <;> ring
    have hz₂ (i : Fin d) (k : Fin 3) : z₂ (b (i,k)) =
        (if k = 0 then max (1 - |U i|) 0
        else if k = 1 then max (U i) 0 - max (U i - 1) 0
        else max (-U i) 0 - max (-U i - 1) 0) := by
      change max (act B z₁ (b (i,k)) + B₀ (b (i,k))) 0 = _
      rw [hB]
      simp only [B₀, Equiv.symm_apply_apply]
      have h0 : z₁ (a (i,0)) = max (U i) 0 := by rw [hz₁]; norm_num
      have h1 : z₁ (a (i,1)) = max (-U i) 0 := by
        rw [hz₁, if_neg (by decide), if_neg (by decide), sub_zero]
      have h2 : z₁ (a (i,2)) = max (U i - 1) 0 := by rw [hz₁]; norm_num
      have h3 : z₁ (a (i,3)) = max (-U i - 1) 0 := by
        rw [hz₁, if_neg (by decide), if_pos (by decide)]
      rw [h0, h1, h2, h3]
      split_ifs with h h'
      · have habs : max (U i) 0 + max (-U i) 0 = |U i| := by
          rcases le_total 0 (U i) with hu | hu
          · rw [max_eq_left hu, max_eq_right (by linarith), abs_of_nonneg hu, add_zero]
          · rw [max_eq_right hu, max_eq_left (by linarith), abs_of_nonpos hu, zero_add]
        congr 1
        linarith
      · rw [add_zero, max_eq_left (sub_nonneg.mpr (max_le_max (by linarith) le_rfl) :
          0 ≤ max (U i) 0 - max (U i - 1) 0)]
      · rw [add_zero, max_eq_left (sub_nonneg.mpr (max_le_max (by linarith) le_rfl) :
          0 ≤ max (-U i) 0 - max (-U i - 1) 0)]
    change act C z₂ (c (e,j)) + C₀ (c (e,j)) = _
    rw [hC]
    simp only [C₀, Equiv.symm_apply_apply]
    cases hr : route (e,j) with
    | none => simp
    | some v =>
        obtain ⟨i,k⟩ := v
        simpa [hr, U] using hz₂ i k
  /- @proof-region region.target-node.session.e2b54ea3470f235d end -/

end Statlib.Imported
