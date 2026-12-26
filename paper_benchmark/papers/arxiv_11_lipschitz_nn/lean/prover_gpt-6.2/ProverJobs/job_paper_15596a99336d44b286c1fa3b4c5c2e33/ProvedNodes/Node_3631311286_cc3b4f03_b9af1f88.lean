import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a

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
theorem parallel_product_readout_cc3b4f03 : ∀ (m b T L W : ℕ) (hm : 0 < m) (hb : 0 < b) (hT : 0 < T)
    (P : ReLUNet b L) (hP : ∀ k : Fin (L + 2), P.p k.val ≤ W)
    (s : Fin T × Fin b → Fin m) (g beta : Fin T → Fin b → ℝ)
    (u : Fin T → ℝ) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hg : ∀ (t : Fin T) (j : Fin b), |g t j| ≤ C)
    (hu : ∀ t : Fin T, |u t| ≤ a),
    ∃ Q : VectorReLUNet m 1 L,
      Q.width ≤ max m (T * W) ∧
      Q.ssnp ≤ (T : ℝ) * Real.sqrt (b : ℝ) * C * a * P.ssnp ∧
      (∀ w : Fin m → ℝ,
        Q.eval w (0 : Fin 1) =
          ∑ t : Fin T, u t * P.eval (fun j : Fin b => g t j * w (s (t, j)) + beta t j)) := by
  /- @proof-region region.target-node.session.3c2fe46942bb7f1f begin -/
  intro m b T L W hm hb hT P hP s g beta u C a hC ha hg hu
  classical
  let V : VectorReLUNet b 1 L := ⟨P.p, P.inputWidth, P.outputWidth,
    P.positiveWidth, P.weight, P.bias⟩
  have hhidden (x : Fin b → ℝ) (k : ℕ) (hk : k ≤ L) :
      V.hiddenEval x k hk = P.hiddenEval x k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval]
      rw [ih]
      rfl
  have hVev (x : Fin b → ℝ) : V.eval x 0 = P.eval x := by
    unfold VectorReLUNet.eval ReLUNet.eval
    rw [hhidden]
    rfl
  have hVad (k : ℕ) (I : Finset (Fin (P.p k))) : V.admissible k I = P.admissible k I := by
    cases k <;> rfl
  have hVnorm : V.ssnp = P.ssnp := by
    unfold VectorReLUNet.ssnp ReLUNet.ssnp
    congr 1
    funext k
    unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
    simp only [hVad]
    rfl
  have hVw : V.width ≤ W := Finset.sup_le fun k _ => hP k
  have hbW : b ≤ W := by
    have H : P.p 0 ≤ W := hP (⟨0, by omega⟩ : Fin (L + 2))
    rwa [P.inputWidth] at H
  have h1W : 1 ≤ W := by
    simpa only [P.outputWidth] using hP (⟨L + 1, by omega⟩ : Fin (L + 2))
  have layer_nonneg {d e l : ℕ} (N : VectorReLUNet d e l) (k : Fin (l + 1)) :
      0 ≤ N.layerSSNP k := by
    have adm (r : ℕ) : ∃ I, N.admissible r I := by
      cases r with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ r =>
        by_cases hr : r < l
        · exact ⟨∅, by simp [VectorReLUNet.admissible, hr]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hr]⟩
    obtain ⟨I, hI⟩ := adm (k.val + 1)
    obtain ⟨J, hJ⟩ := adm k.val
    refine le_trans ?_ (le_csSup ?_ ⟨I, J, hI, hJ, rfl⟩)
    · unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    · apply Set.Finite.bddAbove
      apply (Set.finite_range (fun t : Finset (Fin (N.p (k.val + 1))) ×
        Finset (Fin (N.p k.val)) => N.submatrixNorm k t.1 t.2)).subset
      rintro r ⟨I', J', _, _, rfl⟩
      exact ⟨(I', J'), rfl⟩
  have ssnp_nonneg {d e l : ℕ} (N : VectorReLUNet d e l) : 0 ≤ N.ssnp := by
    unfold VectorReLUNet.ssnp
    exact Finset.prod_nonneg fun k _ => layer_nonneg N k
  cases T with
  | zero => omega
  | succ n =>
    let d : Fin (n + 1) → ℕ := fun _ => b
    let e : Fin (n + 1) → ℕ := fun _ => 1
    obtain ⟨R, hRev, hRw, hRlay⟩ :=
      split_network_calculus_91b1ecb8.2.1 n L d e (fun _ => V)
    have hRnorm : R.ssnp ≤ P.ssnp := by
      rw [← hVnorm]
      unfold VectorReLUNet.ssnp
      apply Finset.prod_le_prod (fun k _ => layer_nonneg R k)
      intro k _
      exact (hRlay k).trans (Finset.sup'_le _ _ (fun _ _ => le_rfl))
    have hRw' : R.width ≤ (n + 1) * W := by
      apply hRw.trans
      calc
        _ ≤ ∑ _j : Fin (n + 1), W := Finset.sum_le_sum fun _ _ => hVw
        _ = _ := by simp
    have affineNet (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
        (A : Matrix (Fin q) (Fin p) ℝ) (B : Fin q → ℝ) (K : ℝ) (hK : 0 ≤ K)
        (hA : ∀ x : Fin p → ℝ,
          (∑ i, (∑ j, A i j * x j) ^ 2) ≤ K ^ 2 * ∑ j, (x j) ^ 2) :
        ∃ N : VectorReLUNet p q 0,
          (∀ x i, N.eval x i = (∑ j, A i j * x j) + B i) ∧
          N.width ≤ max p q ∧ N.ssnp ≤ K := by
      let widths (k : ℕ) := if k = 0 then p else q
      let N : VectorReLUNet p q 0 :=
        { p := widths
          inputWidth := rfl
          outputWidth := rfl
          positiveWidth := fun k => by
            change 0 < if k.val = 0 then p else q
            split <;> assumption
          weight := fun k i j => A (Fin.cast (by
            change (if k.val + 1 = 0 then p else q) = q
            simp) i) (Fin.cast (by
            have h : k = 0 := Fin.eq_zero k
            subst k
            rfl) j)
          bias := fun k i => B (Fin.cast (by
            change (if k.val + 1 = 0 then p else q) = q
            simp) i) }
      refine ⟨N, ?_, ?_, ?_⟩
      · intro x i
        rfl
      · apply Finset.sup_le
        intro k _
        change (if k.val = 0 then p else q) ≤ max p q
        split
        · exact le_max_left _ _
        · exact le_max_right _ _
      · unfold VectorReLUNet.ssnp
        rw [Fin.prod_univ_one]
        unfold VectorReLUNet.layerSSNP
        apply csSup_le
        · exact ⟨_, Finset.univ, Finset.univ, by simp [VectorReLUNet.admissible], rfl, rfl⟩
        rintro r ⟨I, J, hI, hJ, rfl⟩
        have hi : I = Finset.univ := by simpa [VectorReLUNet.admissible] using hI
        have hj : J = Finset.univ := hJ
        subst I
        subst J
        unfold VectorReLUNet.submatrixNorm
        split
        · exact hK
        · let EI : {i : Fin q // i ∈ (Finset.univ : Finset (Fin q))} ≃ Fin q :=
            Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
          let EJ : {j : Fin p // j ∈ (Finset.univ : Finset (Fin p))} ≃ Fin p :=
            Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
          let M : Matrix _ _ ℝ := A.submatrix EI EJ
          let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
          change ‖F‖ ≤ K
          apply ContinuousLinearMap.opNorm_le_bound _ hK
          intro z
          let x (j : Fin p) : ℝ := z.ofLp (EJ.symm j)
          have hz (j : _) : z.ofLp j = x (EJ j) := by simp [x]
          have hF (i : _) : (F z).ofLp i = ∑ j, A (EI i) j * x j := by
            change (Matrix.toEuclideanLin M z).ofLp i = _
            rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
            change (∑ j, A (EI i) (EJ j) * z.ofLp j) = _
            simp only [hz]
            exact EJ.sum_comp (fun j => A (EI i) j * x j)
          apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [hF, hz, Real.norm_eq_abs, sq_abs]
          rw [EI.sum_comp (fun i => (∑ j, A i j * x j) ^ 2), EJ.sum_comp (fun j => (x j) ^ 2)]
          exact hA x
    let D := ∑ j, d j
    let E := ∑ j, e j
    have hD : D = (n + 1) * b := by simp [D, d]
    have hE : E = n + 1 := by simp [E, e]
    have hDpos : 0 < D := hD.symm ▸ Nat.mul_pos hT hb
    have hEpos : 0 < E := hE.symm ▸ hT
    let Ein : ((t : Fin (n + 1)) × Fin (d t)) ≃ Fin D := finSigmaFinEquiv
    let Eout : Fin (n + 1) ≃ Fin E :=
      (show Fin (n + 1) ≃ ((t : Fin (n + 1)) × Fin (e t)) from
        { toFun := fun t => ⟨t, 0⟩
          invFun := fun z => z.1
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨t, i⟩
            have hi : i = 0 := Fin.eq_zero i
            rw [hi] }).trans (finSigmaFinEquiv (n := e))
    have hEout (t : Fin (n + 1)) : Eout t = finSigmaFinEquiv (n := e) ⟨t, 0⟩ := rfl
    let ts (i : Fin D) : Fin (n + 1) := (Ein.symm i).1
    let js (i : Fin D) : Fin b := (Ein.symm i).2
    let src (i : Fin D) : Fin m := s (ts i, js i)
    let A : Matrix (Fin D) (Fin m) ℝ := fun i j => if j = src i then g (ts i) (js i) else 0
    let B (i : Fin D) : ℝ := beta (ts i) (js i)
    let U : Matrix (Fin 1) (Fin E) ℝ := fun _ j => u (Eout.symm j)
    let K : ℝ := Real.sqrt (D : ℝ) * C
    let H : ℝ := Real.sqrt (E : ℝ) * a
    have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hC
    have hH : 0 ≤ H := mul_nonneg (Real.sqrt_nonneg _) ha
    have hAapply (x : Fin m → ℝ) (i : Fin D) :
        (∑ j, A i j * x j) = g (ts i) (js i) * x (src i) := by
      simp only [A, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hKsq : K ^ 2 = (D : ℝ) * C ^ 2 := by
      dsimp [K]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    have hHsq : H ^ 2 = (E : ℝ) * a ^ 2 := by
      dsimp [H]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg E)]
    obtain ⟨Prep, hPrep, hPrepw, hPrepn⟩ := affineNet m D hm hDpos A B K hK (by
      intro x
      rw [hKsq]
      calc
        _ ≤ ∑ _i : Fin D, C ^ 2 * ∑ j, (x j) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [hAapply, mul_pow]
          have hgi : g (ts i) (js i) ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs (g (ts i) (js i))]
            exact (sq_le_sq₀ (abs_nonneg _) hC).mpr (hg _ _)
          have hxi : (x (src i)) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
            Finset.single_le_sum (f := fun j => (x j) ^ 2)
              (fun j _ => by positivity) (Finset.mem_univ (src i))
          exact (mul_le_mul_of_nonneg_right hgi (by positivity)).trans
            (mul_le_mul_of_nonneg_left hxi (by positivity))
        _ = _ := by simp [nsmul_eq_mul, mul_assoc])
    have hPrepBlock (x : Fin m → ℝ) (t : Fin (n + 1)) (j : Fin b) :
        Prep.eval x (Ein ⟨t, j⟩) = g t j * x (s (t, j)) + beta t j := by
      rw [hPrep, hAapply]
      unfold src B ts js
      rw [Ein.symm_apply_apply]
    obtain ⟨Read, hRead, hReadw, hReadn⟩ := affineNet E 1 hEpos (by omega) U (fun _ => 0) H hH (by
      intro x
      rw [Fin.sum_univ_one, hHsq]
      apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U 0) x).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _j : Fin E, a ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          change u (Eout.symm j) ^ 2 ≤ a ^ 2
          rw [← sq_abs (u (Eout.symm j))]
          exact (sq_le_sq₀ (abs_nonneg _) ha).mpr (hu _)
        _ = _ := by simp [nsmul_eq_mul])
    have hReadSum (y : Fin E → ℝ) : Read.eval y 0 = ∑ t, u t * y (Eout t) := by
      rw [hRead, add_zero]
      rw [← Eout.sum_comp (fun j => U 0 j * y j)]
      simp [U]
    obtain ⟨S, hSev, hSw, hSn⟩ : ∃ S : VectorReLUNet m E L,
        S.eval = R.eval ∘ Prep.eval ∧ S.width ≤ max Prep.width R.width ∧
        S.ssnp ≤ R.ssnp * Prep.ssnp := by
      have transport (l₁ l₂ : ℕ) (hl : l₁ = l₂) (N : VectorReLUNet m E l₁) :
          ∃ N' : VectorReLUNet m E l₂,
            N'.eval = N.eval ∧ N'.width = N.width ∧ N'.ssnp = N.ssnp := by
        subst l₂
        exact ⟨N, rfl, rfl, rfl⟩
      obtain ⟨N, hNev, hNw, hNn⟩ := split_network_calculus_91b1ecb8.1 m D E 0 L Prep R
      obtain ⟨N', hev, hw, hn⟩ := transport (0 + L) L (Nat.zero_add L) N
      exact ⟨N', hev.trans hNev, hw ▸ hNw, hn ▸ hNn⟩
    obtain ⟨Q, hQev, hQw, hQn⟩ := split_network_calculus_91b1ecb8.1 m E 1 L 0 S Read
    refine ⟨Q, ?_, ?_, ?_⟩
    · have hDle : D ≤ (n + 1) * W := hD ▸ Nat.mul_le_mul_left (n + 1) hbW
      have hEle : E ≤ (n + 1) * W := by
        rw [hE]
        exact Nat.le_mul_of_pos_right (n + 1) (show 0 < W by omega)
      apply hQw.trans
      apply max_le
      · exact hSw.trans (max_le
          (hPrepw.trans (max_le (le_max_left _ _) (hDle.trans (le_max_right _ _))))
          (hRw'.trans (le_max_right _ _)))
      · exact hReadw.trans (max_le (hEle.trans (le_max_right _ _))
          ((show 1 ≤ E by omega).trans (hEle.trans (le_max_right _ _))))
    · have hPnonneg : 0 ≤ P.ssnp := hVnorm ▸ ssnp_nonneg V
      calc
        _ ≤ Read.ssnp * S.ssnp := hQn
        _ ≤ H * (P.ssnp * K) := by
          apply (mul_le_mul_of_nonneg_right hReadn (ssnp_nonneg S)).trans
          apply mul_le_mul_of_nonneg_left _ hH
          exact hSn.trans ((mul_le_mul_of_nonneg_right hRnorm (ssnp_nonneg Prep)).trans
            (mul_le_mul_of_nonneg_left hPrepn hPnonneg))
        _ = _ := by
          have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hsq := Real.mul_self_sqrt hn
          dsimp [H, K]
          rw [hD, hE, Nat.cast_mul, Real.sqrt_mul hn]
          calc
            _ = (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
                Real.sqrt (b : ℝ) * C * a * P.ssnp := by ring
            _ = _ := by rw [hsq]
    · intro w
      rw [hQev]
      change Read.eval (S.eval w) 0 = _
      rw [hReadSum, hSev]
      apply Finset.sum_congr rfl
      intro t _
      change u t * R.eval (Prep.eval w) (Eout t) = _
      rw [hEout, hRev, hVev]
      congr 2
      funext j
      exact hPrepBlock w t j
  /- @proof-region region.target-node.session.3c2fe46942bb7f1f end -/

end

end Statlib.Imported
