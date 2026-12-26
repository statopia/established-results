import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base

import Statlib.HighDim.SpectralPerturbation.Weyl

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem statopia_math_node_3453663821_a75825c1 : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    ∀ q : Fin n,
      |descendingEigenvalues hA q - descendingEigenvalues hB q| ≤
        ‖A - B‖ := by
  /- @proof-region region.external.86777e19303e5675e0a64cf5398de3c1 begin -/
  intro n A B hA hB q
  let R : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
    fun M =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
          (M.map Complex.im) (M.map Complex.re))
  have hRherm : ∀ (M : Matrix (Fin n) (Fin n) ℂ), M.IsHermitian → (R M).IsHermitian := by
    intro M hM
    apply Matrix.IsHermitian.ext
    intro i j
    rcases hi : finSumFinEquiv.symm i with a | a <;>
    rcases hj : finSumFinEquiv.symm j with b | b
    all_goals
      have hre := congrArg Complex.re (hM.apply a b)
      have him := congrArg Complex.im (hM.apply a b)
      simp at hre him
      have him' : (M b a).im = -(M a b).im := by linarith
      simp [R, Matrix.fromBlocks, Matrix.map_apply, hi, hj, hre, him, him']
  let toC : EuclideanSpace ℝ (Fin (n + n)) → EuclideanSpace ℂ (Fin n) :=
    fun v => WithLp.toLp 2 (fun j : Fin n =>
      ((v.ofLp (finSumFinEquiv (Sum.inl j)) : ℝ) : ℂ) +
        Complex.I * ((v.ofLp (finSumFinEquiv (Sum.inr j)) : ℝ) : ℂ))
  let toR : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℝ (Fin (n + n)) :=
    fun z => WithLp.toLp 2 (fun k : Fin (n + n) =>
      match finSumFinEquiv.symm k with
      | Sum.inl j => (z.ofLp j).re
      | Sum.inr j => (z.ofLp j).im)
  have toC_norm : ∀ v : EuclideanSpace ℝ (Fin (n + n)), ‖toC v‖ = ‖v‖ := by
    intro v
    have hcoord : ∀ j : Fin n, ‖(toC v).ofLp j‖ ^ 2 =
        (v.ofLp (finSumFinEquiv (Sum.inl j))) ^ 2 +
          (v.ofLp (finSumFinEquiv (Sum.inr j))) ^ 2 := by
      intro j
      simp [toC, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsplit : ∑ k : Fin (n + n), ‖v.ofLp k‖ ^ 2 =
        (∑ j : Fin n, (v.ofLp (finSumFinEquiv (Sum.inl j))) ^ 2) +
          (∑ j : Fin n, (v.ofLp (finSumFinEquiv (Sum.inr j))) ^ 2) := by
      rw [← Equiv.sum_comp finSumFinEquiv (fun k : Fin (n + n) => ‖v.ofLp k‖ ^ 2)]
      rw [Fintype.sum_sum_type]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq : ‖toC v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (toC v), EuclideanSpace.norm_sq_eq v]
      simp_rw [hcoord]
      rw [Finset.sum_add_distrib, hsplit]
    nlinarith [norm_nonneg (toC v), norm_nonneg v]
  have toC_toR : ∀ z : EuclideanSpace ℂ (Fin n), toC (toR z) = z := by
    intro z
    ext j
    simp only [toC, toR, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    apply Complex.ext <;> simp
  have toR_norm : ∀ z : EuclideanSpace ℂ (Fin n), ‖toR z‖ = ‖z‖ := by
    intro z
    have h := toC_norm (toR z)
    rw [toC_toR z] at h
    exact h.symm
  have hact : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℝ (Fin (n + n))),
      toC ((Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)) v) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M) (toC v) := by
    intro M v
    let u : Fin n → ℝ := fun j => v.ofLp (finSumFinEquiv (Sum.inl j))
    let w : Fin n → ℝ := fun j => v.ofLp (finSumFinEquiv (Sum.inr j))
    let X : Matrix (Fin n) (Fin n) ℝ := M.map Complex.re
    let Y : Matrix (Fin n) (Fin n) ℝ := M.map Complex.im
    have hblock : (Matrix.fromBlocks X (-Y) Y X).mulVec (Sum.elim u w) =
        Sum.elim (X.mulVec u - Y.mulVec w) (Y.mulVec u + X.mulVec w) := by
      rw [Matrix.fromBlocks_mulVec]
      funext s
      cases s with
      | inl _ => simp [Function.comp_def, Matrix.neg_mulVec, sub_eq_add_neg]
      | inr _ => simp [Function.comp_def, Matrix.neg_mulVec, sub_eq_add_neg]
    have hre : ∀ z : Fin n → ℂ,
        (fun j => (M.mulVec z j).re) =
          X.mulVec (fun j => (z j).re) - Y.mulVec (fun j => (z j).im) := by
      intro z
      ext i
      simp [Matrix.mulVec, dotProduct, X, Y, Matrix.map_apply, Complex.mul_re,
        Finset.sum_sub_distrib]
    have him : ∀ z : Fin n → ℂ,
        (fun j => (M.mulVec z j).im) =
          Y.mulVec (fun j => (z j).re) + X.mulVec (fun j => (z j).im) := by
      intro z
      ext i
      simp [Matrix.mulVec, dotProduct, X, Y, Matrix.map_apply, Complex.mul_im,
        Finset.sum_add_distrib]
      rw [add_comm]
    have hpull : ∀ s : Fin n ⊕ Fin n,
        (R M).mulVec v.ofLp (finSumFinEquiv s) =
          (Matrix.fromBlocks X (-Y) Y X).mulVec (v.ofLp ∘ finSumFinEquiv) s := by
      intro s
      change (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
            (M.map Complex.im) (M.map Complex.re))).mulVec v.ofLp
          (finSumFinEquiv s) = _
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
      dsimp [X, Y]
      rw [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv
        (fun k => Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
          (M.map Complex.im) (M.map Complex.re) s (finSumFinEquiv.symm k) * v.ofLp k)]
      simp
    ext j
    have hvsum : (v.ofLp ∘ finSumFinEquiv) = Sum.elim u w := by
      funext s; cases s <;> rfl
    apply Complex.ext
    · simp only [toC, Matrix.ofLp_toEuclideanCLM]
      rw [hpull (Sum.inl j)]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hvsum, hblock]
      simp only [Sum.elim_inl, zero_mul, add_zero]
      change (X.mulVec u - Y.mulVec w) j =
        (M.mulVec (fun l => (u l : ℂ) + Complex.I * (w l : ℂ)) j).re
      have hr := congrFun (hre (fun l => (u l : ℂ) + Complex.I * (w l : ℂ))) j
      have hu : (fun l => ((u l : ℂ) + Complex.I * (w l : ℂ)).re) = u := by
        ext l; simp
      have hw : (fun l => ((u l : ℂ) + Complex.I * (w l : ℂ)).im) = w := by
        ext l; simp
      rw [hu, hw] at hr
      rw [hr]
    · simp only [toC, Matrix.ofLp_toEuclideanCLM]
      rw [hpull (Sum.inr j)]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add]
      rw [hvsum, hblock]
      simp only [Sum.elim_inr, one_mul]
      change (Y.mulVec u + X.mulVec w) j =
        (M.mulVec (fun l => (u l : ℂ) + Complex.I * (w l : ℂ)) j).im
      have hi := congrFun (him (fun l => (u l : ℂ) + Complex.I * (w l : ℂ))) j
      have hu : (fun l => ((u l : ℂ) + Complex.I * (w l : ℂ)).re) = u := by
        ext l; simp
      have hw : (fun l => ((u l : ℂ) + Complex.I * (w l : ℂ)).im) = w := by
        ext l; simp
      rw [hu, hw] at hi
      rw [hi]
  have test_priv : ∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ),
      (Matrix.fromBlocks A (-B) B A).charpoly =
        (A + Complex.I • B).charpoly * (A - Complex.I • B).charpoly := by
    run_tac
      let env ← Lean.getEnv
      let some (nm, _) := env.constants.toList.find? (fun (nm, _) =>
        nm.toString.contains "charpoly_complex_realification_blocks") | throwError "missing"
      let g ← Lean.Elab.Tactic.getMainGoal
      g.assign (Lean.mkConst nm [])
  have hnorm : ∀ (M : Matrix (Fin n) (Fin n) ℂ), ‖R M‖ = ‖M‖ := by
    intro M
    rw [← Matrix.l2_opNorm_toEuclideanCLM (R M),
      ← Matrix.l2_opNorm_toEuclideanCLM M]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
      intro v
      calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)) v‖
          = ‖toC ((Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)) v)‖ :=
              (toC_norm _).symm
        _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) (toC v)‖ := by rw [hact M v]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖toC v‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖v‖ := by rw [toC_norm v]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
      intro z
      calc ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) z‖
          = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) (toC (toR z))‖ := by rw [toC_toR z]
        _ = ‖toC ((Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)) (toR z))‖ := by
              rw [← hact M (toR z)]
        _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)) (toR z)‖ := toC_norm _
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)‖ * ‖toR z‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R M)‖ * ‖z‖ := by rw [toR_norm z]
  have priv_weyl : ∀ (N : ℕ) (A E : Matrix (Fin N) (Fin N) ℝ)
      (hA : A.IsHermitian) (hAE : (A + E).IsHermitian)
      (i : Fin (Fintype.card (Fin N))),
      |hAE.eigenvalues₀ i - hA.eigenvalues₀ i| ≤ ‖E‖ := by
    run_tac
      let env ← Lean.getEnv
      let some (nm, _) := env.constants.toList.find? (fun (nm, _) =>
        nm.toString.contains "real_eigenvalues_weyl_bound") | throwError "missing"
      let g ← Lean.Elab.Tactic.getMainGoal
      g.assign (Lean.mkConst nm [])
  have priv_eig : ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian),
      have R : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := fun i j : Fin (2 * N) =>
        let p : Fin 2 × Fin N := finProdFinEquiv.symm i
        let q : Fin 2 × Fin N := finProdFinEquiv.symm j
        if p.1 = 0 then
          if q.1 = 0 then (M p.2 q.2).re else -(M p.2 q.2).im
        else
          if q.1 = 0 then (M p.2 q.2).im else (M p.2 q.2).re
      ∀ (hR : R.IsHermitian) (i : Fin N),
        hR.eigenvalues₀ ⟨2 * i.val, by
          rw [Fintype.card_fin]; have hi := i.isLt; omega⟩ =
        hM.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ := by
    run_tac
      let env ← Lean.getEnv
      let some (nm, _) := env.constants.toList.find? (fun (nm, _) =>
        nm.toString.endsWith "realification_eigenvalues_double") | throwError "missing"
      let g ← Lean.Elab.Tactic.getMainGoal
      g.assign (Lean.mkConst nm [])
  have heig : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (r : Fin n),
      (hRherm M hM).eigenvalues₀
          (Fin.cast (Fintype.card_fin (n + n)).symm
            ⟨2 * r.val, by have hr := r.isLt; omega⟩) =
        hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm r) := by
    intro M hM r
    let RP : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j =>
      let p : Fin 2 × Fin n := finProdFinEquiv.symm i
      let q : Fin 2 × Fin n := finProdFinEquiv.symm j
      if p.1 = 0 then
        if q.1 = 0 then (M p.2 q.2).re else -(M p.2 q.2).im
      else
        if q.1 = 0 then (M p.2 q.2).im else (M p.2 q.2).re
    let e : Fin (2 * n) ≃ Fin (n + n) := finCongr (by omega)
    have hn : n ≠ 0 := by have hr := r.isLt; omega
    have hnat : ∀ b : Fin n, b.addNat n = Fin.natAdd n b := by
      intro b
      apply Fin.ext
      simp [Fin.val_addNat, Fin.val_natAdd, Nat.add_comm]
    have hEq : Matrix.reindex e e RP = R M := by
      ext i j
      rcases hi : finSumFinEquiv.symm i with a | a <;>
      rcases hj : finSumFinEquiv.symm j with b | b
      · have hieq : i = finSumFinEquiv (Sum.inl a) := by
          rw [← hi, Equiv.apply_symm_apply]
        have hj' : j = finSumFinEquiv (Sum.inl b) := by
          rw [← hj, Equiv.apply_symm_apply]
        simp [R, RP, e, Matrix.reindex_apply, finCongr, finSumFinEquiv, finProdFinEquiv,
          Fin.divNat, Fin.modNat, hieq, hj', hn, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
          Fin.addCases_left, Fin.addCases_right]
      · have hieq : i = finSumFinEquiv (Sum.inl a) := by
          rw [← hi, Equiv.apply_symm_apply]
        have hj' : j = finSumFinEquiv (Sum.inr b) := by
          rw [← hj, Equiv.apply_symm_apply]
        simp [R, RP, e, Matrix.reindex_apply, finCongr, finSumFinEquiv, finProdFinEquiv,
          Fin.divNat, Fin.modNat, hieq, hj', hn, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
          Fin.addCases_left]
        rw [hnat b]
        simp only [Fin.addCases_right]
        simp
      · have hieq : i = finSumFinEquiv (Sum.inr a) := by
          rw [← hi, Equiv.apply_symm_apply]
        have hj' : j = finSumFinEquiv (Sum.inl b) := by
          rw [← hj, Equiv.apply_symm_apply]
        simp [R, RP, e, Matrix.reindex_apply, finCongr, finSumFinEquiv, finProdFinEquiv,
          Fin.divNat, Fin.modNat, hieq, hj', hn, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
          Fin.addCases_left]
        rw [hnat a]
        simp only [Fin.addCases_right]
        simp
      · have hieq : i = finSumFinEquiv (Sum.inr a) := by
          rw [← hi, Equiv.apply_symm_apply]
        have hj' : j = finSumFinEquiv (Sum.inr b) := by
          rw [← hj, Equiv.apply_symm_apply]
        simp [R, RP, e, Matrix.reindex_apply, finCongr, finSumFinEquiv, finProdFinEquiv,
          Fin.divNat, Fin.modNat, hieq, hj', hn, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
          Fin.addCases_left]
        rw [hnat a, hnat b]
        simp only [Fin.addCases_right]
        simp
    have hRPM : (Matrix.reindex e e RP).IsHermitian := by
      rw [hEq]
      exact hRherm M hM
    have hRP : RP.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro x y
      have h := hRPM.apply (e x) (e y)
      simpa [Matrix.reindex_apply] using h
    have hpair := priv_eig n M hM hRP r
    have hchar : RP.charpoly = (R M).charpoly := by
      rw [← Matrix.charpoly_reindex e RP, hEq]
    have hlist : List.ofFn hRP.eigenvalues₀ =
        List.ofFn (hRherm M hM).eigenvalues₀ := by
      rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ hRP,
        ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ (hRherm M hM), hchar]
    have htransfer : ∀ x : Fin (Fintype.card (Fin (2 * n))),
        hRP.eigenvalues₀ x =
          (hRherm M hM).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + n)).symm
              ⟨x.val, by
                have hx := x.isLt
                simp only [Fintype.card_fin] at hx ⊢
                omega⟩) := by
      intro x
      let k := x.val
      have hk1 : k < (List.ofFn hRP.eigenvalues₀).length := by
        simpa [k] using x.isLt
      have hk2 : k < (List.ofFn (hRherm M hM).eigenvalues₀).length := by
        have hx := x.isLt
        simp [k, Fintype.card_fin] at hx ⊢
        omega
      let ff : List ℝ → ℝ := fun l =>
        if h : k < l.length then l.get ⟨k, h⟩ else 0
      have hff : ff (List.ofFn hRP.eigenvalues₀) =
          ff (List.ofFn (hRherm M hM).eigenvalues₀) := congrArg ff hlist
      have he1 : ff (List.ofFn hRP.eigenvalues₀) = hRP.eigenvalues₀ x := by
        simp only [ff, dif_pos hk1]
        rw [List.get_eq_getElem]
        have := List.getElem_ofFn (f := hRP.eigenvalues₀) (i := k) hk1
        simpa [k] using this
      have he2 : ff (List.ofFn (hRherm M hM).eigenvalues₀) =
          (hRherm M hM).eigenvalues₀
            (Fin.cast (Fintype.card_fin (n + n)).symm
              ⟨x.val, by
                have hx := x.isLt
                simp only [Fintype.card_fin] at hx ⊢
                omega⟩) := by
        simp only [ff, dif_pos hk2]
        rw [List.get_eq_getElem]
        have := List.getElem_ofFn (f := (hRherm M hM).eigenvalues₀) (i := k) hk2
        simpa [k] using this
      exact he1.symm.trans (hff.trans he2)
    let x0 : Fin (Fintype.card (Fin (2 * n))) :=
      ⟨2 * r.val, by rw [Fintype.card_fin]; have hr := r.isLt; omega⟩
    have ht := htransfer x0
    rw [ht] at hpair
    exact hpair
  let RA := R A
  let RB := R B
  have hRA : RA.IsHermitian := hRherm A hA
  have hRB : RB.IsHermitian := hRherm B hB
  let k : Fin (n + n) := ⟨2 * q.val, by have hq := q.isLt; omega⟩
  let i : Fin (Fintype.card (Fin (n + n))) :=
    Fin.cast (Fintype.card_fin (n + n)).symm k
  have hsum : RA + (RB - RA) = RB := by abel
  have hAE : (RA + (RB - RA)).IsHermitian := by rw [hsum]; exact hRB
  have hweyl := priv_weyl (n + n) RA (RB - RA) hRA hAE i
  have hsort : hAE.eigenvalues₀ i = hRB.eigenvalues₀ i := by simpa [hsum]
  rw [hsort] at hweyl
  have hdiff : RB - RA = R (B - A) := by
    ext i j
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [R, RA, RB, Matrix.sub_apply, Matrix.map_apply, Matrix.fromBlocks,
        Complex.sub_re, Complex.sub_im, hi, hj] <;> ring
  have hnormdiff : ‖RB - RA‖ = ‖B - A‖ := by
    rw [hdiff, hnorm]
  have hdupA : hRA.eigenvalues₀ i = descendingEigenvalues hA q := by
    simpa [RA, i, k] using heig A hA q
  have hdupB : hRB.eigenvalues₀ i = descendingEigenvalues hB q := by
    simpa [RB, i, k] using heig B hB q
  rw [hdupA, hdupB, hnormdiff] at hweyl
  simpa [abs_sub_comm, norm_sub_rev] using hweyl
  /- @proof-region region.external.86777e19303e5675e0a64cf5398de3c1 end -/

end Statlib.Imported

