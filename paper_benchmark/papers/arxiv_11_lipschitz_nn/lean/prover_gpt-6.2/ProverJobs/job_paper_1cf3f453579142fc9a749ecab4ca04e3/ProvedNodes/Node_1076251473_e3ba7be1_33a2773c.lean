import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1674334806_87acb957_280dd892
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_776615913_f128e79c_8d0775e9
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem split_stage_assembly_e3ba7be1 : ∀ (n : ℕ) (d q D t : Fin (n + 1) → ℕ)
    (N : (j : Fin (n + 1)) →
      if q j = 1 then ReLUNet (d j) (D j) else VectorReLUNet (d j) (q j) (D j))
    (ht : ∀ j : Fin (n + 1), 0 < t j)
    (hcompat : ∀ i : Fin n, t i.castSucc * q i.castSucc = t i.succ * d i.succ),
    let dim : Fin (n + 2) → ℕ := Fin.cases (t 0 * d 0) (fun j => t j * q j)
    let hInput : ∀ j : Fin (n + 1), dim j.castSucc = t j * d j :=
      Fin.cases rfl (fun i => hcompat i)
    let data : (j : Fin (n + 1)) →
        ((Fin (d j) → ℝ) → Fin (q j) → ℝ) × ((ℕ → ℕ) × ℝ) :=
      fun j => if h : q j = 1 then
        let S : ReLUNet (d j) (D j) := cast (if_pos h) (N j)
        (fun x _ => S.eval x, (S.p, S.ssnp))
      else
        let V : VectorReLUNet (d j) (q j) (D j) := cast (if_neg h) (N j)
        (V.eval, (V.p, V.ssnp))
    let step : (j : Fin (n + 1)) → (Fin (dim j.castSucc) → ℝ) →
        (Fin (dim j.succ) → ℝ) := fun j x i =>
      let out := finProdFinEquiv.symm (Fin.cast (show dim j.succ = t j * q j from rfl) i)
      (data j).1 (fun k => x (Fin.cast (hInput j).symm (finProdFinEquiv (out.1, k)))) out.2
    let run := Fin.dfoldl (n + 1) (fun i => Fin (dim i) → ℝ) step
    let L : ℕ := ∑ j : Fin (n + 1), D j
    let W : ℕ := Finset.univ.sup fun j : Fin (n + 1) =>
      t j * (Finset.univ.sup fun k : Fin (D j + 2) => (data j).2.1 k.val)
    let G : ℝ := ∏ j : Fin (n + 1), (data j).2.2
    if h : dim (Fin.last (n + 1)) = 1 then
      ∃ S : ReLUNet (dim 0) L,
        (∀ k : Fin (L + 2), S.p k.val ≤ W) ∧ S.ssnp ≤ G ∧
          ∀ x : Fin (dim 0) → ℝ, S.eval x = run x (Fin.cast h.symm (0 : Fin 1))
    else
      ∃ V : VectorReLUNet (dim 0) (dim (Fin.last (n + 1))) L,
        (∀ k : Fin (L + 2), V.p k.val ≤ W) ∧ V.ssnp ≤ G ∧ V.eval = run := by
  /- @proof-region region.target-node.session.6f669c8804447da4 begin -/
  intro n d q D t N ht hcompat dim hInput data step run L W G
  have assembled : ∃ V : VectorReLUNet (dim 0) (dim (Fin.last (n + 1))) L,
      (∀ k : Fin (L + 2), V.p k.val ≤ W) ∧ V.ssnp ≤ G ∧ V.eval = run := by
    have hv (j : Fin (n + 1)) : ∃ V : VectorReLUNet (d j) (q j) (D j),
        V.p = (data j).2.1 ∧ V.ssnp = (data j).2.2 ∧ V.eval = (data j).1 := by
      dsimp only [data]
      split
      · next h =>
          let S : ReLUNet (d j) (D j) := cast (if_pos h) (N j)
          let V : VectorReLUNet (d j) (q j) (D j) :=
            ⟨S.p, S.inputWidth, S.outputWidth.trans h.symm, S.positiveWidth, S.weight, S.bias⟩
          have hs (x : Fin (d j) → ℝ) (k : ℕ) (hk : k ≤ D j) :
              V.hiddenEval x k hk = S.hiddenEval x k hk := by
            induction k with
            | zero => rfl
            | succ k ih =>
                unfold VectorReLUNet.hiddenEval ReLUNet.hiddenEval
                rw [ih]
                rfl
          have ha (k : ℕ) (I : Finset (Fin (S.p k))) :
              V.admissible k I = S.admissible k I := by
            cases k <;> rfl
          refine ⟨V, rfl, ?_, ?_⟩
          · unfold VectorReLUNet.ssnp ReLUNet.ssnp
            apply Finset.prod_congr rfl
            intro k _
            unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
            simp only [ha]
            rfl
          · funext x a
            change V.eval x a = S.eval x
            unfold VectorReLUNet.eval ReLUNet.eval
            rw [hs]
            change S.affine _ _ _ = S.affine _ _ _
            congr 1
            apply Fin.ext
            have ha' : a.val < q j := a.isLt
            change a.val = 0
            omega
      · next h => exact ⟨cast (if_neg h) (N j), rfl, rfl, rfl⟩
    have transportInput {a a' b A : ℕ} (h : a' = a) (U : VectorReLUNet a b A) :
        ∃ V : VectorReLUNet a' b A, V.p = U.p ∧ V.ssnp = U.ssnp ∧
          ∀ x : Fin a' → ℝ, V.eval x = U.eval (fun i => x (Fin.cast h.symm i)) := by
      cases h
      exact ⟨U, rfl, rfl, fun _ => rfl⟩
    have stage (j : Fin (n + 1)) :
        ∃ V : VectorReLUNet (dim j.castSucc) (dim j.succ) (D j),
          (∀ k : Fin (D j + 2), V.p k.val ≤ W) ∧ V.ssnp ≤ (data j).2.2 ∧
          V.eval = step j := by
      obtain ⟨U, hp, hg, he⟩ := hv j
      obtain ⟨P, hPp, hPg, hPe⟩ :=
        vector_relu_parallel_copies_f128e79c (d j) (q j) (D j) (t j) (ht j) U
      obtain ⟨V, hvp, hvg, hve⟩ := transportInput (hInput j) P
      refine ⟨V, ?_, by rw [hvg, ← hg]; exact hPg, ?_⟩
      · intro k
        rw [hvp, hPp k, hp]
        have h₁ : (data j).2.1 k.val ≤
            Finset.univ.sup (fun a : Fin (D j + 2) => (data j).2.1 a.val) :=
          Finset.le_sup (f := fun a : Fin (D j + 2) => (data j).2.1 a.val) (Finset.mem_univ k)
        have h₂ : t j * (Finset.univ.sup fun a : Fin (D j + 2) => (data j).2.1 a.val) ≤ W :=
          Finset.le_sup (f := fun j : Fin (n + 1) =>
            t j * (Finset.univ.sup fun a : Fin (D j + 2) => (data j).2.1 a.val))
            (Finset.mem_univ j)
        exact (Nat.mul_le_mul_left _ h₁).trans h₂
      · funext x i
        rw [hve]
        change P.eval _ i = step j x i
        let b := finProdFinEquiv.symm (show Fin (t j * q j) from i)
        have hb : finProdFinEquiv (b.1, b.2) = (show Fin (t j * q j) from i) :=
          finProdFinEquiv.apply_symm_apply i
        have hh := hPe (fun k => x (Fin.cast (hInput j).symm k)) b.1 b.2
        rw [hb, he] at hh
        exact hh
    have nonneg {a b A : ℕ} (V : VectorReLUNet a b A) : 0 ≤ V.ssnp := by
      unfold VectorReLUNet.ssnp
      apply Finset.prod_nonneg
      intro k _
      unfold VectorReLUNet.layerSSNP
      apply Real.sSup_nonneg
      rintro r ⟨I, J, _, _, rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    have fold : ∀ (m : ℕ) (δ : Fin (m + 2) → ℕ)
        (dep : Fin (m + 1) → ℕ) (g : Fin (m + 1) → ℝ)
        (f : (j : Fin (m + 1)) → (Fin (δ j.castSucc) → ℝ) → (Fin (δ j.succ) → ℝ)),
        (∀ j : Fin (m + 1), ∃ V : VectorReLUNet (δ j.castSucc) (δ j.succ) (dep j),
          (∀ k : Fin (dep j + 2), V.p k.val ≤ W) ∧ V.ssnp ≤ g j ∧ V.eval = f j) →
        ∃ C : VectorReLUNet (δ 0) (δ (Fin.last (m + 1))) (∑ j, dep j),
          (∀ k : Fin ((∑ j, dep j) + 2), C.p k.val ≤ W) ∧
          C.ssnp ≤ ∏ j, g j ∧ C.eval = Fin.dfoldl (m + 1) (fun i => Fin (δ i) → ℝ) f := by
      intro m
      induction m with
      | zero =>
          intro δ dep g f H
          obtain ⟨V, hp, hg, he⟩ := H (Fin.last 0)
          simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
          refine ⟨V, hp, hg, ?_⟩
          funext x
          rw [Fin.dfoldl_succ_last, Fin.dfoldl_zero]
          exact congrFun he x
      | succ m ih =>
          intro δ dep g f H
          let j := Fin.last (m + 1)
          obtain ⟨U, hUp, hUg, hUe⟩ := ih (δ ∘ Fin.castSucc)
            (fun i => dep i.castSucc) (fun i => g i.castSucc)
            (fun i => f i.castSucc) (fun i => H i.castSucc)
          obtain ⟨V, hVp, hVg, hVe⟩ := H j
          obtain ⟨C, hCp, hCg, hCe⟩ := vector_relu_serial_merge_87acb957
            (δ 0) (δ j.castSucc) (δ j.succ) (∑ i : Fin (m + 1), dep i.castSucc)
            (dep j) W U V hUp hVp
          rw [Fin.sum_univ_castSucc dep, Fin.prod_univ_castSucc g]
          refine ⟨C, hCp, hCg.trans (mul_le_mul hUg hVg (nonneg V) ((nonneg U).trans hUg)), ?_⟩
          funext x
          rw [Fin.dfoldl_succ_last]
          change C.eval x = f j _
          rw [hCe]
          change V.eval (U.eval x) = _
          rw [hVe, hUe]
          rfl
    exact fold n dim D (fun j => (data j).2.2) step stage
  obtain ⟨V, hw, hg, he⟩ := assembled
  split
  · next h =>
      let S : ReLUNet (dim 0) L :=
        ⟨V.p, V.inputWidth, V.outputWidth.trans h, V.positiveWidth, V.weight, V.bias⟩
      have hs (x : Fin (dim 0) → ℝ) (k : ℕ) (hk : k ≤ L) :
          S.hiddenEval x k hk = V.hiddenEval x k hk := by
        induction k with
        | zero => rfl
        | succ k ih =>
            unfold ReLUNet.hiddenEval VectorReLUNet.hiddenEval
            rw [ih]
            rfl
      have ha (k : ℕ) (I : Finset (Fin (V.p k))) :
          S.admissible k I = V.admissible k I := by
        cases k <;> rfl
      have hnorm : S.ssnp = V.ssnp := by
        unfold ReLUNet.ssnp VectorReLUNet.ssnp
        apply Finset.prod_congr rfl
        intro k _
        unfold ReLUNet.layerSSNP VectorReLUNet.layerSSNP
        simp only [ha]
        rfl
      refine ⟨S, hw, hnorm ▸ hg, ?_⟩
      intro x
      rw [← he]
      unfold ReLUNet.eval VectorReLUNet.eval
      rw [hs]
      congr 1
  · exact ⟨V, hw, hg, he⟩
  /- @proof-region region.target-node.session.6f669c8804447da4 end -/

end Statlib.Imported
