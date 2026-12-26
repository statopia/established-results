import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1990783876_aa7d8e73_93352b6b
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_3624550427_9571f88a_3c73a858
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
theorem split_representation_operations_8de858a7 : (∀ (d m q n₁ n₂ : ℕ) (N₁ : VectorReLUNet d m n₁)
        (N₂ : VectorReLUNet m q n₂),
      ∃ P : VectorReLUNet d q (n₁ + n₂),
        P.eval = N₂.eval ∘ N₁.eval ∧
        P.width ≤ max N₁.width N₂.width ∧
        P.ssnp ≤ N₂.ssnp * N₁.ssnp) ∧
    (∀ (m n : ℕ) (hm : 0 < m) (d q : Fin m → ℕ)
        (N : (j : Fin m) → VectorReLUNet (d j) (q j) n),
      ∃ P : VectorReLUNet (∑ j : Fin m, d j) (∑ j : Fin m, q j) n,
        (∀ (x : Fin (∑ j : Fin m, d j) → ℝ) (j : Fin m) (i : Fin (q j)),
          P.eval x (finSigmaFinEquiv (n := q) ⟨j, i⟩) =
            (N j).eval (fun k : Fin (d j) => x (finSigmaFinEquiv (n := d) ⟨j, k⟩)) i) ∧
        P.width ≤ ∑ j : Fin m, (N j).width ∧
        (∀ k : Fin (n + 1),
          P.layerSSNP k ≤ Finset.univ.sup' ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩
            (fun j : Fin m => (N j).layerSSNP k))) ∧
    (∀ (d q n : ℕ) (N : VectorReLUNet d q n),
      0 < n → 0 < N.ssnp → ∀ (b : ℝ), 0 < b →
      ∃ P : VectorReLUNet d q n,
        (∀ k : Fin (n + 2), P.p k.val = N.p k.val) ∧
        P.eval = N.eval ∧
        (∀ k : Fin (n + 1),
          P.layerSSNP k = if k.val = 0 then b else if k.val = n then N.ssnp / b else 1)) ∧
    (∀ (d q n : ℕ) (N : VectorReLUNet d q n) (D : Set (Fin d → ℝ)),
      (∃ c : Fin q → ℝ, ∀ x ∈ D, ∀ i : Fin q, c i ≤ N.eval x i) →
      ∀ t : ℕ, ∃ P : VectorReLUNet d q (n + t),
        Set.EqOn P.eval N.eval D ∧ P.width ≤ N.width ∧ P.ssnp ≤ N.ssnp ∧
        (q = 1 → P.ssnp = N.ssnp)) := by
  /- @proof-region region.target-node.session.1cb9738e97792f3a begin -/
  classical
  have bounded : ∀ {d q n : ℕ} (N : VectorReLUNet d q n) (k : Fin (n + 1)),
      BddAbove { a : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1))))
        (J : Finset (Fin (N.p k.val))), N.admissible (k.val + 1) I ∧
        N.admissible k.val J ∧ a = N.submatrixNorm k I J } := by
    intro d q n N k
    let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
      fun IJ => N.submatrixNorm k IJ.1 IJ.2
    have h : (Set.range f).Finite := Set.finite_range f
    apply h.bddAbove.mono
    rintro a ⟨I, J, _, _, rfl⟩
    exact ⟨(I, J), rfl⟩
  have selections : ∀ {d q n : ℕ} (N : VectorReLUNet d q n) (k : ℕ) (hk : k ≤ n+1),
      ∃ I, N.admissible k I := by
    intro d q n N k hk
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
      by_cases h : k < n
      · let i : Fin (N.p (k+1)) := ⟨0, N.positiveWidth ⟨k+1, by omega⟩⟩
        refine ⟨{i}, ?_⟩
        simp only [VectorReLUNet.admissible, dif_pos h, Finset.mem_singleton]
        rintro a b rfl rfl hab
        exact (hab rfl).elim
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
  have submatrix_nonneg : ∀ {d q n : ℕ} (N : VectorReLUNet d q n) (k : Fin (n+1)) I J,
      0 ≤ N.submatrixNorm k I J := by
    intros
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have layer_nonneg : ∀ {d q n : ℕ} (N : VectorReLUNet d q n) (k : Fin (n+1)),
      0 ≤ N.layerSSNP k := by
    intro d q n N k
    obtain ⟨I, hI⟩ := selections N (k.val+1) (by omega)
    obtain ⟨J, hJ⟩ := selections N k.val (by omega)
    exact (submatrix_nonneg N k I J).trans (le_csSup (bounded N k) ⟨I, J, hI, hJ, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact vector_relu_compose_9571f88a
  · exact vector_relu_parallel_aa7d8e73
  · intro d q n N hn hN b hb
    have ha (k : Fin (n+1)) : 0 < N.layerSSNP k := by
      refine lt_of_le_of_ne (layer_nonneg N k) ?_
      intro he
      have hz : N.ssnp = 0 := Finset.prod_eq_zero (Finset.mem_univ k) he.symm
      exact hN.ne' hz
    let s (k : ℕ) : ℝ := if k = 0 ∨ n < k then 1 else
      b / ∏ j ∈ Finset.range k, (if hj : j < n+1 then N.layerSSNP ⟨j, hj⟩ else 1)
    have hs (k : ℕ) : 0 < s k := by
      unfold s
      split
      · norm_num
      · exact div_pos hb (Finset.prod_pos fun j _ => by split <;> first | apply ha | norm_num)
    let P : VectorReLUNet d q n :=
      { p := N.p
        inputWidth := N.inputWidth
        outputWidth := N.outputWidth
        positiveWidth := N.positiveWidth
        weight := fun k => (s (k.val+1) / s k.val) • N.weight k
        bias := fun k i => s (k.val+1) * N.bias k i }
    have aff (k : Fin (n+1)) (z : Fin (N.p k.val) → ℝ) (i : Fin (N.p (k.val+1))) :
        P.affine k (fun j => s k.val * z j) i = s (k.val+1) * N.affine k z i := by
      change (∑ j, ((s (k.val+1) / s k.val) * N.weight k i j) * (s k.val * z j)) +
        s (k.val+1) * N.bias k i = s (k.val+1) * ((∑ j, N.weight k i j * z j) + N.bias k i)
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      field_simp [(hs k.val).ne']
      <;> ring
    have heval : P.eval = N.eval := by
      funext x i
      have H (k : ℕ) (hk : k ≤ n) (u : Fin (N.p k)) :
          P.hiddenEval x k hk u = s k * N.hiddenEval x k hk u := by
        induction k with
        | zero => simp [VectorReLUNet.hiddenEval, P, s]
        | succ k ih =>
          simp only [VectorReLUNet.hiddenEval]
          rw [show P.hiddenEval x k (by omega) = (fun j => s k * N.hiddenEval x k (by omega) j) from
            funext (ih (by omega))]
          rw [aff]
          by_cases h : 0 ≤ N.affine ⟨k, by omega⟩ (N.hiddenEval x k (by omega)) u
          · rw [max_eq_left h, max_eq_left (mul_nonneg (hs _).le h)]
          · rw [max_eq_right (le_of_not_ge h), max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hs _).le (le_of_not_ge h)), mul_zero]
      unfold VectorReLUNet.eval
      rw [show P.hiddenEval x n le_rfl = (fun j => s n * N.hiddenEval x n le_rfl j) from funext (H n le_rfl)]
      rw [aff]
      simp [s, show n < n+1 by omega, P]
    have adm (l : ℕ) (I : Finset (Fin (N.p l))) : P.admissible l I ↔ N.admissible l I := by
      cases l with
      | zero => rfl
      | succ l =>
        by_cases h : l < n
        · simp only [VectorReLUNet.admissible, dif_pos h]
          let k : Fin (n+1) := ⟨l, by omega⟩
          have hp (i j : Fin (N.p (l+1))) :
              (P.weight k i, P.bias k i) = (-P.weight k j, -P.bias k j) ↔
              (N.weight k i, N.bias k i) = (-N.weight k j, -N.bias k j) := by
            have hp₁ : 0 < s (l+1) / s l := div_pos (hs _) (hs _)
            constructor
            · intro e
              have ew := congrArg Prod.fst e
              have eb := congrArg Prod.snd e
              refine Prod.ext (funext fun u => ?_) ?_
              · have eu := congrFun ew u
                change (s (l+1) / s l) * N.weight k i u = -((s (l+1) / s l) * N.weight k j u) at eu
                change N.weight k i u = -N.weight k j u
                apply mul_left_cancel₀ hp₁.ne'
                rw [mul_neg, eu]
              · change s (l+1) * N.bias k i = -(s (l+1) * N.bias k j) at eb
                apply mul_left_cancel₀ (hs (l+1)).ne'
                rw [mul_neg, eb]
            · intro e
              have ew := congrArg Prod.fst e
              have eb := congrArg Prod.snd e
              refine Prod.ext (funext fun u => ?_) ?_
              · have eu := congrFun ew u
                change N.weight k i u = -N.weight k j u at eu
                change (s (l+1) / s l) * N.weight k i u = -((s (l+1) / s l) * N.weight k j u)
                rw [eu, mul_neg]
              · change N.bias k i = -N.bias k j at eb
                change s (l+1) * N.bias k i = -(s (l+1) * N.bias k j)
                rw [eb, mul_neg]
          exact ⟨fun H i j hi hj hij e => H i j hi hj hij ((hp i j).mpr e),
            fun H i j hi hj hij e => H i j hi hj hij ((hp i j).mp e)⟩
        · simp only [VectorReLUNet.admissible, dif_neg h]
    have sub (k : Fin (n+1)) (I : Finset (Fin (N.p (k.val+1)))) (J : Finset (Fin (N.p k.val))) :
        P.submatrixNorm k I J = (s (k.val+1) / s k.val) * N.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      by_cases h : I = ∅ ∨ J = ∅
      · simp [h]
      · simp only [if_neg h]
        let c := s (k.val+1) / s k.val
        let A := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
        change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c • A))‖ = c * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
        rw [LinearEquiv.map_smul]
        have eq : LinearMap.toContinuousLinearMap (c • Matrix.toEuclideanLin A) =
            c • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := by
          ext x
          rfl
        rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hs _) (hs _))]
    have layer (k : Fin (n+1)) :
        P.layerSSNP k = (s (k.val+1) / s k.val) * N.layerSSNP k := by
      let c := s (k.val+1) / s k.val
      have hc : 0 < c := div_pos (hs _) (hs _)
      change P.layerSSNP k = c * N.layerSSNP k
      obtain ⟨I, hI⟩ := selections N (k.val+1) (by omega)
      obtain ⟨J, hJ⟩ := selections N k.val (by omega)
      apply le_antisymm
      · unfold VectorReLUNet.layerSSNP
        refine csSup_le ⟨_, I, J, (adm _ _).mpr hI, (adm _ _).mpr hJ, rfl⟩ ?_
        rintro r ⟨U, V, hU, hV, rfl⟩
        rw [sub]
        exact mul_le_mul_of_nonneg_left (le_csSup (bounded N k)
          ⟨U, V, (adm _ _).mp hU, (adm _ _).mp hV, rfl⟩) hc.le
      · have H : N.layerSSNP k ≤ P.layerSSNP k / c := by
          unfold VectorReLUNet.layerSSNP
          refine csSup_le ⟨_, I, J, hI, hJ, rfl⟩ ?_
          rintro r ⟨U, V, hU, hV, rfl⟩
          apply (le_div_iff₀ hc).mpr
          rw [mul_comm, ← sub k U V]
          exact le_csSup (bounded P k) ⟨U, V, (adm _ _).mpr hU, (adm _ _).mpr hV, rfl⟩
        simpa only [mul_comm c (N.layerSSNP k)] using (le_div_iff₀ hc).mp H
    refine ⟨P, fun _ => rfl, heval, ?_⟩
    intro k
    rw [layer]
    let f (j : ℕ) : ℝ := if hj : j < n+1 then N.layerSSNP ⟨j, hj⟩ else 1
    let A (r : ℕ) : ℝ := ∏ j ∈ Finset.range r, f j
    have hf (j : Fin (n+1)) : f j.val = N.layerSSNP j := by
      unfold f
      rw [dif_pos j.isLt]
    have hA (r : ℕ) : 0 < A r := Finset.prod_pos (fun j _ => by
      unfold f
      split <;> first | apply ha | norm_num)
    have step (r : ℕ) : A (r+1) = A r * f r := Finset.prod_range_succ f r
    have s0 : s 0 = 1 := by simp [s]
    have s1 : s 1 = b / f 0 := by
      change (if 1 = 0 ∨ n < 1 then 1 else b / A 1) = _
      rw [if_neg (by omega), step]
      simp [A]
    have sn (r : ℕ) (hr : 0 < r) (hr' : r ≤ n) : s r = b / A r := by
      change (if r = 0 ∨ n < r then 1 else b / A r) = _
      exact if_neg (by omega)
    have hout : s (n+1) = 1 := by
      change (if n+1 = 0 ∨ n < n+1 then 1 else b / A (n+1)) = _
      exact if_pos (Or.inr (by omega))
    have prod : N.ssnp = A (n+1) := by
      unfold VectorReLUNet.ssnp A
      rw [← Fin.prod_univ_eq_prod_range f]
      exact Finset.prod_congr rfl (fun j _ => (hf j).symm)
    by_cases h0 : k.val = 0
    · have e : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [if_pos h0, e, s0, s1]
      change b / f 0 / 1 * N.layerSSNP ⟨0, by omega⟩ = b
      have hf0 : f 0 = N.layerSSNP ⟨0, by omega⟩ := hf ⟨0, by omega⟩
      rw [← hf0, div_one]
      have hf0' : f 0 ≠ 0 := hf0 ▸ (ha ⟨0, by omega⟩).ne'
      field_simp
    · rw [if_neg h0]
      by_cases hkn : k.val = n
      · have e : k = ⟨n, by omega⟩ := Fin.ext hkn
        rw [if_pos hkn, e, prod]
        change s (n+1) / s n * N.layerSSNP ⟨n, by omega⟩ = A (n+1) / b
        have hfn : f n = N.layerSSNP ⟨n, by omega⟩ := hf ⟨n, by omega⟩
        rw [hout, sn n hn le_rfl, ← hfn, step]
        field_simp [(hA n).ne', hb.ne']
      · rw [if_neg hkn, sn (k.val+1) (by omega) (by omega), sn k.val (by omega) (by omega), step, ← hf k]
        have hfk : f k.val ≠ 0 := by rw [hf]; exact (ha k).ne'
        field_simp [(hA k.val).ne', hb.ne', hfk]
  · intro d q n N D hD t
    have one : ∀ (l : ℕ) (M : VectorReLUNet d q l),
        (∃ c : Fin q → ℝ, ∀ x ∈ D, ∀ i, c i ≤ M.eval x i) →
        ∃ P : VectorReLUNet d q (l+1),
          Set.EqOn P.eval M.eval D ∧ P.width ≤ M.width ∧ P.ssnp = M.ssnp := by
      intro l M H
      obtain ⟨c, hc⟩ := H
      let a : Fin (l+1) := ⟨l, by omega⟩
      let p (k : ℕ) := if k ≤ l+1 then M.p k else M.p (l+1)
      have e₁ (k : ℕ) (h : k ≤ l+1) : p k = M.p k := if_pos h
      have e₂ : p (l+2) = M.p (l+1) := if_neg (by omega)
      let shift (i : Fin (M.p (l+1))) : ℝ :=
        max (-c (Fin.cast M.outputWidth i)) (-M.bias a i) + 1
      have hshift (i : Fin (M.p (l+1))) : 0 < M.bias a i + shift i := by
        unfold shift
        linarith [le_max_right (-c (Fin.cast M.outputWidth i)) (-M.bias a i)]
      have hshift' (i : Fin (M.p (l+1))) : -c (Fin.cast M.outputWidth i) ≤ shift i := by
        unfold shift
        linarith [le_max_left (-c (Fin.cast M.outputWidth i)) (-M.bias a i)]
      let P : VectorReLUNet d q (l+1) :=
        { p := p
          inputWidth := (e₁ 0 (by omega)).trans M.inputWidth
          outputWidth := e₂.trans M.outputWidth
          positiveWidth := fun k => by
            by_cases h : k.val ≤ l+1
            · rw [e₁ _ h]; exact M.positiveWidth ⟨k.val, by omega⟩
            · have e : k.val = l+2 := by omega
              rw [e, e₂]; exact M.positiveWidth ⟨l+1, by omega⟩
          weight := fun k i j => if h : k.val ≤ l then
            M.weight ⟨k.val, by omega⟩ (Fin.cast (e₁ _ (by omega)) i) (Fin.cast (e₁ _ (by omega)) j)
            else if i.val = j.val then 1 else 0
          bias := fun k i => if h : k.val ≤ l then
            let u := Fin.cast (e₁ _ (by omega)) i
            M.bias ⟨k.val, by omega⟩ u + (if h' : k.val = l then
              shift (Fin.cast (congrArg M.p (by omega)) u) else 0)
            else -shift (Fin.cast (show p (k.val+1) = M.p (l+1) from by
              have e : k.val+1 = l+2 := by omega
              rw [e, e₂]) i) }
      have hwidth : P.width ≤ M.width := by
        apply Finset.sup_le
        intro k _
        change p k.val ≤ M.width
        by_cases h : k.val ≤ l+1
        · rw [e₁ _ h]
          exact Finset.le_sup (f := fun u : Fin (l+2) => M.p u.val) (Finset.mem_univ ⟨k.val, by omega⟩)
        · rw [show k.val = l+2 by omega, e₂]
          exact Finset.le_sup (f := fun u : Fin (l+2) => M.p u.val) (Finset.mem_univ ⟨l+1, by omega⟩)
      have hweight (k : Fin (l+2)) (hk : k.val ≤ l) i j :
          P.weight k i j = M.weight ⟨k.val, by omega⟩
            (Fin.cast (e₁ _ (by omega)) i) (Fin.cast (e₁ _ (by omega)) j) := by
        change dite (k.val ≤ l) _ _ = _
        rw [dif_pos hk]
      have hbias (k : Fin (l+2)) (hk : k.val < l) i :
          P.bias k i = M.bias ⟨k.val, by omega⟩ (Fin.cast (e₁ _ (by omega)) i) := by
        change dite (k.val ≤ l) _ _ = _
        rw [dif_pos (by omega : k.val ≤ l)]
        simp [show k.val ≠ l by omega]
      have hlast (i : Fin (p (l+1))) : P.bias ⟨l, by omega⟩ i =
          M.bias a (Fin.cast (e₁ _ le_rfl) i) + shift (Fin.cast (e₁ _ le_rfl) i) := by
        change dite (l ≤ l) _ _ = _
        rw [dif_pos le_rfl]
        simp [Fin.cast_eq_self, a]
      have summ (k : Fin (l+2)) (hk : k.val ≤ l) (i : Fin (p (k.val+1)))
          (z : Fin (p k.val) → ℝ) (v : Fin (M.p k.val) → ℝ)
          (hv : ∀ j, z j = v (Fin.cast (e₁ _ (by omega)) j)) :
          (∑ j, P.weight k i j * z j) = ∑ j, M.weight ⟨k.val, by omega⟩
            (Fin.cast (e₁ _ (by omega)) i) j * v j := by
        apply Finset.sum_equiv (Fin.castOrderIso (e₁ _ (by omega))).toEquiv
        · simp
        · intro j _
          rw [hweight k hk, hv]
          rfl
      refine ⟨P, ?_, hwidth, ?_⟩
      · intro x hx
        funext i
        have H (k : ℕ) (hk : k ≤ l) (j : Fin (p k)) :
            P.hiddenEval x k (by omega) j = M.hiddenEval x k hk (Fin.cast (e₁ _ (by omega)) j) := by
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine]
            let kl : Fin (l+2) := ⟨k, by omega⟩
            have hk' : kl.val < l := by change k < l; omega
            rw [summ kl hk'.le j _ _ (ih (by omega)), hbias kl hk']
        have endhid (j : Fin (p (l+1))) : P.hiddenEval x (l+1) le_rfl j =
            M.eval x (Fin.cast ((e₁ _ le_rfl).trans M.outputWidth) j) + shift (Fin.cast (e₁ _ le_rfl) j) := by
          simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine]
          rw [summ ⟨l, by omega⟩ le_rfl j _ _ (H l le_rfl), hlast]
          unfold VectorReLUNet.eval VectorReLUNet.affine
          have cast_cancel : Fin.cast M.outputWidth.symm (Fin.cast ((e₁ _ le_rfl).trans M.outputWidth) j) =
              Fin.cast (e₁ _ le_rfl) j := Fin.ext rfl
          rw [cast_cancel, ← add_assoc]
          apply max_eq_left
          have hh := hc x hx (Fin.cast ((e₁ _ le_rfl).trans M.outputWidth) j)
          have hhh := hshift' (Fin.cast (e₁ _ le_rfl) j)
          change -c (Fin.cast ((e₁ _ le_rfl).trans M.outputWidth) j) ≤ _ at hhh
          unfold VectorReLUNet.eval VectorReLUNet.affine at hh
          rw [cast_cancel] at hh
          linarith
        let u : Fin (p (l+2)) := Fin.cast (e₂.trans M.outputWidth).symm i
        let v : Fin (p (l+1)) := Fin.cast ((e₁ _ le_rfl).trans M.outputWidth).symm i
        have outs : P.affine ⟨l+1, by omega⟩ (P.hiddenEval x (l+1) le_rfl) u =
            P.hiddenEval x (l+1) le_rfl v - shift (Fin.cast (e₁ _ le_rfl) v) := by
          unfold VectorReLUNet.affine
          have bw (j : Fin (p (l+1))) : P.weight ⟨l+1, by omega⟩ u j = if v = j then 1 else 0 := by
            change dite (l+1 ≤ l) _ _ = _
            rw [dif_neg (by omega)]
            have h : u.val = j.val ↔ v = j := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
            simp only [h]
          have bb : P.bias ⟨l+1, by omega⟩ u = -shift (Fin.cast (e₁ _ le_rfl) v) := by
            change dite (l+1 ≤ l) _ _ = _
            rw [dif_neg (by omega)]
            rfl
          rw [bb, sub_eq_add_neg]
          congr 1
          calc
            _ = ∑ j : Fin (p (l+1)), if v = j then P.hiddenEval x (l+1) le_rfl j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              rw [bw j]
              split <;> simp
            _ = _ := by rw [Finset.sum_ite_eq]; simp
        change P.affine ⟨l+1, by omega⟩ (P.hiddenEval x (l+1) le_rfl) u = _
        rw [outs, endhid]
        have hi : Fin.cast ((e₁ _ le_rfl).trans M.outputWidth) v = i := Fin.ext rfl
        rw [hi]
        ring
      · let raw {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) (I : Finset (Fin r)) (J : Finset (Fin s)) : ℝ :=
          if I = ∅ ∨ J = ∅ then 0 else
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
              (A.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))‖
        let ce {u v : ℕ} (h : u = v) : Fin u ≃ Fin v := (Fin.castOrderIso h).toEquiv
        have ce_apply {u v : ℕ} (h : u = v) (i : Fin u) : ce h i = Fin.cast h i := rfl
        have map_refl (r : ℕ) (I : Finset (Fin r)) : I.map (ce rfl).toEmbedding = I := by
          ext i
          rw [Finset.mem_map_equiv]
          rfl
        have raw_transport {u v u' v' : ℕ} (eu : u = u') (ev : v = v')
            (A : Matrix (Fin u) (Fin v) ℝ) (B : Matrix (Fin u') (Fin v') ℝ)
            (he : ∀ i j, A i j = B (ce eu i) (ce ev j)) (I : Finset (Fin u)) (J : Finset (Fin v)) :
            raw A I J = raw B (I.map (ce eu).toEmbedding) (J.map (ce ev).toEmbedding) := by
          subst u'; subst v'
          rw [map_refl, map_refl]
          have eq : A = B := funext fun i => funext fun j => he i j
          rw [eq]
        have fullid (r : ℕ) (hr : 0 < r) : raw (1 : Matrix (Fin r) (Fin r) ℝ) Finset.univ Finset.univ = 1 := by
          haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
          have H : (Finset.univ : Finset (Fin r)) ≠ ∅ := Finset.univ_nonempty.ne_empty
          unfold raw
          rw [if_neg (not_or.mpr ⟨H,H⟩)]
          let X := {i : Fin r // i ∈ (Finset.univ : Finset (Fin r))}
          let i : X := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          letI : Nonempty X := ⟨i⟩
          have he : (1 : Matrix (Fin r) (Fin r) ℝ).submatrix (fun i : X => i.val) (fun j : X => j.val) = 1 := by
            funext a b
            simp only [Matrix.submatrix_apply, Matrix.one_apply]
            have h : a.val = b.val ↔ a = b := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
            simp only [h]
          rw [he]
          have hu : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix X X ℝ)) =
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ X) := by
            apply ContinuousLinearMap.ext
            intro x
            change Matrix.toEuclideanLin (1 : Matrix X X ℝ) x = x
            rw [Matrix.toEuclideanLin_apply, Matrix.one_mulVec]
          rw [hu, ContinuousLinearMap.norm_id]
        have map_full {u v : ℕ} (e : Fin u ≃ Fin v) (I : Finset (Fin u)) :
            I.map e.toEmbedding = Finset.univ ↔ I = Finset.univ := by
          constructor
          · intro H
            apply Finset.eq_univ_iff_forall.mpr
            intro i
            have h : e i ∈ I.map e.toEmbedding := by rw [H]; exact Finset.mem_univ _
            simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using h
          · rintro rfl
            exact Finset.map_univ_equiv e
        have allprom (I : Finset (Fin (p (l+1)))) : P.admissible (l+1) I := by
          simp only [VectorReLUNet.admissible, dif_pos (Nat.lt_succ_self l)]
          intro i j _ _ _ eq
          have es : P.bias ⟨l, by omega⟩ i = -P.bias ⟨l, by omega⟩ j := congrArg Prod.snd eq
          rw [hlast i, hlast j] at es
          linarith [hshift (Fin.cast (e₁ _ le_rfl) i), hshift (Fin.cast (e₁ _ le_rfl) j)]
        have admcopy (k : ℕ) (hk : k ≤ l) (I : Finset (Fin (p k))) :
            P.admissible k I ↔ M.admissible k (I.map (ce (e₁ _ (by omega))).toEmbedding) := by
          cases k with
          | zero => exact (map_full _ I).symm
          | succ k =>
            have hk' : k < l := by omega
            simp only [VectorReLUNet.admissible, dif_pos hk', dif_pos (show k < l+1 by omega)]
            let e := ce (e₁ (k+1) (by omega))
            let ec := ce (e₁ k (by omega))
            let kp : Fin (l+2) := ⟨k, by omega⟩
            let km : Fin (l+1) := ⟨k, by omega⟩
            have hk'' : kp.val < l := hk'
            have opp (i j : Fin (p (k+1))) :
                (P.weight kp i, P.bias kp i) = (-P.weight kp j, -P.bias kp j) ↔
                (M.weight km (e i), M.bias km (e i)) = (-M.weight km (e j), -M.bias km (e j)) := by
              constructor
              · intro H
                refine Prod.ext (funext fun v => ?_) ?_
                · obtain ⟨u, rfl⟩ := ec.surjective v
                  have h := congrFun (congrArg Prod.fst H) u
                  change P.weight kp i u = -P.weight kp j u at h
                  rw [hweight kp hk''.le, hweight kp hk''.le] at h
                  exact h
                · have h := congrArg Prod.snd H
                  change P.bias kp i = -P.bias kp j at h
                  rw [hbias kp hk'', hbias kp hk''] at h
                  exact h
              · intro H
                refine Prod.ext (funext fun v => ?_) ?_
                · change P.weight kp i v = -P.weight kp j v
                  rw [hweight kp hk''.le, hweight kp hk''.le]
                  exact congrFun (congrArg Prod.fst H) (ec v)
                · change P.bias kp i = -P.bias kp j
                  rw [hbias kp hk'', hbias kp hk'']
                  exact congrArg Prod.snd H
            have mem (i : Fin (p (k+1))) : e i ∈ I.map e.toEmbedding ↔ i ∈ I := by
              rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
            change (∀ i j, i ∈ I → j ∈ I → i ≠ j →
              (P.weight kp i, P.bias kp i) ≠ (-P.weight kp j, -P.bias kp j)) ↔
              (∀ i j, i ∈ I.map e.toEmbedding → j ∈ I.map e.toEmbedding → i ≠ j →
              (M.weight km i, M.bias km i) ≠ (-M.weight km j, -M.bias km j))
            constructor
            · intro H i j hi hj hij he
              obtain ⟨i, rfl⟩ := e.surjective i
              obtain ⟨j, rfl⟩ := e.surjective j
              exact H i j ((mem i).mp hi) ((mem j).mp hj) (fun h => hij (congrArg e h)) ((opp i j).mpr he)
            · intro H i j hi hj hij he
              exact H (e i) (e j) ((mem i).mpr hi) ((mem j).mpr hj) (fun h => hij (e.injective h)) ((opp i j).mp he)
        have mono {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
            {I I' : Finset (Fin r)} {J J' : Finset (Fin s)} (hI : I ⊆ I') (hJ : J ⊆ J') :
            raw A I J ≤ raw A I' J' := by
          unfold raw
          by_cases h : I = ∅ ∨ J = ∅
          · rw [if_pos h]
            split <;> positivity
          have h' : ¬ (I' = ∅ ∨ J' = ∅) := by
            rintro (hE | hE)
            · apply h ∘ Or.inl
              exact Finset.Subset.antisymm (hE ▸ hI) (by simp)
            · apply h ∘ Or.inr
              exact Finset.Subset.antisymm (hE ▸ hJ) (by simp)
          rw [if_neg h, if_neg h']
          let Ai := A.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
          let Aj := A.submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val)
          let Ti := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Ai)
          let Tj := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Aj)
          change ‖Ti‖ ≤ ‖Tj‖
          apply ContinuousLinearMap.opNorm_le_bound Ti (norm_nonneg Tj)
          intro x
          let z (j : Fin s) : ℝ := if hj : j ∈ J then x.ofLp ⟨j, hj⟩ else 0
          let y : EuclideanSpace ℝ {j // j ∈ J'} := WithLp.toLp 2 (fun j => z j.val)
          have restrict_sum (g : Fin s → ℝ → ℝ) (hg : ∀ j, g j 0 = 0) :
              (∑ j ∈ J', g j (z j)) = ∑ j ∈ J, g j (z j) := by
            have ef : J'.filter (fun j => j ∈ J) = J := by
              ext j
              simp only [Finset.mem_filter]
              exact ⟨And.right, fun hj => ⟨hJ hj, hj⟩⟩
            conv_rhs => rw [← ef, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ J <;> simp [z, hj, hg]
          have sqx : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            let g (j : Fin s) := ‖z j‖ ^ 2
            change (∑ j : {j // j ∈ J'}, g j.val) = ∑ j : {j // j ∈ J}, ‖x.ofLp j‖ ^ 2
            rw [← Finset.sum_subtype J' (fun _ => Iff.rfl) g, restrict_sum (fun _ w => ‖w‖ ^ 2) (by simp),
              Finset.sum_subtype J (fun _ => Iff.rfl) g]
            apply Finset.sum_congr rfl
            intro j _
            simp [g, z, j.property]
          have nx : ‖y‖ = ‖x‖ := by
            nlinarith [norm_nonneg y, norm_nonneg x]
          let F (i : Fin r) := ∑ j ∈ J, A i j * z j
          have outi (i : {i // i ∈ I}) : (Ti x).ofLp i = F i.val := by
            change ((Matrix.toEuclideanLin Ai) x).ofLp i = _
            rw [Matrix.toEuclideanLin_apply]
            change (∑ j : {j // j ∈ J}, A i.val j.val * x.ofLp j) = _
            unfold F
            rw [Finset.sum_subtype J (fun _ => Iff.rfl)]
            apply Finset.sum_congr rfl
            intro j _
            simp [z, j.property]
          have outj (i : {i // i ∈ I'}) : (Tj y).ofLp i = F i.val := by
            change ((Matrix.toEuclideanLin Aj) y).ofLp i = _
            rw [Matrix.toEuclideanLin_apply]
            change (∑ j : {j // j ∈ J'}, A i.val j.val * z j.val) = _
            rw [← Finset.sum_subtype J' (fun _ => Iff.rfl) (fun j => A i.val j * z j)]
            exact restrict_sum (fun j w => A i.val j * w) (by simp)
          have sqout : ‖Ti x‖ ^ 2 ≤ ‖Tj y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [outi, outj]
            let g (i : Fin r) := ‖F i‖ ^ 2
            change (∑ i : {i // i ∈ I}, g i.val) ≤ ∑ i : {i // i ∈ I'}, g i.val
            rw [← Finset.sum_subtype I (fun _ => Iff.rfl) g, ← Finset.sum_subtype I' (fun _ => Iff.rfl) g]
            exact Finset.sum_le_sum_of_subset_of_nonneg hI (by intro i _ _; positivity)
          have hnorm : ‖Ti x‖ ≤ ‖Tj y‖ := by
            nlinarith [norm_nonneg (Ti x), norm_nonneg (Tj y)]
          exact hnorm.trans (nx ▸ Tj.le_opNorm y)
        have map_onto {u v : ℕ} (e : Fin u ≃ Fin v) (S : Finset (Fin v)) :
            ∃ T : Finset (Fin u), T.map e.toEmbedding = S := by
          refine ⟨S.map e.symm.toEmbedding, ?_⟩
          ext i
          simp [Finset.mem_map_equiv]
        have layers (k : Fin (l+1)) : P.layerSSNP k.castSucc = M.layerSSNP k := by
          let kp := k.castSucc
          have hk : kp.val ≤ l := by change k.val ≤ l; omega
          let er := ce (e₁ (k.val+1) (by omega))
          let ec := ce (e₁ k.val (by omega))
          have sub (I : Finset (Fin (p (k.val+1)))) (J : Finset (Fin (p k.val))) :
              P.submatrixNorm kp I J = M.submatrixNorm k (I.map er.toEmbedding) (J.map ec.toEmbedding) := by
            exact raw_transport _ _ _ _ (hweight kp hk) I J
          have hpRows (I : Finset (Fin (M.p (k.val+1)))) (U : Finset (Fin (p (k.val+1))))
              (he : U.map er.toEmbedding = I) (hI : M.admissible (k.val+1) I) :
              P.admissible (k.val+1) U := by
            by_cases h : k.val < l
            · apply (admcopy (k.val+1) (by omega) U).mpr
              change M.admissible (k.val+1) (U.map er.toEmbedding)
              simpa only [he] using hI
            · have e : k.val = l := by omega
              have H : ∀ (U : Finset (Fin (p (k.val+1)))), P.admissible (k.val+1) U := by
                rw [e]
                exact allprom
              exact H U
          apply le_antisymm
          · change P.layerSSNP kp ≤ M.layerSSNP k
            unfold VectorReLUNet.layerSSNP
            obtain ⟨U, hU⟩ := selections P (k.val+1) (by omega)
            obtain ⟨V, hV⟩ := selections P k.val (by omega)
            refine csSup_le ⟨_, U, V, hU, hV, rfl⟩ ?_
            rintro z ⟨I, J, hI, hJ, rfl⟩
            rw [sub]
            have hJ' : M.admissible k.val (J.map ec.toEmbedding) := (admcopy _ hk J).mp hJ
            by_cases h : k.val < l
            · have hI' : M.admissible (k.val+1) (I.map er.toEmbedding) :=
                (admcopy (k.val+1) (by omega) I).mp hI
              exact le_csSup (bounded M k) ⟨_, _, hI', hJ', rfl⟩
            · have hfull : M.admissible (k.val+1) Finset.univ := by
                have e : k.val = l := by omega
                rw [e]
                simp [VectorReLUNet.admissible]
              have hh : M.submatrixNorm k (I.map er.toEmbedding) (J.map ec.toEmbedding) ≤
                  M.submatrixNorm k Finset.univ (J.map ec.toEmbedding) := by
                exact mono (M.weight k) (by simp) (fun _ hh => hh)
              exact hh.trans (le_csSup (bounded M k) ⟨_, _, hfull, hJ', rfl⟩)
          · change M.layerSSNP k ≤ P.layerSSNP kp
            unfold VectorReLUNet.layerSSNP
            obtain ⟨U, hU⟩ := selections M (k.val+1) (by omega)
            obtain ⟨V, hV⟩ := selections M k.val (by omega)
            refine csSup_le ⟨_, U, V, hU, hV, rfl⟩ ?_
            rintro z ⟨I, J, hI, hJ, rfl⟩
            obtain ⟨I', eI⟩ := map_onto er I
            obtain ⟨J', eJ⟩ := map_onto ec J
            have hJ' : P.admissible k.val J' := by
              apply (admcopy _ hk J').mpr
              change M.admissible k.val (J'.map ec.toEmbedding)
              simpa only [eJ] using hJ
            have eq := sub I' J'
            rw [eI, eJ] at eq
            rw [← eq]
            exact le_csSup (bounded P kp) ⟨_, _, hpRows I I' eI hI, hJ', rfl⟩
        have last : P.layerSSNP (Fin.last (l+1)) = 1 := by
          let kp := Fin.last (l+1)
          let eqp : p (l+2) = p (l+1) := e₂.trans (e₁ _ le_rfl).symm
          have sub (I : Finset (Fin (p (l+2)))) (J : Finset (Fin (p (l+1)))) :
              P.submatrixNorm kp I J = raw (1 : Matrix (Fin (p (l+1))) (Fin (p (l+1))) ℝ)
                (I.map (ce eqp).toEmbedding) (J.map (ce rfl).toEmbedding) := by
            apply raw_transport eqp rfl
            intro i j
            change dite (l+1 ≤ l) _ _ = _
            rw [dif_neg (by omega), Matrix.one_apply]
            have h : i.val = j.val ↔ ce eqp i = ce rfl j :=
              ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [h]
          have full : P.submatrixNorm kp Finset.univ Finset.univ = 1 := by
            rw [sub, Finset.map_univ_equiv, Finset.map_univ_equiv]
            exact fullid _ (P.positiveWidth ⟨l+1, by omega⟩)
          have hadm : P.admissible (l+2) Finset.univ := by simp [VectorReLUNet.admissible]
          apply le_antisymm
          · change P.layerSSNP kp ≤ 1
            unfold VectorReLUNet.layerSSNP
            refine csSup_le ⟨_, _, _, hadm, allprom Finset.univ, rfl⟩ ?_
            rintro z ⟨I, J, _, _, rfl⟩
            have hh : P.submatrixNorm kp I J ≤ P.submatrixNorm kp Finset.univ Finset.univ :=
              mono (P.weight kp) (by simp) (by simp)
            exact hh.trans_eq full
          · rw [← full]
            exact le_csSup (bounded P kp) ⟨_, _, hadm, allprom Finset.univ, rfl⟩
        unfold VectorReLUNet.ssnp
        rw [Fin.prod_univ_castSucc, last, mul_one]
        exact Finset.prod_congr rfl (fun k _ => layers k)
    induction t with
    | zero => exact ⟨N, fun _ _ => rfl, le_rfl, le_rfl, fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨M, hM, hW, hS, hS'⟩ := ih
      obtain ⟨c, hc⟩ := hD
      obtain ⟨P, hP, hWP, hSP⟩ := one (n+t) M ⟨c, fun x hx i => by
        rw [hM hx]; exact hc x hx i⟩
      exact ⟨P, fun x hx => (hP hx).trans (hM hx), hWP.trans hW, hSP.le.trans hS,
        fun h => hSP.trans (hS' h)⟩
  /- @proof-region region.target-node.session.1cb9738e97792f3a end -/

end

end Statlib.Imported
