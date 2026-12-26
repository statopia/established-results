import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_136795694_f476ba8f_c114790c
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
theorem scaled_serial_accumulation_ae628231 : ∀ (d W n : ℕ) (Gamma R C : ℝ)
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hdW : d ≤ W)
    (hGamma : 0 < Gamma) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (H : Fin n → ℕ) (phi : (j : Fin n) → ReLUNet d (H j))
    (a : Fin n → ℝ)
    (hDepth : ∀ j : Fin n, 1 ≤ H j)
    (hWidth : ∀ (j : Fin n) (k : Fin (H j + 2)), (phi j).p k.val ≤ W)
    (hSplit : ∀ j : Fin n, (phi j).ssnp ≤ Gamma)
    (ha : ∀ j : Fin n, 0 ≤ a j) (hSum : (∑ j : Fin n, a j) ≤ R)
    (hBound : ∀ (j : Fin n) (x : UnitCube d),
      |(phi j).eval (fun i => (x i : ℝ))| ≤ C),
    ∃ (L : ℕ) (N : ReLUNet d L),
      L ≤ (∑ j : Fin n, (H j + 1)) ∧
      (∀ k : Fin (L + 2), N.p k.val ≤ W + d + 1) ∧
      N.ssnp ≤ Real.exp (Gamma * R) ∧
      (∀ x : UnitCube d,
        N.eval (fun i => (x i : ℝ)) =
          ∑ j : Fin n, a j * (phi j).eval (fun i => (x i : ℝ))) ∧
      (n = 0 → L = 0 ∧ N.eval = (fun _ : Fin d → ℝ => 0)) := by
  /- @proof-region region.target-node.session.c67caecc15e104a8 begin -/
  intro d W n Gamma R C hd hW hdW hGamma hR hC H phi a hDepth hWidth hSplit ha hSum hBound
  let reg : (Fin d → ℝ) → ℝ → Fin (d + 1) → ℝ := fun x s => Fin.snoc x s
  let initial : ℝ := 1 + C * R
  have hupdate (j : Fin n) :
      ∃ Q : VectorReLUNet (d + 1) (d + 1) (H j + 1),
        Q.width ≤ W + d + 1 ∧ Q.ssnp ≤ 1 + a j * Gamma ∧
        ∀ (x : Fin d → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ s →
          0 ≤ s + a j * (phi j).eval x →
          Q.eval (reg x s) = reg x (s + a j * (phi j).eval x) := by
    exact single_scaled_register_update_f476ba8f d W (H j) hd hW hdW (hDepth j)
      Gamma (a j) hGamma (ha j) (phi j) (hWidth j) (hSplit j)
  have hcompose := split_network_calculus_91b1ecb8.1
  let term (x : UnitCube d) (j : Fin n) : ℝ := a j * (phi j).eval (fun i => (x i : ℝ))
  have hsum_le (s : Finset (Fin n)) : ∑ j ∈ s, a j ≤ R :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => ha j)).trans hSum
  have hpos (s : Finset (Fin n)) (x : UnitCube d) :
      0 ≤ initial + ∑ j ∈ s, term x j := by
    have hb : (∑ j ∈ s, a j) * (-C) ≤ ∑ j ∈ s, term x j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (abs_le.mp (hBound j x)).1 (ha j)
    have hc := mul_le_mul_of_nonneg_left (hsum_le s) hC
    dsimp [initial]
    nlinarith only [hb, hc]
  have hsn (m e L : ℕ) (P : VectorReLUNet m e L) : 0 ≤ P.ssnp := by
    unfold VectorReLUNet.ssnp
    apply Finset.prod_nonneg
    intro k _
    let S := {r : ℝ | ∃ I J, P.admissible (k.val + 1) I ∧ P.admissible k.val J ∧
      r = P.submatrixNorm k I J}
    change 0 ≤ sSup S
    have hb : BddAbove S := by
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun z : Finset (Fin (P.p (k.val + 1))) × Finset (Fin (P.p k.val)) =>
        P.submatrixNorm k z.1 z.2)).subset
      rintro r ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have he (t : ℕ) : ∃ I, P.admissible t I := by
      cases t with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ t =>
        by_cases ht : t < L
        · exact ⟨∅, by simp [VectorReLUNet.admissible, ht]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, ht]⟩
    obtain ⟨I, hI⟩ := he (k.val + 1)
    obtain ⟨J, hJ⟩ := he k.val
    refine le_trans ?_ (le_csSup hb (show P.submatrixNorm k I J ∈ S from ⟨I, J, hI, hJ, rfl⟩))
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have haff (m e : ℕ) (hm : 0 < m) (he : 0 < e)
      (hmw : m ≤ W + d + 1) (hew : e ≤ W + d + 1)
      (M : Matrix (Fin e) (Fin m) ℝ) (b : Fin e → ℝ)
      (f : (Fin m → ℝ) → Fin e → ℝ)
      (hf : ∀ z i, (∑ j : Fin m, M i j * z j) = f z i)
      (hn : ∀ z, (∑ i : Fin e, (f z i)^2) ≤ ∑ j : Fin m, (z j)^2) :
      ∃ A : VectorReLUNet m e 0, A.width ≤ W + d + 1 ∧ A.ssnp ≤ 1 ∧
        ∀ z i, A.eval z i = f z i + b i := by
    let p : ℕ → ℕ := fun t => if t = 0 then m else e
    let A : VectorReLUNet m e 0 := {
      p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun k => by
        change 0 < (if k.val = 0 then m else e)
        split <;> assumption
      weight := fun k => by
        have hk : k = 0 := by
          apply Fin.ext
          change k.val = 0
          have h := k.isLt
          omega
        subst k
        exact M
      bias := fun k => by
        have hk : k = 0 := by
          apply Fin.ext
          change k.val = 0
          have h := k.isLt
          omega
        subst k
        exact b }
    refine ⟨A, ?_, ?_, ?_⟩
    · unfold VectorReLUNet.width
      apply Finset.sup_le
      intro k _
      change (if k.val = 0 then m else e) ≤ W + d + 1
      split <;> assumption
    · unfold VectorReLUNet.ssnp
      rw [Fin.prod_univ_one]
      have hI : A.admissible 1 Finset.univ := by simp [VectorReLUNet.admissible]
      have hJ : A.admissible 0 Finset.univ := rfl
      unfold VectorReLUNet.layerSSNP
      refine csSup_le ?_ ?_
      · exact ⟨A.submatrixNorm 0 Finset.univ Finset.univ, Finset.univ, Finset.univ, hI, hJ, rfl⟩
      rintro q ⟨I, J, hIi, hJj, rfl⟩
      have hi : I = Finset.univ := by simpa [VectorReLUNet.admissible] using hIi
      have hj : J = Finset.univ := hJj
      subst I
      subst J
      unfold VectorReLUNet.submatrixNorm
      split
      · norm_num
      · rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
        intro z
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        let ei : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))} ≃ Fin e :=
          Equiv.subtypeUnivEquiv Finset.mem_univ
        let ej : {j : Fin m // j ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
          Equiv.subtypeUnivEquiv Finset.mem_univ
        let x : Fin m → ℝ := fun j => z.ofLp (ej.symm j)
        have hex (j : {j : Fin m // j ∈ (Finset.univ : Finset (Fin m))}) : z.ofLp j = x j.val := by
          change z.ofLp j = z.ofLp (ej.symm (ej j))
          rw [ej.symm_apply_apply]
        have hout (i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))}) :
            ((Matrix.toEuclideanLin (M.submatrix ei ej)) z).ofLp i = f x i.val := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
          change (∑ j, M i.val j.val * z.ofLp j) = _
          simp only [hex]
          rw [← hf x i.val]
          exact ej.sum_comp (fun j => M i.val j * x j)
        change (∑ i, (((Matrix.toEuclideanLin (M.submatrix ei ej)) z).ofLp i)^2) ≤
          ∑ j, (z.ofLp j)^2
        simp only [hout, hex]
        calc
          (∑ i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))}, (f x i.val)^2) =
              ∑ i, (f x i)^2 := ei.sum_comp (fun i => (f x i)^2)
          _ ≤ ∑ j, (x j)^2 := hn x
          _ = ∑ j : {j : Fin m // j ∈ (Finset.univ : Finset (Fin m))}, (x j.val)^2 :=
              (ej.sum_comp (fun j => (x j)^2)).symm
    · intro z i
      change (∑ j : Fin m, M i j * z j) + b i = f z i + b i
      rw [hf]
  have hinit : ∃ A : VectorReLUNet d (d + 1) 0,
      A.width ≤ W + d + 1 ∧ A.ssnp ≤ 1 ∧ ∀ x, A.eval x = reg x initial := by
    let sel : Fin (d + 1) → Option (Fin d) := Fin.lastCases none some
    let M : Matrix (Fin (d + 1)) (Fin d) ℝ := fun i j => if sel i = some j then 1 else 0
    have hf (z : Fin d → ℝ) (i : Fin (d + 1)) : (∑ j : Fin d, M i j * z j) = reg z 0 i := by
      refine Fin.lastCases ?_ (fun t => ?_) i
      · simp [M, sel, reg, Fin.lastCases_last, Fin.snoc_last]
      · simp [M, sel, reg, Fin.lastCases_castSucc, Fin.snoc_castSucc, ite_mul, Finset.sum_ite_eq]
    have hn (z : Fin d → ℝ) : (∑ i : Fin (d + 1), (reg z 0 i)^2) ≤ ∑ j : Fin d, (z j)^2 := by
      rw [Fin.sum_univ_castSucc]
      simp [reg, Fin.snoc_castSucc, Fin.snoc_last]
    obtain ⟨A, hw, hs, hae⟩ := haff d (d + 1) (by omega) (by omega) (by omega) (by omega)
      M (reg (fun _ => 0) initial) (fun z => reg z 0) hf hn
    refine ⟨A, hw, hs, fun z => ?_⟩
    funext i
    rw [hae]
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [reg, Fin.snoc_last]
    · simp [reg, Fin.snoc_castSucc]
  have hfinal : ∃ B : VectorReLUNet (d + 1) 1 0,
      B.width ≤ W + d + 1 ∧ B.ssnp ≤ 1 ∧
      ∀ x, B.eval x 0 = x (Fin.last d) - initial := by
    let M : Matrix (Fin 1) (Fin (d + 1)) ℝ := fun _ j => if Fin.last d = j then 1 else 0
    have hf (z : Fin (d + 1) → ℝ) (i : Fin 1) :
        (∑ j : Fin (d + 1), M i j * z j) = z (Fin.last d) := by
      simp [M, ite_mul, Finset.sum_ite_eq]
    have hn (z : Fin (d + 1) → ℝ) :
        (∑ _i : Fin 1, (z (Fin.last d))^2) ≤ ∑ j : Fin (d + 1), (z j)^2 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_castSucc]
      have hb : 0 ≤ ∑ j : Fin d, (z j.castSucc)^2 := by positivity
      linarith
    obtain ⟨B, hw, hs, hbe⟩ := haff (d + 1) 1 (by omega) (by omega) (by omega) (by omega)
      M (fun _ => -initial) (fun z _ => z (Fin.last d)) hf hn
    exact ⟨B, hw, hs, fun x => by rw [hbe]; ring⟩
  have hserial (s : Finset (Fin n)) :
      ∃ L : ℕ, ∃ P : VectorReLUNet d (d + 1) L,
        L ≤ ∑ j ∈ s, (H j + 1) ∧ P.width ≤ W + d + 1 ∧
        P.ssnp ≤ Real.exp (Gamma * ∑ j ∈ s, a j) ∧
        (∀ x : UnitCube d, P.eval (fun i => (x i : ℝ)) =
          reg (fun i => (x i : ℝ)) (initial + ∑ j ∈ s, term x j)) ∧
        (s = ∅ → ∀ x, P.eval x = reg x initial) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨A, hw, hn, he⟩ := hinit
      exact ⟨0, A, by simp, hw, by simpa using hn,
        (fun x => by simpa using he (fun i => (x i : ℝ))), fun _ => he⟩
    | @insert j s hj ih =>
      obtain ⟨L, P, hL, hPw, hPn, hPe, _⟩ := ih
      obtain ⟨Q, hQw, hQn, hQe⟩ := hupdate j
      obtain ⟨T, hTe, hTw, hTn⟩ := hcompose d (d + 1) (d + 1) L (H j + 1) P Q
      refine ⟨L + (H j + 1), T, ?_, hTw.trans (max_le hPw hQw), ?_, ?_, by simp⟩
      · rw [Finset.sum_insert hj]
        omega
      · refine hTn.trans ((mul_le_mul hQn hPn ?_ ?_).trans ?_)
        · exact hsn _ _ _ P
        · exact add_nonneg (by norm_num) (mul_nonneg (ha j) hGamma.le)
        · rw [Finset.sum_insert hj, mul_add, Real.exp_add]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simpa [mul_comm Gamma (a j), add_comm] using Real.add_one_le_exp (a j * Gamma)
      · intro x
        have hs := hpos s x
        have ht := hpos (insert j s) x
        rw [Finset.sum_insert hj] at ht ⊢
        have hre : initial + (∑ k ∈ s, term x k) + term x j =
            initial + (term x j + ∑ k ∈ s, term x k) := by ring
        rw [hTe]
        change Q.eval (P.eval (fun i => (x i : ℝ))) = _
        rw [hPe, ← hre]
        exact hQe _ _ (fun i => (x i).property.1) hs (by rw [hre]; exact ht)
  obtain ⟨L, P, hL, hPw, hPn, hPe, hP0⟩ := hserial Finset.univ
  obtain ⟨B, hBw, hBn, hBe⟩ := hfinal
  obtain ⟨V, hVe, hVw, hVn⟩ := hcompose d (d + 1) 1 L 0 P B
  let N : ReLUNet d L := ⟨V.p, V.inputWidth, V.outputWidth, V.positiveWidth, V.weight, V.bias⟩
  have hEval (x : Fin d → ℝ) : N.eval x = V.eval x 0 := by
    have hh (k : ℕ) (hk : k ≤ L) : N.hiddenEval x k hk = V.hiddenEval x k hk := by
      induction k with
      | zero => rfl
      | succ k ih =>
        funext i
        rw [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval, ih (by omega)]
        rfl
    unfold ReLUNet.eval VectorReLUNet.eval
    rw [hh]
    rfl
  have hNorm : N.ssnp = V.ssnp := by
    unfold ReLUNet.ssnp VectorReLUNet.ssnp
    congr 1
    funext k
    unfold ReLUNet.layerSSNP VectorReLUNet.layerSSNP
    congr 1
    ext r
    change (∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ r = N.submatrixNorm k I J) ↔
      (∃ I J, V.admissible (k.val + 1) I ∧ V.admissible k.val J ∧ r = V.submatrixNorm k I J)
    have had (t : ℕ) (I : Finset (Fin (N.p t))) : N.admissible t I = V.admissible t I := by
      cases t with
      | zero => rfl
      | succ t =>
        rw [ReLUNet.admissible, VectorReLUNet.admissible]
        rfl
    simp only [had]
    rfl
  refine ⟨L, N, hL, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Finset.le_sup (f := fun t : Fin (L + 2) => V.p t.val) (Finset.mem_univ k)).trans
      (hVw.trans (max_le hPw hBw))
  · rw [hNorm]
    calc
      V.ssnp ≤ B.ssnp * P.ssnp := hVn
      _ ≤ 1 * Real.exp (Gamma * ∑ j : Fin n, a j) :=
        mul_le_mul hBn hPn (hsn _ _ _ P) zero_le_one
      _ ≤ Real.exp (Gamma * R) := by
        rw [one_mul, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hSum hGamma.le
  · intro x
    rw [hEval, hVe]
    change B.eval (P.eval (fun i => (x i : ℝ))) 0 = _
    rw [hPe, hBe]
    simp [reg, term]
  · intro hn
    have he : (Finset.univ : Finset (Fin n)) = ∅ := by
      subst n
      simp
    refine ⟨by simpa [he] using hL, ?_⟩
    funext x
    rw [hEval, hVe]
    change B.eval (P.eval x) 0 = _
    rw [hP0 he, hBe]
    simp [reg]
  /- @proof-region region.target-node.session.c67caecc15e104a8 end -/

end

end Statlib.Imported
