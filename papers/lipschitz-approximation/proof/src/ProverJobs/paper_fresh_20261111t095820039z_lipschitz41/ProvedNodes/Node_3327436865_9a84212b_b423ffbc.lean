import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3327436865_9a84212b : ∀ (m n1 n2 : ℕ) (pFun qFun : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (pFun j)) (Fin (qFun j)) ℝ)
    (e : (Σ j : Fin m, Fin (pFun j)) ≃ Fin n1)
    (f : (Σ j : Fin m, Fin (qFun j)) ≃ Fin n2)
    (I : Finset (Fin n1)) (J : Finset (Fin n2)) (B : ℝ)
    (hB : 0 ≤ B)
    (hblock : ∀ j : Fin m, subOpNorm (A j)
      (Finset.univ.filter (fun i : Fin (pFun j) => e ⟨j, i⟩ ∈ I))
      (Finset.univ.filter (fun q : Fin (qFun j) => f ⟨j, q⟩ ∈ J)) ≤ B),
    subOpNorm ((Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm)) I J ≤ B := by
  /- @proof-region region.target-node.session.f12308ba3cc0ceb0 begin -/
  classical
  intro m n1 n2 pFun qFun A e f I J B hB hblock
  unfold subOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hB ?_
  intro x
  set Meg : Matrix (Fin n1) (Fin n2) ℝ := (Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm) with hMeg
  set Msub : Matrix ↥I ↥J ℝ := Meg.submatrix (fun i : ↥I => (i : Fin n1)) (fun j : ↥J => (j : Fin n2)) with hMsub
  change ‖(Matrix.toEuclideanLin Msub) x‖ ≤ B * ‖x‖
  have hsq : ‖(Matrix.toEuclideanLin Msub) x‖ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 := by
    let y : Fin n2 → ℝ := fun b => if h : b ∈ J then x.ofLp ⟨b, h⟩ else 0
    have hyJ : ∀ (b : ↥J), y b.val = x.ofLp b := by
      intro b
      simp only [y, dif_pos b.2]
    have hnormA : ‖(Matrix.toEuclideanLin Msub) x‖ ^ 2
        = ∑ a : ↥I, (((Matrix.toEuclideanLin Msub) x).ofLp a) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hmul : ∀ a : ↥I, ((Matrix.toEuclideanLin Msub) x).ofLp a = (Meg.mulVec y) a.val := by
      intro a
      rw [Matrix.ofLp_toEuclideanLin_apply]
      have h1 : Msub.mulVec x.ofLp a = ∑ b : ↥J, Meg a.val b.val * x.ofLp b := by
        simp only [Matrix.mulVec, dotProduct, hMsub, Matrix.submatrix_apply]
      have h2 : (∑ b : ↥J, Meg a.val b.val * x.ofLp b) = ∑ b : Fin n2, Meg a.val b * y b := by
        have step1 : (∑ b : ↥J, Meg a.val b.val * x.ofLp b)
            = ∑ b : ↥J, Meg a.val b.val * y b.val := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hyJ b]
        rw [step1, Finset.sum_coe_sort J (fun b => Meg a.val b * y b)]
        have hzero : ∀ b ∈ (Finset.univ : Finset (Fin n2)), b ∉ J → Meg a.val b * y b = 0 := by
          intro b _ hbJ
          have hyb : y b = 0 := by simp only [y, dif_neg hbJ]
          rw [hyb, mul_zero]
        rw [Finset.sum_subset (Finset.subset_univ J) hzero]
      have h3 : (Meg.mulVec y) a.val = ∑ b : Fin n2, Meg a.val b * y b := by
        simp only [Matrix.mulVec, dotProduct]
      rw [h1, h2, h3]
    have hE1 : ‖(Matrix.toEuclideanLin Msub) x‖ ^ 2
        = ∑ a : ↥I, ((Meg.mulVec y) a.val) ^ 2 := by
      rw [hnormA]
      exact Finset.sum_congr rfl (fun a _ => by rw [hmul a])
    let Ij : (j : Fin m) → Finset (Fin (pFun j)) :=
      fun j => Finset.univ.filter (fun i => e ⟨j, i⟩ ∈ I)
    let Jj : (j : Fin m) → Finset (Fin (qFun j)) :=
      fun j => Finset.univ.filter (fun q => f ⟨j, q⟩ ∈ J)
    let Bj : (j : Fin m) → Matrix ↥(Ij j) ↥(Jj j) ℝ :=
      fun j => (A j).submatrix (fun i => (i : Fin (pFun j))) (fun q => (q : Fin (qFun j)))
    let yj : (j : Fin m) → (↥(Jj j) → ℝ) := fun j q => y (f ⟨j, q.val⟩)
    have hE2 : ‖(Matrix.toEuclideanLin Msub) x‖ ^ 2
        = ∑ j : Fin m, ∑ i : ↥(Ij j), ((Meg.mulVec y) (e ⟨j, i.val⟩)) ^ 2 := by
      rw [hE1]
      let z : Fin n1 → ℝ := fun a => if h : a ∈ I then ((Meg.mulVec y) a) ^ 2 else 0
      have hzvan : ∀ a ∈ (Finset.univ : Finset (Fin n1)), a ∉ I → z a = 0 := by
        intro a _ haI
        simp only [z, dif_neg haI]
      have hstep1 : (∑ a : ↥I, ((Meg.mulVec y) a.val) ^ 2) = ∑ a : Fin n1, z a := by
        rw [Finset.sum_coe_sort I (fun a => ((Meg.mulVec y) a) ^ 2)]
        rw [← Finset.sum_subset (Finset.subset_univ I) hzvan]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [z, dif_pos ha]
      rw [hstep1]
      rw [← Equiv.sum_comp e z]
      rw [Fintype.sum_sigma (f := fun s : (Σ j : Fin m, Fin (pFun j)) => z (e s))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_coe_sort (Ij j) (fun i => ((Meg.mulVec y) (e ⟨j, i⟩)) ^ 2)]
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (pFun j))), i ∉ Ij j → z (e ⟨j, i⟩) = 0 := by
        intro i _ hi
        have hei : ¬ (e ⟨j, i⟩ ∈ I) := by
          intro hmem
          exact hi (by simpa only [Ij, Finset.mem_filter, Finset.mem_univ, true_and] using hmem)
        simp only [z, dif_neg hei]
      rw [← Finset.sum_subset (Finset.subset_univ (Ij j)) hzero]
      apply Finset.sum_congr rfl
      intro i hi
      have hei : e ⟨j, i⟩ ∈ I := by
        simpa only [Ij, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      simp only [z, dif_pos hei]
    have hblockmul : ∀ (j : Fin m) (i : ↥(Ij j)),
        (Meg.mulVec y) (e ⟨j, i.val⟩) = (Bj j).mulVec (yj j) i := by
      intro j i
      have hcoe : (Meg.mulVec y) (e ⟨j, i.val⟩)
          = ((Matrix.blockDiagonal' A).mulVec (y ∘ ⇑f)) ⟨j, i.val⟩ := by
        rw [hMeg, Matrix.submatrix_mulVec_equiv]
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
      have hL : ((Matrix.blockDiagonal' A).mulVec (y ∘ ⇑f)) ⟨j, i.val⟩
          = ∑ q : Fin (qFun j), A j i.val q * y (f ⟨j, q⟩) := by
        have e0 : ((Matrix.blockDiagonal' A).mulVec (y ∘ ⇑f)) ⟨j, i.val⟩
            = ∑ s' : (Σ j' : Fin m, Fin (qFun j')),
                (Matrix.blockDiagonal' A) ⟨j, i.val⟩ s' * (y ∘ ⇑f) s' := by
          simp only [Matrix.mulVec, dotProduct]
        rw [e0]
        have e1 : (∑ s' : (Σ j' : Fin m, Fin (qFun j')),
              (Matrix.blockDiagonal' A) ⟨j, i.val⟩ s' * (y ∘ ⇑f) s')
            = ∑ j' : Fin m, ∑ q : Fin (qFun j'),
                (Matrix.blockDiagonal' A) ⟨j, i.val⟩ ⟨j', q⟩ * (y ∘ ⇑f) ⟨j', q⟩ := by
          rw [Fintype.sum_sigma (f := fun s' : (Σ j' : Fin m, Fin (qFun j')) =>
            (Matrix.blockDiagonal' A) ⟨j, i.val⟩ s' * (y ∘ ⇑f) s')]
        rw [e1]
        have e2 : (∑ j' : Fin m, ∑ q : Fin (qFun j'),
              (Matrix.blockDiagonal' A) ⟨j, i.val⟩ ⟨j', q⟩ * (y ∘ ⇑f) ⟨j', q⟩)
            = ∑ q : Fin (qFun j),
                (Matrix.blockDiagonal' A) ⟨j, i.val⟩ ⟨j, q⟩ * (y ∘ ⇑f) ⟨j, q⟩ := by
          rw [Finset.sum_eq_single j]
          · intro j' _ hj'
            apply Finset.sum_eq_zero
            intro q _
            rw [Matrix.blockDiagonal'_apply_ne A i.val q (fun heq : j = j' => hj' heq.symm),
              zero_mul]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [e2]
        apply Finset.sum_congr rfl
        intro q _
        rw [Matrix.blockDiagonal'_apply_eq, Function.comp_apply]
      have hR : (Bj j).mulVec (yj j) i = ∑ q : Fin (qFun j), A j i.val q * y (f ⟨j, q⟩) := by
        have f0 : (Bj j).mulVec (yj j) i = ∑ q : ↥(Jj j), (Bj j) i q * yj j q := by
          simp only [Matrix.mulVec, dotProduct]
        rw [f0]
        have f1 : (∑ q : ↥(Jj j), (Bj j) i q * yj j q)
            = ∑ q : ↥(Jj j), A j i.val q.val * y (f ⟨j, q.val⟩) := by
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [Bj, yj]
          rw [Matrix.submatrix_apply]
        rw [f1]
        rw [Finset.sum_coe_sort (Jj j) (fun q => A j i.val q * y (f ⟨j, q⟩))]
        refine Finset.sum_subset (Finset.subset_univ (Jj j)) ?_
        intro q _ hq
        have hfJ : f ⟨j, q⟩ ∉ J := by
          intro hmem
          exact hq (by simpa only [Jj, Finset.mem_filter, Finset.mem_univ, true_and] using hmem)
        have hyf : y (f ⟨j, q⟩) = 0 := by simp only [y, dif_neg hfJ]
        rw [hyf, mul_zero]
      rw [hcoe, hL, hR]
    have hsum : ∀ j : Fin m,
        (∑ i : ↥(Ij j), ((Bj j).mulVec (yj j) i) ^ 2)
          = ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ ^ 2 := by
      intro j
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.ofLp_toEuclideanLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hnormyj : ∀ j : Fin m,
        ‖(WithLp.toLp 2 (yj j))‖ ^ 2 = ∑ q : ↥(Jj j), (yj j q) ^ 2 := by
      intro j
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro q _
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hblkB : ∀ j : Fin m,
        ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ ^ 2
          ≤ B ^ 2 * ‖(WithLp.toLp 2 (yj j))‖ ^ 2 := by
      intro j
      have hann : ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖
          ≤ B * ‖(WithLp.toLp 2 (yj j))‖ := by
        calc ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖
            ≤ ‖(Matrix.toEuclideanLin (Bj j)).toContinuousLinearMap‖ * ‖(WithLp.toLp 2 (yj j))‖ :=
              ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin (Bj j)).toContinuousLinearMap) (WithLp.toLp 2 (yj j))
          _ ≤ B * ‖(WithLp.toLp 2 (yj j))‖ :=
              mul_le_mul_of_nonneg_right (hblock j) (norm_nonneg _)
      have hsq2 : ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ * ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖
          ≤ (B * ‖(WithLp.toLp 2 (yj j))‖) * (B * ‖(WithLp.toLp 2 (yj j))‖) :=
        mul_self_le_mul_self (norm_nonneg _) hann
      calc ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ ^ 2
          = ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ * ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ := by ring
        _ ≤ (B * ‖(WithLp.toLp 2 (yj j))‖) * (B * ‖(WithLp.toLp 2 (yj j))‖) := hsq2
        _ = B ^ 2 * ‖(WithLp.toLp 2 (yj j))‖ ^ 2 := by ring
    have hE3 : ‖x‖ ^ 2 = ∑ j : Fin m, ∑ q : ↥(Jj j), (yj j q) ^ 2 := by
      have hnormx : ‖x‖ ^ 2 = ∑ b : Fin n2, (y b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [show (∑ b : ↥J, ‖x.ofLp b‖ ^ 2) = ∑ b : ↥J, (y b.val) ^ 2 from by
          apply Finset.sum_congr rfl
          intro b _
          rw [hyJ b, Real.norm_eq_abs, sq_abs]]
        rw [Finset.sum_coe_sort J (fun b => (y b) ^ 2)]
        refine Finset.sum_subset (Finset.subset_univ J) ?_
        intro b _ hbJ
        have hyb : y b = 0 := by simp only [y, dif_neg hbJ]
        rw [hyb]; ring
      rw [hnormx]
      rw [← Equiv.sum_comp f (fun b => (y b) ^ 2)]
      rw [Fintype.sum_sigma (f := fun s : (Σ j : Fin m, Fin (qFun j)) => (y (f s)) ^ 2)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_coe_sort (Jj j) (fun q => (y (f ⟨j, q⟩)) ^ 2)]
      refine (Finset.sum_subset (Finset.subset_univ (Jj j)) ?_).symm
      intro q _ hq
      have hfJ : f ⟨j, q⟩ ∉ J := by
        intro hmem
        exact hq (by simpa only [Jj, Finset.mem_filter, Finset.mem_univ, true_and] using hmem)
      have hyf : y (f ⟨j, q⟩) = 0 := by simp only [y, dif_neg hfJ]
      rw [hyf]; ring
    calc ‖(Matrix.toEuclideanLin Msub) x‖ ^ 2
        = ∑ j : Fin m, ∑ i : ↥(Ij j), ((Meg.mulVec y) (e ⟨j, i.val⟩)) ^ 2 := hE2
      _ = ∑ j : Fin m, ∑ i : ↥(Ij j), ((Bj j).mulVec (yj j) i) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [hblockmul j i]
      _ = ∑ j : Fin m, ‖(Matrix.toEuclideanLin (Bj j)) (WithLp.toLp 2 (yj j))‖ ^ 2 := by
            exact Finset.sum_congr rfl (fun j _ => hsum j)
      _ ≤ ∑ j : Fin m, B ^ 2 * ‖(WithLp.toLp 2 (yj j))‖ ^ 2 := by
            exact Finset.sum_le_sum (fun j _ => hblkB j)
      _ = B ^ 2 * ∑ j : Fin m, ‖(WithLp.toLp 2 (yj j))‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ = B ^ 2 * ∑ j : Fin m, ∑ q : ↥(Jj j), (yj j q) ^ 2 := by
            rw [Finset.sum_congr rfl (fun j _ => hnormyj j)]
      _ = B ^ 2 * ‖x‖ ^ 2 := by rw [← hE3]
  have hxnn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hleft : ‖(Matrix.toEuclideanLin Msub) x‖ = Real.sqrt (‖(Matrix.toEuclideanLin Msub) x‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hright : B * ‖x‖ = Real.sqrt ((B * ‖x‖) ^ 2) :=
    (Real.sqrt_sq (mul_nonneg hB hxnn)).symm
  rw [hleft, hright]
  apply Real.sqrt_le_sqrt
  rw [show (B * ‖x‖) ^ 2 = B ^ 2 * ‖x‖ ^ 2 by ring]
  exact hsq
  /- @proof-region region.target-node.session.f12308ba3cc0ceb0 end -/

end Statlib.Imported

