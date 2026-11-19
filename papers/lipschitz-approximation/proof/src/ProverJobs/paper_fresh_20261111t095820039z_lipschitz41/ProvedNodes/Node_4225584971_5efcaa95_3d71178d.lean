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
theorem statopia_math_node_4225584971_5efcaa95 : ∀ (m n d : ℕ) (pFun : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (pFun j)) (Fin d) ℝ)
    (Ab : (j : Fin m) → Fin (pFun j) → ℝ)
    (f : (Σ j : Fin m, Fin (pFun j)) ≃ Fin n)
    (M : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (I : Finset (Fin n)) (B : ℝ)
    (hB : 0 ≤ B)
    (hM : ∀ (j : Fin m) (i : Fin (pFun j)) (q : Fin d), M (f ⟨j, i⟩) q = A j i q)
    (hb : ∀ (j : Fin m) (i : Fin (pFun j)), b (f ⟨j, i⟩) = Ab j i)
    (hI : I ∈ idxFamily M b)
    (hBlock : ∀ (j : Fin m) (Ij : Finset (Fin (pFun j))),
      Ij ∈ idxFamily (A j) (Ab j) → subOpNorm (A j) Ij Finset.univ ≤ B),
    subOpNorm M I Finset.univ ≤ Real.sqrt (m : ℝ) * B := by
  /- @proof-region region.target-node.session.e33d72ddf5f6a889 begin -/
  intro m n d pFun A Ab f M b I B hB hM hb hI hBlock
  classical
  unfold subOpNorm
  set Nm : Matrix ↥I ↥(Finset.univ : Finset (Fin d)) ℝ :=
    M.submatrix (fun i : ↥I => (i : Fin n))
      (fun q : ↥(Finset.univ : Finset (Fin d)) => (q : Fin d)) with hNm
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hB) ?_
  intro v
  set c : Fin n → ℝ :=
    fun p => ∑ q : ↥(Finset.univ : Finset (Fin d)), M p (q : Fin d) * v.ofLp q with hc
  set Ij : (j : Fin m) → Finset (Fin (pFun j)) :=
    fun j => Finset.univ.filter (fun i => f ⟨j, i⟩ ∈ I) with hIjdef
  have hI' : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → ¬ ((∀ k, M p k = - M p' k) ∧ b p = - b p') := by
    have h := hI
    unfold idxFamily at h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hIj_mem : ∀ j, Ij j ∈ idxFamily (A j) (Ab j) := by
    intro j
    unfold idxFamily
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi i' hi' hne hbad
    simp only [hIjdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hI' (f ⟨j, i⟩) hi (f ⟨j, i'⟩) hi'
      (fun heq => hne (Fin.ext (congrArg
        (fun s : (Σ j : Fin m, Fin (pFun j)) => s.2.val) (f.injective heq))))
      ⟨fun k => by rw [hM j i k, hM j i' k]; exact hbad.1 k,
       by rw [hb j i, hb j i']; exact hbad.2⟩
  have hblock : ∀ j, subOpNorm (A j) (Ij j) Finset.univ ≤ B :=
    fun j => hBlock j (Ij j) (hIj_mem j)
  set Tj : (j : Fin m) → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin d)) →L[ℝ]
      EuclideanSpace ℝ ↥(Ij j) :=
    fun j => (Matrix.toEuclideanLin ((A j).submatrix (fun i : ↥(Ij j) => (i : Fin (pFun j)))
      (fun q : ↥(Finset.univ : Finset (Fin d)) => (q : Fin d)))).toContinuousLinearMap with hTj
  have hLHS : ‖(Matrix.toEuclideanLin Nm).toContinuousLinearMap v‖ ^ 2
      = ∑ p : ↥I, c (p : Fin n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have h1 : ((Matrix.toEuclideanLin Nm).toContinuousLinearMap v).ofLp p
        = ∑ q : ↥(Finset.univ : Finset (Fin d)), M (p : Fin n) (q : Fin d) * v.ofLp q := by
      simp only [hNm, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
        Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
    rw [h1]
    simp only [hc, Real.norm_eq_abs, sq_abs]
  have hsplit : (∑ p : ↥I, c (p : Fin n) ^ 2)
      = ∑ j : Fin m, ∑ i : ↥(Ij j), c (f ⟨j, i⟩) ^ 2 := by
    have hmem : ∀ (j : Fin m) (i : Fin (pFun j)), i ∈ Ij j ↔ f ⟨j, i⟩ ∈ I := by
      intro j i
      simp only [hIjdef, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcoe : (∑ p : ↥I, c (p : Fin n) ^ 2) = ∑ p ∈ I, c p ^ 2 :=
      Finset.sum_attach I (fun p => c p ^ 2)
    have himg : (∑ p ∈ ((Finset.univ : Finset (Fin m)).sigma (fun j => Ij j)).image
          (fun a => f ⟨a.1, a.2⟩), c p ^ 2)
        = ∑ a ∈ (Finset.univ : Finset (Fin m)).sigma (fun j => Ij j),
            c (f ⟨a.1, a.2⟩) ^ 2 :=
      Finset.sum_image (fun a _ b _ hab => f.injective hab)
    have hIeq : I = ((Finset.univ : Finset (Fin m)).sigma (fun j => Ij j)).image
        (fun a => f ⟨a.1, a.2⟩) := by
      ext p
      constructor
      · intro hp
        refine Finset.mem_image.mpr ⟨f.symm p, ?_, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            (hmem (f.symm p).1 (f.symm p).2).mpr (by simpa using hp)⟩
        · simp
      · intro hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact (hmem a.1 a.2).mp (Finset.mem_sigma.mp ha).2
    rw [hcoe, hIeq, himg, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ =>
      (Finset.sum_attach (Ij j) (fun i => c (f ⟨j, i⟩) ^ 2)).symm)
  have hRHS : ∀ j : Fin m, (∑ i : ↥(Ij j), c (f ⟨j, i⟩) ^ 2) = ‖Tj j v‖ ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hTj]
    have h1 : ((Matrix.toEuclideanLin ((A j).submatrix
          (fun i : ↥(Ij j) => (i : Fin (pFun j)))
          (fun q : ↥(Finset.univ : Finset (Fin d)) => (q : Fin d)))).toContinuousLinearMap v).ofLp i
        = ∑ q : ↥(Finset.univ : Finset (Fin d)), A j (i : Fin (pFun j)) (q : Fin d) * v.ofLp q := by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
        Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
    have h2 : (∑ q : ↥(Finset.univ : Finset (Fin d)),
          M (f ⟨j, i⟩) (q : Fin d) * v.ofLp q)
        = ∑ q : ↥(Finset.univ : Finset (Fin d)), A j (i : Fin (pFun j)) (q : Fin d) * v.ofLp q := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [hM j (i : Fin (pFun j)) (q : Fin d)]
    rw [h1]
    simp only [hc, Real.norm_eq_abs, sq_abs]
    rw [h2]
  have hnorm_bound : ∀ j : Fin m, ‖Tj j v‖ ≤ B * ‖v‖ := by
    intro j
    have hle := ContinuousLinearMap.le_opNorm (Tj j) v
    have hEq : ‖Tj j‖ = subOpNorm (A j) (Ij j) Finset.univ := by
      simp only [hTj, subOpNorm]
    calc ‖Tj j v‖ ≤ ‖Tj j‖ * ‖v‖ := hle
      _ = subOpNorm (A j) (Ij j) Finset.univ * ‖v‖ := by rw [hEq]
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hblock j) (norm_nonneg v)
  have hsum_bound : (∑ j : Fin m, ‖Tj j v‖ ^ 2) ≤ ∑ j : Fin m, (B * ‖v‖) ^ 2 := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hnj : ‖Tj j v‖ ≤ B * ‖v‖ := hnorm_bound j
    have hn : (0:ℝ) ≤ ‖Tj j v‖ := norm_nonneg _
    have hc0 : (0:ℝ) ≤ B * ‖v‖ := mul_nonneg hB (norm_nonneg v)
    have h3 : (0:ℝ) ≤ (B * ‖v‖ - ‖Tj j v‖) * (B * ‖v‖ + ‖Tj j v‖) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h3]
  have hconst : (∑ j : Fin m, (B * ‖v‖) ^ 2) = (m : ℝ) * (B * ‖v‖) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ‖(Matrix.toEuclideanLin Nm).toContinuousLinearMap v‖ ^ 2
      ≤ ((Real.sqrt (m : ℝ) * B) * ‖v‖) ^ 2 := by
    rw [hLHS]
    calc (∑ p : ↥I, c (p : Fin n) ^ 2)
        = ∑ j : Fin m, ∑ i : ↥(Ij j), c (f ⟨j, i⟩) ^ 2 := hsplit
      _ = ∑ j : Fin m, ‖Tj j v‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            exact hRHS j
      _ ≤ ∑ j : Fin m, (B * ‖v‖) ^ 2 := hsum_bound
      _ = (m : ℝ) * (B * ‖v‖) ^ 2 := hconst
      _ = ((Real.sqrt (m : ℝ) * B) * ‖v‖) ^ 2 := by
            have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := by
              rw [pow_two]
              exact Real.mul_self_sqrt (Nat.cast_nonneg m)
            have h2 : ((Real.sqrt (m : ℝ) * B) * ‖v‖) ^ 2
                = Real.sqrt (m : ℝ) ^ 2 * B ^ 2 * ‖v‖ ^ 2 := by ring
            rw [h2, h1]
            ring
  have hX : (0:ℝ) ≤ (Real.sqrt (m : ℝ) * B) * ‖v‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB) (norm_nonneg v)
  have hsq' := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hX] at hsq'
  /- @proof-region region.target-node.session.e33d72ddf5f6a889 end -/

end Statlib.Imported

