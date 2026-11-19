import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4100876486_05c1a2da : ∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ)
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    matOpNorm (fun (i : Fin p) (j : Fin q) => if i ∈ I ∧ j ∈ J then W i j else (0 : ℝ)) =
      submatrixNorm W I J := by
  /- @proof-region region.target-node.session.2129e02038ab3f21 begin -/
  intro p q W I J
  set Pd : Matrix (Fin p) (Fin q) ℝ := fun i j => if i ∈ I ∧ j ∈ J then W i j else (0 : ℝ) with hPd
  set S : Matrix ↥I ↥J ℝ := fun i j => W (i : Fin p) (j : Fin q) with hS
  have hcoe : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) x = Matrix.toEuclideanLin A x :=
    fun A x => rfl
  have hop : ∀ {E F : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (x : E),
      ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
    intro E F _ _ _ _ f x
    exact (ContinuousLinearMap.opNorm_le_iff (M := ‖f‖) (norm_nonneg _)).1 le_rfl x
  have hsum_ite : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ),
      (∑ x : α, (if x ∈ s then f x else 0)) = ∑ x ∈ s, f x := by
    intro α _ _ s f
    have hfil : Finset.univ.filter (fun x : α => x ∈ s) = s := by
      ext x
      simp
    calc (∑ x : α, (if x ∈ s then f x else 0))
        = ∑ x ∈ Finset.univ.filter (fun x : α => x ∈ s), f x :=
          (Finset.sum_filter (s := Finset.univ) (p := fun x : α => x ∈ s) (f := f)).symm
      _ = ∑ x ∈ s, f x := Finset.sum_congr hfil (fun x _ => rfl)
  have hsum_sub : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ),
      (∑ x ∈ s, f x) = ∑ x : ↥s, f (x : α) := by
    intro α _ s f
    have h := (Finset.sum_attach (s := s) (f := f)).symm
    rwa [Finset.attach_eq_univ] at h
  have hsum_dep : ∀ {β : Type} [Fintype β] [DecidableEq β] (s : Finset β) (g : ↥s → ℝ),
      (∑ j : β, (if h : j ∈ s then g ⟨j, h⟩ else 0)) = ∑ k : ↥s, g k := by
    intro β _ _ s g
    set f : β → ℝ := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0 with hf
    have h1 : (∑ j : β, f j) = ∑ j ∈ s, f j := by
      calc (∑ j : β, f j) = ∑ j : β, (if j ∈ s then f j else 0) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hj : j ∈ s <;> simp [hf, hj]
        _ = ∑ j ∈ s, f j := hsum_ite s f
    have h2 : (∑ j ∈ s, f j) = ∑ k : ↥s, g k := by
      rw [hsum_sub s f]
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [hf, dif_pos k.property]
    exact h1.trans h2
  have hsub : submatrixNorm W I J = if I.Nonempty ∧ J.Nonempty then matOpNorm S else 0 := by
    unfold submatrixNorm
    rw [← hS]
  have hzero : matOpNorm (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
    simp [matOpNorm]
  by_cases h : I.Nonempty ∧ J.Nonempty
  · rw [hsub, if_pos h]
    obtain ⟨hI, hJ⟩ := h
    haveI : Nonempty ↥I := ⟨⟨hI.choose, hI.choose_spec⟩⟩
    haveI : Nonempty ↥J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
    have core : ∀ v : EuclideanSpace ℝ (Fin q),
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖
          = ‖Matrix.toEuclideanLin S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))‖ := by
      intro v
      set φ : Fin p → ℝ := fun i => ∑ j : ↥J, W i (j : Fin q) * v.ofLp (j : Fin q) with hφ
      set vJ : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) with hvJ
      have hvJof : vJ.ofLp = fun j : ↥J => v.ofLp (j : Fin q) := WithLp.ofLp_toLp 2 _
      have hmvP : ∀ i : Fin p, Pd.mulVec v.ofLp i = ∑ j : Fin q, Pd i j * v.ofLp j :=
        fun i => rfl
      have hmvS : ∀ i : ↥I, S.mulVec vJ.ofLp i = φ ↑i := by
        intro i
        have h1 : S.mulVec vJ.ofLp i = ∑ j : ↥J, S i j * vJ.ofLp j := rfl
        rw [h1, hvJof, hφ]
      have hPdentry : ∀ i : Fin p, Pd.mulVec v.ofLp i = (if i ∈ I then φ i else 0) := by
        intro i
        by_cases hi : i ∈ I
        · rw [if_pos hi, hmvP i]
          calc (∑ j : Fin q, Pd i j * v.ofLp j)
              = ∑ j : Fin q, (if j ∈ J then W i j * v.ofLp j else 0) := by
                refine Finset.sum_congr rfl ?_
                intro j _
                by_cases hj : j ∈ J <;> simp [hPd, hi, hj]
            _ = ∑ j ∈ J, W i j * v.ofLp j := hsum_ite J (fun j : Fin q => W i j * v.ofLp j)
            _ = φ i := by
                rw [hφ]
                exact hsum_sub J (fun j : Fin q => W i j * v.ofLp j)
        · rw [if_neg hi]
          calc Pd.mulVec v.ofLp i = ∑ j : Fin q, Pd i j * v.ofLp j := hmvP i
            _ = ∑ _j : Fin q, (0 : ℝ) := Finset.sum_congr rfl (fun j _ => by simp [hPd, hi])
            _ = 0 := by simp
      rw [EuclideanSpace.norm_eq (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v),
        EuclideanSpace.norm_eq (Matrix.toEuclideanLin S vJ)]
      congr 1
      rw [hcoe Pd v, Matrix.ofLp_toEuclideanLin_apply Pd v, Matrix.ofLp_toEuclideanLin_apply S vJ]
      calc (∑ i : Fin p, ‖Pd.mulVec v.ofLp i‖ ^ 2)
          = ∑ i : Fin p, (if i ∈ I then ‖φ i‖ ^ 2 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hPdentry i]
            by_cases hi : i ∈ I <;> simp [hi]
        _ = ∑ i ∈ I, ‖φ i‖ ^ 2 := hsum_ite I (fun i : Fin p => ‖φ i‖ ^ 2)
        _ = ∑ i : ↥I, ‖φ ↑i‖ ^ 2 := hsum_sub I (fun i : Fin p => ‖φ i‖ ^ 2)
        _ = ∑ i : ↥I, ‖S.mulVec vJ.ofLp i‖ ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hmvS i]
    refine le_antisymm ?_ ?_
    · show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd)‖ ≤
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
      intro v
      set vJ : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) with hvJ
      have hvJof : vJ.ofLp = fun j : ↥J => v.ofLp (j : Fin q) := WithLp.ofLp_toLp 2 _
      have h3 : ‖Matrix.toEuclideanLin S vJ‖ ≤ matOpNorm S * ‖vJ‖ := by
        rw [← hcoe S vJ]
        exact hop _ vJ
      have h2 : ‖vJ‖ ≤ ‖v‖ := by
        rw [EuclideanSpace.norm_eq vJ, EuclideanSpace.norm_eq v]
        refine Real.sqrt_le_sqrt ?_
        calc (∑ i : ↥J, ‖vJ.ofLp i‖ ^ 2)
            = ∑ i : ↥J, ‖v.ofLp (i : Fin q)‖ ^ 2 :=
              Finset.sum_congr rfl (fun i _ => by rw [hvJof])
          _ = ∑ i ∈ J, ‖v.ofLp i‖ ^ 2 :=
              (hsum_sub J (fun j : Fin q => ‖v.ofLp j‖ ^ 2)).symm
          _ ≤ ∑ i : Fin q, ‖v.ofLp i‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun j => by positivity)
      calc ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖
          = ‖Matrix.toEuclideanLin S vJ‖ := by rw [hvJ]; exact core v
        _ ≤ matOpNorm S * ‖vJ‖ := h3
        _ ≤ matOpNorm S * ‖v‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    · show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖ ≤
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd)‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
      intro w
      set u : Fin q → ℝ := fun j => if h : j ∈ J then w.ofLp ⟨j, h⟩ else 0 with hu
      set v : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u with hv
      have hvof : v.ofLp = u := WithLp.ofLp_toLp 2 u
      have hres : WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) = w := by
        have h1 : (fun j : ↥J => v.ofLp (j : Fin q)) = w.ofLp := by
          funext j
          rw [hvof]
          simp [hu, j.property]
        rw [h1, WithLp.toLp_ofLp]
      have hvnorm : ‖v‖ = ‖w‖ := by
        rw [EuclideanSpace.norm_eq v, EuclideanSpace.norm_eq w]
        congr 1
        rw [hvof]
        refine (Finset.sum_congr rfl ?_).trans (hsum_dep J (fun k : ↥J => ‖w.ofLp k‖ ^ 2))
        intro j _
        by_cases hj : j ∈ J <;> simp [hu, hj]
      have hpd : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖ ≤
          matOpNorm Pd * ‖v‖ := hop _ v
      calc ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S) w‖
          = ‖Matrix.toEuclideanLin S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))‖ := by
            rw [← hres, hcoe S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))]
        _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖ := (core v).symm
        _ ≤ matOpNorm Pd * ‖v‖ := hpd
        _ = matOpNorm Pd * ‖w‖ := by rw [hvnorm]
  · rw [hsub, if_neg h]
    have hPd0 : Pd = 0 := by
      ext i j
      rcases not_and_or.1 h with hI' | hJ'
      · have hi : i ∉ I := fun hi => hI' ⟨i, hi⟩
        simp [hPd, Matrix.zero_apply, hi]
      · have hj : j ∉ J := fun hj => hJ' ⟨j, hj⟩
        simp [hPd, Matrix.zero_apply, hj]
    rw [hPd0]
    exact hzero
  /- @proof-region region.target-node.session.2129e02038ab3f21 end -/

end
end Statlib.Imported

