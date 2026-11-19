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
theorem statopia_math_node_731782076_b233da19 : ∀ (m : ℕ) (hm : 1 ≤ m) (p : Fin m → ℕ) (q : ℕ)
    (A : (j : Fin m) → Matrix (Fin (p j)) (Fin q) ℝ)
    (I : Finset (Fin (∑ j : Fin m, p j))) (J : Finset (Fin q)),
    submatrixNorm
        (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin q) =>
          A ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
            ((finSigmaFinEquiv (m := m) (n := p)).symm r).2 c)
        I J
          ≤ Real.sqrt (m : ℝ) * ⨆ j : Fin m,
                submatrixNorm (A j)
                  (Finset.univ.filter (fun t : Fin (p j) =>
                    (finSigmaFinEquiv (m := m) (n := p)
                      (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
                  J := by
  /- @proof-region region.target-node.session.1ce5b0e89b912db8 begin -/
  intro m hm p q A I J
  set ee := finSigmaFinEquiv (m := m) (n := p) with hee
  set W : Matrix (Fin (∑ j : Fin m, p j)) (Fin q) ℝ :=
    (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin q) => A (ee.symm r).1 (ee.symm r).2 c) with hW
  by_cases hIJ : I.Nonempty ∧ J.Nonempty
  · obtain ⟨hI, hJ⟩ := hIJ
    rw [submatrixNorm, if_pos ⟨hI, hJ⟩]
    set C : ℝ := ⨆ j : Fin m,
      submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J with hCdef
    have hterm : ∀ j : Fin m,
        0 ≤ submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J := by
      intro j
      rw [submatrixNorm]
      split_ifs
      · unfold matOpNorm
        positivity
      · exact le_refl 0
    have hCnn : 0 ≤ C := by
      rw [hCdef]
      exact Real.iSup_nonneg hterm
    have hleC : ∀ j : Fin m,
        submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ≤ C := by
      intro j
      rw [hCdef]
      exact le_csSup (Finite.bddAbove_range _) (Set.mem_range_self j)
    set M : Matrix ↥I ↥J ℝ := (fun (i : ↥I) (j : ↥J) => W ↑i ↑j) with hM
    have hbound : ∀ x : EuclideanSpace ℝ ↥J,
        ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (m : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
      intro x
      have hdecomp : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤
          ∑ j : Fin m,
            submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2
              * ‖x‖ ^ 2 := by
        set v := Matrix.toEuclideanLin M x with hv
        let S : Finset (Σ j : Fin m, Fin (p j)) :=
          (Finset.univ : Finset (Fin m)).sigma (fun j => Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))
        have hmem : ∀ s : (Σ j : Fin m, Fin (p j)), s ∈ S ↔ ee s ∈ I := by
          intro s
          simp [S, Finset.mem_sigma]
        let iI : ↥S → ↥I := fun s => ⟨ee s.1, (hmem s.1).mp s.2⟩
        let iS : (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))) → ↥S :=
          fun u => ⟨⟨u.1, u.2.1⟩, (hmem ⟨u.1, u.2.1⟩).mpr (Finset.mem_filter.mp u.2.2).2⟩
        let tI : ↥I → ↥S :=
          fun r => ⟨ee.symm r.1, (hmem (ee.symm r.1)).mpr (by
            rw [Equiv.apply_symm_apply]
            exact r.2)⟩
        let tS : ↥S → (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))) :=
          fun s => ⟨s.1.1, ⟨s.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem s.1).mp s.2⟩⟩⟩
        have hiI : ∀ s : ↥S, tI (iI s) = s := fun s => Subtype.ext (by simp [tI, iI])
        have hiE : ∀ r : ↥I, iI (tI r) = r := fun r => Subtype.ext (by simp [tI, iI])
        have hiS : ∀ s : ↥S, iS (tS s) = s := fun s => Subtype.ext rfl
        have hiS' : ∀ u : (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))),
            tS (iS u) = u := fun u => rfl
        let eIS : ↥I ≃ (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))) :=
          { toFun := fun r => tS (tI r)
            invFun := fun u => iI (iS u)
            left_inv := fun r => by
              show iI (iS (tS (tI r))) = r
              rw [hiS, hiE]
            right_inv := fun u => by
              show tS (tI (iI (iS u))) = u
              rw [hiI, hiS'] }
        have h2 : (∑ r : ↥I, ‖v.ofLp r‖ ^ 2)
            = ∑ j : Fin m, ∑ t : ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)),
                ‖v.ofLp ⟨ee ⟨j, t.1⟩, (Finset.mem_filter.mp t.2).2⟩‖ ^ 2 := by
          have hbij : (∑ r : ↥I, ‖v.ofLp r‖ ^ 2)
              = ∑ u : (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))),
                  ‖v.ofLp (iI (iS u))‖ ^ 2 :=
            Fintype.sum_equiv eIS
              (fun r => ‖v.ofLp r‖ ^ 2) (fun u => ‖v.ofLp (iI (iS u))‖ ^ 2)
              (fun r => by
                have h : iI (iS (eIS r)) = r := by
                  rw [show eIS r = tS (tI r) from rfl, hiS, hiE]
                show ‖v.ofLp r‖ ^ 2 = ‖v.ofLp (iI (iS (eIS r)))‖ ^ 2
                rw [h])
          rw [hbij]
          have huniv : (Finset.univ : Finset (Σ j : Fin m, ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))))
              = (Finset.univ : Finset (Fin m)).sigma
                  (fun j => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)))) := by
            ext s
            simp [Finset.mem_sigma]
          rw [huniv, Finset.sum_sigma]
        have h3 : ∀ j : Fin m,
            (∑ t : ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)),
              ‖v.ofLp ⟨ee ⟨j, t.1⟩, (Finset.mem_filter.mp t.2).2⟩‖ ^ 2)
              ≤ submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2
                * ‖x‖ ^ 2 := by
          intro j
          set B : Matrix ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) ↥J ℝ :=
            (fun i c => A j i.1 c) with hB
          have hrow : ∀ (t : ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I))),
              v.ofLp ⟨ee ⟨j, t.1⟩, (Finset.mem_filter.mp t.2).2⟩ = B.mulVec x.ofLp t := by
            intro t
            rw [hv, Matrix.ofLp_toEuclideanLin_apply]
            simp only [Matrix.mulVec, hM, hW, hB]
            rw [show ee.symm (ee (⟨j, t.1⟩ : Sigma fun i : Fin m => Fin (p i))) = ⟨j, t.1⟩ from
              Equiv.symm_apply_apply ee ⟨j, t.1⟩]
          by_cases hne : (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)).Nonempty
          · have hsub : submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J
                = matOpNorm B := by
              rw [submatrixNorm, if_pos ⟨hne, hJ⟩]
            have hsum2 : (∑ t : ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)),
                ‖v.ofLp ⟨ee ⟨j, t.1⟩, (Finset.mem_filter.mp t.2).2⟩‖ ^ 2)
                = ‖Matrix.toEuclideanLin B x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [hrow t, Matrix.ofLp_toEuclideanLin_apply]
            rw [hsub, hsum2]
            have hBd : ‖Matrix.toEuclideanLin B x‖ ≤ matOpNorm B * ‖x‖ := by
              have h := ContinuousLinearMap.le_opNorm
                (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x
              simpa [matOpNorm, LinearMap.coe_toContinuousLinearMap'] using h
            have hann : (0 : ℝ) ≤ ‖Matrix.toEuclideanLin B x‖ := norm_nonneg _
            have h1 := mul_le_mul hBd hBd hann (le_trans hann hBd)
            nlinarith [h1]
          · have hsub : submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J = 0 := by
              rw [submatrixNorm, if_neg (by rintro ⟨h1, -⟩; exact hne h1)]
            rw [hsub]
            haveI : IsEmpty ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) :=
              ⟨fun t => hne ⟨t.1, t.2⟩⟩
            simp
        calc ‖v‖ ^ 2
            = ∑ r : ↥I, ‖v.ofLp r‖ ^ 2 := EuclideanSpace.norm_sq_eq v
          _ = ∑ j : Fin m, ∑ t : ↥(Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)),
                ‖v.ofLp ⟨ee ⟨j, t.1⟩, (Finset.mem_filter.mp t.2).2⟩‖ ^ 2 := h2
          _ ≤ ∑ j : Fin m,
                submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2
                  * ‖x‖ ^ 2 := Finset.sum_le_sum (fun j _ => h3 j)
      have hmaxle : ∑ j : Fin m,
            submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2
              * ‖x‖ ^ 2 ≤ (m : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
        calc ∑ j : Fin m,
              submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2
                * ‖x‖ ^ 2
            ≤ ∑ j : Fin m, C ^ 2 * ‖x‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              have hCs : submatrixNorm (A j) (Finset.univ.filter (fun t : Fin (p j) => ee ⟨j, t⟩ ∈ I)) J ^ 2 ≤ C ^ 2 := by
                nlinarith [hterm j, hleC j, hCnn]
              exact mul_le_mul_of_nonneg_right hCs (sq_nonneg ‖x‖)
          _ = (m : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
              rw [Finset.sum_const]
              have hc : (Finset.univ : Finset (Fin m)).card = m := by simp
              rw [hc, nsmul_eq_mul]
              ring
      exact le_trans hdecomp hmaxle
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg (m : ℝ)) hCnn)
    intro x
    show ‖Matrix.toEuclideanLin M x‖ ≤ (Real.sqrt (m : ℝ) * C) * ‖x‖
    have hsq : (Real.sqrt (m : ℝ) * C * ‖x‖) ^ 2 = (m : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))]
    calc ‖Matrix.toEuclideanLin M x‖
        = Real.sqrt (‖Matrix.toEuclideanLin M x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (m : ℝ) * C * ‖x‖) ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [hsq]
            exact hbound x
      _ = (Real.sqrt (m : ℝ) * C) * ‖x‖ :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCnn) (norm_nonneg _))
  · rw [submatrixNorm, if_neg hIJ]
    refine mul_nonneg (Real.sqrt_nonneg (m : ℝ)) ?_
    refine Real.iSup_nonneg (fun j => ?_)
    rw [submatrixNorm]
    split_ifs
    · unfold matOpNorm
      positivity
    · exact le_refl 0
  /- @proof-region region.target-node.session.1ce5b0e89b912db8 end -/

end
end Statlib.Imported

