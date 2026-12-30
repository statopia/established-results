import Lean
import ProverJobs.job_paper_f960fd04eb7242c796c2f83f798bf670.Vocabulary
import ProverJobs.job_paper_f960fd04eb7242c796c2f83f798bf670.Base

namespace PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.Statlib.HighDim.MatrixAnalysis (frobeniusNorm)

set_option autoImplicit false in
theorem orthogonal_column_completion_ae88c62c : ∀ {d k : ℕ}
    (V : Matrix (Fin d) (Fin k) ℝ) (hV : V.transpose * V = 1),
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (e : Fin k ↪ Fin d),
      Q * Q.transpose = 1 ∧ ∀ (i : Fin d) (j : Fin k), Q i (e j) = V i j := by
  /- @proof-region region.target-node.session.e5c131104b6274c4 begin -/
  intro d k V hV
  classical
  let v : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun j => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => V i j)
  have gram (j l : Fin k) : inner ℝ (v j) (v l) = (V.transpose * V) j l := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i : Fin d, V i l * star (V i j)) = ∑ i : Fin d, V i j * V i l
    simp [mul_comm]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j l
    rw [gram, hV]
    simp [Matrix.one_apply]
  have hcard : k ≤ d := by
    simpa [finrank_euclideanSpace_fin] using hv.linearIndependent.fintype_card_le_finrank
  let e : Fin k ↪ Fin d := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩,
    fun _ _ h => Fin.ext (congrArg (fun i : Fin d => i.val) h)⟩
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun i =>
    if h : i ∈ Set.range e then v (Classical.choose h) else 0
  have hw (j : Fin k) : w (e j) = v j := by
    have h : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [w]
    rw [dif_pos h, e.injective (Classical.choose_spec h)]
  have hwr : Orthonormal ℝ ((Set.range e).restrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨j, rfl⟩⟩ ⟨_, ⟨l, rfl⟩⟩
    change inner ℝ (w (e j)) (w (e l)) = if _ then 1 else 0
    rw [hw, hw, orthonormal_iff_ite.mp hv]
    congr 1
    exact propext ⟨fun h => Subtype.ext (congrArg e h),
      fun h => e.injective (congrArg Subtype.val h)⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin]) hwr
  let Q : Matrix (Fin d) (Fin d) ℝ := fun i j => (b j).ofLp i
  have hQt : Q.transpose * Q = 1 := by
    ext j l
    have h := orthonormal_iff_ite.mp b.orthonormal j l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct, mul_comm] using h
  have hentries (i : Fin d) (j : Fin k) : Q i (e j) = V i j := by
    change (b (e j)).ofLp i = V i j
    rw [hb (e j) ⟨j, rfl⟩, hw]
    rfl
  exact ⟨Q, e, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hQt, hentries⟩
  /- @proof-region region.target-node.session.e5c131104b6274c4 end -/

end Statlib.Imported

