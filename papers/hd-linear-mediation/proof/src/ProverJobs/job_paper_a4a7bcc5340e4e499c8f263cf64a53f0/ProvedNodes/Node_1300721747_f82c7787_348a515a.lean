import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem measurable_ordered_hermitian_diagonal_f82c7787 : ∀ (p : ℕ),
    Measurable (fun A : {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian} =>
      Matrix.diagonal (fun i : Fin p =>
        A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm (Fin.rev i)))) := by
  /- @proof-region region.target-node.session.28860f62b1e667f5 begin -/
  classical
  intro p
  let S : Set (Fin (Fintype.card (Fin p)) → ℝ) := {d | Antitone d}
  let E (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) : ℝ :=
    ((Matrix.scalar (Fin p) (k : ℝ)) - A).det
  let D (d : Fin (Fintype.card (Fin p)) → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal (fun i => d (Fin.cast (Fintype.card_fin p).symm i))
  have hE : Continuous E := by
    unfold E
    fun_prop
  have hD : Continuous D := by
    unfold D
    fun_prop
  have hS : MeasurableSet S := by
    have hs : S = ⋂ (i : Fin (Fintype.card (Fin p))) (j : Fin (Fintype.card (Fin p)))
        (_ : i ≤ j), {d : Fin (Fintype.card (Fin p)) → ℝ | d j ≤ d i} := by
      ext d
      simp [S, Antitone]
    rw [hs]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hpoly {A B : Matrix (Fin p) (Fin p) ℝ} (h : E A = E B) :
      A.charpoly = B.charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨k, rfl⟩
    change Polynomial.eval (k : ℝ) A.charpoly = Polynomial.eval (k : ℝ) B.charpoly
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    exact congrFun h k
  have hDpoly (d : Fin (Fintype.card (Fin p)) → ℝ) :
      (D d).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
    dsimp only [D]
    rw [Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv _ _
      (fun _ => rfl)
  have hroots (d : Fin (Fintype.card (Fin p)) → ℝ) :
      (D d).charpoly.roots = (List.ofFn d : Multiset ℝ) := by
    have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin p)))).val =
        (List.finRange (Fintype.card (Fin p)) : Multiset _) := by
      exact Finset.val_univ_fin _
    have hf : (List.ofFn d : Multiset ℝ) = Multiset.map d Finset.univ.val := by
      rw [hu, List.ofFn_eq_map]
      rfl
    rw [hDpoly, Finset.prod_eq_multiset_prod, hf]
    simpa only [Multiset.map_map, Function.comp_def] using
      Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
  have hED : Set.InjOn (E ∘ D) S := by
    intro d hd e he h
    have hp : (D d).charpoly = (D e).charpoly := hpoly h
    have hr : (List.ofFn d : Multiset ℝ) = (List.ofFn e : Multiset ℝ) := by
      rw [← hroots d, ← hroots e, hp]
    have hs (v : Fin (Fintype.card (Fin p)) → ℝ) (hv : Antitone v) :
        (List.ofFn v : Multiset ℝ).sort (· ≥ ·) = List.ofFn v := by
      rw [Multiset.coe_sort]
      refine List.mergeSort_eq_self _ (List.pairwise_ofFn.mpr ?_)
      intro i j hij
      exact hv hij.le
    apply List.ofFn_injective
    rw [← hs d hd, ← hs e he, hr]
  have hemb : MeasurableEmbedding (S.restrict (E ∘ D)) :=
    ((hE.comp hD).continuousOn).measurableEmbedding hS hED
  let eig (A : {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian}) : S :=
    ⟨A.property.eigenvalues₀, A.property.eigenvalues₀_antitone⟩
  have hcomp : (S.restrict (E ∘ D)) ∘ eig = E ∘ Subtype.val := by
    funext A k
    change E (D A.property.eigenvalues₀) k = E A.val k
    have hp : (D A.property.eigenvalues₀).charpoly = A.val.charpoly := by
      rw [hDpoly, A.property.charpoly_eq]
      symm
      exact Fintype.prod_equiv
        (Fintype.equivOfCardEq (show Fintype.card (Fin (Fintype.card (Fin p))) =
          Fintype.card (Fin p) from Fintype.card_fin _)).symm _ _ (by
        intro i
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        rfl)
    simp only [E, ← Matrix.eval_charpoly, hp]
  have heig : Measurable eig := by
    apply hemb.measurable_comp_iff.mp
    rw [hcomp]
    exact hE.measurable.comp measurable_subtype_coe
  have hrev : Continuous (fun d : Fin (Fintype.card (Fin p)) → ℝ =>
      Matrix.diagonal (fun i : Fin p => d (Fin.cast (Fintype.card_fin p).symm (Fin.rev i)))) := by
    fun_prop
  exact hrev.measurable.comp heig.subtype_coe
  /- @proof-region region.target-node.session.28860f62b1e667f5 end -/

end Statlib.Imported

