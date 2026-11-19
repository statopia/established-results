import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2557444984_43260fdf_d0e1adc8

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_487749064_81c77d0c : ∀ (d : ℕ),
    (∀ (m : ℕ) (v : Fin m → ℕ), (multiIndexList v).length = ∑ j : Fin m, v j) ∧
    (∀ (n : WithTop ℕ∞) (f : (Fin d → ℝ) → ℝ),
        ContDiffOn ℝ n f (unitCube d) →
        ∀ (A : Finset (Fin d)) (e : {k : Fin d // k ∈ A} ≃ Fin A.card)
          (w : Fin A.card → ℕ),
          (((multiIndexList w).length : ℕ∞) : WithTop ℕ∞) ≤ n →
          ∀ (x : Fin d → ℝ), x ∈ unitCube d →
            (iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x)
                (fun i : Fin (multiIndexList w).length =>
                  (Pi.single ((e.symm ((multiIndexList w).get i)).1) (1 : ℝ) : Fin d → ℝ)) =
              mixedPartial d
                (fun k : Fin d => if hk : k ∈ A then w (e ⟨k, hk⟩) else 0) f x) := by
  /- @proof-region region.target-node.session.c541239b5d092e3e begin -/
  intro d
  have hsum : ∀ (m : ℕ) (v : Fin m → ℕ), (multiIndexList v).length = ∑ j : Fin m, v j := by
    intro m v
    have h1 : (multiIndexList v).length = ((List.finRange m).map v).sum := by
      simp [multiIndexList]
    have h2 : ((List.finRange m).map v).sum = ∑ j : Fin m, v j := rfl
    rw [h1, h2]
  constructor
  · exact hsum
  · intro n f hf A e w hw x hx
    set w' : Fin d → ℕ := fun k => if hk : k ∈ A then w (e ⟨k, hk⟩) else 0 with hw'def
    have hcast : ∀ (m m' : ℕ) (h : m = m') (v : Fin m → (Fin d → ℝ)),
        (iteratedFDerivWithin ℝ m f (unitCube d) x) v =
          (iteratedFDerivWithin ℝ m' f (unitCube d) x) (fun i => v (Fin.cast h.symm i)) := by
      rintro m _ rfl v
      simp
    have hlen : (multiIndexList w').length = (multiIndexList w).length := by
      have h1 : (∑ i : Fin A.card, w i) = ∑ x : {k : Fin d // k ∈ A}, w' x.val := by
        refine Fintype.sum_equiv e.symm w (fun x : {k : Fin d // k ∈ A} => w' x.val) ?_
        intro i
        have hp : (e.symm i).val ∈ A := (e.symm i).2
        show w i = w' (e.symm i).val
        simp only [hw'def, dif_pos hp]
        rw [show (⟨(e.symm i).val, hp⟩ : {k : Fin d // k ∈ A}) = e.symm i from rfl]
        simp
      have h2 : (∑ j : Fin d, w' j) = ∑ x ∈ A, w' x := by
        calc (∑ j : Fin d, w' j)
            = ∑ j ∈ (Finset.univ : Finset (Fin d)), (if j ∈ A then w' j else 0) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hja : j ∈ A
              · simp [hja]
              · simp only [hja, if_false]
                rw [hw'def]
                simp [hja]
          _ = ∑ j ∈ Finset.univ ∩ A, w' j := Finset.sum_ite_mem _ _ _
          _ = ∑ j ∈ A, w' j := by simp
      rw [hsum d w', hsum A.card w]
      calc (∑ j : Fin d, w' j) = ∑ x ∈ A, w' x := h2
        _ = ∑ x ∈ A.attach, w' x.val := (Finset.sum_attach A w').symm
        _ = ∑ x : {k : Fin d // k ∈ A}, w' x.val := by rw [← Finset.univ_eq_attach]
        _ = ∑ i : Fin A.card, w i := h1.symm
    have hperm : (List.ofFn (fun i : Fin (multiIndexList w).length =>
          (e.symm ((multiIndexList w).get i)).1)).Perm
        (List.ofFn (fun i : Fin (multiIndexList w).length =>
          (multiIndexList w').get (Fin.cast hlen.symm i))) := by
      have hmap : (multiIndexList w).map (fun i => (e.symm i).1)
          = (List.finRange A.card).flatMap
              (fun i => List.replicate (w i) ((e.symm i).1)) := by
        simp only [multiIndexList]
        rw [List.map_flatMap]
        simp only [List.map_replicate]
      have hcount1 : ∀ a : Fin d,
          List.count a ((multiIndexList w).map (fun i => (e.symm i).1)) = w' a := by
        intro a
        rw [hmap, List.count_flatMap]
        show (∑ i : Fin A.card,
            List.count a (List.replicate (w i) ((e.symm i).1))) = w' a
        simp only [List.count_replicate]
        by_cases ha : a ∈ A
        · have hre : (∑ i : Fin A.card,
              (if ((e.symm i).1 == a) = true then w i else 0))
              = ∑ x : {k : Fin d // k ∈ A},
                  (if (x.val == a) = true then w' x.val else 0) := by
            refine Fintype.sum_equiv e.symm
              (fun i : Fin A.card => (if ((e.symm i).1 == a) = true then w i else 0))
              (fun x : {k : Fin d // k ∈ A} =>
                (if (x.val == a) = true then w' x.val else 0)) ?_
            intro i
            have hp : (e.symm i).val ∈ A := (e.symm i).2
            have hwi : w i = w' (e.symm i).val := by
              simp only [hw'def, dif_pos hp]
              rw [show (⟨(e.symm i).val, hp⟩ : {k : Fin d // k ∈ A}) = e.symm i from rfl]
              simp
            simp only [hwi]
          rw [hre]
          have hstep : (∑ x : {k : Fin d // k ∈ A},
              (if (x.val == a) = true then w' x.val else 0))
              = ∑ x : {k : Fin d // k ∈ A},
                  (if x = ⟨a, ha⟩ then w' x.val else 0) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            by_cases hx : x = ⟨a, ha⟩
            · have hc : ((x.val == a) = true) := by rw [hx]; simp
              rw [if_pos hc, if_pos hx]
            · have hc : ¬ ((x.val == a) = true) :=
                fun h => hx (Subtype.ext (by simpa using h))
              rw [if_neg hc, if_neg hx]
          rw [hstep, Finset.sum_ite_eq']
          simp
        · have hzero : ∀ i : Fin A.card,
              (if ((e.symm i).1 == a) = true then w i else 0) = 0 := by
            intro i
            have hne : (e.symm i).1 ≠ a := fun h => ha (h ▸ (e.symm i).2)
            rw [if_neg (by simpa using hne)]
          rw [Finset.sum_eq_zero (fun i _ => hzero i)]
          simp [hw'def, ha]
      have hcount2 : ∀ a : Fin d, List.count a (multiIndexList w') = w' a := by
        intro a
        simp only [multiIndexList]
        rw [List.count_flatMap]
        show (∑ j : Fin d, List.count a (List.replicate (w' j) j)) = w' a
        simp only [List.count_replicate]
        simpa using Finset.sum_ite_eq' (Finset.univ : Finset (Fin d)) a w'
      have hpermA : ((multiIndexList w).map (fun i => (e.symm i).1)).Perm
          (multiIndexList w') := by
        rw [List.perm_iff_count]
        intro a
        rw [hcount1 a, hcount2 a]
      have hcastOfn : ∀ (n : ℕ) (l : List (Fin d)) (h : l.length = n),
          List.ofFn (fun i : Fin n => l.get (Fin.cast h.symm i)) = l := by
        intro n l h
        cases h
        simpa using List.ofFn_get l
      have hofn2 : List.ofFn (fun i : Fin (multiIndexList w).length =>
          (multiIndexList w').get (Fin.cast hlen.symm i)) = multiIndexList w' :=
        hcastOfn (multiIndexList w).length (multiIndexList w') hlen
      have hofn1 : List.ofFn (fun i : Fin (multiIndexList w).length =>
          (e.symm ((multiIndexList w).get i)).1)
          = (multiIndexList w).map (fun i => (e.symm i).1) := by
        have h := hcastOfn (multiIndexList w).length
          ((multiIndexList w).map (fun i => (e.symm i).1)) (by rw [List.length_map])
        rw [← h]
        congr 1
        funext i
        simp [List.getElem_map, List.get]
      rw [hofn1, hofn2]
      exact hpermA
    have hkey := statopia_math_node_2557444984_43260fdf d (multiIndexList w).length f x
      (hf.of_le hw) hx
      (fun i => (e.symm ((multiIndexList w).get i)).1)
      (fun i => (multiIndexList w').get (Fin.cast hlen.symm i)) hperm
    unfold mixedPartial
    rw [hcast (multiIndexList w').length (multiIndexList w).length hlen]
    exact hkey
  /- @proof-region region.target-node.session.c541239b5d092e3e end -/

end

end Statlib.Imported

