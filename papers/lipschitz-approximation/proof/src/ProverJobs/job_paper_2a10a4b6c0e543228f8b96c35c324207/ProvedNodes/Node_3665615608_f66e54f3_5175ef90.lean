import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_3665615608_f66e54f3 : ∀ {d : ℕ} (ι : Fin d → Type)
    [inst : ∀ k, Fintype (ι k)] [inst2 : ∀ k, DecidableEq (ι k)]
    (A : Finset (Fin d)) (C : (k : Fin d) → ι k → ℝ → ℝ) (Dd : (k : Fin d) → ι k → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
    (((List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => fun (z : Fin d → ℝ) =>
          ∑ v : ι k, C k v (z k) * h (Function.update z k (Dd k v))) f) x)
      = ((((List.finRange d).filter (fun k => decide (k ∉ A))).foldl
          (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => fun (z : Fin d → ℝ) =>
            ∑ v : ι k, C k v (z k) * h (Function.update z k (Dd k v)))
          (((List.finRange d).filter (fun k => decide (k ∈ A))).foldl
            (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => fun (z : Fin d → ℝ) =>
              ∑ v : ι k, C k v (z k) * h (Function.update z k (Dd k v))) f)) x) := by
  /- @proof-region region.target-node.session.937866c5daa7bdeb begin -/
  intro d ι inst inst2 A C Dd f x
  set step : ((Fin d → ℝ) → ℝ) → Fin d → ((Fin d → ℝ) → ℝ) :=
    fun h k z => ∑ v : ι k, C k v (z k) * h (Function.update z k (Dd k v)) with hstep
  have hcomm : ∀ (a b : Fin d) (g : (Fin d → ℝ) → ℝ), a ≠ b →
      step (step g a) b = step (step g b) a := by
    intro a b g hab
    have hba : b ≠ a := fun h => hab h.symm
    funext z
    have e1 : ∀ (u : ℝ), (Function.update z a u) b = z b := by
      intro u
      simp [Function.update, hba]
    have e2 : ∀ (u : ℝ), (Function.update z b u) a = z a := by
      intro u
      simp [Function.update, hab]
    have e3 : ∀ (u w : ℝ), Function.update (Function.update z a u) b w
        = Function.update (Function.update z b w) a u := by
      intro u w
      funext j
      by_cases hja : j = a
      · rw [hja]
        simp [Function.update, hab]
      · by_cases hjb : j = b
        · rw [hjb]
          simp [Function.update, hba]
        · simp [Function.update, hja, hjb]
    calc step (step g a) b z
        = ∑ v : ι b, ∑ w : ι a, C b v (z b) *
            (C a w (z a) * g (Function.update (Function.update z b (Dd b v)) a (Dd a w))) := by
          simp only [hstep, e2, Finset.mul_sum]
      _ = ∑ w : ι a, ∑ v : ι b, C a w (z a) *
            (C b v (z b) * g (Function.update (Function.update z b (Dd b v)) a (Dd a w))) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun v _ => by ring)
      _ = step (step g b) a z := by
          simp only [hstep, e1, e3, Finset.mul_sum]
  have hfoldF : ∀ (l : List (Fin d)) (p : Fin d → Bool) (a : Fin d),
      (∀ b ∈ l, b ≠ a) → ∀ g,
      (l.filter p).foldl step (step g a) = step ((l.filter p).foldl step g) a := by
    intro l
    induction l with
    | nil =>
      intro p a _ g
      rfl
    | cons c l ih =>
      intro p a hne g
      have hc : c ≠ a := hne c (by simp)
      have hl : ∀ b ∈ l, b ≠ a := fun b hb => hne b (by simp [hb])
      cases hpc : p c with
      | false =>
        have hf : (c :: l).filter p = l.filter p := by simp [List.filter, hpc]
        rw [hf]
        exact ih p a hl g
      | true =>
        have hf : (c :: l).filter p = c :: l.filter p := by simp [List.filter, hpc]
        rw [hf, List.foldl_cons, hcomm a c g (fun h => hc h.symm)]
        exact ih p a hl (step g c)
  have key : ∀ (L : List (Fin d)), L.Nodup → ∀ g,
      L.foldl step g
        = (L.filter (fun k => decide (k ∉ A))).foldl step
            ((L.filter (fun k => decide (k ∈ A))).foldl step g) := by
    intro L
    induction L with
    | nil =>
      intro _ g
      rfl
    | cons a l ih =>
      intro hnod g
      obtain ⟨hal, hnl⟩ := List.nodup_cons.mp hnod
      rw [List.foldl_cons]
      by_cases ha : a ∈ A
      · have hp : decide (a ∈ A) = true := by simp [ha]
        have hn : decide (a ∉ A) = false := by simp [ha]
        have h1 : (a :: l).filter (fun k : Fin d => decide (k ∈ A))
            = a :: l.filter (fun k : Fin d => decide (k ∈ A)) := by simp [List.filter, hp]
        have h2 : (a :: l).filter (fun k : Fin d => decide (k ∉ A))
            = l.filter (fun k : Fin d => decide (k ∉ A)) := by simp [List.filter, hn]
        rw [h1, h2, List.foldl_cons]
        exact ih hnl (step g a)
      · have hp : decide (a ∈ A) = false := by simp [ha]
        have hn : decide (a ∉ A) = true := by simp [ha]
        have h1 : (a :: l).filter (fun k : Fin d => decide (k ∈ A))
            = l.filter (fun k : Fin d => decide (k ∈ A)) := by simp [List.filter, hp]
        have h2 : (a :: l).filter (fun k : Fin d => decide (k ∉ A))
            = a :: l.filter (fun k : Fin d => decide (k ∉ A)) := by simp [List.filter, hn]
        rw [h1, h2, List.foldl_cons, ih hnl (step g a)]
        rw [hfoldF l (fun k : Fin d => decide (k ∈ A)) a
          (fun b hb hba => hal (hba ▸ hb)) g]
  simpa using congrFun (key (List.finRange d) (List.nodup_finRange d) f) x
  /- @proof-region region.target-node.session.937866c5daa7bdeb end -/

end

end Statlib.Imported

