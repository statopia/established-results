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
theorem statopia_math_node_954917466_e2d97fba : ∀ {d : ℕ} (ι : Fin d → Type) [inst : ∀ k, Fintype (ι k)] [inst2 : ∀ k, DecidableEq (ι k)]
    (dflt : (k : Fin d) → ι k)
    (c : (k : Fin d) → ι k → ℝ → ℝ)
    (dd : (k : Fin d) → ι k → ℝ)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (n : List (Fin d)) (hn : n.Nodup),
    (n.foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          fun (z : Fin d → ℝ) => ∑ v : ι k, c k v (z k) * h (Function.update z k (dd k v)))
        g) y
      = ∑ χ : (k : Fin d) → ι k,
          (if (∀ k : Fin d, k ∉ n → χ k = dflt k) then
            (∏ k ∈ n.toFinset, c k (χ k) (y k)) *
              g (fun j : Fin d => if j ∈ n.toFinset then dd j (χ j) else y j)
          else 0) := by
  /- @proof-region region.target-node.session.0e6b027e618b07ce begin -/
  intro d ι inst inst2 dflt c dd g y n hn
  have key : ∀ (n : List (Fin d)), n.Nodup →
      ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (n.foldl
          (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
            fun (z : Fin d → ℝ) => ∑ v : ι k, c k v (z k) * h (Function.update z k (dd k v)))
          g) y
        = ∑ χ : (k : Fin d) → ι k,
            (if (∀ k : Fin d, k ∉ n → χ k = dflt k) then
              (∏ k ∈ n.toFinset, c k (χ k) (y k)) *
                g (fun j : Fin d => if j ∈ n.toFinset then dd j (χ j) else y j)
            else 0) := by
    intro n
    induction n with
    | nil =>
      intro _ g y
      have h1 : (∑ χ : (k : Fin d) → ι k,
            (if (∀ k : Fin d, k ∉ ([] : List (Fin d)) → χ k = dflt k) then
              (∏ k ∈ ([] : List (Fin d)).toFinset, c k (χ k) (y k)) *
                g (fun j : Fin d => if j ∈ ([] : List (Fin d)).toFinset then dd j (χ j) else y j)
            else 0))
          = ∑ χ : (k : Fin d) → ι k, (if (∀ k : Fin d, χ k = dflt k) then g y else 0) := by
        refine Finset.sum_congr rfl ?_
        intro χ _
        simp
      have h2 : (∑ χ : (k : Fin d) → ι k, (if (∀ k : Fin d, χ k = dflt k) then g y else 0)) = g y := by
        have h := Finset.sum_eq_single
          (s := (Finset.univ : Finset ((k : Fin d) → ι k)))
          (f := fun χ : (k : Fin d) → ι k => (if (∀ k : Fin d, χ k = dflt k) then g y else 0))
          dflt
          (by
            intro b _ hb
            have hb' : ¬ (∀ k : Fin d, b k = dflt k) := fun h => hb (funext h)
            simp [hb'])
          (by
            intro hmem
            exact absurd (Finset.mem_univ dflt) hmem)
        simpa using h
      rw [h1, h2]
      rfl
    | cons k rest ih =>
      intro hn g y
      have hk : k ∉ rest := (List.nodup_cons.mp hn).1
      have hrest : rest.Nodup := (List.nodup_cons.mp hn).2
      have hkF : k ∉ rest.toFinset := by simpa using hk
      rw [show
        (List.foldl
            (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
              fun (z : Fin d → ℝ) => ∑ v : ι k, c k v (z k) * h (Function.update z k (dd k v)))
            g (k :: rest)) y
        = (List.foldl
            (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
              fun (z : Fin d → ℝ) => ∑ v : ι k, c k v (z k) * h (Function.update z k (dd k v)))
            (fun (z : Fin d → ℝ) => ∑ v : ι k, c k v (z k) * g (Function.update z k (dd k v))) rest) y
        from rfl, ih hrest _ y]
      simp only []
      set GB : ((k : Fin d) → ι k) → ι k → ℝ := fun χ v =>
        (if (∀ k' : Fin d, k' ∉ rest → χ k' = dflt k') then
          (∏ k' ∈ rest.toFinset, c k' (χ k') (y k')) *
            (c k v (y k) * g (Function.update (fun j : Fin d => if j ∈ rest.toFinset then dd j (χ j) else y j) k (dd k v)))
        else 0) with hGB
      have hpt : ∀ χ : (k : Fin d) → ι k,
          (fun j : Fin d => if j ∈ rest.toFinset then dd j (χ j) else y j) k = y k := by
        intro χ
        simp [hkF]
      have hA : (∑ χ : (k : Fin d) → ι k,
            (if (∀ k' : Fin d, k' ∉ rest → χ k' = dflt k') then
              (∏ k' ∈ rest.toFinset, c k' (χ k') (y k')) *
                (∑ v : ι k, c k v ((fun j : Fin d => if j ∈ rest.toFinset then dd j (χ j) else y j) k) *
                  g (Function.update (fun j : Fin d => if j ∈ rest.toFinset then dd j (χ j) else y j) k (dd k v)))
            else 0))
          = ∑ χ : (k : Fin d) → ι k, (if χ k = dflt k then ∑ v : ι k, GB χ v else 0) := by
        refine Finset.sum_congr rfl ?_
        intro χ _
        by_cases hc : (∀ k' : Fin d, k' ∉ rest → χ k' = dflt k')
        · have hχk : χ k = dflt k := hc k hk
          rw [if_pos hc, if_pos hχk, hpt χ, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro v _
          simp only [hGB, if_pos hc]
        · rw [if_neg hc]
          by_cases hχk : χ k = dflt k
          · simp [hχk, hGB, if_neg hc]
          · simp [hχk]
      have upd1 : ∀ (a : (k : Fin d) → ι k) (v : ι k), Function.update a k v k = v := by
        intro a v
        simp
      have upd2 : ∀ (a : (k : Fin d) → ι k) (v : ι k) (j : Fin d),
          j ≠ k → Function.update a k v j = a j := by
        intro a v j hj
        simp [hj]
      have upd3 : ∀ (a : (k : Fin d) → ι k) (v : ι k),
          a k = dflt k → Function.update (Function.update a k v) k (dflt k) = a := by
        intro a v ha
        funext j
        by_cases hj : j = k
        · subst hj
          simp [ha]
        · rw [upd2 (Function.update a k v) (dflt k) j hj, upd2 a v j hj]
      have upd4 : ∀ (χ : (k : Fin d) → ι k),
          Function.update (Function.update χ k (dflt k)) k (χ k) = χ := by
        intro χ
        funext j
        by_cases hj : j = k
        · subst hj
          simp
        · rw [upd2 (Function.update χ k (dflt k)) (χ k) j hj, upd2 χ (dflt k) j hj]
      have reindex : ∀ (G : ((k : Fin d) → ι k) → ι k → ℝ),
          (∑ χ : (k : Fin d) → ι k, (if χ k = dflt k then ∑ v : ι k, G χ v else 0))
            = ∑ χ : (k : Fin d) → ι k, G (Function.update χ k (dflt k)) (χ k) := by
        intro G
        have step1 : (∑ χ : (k : Fin d) → ι k, (if χ k = dflt k then ∑ v : ι k, G χ v else 0))
            = ∑ χ : (k : Fin d) → ι k, ∑ v : ι k, (if χ k = dflt k then G χ v else 0) := by
          refine Finset.sum_congr rfl ?_
          intro χ _
          by_cases hc : χ k = dflt k
          · simp [hc]
          · simp [hc]
        rw [step1, ← Finset.sum_product (Finset.univ : Finset ((k : Fin d) → ι k))
          (Finset.univ : Finset (ι k))
          (fun p : ((k : Fin d) → ι k) × ι k => (if p.1 k = dflt k then G p.1 p.2 else 0))]
        rw [← Finset.sum_filter (p := fun p : ((k : Fin d) → ι k) × ι k => p.1 k = dflt k)
          (f := fun p : ((k : Fin d) → ι k) × ι k => G p.1 p.2)]
        refine Finset.sum_nbij'
          (fun p : ((k : Fin d) → ι k) × ι k => Function.update p.1 k p.2)
          (fun χ : (k : Fin d) → ι k => (Function.update χ k (dflt k), χ k)) ?_ ?_ ?_ ?_ ?_
        · intro p _
          exact Finset.mem_univ _
        · intro χ _
          simp
        · intro p hp
          simp at hp
          simp only [upd3 p.1 p.2 hp, upd1 p.1 p.2]
        · intro χ _
          exact upd4 χ
        · intro p hp
          simp at hp
          simp only [upd3 p.1 p.2 hp, upd1 p.1 p.2]
      have hfun : ∀ (χ : (k : Fin d) → ι k),
          Function.update (fun j : Fin d => if j ∈ rest.toFinset then dd j (Function.update χ k (dflt k) j) else y j) k (dd k (χ k))
            = fun j : Fin d => if j ∈ (k :: rest).toFinset then dd j (χ j) else y j := by
        intro χ
        funext j
        by_cases hj : j = k
        · subst hj
          simp [Function.update_apply, List.toFinset_cons]
        · simp [Function.update_apply, hj, List.toFinset_cons, Finset.mem_insert]
      rw [hA, reindex GB]
      refine Finset.sum_congr rfl ?_
      intro χ _
      simp only [hGB]
      rw [hfun χ]
      by_cases hc : (∀ k' : Fin d, k' ∉ (k :: rest) → χ k' = dflt k')
      · have hcondL : (∀ k' : Fin d, k' ∉ rest → Function.update χ k (dflt k) k' = dflt k') := by
          intro k' hk'
          by_cases hk'k : k' = k
          · rw [hk'k]
            exact upd1 χ (dflt k)
          · rw [upd2 χ (dflt k) k' hk'k]
            exact hc k' (by
              intro hmem
              exact hk' (by simpa [hk'k] using hmem))
        have hprod : (∏ k' ∈ rest.toFinset, c k' (Function.update χ k (dflt k) k') (y k'))
            = ∏ k' ∈ rest.toFinset, c k' (χ k') (y k') := by
          refine Finset.prod_congr rfl ?_
          intro k' hk'
          have hne : k' ≠ k := by
            intro h
            exact hkF (h ▸ hk')
          rw [upd2 χ (dflt k) k' hne]
        rw [if_pos hcondL, if_pos hc, hprod, List.toFinset_cons, Finset.prod_insert hkF]
        ring
      · have hc' : ¬ (∀ k' : Fin d, k' ∉ (k :: rest) → χ k' = dflt k') := hc
        push_neg at hc
        obtain ⟨k', hk'l, hk'v⟩ := hc
        have hk'ne : k' ≠ k := by
          intro h
          exact hk'l (by simp [h])
        have hk'r : k' ∉ rest := by
          intro h
          exact hk'l (by simp [h])
        have hcondF : ¬ (∀ k' : Fin d, k' ∉ rest → Function.update χ k (dflt k) k' = dflt k') := by
          intro h
          exact hk'v (by rw [← upd2 χ (dflt k) k' hk'ne]; exact h k' hk'r)
        simp only [if_neg hcondF, if_neg hc']

  exact key n hn g y
  /- @proof-region region.target-node.session.0e6b027e618b07ce end -/

end

end Statlib.Imported

