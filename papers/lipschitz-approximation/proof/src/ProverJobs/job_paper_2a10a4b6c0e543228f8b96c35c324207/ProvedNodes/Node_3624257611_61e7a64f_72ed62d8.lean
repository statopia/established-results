import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2242478052_b3c80db6_ca1daf2d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_954917466_e2d97fba_7902efde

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
theorem statopia_math_node_3624257611_61e7a64f : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (hA : A.Nonempty)
    (lev : Fin d → ℕ) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    ULambda d A lev f x = ∑ eps : (k : Fin d) → Fin 2,
      (if ∀ k : Fin d, k ∈ A → eps k = 0 then
        DLambda d A lev f (epsVal eps) x *
          ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
      else 0) := by
  /- @proof-region region.target-node.session.7eb98ba6a61707d7 begin -/
  intro d hd f A hA lev x hx
  simp only [unitCube, Set.mem_Icc] at hx
  have hcube : ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1 := fun k => ⟨hx.1 k, hx.2 k⟩
  have hlev0 : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      0 ≤ y k → y k ≤ 1 →
      interpCoord d 0 k g y
        = ∑ τ : Fin 2, g (Function.update y k (τ : ℝ)) * rhoEndpoint τ (y k) := by
    intro k g y h0 h1
    have key : ∀ τ : Fin 2, max (1 - |y k - (τ:ℝ)|) 0 = rhoEndpoint τ (y k) := by
      intro τ
      fin_cases τ
      · simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
        rw [abs_of_nonneg h0]
        simp only [rhoEndpoint, Fin.val_zero, if_true]
        rw [max_eq_left]; linarith
      · simp only [Fin.val_one, Nat.cast_one]
        rw [abs_of_nonpos (by linarith : y k - 1 ≤ 0)]
        simp only [rhoEndpoint, Fin.val_one, Nat.reduceEqDiff, Nat.cast_one,
          zero_ne_one, if_false]
        rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - -(y k - 1))]; ring
    unfold interpCoord
    simp only [pow_zero, Nat.reduceAdd, div_one, one_mul]
    apply Finset.sum_congr rfl
    intro τ _
    rw [key τ]
  have hsplit : ∀ {α β : Type} [Fintype α] [Fintype β] (h : α ⊕ β → ℝ),
      (∑ v : α ⊕ β, h v) = (∑ a : α, h (Sum.inl a)) + ∑ b : β, h (Sum.inr b) := by
    intro α β _ _ h
    exact Fintype.sum_sum_type h
  let σ : (k : Fin d) → Type := fun k =>
    Fin 2 ⊕ (Fin ((2:ℕ)^(lev k + 1) + 1) ⊕ Fin ((2:ℕ)^(lev k) + 1))
  let cUL : (k : Fin d) → σ k → ℝ → ℝ := fun k v t =>
    match v with
    | Sum.inl τ => if k ∈ A then 0 else max (1 - |t - (τ:ℝ)|) 0
    | Sum.inr (Sum.inl τ) =>
        if k ∈ A then max (1 - |(2:ℝ)^(lev k + 1) * t - (τ:ℝ)|) 0 else 0
    | Sum.inr (Sum.inr τ) =>
        if k ∈ A then -(max (1 - |(2:ℝ)^(lev k) * t - (τ:ℝ)|) 0) else 0
  let ddUL : (k : Fin d) → σ k → ℝ := fun k v =>
    match v with
    | Sum.inl τ => (τ:ℝ) / (2:ℝ)^0
    | Sum.inr (Sum.inl τ) => (τ:ℝ) / (2:ℝ)^(lev k + 1)
    | Sum.inr (Sum.inr τ) => (τ:ℝ) / (2:ℝ)^(lev k)
  have stepIn : ∀ (k : Fin d), k ∉ A → ∀ (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (∑ v : σ k, cUL k v (z k) * g (Function.update z k (ddUL k v)))
        = interpCoord d 0 k g z := by
    intro k hk g z
    simp only [σ]
    rw [hsplit, hsplit]
    simp only [cUL, ddUL, hk, if_false, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
    unfold interpCoord
    simp only [pow_zero, one_mul, div_one, Nat.reduceAdd]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have stepAc : ∀ (k : Fin d), k ∈ A → ∀ (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (∑ v : σ k, cUL k v (z k) * g (Function.update z k (ddUL k v)))
        = deltaCoord d k (lev k) g z := by
    intro k hk g z
    simp only [σ]
    rw [hsplit, hsplit]
    simp only [cUL, ddUL, hk, if_true, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    unfold deltaCoord interpCoord
    rw [sub_eq_add_neg]
    congr 1
    · apply Finset.sum_congr rfl
      intro b _
      ring
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
  have hfold : (List.finRange d).foldl
        (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) f
      = (List.finRange d).foldl
        (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          fun z => ∑ v : σ k, cUL k v (z k) * g (Function.update z k (ddUL k v))) f := by
    have hstep : (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g)
        = (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          fun z => ∑ v : σ k, cUL k v (z k) * g (Function.update z k (ddUL k v))) := by
      funext g k z
      by_cases hk : k ∈ A
      · simp only [hk, if_true]
        exact (stepAc k hk g z).symm
      · simp only [hk, if_false]
        exact (stepIn k hk g z).symm
    rw [hstep]
  have hU : ULambda d A lev f x =
      ∑ χ ∈ (Fintype.piFinset (fun k : Fin d => (Finset.univ : Finset (σ k)))),
        (∏ k : Fin d, cUL k (χ k) (x k)) * f (fun j => ddUL j (χ j)) := by
    unfold ULambda
    rw [hfold]
    refine (statopia_math_node_954917466_e2d97fba (ι := σ) (dflt := fun _ => Sum.inl (0:Fin 2))
      (c := cUL) (dd := ddUL) (g := f) (y := x) (n := List.finRange d) (hn := List.nodup_finRange d)
      (inst := fun k => (inferInstance : Fintype (σ k)))
      (inst2 := fun k => (inferInstance : DecidableEq (σ k)))).trans ?_
    rw [show Fintype.piFinset (fun k : Fin d => (Finset.univ : Finset (σ k))) = Finset.univ
        from @Fintype.piFinset_univ (Fin d) σ _ _ (fun k => (inferInstance : Fintype (σ k)))]
    simp only [List.toFinset_finRange]
    simp
  have hstep :
      (∑ χ ∈ (Fintype.piFinset (fun k : Fin d => (Finset.univ : Finset (σ k)))),
        (∏ k : Fin d, cUL k (χ k) (x k)) * f (fun j => ddUL j (χ j)))
      = ∑ eps : (k : Fin d) → Fin 2,
        (if ∀ k : Fin d, k ∈ A → eps k = 0 then
          DLambda d A lev f (epsVal eps) x *
            ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
        else 0) :=
    statopia_math_node_2242478052_b3c80db6 d hd f A hA lev x hx
  exact hU.trans hstep
  /- @proof-region region.target-node.session.7eb98ba6a61707d7 end -/

end

end Statlib.Imported

