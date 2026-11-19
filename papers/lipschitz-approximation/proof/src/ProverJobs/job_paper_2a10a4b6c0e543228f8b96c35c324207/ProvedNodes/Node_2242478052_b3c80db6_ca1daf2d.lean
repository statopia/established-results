import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2534085357_18ddd108_e3ee06d7
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3665615608_f66e54f3_5175ef90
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
theorem statopia_math_node_2242478052_b3c80db6 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (hA : A.Nonempty)
    (lev : Fin d → ℕ) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    (∑ χ ∈ (Fintype.piFinset (fun k : Fin d =>
        (Finset.univ : Finset (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)))))),
      (∏ k : Fin d,
        (match χ k with
          | Sum.inl τ => if k ∈ A then 0 else max (1 - |x k - (τ : ℝ)|) 0
          | Sum.inr (Sum.inl τ) =>
              if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - (τ : ℝ)|) 0 else 0
          | Sum.inr (Sum.inr τ) =>
              if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * x k - (τ : ℝ)|) 0) else 0)) *
        f (fun j => (match χ j with
          | Sum.inl τ => (τ : ℝ) / (2 : ℝ) ^ 0
          | Sum.inr (Sum.inl τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j + 1)
          | Sum.inr (Sum.inr τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j))))
      = ∑ eps : (k : Fin d) → Fin 2,
          (if ∀ k : Fin d, k ∈ A → eps k = 0 then
            DLambda d A lev f (epsVal eps) x *
              ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
          else 0) := by
  /- @proof-region region.target-node.session.281f9155652be28d begin -/
  intro d hd f A hA lev x hx
  have hcube : ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1 := by
    intro k
    have h := hx
    simp only [unitCube, Set.mem_Icc] at h
    exact ⟨h.1 k, h.2 k⟩
  let cHi : (k : Fin d) → Fin ((2 : ℕ) ^ (lev k + 1) + 1) → ℝ → ℝ :=
    fun k τ t => if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * t - (τ : ℝ)|) 0 else 0
  let cLo : (k : Fin d) → Fin ((2 : ℕ) ^ (lev k) + 1) → ℝ → ℝ :=
    fun k τ t => if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * t - (τ : ℝ)|) 0) else 0
  let cIn : (k : Fin d) → Fin 2 → ℝ → ℝ :=
    fun k τ t => if k ∈ A then 0 else max (1 - |t - (τ : ℝ)|) 0
  let dHi : (k : Fin d) → Fin ((2 : ℕ) ^ (lev k + 1) + 1) → ℝ :=
    fun k τ => (τ : ℝ) / (2 : ℝ) ^ (lev k + 1)
  let dLo : (k : Fin d) → Fin ((2 : ℕ) ^ (lev k) + 1) → ℝ :=
    fun k τ => (τ : ℝ) / (2 : ℝ) ^ (lev k)
  let dIn : (k : Fin d) → Fin 2 → ℝ := fun _ τ => (τ : ℝ) / (2 : ℝ) ^ 0
  have hstepI : ∀ (k : Fin d), k ∉ A → ∀ (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      interpCoord d 0 k g z = ∑ w : Fin 2, cIn k w (z k) * g (Function.update z k (dIn k w)) := by
    intro k hk g z
    show (∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
        g (Function.update z k ((τ : ℝ) / (2 : ℝ) ^ 0)) *
          max (1 - |((2 : ℝ) ^ 0) * z k - (τ : ℝ)|) 0)
      = ∑ w : Fin 2, cIn k w (z k) * g (Function.update z k (dIn k w))
    refine Finset.sum_congr rfl ?_
    intro w _
    simp only [cIn, dIn]
    rw [if_neg hk]
    simp only [pow_zero, div_one, one_mul]
    rw [mul_comm]
  have hstepA : ∀ (k : Fin d), k ∈ A → ∀ (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      deltaCoord d k (lev k) g z
        = (∑ w : Fin ((2 : ℕ) ^ (lev k + 1) + 1),
              cHi k w (z k) * g (Function.update z k (dHi k w)))
          + (∑ w : Fin ((2 : ℕ) ^ (lev k) + 1),
              cLo k w (z k) * g (Function.update z k (dLo k w))) := by
    intro k hk g z
    show (∑ τ : Fin ((2 : ℕ) ^ (lev k + 1) + 1),
          g (Function.update z k ((τ : ℝ) / (2 : ℝ) ^ (lev k + 1))) *
            max (1 - |((2 : ℝ) ^ (lev k + 1)) * z k - (τ : ℝ)|) 0)
        - (∑ τ : Fin ((2 : ℕ) ^ (lev k) + 1),
          g (Function.update z k ((τ : ℝ) / (2 : ℝ) ^ (lev k))) *
            max (1 - |((2 : ℝ) ^ (lev k)) * z k - (τ : ℝ)|) 0)
      = (∑ w : Fin ((2 : ℕ) ^ (lev k + 1) + 1),
            cHi k w (z k) * g (Function.update z k (dHi k w)))
        + (∑ w : Fin ((2 : ℕ) ^ (lev k) + 1),
            cLo k w (z k) * g (Function.update z k (dLo k w)))
    have h1 : (∑ w : Fin ((2 : ℕ) ^ (lev k + 1) + 1),
          cHi k w (z k) * g (Function.update z k (dHi k w)))
        = ∑ τ : Fin ((2 : ℕ) ^ (lev k + 1) + 1),
            g (Function.update z k ((τ : ℝ) / (2 : ℝ) ^ (lev k + 1))) *
              max (1 - |((2 : ℝ) ^ (lev k + 1)) * z k - (τ : ℝ)|) 0 := by
      refine Finset.sum_congr rfl ?_
      intro w _
      simp only [cHi, dHi]
      rw [if_pos hk, mul_comm]
    have h2 : (∑ w : Fin ((2 : ℕ) ^ (lev k) + 1),
          cLo k w (z k) * g (Function.update z k (dLo k w)))
        = ∑ τ : Fin ((2 : ℕ) ^ (lev k) + 1),
            -(g (Function.update z k ((τ : ℝ) / (2 : ℝ) ^ (lev k))) *
              max (1 - |((2 : ℝ) ^ (lev k)) * z k - (τ : ℝ)|) 0) := by
      refine Finset.sum_congr rfl ?_
      intro w _
      simp only [cLo, dLo]
      rw [if_pos hk, neg_mul, mul_comm]
    rw [h1, h2, Finset.sum_neg_distrib]
    ring
  let cU : (k : Fin d) → (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1))) → ℝ → ℝ :=
    fun k v t => match v with
      | Sum.inl τ => cIn k τ t
      | Sum.inr (Sum.inl τ) => cHi k τ t
      | Sum.inr (Sum.inr τ) => cLo k τ t
  let ddV : (k : Fin d) → (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1))) → ℝ :=
    fun k v => match v with
      | Sum.inl τ => dIn k τ
      | Sum.inr (Sum.inl τ) => dHi k τ
      | Sum.inr (Sum.inr τ) => dLo k τ
  have hsplit : ∀ {α β : Type} [Fintype α] [Fintype β] (F : α ⊕ β → ℝ),
      (∑ x : α ⊕ β, F x) = (∑ a, F (Sum.inl a)) + ∑ b, F (Sum.inr b) := by
    intro α β _ _ F
    exact Fintype.sum_sum_type F
  have hstepV : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
          cU k v (z k) * g (Function.update z k (ddV k v)))
        = (if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) z := by
    intro k g z
    rw [hsplit (F := fun v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)) =>
      cU k v (z k) * g (Function.update z k (ddV k v)))]
    by_cases hk : k ∈ A
    · have hinl : (∑ a : Fin 2, cU k (Sum.inl a) (z k) * g (Function.update z k (ddV k (Sum.inl a)))) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp only [cU, cIn]
        rw [if_pos hk, zero_mul]
      have hinr : (∑ b : (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
            cU k (Sum.inr b) (z k) * g (Function.update z k (ddV k (Sum.inr b))))
          = (∑ w : Fin ((2 : ℕ) ^ (lev k + 1) + 1), cHi k w (z k) * g (Function.update z k (dHi k w)))
            + ∑ w : Fin ((2 : ℕ) ^ (lev k) + 1), cLo k w (z k) * g (Function.update z k (dLo k w)) := by
        rw [hsplit (F := fun b : Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1) =>
          cU k (Sum.inr b) (z k) * g (Function.update z k (ddV k (Sum.inr b))))]
      rw [if_pos hk, hinl, hinr, zero_add]
      exact (hstepA k hk g z).symm
    · have hinr : (∑ b : (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
            cU k (Sum.inr b) (z k) * g (Function.update z k (ddV k (Sum.inr b)))) = 0 := by
        refine Finset.sum_eq_zero (fun b _ => ?_)
        cases b with
        | inl τ =>
            simp only [cU, cHi]
            rw [if_neg hk, zero_mul]
        | inr τ =>
            simp only [cU, cLo]
            rw [if_neg hk, zero_mul]
      have hinl : (∑ a : Fin 2, cU k (Sum.inl a) (z k) * g (Function.update z k (ddV k (Sum.inl a))))
          = ∑ w : Fin 2, cIn k w (z k) * g (Function.update z k (dIn k w)) := rfl
      rw [if_neg hk, hinl, hinr, add_zero]
      exact (hstepI k hk g z).symm
  have hfoldCongr : ∀ (L : List (Fin d))
      (F G : (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) (g : (Fin d → ℝ) → ℝ),
      (∀ k h, F k h = G k h) → L.foldl (fun h k => F k h) g = L.foldl (fun h k => G k h) g := by
    intro L
    induction L with
    | nil => intro F G g _; rfl
    | cons a l ih =>
        intro F G g hFG
        simp only [List.foldl_cons]
        rw [hFG a g]
        exact ih F G (G a g) hFG
  have hFoldV : (((List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        fun (z : Fin d → ℝ) =>
          ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
            cU k v (z k) * h (Function.update z k (ddV k v))) f) x)
      = ∑ χ : (k : Fin d) → Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
          (if (∀ k : Fin d, k ∉ List.finRange d → χ k = Sum.inl 0) then
            (∏ k ∈ (List.finRange d).toFinset, cU k (χ k) (x k)) *
              f (fun j : Fin d => if j ∈ (List.finRange d).toFinset then ddV j (χ j) else x j)
          else 0) :=
    statopia_math_node_954917466_e2d97fba
      (fun k : Fin d => Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)))
      (dflt := fun k => Sum.inl 0) (c := cU) (dd := ddV)
      (g := f) (y := x) (n := List.finRange d) (List.nodup_finRange d)
  have hUL : ULambda d A lev f x = (((List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        fun (z : Fin d → ℝ) =>
          ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
            cU k v (z k) * h (Function.update z k (ddV k v))) f) x) := by
    have hc := hfoldCongr (List.finRange d)
      (fun k h => if k ∈ A then deltaCoord d k (lev k) h else interpCoord d 0 k h)
      (fun k h => fun z : Fin d → ℝ =>
        ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
          cU k v (z k) * h (Function.update z k (ddV k v)))
      f (fun k h => funext (fun z => (hstepV k h z).symm))
    simp only [ULambda]
    exact congrFun hc x
  have hLHS : (∑ χ ∈ Fintype.piFinset (fun k : Fin d =>
        (Finset.univ : Finset (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕
          Fin ((2 : ℕ) ^ (lev k) + 1))))),
      (∏ k : Fin d,
        (match χ k with
          | Sum.inl τ => if k ∈ A then 0 else max (1 - |x k - (τ : ℝ)|) 0
          | Sum.inr (Sum.inl τ) =>
              if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - (τ : ℝ)|) 0 else 0
          | Sum.inr (Sum.inr τ) =>
              if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * x k - (τ : ℝ)|) 0) else 0))
        * f (fun j => (match χ j with
          | Sum.inl τ => (τ : ℝ) / (2 : ℝ) ^ 0
          | Sum.inr (Sum.inl τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j + 1)
          | Sum.inr (Sum.inr τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j))))
      = (((List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        fun (z : Fin d → ℝ) =>
          ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
            cU k v (z k) * h (Function.update z k (ddV k v))) f) x) := by
    rw [Fintype.piFinset_univ]
    rw [hFoldV]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    have hcond : (∀ k : Fin d, k ∉ List.finRange d → χ k = Sum.inl 0) := by
      intro k hk
      exfalso
      exact hk (by rw [← List.mem_toFinset, List.toFinset_finRange]; exact Finset.mem_univ k)
    rw [if_pos hcond, List.toFinset_finRange]
    have hprod : (∏ k : Fin d,
        (match χ k with
          | Sum.inl τ => if k ∈ A then 0 else max (1 - |x k - (τ : ℝ)|) 0
          | Sum.inr (Sum.inl τ) =>
              if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - (τ : ℝ)|) 0 else 0
          | Sum.inr (Sum.inr τ) =>
              if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * x k - (τ : ℝ)|) 0) else 0))
        = (∏ k ∈ (Finset.univ : Finset (Fin d)), cU k (χ k) (x k)) := by
      simp only [cU, cIn, cHi, cLo]
    have hpt : (fun j : Fin d => if j ∈ (Finset.univ : Finset (Fin d)) then ddV j (χ j) else x j)
        = (fun j : Fin d =>
          (match χ j with
            | Sum.inl τ => (τ : ℝ) / (2 : ℝ) ^ 0
            | Sum.inr (Sum.inl τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j + 1)
            | Sum.inr (Sum.inr τ) => (τ : ℝ) / (2 : ℝ) ^ (lev j))) := by
      funext j
      rw [if_pos (Finset.mem_univ j)]
    rw [hprod, hpt]
  have hC1 := statopia_math_node_3665615608_f66e54f3
    (ι := fun k : Fin d => Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)))
    (A := A) (C := cU) (Dd := ddV) (f := f) (x := x)
  have hC2 := statopia_math_node_2534085357_18ddd108 (d := d) (hd := hd) (f := f) (A := A)
    (hA := hA) (lev := lev) (x := x) (hx := hx)
  refine hLHS.trans (hC1.trans hC2.symm)
  /- @proof-region region.target-node.session.281f9155652be28d end -/

end

end Statlib.Imported

