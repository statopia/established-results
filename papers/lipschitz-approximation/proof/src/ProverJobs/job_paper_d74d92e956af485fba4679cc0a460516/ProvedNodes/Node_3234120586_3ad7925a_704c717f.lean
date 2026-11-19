import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_3234120586_3ad7925a : ∀ (B c : ℕ) (hc : 1 ≤ c) (N : Net B)
    (hN0 : N.dims 0 = 2) (hN1 : N.dims (B + 1) = 1),
    let M : Net B :=
      { dims := fun t => c * N.dims t
        W := fun t i j =>
          if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
            N.W t (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
          else 0
        b := fun t i => N.b t (finProdFinEquiv.symm i).2 }
    ∀ (hM0 : M.dims 0 = 2 * c) (hM1 : M.dims (B + 1) = c)
      (x : Fin (2 * c) → ℝ) (j : Fin c),
      evalAux M (B + 1) le_rfl (hM0.symm ▸ x) ⟨j.val, by omega⟩ =
        evalScalar N hN1 (hN0.symm ▸ (fun i : Fin 2 => x ⟨2 * j.val + i.val, by omega⟩)) := by
  /- @proof-region region.target-node.session.046b985bc0068d4b begin -/
  intro B c hc N hN0 hN1
  intro M
  intro hM0 hM1 x j
  have hcast : ∀ {m n : ℕ} (h : m = n) (f : Fin m → ℝ) (a : Fin n),
      (h ▸ f) a = f (Fin.cast h.symm a) := by
    intro m n h f a
    cases h
    rfl
  have hval : ∀ {m n : ℕ} (a : Fin m) (b : Fin n),
      (finProdFinEquiv (a, b)).val = b.val + n * a.val := by
    intro m n a b
    simp [finProdFinEquiv]
  have hidx : finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (N.dims (B + 1)))) =
      (⟨j.val, by omega⟩ : Fin (M.dims (B + 1))) := by
    apply Fin.ext
    show (finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (N.dims (B + 1))))).val = j.val
    rw [hval]
    show 0 + N.dims (B + 1) * j.val = j.val
    rw [hN1]
    simp
  have hvec : (fun i : Fin (N.dims 0) => (hM0.symm ▸ x) (finProdFinEquiv (j, i))) =
      (hN0.symm ▸ (fun i : Fin 2 => x ⟨2 * j.val + i.val, by omega⟩)) := by
    funext i
    rw [hcast (m := 2 * c) (n := M.dims 0) hM0.symm x (finProdFinEquiv (j, i))]
    rw [hcast (m := 2) (n := N.dims 0) hN0.symm
      (fun i : Fin 2 => x ⟨2 * j.val + i.val, by omega⟩) i]
    show x (Fin.cast hM0 (finProdFinEquiv (j, i))) = x ⟨2 * j.val + i.val, by omega⟩
    congr 1
    apply Fin.ext
    show (finProdFinEquiv (j, i)).val = 2 * j.val + i.val
    rw [hval]
    rw [← hN0]
    exact Nat.add_comm _ _
  have key : ∀ (r : ℕ) (hr : r ≤ B + 1) (y : Fin (M.dims 0) → ℝ) (j₀ : Fin c)
      (k : Fin (N.dims r)),
      evalAux M r hr y (finProdFinEquiv (j₀, k)) =
        evalAux N r hr (fun i => y (finProdFinEquiv (j₀, i))) k := by
    intro r
    induction r with
    | zero =>
      intro hr y j₀ k
      rfl
    | succ t ih =>
      intro ht y j₀ k
      have htB : t < B + 1 := by omega
      have hW : ∀ (s : Fin (B + 1)) (i : Fin (M.dims (s.1 + 1))) (jj : Fin (M.dims s.1)),
          M.W s i jj =
            (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm jj).1 then
              N.W s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm jj).2 else 0) :=
        fun s i jj => rfl
      have hentry : ∀ (p : Fin c) (i' : Fin (N.dims t)),
          M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) (finProdFinEquiv (p, i')) =
            if j₀ = p then N.W ⟨t, htB⟩ k i' else 0 := by
        intro p i'
        rw [hW]
        simp
      have hbias : M.b ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) = N.b ⟨t, htB⟩ k := by
        show N.b ⟨t, htB⟩ (finProdFinEquiv.symm (finProdFinEquiv (j₀, k))).2 = N.b ⟨t, htB⟩ k
        simp
      have hmulvec : ∀ (v : Fin (M.dims t) → ℝ),
          (M.W ⟨t, htB⟩).mulVec v (finProdFinEquiv (j₀, k)) =
            (N.W ⟨t, htB⟩).mulVec (fun i' => v (finProdFinEquiv (j₀, i'))) k := by
        intro v
        have hstep : (∑ p : Fin c, ∑ i' : Fin (N.dims t),
              (if j₀ = p then N.W ⟨t, htB⟩ k i' else 0) * v (finProdFinEquiv (p, i')))
            = ∑ p : Fin c, (if j₀ = p then (∑ i' : Fin (N.dims t),
              N.W ⟨t, htB⟩ k i' * v (finProdFinEquiv (p, i'))) else 0) :=
          Finset.sum_congr rfl (fun p _ => by
            by_cases hp : j₀ = p
            · simp [hp]
            · simp [hp])
        have hcoll : (∑ p : Fin c, (if j₀ = p then (∑ i' : Fin (N.dims t),
              N.W ⟨t, htB⟩ k i' * v (finProdFinEquiv (p, i'))) else 0))
            = ∑ i' : Fin (N.dims t), N.W ⟨t, htB⟩ k i' * v (finProdFinEquiv (j₀, i')) := by
          rw [show (∑ p : Fin c, (if j₀ = p then (∑ i' : Fin (N.dims t),
                N.W ⟨t, htB⟩ k i' * v (finProdFinEquiv (p, i'))) else 0))
              = ∑ p ∈ ({j₀} : Finset (Fin c)), (if j₀ = p then (∑ i' : Fin (N.dims t),
                N.W ⟨t, htB⟩ k i' * v (finProdFinEquiv (p, i'))) else 0) from
            (Finset.sum_subset (s₁ := {j₀}) (s₂ := Finset.univ)
              (fun x hx => by simp)
              (fun x _ hx => by
                rw [if_neg (fun h : j₀ = x => hx (by simp [h]))])).symm]
          simp
        show (∑ x : Fin (c * N.dims t),
            M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) x * v x)
          = ∑ x : Fin (N.dims t), N.W ⟨t, htB⟩ k x * v (finProdFinEquiv (j₀, x))
        rw [← Finset.map_univ_equiv finProdFinEquiv]
        rw [Finset.sum_map]
        have hprod : (∑ x ∈ ((Finset.univ : Finset (Fin c)) ×ˢ
              (Finset.univ : Finset (Fin (N.dims t)))),
              M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) (finProdFinEquiv.toEmbedding x)
                * v (finProdFinEquiv.toEmbedding x))
            = ∑ x : Fin c × Fin (N.dims t),
              M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) (finProdFinEquiv.toEmbedding x)
                * v (finProdFinEquiv.toEmbedding x) :=
          Finset.sum_subset (fun x _ => Finset.mem_univ x)
            (fun x _ hx =>
              absurd (Finset.mem_product.mpr ⟨Finset.mem_univ x.1, Finset.mem_univ x.2⟩) hx)
        have hsplit : (∑ x : Fin c × Fin (N.dims t),
              M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) (finProdFinEquiv.toEmbedding x)
                * v (finProdFinEquiv.toEmbedding x))
            = ∑ p : Fin c, ∑ i' : Fin (N.dims t),
              M.W ⟨t, htB⟩ (finProdFinEquiv (j₀, k)) (finProdFinEquiv (p, i'))
                * v (finProdFinEquiv (p, i')) := by
          refine hprod.symm.trans ?_
          exact Finset.sum_product Finset.univ Finset.univ _
        rw [hsplit]
        simp only [hentry]
        rw [hstep, hcoll]
      have hvec : (fun i' => evalAux M t (by omega) y (finProdFinEquiv (j₀, i'))) =
          evalAux N t (by omega) (fun i => y (finProdFinEquiv (j₀, i))) := by
        funext i'
        exact ih (by omega) y j₀ i'
      by_cases hlast : t + 1 = B + 1
      · have hMstep : evalAux M (t + 1) ht y (finProdFinEquiv (j₀, k)) =
            layerMap (M.W ⟨t, htB⟩) (M.b ⟨t, htB⟩) (evalAux M t (by omega) y)
              (finProdFinEquiv (j₀, k)) := by
          rw [evalAux, if_pos hlast]
        have hNstep : evalAux N (t + 1) ht (fun i => y (finProdFinEquiv (j₀, i))) k =
            layerMap (N.W ⟨t, htB⟩) (N.b ⟨t, htB⟩)
              (evalAux N t (by omega) (fun i => y (finProdFinEquiv (j₀, i)))) k := by
          rw [evalAux, if_pos hlast]
        rw [hMstep, hNstep]
        simp only [layerMap]
        rw [hmulvec (evalAux M t (by omega) y), hbias, hvec]
      · have hMstep : evalAux M (t + 1) ht y (finProdFinEquiv (j₀, k)) =
            max (layerMap (M.W ⟨t, htB⟩) (M.b ⟨t, htB⟩) (evalAux M t (by omega) y)
              (finProdFinEquiv (j₀, k))) 0 := by
          rw [evalAux, if_neg hlast]
        have hNstep : evalAux N (t + 1) ht (fun i => y (finProdFinEquiv (j₀, i))) k =
            max (layerMap (N.W ⟨t, htB⟩) (N.b ⟨t, htB⟩)
              (evalAux N t (by omega) (fun i => y (finProdFinEquiv (j₀, i)))) k) 0 := by
          rw [evalAux, if_neg hlast]
        rw [hMstep, hNstep]
        simp only [layerMap]
        rw [hmulvec (evalAux M t (by omega) y), hbias, hvec]
  have hkey := key (B + 1) le_rfl (hM0.symm ▸ x) j ⟨0, by omega⟩
  rw [hidx] at hkey
  rw [hkey]
  show evalAux N (B + 1) le_rfl (fun i => (hM0.symm ▸ x) (finProdFinEquiv (j, i)))
      ⟨0, by omega⟩ =
    (evalAux N (B + 1) le_rfl
      (hN0.symm ▸ (fun i : Fin 2 => x ⟨2 * j.val + i.val, by omega⟩))) ⟨0, by omega⟩
  rw [hvec]
  /- @proof-region region.target-node.session.046b985bc0068d4b end -/

end Imported
end Statlib

