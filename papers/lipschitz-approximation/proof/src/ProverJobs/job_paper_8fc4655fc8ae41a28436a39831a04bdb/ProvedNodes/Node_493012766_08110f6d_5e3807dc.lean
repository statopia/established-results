import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ProvedNodes.Node_3628823972_4d366f5b_822776a5
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ExternalNodes.Node_3223223069214a329e7e

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_493012766_08110f6d : ∀ (k L W : ℕ) (r : ℝ)
    (f : (Fin k → ℝ) → ℝ) (hk : 2 ≤ k)
    (hf : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN
      L W k r f),
    SSNNClass k L W r (fun x : Fin k → ℝ => f (fun i => relu (x i))) := by
  /- @proof-region region.target-node.session.526f1e69b843a3ab begin -/
  intro k L W r f hk h
  unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN at h
  obtain ⟨N, h0, h1, hIs, hRho, hEval⟩ := h
  have hwidth : ∀ t, t ≤ L + 1 → N.dims t ≤ W := fun t ht => hIs.2.1 t ht
  by_cases hpos : ∀ t, t ≤ L + 1 → 0 < N.dims t
  · let net : FNNRep k L :=
      { p := N.dims
        p_zero := h0
        p_last := h1
        W := fun n => if hn : n < L + 1 then N.W ⟨n, hn⟩ else 0
        b := fun n => if hn : n < L + 1 then N.b ⟨n, hn⟩ else 0 }
    have hnetW : ∀ (m : ℕ) (hm : m ≤ L), net.W m = N.W ⟨m, by omega⟩ := by
      intro m hm
      show (if hn : m < L + 1 then N.W ⟨m, hn⟩ else 0) = N.W ⟨m, by omega⟩
      rw [dif_pos (show m < L + 1 by omega)]
    have hnetb : ∀ (m : ℕ) (hm : m ≤ L), net.b m = N.b ⟨m, by omega⟩ := by
      intro m hm
      show (if hn : m < L + 1 then N.b ⟨m, hn⟩ else 0) = N.b ⟨m, by omega⟩
      rw [dif_pos (show m < L + 1 by omega)]
    refine ⟨net, ?_, ?_, ?_, ?_⟩
    · intro n hn
      exact hpos n hn
    · intro n hn
      exact hwidth n hn
    · refine le_trans ?_ hRho
      refine statopia_math_node_3628823972_4d366f5b k L N h0 h1
        (fun n => if hn' : n < L + 1 then N.W ⟨n, hn'⟩ else 0)
        (fun n => if hn' : n < L + 1 then N.b ⟨n, hn'⟩ else 0) ?_ ?_
      · intro n hn
        show (if hn' : n < L + 1 then N.W ⟨n, hn'⟩ else 0) = N.W ⟨n, hn⟩
        rw [dif_pos hn]
      · intro n hn
        show (if hn' : n < L + 1 then N.b ⟨n, hn'⟩ else 0) = N.b ⟨n, hn⟩
        rw [dif_pos hn]
    · funext x
      let Y : Fin (N.dims 0) → ℝ := fun i => relu (x ⟨i.1, by omega⟩)
      have hEvz : ∀ z : Fin (N.dims 0) → ℝ,
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar
              N h1 z
            = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl z ⟨0, show 0 < N.dims (L + 1) by omega⟩ := by
        intro z
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar
        rfl
      have hcast : ∀ (g : Fin k → ℝ) (j : Fin (N.dims 0)),
          g (Fin.cast h0 j) = g ⟨j.1, show j.1 < k by omega⟩ := by
        intro g j
        congr 1
      have htr : ∀ (n : ℕ) (hh : k = n) (g : Fin k → ℝ) (j : Fin n),
          (Eq.rec (motive := fun m _ => Fin m → ℝ) g hh) j = g ⟨j.1, hh.symm ▸ j.2⟩ := by
        intro n hh g j
        cases hh
        rfl
      have hYe : (Eq.rec (motive := fun m _ => Fin m → ℝ) (fun i => relu (x i))
            (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN._proof_1
              L k N h0)) = Y := by
        funext j
        rw [htr]
      have key : ∀ (m : ℕ) (hm : m ≤ L) (hm1 hm2 : m ≤ L + 1) (j : Fin (N.dims m)),
          relu (net.forward m hm1 x j)
            = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N m hm2 Y j := by
        intro m
        induction m with
        | zero =>
          intro hm hm1 hm2 j
          show relu (x (Fin.cast h0 j)) = Y j
          rw [hcast x j]
        | succ p ih =>
          intro hm hm1 hm2 j
          have hW' : net.W p = N.W ⟨p, show p < L + 1 by omega⟩ := hnetW p (show p ≤ L by omega)
          have hb' : net.b p = N.b ⟨p, show p < L + 1 by omega⟩ := hnetb p (show p ≤ L by omega)
          have hvec : (fun j' => relu (net.forward p (Nat.le_of_succ_le hm1) x j'))
              = (fun j' => PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
                  N p (show p ≤ L + 1 by omega) Y j') := by
            funext j'
            exact ih (show p ≤ L by omega) (show p ≤ L + 1 by omega) (show p ≤ L + 1 by omega) j'
          show relu ((net.W p).mulVec
              (fun j' => relu (net.forward p (Nat.le_of_succ_le hm1) x j')) j + net.b p j) = _
          unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
          rw [if_neg (show ¬ (p + 1 = L + 1) by omega)]
          rw [hW', hb', hvec]
          unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap
          rfl
      have hfin : net.toFun x
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl Y ⟨0, show 0 < N.dims (L + 1) by omega⟩ := by
        show (net.W L).mulVec (fun j => relu (net.forward L (Nat.le_of_succ_le le_rfl) x j)) net.outIdx
            + net.b L net.outIdx = _
        rw [hnetW L (show L ≤ L by omega), hnetb L (show L ≤ L by omega)]
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
        rw [if_pos rfl]
        have hvec : (fun j => relu (net.forward L (Nat.le_of_succ_le (le_refl (L + 1))) x j))
            = (fun j => PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
                N L (show L ≤ L + 1 by omega) Y j) := by
          funext j
          exact key L (show L ≤ L by omega) (show L ≤ L + 1 by omega) (show L ≤ L + 1 by omega) j
        rw [hvec]
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap
        rfl
      have hfR : f (fun i => relu (x i))
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl Y ⟨0, show 0 < N.dims (L + 1) by omega⟩ := by
        rw [hEval (fun i => relu (x i)), hEvz, hYe]
      rw [hfin, hfR]
  · push_neg at hpos
    obtain ⟨t, htle, ht0'⟩ := hpos
    have ht0 : N.dims t = 0 := by omega
    have hconst : ∀ (m : ℕ) (hm : m ≤ L + 1), t ≤ m → ∀ (y : Fin (N.dims 0) → ℝ),
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
            N m hm y
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
            N m hm (fun _ => 0) := by
      intro m
      induction m with
      | zero =>
        intro hm ht y
        have hd0 : N.dims 0 = 0 := by
          have htz : t = 0 := by omega
          rw [htz] at ht0
          exact ht0
        funext j
        have hj : j.1 < 0 := by
          have hlt := j.2
          omega
        exact absurd hj (by omega)
      | succ p ih =>
        intro hm ht y
        by_cases hc : t = p + 1
        · funext j
          have hdp : N.dims (p + 1) = 0 := by
            rw [← hc]
            exact ht0
          have hj : j.1 < 0 := by
            have hlt := j.2
            omega
          exact absurd hj (by omega)
        · have htp : t ≤ p := by omega
          have hpL : p ≤ L + 1 := by omega
          unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
          rw [ih hpL htp y]
    let netz : FNNRep k L :=
      { p := fun n => max 1 (N.dims n)
        p_zero := by
          show max 1 (N.dims 0) = k
          omega
        p_last := by
          show max 1 (N.dims (L + 1)) = 1
          omega
        W := fun _ _ _ => 0
        b := fun n _ =>
          if n = L then
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl (fun _ => 0) ⟨0, by omega⟩
          else 0 }
    have hbz : ∀ (i : Fin (netz.p (L + 1))),
        netz.b L i
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl (fun _ => 0) ⟨0, by omega⟩ := by
      intro i
      show (if L = L then
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
            N (L + 1) le_rfl (fun _ => 0) ⟨0, by omega⟩ else 0) = _
      rw [if_pos rfl]
    have hEvz : ∀ z : Fin (N.dims 0) → ℝ,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar
            N h1 z
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl z ⟨0, by omega⟩ := by
      intro z
      unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar
      rfl
    refine ⟨netz, ?_, ?_, ?_, ?_⟩
    · intro n hn
      show 0 < max 1 (N.dims n)
      omega
    · intro n hn
      show max 1 (N.dims n) ≤ W
      have h2 : N.dims n ≤ W := hwidth n hn
      have hW0 : N.dims 0 ≤ W := hwidth 0 (Nat.zero_le (L + 1))
      have h3 : 2 ≤ W := by omega
      omega
    · have hm0 : ∀ (m nn : Type) [Fintype m] [Fintype nn],
          matOpNorm (0 : Matrix m nn ℝ) = 0 := by
        intro m nn _ _
        unfold matOpNorm
        refine le_antisymm ?_ ?_
        · refine Real.sSup_le ?_ (le_refl 0)
          rintro y ⟨x, -, rfl⟩
          rw [Matrix.zero_mulVec]
          simp [l2Norm]
        · refine Real.sSup_nonneg ?_
          rintro y ⟨x, -, rfl⟩
          rw [Matrix.zero_mulVec]
          simp [l2Norm]
      have hnorm0 : ∀ n, netz.ssnpNorm n = 0 := by
        intro n
        have hterm : ∀ (I : Finset (Fin (netz.p (n + 1)))) (J : Finset (Fin (netz.p n))),
            matOpNorm ((netz.W n).submatrix (fun i : {k // k ∈ I} => i.1)
              (fun j : {k // k ∈ J} => j.1)) = 0 := by
          intro I J
          have hWz : netz.W n = 0 := rfl
          rw [hWz]
          exact hm0 _ _
        unfold FNNRep.ssnpNorm
        refine le_antisymm ?_ ?_
        · refine Real.sSup_le ?_ (le_refl 0)
          rintro y ⟨I, J, -, -, rfl⟩
          rw [hterm I J]
        · refine Real.sSup_nonneg ?_
          rintro y ⟨I, J, -, -, rfl⟩
          rw [hterm I J]
      have hrz : netz.ssnpRho = 0 := by
        unfold FNNRep.ssnpRho
        refine Finset.prod_eq_zero (f := fun n => netz.ssnpNorm n) ?_ (hnorm0 0)
        exact Finset.mem_range.mpr (Nat.succ_pos L)
      have hrho0 : 0 ≤
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho
            N := by
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho
        refine Finset.prod_nonneg ?_
        intro t _
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt
        refine Real.sSup_nonneg ?_
        rintro y ⟨I, hI, J, hJ, rfl⟩
        unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
        exact norm_nonneg _
      rw [hrz]
      exact le_trans hrho0 hRho
    · funext x
      have hzx : netz.toFun x
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl (fun _ => 0) ⟨0, by omega⟩ := by
        show (netz.W L).mulVec (fun j => relu (netz.forward L (by omega) x j)) netz.outIdx
            + netz.b L netz.outIdx = _
        have hWz : netz.W L = 0 := rfl
        rw [hWz, Matrix.zero_mulVec]
        simp only [Pi.zero_apply, zero_add, hbz]
      have hfx : f (fun i => relu (x i))
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
              N (L + 1) le_rfl (fun _ => 0) ⟨0, by omega⟩ := by
        have h1' := hEval (fun i => relu (x i))
        rw [h1', hEvz]
        exact congrFun (hconst (L + 1) le_rfl htle _) ⟨0, by omega⟩
      rw [hzx, hfx]
  /- @proof-region region.target-node.session.526f1e69b843a3ab end -/

end Statlib.Imported

