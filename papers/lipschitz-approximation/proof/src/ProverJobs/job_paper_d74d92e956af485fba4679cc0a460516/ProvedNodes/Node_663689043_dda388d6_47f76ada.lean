import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_2059537268_b44fa042_216b05b5
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_4069827069_b2e935ad_02ced443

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
theorem statopia_math_node_663689043_dda388d6 : ∀ (B Hc : ℕ) (hB : 1 ≤ B)
    (C : Net Hc) (S : Net B) (hcomp : C.dims (Hc + 1) = S.dims 0),
    ∃ (C' : Net (Hc + B)) (h0 : C'.dims 0 = C.dims 0)
      (hout : C'.dims (Hc + B + 1) = S.dims (B + 1)),
      (∀ t : ℕ, t ≤ Hc → C'.dims t = C.dims t) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ B + 1 → C'.dims (Hc + s) = S.dims s) ∧
      rho C' ≤ rho C * rho S ∧
      (∀ (x : Fin (C.dims 0) → ℝ) (l : Fin (S.dims (B + 1))),
        evalAux C' (Hc + B + 1) le_rfl (h0.symm ▸ x) (hout.symm ▸ l) =
          evalAux S (B + 1) le_rfl (hcomp ▸ (evalAux C (Hc + 1) le_rfl x)) l) := by
  /- @proof-region region.target-node.session.e7b91d6b10ab3718 begin -/
  classical
  intro B Hc hB C S hcomp
  let Rdims : ℕ → ℕ := fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc)
  have hR0 : Rdims 0 = C.dims 0 := by
    simp only [Rdims]
    rw [if_pos (Nat.zero_le Hc)]
  have hRout : Rdims (Hc + B + 1) = S.dims (B + 1) := by
    simp only [Rdims]
    rw [if_neg (by omega)]
    congr 1
    omega
  have eA1 : ∀ (t : Fin (Hc + B + 1)), t.1 < Hc → Rdims (t.1 + 1) = C.dims (t.1 + 1) := by
    intro t ht
    simp only [Rdims]
    rw [if_pos (by omega)]
  have eA0 : ∀ (t : Fin (Hc + B + 1)), t.1 < Hc → Rdims t.1 = C.dims t.1 := by
    intro t ht
    simp only [Rdims]
    rw [if_pos (by omega)]
  have eB1 : ∀ (t : Fin (Hc + B + 1)), t.1 = Hc → Rdims (t.1 + 1) = S.dims 1 := by
    intro t he
    rw [he]
    simp only [Rdims]
    rw [if_neg (by omega)]
    congr 1
    omega
  have eB0 : ∀ (t : Fin (Hc + B + 1)), t.1 = Hc → Rdims t.1 = C.dims Hc := by
    intro t he
    rw [he]
    simp only [Rdims]
    rw [if_pos (by omega)]
  have eC1 : ∀ (t : Fin (Hc + B + 1)), Hc < t.1 → Rdims (t.1 + 1) = S.dims (t.1 - Hc + 1) := by
    intro t ht
    simp only [Rdims]
    rw [if_neg (by omega)]
    congr 1
    omega
  have eC0 : ∀ (t : Fin (Hc + B + 1)), Hc < t.1 → Rdims t.1 = S.dims (t.1 - Hc) := by
    intro t ht
    simp only [Rdims]
    rw [if_neg (by omega)]
  let W' : (t : Fin (Hc + B + 1)) → Matrix (Fin (Rdims (t.1 + 1))) (Fin (Rdims t.1)) ℝ :=
    fun t =>
      if h : t.1 < Hc then
        Matrix.of (fun i j => C.W ⟨t.1, by omega⟩ (Fin.cast (eA1 t h) i) (Fin.cast (eA0 t h) j))
      else if he : t.1 = Hc then
        Matrix.of (fun i j => ∑ p : Fin (S.dims 0),
            S.W ⟨0, by omega⟩ (Fin.cast (eB1 t he) i) p *
              C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast (eB0 t he) j))
      else
        Matrix.of (fun i j => S.W ⟨t.1 - Hc, by have := t.isLt; omega⟩
            (Fin.cast (eC1 t (by omega)) i) (Fin.cast (eC0 t (by omega)) j))
  let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.1 + 1)) → ℝ :=
    fun t =>
      if h : t.1 < Hc then
        fun i => C.b ⟨t.1, by omega⟩ (Fin.cast (eA1 t h) i)
      else if he : t.1 = Hc then
        fun i => ∑ p : Fin (S.dims 0),
            S.W ⟨0, by omega⟩ (Fin.cast (eB1 t he) i) p *
              C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) +
            S.b ⟨0, by omega⟩ (Fin.cast (eB1 t he) i)
      else
        fun i => S.b ⟨t.1 - Hc, by have := t.isLt; omega⟩ (Fin.cast (eC1 t (by omega)) i)
  let C' : Net (Hc + B) := { dims := Rdims, W := W', b := b' }
  have dimsC : ∀ t : ℕ, t ≤ Hc → C'.dims t = C.dims t := by
    intro t ht
    change Rdims t = C.dims t
    simp only [Rdims]
    rw [if_pos ht]
  have dimsS : ∀ s : ℕ, 1 ≤ s → s ≤ B + 1 → C'.dims (Hc + s) = S.dims s := by
    intro s hs1 hs2
    change Rdims (Hc + s) = S.dims s
    simp only [Rdims]
    rw [if_neg (by omega)]
    congr 1
    omega
  have hmatOpNorm_nonneg : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ), 0 ≤ matOpNorm A := by
    intro m n _ _ _ A
    exact norm_nonneg _
  refine ⟨C', hR0, hRout, dimsC, dimsS, ?_, ?_⟩
  · exact statopia_math_node_4069827069_b2e935ad B Hc hB C S hcomp
  · intro x l
    have cast_apply : ∀ {a b : ℕ} (h : a = b) (f : Fin a → ℝ) (i : Fin b),
        (h ▸ f) i = f (Fin.cast h.symm i) := by
      intro a b h f i
      cases h
      rfl
    have sum_finCast : ∀ {a b : ℕ} (h : a = b) (g : Fin b → ℝ),
        ∑ j : Fin a, g (Fin.cast h j) = ∑ j' : Fin b, g j' := by
      intro a b h g
      cases h
      rfl
    have seg1 : ∀ (t : ℕ) (ht1 : t ≤ Hc) (ht2 : t ≤ Hc + B + 1) (i : Fin (C'.dims t)),
        evalAux C' t ht2 (hR0.symm ▸ x) i = evalAux C t (by omega) x (Fin.cast (dimsC t ht1) i) := by
      intro t
      induction t with
      | zero =>
        intro ht1 ht2 i
        simp only [evalAux]
        exact cast_apply (h := hR0.symm) x i
      | succ t ih =>
        intro ht1 ht2 i
        have htC : t ≤ Hc := by omega
        have IHeq : evalAux C' t (by omega) (hR0.symm ▸ x)
            = fun j => evalAux C t (by omega) x (Fin.cast (dimsC t htC) j) := by
          funext j
          exact ih htC (by omega) j
        simp only [evalAux]
        rw [if_neg (show ¬ (t + 1 = Hc + B + 1) by omega)]
        rw [if_neg (show ¬ (t + 1 = Hc + 1) by omega)]
        rw [IHeq]
        have hlayer : layerMap (W' ⟨t, by omega⟩) (b' ⟨t, by omega⟩)
              (fun j => evalAux C t (by omega) x (Fin.cast (dimsC t htC) j)) i
            = layerMap (C.W ⟨t, by omega⟩) (C.b ⟨t, by omega⟩) (evalAux C t (by omega) x)
              (Fin.cast (dimsC (t + 1) ht1) i) := by
          have htHc : t < Hc := by omega
          have hb : b' ⟨t, by omega⟩ i = C.b ⟨t, by omega⟩ (Fin.cast (dimsC (t + 1) ht1) i) := by
            simp only [b', dif_pos htHc]
          have hmv : (W' ⟨t, by omega⟩).mulVec (fun j => evalAux C t (by omega) x (Fin.cast (dimsC t htC) j)) i
              = (C.W ⟨t, by omega⟩).mulVec (evalAux C t (by omega) x) (Fin.cast (dimsC (t + 1) ht1) i) := by
            have hW : ∀ (a : Fin (Rdims (t + 1))) (b : Fin (Rdims t)),
                W' ⟨t, by omega⟩ a b
                  = C.W ⟨t, by omega⟩ (Fin.cast (dimsC (t + 1) ht1) a) (Fin.cast (dimsC t htC) b) := by
              intro a b
              simp only [W', Matrix.of_apply, dif_pos htHc]
            rw [show (W' ⟨t, by omega⟩).mulVec (fun j => evalAux C t (by omega) x (Fin.cast (dimsC t htC) j)) i
                  = ∑ j : Fin (Rdims t), W' ⟨t, by omega⟩ i j * evalAux C t (by omega) x (Fin.cast (dimsC t htC) j) from rfl]
            rw [show (C.W ⟨t, by omega⟩).mulVec (evalAux C t (by omega) x) (Fin.cast (dimsC (t + 1) ht1) i)
                  = ∑ j' : Fin (C.dims t), C.W ⟨t, by omega⟩ (Fin.cast (dimsC (t + 1) ht1) i) j' * evalAux C t (by omega) x j' from rfl]
            rw [Finset.sum_congr rfl (fun j _ => by rw [hW i j])]
            exact sum_finCast (dimsC t htC) (fun j' => C.W ⟨t, by omega⟩ (Fin.cast (dimsC (t + 1) ht1) i) j' * evalAux C t (by omega) x j')
          show (W' ⟨t, by omega⟩).mulVec (fun j => evalAux C t (by omega) x (Fin.cast (dimsC t htC) j)) i
                + b' ⟨t, by omega⟩ i
              = (C.W ⟨t, by omega⟩).mulVec (evalAux C t (by omega) x) (Fin.cast (dimsC (t + 1) ht1) i)
                + C.b ⟨t, by omega⟩ (Fin.cast (dimsC (t + 1) ht1) i)
          rw [hmv, hb]
        rw [hlayer]
    have evalAux_level : ∀ {H : ℕ} (N : Net H) (t1 t2 : ℕ) (h : t1 = t2)
        (b1 : t1 ≤ H + 1) (b2 : t2 ≤ H + 1) (x : Fin (N.dims 0) → ℝ) (i : Fin (N.dims t1)),
        evalAux N t1 b1 x i = evalAux N t2 b2 x (Fin.cast (congrArg N.dims h) i) := by
      intro H N t1 t2 h b1 b2 x i
      cases h
      rfl
    have hRout' : C'.dims (Hc + B + 1) = S.dims (B + 1) := hRout
    rw [evalAux_level C' (Hc + B + 1) (Hc + (B + 1)) (by omega) le_rfl (by omega) (hR0.symm ▸ x) (hRout'.symm ▸ l)]
    have hR1 : Rdims (Hc + 1) = S.dims 1 := by
      simp only [Rdims]
      rw [if_neg (by omega)]
      congr 1
      omega
    have hz : hcomp ▸ (evalAux C (Hc + 1) le_rfl x)
        = fun i => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm i) := by
      funext i
      exact cast_apply (h := hcomp) (evalAux C (Hc + 1) le_rfl x) i
    rw [hz]
    have evalC1_eq : ∀ p : Fin (C.dims (Hc + 1)), evalAux C (Hc + 1) le_rfl x p
        = (C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) p + C.b ⟨Hc, by omega⟩ p := by
      intro p
      simp only [evalAux]
      rw [if_pos trivial]
      rfl
    have zEq : (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
        = fun q => (C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm q)
            + C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm q) := by
      funext q
      exact evalC1_eq (Fin.cast hcomp.symm q)
    rw [zEq]
    have hWmid : ∀ (aa : Fin (Rdims (Hc + 1))) (bb : Fin (Rdims Hc)),
        W' ⟨Hc, by omega⟩ aa bb
          = ∑ p : Fin (S.dims 0),
              S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) aa) p *
                C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast (eB0 ⟨Hc, by omega⟩ rfl) bb) := by
      intro aa bb
      simp only [W', Matrix.of_apply]
      rw [dif_neg (show ¬ ((⟨Hc, by omega⟩ : Fin (Hc + B + 1)).1 < Hc) from by simp)]
      simp
    have hbmid : ∀ (aa : Fin (Rdims (Hc + 1))),
        b' ⟨Hc, by omega⟩ aa
          = ∑ p : Fin (S.dims 0),
              S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) aa) p *
                C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) +
              S.b ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) aa) := by
      intro aa
      simp only [b']
      rw [dif_neg (show ¬ ((⟨Hc, by omega⟩ : Fin (Hc + B + 1)).1 < Hc) from by simp)]
      simp
    have h_sum_swap : ∀ (a b : ℕ) (g : Fin b → Fin a → ℝ) (h : Fin a → ℝ),
        ∑ j : Fin a, (∑ p : Fin b, g p j) * h j = ∑ p : Fin b, ∑ j : Fin a, g p j * h j := by
      intro a b g h
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hmv : ∀ (i : Fin (Rdims (Hc + 1))),
        (W' ⟨Hc, by omega⟩).mulVec (fun j => evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j)) i
          = ∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) i) p * ((C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm p)) := by
      intro i
      rw [show (W' ⟨Hc, by omega⟩).mulVec (fun j => evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j)) i
            = ∑ j : Fin (Rdims Hc), (∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) i) p * C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast (eB0 ⟨Hc, by omega⟩ rfl) j)) * evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j) from by
          rw [show (W' ⟨Hc, by omega⟩).mulVec (fun j => evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j)) i
                = ∑ j : Fin (Rdims Hc), W' ⟨Hc, by omega⟩ i j * evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j) from rfl]
          exact Finset.sum_congr rfl (fun j _ => by rw [hWmid])]
      rw [h_sum_swap (Rdims Hc) (S.dims 0)
            (fun p j => S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) i) p * C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast (eB0 ⟨Hc, by omega⟩ rfl) j))
            (fun j => evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j))]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [show (C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm p)
            = ∑ j' : Fin (C.dims Hc), C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) j' * evalAux C Hc (by omega) x j' from rfl]
      rw [Finset.mul_sum]
      rw [← sum_finCast (show Rdims Hc = C.dims Hc from eB0 ⟨Hc, by omega⟩ rfl)
            (fun j' => S.W ⟨0, by omega⟩ (Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) i) p * (C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) j' * evalAux C Hc (by omega) x j'))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show (Fin.cast (dimsC Hc le_rfl) j : Fin (C.dims Hc)) = Fin.cast (eB0 ⟨Hc, by omega⟩ rfl) j from rfl]
      ring
    have fusion : ∀ (i : Fin (Rdims (Hc + 1))),
        evalAux C' (Hc + 1) (by omega) (hR0.symm ▸ x) i
          = evalAux S 1 (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
              (Fin.cast (dimsS 1 le_rfl (by omega)) i) := by
      intro i
      rw [show evalAux C' (Hc + 1) (by omega) (hR0.symm ▸ x) i
            = max (layerMap (W' ⟨Hc, by omega⟩) (b' ⟨Hc, by omega⟩)
                (evalAux C' Hc (by omega) (hR0.symm ▸ x)) i) 0 from by
          simp only [evalAux]
          rw [if_neg (show ¬ (Hc + 1 = Hc + B + 1) by omega)]]
      rw [show evalAux S 1 (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
              (Fin.cast (dimsS 1 le_rfl (by omega)) i)
            = max (layerMap (S.W ⟨0, by omega⟩) (S.b ⟨0, by omega⟩)
                (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
                (Fin.cast (dimsS 1 le_rfl (by omega)) i)) 0 from by
          simp only [evalAux]
          rw [if_neg (show ¬ (1 = B + 1) by omega)]]
      congr 1
      rw [show evalAux C' Hc (by omega) (hR0.symm ▸ x)
            = fun j => evalAux C Hc (by omega) x (Fin.cast (dimsC Hc le_rfl) j) from by
          funext j
          exact seg1 Hc le_rfl (by omega) j]
      rw [show (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
            = fun q => (C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm q)
                + C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm q) from zEq]
      simp only [layerMap]
      rw [hmv i, hbmid i]
      rw [show Fin.cast (eB1 ⟨Hc, by omega⟩ rfl) i = Fin.cast (dimsS 1 le_rfl (by omega)) i from rfl]
      rw [show (S.W ⟨0, by omega⟩).mulVec (fun q => (C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm q) + C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm q)) (Fin.cast (dimsS 1 le_rfl (by omega)) i)
            = ∑ q : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast (dimsS 1 le_rfl (by omega)) i) q * ((C.W ⟨Hc, by omega⟩).mulVec (evalAux C Hc (by omega) x) (Fin.cast hcomp.symm q) + C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm q)) from rfl]
      simp only [mul_add, Finset.sum_add_distrib]
      abel
    have hbout : ∀ (s : ℕ) (hs : 0 < s) (hbnd : Hc + s < Hc + B + 1) (aa : Fin (Rdims (Hc + s + 1))),
        b' ⟨Hc + s, hbnd⟩ aa
          = S.b ⟨(Hc + s) - Hc, by omega⟩
              (Fin.cast (eC1 ⟨Hc + s, hbnd⟩ (by show Hc < Hc + s; omega)) aa) := by
      intro s hs hbnd aa
      simp only [b']
      rw [dif_neg (show ¬ ((⟨Hc + s, hbnd⟩ : Fin (Hc + B + 1)).1 < Hc) from by show ¬ (Hc + s < Hc); omega)]
      rw [dif_neg (show ¬ ((⟨Hc + s, hbnd⟩ : Fin (Hc + B + 1)).1 = Hc) from by show ¬ (Hc + s = Hc); omega)]
    have hWout : ∀ (s : ℕ) (hs : 0 < s) (hbnd : Hc + s < Hc + B + 1)
        (ii : Fin (Rdims (Hc + s + 1))) (jj : Fin (Rdims (Hc + s))),
        W' ⟨Hc + s, hbnd⟩ ii jj
          = S.W ⟨(Hc + s) - Hc, by omega⟩
              (Fin.cast (eC1 ⟨Hc + s, hbnd⟩ (by show Hc < Hc + s; omega)) ii)
              (Fin.cast (eC0 ⟨Hc + s, hbnd⟩ (by show Hc < Hc + s; omega)) jj) := by
      intro s hs hbnd ii jj
      simp only [W']
      rw [dif_neg (show ¬ ((⟨Hc + s, hbnd⟩ : Fin (Hc + B + 1)).1 < Hc) from by show ¬ (Hc + s < Hc); omega)]
      rw [dif_neg (show ¬ ((⟨Hc + s, hbnd⟩ : Fin (Hc + B + 1)).1 = Hc) from by show ¬ (Hc + s = Hc); omega)]
      rfl
    have hsub_eq : ∀ s : ℕ, Hc + s - Hc = s := by
      intro s
      omega
    have hsubFin : ∀ (s : ℕ) (h : Hc + s - Hc < B + 1),
        (⟨Hc + s - Hc, h⟩ : Fin (B + 1)) = ⟨s, by omega⟩ := by
      intro s h
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    have evalS_succ : ∀ (s' : ℕ) (hs2 : s' + 1 ≤ B + 1) (z : Fin (S.dims 0) → ℝ),
        evalAux S (s' + 1) hs2 z
          = if s' + 1 = B + 1 then
              fun i => layerMap (S.W ⟨s', by omega⟩) (S.b ⟨s', by omega⟩) (evalAux S s' (by omega) z) i
            else
              fun i => max (layerMap (S.W ⟨s', by omega⟩) (S.b ⟨s', by omega⟩) (evalAux S s' (by omega) z) i) 0 := by
      intro s' hs2 z
      rfl
    have fval : ∀ {n m : ℕ} (h : n = m) (y : Fin n),
        (Eq.rec (motive := fun k _ => Fin k) y h : Fin m).val = y.val := by
      intro n m h y
      cases h
      rfl
    have hround : (Fin.cast (dimsS (B + 1) (by omega) (by omega))
        (Fin.cast (congrArg C'.dims (by omega)) (hRout'.symm ▸ l)) : Fin (S.dims (B + 1))) = l := by
      apply Fin.ext
      exact fval hRout'.symm l
    have segS : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ B + 1) (i : Fin (C'.dims (Hc + s))),
        evalAux C' (Hc + s) (by omega) (hR0.symm ▸ x) i
          = evalAux S s (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
              (Fin.cast (dimsS s hs1 hs2) i) := by
      intro s
      induction s with
      | zero =>
        intro hs1 hs2 i
        omega
      | succ s' ih =>
        intro hs1 hs2 i
        rcases Nat.eq_zero_or_pos s' with h0 | hpos
        · subst h0
          exact fusion i
        · have hs1' : 1 ≤ s' := hpos
          have hs2' : s' ≤ B + 1 := by omega
          have hbnd : Hc + s' < Hc + B + 1 := by omega
          have IHeq : evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x)
              = fun j => evalAux S s' (by omega)
                  (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
                  (Fin.cast (dimsS s' hs1' hs2') j) := by
            funext j
            exact ih hs1' hs2' j
          have evalC'_succ : ∀ (t : ℕ) (ht1 : t < Hc + B + 1) (ht2 : t + 1 ≤ Hc + B + 1)
              (xf : Fin (C'.dims 0) → ℝ),
              evalAux C' (t + 1) ht2 xf
                = if t + 1 = Hc + B + 1 then
                    fun i => layerMap (C'.W ⟨t, ht1⟩) (C'.b ⟨t, ht1⟩) (evalAux C' t (by omega) xf) i
                  else
                    fun i => max (layerMap (C'.W ⟨t, ht1⟩) (C'.b ⟨t, ht1⟩) (evalAux C' t (by omega) xf) i) 0 := by
            intro t ht1 ht2 xf
            rfl
          have hlayer : layerMap (C'.W ⟨Hc + s', hbnd⟩) (C'.b ⟨Hc + s', hbnd⟩)
                (evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x)) i
              = layerMap (S.W ⟨s', by omega⟩) (S.b ⟨s', by omega⟩)
                (evalAux S s' (by omega)
                  (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q)))
                (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i) := by
            have bval_coherence : ∀ (k1 k2 : Fin (B + 1)) (hk : k1 = k2)
                (r1 : Fin (S.dims (k1.val + 1))) (r2 : Fin (S.dims (k2.val + 1))),
                r1.val = r2.val → S.b k1 r1 = S.b k2 r2 := by
              intro k1 k2 hk r1 r2 hr
              cases hk
              rw [Fin.ext hr]
            have Wval_coherence : ∀ (k1 k2 : Fin (B + 1)) (hk : k1 = k2)
                (r1 : Fin (S.dims (k1.val + 1))) (r2 : Fin (S.dims (k2.val + 1)))
                (c1 : Fin (S.dims k1.val)) (c2 : Fin (S.dims k2.val)),
                r1.val = r2.val → c1.val = c2.val → S.W k1 r1 c1 = S.W k2 r2 c2 := by
              intro k1 k2 hk r1 r2 c1 c2 hr hc
              cases hk
              rw [Fin.ext hr, Fin.ext hc]
            have hb_entry : ∀ (ii : Fin (Rdims (Hc + s' + 1))),
                b' ⟨Hc + s', hbnd⟩ ii
                  = S.b ⟨s', by omega⟩ (Fin.cast (dimsS (Nat.succ s') hs1 hs2) ii) := by
              intro ii
              rw [hbout s' hpos hbnd ii]
              exact bval_coherence _ _ (hsubFin s' (by omega)) _ _ rfl
            have hW_entry : ∀ (ii : Fin (Rdims (Hc + s' + 1))) (jj : Fin (Rdims (Hc + s'))),
                W' ⟨Hc + s', hbnd⟩ ii jj
                  = S.W ⟨s', by omega⟩ (Fin.cast (dimsS (Nat.succ s') hs1 hs2) ii)
                      (Fin.cast (dimsS s' hs1' hs2') jj) := by
              intro ii jj
              rw [hWout s' hpos hbnd ii jj]
              exact Wval_coherence _ _ (hsubFin s' (by omega)) _ _ _ _ rfl rfl
            have hEval : ∀ (j : Fin (Rdims (Hc + s'))),
                evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x) j
                  = evalAux S s' (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q)) (Fin.cast (dimsS s' hs1' hs2') j) :=
              fun j => congrFun IHeq j
            show layerMap (W' ⟨Hc + s', hbnd⟩) (b' ⟨Hc + s', hbnd⟩)
                  (evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x)) i
                = layerMap (S.W ⟨s', by omega⟩) (S.b ⟨s', by omega⟩)
                  (evalAux S s' (by omega)
                    (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q)))
                  (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i)
            simp only [layerMap]
            rw [show (W' ⟨Hc + s', hbnd⟩).mulVec (evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x)) i
                  = ∑ j : Fin (Rdims (Hc + s')), W' ⟨Hc + s', hbnd⟩ i j * evalAux C' (Hc + s') (by omega) (hR0.symm ▸ x) j from rfl]
            rw [show (S.W ⟨s', by omega⟩).mulVec (evalAux S s' (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))) (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i)
                  = ∑ k : Fin (S.dims s'), S.W ⟨s', by omega⟩ (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i) k * evalAux S s' (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q)) k from rfl]
            rw [Finset.sum_congr rfl (fun j _ => by rw [hW_entry i j, hEval j])]
            rw [sum_finCast (dimsS s' hs1' hs2') (fun k => S.W ⟨s', by omega⟩ (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i) k * evalAux S s' (by omega) (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q)) k)]
            rw [hb_entry i]
          have ht1' : (Hc + s') + 1 ≤ Hc + B + 1 := by omega
          have ht2' : s' + 1 ≤ B + 1 := by omega
          show evalAux C' ((Hc + s') + 1) ht1' (hR0.symm ▸ x) i
              = evalAux S (s' + 1) ht2' (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))
                  (Fin.cast (dimsS (Nat.succ s') hs1 hs2) i)
          rw [evalC'_succ (Hc + s') hbnd ht1' (hR0.symm ▸ x)]
          rw [evalS_succ s' ht2' (fun q => evalAux C (Hc + 1) le_rfl x (Fin.cast hcomp.symm q))]
          by_cases hb : s' + 1 = B + 1
          · rw [if_pos (show (Hc + s') + 1 = Hc + B + 1 by omega), if_pos hb]
            exact hlayer
          · rw [if_neg (show ¬ ((Hc + s') + 1 = Hc + B + 1) by omega), if_neg hb]
            rw [hlayer]
    rw [segS (B + 1) (by omega) (by omega)]
    rw [hround]
    rw [zEq]



  /- @proof-region region.target-node.session.e7b91d6b10ab3718 end -/

end Imported
end Statlib

