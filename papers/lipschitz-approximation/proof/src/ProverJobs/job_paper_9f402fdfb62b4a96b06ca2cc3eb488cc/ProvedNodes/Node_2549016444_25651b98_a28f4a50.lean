import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_1111707636_2ccf1e3b_753c6563

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2549016444_25651b98 : ∀ (D : ℕ) (hD : 1 ≤ D)
    (A : Net 0) (hA0 : A.dim 0 = 2) (hA1 : A.dim 1 = 3)
    (P : Net D) (hP0 : P.dim 0 = 3) (hPd : P.dim (D + 1) = 3)
    (B : Net 0) (hB0 : B.dim 0 = 3) (hB1 : B.dim 1 = 1),
    ∃ Theta : Net D, ∃ hTheta0 : Theta.dim 0 = 2, ∃ hTheta1 : Theta.dim (D + 1) = 1,
      (∀ l : ℕ, 1 ≤ l → l ≤ D → Theta.dim l = P.dim l) ∧
        (∀ v : Fin 2 → ℝ,
          Theta.eval (fun i => v (Fin.cast hTheta0 i))
              (Fin.cast hTheta1.symm (0 : Fin 1)) =
            B.eval
              (fun k =>
                P.eval
                  (fun j =>
                    A.eval (fun i => v (Fin.cast hA0 i))
                      (Fin.cast (hP0.trans hA1.symm) j))
                  (Fin.cast (hB0.trans hPd.symm) k))
              (Fin.cast hB1.symm (0 : Fin 1))) ∧
        rho Theta ≤ rho B * rho P * rho A := by
  /- @proof-region region.target-node.session.ae652aeb04432e5a begin -/
  intro D hD A hA0 hA1 P hP0 hPd B hB0 hB1
  let d : ℕ → ℕ := fun n => if n = 0 then A.dim 0 else if n = D + 1 then B.dim 1 else P.dim n
  have d_def : ∀ n : ℕ, d n = (if n = 0 then A.dim 0 else if n = D + 1 then B.dim 1 else P.dim n) :=
    fun n => rfl
  have eA : d 0 = A.dim 0 := by rw [d_def, if_pos rfl]
  have e1 : d 1 = P.dim 1 := by
    rw [d_def, if_neg (by omega : ¬ (1 = 0)), if_neg (by omega : ¬ (1 = D + 1))]
  have eDm : d D = P.dim D := by
    rw [d_def, if_neg (by omega : ¬ (D = 0)), if_neg (by omega : ¬ (D = D + 1))]
  have eD1 : d (D + 1) = B.dim 1 := by
    rw [d_def, if_neg (by omega : ¬ (D + 1 = 0)), if_pos rfl]
  let Acast : Matrix (Fin (P.dim 0)) (Fin (A.dim 0)) ℝ :=
    fun i j => A.W 0 (Fin.cast (hP0.trans hA1.symm) i) j
  let Ab : Fin (P.dim 0) → ℝ :=
    fun i => A.b 0 (Fin.cast (hP0.trans hA1.symm) i)
  let PDcast : Matrix (Fin (B.dim 0)) (Fin (P.dim D)) ℝ :=
    fun i j => P.W D (Fin.cast (hB0.trans hPd.symm) i) j
  let Pb : Fin (B.dim 0) → ℝ :=
    fun i => P.b D (Fin.cast (hB0.trans hPd.symm) i)
  let W : (l : ℕ) → Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ :=
    fun l =>
      if h0 : l = 0 then
        fun i j => (P.W 0 * Acast) (Fin.cast (by rw [h0]; exact e1) i)
          (Fin.cast (by rw [h0]; exact eA) j)
      else if hDl : l = D then
        fun i j => (B.W 0 * PDcast) (Fin.cast (by rw [hDl]; exact eD1) i)
          (Fin.cast (by rw [hDl]; exact eDm) j)
      else if hle : l ≤ D then
        fun i j => P.W l
          (Fin.cast (by rw [d_def, if_neg (by omega : ¬ (l + 1 = 0)), if_neg (by omega : ¬ (l + 1 = D + 1))]) i)
          (Fin.cast (by rw [d_def, if_neg h0, if_neg (by omega : ¬ (l = D + 1))]) j)
      else 0
  let bb : (l : ℕ) → Fin (d (l + 1)) → ℝ :=
    fun l =>
      if h0 : l = 0 then
        fun i => (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast (by rw [h0]; exact e1) i)
      else if hDl : l = D then
        fun i => (Matrix.mulVec (B.W 0) Pb + B.b 0) (Fin.cast (by rw [hDl]; exact eD1) i)
      else if hle : l ≤ D then
        fun i => P.b l
          (Fin.cast (by rw [d_def, if_neg (by omega : ¬ (l + 1 = 0)), if_neg (by omega : ¬ (l + 1 = D + 1))]) i)
      else 0
  let Theta : Net D := ⟨d, W, bb⟩
  have hTheta0 : Theta.dim 0 = 2 := by
    show d 0 = 2
    rw [eA]; exact hA0
  have hTheta1 : Theta.dim (D + 1) = 1 := by
    show d (D + 1) = 1
    rw [eD1]; exact hB1
  have hdim : ∀ l : ℕ, 1 ≤ l → l ≤ D → Theta.dim l = P.dim l := by
    intro l hl1 hlD
    show d l = P.dim l
    rw [d_def, if_neg (by omega : ¬ (l = 0)), if_neg (by omega : ¬ (l = D + 1))]
  refine ⟨Theta, hTheta0, hTheta1, hdim, ?_, ?_⟩
  · intro v
    set vA : Fin (A.dim 0) → ℝ := fun i => v (Fin.cast hA0 i) with hvA
    set w : Fin (d 0) → ℝ := fun i => v (Fin.cast hTheta0 i) with hw
    set uP : Fin (P.dim 0) → ℝ := fun j => A.eval vA (Fin.cast (hP0.trans hA1.symm) j) with huP
    let wA : Fin (A.dim 0) → ℝ := fun j => w (Fin.cast eA.symm j)
    have hwA : wA = vA := by
      funext j
      simp only [wA, hw, hvA]
      exact congrArg v (Fin.ext rfl)
    have hW0 : Theta.W 0 = fun i j => (P.W 0 * Acast) (Fin.cast e1 i) (Fin.cast eA j) := rfl
    have hb0 : Theta.b 0 = fun i => (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 i) := rfl
    have sum_cast {n m : ℕ} (h : n = m) (F : Fin m → ℝ) :
        (∑ j : Fin n, F (Fin.cast h j)) = ∑ c : Fin m, F c :=
      Equiv.sum_comp (finCongr h) F
    have hkey : Matrix.mulVec Acast wA + Ab = uP := by
      have h1 : Matrix.mulVec Acast wA = fun k => (A.W 0).mulVec wA (Fin.cast (hP0.trans hA1.symm) k) := rfl
      have h2 : Ab = fun k => A.b 0 (Fin.cast (hP0.trans hA1.symm) k) := rfl
      rw [h1, h2, hwA, huP]
      funext k
      rfl
    have hsub : Matrix.mulVec (fun i j => (P.W 0 * Acast) (Fin.cast e1 i) (Fin.cast eA j)) w
        = fun i => Matrix.mulVec (P.W 0 * Acast) wA (Fin.cast e1 i) := by
      funext i
      show (∑ j : Fin (d 0), (P.W 0 * Acast) (Fin.cast e1 i) (Fin.cast eA j) * w j)
          = ∑ c : Fin (A.dim 0), (P.W 0 * Acast) (Fin.cast e1 i) c * wA c
      rw [← sum_cast eA (fun c => (P.W 0 * Acast) (Fin.cast e1 i) c * wA c)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show wA (Fin.cast eA j) = w j from by
        show w (Fin.cast eA.symm (Fin.cast eA j)) = w j
        rw [show Fin.cast eA.symm (Fin.cast eA j) = j from Fin.ext rfl]]
    have hvec : Matrix.mulVec (P.W 0 * Acast) wA + (Matrix.mulVec (P.W 0) Ab + P.b 0)
        = Matrix.mulVec (P.W 0) uP + P.b 0 := by
      rw [← add_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hkey]
    have hbase : Matrix.mulVec (Theta.W 0) w + Theta.b 0
        = fun i => (Matrix.mulVec (P.W 0) uP + P.b 0) (Fin.cast e1 i) := by
      rw [hW0, hb0, hsub]
      rw [show (fun i => Matrix.mulVec (P.W 0 * Acast) wA (Fin.cast e1 i))
            + (fun i => (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 i))
            = fun i => (Matrix.mulVec (P.W 0 * Acast) wA + (Matrix.mulVec (P.W 0) Ab + P.b 0)) (Fin.cast e1 i)
          from rfl]
      rw [hvec]
    have relu_reindex {n m : ℕ} (h : n = m) (x : Fin m → ℝ) :
        reluVec (fun i => x (Fin.cast h i)) = fun i => reluVec x (Fin.cast h i) := by
      funext i; rfl
    have hWmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D) (i : Fin (d (k + 1))) (j : Fin (d k)),
        Theta.W k i j
          = P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) (Fin.cast (hdim k hk1 (by omega)) j) := by
      intro k hk1 hkD i j
      show W k i j = P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) (Fin.cast (hdim k hk1 (by omega)) j)
      simp only [W]
      rw [dif_neg (by omega : ¬ (k = 0)), dif_neg (by omega : ¬ (k = D)), dif_pos (by omega : k ≤ D)]
    have hbmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D) (i : Fin (d (k + 1))),
        Theta.b k i = P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i) := by
      intro k hk1 hkD i
      show bb k i = P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i)
      simp only [bb]
      rw [dif_neg (by omega : ¬ (k = 0)), dif_neg (by omega : ¬ (k = D)), dif_pos (by omega : k ≤ D)]
    have evalAux_zero : ∀ (N : Net D) (x : Fin (N.dim 0) → ℝ), N.evalAux 0 x = x := fun N x => rfl
    have evalAux_succ : ∀ (N : Net D) (k : ℕ) (x : Fin (N.dim 0) → ℝ),
        N.evalAux (k + 1) x = reluVec (affine N k (N.evalAux k x)) := fun N k x => rfl
    have haff : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D) (vP : Fin (P.dim k) → ℝ),
        affine Theta k (fun i => vP (Fin.cast (hdim k hk1 (by omega)) i))
          = fun i => affine P k vP (Fin.cast (hdim (k + 1) (by omega) hkD) i) := by
      intro k hk1 hkD vP
      have hmv : Matrix.mulVec (Theta.W k) (fun i => vP (Fin.cast (hdim k hk1 (by omega)) i))
          = fun i => Matrix.mulVec (P.W k) vP (Fin.cast (hdim (k + 1) (by omega) hkD) i) := by
        funext i
        rw [show (Matrix.mulVec (Theta.W k) (fun i => vP (Fin.cast (hdim k hk1 (by omega)) i))) i
            = ∑ j : Fin (d k), Theta.W k i j * vP (Fin.cast (hdim k hk1 (by omega)) j) from rfl,
          show Matrix.mulVec (P.W k) vP (Fin.cast (hdim (k + 1) (by omega) hkD) i)
            = ∑ c : Fin (P.dim k), P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) c * vP c from rfl]
        rw [show (∑ j : Fin (d k), Theta.W k i j * vP (Fin.cast (hdim k hk1 (by omega)) j))
            = ∑ j : Fin (d k), P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) (Fin.cast (hdim k hk1 (by omega)) j) * vP (Fin.cast (hdim k hk1 (by omega)) j)
          from Finset.sum_congr rfl (fun j _ => by rw [hWmid k hk1 hkD i j])]
        exact sum_cast (hdim k hk1 (by omega)) (fun c => P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) c * vP c)
      have hb : Theta.b k = fun i => P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i) :=
        funext (hbmid k hk1 hkD)
      simp only [affine, hmv, hb]
      rw [show (fun i => Matrix.mulVec (P.W k) vP (Fin.cast (hdim (k + 1) (by omega) hkD) i))
            + (fun i => P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i))
            = fun i => (Matrix.mulVec (P.W k) vP + P.b k) (Fin.cast (hdim (k + 1) (by omega) hkD) i) from rfl]
    have hcorr : ∀ (k : ℕ) (hkD : k ≤ D) (hk1 : 1 ≤ k),
        evalAux Theta k w = fun i => evalAux P k uP (Fin.cast (hdim k hk1 hkD) i) := by
      intro k
      induction k with
      | zero =>
        intro hkD hk1
        omega
      | succ k ih =>
        intro hkD hk1
        by_cases hk0 : k = 0
        · subst hk0
          have hP1 : evalAux P (0 + 1) uP = reluVec (Matrix.mulVec (P.W 0) uP + P.b 0) := by
            rw [evalAux_succ, evalAux_zero]
            simp only [affine]
          show reluVec (affine Theta 0 w) = fun i => evalAux P (0 + 1) uP (Fin.cast (hdim (0 + 1) hk1 hkD) i)
          rw [hP1]
          show reluVec (Matrix.mulVec (Theta.W 0) w + Theta.b 0)
            = fun i => reluVec (Matrix.mulVec (P.W 0) uP + P.b 0) (Fin.cast (hdim (0 + 1) hk1 hkD) i)
          rw [hbase, relu_reindex]
        · have hk1' : 1 ≤ k := by omega
          have hkle : k ≤ D := by omega
          show reluVec (affine Theta k (evalAux Theta k w))
            = fun i => evalAux P (k + 1) uP (Fin.cast (hdim (k + 1) hk1 hkD) i)
          rw [ih hkle hk1', haff k hk1' hkD (evalAux P k uP), relu_reindex]
          rfl
    let vP : Fin (P.dim D) → ℝ := evalAux P D uP
    have hWD : Theta.W D = fun i j => (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j) := by
      show W D = fun i j => (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j)
      simp only [W]
      rw [dif_neg (by omega : ¬ (D = 0)), dif_pos trivial]
    have hbD : Theta.b D = fun i => (Matrix.mulVec (B.W 0) Pb + B.b 0) (Fin.cast eD1 i) := by
      show bb D = fun i => (Matrix.mulVec (B.W 0) Pb + B.b 0) (Fin.cast eD1 i)
      simp only [bb]
      rw [dif_neg (by omega : ¬ (D = 0)), dif_pos trivial]
    have hsubD : Matrix.mulVec (fun i j => (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j))
          (fun j => vP (Fin.cast eDm j))
        = fun i => Matrix.mulVec (B.W 0 * PDcast) vP (Fin.cast eD1 i) := by
      funext i
      show (∑ j : Fin (d D), (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j) * vP (Fin.cast eDm j))
          = ∑ c : Fin (P.dim D), (B.W 0 * PDcast) (Fin.cast eD1 i) c * vP c
      exact sum_cast eDm (fun c => (B.W 0 * PDcast) (Fin.cast eD1 i) c * vP c)
    have hkeyD : Matrix.mulVec PDcast vP + Pb
        = fun k => (Matrix.mulVec (P.W D) vP + P.b D) (Fin.cast (hB0.trans hPd.symm) k) := by
      have h1 : Matrix.mulVec PDcast vP = fun k => (P.W D).mulVec vP (Fin.cast (hB0.trans hPd.symm) k) := rfl
      have h2 : Pb = fun k => P.b D (Fin.cast (hB0.trans hPd.symm) k) := rfl
      rw [h1, h2]
      funext k; rfl
    have hvecD : Matrix.mulVec (B.W 0 * PDcast) vP + (Matrix.mulVec (B.W 0) Pb + B.b 0)
        = Matrix.mulVec (B.W 0) (fun k => (Matrix.mulVec (P.W D) vP + P.b D) (Fin.cast (hB0.trans hPd.symm) k)) + B.b 0 := by
      rw [← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, hkeyD]
    have hlast : affine Theta D (fun j => vP (Fin.cast eDm j))
        = fun i => (Matrix.mulVec (B.W 0) (fun k => (Matrix.mulVec (P.W D) vP + P.b D) (Fin.cast (hB0.trans hPd.symm) k)) + B.b 0) (Fin.cast eD1 i) := by
      simp only [affine]
      rw [hWD, hbD, hsubD]
      rw [show (fun i => Matrix.mulVec (B.W 0 * PDcast) vP (Fin.cast eD1 i))
            + (fun i => (Matrix.mulVec (B.W 0) Pb + B.b 0) (Fin.cast eD1 i))
            = fun i => (Matrix.mulVec (B.W 0 * PDcast) vP + (Matrix.mulVec (B.W 0) Pb + B.b 0)) (Fin.cast eD1 i) from rfl]
      rw [hvecD]
    have hlast_gen : ∀ (hX : d D = P.dim D),
        affine Theta D (fun j => evalAux P D uP (Fin.cast hX j))
          = fun i => (Matrix.mulVec (B.W 0) (fun k => (Matrix.mulVec (P.W D) vP + P.b D) (Fin.cast (hB0.trans hPd.symm) k)) + B.b 0) (Fin.cast eD1 i) := by
      intro hX
      rw [show (fun j => evalAux P D uP (Fin.cast hX j)) = (fun j => vP (Fin.cast eDm j)) from by
        funext j
        show evalAux P D uP (Fin.cast hX j) = evalAux P D uP (Fin.cast eDm j)
        rw [show Fin.cast hX j = Fin.cast eDm j from Fin.ext rfl]]
      exact hlast
    have hfinal : Theta.eval w
        = fun i => B.eval (fun k => P.eval uP (Fin.cast (hB0.trans hPd.symm) k)) (Fin.cast eD1 i) := by
      show affine Theta D (evalAux Theta D w)
          = fun i => B.eval (fun k => P.eval uP (Fin.cast (hB0.trans hPd.symm) k)) (Fin.cast eD1 i)
      rw [hcorr D (le_refl D) hD, hlast_gen]
      rfl
    rw [hfinal]
    show B.eval (fun k => P.eval uP (Fin.cast (hB0.trans hPd.symm) k)) (Fin.cast eD1 (Fin.cast hTheta1.symm 0))
        = B.eval (fun k => P.eval uP (Fin.cast (hB0.trans hPd.symm) k)) (Fin.cast hB1.symm 0)
    rw [show Fin.cast eD1 (Fin.cast hTheta1.symm 0) = Fin.cast hB1.symm 0 from Fin.ext rfl]
  · have hln_nonneg : ∀ {D' : ℕ} (N : Net D') (l : ℕ), 0 ≤ layerNorm N l := by
      intro D' N l
      show 0 ≤ sSup {x : ℝ | ∃ I ∈ fam N (l + 1), ∃ J ∈ fam N l, x = subOpNorm (N.W l) I J}
      apply Real.sSup_nonneg
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      obtain ⟨I, -, J, -, rfl⟩ := hx
      exact norm_nonneg _
    have hrhoT : rho Theta = ∏ l ∈ Finset.range (D + 1), layerNorm Theta l := rfl
    have hrhoP : rho P = ∏ l ∈ Finset.range (D + 1), layerNorm P l := rfl
    have hrhoA : rho A = layerNorm A 0 := by simp [rho]
    have hrhoB : rho B = layerNorm B 0 := by simp [rho]
    have hbdAbove : ∀ {D' : ℕ} (N : Net D') (l : ℕ),
        BddAbove {x : ℝ | ∃ I ∈ fam N (l + 1), ∃ J ∈ fam N l, x = subOpNorm (N.W l) I J} := by
      intro D' N l
      apply Set.Finite.bddAbove
      set F : Finset ℝ := ((fam N (l + 1)).product (fam N l)).image
        (fun q => subOpNorm (N.W l) q.1 q.2) with hF
      apply Set.Finite.subset (Finset.finite_toSet F)
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      obtain ⟨I, hI, J, hJ, rfl⟩ := hx
      rw [hF]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(I, J), Finset.mem_product.mpr ⟨hI, hJ⟩, rfl⟩)
    have hreindex : ∀ {r r' p p' : ℕ} (h1 : r = r') (h2 : p = p')
        (W : Matrix (Fin r') (Fin p') ℝ) (I : Finset (Fin r)) (J : Finset (Fin p)),
        subOpNorm (fun (i : Fin r) (j : Fin p) => W (Fin.cast h1 i) (Fin.cast h2 j)) I J
          = subOpNorm W (I.image (Fin.cast h1)) (J.image (Fin.cast h2)) := by
      intro r r' p p' h1 h2 W I J
      subst h1
      subst h2
      simp
    have hWmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D) (i : Fin (d (k + 1))) (j : Fin (d k)),
        Theta.W k i j
          = P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) (Fin.cast (hdim k hk1 (by omega)) j) := by
      intro k hk1 hkD i j
      show W k i j = P.W k (Fin.cast (hdim (k + 1) (by omega) hkD) i) (Fin.cast (hdim k hk1 (by omega)) j)
      simp only [W]
      rw [dif_neg (by omega : ¬ (k = 0)), dif_neg (by omega : ¬ (k = D)), dif_pos (by omega : k ≤ D)]
    have hbmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D) (i : Fin (d (k + 1))),
        Theta.b k i = P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i) := by
      intro k hk1 hkD i
      show bb k i = P.b k (Fin.cast (hdim (k + 1) (by omega) hkD) i)
      simp only [bb]
      rw [dif_neg (by omega : ¬ (k = 0)), dif_neg (by omega : ¬ (k = D)), dif_pos (by omega : k ≤ D)]
    have hlnNet0 : ∀ (N : Net 0), layerNorm N 0 = subOpNorm (N.W 0) Finset.univ Finset.univ := by
      intro N
      have hf1 : fam N (0 + 1) = {Finset.univ} := by simp [fam]
      have hf0 : fam N 0 = {Finset.univ} := by simp [fam]
      have hset : {x : ℝ | ∃ I ∈ fam N (0 + 1), ∃ J ∈ fam N 0, x = subOpNorm (N.W 0) I J}
          = {subOpNorm (N.W 0) Finset.univ Finset.univ} := by
        rw [hf1, hf0]
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨I, rfl, J, rfl, rfl⟩; rfl
        · intro h; exact ⟨Finset.univ, rfl, Finset.univ, rfl, h⟩
      show sSup {x : ℝ | ∃ I ∈ fam N (0 + 1), ∃ J ∈ fam N 0, x = subOpNorm (N.W 0) I J}
        = subOpNorm (N.W 0) Finset.univ Finset.univ
      rw [hset]
      refine le_antisymm ?_ ?_
      · refine Real.sSup_le (fun x hx => ?_) (norm_nonneg _)
        rw [Set.mem_singleton_iff] at hx; rw [hx]
      · have hbdd : BddAbove {subOpNorm (N.W 0) Finset.univ Finset.univ} :=
          ⟨_, fun x hx => by rw [Set.mem_singleton_iff] at hx; rw [hx]⟩
        exact (Real.isLUB_sSup ⟨_, Set.mem_singleton _⟩ hbdd).1 (Set.mem_singleton _)






    have key : ∀ l ∈ Finset.range (D + 1),
        layerNorm Theta l ≤ (if l = 0 then layerNorm A 0 else 1) * layerNorm P l * (if l = D then layerNorm B 0 else 1) := by
      intro l hl
      refine Real.sSup_le ?_ ?_
      · intro x hx
        simp only [Set.mem_setOf_eq] at hx
        obtain ⟨I, hI, J, hJ, rfl⟩ := hx
        by_cases h0 : l = 0
        · subst h0
          have hJuniv : J = Finset.univ := by simpa [fam] using hJ
          rw [hJuniv, if_pos rfl, if_neg (by omega : ¬ ((0 : ℕ) = D)), mul_one]
          have hW0 : Theta.W 0 = fun i j => (P.W 0 * Acast) (Fin.cast e1 i) (Fin.cast eA j) := rfl
          rw [hW0, hreindex e1 eA (P.W 0 * Acast) I Finset.univ]
          have himg : Finset.univ.image (Fin.cast eA) = Finset.univ := by
            ext x
            constructor
            · intro _; exact Finset.mem_univ x
            · intro _
              rw [Finset.mem_image]
              exact ⟨Fin.cast (eA.symm) x, Finset.mem_univ _, Fin.ext rfl⟩
          rw [himg]
          have hI'P : I.image (Fin.cast e1) ∈ fam P (0 + 1) := by
            have hfamT : fam Theta (0 + 1) = admissibleIdx (Theta.W 0) (Theta.b 0) := by
              simp only [fam]
              rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = D + 1))]
            have hfamP : fam P (0 + 1) = admissibleIdx (P.W 0) (P.b 0) := by
              simp only [fam]
              rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = D + 1))]
            rw [hfamT] at hI
            rw [hfamP]
            simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
            obtain ⟨-, hIpred⟩ := hI
            refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
            intro i' hi' j' hj' hij
            rw [Finset.mem_image] at hi' hj'
            obtain ⟨a, ha, rfl⟩ := hi'
            obtain ⟨c, hc, rfl⟩ := hj'
            have hac : a ≠ c := fun h => hij (by rw [h])
            intro hcon
            have hrowfun : P.W 0 (Fin.cast e1 a) = -(P.W 0 (Fin.cast e1 c)) := by
              have := congrArg Prod.fst hcon
              simpa using this
            have hbias : P.b 0 (Fin.cast e1 a) = -(P.b 0 (Fin.cast e1 c)) := by
              have := congrArg Prod.snd hcon
              simpa using this
            have hWa : Theta.W 0 a = -Theta.W 0 c := by
              funext jj
              change Theta.W 0 a jj = -(Theta.W 0 c jj)
              have h1 : Theta.W 0 a jj
                  = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 a) x * Acast x (Fin.cast eA jj) := by
                show (P.W 0 * Acast) (Fin.cast e1 a) (Fin.cast eA jj) = _
                rw [Matrix.mul_apply]
              have h2 : Theta.W 0 c jj
                  = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 c) x * Acast x (Fin.cast eA jj) := by
                show (P.W 0 * Acast) (Fin.cast e1 c) (Fin.cast eA jj) = _
                rw [Matrix.mul_apply]
              rw [h1, h2, hrowfun, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
            have hbI : Theta.b 0 a = -Theta.b 0 c := by
              have h1 : Theta.b 0 a
                  = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 a) x * Ab x) + P.b 0 (Fin.cast e1 a) := by
                show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 a) = _
                rfl
              have h2 : Theta.b 0 c
                  = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 c) x * Ab x) + P.b 0 (Fin.cast e1 c) := by
                show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 c) = _
                rfl
              rw [h1, h2, hrowfun, hbias, neg_add]
              congr 1
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
            exact hIpred a ha c hc hac (by rw [hWa, hbI]; rfl)
          have hPW : subOpNorm (P.W 0) (I.image (Fin.cast e1)) Finset.univ ≤ layerNorm P 0 := by
            have hmem : subOpNorm (P.W 0) (I.image (Fin.cast e1)) Finset.univ
                ∈ {x : ℝ | ∃ I' ∈ fam P (0 + 1), ∃ J' ∈ fam P 0, x = subOpNorm (P.W 0) I' J'} :=
              ⟨I.image (Fin.cast e1), hI'P, Finset.univ, by simp [fam], rfl⟩
            exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdAbove P 0)).1 hmem
          have hAcast : subOpNorm Acast Finset.univ Finset.univ ≤ layerNorm A 0 := by
            rw [hlnNet0 A]
            have himg_h1 : (Finset.univ : Finset (Fin (P.dim 0))).image (Fin.cast (hP0.trans hA1.symm)) = Finset.univ := by
              ext x
              constructor
              · intro _; exact Finset.mem_univ x
              · intro _
                rw [Finset.mem_image]
                exact ⟨Fin.cast (hP0.trans hA1.symm).symm x, Finset.mem_univ _, Fin.ext rfl⟩
            have himg_rfl : (Finset.univ : Finset (Fin (A.dim 0))).image (Fin.cast (rfl : A.dim 0 = A.dim 0)) = Finset.univ := by
              ext x
              constructor
              · intro _; exact Finset.mem_univ x
              · intro _
                rw [Finset.mem_image]
                exact ⟨x, Finset.mem_univ _, Fin.ext rfl⟩
            have heq := hreindex (hP0.trans hA1.symm) (rfl : A.dim 0 = A.dim 0) (A.W 0)
              (Finset.univ : Finset (Fin (P.dim 0))) (Finset.univ : Finset (Fin (A.dim 0)))
            rw [himg_h1, himg_rfl] at heq
            exact le_of_eq heq
          have hmulti := statopia_math_node_1111707636_2ccf1e3b (P.dim 1) (P.dim 0) (A.dim 0) (P.W 0) Acast (I.image (Fin.cast e1)) Finset.univ
          calc subOpNorm (P.W 0 * Acast) (I.image (Fin.cast e1)) Finset.univ
              ≤ subOpNorm (P.W 0) (I.image (Fin.cast e1)) Finset.univ * subOpNorm Acast Finset.univ Finset.univ := hmulti
            _ ≤ layerNorm P 0 * layerNorm A 0 := mul_le_mul hPW hAcast (norm_nonneg _) (hln_nonneg P 0)
            _ = layerNorm A 0 * layerNorm P 0 := mul_comm _ _
        · by_cases hDl : l = D
          · subst hDl
            have hIuniv : I = Finset.univ := by simpa [fam] using hI
            rw [hIuniv, if_neg h0, if_pos rfl, one_mul]
            have hWD2 : Theta.W l = fun i j => (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j) := by
              show W l = fun i j => (B.W 0 * PDcast) (Fin.cast eD1 i) (Fin.cast eDm j)
              simp only [W]
              rw [dif_neg (by omega : ¬ (l = 0)), dif_pos trivial]
            rw [hWD2, hreindex eD1 eDm (B.W 0 * PDcast) Finset.univ J]
            have hJ'P : J.image (Fin.cast eDm) ∈ fam P l := by
              obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
              by_cases hm0 : m = 0
              · subst hm0
                have hfamT1 : fam Theta (0 + 1) = admissibleIdx (Theta.W 0) (Theta.b 0) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = (0 + 1) + 1))]
                have hfamP1 : fam P (0 + 1) = admissibleIdx (P.W 0) (P.b 0) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = (0 + 1) + 1))]
                rw [hfamT1] at hJ
                rw [hfamP1]
                simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
                obtain ⟨-, hJpred⟩ := hJ
                refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
                intro i' hi' j' hj' hij
                rw [Finset.mem_image] at hi' hj'
                obtain ⟨a, ha, rfl⟩ := hi'
                obtain ⟨c, hc, rfl⟩ := hj'
                have hac : a ≠ c := fun h => hij (by rw [h])
                intro hcon
                have hrowfun : P.W 0 (Fin.cast e1 a) = -(P.W 0 (Fin.cast e1 c)) := by
                  have := congrArg Prod.fst hcon
                  simpa using this
                have hbias : P.b 0 (Fin.cast e1 a) = -(P.b 0 (Fin.cast e1 c)) := by
                  have := congrArg Prod.snd hcon
                  simpa using this
                have hWa : Theta.W 0 a = -Theta.W 0 c := by
                  funext jj
                  change Theta.W 0 a jj = -(Theta.W 0 c jj)
                  have h1 : Theta.W 0 a jj
                      = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 a) x * Acast x (Fin.cast eA jj) := by
                    show (P.W 0 * Acast) (Fin.cast e1 a) (Fin.cast eA jj) = _
                    rw [Matrix.mul_apply]
                  have h2 : Theta.W 0 c jj
                      = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 c) x * Acast x (Fin.cast eA jj) := by
                    show (P.W 0 * Acast) (Fin.cast e1 c) (Fin.cast eA jj) = _
                    rw [Matrix.mul_apply]
                  rw [h1, h2, hrowfun, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
                have hbI : Theta.b 0 a = -Theta.b 0 c := by
                  have h1 : Theta.b 0 a
                      = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 a) x * Ab x) + P.b 0 (Fin.cast e1 a) := by
                    show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 a) = _
                    rfl
                  have h2 : Theta.b 0 c
                      = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast e1 c) x * Ab x) + P.b 0 (Fin.cast e1 c) := by
                    show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 c) = _
                    rfl
                  rw [h1, h2, hrowfun, hbias, neg_add]
                  congr 1
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
                exact hJpred a ha c hc hac (by rw [hWa, hbI]; rfl)
              · have hm1 : 1 ≤ m := by omega
                have hfamT : fam Theta (m + 1) = admissibleIdx (Theta.W m) (Theta.b m) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (m + 1 = 0)), dif_neg (by omega : ¬ (m + 1 = (m + 1) + 1))]
                  rfl
                have hfamP : fam P (m + 1) = admissibleIdx (P.W m) (P.b m) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (m + 1 = 0)), dif_neg (by omega : ¬ (m + 1 = (m + 1) + 1))]
                  rfl
                rw [hfamT] at hJ
                rw [hfamP]
                simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
                obtain ⟨-, hJpred⟩ := hJ
                refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
                intro i' hi' j' hj' hij
                rw [Finset.mem_image] at hi' hj'
                obtain ⟨a, ha, rfl⟩ := hi'
                obtain ⟨c, hc, rfl⟩ := hj'
                have hac : a ≠ c := fun h => hij (by rw [h])
                intro hcon
                have hrowfun : P.W m (Fin.cast (hdim (m + 1) (by omega) (by omega)) a)
                    = -(P.W m (Fin.cast (hdim (m + 1) (by omega) (by omega)) c)) := by
                  have := congrArg Prod.fst hcon
                  simpa using this
                have hWa : Theta.W m a = -Theta.W m c := by
                  funext jj
                  change Theta.W m a jj = -(Theta.W m c jj)
                  rw [hWmid m hm1 (by omega) a jj, hWmid m hm1 (by omega) c jj]
                  simpa using congrFun hrowfun (Fin.cast (hdim m hm1 (by omega)) jj)
                have hba : Theta.b m a = -Theta.b m c := by
                  rw [hbmid m hm1 (by omega) a, hbmid m hm1 (by omega) c]
                  have := congrArg Prod.snd hcon
                  simpa using this
                exact hJpred a ha c hc hac (by rw [hWa, hba]; rfl)
            have himgD : (Finset.univ : Finset (Fin (d (l + 1)))).image (Fin.cast eD1) = Finset.univ := by
              ext x
              constructor
              · intro _; exact Finset.mem_univ x
              · intro _
                rw [Finset.mem_image]
                exact ⟨Fin.cast eD1.symm x, Finset.mem_univ _, Fin.ext rfl⟩
            rw [himgD]
            have hPD : subOpNorm PDcast Finset.univ (J.image (Fin.cast eDm)) ≤ layerNorm P l := by
              have himg1 : (Finset.univ : Finset (Fin (B.dim 0))).image (Fin.cast (hB0.trans hPd.symm)) = Finset.univ := by
                ext x
                constructor
                · intro _; exact Finset.mem_univ x
                · intro _
                  rw [Finset.mem_image]
                  exact ⟨Fin.cast (hB0.trans hPd.symm).symm x, Finset.mem_univ _, Fin.ext rfl⟩
              have himg2 : (J.image (Fin.cast eDm)).image (Fin.cast (rfl : P.dim l = P.dim l)) = J.image (Fin.cast eDm) := by
                ext x
                constructor
                · intro hx
                  rw [Finset.mem_image] at hx
                  obtain ⟨y, hy, hyx⟩ := hx
                  rw [Finset.mem_image] at hy
                  obtain ⟨a, ha, hay⟩ := hy
                  rw [Finset.mem_image]
                  refine ⟨a, ha, ?_⟩
                  rw [hay, show y = Fin.cast (rfl : P.dim l = P.dim l) y from Fin.ext rfl]
                  exact hyx
                · intro hx
                  rw [Finset.mem_image]
                  refine ⟨x, hx, ?_⟩
                  exact Fin.ext rfl
              have heq : subOpNorm PDcast Finset.univ (J.image (Fin.cast eDm)) = subOpNorm (P.W l) Finset.univ (J.image (Fin.cast eDm)) := by
                have hraw := hreindex (hB0.trans hPd.symm) (rfl : P.dim l = P.dim l) (P.W l)
                  (Finset.univ : Finset (Fin (B.dim 0))) (J.image (Fin.cast eDm))
                rw [himg1, himg2] at hraw
                exact hraw
              rw [heq]
              have hunivP : (Finset.univ : Finset (Fin (P.dim (l + 1)))) ∈ fam P (l + 1) := by
                rw [fam]
                rw [dif_neg (by omega : ¬ (l + 1 = 0)), dif_pos (rfl : l + 1 = l + 1)]
                exact Finset.mem_singleton_self _
              have hmem : subOpNorm (P.W l) Finset.univ (J.image (Fin.cast eDm))
                  ∈ {x : ℝ | ∃ I' ∈ fam P (l + 1), ∃ J' ∈ fam P l, x = subOpNorm (P.W l) I' J'} :=
                ⟨Finset.univ, hunivP, J.image (Fin.cast eDm), hJ'P, rfl⟩
              exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdAbove P l)).1 hmem
            have hBW : subOpNorm (B.W 0) Finset.univ Finset.univ ≤ layerNorm B 0 := le_of_eq (hlnNet0 B).symm
            have hmulti := statopia_math_node_1111707636_2ccf1e3b (B.dim 1) (B.dim 0) (P.dim l) (B.W 0) PDcast Finset.univ (J.image (Fin.cast eDm))
            calc subOpNorm (B.W 0 * PDcast) Finset.univ (J.image (Fin.cast eDm))
                ≤ subOpNorm (B.W 0) Finset.univ Finset.univ * subOpNorm PDcast Finset.univ (J.image (Fin.cast eDm)) := hmulti
              _ ≤ layerNorm B 0 * layerNorm P l := mul_le_mul hBW hPD (norm_nonneg _) (hln_nonneg B 0)
              _ = layerNorm P l * layerNorm B 0 := mul_comm _ _
          · rw [if_neg h0, if_neg hDl, one_mul, mul_one]
            have hlt : l < D + 1 := Finset.mem_range.mp hl
            have hk1 : 1 ≤ l := by omega
            have hkD : l + 1 ≤ D := by omega
            have hsub : subOpNorm (Theta.W l) I J
                = subOpNorm (P.W l) (I.image (Fin.cast (hdim (l + 1) (by omega) hkD)))
                    (J.image (Fin.cast (hdim l hk1 (by omega)))) := by
              rw [show Theta.W l = (fun i j => P.W l (Fin.cast (hdim (l + 1) (by omega) hkD) i)
                  (Fin.cast (hdim l hk1 (by omega)) j)) from by
                funext i j
                show W l i j = P.W l (Fin.cast (hdim (l + 1) (by omega) hkD) i) (Fin.cast (hdim l hk1 (by omega)) j)
                simp only [W]
                rw [dif_neg (by omega : ¬ (l = 0)), dif_neg (by omega : ¬ (l = D)), dif_pos (by omega : l ≤ D)]]
              exact hreindex (hdim (l + 1) (by omega) hkD) (hdim l hk1 (by omega)) (P.W l) I J
            rw [hsub]
            have hI' : I.image (Fin.cast (hdim (l + 1) (by omega) hkD)) ∈ fam P (l + 1) := by
              have hfamT : fam Theta (l + 1) = admissibleIdx (Theta.W l) (Theta.b l) := by
                simp only [fam]
                rw [dif_neg (by omega : ¬ (l + 1 = 0)), dif_neg (by omega : ¬ (l + 1 = D + 1))]
                rfl
              have hfamP : fam P (l + 1) = admissibleIdx (P.W l) (P.b l) := by
                simp only [fam]
                rw [dif_neg (by omega : ¬ (l + 1 = 0)), dif_neg (by omega : ¬ (l + 1 = D + 1))]
                rfl
              rw [hfamT] at hI
              rw [hfamP]
              simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
              obtain ⟨-, hIpred⟩ := hI
              refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
              intro i' hi' j' hj' hij
              rw [Finset.mem_image] at hi' hj'
              obtain ⟨a, ha, rfl⟩ := hi'
              obtain ⟨c, hc, rfl⟩ := hj'
              have hac : a ≠ c := fun h => hij (by rw [h])
              intro hcon
              have hrowfun : P.W l (Fin.cast (hdim (l + 1) (by omega) hkD) a)
                  = -(P.W l (Fin.cast (hdim (l + 1) (by omega) hkD) c)) := by
                have := congrArg Prod.fst hcon
                simpa using this
              have hWa : Theta.W l a = -Theta.W l c := by
                funext jj
                change Theta.W l a jj = -(Theta.W l c jj)
                rw [hWmid l hk1 hkD a jj, hWmid l hk1 hkD c jj]
                simpa using congrFun hrowfun (Fin.cast (hdim l hk1 (by omega)) jj)
              have hba : Theta.b l a = -Theta.b l c := by
                rw [hbmid l hk1 hkD a, hbmid l hk1 hkD c]
                have := congrArg Prod.snd hcon
                simpa using this
              exact hIpred a ha c hc hac (by rw [hWa, hba]; rfl)
            have hJ' : J.image (Fin.cast (hdim l hk1 (by omega))) ∈ fam P l := by
              obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
              by_cases hm0 : m = 0
              · subst hm0
                have hfamT1 : fam Theta (0 + 1) = admissibleIdx (Theta.W 0) (Theta.b 0) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = D + 1))]
                have hfamP1 : fam P (0 + 1) = admissibleIdx (P.W 0) (P.b 0) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (0 + 1 = 0)), dif_neg (by omega : ¬ (0 + 1 = D + 1))]
                rw [hfamT1] at hJ
                rw [hfamP1]
                simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
                obtain ⟨-, hJpred⟩ := hJ
                refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
                intro i' hi' j' hj' hij
                rw [Finset.mem_image] at hi' hj'
                obtain ⟨a, ha, rfl⟩ := hi'
                obtain ⟨c, hc, rfl⟩ := hj'
                have hac : a ≠ c := fun h => hij (by rw [h])
                intro hcon
                have hrowfun : P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) a)
                    = -(P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) c)) := by
                  have := congrArg Prod.fst hcon
                  simpa using this
                have hbias : P.b 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) a)
                    = -(P.b 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) c)) := by
                  have := congrArg Prod.snd hcon
                  simpa using this
                have hWa : Theta.W 0 a = -Theta.W 0 c := by
                  funext jj
                  change Theta.W 0 a jj = -(Theta.W 0 c jj)
                  have h1 : Theta.W 0 a jj
                      = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) a) x
                          * Acast x (Fin.cast eA jj) := by
                    show (P.W 0 * Acast) (Fin.cast e1 a) (Fin.cast eA jj) = _
                    rw [Matrix.mul_apply]
                  have h2 : Theta.W 0 c jj
                      = ∑ x : Fin (P.dim 0), P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) c) x
                          * Acast x (Fin.cast eA jj) := by
                    show (P.W 0 * Acast) (Fin.cast e1 c) (Fin.cast eA jj) = _
                    rw [Matrix.mul_apply]
                  rw [h1, h2, hrowfun, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
                have hbI : Theta.b 0 a = -Theta.b 0 c := by
                  have h1 : Theta.b 0 a
                      = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) a) x * Ab x)
                          + P.b 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) a) := by
                    show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 a) = _
                    rw [show Fin.cast e1 a = Fin.cast (hdim (0 + 1) hk1 (by omega)) a from Fin.ext rfl]
                    rfl
                  have h2 : Theta.b 0 c
                      = (∑ x : Fin (P.dim 0), P.W 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) c) x * Ab x)
                          + P.b 0 (Fin.cast (hdim (0 + 1) hk1 (by omega)) c) := by
                    show (Matrix.mulVec (P.W 0) Ab + P.b 0) (Fin.cast e1 c) = _
                    rw [show Fin.cast e1 c = Fin.cast (hdim (0 + 1) hk1 (by omega)) c from Fin.ext rfl]
                    rfl
                  rw [h1, h2, hrowfun, hbias, neg_add]
                  congr 1
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by simp [neg_mul])
                exact hJpred a ha c hc hac (by rw [hWa, hbI]; rfl)
              · have hm1 : 1 ≤ m := by omega
                have hmD : m + 1 ≤ D := by omega
                have hfamT : fam Theta (m + 1) = admissibleIdx (Theta.W m) (Theta.b m) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (m + 1 = 0)), dif_neg (by omega : ¬ (m + 1 = D + 1))]
                  rfl
                have hfamP : fam P (m + 1) = admissibleIdx (P.W m) (P.b m) := by
                  simp only [fam]
                  rw [dif_neg (by omega : ¬ (m + 1 = 0)), dif_neg (by omega : ¬ (m + 1 = D + 1))]
                  rfl
                rw [hfamT] at hJ
                rw [hfamP]
                simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
                obtain ⟨-, hJpred⟩ := hJ
                refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
                intro i' hi' j' hj' hij
                rw [Finset.mem_image] at hi' hj'
                obtain ⟨a, ha, rfl⟩ := hi'
                obtain ⟨c, hc, rfl⟩ := hj'
                have hac : a ≠ c := fun h => hij (by rw [h])
                intro hcon
                have hrowfun : P.W m (Fin.cast (hdim (m + 1) (by omega) hmD) a)
                    = -(P.W m (Fin.cast (hdim (m + 1) (by omega) hmD) c)) := by
                  have := congrArg Prod.fst hcon
                  simpa using this
                have hWa : Theta.W m a = -Theta.W m c := by
                  funext jj
                  change Theta.W m a jj = -(Theta.W m c jj)
                  rw [hWmid m hm1 hmD a jj, hWmid m hm1 hmD c jj]
                  simpa using congrFun hrowfun (Fin.cast (hdim m hm1 (by omega)) jj)
                have hba : Theta.b m a = -Theta.b m c := by
                  rw [hbmid m hm1 hmD a, hbmid m hm1 hmD c]
                  have := congrArg Prod.snd hcon
                  simpa using this
                exact hJpred a ha c hc hac (by rw [hWa, hba]; rfl)
            have hmem : subOpNorm (P.W l) (I.image (Fin.cast (hdim (l + 1) (by omega) hkD)))
                (J.image (Fin.cast (hdim l hk1 (by omega))))
                ∈ {x : ℝ | ∃ A ∈ fam P (l + 1), ∃ B ∈ fam P l, x = subOpNorm (P.W l) A B} :=
              ⟨I.image (Fin.cast (hdim (l + 1) (by omega) hkD)), hI',
                J.image (Fin.cast (hdim l hk1 (by omega))), hJ', rfl⟩
            exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdAbove P l)).1 hmem
      · have h1 : 0 ≤ (if l = 0 then layerNorm A 0 else 1) := by
          by_cases h : l = 0
          · rw [if_pos h]; exact hln_nonneg A 0
          · rw [if_neg h]; norm_num
        have h2 : 0 ≤ layerNorm P l := hln_nonneg P l
        have h3 : 0 ≤ (if l = D then layerNorm B 0 else 1) := by
          by_cases h : l = D
          · rw [if_pos h]; exact hln_nonneg B 0
          · rw [if_neg h]; norm_num
        exact mul_nonneg (mul_nonneg h1 h2) h3
    have hprod0 : ∏ l ∈ Finset.range (D + 1), (if l = 0 then layerNorm A 0 else 1) = layerNorm A 0 := by
      rw [Finset.prod_range_succ', if_pos rfl]
      rw [show (∏ l ∈ Finset.range D, (if l + 1 = 0 then layerNorm A 0 else 1)) = 1 from
        Finset.prod_eq_one (fun l _ => by rw [if_neg (by omega : l + 1 ≠ 0)])]
      rw [one_mul]
    have hprodD : ∏ l ∈ Finset.range (D + 1), (if l = D then layerNorm B 0 else 1) = layerNorm B 0 := by
      rw [Finset.prod_range_succ, if_pos rfl]
      rw [show (∏ l ∈ Finset.range D, (if l = D then layerNorm B 0 else 1)) = 1 from
        Finset.prod_eq_one (fun l hl => by rw [if_neg (by rw [Finset.mem_range] at hl; omega : l ≠ D)])]
      rw [one_mul]
    rw [hrhoT, hrhoP, hrhoA, hrhoB]
    calc ∏ l ∈ Finset.range (D + 1), layerNorm Theta l
        ≤ ∏ l ∈ Finset.range (D + 1), ((if l = 0 then layerNorm A 0 else 1) * layerNorm P l * (if l = D then layerNorm B 0 else 1)) := by
          refine Finset.prod_le_prod (fun l _ => hln_nonneg Theta l) (fun l hl => key l hl)
      _ = (∏ l ∈ Finset.range (D + 1), (if l = 0 then layerNorm A 0 else 1)) * (∏ l ∈ Finset.range (D + 1), layerNorm P l) * (∏ l ∈ Finset.range (D + 1), (if l = D then layerNorm B 0 else 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = layerNorm A 0 * (∏ l ∈ Finset.range (D + 1), layerNorm P l) * layerNorm B 0 := by
          rw [hprod0, hprodD]
      _ = layerNorm B 0 * (∏ l ∈ Finset.range (D + 1), layerNorm P l) * layerNorm A 0 := by ring
  /- @proof-region region.target-node.session.ae652aeb04432e5a end -/

end Statlib.Imported

