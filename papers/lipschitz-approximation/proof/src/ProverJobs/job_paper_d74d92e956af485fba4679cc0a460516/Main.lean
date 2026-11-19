import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ExternalNodes.Node_b00787159da34110b96c
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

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

theorem paper_d74d92e956af485fba4679cc0a460516 (k D : ℕ) (hk : 2 ≤ k) (hD : 1 ≤ D) :
    (∃ φ : (Fin k → ℝ) → ℝ,
        SSNN (mOf k * DkOf k D) (10 * k) k
          ((6 * Real.sqrt (2 * Real.exp 1)) ^ (mOf k)) φ ∧
        (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ), 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ),
          (∏ j : Fin k, x j) = 0 → φ x = 0) ∧
        cubeSup k (fun x => φ x - ∏ j : Fin k, x j) ≤
          9 * ((2.1 : ℝ) ^ (mOf k) - 1) * twoPowNeg (2 * DkOf k D)) ∧
      (∀ B : ℕ, 1 ≤ B → ∃ φ : (Fin k → ℝ) → ℝ,
        SSNN (mOf k * B) (10 * k) k
          ((3 * Real.sqrt (2 * Real.exp 1)) ^ (mOf k)) φ ∧
        (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ), 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ),
          (∏ j : Fin k, x j) = 0 → φ x = 0) ∧
        cubeSup k (fun x => φ x - ∏ j : Fin k, x j) ≤
          6 * ((2 : ℝ) ^ (mOf k) - 1) * twoPowNeg (2 * B))
:= by
  /- @proof-region region.root.84339bbe143f begin -/
  have hmOf_eq : mOf k = Nat.clog 2 k := by
    unfold mOf
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast]
  have hm1 : 1 ≤ mOf k := by
    rw [hmOf_eq]
    exact Nat.clog_pos (b := 2) (n := k) (by norm_num) (by omega)
  have hkm : k ≤ 2 ^ mOf k := by
    rw [hmOf_eq]
    exact Nat.le_pow_clog (x := k) (by norm_num)
  have hmk : 2 ^ (mOf k - 1) < k := by
    rw [hmOf_eq]
    exact Nat.pow_pred_clog_lt_self (x := k) (by norm_num) (by omega)
  have gadget : ∀ B : ℕ, 1 ≤ B →
      ∃ (N : Net B) (h0 : N.dims 0 = 2) (h1 : N.dims (B + 1) = 1),
        (∀ t : ℕ, t ≤ B + 1 → N.dims t ≤ 9) ∧
        rho N ≤ 3 * Real.sqrt (2 * Real.exp 1) ∧
        (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          |evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v)) - u * v|
            ≤ 6 * twoPowNeg (2 * B)) ∧
        (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          0 ≤ evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v)) ∧
            evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v)) ≤ 1) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then (0 : ℝ) else t)) = 0) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then t else (0 : ℝ))) = 0) := by
    intro B hB
    obtain ⟨Θ, hE, hRng, hZL, hZR⟩ :=
      PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.paper_9f402fdfb62b4a96b06ca2cc3eb488cc B hB
    let N : Net B := ⟨Θ.net.1, fun t => Θ.net.2 t.1, fun t => Θ.net.3 t.1⟩
    have hN0 : N.dims 0 = 2 := Θ.2
    have hN1 : N.dims (B + 1) = 1 := Θ.3
    have hNw : ∀ t : ℕ, t ≤ B + 1 → N.dims t ≤ 9 := Θ.4
    have hr : rho N ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
      have hrhoeq : rho N =
          PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.rho Θ.net := by
        simp only [rho,
          PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.rho]
        rw [← Fin.prod_univ_eq_prod_range]
        apply Finset.prod_congr rfl
        intro t _
        obtain ⟨n, hn⟩ := t
        have hnB : n ≤ B := by omega
        have hfamI : ∀ (m : ℕ) (h : m ≤ B), ∀ J : Finset (Fin (N.dims m)),
            (J ∈ Icols N m h ↔
              J ∈ PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam Θ.net m) := by
          intro m h
          cases m with
          | zero =>
            intro J
            simp [Icols,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam]
          | succ j =>
            have hjB : j ≠ B := by omega
            intro J
            dsimp only [N]
            simp [Icols, admissible,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.admissibleIdx,
              hjB]
        have hfamR : ∀ (m : ℕ) (h : m ≤ B), ∀ I : Finset (Fin (N.dims (m + 1))),
            (I ∈ Irows N m h ↔
              I ∈ PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam Θ.net (m + 1)) := by
          intro m h
          by_cases hm : m = B
          · subst hm
            intro I
            simp [Irows,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam]
          · intro I
            dsimp only [N]
            simp [Irows, admissible, hm,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.admissibleIdx]
        have test : ∀ (I : Finset (Fin (N.dims (n + 1)))) (J : Finset (Fin (N.dims n))),
            matOpNorm ((N.W ⟨n, hn⟩).submatrix (fun i : {i // i ∈ I} => i.1)
                (fun j : {j // j ∈ J} => j.1))
              = PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.subOpNorm
                  (Θ.net.W n) I J := by
          intro I J
          rfl
        simp only [ssnpAt,
          PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.layerNorm]
        congr 1
        ext y
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨I, hI, J, hJ, rfl⟩
          exact ⟨I, (hfamR n hnB I).mp hI, J, (hfamI n hnB J).mp hJ, test I J⟩
        · rintro ⟨I, hI, J, hJ, rfl⟩
          exact ⟨I, (hfamR n hnB I).mpr hI, J, (hfamI n hnB J).mpr hJ, (test I J).symm⟩
      rw [hrhoeq]
      exact Θ.5
    have hev : ∀ (u v : ℝ),
        evalScalar N hN1 (hN0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v))
          = Θ.toFun u v := by
      intro u v
      have key : ∀ (n : ℕ) (h : n = 2) (i : Fin n),
          ((h.symm ▸ (fun j : Fin 2 => if j = (0 : Fin 2) then u else v)) : Fin n → ℝ) i
            = (fun j : Fin 2 => if j = (0 : Fin 2) then u else v) ⟨i.1, by omega⟩ := by
        intro n h i
        cases h
        rfl
      have hX : (hN0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v) :
          Fin (N.dims 0) → ℝ) = Θ.inVec u v := by
        funext i
        obtain ⟨j, hj⟩ := i
        have hj2 : j < 2 := by rw [← hN0]; exact hj
        refine (key (N.dims 0) hN0 ⟨j, hj⟩).trans ?_
        interval_cases j <;>
          simp [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep.inVec]
      rw [hX]
      have hloc : ∀ (t : ℕ) (ht : t ≤ B), evalAux N t (by omega) (Θ.inVec u v)
          = PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.evalAux Θ.net t (Θ.inVec u v) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have htB : t ≤ B := by omega
          rw [show evalAux N (t + 1) (by omega) (Θ.inVec u v)
              = fun i => max (layerMap (N.W ⟨t, by omega⟩) (N.b ⟨t, by omega⟩)
                  (evalAux N t (by omega) (Θ.inVec u v)) i) 0 from by
            simp only [evalAux, if_neg (by omega : ¬ (t + 1 = B + 1))]]
          rw [ih htB]
          simp only [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.evalAux]
          funext i
          simp only [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.reluVec,
            layerMap]
          have hrelu : ∀ z : ℝ,
              PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.relu z
                = max z 0 :=
            fun z => rfl
          have haff : ∀ y : Fin (Θ.net.dim t) → ℝ,
              Θ.net.affine t y = (Θ.net.W t).mulVec y + Θ.net.b t := fun y => rfl
          rw [hrelu, haff]
          rfl
      simp only [evalScalar,
        PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep.toFun,
        PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.eval,
        PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.affine]
      rw [show evalAux N (B + 1) le_rfl (Θ.inVec u v)
          = fun i => layerMap (N.W ⟨B, by omega⟩) (N.b ⟨B, by omega⟩)
              (evalAux N B (by omega) (Θ.inVec u v)) i from by
        simp only [evalAux]
        rw [if_pos trivial]]
      rw [hloc B le_rfl]
      rfl
    have h2 : (6 : ℝ) * (2 : ℝ) ^ (-(2 * (B : ℤ))) = 6 * twoPowNeg (2 * B) := by
      rw [twoPowNeg, zpow_neg,
        show (2 : ℤ) * (B : ℤ) = ((2 * B : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    refine ⟨N, hN0, hN1, hNw, hr, ?_, ?_, ?_, ?_⟩
    · intro u v hu hu1 hv hv1
      rw [hev u v, ← h2]
      exact hE u (Set.mem_Icc.mpr ⟨hu, hu1⟩) v (Set.mem_Icc.mpr ⟨hv, hv1⟩)
    · intro u v hu hu1 hv hv1
      rw [hev u v]
      exact hRng u (Set.mem_Icc.mpr ⟨hu, hu1⟩) v (Set.mem_Icc.mpr ⟨hv, hv1⟩)
    · intro t ht ht1
      rw [hev (0 : ℝ) t]
      exact hZL t (Set.mem_Icc.mpr ⟨ht, ht1⟩)
    · intro t ht ht1
      rw [hev t 0]
      exact hZR t (Set.mem_Icc.mpr ⟨ht, ht1⟩)
  have hmain : ∀ B : ℕ, 1 ≤ B → ∃ φ : (Fin k → ℝ) → ℝ,
      SSNN (mOf k * B) (10 * k) k ((3 * Real.sqrt (2 * Real.exp 1)) ^ (mOf k)) φ ∧
      (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ), 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ), (∏ j : Fin k, x j) = 0 → φ x = 0) ∧
      cubeSup k (fun x => φ x - ∏ j : Fin k, x j) ≤
        6 * ((2 : ℝ) ^ (mOf k) - 1) * twoPowNeg (2 * B) := by
    intro B hB
    obtain ⟨N, h0, h1, hwidth, hrho, hErr, hRange, hZL, hZR⟩ := gadget B hB
    let psi : ℝ → ℝ → ℝ :=
      fun u v => evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v))
    have hSSNN : SSNN (mOf k * B) (10 * k) k ((3 * Real.sqrt (2 * Real.exp 1)) ^ (mOf k))
        (dyadicPhi psi k (mOf k)) :=
      statopia_math_node_1051917616_c6babf79 k (mOf k) B hk hm1 hkm hmk hB N h0 h1 hwidth hrho
    have hpt : ∀ x ∈ Set.Icc (0 : Fin k → ℝ) (1 : Fin k → ℝ),
        (0 ≤ dyadicPhi psi k (mOf k) x ∧ dyadicPhi psi k (mOf k) x ≤ 1) ∧
        ((∏ j : Fin k, x j) = 0 → dyadicPhi psi k (mOf k) x = 0) ∧
        |dyadicPhi psi k (mOf k) x - ∏ j : Fin k, x j| ≤
          6 * ((2 : ℝ) ^ (mOf k) - 1) * twoPowNeg (2 * B) := by
      intro x hx
      have hx' : ∀ j : Fin k, 0 ≤ x j ∧ x j ≤ 1 := fun j => ⟨hx.1 j, hx.2 j⟩
      have keyZ : ∀ (r : ℕ), dyadicZ psi k r x
          = Nat.rec (motive := fun _ => ℕ → ℝ) (dyadicPad k x)
              (fun _ g j => psi (g (2 * j)) (g (2 * j + 1))) r := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          funext j
          show psi (dyadicZ psi k r x (2 * j)) (dyadicZ psi k r x (2 * j + 1))
            = psi ((Nat.rec (motive := fun _ => ℕ → ℝ) (dyadicPad k x)
                  (fun _ g j => psi (g (2 * j)) (g (2 * j + 1))) r) (2 * j))
                ((Nat.rec (motive := fun _ => ℕ → ℝ) (dyadicPad k x)
                  (fun _ g j => psi (g (2 * j)) (g (2 * j + 1))) r) (2 * j + 1))
          rw [ih]
      have h := statopia_math_node_2531094377_04ef8941 k (mOf k) B hk hm1 hkm hB psi
        hRange hErr hZL hZR x hx'
      dsimp only at h
      obtain ⟨h1', h2', h3', h4'⟩ := h
      have hZ0 : dyadicPhi psi k (mOf k) x
          = Nat.rec (motive := fun _ => ℕ → ℝ) (dyadicPad k x)
              (fun _ g j => psi (g (2 * j)) (g (2 * j + 1))) (mOf k) 0 := by
        show dyadicZ psi k (mOf k) x 0 = _
        rw [keyZ (mOf k)]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hZ0]
        exact h1'
      · rw [hZ0]
        exact h2'
      · intro hprod
        rw [hZ0]
        exact h3' hprod
      · rw [hZ0]
        exact h4'
    refine ⟨dyadicPhi psi k (mOf k), hSSNN, ?_, ?_, ?_⟩
    · intro x hx
      exact (hpt x hx).1
    · intro x hx
      exact (hpt x hx).2.1
    · unfold cubeSup
      refine csSup_le ⟨_, ⟨0, by simp [Set.mem_Icc], rfl⟩⟩ ?_
      rintro a ⟨x, hx, rfl⟩
      exact (hpt x hx).2.2
  have hDk : 1 ≤ DkOf k D := by
    unfold DkOf
    omega
  obtain ⟨φ, hSSNN, hRng, hZero, hErr⟩ := hmain (DkOf k D) hDk
  have hSSNN' : SSNN (mOf k * DkOf k D) (10 * k) k
      ((6 * Real.sqrt (2 * Real.exp 1)) ^ (mOf k)) φ := by
    obtain ⟨N, h0, h1, hFNN, hrho, hEval⟩ := hSSNN
    refine ⟨N, h0, h1, hFNN, le_trans hrho ?_, hEval⟩
    gcongr <;> nlinarith [Real.sqrt_nonneg (2 * Real.exp 1)]
  have hErr' : cubeSup k (fun x => φ x - ∏ j : Fin k, x j) ≤
      9 * ((2.1 : ℝ) ^ (mOf k) - 1) * twoPowNeg (2 * DkOf k D) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm' : (k : ℝ) ≤ (2 : ℝ) ^ (mOf k) := by exact_mod_cast hkm
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (mOf k) := by linarith
    have h21 : (2 : ℝ) ^ (mOf k) ≤ (2.1 : ℝ) ^ (mOf k) := by
      gcongr <;> norm_num
    have hconst : 6 * ((2 : ℝ) ^ (mOf k) - 1) ≤ 9 * ((2.1 : ℝ) ^ (mOf k) - 1) := by
      nlinarith
    have htwo : (0 : ℝ) ≤ twoPowNeg (2 * DkOf k D) := by
      rw [twoPowNeg]
      positivity
    exact le_trans hErr (mul_le_mul_of_nonneg_right hconst htwo)
  exact ⟨⟨φ, hSSNN', hRng, hZero, hErr'⟩, hmain⟩
  /- @proof-region region.root.84339bbe143f end -/

end Imported
end Statlib

