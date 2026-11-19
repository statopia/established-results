import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_abc8fbdb877f4aa7ba16
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_58ef3aa1feae41d38cce0394258399c4 (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ G : ℝ, 0 < G ∧ ∀ (f : (Fin d → ℝ) → ℝ), InHolderBall d s f →
      ∀ (ℓ : Fin d → ℕ) (D : ℕ), 1 ≤ D → ∃ Φ : (Fin d → ℝ) → ℝ,
        InSSNNClass d (DlD d ℓ D) (Wd d) G Φ ∧
          cubeSup d (fun x => Φ x - Delta f ℓ x) ≤
                        ENNReal.ofReal (9 * (2 : ℝ) ^ d * ((2.1 : ℝ) ^ md d - 1) * dStar f ℓ *
                          (2 : ℝ) ^ (-(2 * (D : ℤ))))
:= by
  /- @proof-region region.root.4cc5048bd961 begin -/
  set G : ℝ := Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
      (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) *
      Real.exp (((d : ℝ) - 1) / 2 + ((3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2) / 2) with hGdef
  have hGpos : 0 < G := by
    rw [hGdef]
    have h1 : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < max 1 (2 * (2 : ℝ) ^ d) :=
      lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (2 * (2 : ℝ) ^ d))
    have h3 : (0 : ℝ) < 6 * Real.sqrt (2 * Real.exp 1) := by positivity
    have h4 : (0 : ℝ) <
        Real.exp (((d : ℝ) - 1) / 2 + ((3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2) / 2) :=
      Real.exp_pos _
    exact mul_pos (mul_pos (mul_pos h1 h2) (pow_pos h3 _)) h4
  refine ⟨G, hGpos, ?_⟩
  intro f hf ℓ D hD
  by_cases hA : dStar f ℓ = 0
  · have hcoeff : ∀ a : (k : Fin d) → Fin (levK ℓ k), dCoeff f ℓ a = 0 := by
      intro a
      have h1 : |dCoeff f ℓ a| ≤ dStar f ℓ :=
        le_ciSup (Finite.bddAbove_range (fun a : (k : Fin d) → Fin (levK ℓ k) => |dCoeff f ℓ a|)) a
      have h2 : |dCoeff f ℓ a| = 0 := le_antisymm (by simpa [hA] using h1) (abs_nonneg _)
      exact abs_eq_zero.mp h2
    have hDelta : ∀ x : Fin d → ℝ, Delta f ℓ x = 0 := by
      intro x
      simp [Delta, hcoeff]
    let Θ : SSNN :=
      { depth := DlD d ℓ D
        dim := fun j => if j = 0 then d else 1
        weight := fun _ _ _ => 0
        bias := fun _ _ => 0 }
    have h0 : Θ.dim 0 = d := by simp [Θ]
    have htop : Θ.dim (Θ.depth + 1) = 1 := by
      have hne : Θ.depth + 1 ≠ 0 := by omega
      simp [Θ, hne]
    refine ⟨fun _ => 0, ⟨Θ, rfl, h0, htop, ?_, ?_, ?_⟩, ?_⟩
    · intro j hj
      have hdj : Θ.dim j = if j = 0 then d else 1 := rfl
      rw [hdj]
      split_ifs with hj0
      · have h10 : 1 ≤ 10 * 2 ^ d := by
          have h2 : 0 < 2 ^ d := pow_pos (by norm_num : (0 : ℕ) < 2) d
          omega
        rw [Wd]
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (10 * 2 ^ d) := Nat.mul_le_mul_left d h10
          _ = 10 * d * 2 ^ d := by ring
      · have hpos : 0 < 10 * d * 2 ^ d := by
          have h2 : 0 < 2 ^ d := pow_pos (by norm_num : (0 : ℕ) < 2) d
          have hd0 : 0 < d := by omega
          exact Nat.mul_pos (Nat.mul_pos (by norm_num) hd0) h2
        rw [Wd]
        omega
    · have hdim1 : ∀ (m : ℕ), 1 ≤ m → Θ.dim m = 1 := by
        intro m hm
        show (if m = 0 then d else 1) = 1
        rw [if_neg (by omega)]
      have hadm : ∀ (n : ℕ), (Finset.univ : Finset (Fin (Θ.dim n))) ∈ SSNN.admSet Θ n := by
        intro n
        cases n with
        | zero => simp [SSNN.admSet]
        | succ m =>
          have hd1 : Θ.dim (m + 1) = 1 := hdim1 (m + 1) (by omega)
          by_cases h : m = Θ.depth
          · simp only [SSNN.admSet, hd1, if_pos h, Set.mem_setOf_eq]
          · simp only [SSNN.admSet, hd1, if_neg h]
            intro i _ j' _ hij
            exact absurd (Fin.ext (by omega)) hij
      have hsub : ∀ (j : ℕ) (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
          SSNN.submatrixNorm (Θ.weight j) I J = 0 := by
        intro j I J
        simp only [SSNN.submatrixNorm]
        split_ifs with h
        · have hz : (fun (i : ↥I) (q : ↥J) => Θ.weight j i q) = 0 := by
            ext i q
            exact rfl
          rw [hz]
          simp [SSNN.matOpNorm]
        · rfl
      have hfac : ∀ j, SSNN.ssnpFactor Θ j = 0 := by
        intro j
        set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
            I ∈ SSNN.admSet Θ (j + 1) ∧ J ∈ SSNN.admSet Θ j ∧
              c = SSNN.submatrixNorm (Θ.weight j) I J} with hS
        have hzero : ∀ c ∈ S, c = 0 := by
          intro c hc
          rw [hS, Set.mem_setOf_eq] at hc
          obtain ⟨I, J, -, -, rfl⟩ := hc
          exact hsub j I J
        have hmem : (0 : ℝ) ∈ S := by
          refine ⟨Finset.univ, Finset.univ, hadm (j + 1), hadm j, ?_⟩
          exact (hsub j Finset.univ Finset.univ).symm
        have hbdd : BddAbove S := ⟨0, fun c hc => le_of_eq (hzero c hc)⟩
        have hval : sSup S = 0 :=
          le_antisymm (csSup_le ⟨0, hmem⟩ (fun c hc => le_of_eq (hzero c hc)))
            (le_csSup hbdd hmem)
        rw [SSNN.ssnpFactor, ← hS]
        exact hval
      rw [SSNN.splitNormProduct]
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < Θ.depth + 1)) (hfac 0)]
      exact le_of_lt hGpos
    · intro x
      have heval : ∀ (j : ℕ) (y : Fin (Θ.dim 0) → ℝ),
          SSNN.evalAux Θ (j + 1) y = fun _ => 0 := by
        intro j
        induction j with
        | zero =>
          intro y
          funext i
          simp [SSNN.evalAux, Θ]
          split_ifs <;> simp
        | succ j ih =>
          intro y
          funext i
          simp [SSNN.evalAux, Θ]
          split_ifs <;> simp
      have hz : Θ.eval (fun k => x (Fin.cast h0 k)) (Fin.cast htop.symm 0) = 0 := by
        have h := congrFun (heval Θ.depth (fun k => x (Fin.cast h0 k))) (Fin.cast htop.symm 0)
        simpa [SSNN.eval] using h
      exact hz.symm
    · have hcube : cubeSup d (fun x => (fun _ => 0) x - Delta f ℓ x) = 0 := by
        have hfun : (fun x : Fin d → ℝ => (fun _ => 0) x - Delta f ℓ x) = fun _ => 0 := by
          funext x
          simp [hDelta x]
        rw [hfun]
        simp only [cubeSup]
        exact le_antisymm (iSup_le (fun _ => by simp)) (zero_le _)
      rw [hcube]
      simp [hA]
  · have hApos : 0 < dStar f ℓ := by
      have hcell : (k : Fin d) → Fin (levK ℓ k) := fun k => ⟨0, by simp only [levK]; positivity⟩
      have hle : |dCoeff f ℓ hcell| ≤ dStar f ℓ :=
        le_ciSup (Finite.bddAbove_range (fun a : (k : Fin d) → Fin (levK ℓ k) => |dCoeff f ℓ a|)) hcell
      exact lt_of_le_of_ne (le_trans (abs_nonneg _) hle) (Ne.symm hA)
    obtain ⟨Θ', h0d, h1d, _hdepth, _hwidth, _hsplit, _hGposD, herr, hclass⟩ :=
      statopia_math_node_321530203_a26833ff d hd s hs f hf ℓ D hD hApos
    have hGeq : G = (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
        Real.exp (((d : ℝ) - 1) / 2 + ((3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2) / 2)) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ md d := by
      rw [hGdef]
      ring
    rw [← hGeq] at hclass
    refine ⟨fun x => Θ'.eval (fun k => x (Fin.cast h0d k)) (Fin.cast h1d.symm 0), hclass, ?_⟩
    refine iSup_le (fun x => ?_)
    exact ENNReal.ofReal_le_ofReal (herr x.1 x.2)
  /- @proof-region region.root.4cc5048bd961 end -/

