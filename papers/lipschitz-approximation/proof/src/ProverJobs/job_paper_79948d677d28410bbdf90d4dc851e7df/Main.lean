import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ExternalNodes.Node_4e69dcc8e4e348619732
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ExternalNodes.Node_55a5a3df3b4d4c29b51b
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_79948d677d28410bbdf90d4dc851e7df
    (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ) (hab : ∀ k, alpha k < beta k)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ Phi ∈ F_SSNN 2 (2 * d + 1) (Real.sqrt (1 + Rstar d B alpha beta ^ 2)) d d,
      ∀ H ∈ Set.Icc (0 : ℝ) B, ∀ z : Fin (d - 1) → ℝ,
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
          Phi (consVec H z) = consVec
              (min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) z ∧
          ((∃ k, z k ≤ alpha k) → Phi (consVec H z) ⟨0, by omega⟩ = H) ∧
          ((∀ k, beta k ≤ z k) → Phi (consVec H z) ⟨0, by omega⟩ = 0)
:= by
  /- @proof-region region.root.6f8a3e2e846e begin -/
  by_cases hR : Rstar d B alpha beta = 0
  · obtain ⟨hB0, hRk0, N, _, _, _, _, hwle, hrho, hReal⟩ :=
      statopia_math_node_1518798507_f2618890 d hd alpha beta hab B hB hR
    have hsqrt : Real.sqrt (1 + Rstar d B alpha beta ^ 2) = 1 := by
      simp [hR]
    refine ⟨reluVec, ⟨⟨N, hwle, hReal⟩, N, hwle, ?_, hReal⟩, ?_⟩
    · rw [hsqrt]
      exact hrho
    · intro H hH z hz
      have hH0 : H = 0 := by
        have h2 : H ≤ 0 := by
          simpa [hB0] using hH.2
        exact le_antisymm h2 hH.1
      have hS : (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [hRk0 k, zero_mul]
      have hz0 : ∀ k : Fin (d - 1), 0 ≤ z k := fun k => (hz k).1
      subst hH0
      refine ⟨?_, ?_, ?_⟩
      · funext i
        by_cases hi : (i : ℕ) = 0
        · simp [reluVec, consVec, hi, hS]
        · have hk : 0 ≤ z ⟨(i : ℕ) - 1, by omega⟩ := hz0 _
          simp only [reluVec, consVec, dif_neg hi]
          exact le_antisymm (max_le le_rfl hk) (le_max_left _ _)
      · intro _
        simp [reluVec, consVec]
      · intro _
        simp [reluVec, consVec]
  · obtain ⟨N_R, hp0, hp1, hp2, hW0, hb0, hW1, hb1, hwR, hrhoR, hevalR⟩ :=
      statopia_math_node_3494979375_f6d390a5 d hd alpha beta hab B hB
    have hcons0 : ∀ (a : ℝ) (z : Fin (d - 1) → ℝ), consVec a z ⟨0, by omega⟩ = a := by
      intro a z
      simp [consVec]
    have hcons1 : ∀ (a : ℝ) (z : Fin (d - 1) → ℝ) (k : Fin (d - 1)),
        consVec a z ⟨(k : ℕ) + 1, by omega⟩ = z k := by
      intro a z k
      simp [consVec]
    let pM : ℕ → ℕ := fun n => match n with
        | 0 => d
        | 1 => 2 * d - 1
        | 2 => d + 3
        | _ => d
    let W0M : Matrix (Fin (2 * d - 1)) (Fin d) ℝ := fun i j =>
      if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
      else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
      else if (i : ℕ) = d + ((j : ℕ) - 1) then -(Rstar d B alpha beta) else 0
    let b0M : Fin (2 * d - 1) → ℝ := fun i =>
      if (i : ℕ) < d then (0 : ℝ)
      else if h : (i : ℕ) - d < d - 1 then Rstar d B alpha beta * beta ⟨(i : ℕ) - d, h⟩
      else 0
    let cc : ℝ := (Real.sqrt 2)⁻¹
    let q : Fin (d - 1) → ℝ := fun k => Rk d B alpha beta k / Rstar d B alpha beta
    let W1M : Matrix (Fin (d + 3)) (Fin (2 * d - 1)) ℝ := fun i j =>
      if (i : ℕ) = 0 then
        cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
      else if (i : ℕ) = 1 then
        -(cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0))
      else if (i : ℕ) = 2 then
        cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
      else if (i : ℕ) = 3 then
        -(cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0))
      else if (i : ℕ) - 4 < d - 1 then (if (j : ℕ) = 1 + ((i : ℕ) - 4) then 1 else 0)
      else 0
    let W2M : Matrix (Fin d) (Fin (d + 3)) ℝ := fun i j =>
      if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then cc else if (j : ℕ) = 1 then -cc
          else if (j : ℕ) = 2 then -cc else if (j : ℕ) = 3 then -cc else 0)
      else if (i : ℕ) - 1 < d - 1 then (if (j : ℕ) = 4 + ((i : ℕ) - 1) then 1 else 0)
      else 0
    let M : FNN 2 :=
      { p := pM
        W := fun ℓ =>
          match ℓ with
          | ⟨0, _⟩ => W0M
          | ⟨1, _⟩ => W1M
          | ⟨2, _⟩ => W2M
          | ⟨_, _⟩ => fun _ _ => 0
        b := fun ℓ =>
          match ℓ with
          | ⟨0, _⟩ => b0M
          | ⟨1, _⟩ => fun _ => 0
          | ⟨2, _⟩ => fun _ => 0
          | ⟨_, _⟩ => fun _ => 0 }
    set F : (Fin d → ℝ) → (Fin d → ℝ) := fun x => M.realize x with hF
    refine ⟨F, ?_, ?_⟩
    · have hwidth : M.width ≤ 2 * d + 1 := by
        have h0 : pM 0 = d := rfl
        have h1 : pM 1 = 2 * d - 1 := rfl
        have h2 : pM 2 = d + 3 := rfl
        have h3 : pM 3 = d := rfl
        show (Finset.range 4).sup pM ≤ 2 * d + 1
        apply Finset.sup_le
        intro n hn
        have hn4 : n < 4 := Finset.mem_range.mp hn
        interval_cases n
        · rw [h0]; omega
        · rw [h1]; omega
        · rw [h2]; omega
        · rw [h3]; omega
      have hrho : M.rho ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) :=
        statopia_math_node_520958970_08867948 d hd alpha beta hab B hB hR
      have hreal : M.Realizes d d F := ⟨rfl, rfl, fun x => rfl⟩
      exact ⟨⟨M, hwidth, hreal⟩, M, hwidth, hrho, hreal⟩
    · intro H hH z hz
      have hreluH : relu H = H := by
        show max H 0 = H
        exact le_antisymm (max_le le_rfl hH.1) (le_max_left _ _)
      have hreluz : ∀ k : Fin (d - 1), relu (z k) = z k := by
        intro k
        show max (z k) 0 = z k
        exact le_antisymm (max_le le_rfl (hz k).1) (le_max_left _ _)
      have hMz : M.realize (consVec H z)
          = W2M.mulVec (reluVec (W1M.mulVec (reluVec (W0M.mulVec (consVec H z) + b0M)))) := by
        have e0 : M.step 0 (by omega) (consVec H z)
            = reluVec (W0M.mulVec (consVec H z) + b0M) := by
          dsimp only [M]
          simp only [FNN.step]
          rfl
        have e1 : ∀ v : Fin (2 * d - 1) → ℝ, M.step 1 (by omega) v = reluVec (W1M.mulVec v) := by
          intro v
          dsimp only [M]
          simp only [FNN.step]
          funext i
          simp [reluVec]
        have e2 : ∀ v : Fin (d + 3) → ℝ, M.step 2 (by omega) v = W2M.mulVec v := by
          intro v
          dsimp only [M]
          simp only [FNN.step]
          funext i
          simp
        show M.step 2 (by omega) (M.step 1 (by omega) (M.step 0 (by omega) (consVec H z)))
          = W2M.mulVec (reluVec (W1M.mulVec (reluVec (W0M.mulVec (consVec H z) + b0M))))
        rw [e0, e1, e2]
      have hb0M0 : b0M ⟨0, by omega⟩ = 0 := by
        simp only [b0M]
        rw [if_pos (by show (0 : ℕ) < d; omega)]
      have hb0Mm : ∀ k : Fin (d - 1), b0M ⟨1 + (k : ℕ), by omega⟩ = 0 := by
        intro k
        simp only [b0M]
        rw [if_pos (by show (1 + (k : ℕ) : ℕ) < d; omega)]
      have hb0Mb : ∀ k : Fin (d - 1),
          b0M ⟨d + (k : ℕ), by omega⟩ = Rstar d B alpha beta * beta k := by
        intro k
        simp only [b0M]
        rw [if_neg (by show ¬ ((d + (k : ℕ) : ℕ) < d); omega)]
        rw [dif_pos (by show ((d + (k : ℕ) : ℕ)) - d < d - 1; omega)]
        have hidx : (⟨((d + (k : ℕ) : ℕ)) - d, by omega⟩ : Fin (d - 1)) = k := Fin.ext (by simp)
        rw [hidx]
      have hv1h : (W0M.mulVec (consVec H z) + b0M) ⟨0, by omega⟩ = H := by
        rw [Pi.add_apply, hb0M0, add_zero]
        show (∑ j : Fin d, W0M ⟨0, by omega⟩ j * consVec H z j) = H
        have hrow : ∀ j : Fin d,
            W0M ⟨0, by omega⟩ j = (if (j : ℕ) = 0 then (1 : ℝ) else 0) := by
          intro j
          by_cases hj : (j : ℕ) = 0
          · simp [W0M, hj]
          · have e1 : ¬ ((⟨0, by omega⟩ : Fin (2 * d - 1)) : ℕ) = (j : ℕ) := by
              show ¬ (0 : ℕ) = (j : ℕ); omega
            have e2 : ¬ ((⟨0, by omega⟩ : Fin (2 * d - 1)) : ℕ) = d + ((j : ℕ) - 1) := by
              show ¬ (0 : ℕ) = d + ((j : ℕ) - 1); omega
            simp [W0M, hj, e1, e2]
        simp only [hrow]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · simp [hcons0]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 0 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) h0
      have hv1m : ∀ k : Fin (d - 1),
          (W0M.mulVec (consVec H z) + b0M) ⟨1 + (k : ℕ), by omega⟩ = z k := by
        intro k
        rw [Pi.add_apply, hb0Mm k, add_zero]
        show (∑ j : Fin d, W0M ⟨1 + (k : ℕ), by omega⟩ j * consVec H z j) = z k
        have hrow : ∀ j : Fin d, W0M ⟨1 + (k : ℕ), by omega⟩ j
            = (if (j : ℕ) = 1 + (k : ℕ) then (1 : ℝ) else 0) := by
          intro j
          by_cases hj : (j : ℕ) = 0
          · have e0 : ¬ ((⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = 0 := by
              show ¬ (1 + (k : ℕ) : ℕ) = 0; omega
            have e1 : ¬ ((0 : ℕ) = 1 + (k : ℕ)) := by omega
            simp [W0M, hj, e0, e1]
          · by_cases hjk : (j : ℕ) = 1 + (k : ℕ)
            · simp [W0M, hj, hjk]
            · have e1 : ¬ ((⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = (j : ℕ) := by
                show ¬ (1 + (k : ℕ) : ℕ) = (j : ℕ); omega
              have e2 : ¬ ((⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = d + ((j : ℕ) - 1) := by
                show ¬ (1 + (k : ℕ) : ℕ) = d + ((j : ℕ) - 1); omega
              simp [W0M, hj, hjk, e1, e2]
        simp only [hrow]
        rw [Finset.sum_eq_single (⟨1 + (k : ℕ), by omega⟩ : Fin d)]
        · have hidx : (⟨1 + (k : ℕ), by omega⟩ : Fin d) = ⟨(k : ℕ) + 1, by omega⟩ :=
            Fin.ext (by show 1 + (k : ℕ) = (k : ℕ) + 1; omega)
          have hcond : ((⟨(k : ℕ) + 1, by omega⟩ : Fin d) : ℕ) = 1 + (k : ℕ) := by
            show (k : ℕ) + 1 = 1 + (k : ℕ); omega
          rw [hidx, hcons1, if_pos hcond, one_mul]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 1 + (k : ℕ) := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨1 + (k : ℕ), by omega⟩ : Fin d)) h0
      have hv1b : ∀ k : Fin (d - 1),
          (W0M.mulVec (consVec H z) + b0M) ⟨d + (k : ℕ), by omega⟩
            = Rstar d B alpha beta * (beta k - z k) := by
        intro k
        rw [Pi.add_apply, hb0Mb k]
        have hsum : (W0M.mulVec (consVec H z)) ⟨d + (k : ℕ), by omega⟩
            = -(Rstar d B alpha beta) * z k := by
          show (∑ j : Fin d, W0M ⟨d + (k : ℕ), by omega⟩ j * consVec H z j)
            = -(Rstar d B alpha beta) * z k
          have hrow : ∀ j : Fin d, W0M ⟨d + (k : ℕ), by omega⟩ j
              = (if (j : ℕ) = 1 + (k : ℕ) then -(Rstar d B alpha beta) else 0) := by
            intro j
            simp only [W0M, Fin.val_mk]
            have hi : ¬ (d + (k : ℕ) : ℕ) = 0 := by omega
            by_cases hj : (j : ℕ) = 0
            · rw [if_pos hj, if_neg hi, hj,
                if_neg (by omega : ¬ ((0 : ℕ) = 1 + (k : ℕ)))]
            · rw [if_neg hj]
              by_cases hjk : (j : ℕ) = 1 + (k : ℕ)
              · rw [if_pos hjk, if_neg (by omega : ¬ (d + (k : ℕ) = (j : ℕ))),
                  if_pos (by omega : d + (k : ℕ) = d + ((j : ℕ) - 1))]
              · rw [if_neg hjk, if_neg (by omega : ¬ (d + (k : ℕ) = (j : ℕ))),
                  if_neg (by omega : ¬ (d + (k : ℕ) = d + ((j : ℕ) - 1)))]
          simp only [hrow]
          rw [Finset.sum_eq_single (⟨1 + (k : ℕ), by omega⟩ : Fin d)]
          · have hidx : (⟨1 + (k : ℕ), by omega⟩ : Fin d) = ⟨(k : ℕ) + 1, by omega⟩ :=
              Fin.ext (by show 1 + (k : ℕ) = (k : ℕ) + 1; omega)
            have hcond : ((⟨(k : ℕ) + 1, by omega⟩ : Fin d) : ℕ) = 1 + (k : ℕ) := by
              show (k : ℕ) + 1 = 1 + (k : ℕ); omega
            rw [hidx, hcons1, if_pos hcond]
          · intro b _ hb
            have hb' : (b : ℕ) ≠ 1 + (k : ℕ) := fun hh => hb (Fin.ext hh)
            simp [hb']
          · intro h0
            exact absurd (Finset.mem_univ (⟨1 + (k : ℕ), by omega⟩ : Fin d)) h0
        rw [hsum]
        ring
      have hRnn : 0 ≤ Rstar d B alpha beta := Real.sqrt_nonneg _
      have hrelumul : ∀ t : ℝ,
          relu (Rstar d B alpha beta * t) = Rstar d B alpha beta * relu t := by
        intro t
        rcases le_total 0 t with h | h
        · have hRt : 0 ≤ Rstar d B alpha beta * t := mul_nonneg hRnn h
          have e1 : relu t = t := le_antisymm (max_le le_rfl h) (le_max_left _ _)
          have e2 : relu (Rstar d B alpha beta * t) = Rstar d B alpha beta * t :=
            le_antisymm (max_le le_rfl hRt) (le_max_left _ _)
          rw [e1, e2]
        · have hRt : Rstar d B alpha beta * t ≤ 0 := by
            have h' := mul_le_mul_of_nonneg_left h hRnn
            simpa using h'
          have e1 : relu t = 0 := le_antisymm (max_le h le_rfl) (le_max_right _ _)
          have e2 : relu (Rstar d B alpha beta * t) = 0 :=
            le_antisymm (max_le hRt le_rfl) (le_max_right _ _)
          rw [e1, e2, mul_zero]
      have hr0 : reluVec (W0M.mulVec (consVec H z) + b0M) ⟨0, by omega⟩ = H := by
        show max ((W0M.mulVec (consVec H z) + b0M) ⟨0, by omega⟩) 0 = H
        rw [hv1h]
        exact hreluH
      have hr1 : ∀ k : Fin (d - 1),
          reluVec (W0M.mulVec (consVec H z) + b0M) ⟨1 + (k : ℕ), by omega⟩ = z k := by
        intro k
        show max ((W0M.mulVec (consVec H z) + b0M) ⟨1 + (k : ℕ), by omega⟩) 0 = z k
        rw [hv1m k]
        exact hreluz k
      have hr2 : ∀ k : Fin (d - 1),
          reluVec (W0M.mulVec (consVec H z) + b0M) ⟨d + (k : ℕ), by omega⟩
            = Rstar d B alpha beta * relu (beta k - z k) := by
        intro k
        show max ((W0M.mulVec (consVec H z) + b0M) ⟨d + (k : ℕ), by omega⟩) 0
          = Rstar d B alpha beta * relu (beta k - z k)
        rw [hv1b k]
        exact hrelumul (beta k - z k)
      have hq : ∀ k : Fin (d - 1),
          q k * Rstar d B alpha beta = Rk d B alpha beta k := by
        intro k
        show Rk d B alpha beta k / Rstar d B alpha beta * Rstar d B alpha beta = Rk d B alpha beta k
        exact div_mul_cancel₀ _ hR
      have hSsplit : (∑ k : Fin (d - 1),
            q k * reluVec (W0M.mulVec (consVec H z) + b0M) ⟨d + (k : ℕ), by omega⟩)
          = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hr2 k, ← mul_assoc, hq k]
      let U : Fin (2 * d - 1) → ℝ := reluVec (W0M.mulVec (consVec H z) + b0M)
      have hU0 : U ⟨0, by omega⟩ = H := hr0
      have hUz : ∀ k : Fin (d - 1), U ⟨1 + (k : ℕ), by omega⟩ = z k := fun k => hr1 k
      have hUh : ∀ k : Fin (d - 1), U ⟨d + (k : ℕ), by omega⟩
          = Rstar d B alpha beta * relu (beta k - z k) := fun k => hr2 k
      have hUsum : (∑ k : Fin (d - 1), q k * U ⟨d + (k : ℕ), by omega⟩)
          = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := hSsplit
      have hW1r0 : ∀ j : Fin (2 * d - 1), W1M ⟨0, by omega⟩ j
          = cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0) := by
        intro j
        simp [W1M]
      have hW1r1 : ∀ j : Fin (2 * d - 1), W1M ⟨1, by omega⟩ j
          = - (cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)) := by
        intro j
        simp [W1M]
      have hW1r2 : ∀ j : Fin (2 * d - 1), W1M ⟨2, by omega⟩ j
          = cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0) := by
        intro j
        simp [W1M]
      have hW1r3 : ∀ j : Fin (2 * d - 1), W1M ⟨3, by omega⟩ j
          = - (cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
            - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)) := by
        intro j
        simp [W1M]
      have hW1rz : ∀ (k : Fin (d - 1)) (j : Fin (2 * d - 1)),
          W1M ⟨4 + (k : ℕ), by omega⟩ j = (if (j : ℕ) = 1 + (k : ℕ) then (1 : ℝ) else 0) := by
        intro k j
        simp only [W1M]
        rw [if_neg (by omega : ¬ ((4 + (k : ℕ) : ℕ) = 0))]
        rw [if_neg (by omega : ¬ ((4 + (k : ℕ) : ℕ) = 1))]
        rw [if_neg (by omega : ¬ ((4 + (k : ℕ) : ℕ) = 2))]
        rw [if_neg (by omega : ¬ ((4 + (k : ℕ) : ℕ) = 3))]
        have harg : (4 + (k : ℕ) : ℕ) - 4 = (k : ℕ) := by omega
        rw [harg, if_pos k.2]
      have hA : (∑ j : Fin (2 * d - 1), (if (j : ℕ) = 0 then (1 : ℝ) else 0) * U j) = H := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * d - 1))]
        · have hc : ((⟨0, by omega⟩ : Fin (2 * d - 1)) : ℕ) = 0 := rfl
          rw [if_pos hc, one_mul]
          exact hU0
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 0 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * d - 1))) h0
      have hBs : (∑ j : Fin (2 * d - 1),
            (∑ k : Fin (d - 1), (if (j : ℕ) = d + (k : ℕ) then q k else 0)) * U j)
          = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := by
        calc (∑ j : Fin (2 * d - 1),
              (∑ k : Fin (d - 1), (if (j : ℕ) = d + (k : ℕ) then q k else 0)) * U j)
            = ∑ j : Fin (2 * d - 1),
                ∑ k : Fin (d - 1), (if (j : ℕ) = d + (k : ℕ) then q k else 0) * U j :=
              Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
          _ = ∑ k : Fin (d - 1), ∑ j : Fin (2 * d - 1),
                (if (j : ℕ) = d + (k : ℕ) then q k else 0) * U j := Finset.sum_comm
          _ = ∑ k : Fin (d - 1), q k * U ⟨d + (k : ℕ), by omega⟩ := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.sum_eq_single (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))]
              · have hc : ((⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = d + (k : ℕ) := rfl
                rw [if_pos hc]
              · intro b _ hb
                have hb' : (b : ℕ) ≠ d + (k : ℕ) := fun hh => hb (Fin.ext hh)
                simp [hb']
              · intro h0
                exact absurd (Finset.mem_univ (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) h0
          _ = ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := hUsum
      have hWr0 : (W1M.mulVec U) ⟨0, by omega⟩
          = cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
        show (∑ j : Fin (2 * d - 1), W1M ⟨0, by omega⟩ j * U j)
          = cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))
        have e : ∀ j : Fin (2 * d - 1), W1M ⟨0, by omega⟩ j * U j
            = cc * ((if (j : ℕ) = 0 then (1 : ℝ) else 0) * U j)
              + cc * ((∑ k : Fin (d - 1),
                  (if (j : ℕ) = d + (k : ℕ) then q k else 0)) * U j) := by
          intro j
          rw [hW1r0 j, add_mul, mul_assoc, mul_assoc]
        rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hA, hBs]
        ring
  
  
      have hWr1 : (W1M.mulVec U) ⟨1, by omega⟩
          = - (cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) := by
        have h0 : (∑ j : Fin (2 * d - 1), W1M ⟨0, by omega⟩ j * U j)
            = cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := hWr0
        have e : ∀ j : Fin (2 * d - 1), W1M ⟨1, by omega⟩ j * U j
            = - (W1M ⟨0, by omega⟩ j * U j) := by
          intro j
          rw [hW1r1 j, hW1r0 j]
          ring
        show (∑ j : Fin (2 * d - 1), W1M ⟨1, by omega⟩ j * U j) = _
        rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_neg_distrib, h0]
      have hWr2 : (W1M.mulVec U) ⟨2, by omega⟩
          = cc * (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
        have e : ∀ j : Fin (2 * d - 1), W1M ⟨2, by omega⟩ j * U j
            = cc * ((if (j : ℕ) = 0 then (1 : ℝ) else 0) * U j)
              - cc * ((∑ k : Fin (d - 1),
                  (if (j : ℕ) = d + (k : ℕ) then q k else 0)) * U j) := by
          intro j
          rw [hW1r2 j, sub_mul, mul_assoc, mul_assoc]
        show (∑ j : Fin (2 * d - 1), W1M ⟨2, by omega⟩ j * U j) = _
        rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hA, hBs]
        ring
      have hWr3 : (W1M.mulVec U) ⟨3, by omega⟩
          = - (cc * (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) := by
        have h2 : (∑ j : Fin (2 * d - 1), W1M ⟨2, by omega⟩ j * U j)
            = cc * (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := hWr2
        have e : ∀ j : Fin (2 * d - 1), W1M ⟨3, by omega⟩ j * U j
            = - (W1M ⟨2, by omega⟩ j * U j) := by
          intro j
          rw [hW1r3 j, hW1r2 j]
          ring
        show (∑ j : Fin (2 * d - 1), W1M ⟨3, by omega⟩ j * U j) = _
        rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_neg_distrib, h2]
  
      have hWrz : ∀ k : Fin (d - 1), (W1M.mulVec U) ⟨4 + (k : ℕ), by omega⟩ = z k := by
        intro k
        show (∑ j : Fin (2 * d - 1), W1M ⟨4 + (k : ℕ), by omega⟩ j * U j) = z k
        have e : ∀ j : Fin (2 * d - 1), W1M ⟨4 + (k : ℕ), by omega⟩ j * U j
            = (if (j : ℕ) = 1 + (k : ℕ) then (1 : ℝ) else 0) * U j := by
          intro j
          rw [hW1rz k j]
        rw [Finset.sum_congr rfl (fun j _ => e j)]
        rw [Finset.sum_eq_single (⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1))]
        · have hc : ((⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = 1 + (k : ℕ) := rfl
          rw [if_pos hc, one_mul]
          exact hUz k
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 1 + (k : ℕ) := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨1 + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) h0
      have hccnn : 0 ≤ cc := by
        show (0 : ℝ) ≤ (Real.sqrt 2)⁻¹
        exact inv_nonneg.mpr (Real.sqrt_nonneg 2)
      have hcc2 : cc * cc = 1 / 2 := by
        show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have habsl : ∀ t : ℝ, relu t + relu (-t) = |t| := by
        intro t
        rcases le_total 0 t with h | h
        · have e1 : relu t = t := le_antisymm (max_le le_rfl h) (le_max_left _ _)
          have e2 : relu (-t) = 0 := by
            have ht : -t ≤ 0 := by linarith
            exact le_antisymm (max_le ht le_rfl) (le_max_right _ _)
          rw [e1, e2, abs_of_nonneg h, add_zero]
        · have e1 : relu t = 0 := le_antisymm (max_le h le_rfl) (le_max_right _ _)
          have e2 : relu (-t) = -t := by
            have ht : 0 ≤ -t := by linarith
            exact le_antisymm (max_le le_rfl ht) (le_max_left _ _)
          rw [e1, e2, abs_of_nonpos h, zero_add]
      have hminform : ∀ u v : ℝ, (u + v - |u - v|) / 2 = min u v := by
        intro u v
        rcases le_total u v with h | h
        · have h1 : |u - v| = -(u - v) := abs_of_nonpos (by linarith)
          have h2 : min u v = u := le_antisymm (min_le_left _ _) (le_min le_rfl h)
          rw [h1, h2]
          ring
        · have h1 : |u - v| = u - v := abs_of_nonneg (by linarith)
          have h2 : min u v = v := le_antisymm (min_le_right _ _) (le_min h le_rfl)
          rw [h1, h2]
          ring
      have hrelucc : ∀ t : ℝ, relu (cc * t) = cc * relu t := by
        intro t
        rcases le_total 0 t with h | h
        · have hc : 0 ≤ cc * t := mul_nonneg hccnn h
          have e1 : relu t = t := le_antisymm (max_le le_rfl h) (le_max_left _ _)
          have e2 : relu (cc * t) = cc * t := le_antisymm (max_le le_rfl hc) (le_max_left _ _)
          rw [e1, e2]
        · have hc : cc * t ≤ 0 := by
            have h' := mul_le_mul_of_nonneg_left h hccnn
            simpa using h'
          have e1 : relu t = 0 := le_antisymm (max_le h le_rfl) (le_max_right _ _)
          have e2 : relu (cc * t) = 0 := le_antisymm (max_le hc le_rfl) (le_max_right _ _)
          rw [e1, e2, mul_zero]
      have hSnn : 0 ≤ ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := by
        apply Finset.sum_nonneg
        intro k _
        exact mul_nonneg (div_nonneg hB (by linarith [hab k] : (0 : ℝ) ≤ beta k - alpha k))
          (le_max_right _ _)
      have hV0 : reluVec (W1M.mulVec U) ⟨0, by omega⟩
          = cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
        show max ((W1M.mulVec U) ⟨0, by omega⟩) 0 = _
        rw [hWr0]
        have hpos : 0 ≤ cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) :=
          mul_nonneg hccnn (by linarith [hH.1])
        exact le_antisymm (max_le le_rfl hpos) (le_max_left _ _)
      have hV1 : reluVec (W1M.mulVec U) ⟨1, by omega⟩ = 0 := by
        show max ((W1M.mulVec U) ⟨1, by omega⟩) 0 = 0
        rw [hWr1]
        have hle : -(cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))
            ≤ 0 := by
          have hp : 0 ≤ cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) :=
            mul_nonneg hccnn (by linarith [hH.1])
          linarith
        exact le_antisymm (max_le hle le_rfl) (le_max_right _ _)
      have hV2 : reluVec (W1M.mulVec U) ⟨2, by omega⟩
          = cc * relu (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
        show max ((W1M.mulVec U) ⟨2, by omega⟩) 0 = _
        rw [hWr2]
        exact hrelucc (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))
      have hV3 : reluVec (W1M.mulVec U) ⟨3, by omega⟩
          = cc * relu (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) - H) := by
        show max ((W1M.mulVec U) ⟨3, by omega⟩) 0 = _
        rw [hWr3]
        have e : -(cc * (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))
            = cc * (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) - H) := by
          ring
        rw [e]
        exact hrelucc (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) - H)
      have hVz : ∀ k : Fin (d - 1),
          reluVec (W1M.mulVec U) ⟨4 + (k : ℕ), by omega⟩ = z k := by
        intro k
        show max ((W1M.mulVec U) ⟨4 + (k : ℕ), by omega⟩) 0 = z k
        rw [hWrz k]
        exact hreluz k
  
  
      have hW2r0 : ∀ j : Fin (d + 3), W2M ⟨0, by omega⟩ j
          = (if (j : ℕ) = 0 then cc else if (j : ℕ) = 1 then -cc
              else if (j : ℕ) = 2 then -cc else if (j : ℕ) = 3 then -cc else 0) := by
        intro j
        simp [W2M]
      have hs0 : (∑ j : Fin (d + 3), (if (j : ℕ) = 0 then cc * reluVec (W1M.mulVec U) j else 0))
          = cc * reluVec (W1M.mulVec U) ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d + 3))]
        · have hc : ((⟨0, by omega⟩ : Fin (d + 3)) : ℕ) = 0 := rfl
          rw [if_pos hc]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 0 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin (d + 3))) h0
      have hs1 : (∑ j : Fin (d + 3),
            (if (j : ℕ) = 1 then -cc * reluVec (W1M.mulVec U) j else 0))
          = -cc * reluVec (W1M.mulVec U) ⟨1, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (d + 3))]
        · have hc : ((⟨1, by omega⟩ : Fin (d + 3)) : ℕ) = 1 := rfl
          rw [if_pos hc]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 1 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨1, by omega⟩ : Fin (d + 3))) h0
      have hs2 : (∑ j : Fin (d + 3),
            (if (j : ℕ) = 2 then -cc * reluVec (W1M.mulVec U) j else 0))
          = -cc * reluVec (W1M.mulVec U) ⟨2, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (d + 3))]
        · have hc : ((⟨2, by omega⟩ : Fin (d + 3)) : ℕ) = 2 := rfl
          rw [if_pos hc]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 2 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨2, by omega⟩ : Fin (d + 3))) h0
      have hs3 : (∑ j : Fin (d + 3),
            (if (j : ℕ) = 3 then -cc * reluVec (W1M.mulVec U) j else 0))
          = -cc * reluVec (W1M.mulVec U) ⟨3, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin (d + 3))]
        · have hc : ((⟨3, by omega⟩ : Fin (d + 3)) : ℕ) = 3 := rfl
          rw [if_pos hc]
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 3 := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨3, by omega⟩ : Fin (d + 3))) h0
      have hOut0a : (W2M.mulVec (reluVec (W1M.mulVec U))) ⟨0, by omega⟩
          = cc * reluVec (W1M.mulVec U) ⟨0, by omega⟩
            + (-cc * reluVec (W1M.mulVec U) ⟨1, by omega⟩)
            + (-cc * reluVec (W1M.mulVec U) ⟨2, by omega⟩)
            + (-cc * reluVec (W1M.mulVec U) ⟨3, by omega⟩) := by
        show (∑ j : Fin (d + 3), W2M ⟨0, by omega⟩ j * reluVec (W1M.mulVec U) j) = _
        have e : ∀ j : Fin (d + 3), W2M ⟨0, by omega⟩ j * reluVec (W1M.mulVec U) j
            = (if (j : ℕ) = 0 then cc * reluVec (W1M.mulVec U) j else 0)
              + (if (j : ℕ) = 1 then -cc * reluVec (W1M.mulVec U) j else 0)
              + (if (j : ℕ) = 2 then -cc * reluVec (W1M.mulVec U) j else 0)
              + (if (j : ℕ) = 3 then -cc * reluVec (W1M.mulVec U) j else 0) := by
          intro j
          rw [hW2r0 j]
          by_cases hj0 : (j : ℕ) = 0
          · simp [hj0]
          · by_cases hj1 : (j : ℕ) = 1
            · simp [hj0, hj1]
            · by_cases hj2 : (j : ℕ) = 2
              · simp [hj0, hj1, hj2]
              · by_cases hj3 : (j : ℕ) = 3
                · simp [hj0, hj1, hj2, hj3]
                · simp [hj0, hj1, hj2, hj3]
        rw [Finset.sum_congr rfl (fun j _ => e j)]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hs0, hs1, hs2, hs3]
      have hOut0 : (W2M.mulVec (reluVec (W1M.mulVec U))) ⟨0, by omega⟩
          = min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
        rw [hOut0a, hV0, hV1, hV2, hV3]
        have hneg : relu (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) - H)
            = relu (-(H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) := by
          congr 1
          ring
        rw [hneg]
        have key : cc * (cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))
            + (-cc * 0)
            + (-cc * (cc * relu (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))))
            + (-cc * (cc * relu (-(H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))))
            = cc * cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)
                - |H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)|) := by
          have hsplit : cc * (cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))
              + (-cc * 0)
              + (-cc * (cc * relu (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))))
              + (-cc * (cc * relu (-(H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))))
              = cc * cc * (H + ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))
                - cc * cc * (relu (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))
                  + relu (-(H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)))) := by
            ring
          rw [hsplit, habsl (H - ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))]
          ring
        rw [key, hcc2]
        rw [← hminform H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))]
        ring
      have hW2rz : ∀ (k : Fin (d - 1)) (j : Fin (d + 3)),
          W2M ⟨1 + (k : ℕ), by omega⟩ j = (if (j : ℕ) = 4 + (k : ℕ) then (1 : ℝ) else 0) := by
        intro k j
        simp only [W2M]
        rw [if_neg (by omega : ¬ ((1 + (k : ℕ) : ℕ) = 0))]
        have harg : (1 + (k : ℕ) : ℕ) - 1 = (k : ℕ) := by omega
        rw [harg, if_pos k.2]
      have hOutz : ∀ k : Fin (d - 1),
          (W2M.mulVec (reluVec (W1M.mulVec U))) ⟨1 + (k : ℕ), by omega⟩ = z k := by
        intro k
        show (∑ j : Fin (d + 3), W2M ⟨1 + (k : ℕ), by omega⟩ j
          * reluVec (W1M.mulVec U) j) = z k
        have e : ∀ j : Fin (d + 3), W2M ⟨1 + (k : ℕ), by omega⟩ j
            * reluVec (W1M.mulVec U) j
            = (if (j : ℕ) = 4 + (k : ℕ) then (1 : ℝ) else 0)
              * reluVec (W1M.mulVec U) j := by
          intro j
          rw [hW2rz k j]
        rw [Finset.sum_congr rfl (fun j _ => e j)]
        rw [Finset.sum_eq_single (⟨4 + (k : ℕ), by omega⟩ : Fin (d + 3))]
        · have hc : ((⟨4 + (k : ℕ), by omega⟩ : Fin (d + 3)) : ℕ) = 4 + (k : ℕ) := rfl
          rw [if_pos hc, one_mul]
          exact hVz k
        · intro b _ hb
          have hb' : (b : ℕ) ≠ 4 + (k : ℕ) := fun hh => hb (Fin.ext hh)
          simp [hb']
        · intro h0
          exact absurd (Finset.mem_univ (⟨4 + (k : ℕ), by omega⟩ : Fin (d + 3))) h0
      have hval : F (consVec H z) = consVec
          (min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) z := by
        show M.realize (consVec H z) = consVec
          (min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k))) z
        rw [hMz]
        funext i
        by_cases hi : (i : ℕ) = 0
        · have hie : i = (⟨0, by omega⟩ : Fin d) := Fin.ext hi
          rw [hie, hOut0, hcons0]
        · have hik : (i : ℕ) - 1 < d - 1 := by
            have h1 : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi
            have h2 : (i : ℕ) < d := i.2
            omega
          have hie : i = (⟨1 + ((i : ℕ) - 1), by omega⟩ : Fin d) := Fin.ext (by
            show (i : ℕ) = 1 + ((i : ℕ) - 1); omega)
          rw [hie, hOutz ⟨(i : ℕ) - 1, hik⟩]
          have hd : ¬ ((⟨1 + ((i : ℕ) - 1), by omega⟩ : Fin d) : ℕ) = 0 := by
            show ¬ ((1 + ((i : ℕ) - 1) : ℕ) = 0); omega
          simp only [consVec, dif_neg hd]
          congr 1
          exact Fin.ext (by
            show (i : ℕ) - 1 = (1 + ((i : ℕ) - 1)) - 1; omega)
      refine ⟨hval, ?_, ?_⟩
      · rintro ⟨r, hr⟩
        have hne : beta r - alpha r ≠ 0 := by linarith [hab r]
        have hnonneg : ∀ k : Fin (d - 1), 0 ≤ Rk d B alpha beta k * relu (beta k - z k) :=
          fun k => mul_nonneg (div_nonneg hB (by linarith [hab k] : (0:ℝ) ≤ beta k - alpha k))
            (le_max_right _ _)
        have hgap : beta r - alpha r ≤ relu (beta r - z r) := by
          have h1 : beta r - alpha r ≤ beta r - z r := by linarith
          exact le_trans h1 (le_max_left _ _)
        have h2 : Rk d B alpha beta r * (beta r - alpha r)
            ≤ Rk d B alpha beta r * relu (beta r - z r) :=
          mul_le_mul_of_nonneg_left hgap
            (div_nonneg hB (by linarith [hab r] : (0:ℝ) ≤ beta r - alpha r))
        have h1 : Rk d B alpha beta r * (beta r - alpha r) = B := by
          show B / (beta r - alpha r) * (beta r - alpha r) = B
          exact div_mul_cancel₀ B hne
        have h3 : Rk d B alpha beta r * relu (beta r - z r)
            ≤ ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) :=
          Finset.single_le_sum (f := fun k : Fin (d - 1) =>
            Rk d B alpha beta k * relu (beta k - z k)) (fun k _ => hnonneg k) (Finset.mem_univ r)
        have hHB : H ≤ B := hH.2
        have hSge : H ≤ ∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k) := by
          linarith
        have hmin : min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) = H :=
          le_antisymm (min_le_left _ _) (le_min le_rfl hSge)
        have hhead : F (consVec H z) ⟨0, by omega⟩
            = min H (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) := by
          rw [hval, hcons0]
        exact hhead.trans hmin
      · intro hall
        have hS0 : (∑ k : Fin (d - 1), Rk d B alpha beta k * relu (beta k - z k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hle : beta k - z k ≤ 0 := by linarith [hall k]
          have hz0 : relu (beta k - z k) = 0 := by
            show max (beta k - z k) 0 = 0
            exact le_antisymm (max_le hle le_rfl) (le_max_right _ _)
          rw [hz0, mul_zero]
        have hhead : F (consVec H z) ⟨0, by omega⟩ = min H 0 := by
          rw [hval, hcons0, hS0]
        have hmin : min H (0 : ℝ) = 0 := le_antisymm (min_le_right _ _) (le_min hH.1 le_rfl)
        exact hhead.trans hmin
  /- @proof-region region.root.6f8a3e2e846e end -/

end

end Statlib.Imported

