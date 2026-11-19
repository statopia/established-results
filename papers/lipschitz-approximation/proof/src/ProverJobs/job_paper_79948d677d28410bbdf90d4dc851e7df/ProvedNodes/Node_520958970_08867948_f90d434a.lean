import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_2835278474_3cd50a68_ba9a7c92
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_3028656565_84cd488f_ee3ebd33
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_546647489_0636337d_a2b051f4

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df
open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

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

set_option autoImplicit false in
theorem statopia_math_node_520958970_08867948 : ∀ (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ) (hab : ∀ k, alpha k < beta k)
    (B : ℝ) (hB : 0 ≤ B) (hR : Rstar d B alpha beta ≠ 0),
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
    M.rho ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) := by
  /- @proof-region region.target-node.session.64dc49542b45d711 begin -/
  intro d hd alpha beta hab B hB hR pM W0M b0M cc q W1M W2M M
  have hrho : M.rho = M.splitFactor 0 * M.splitFactor 1 * M.splitFactor 2 := by
    unfold rho
    rw [Fin.prod_univ_three]
  have hnn1 : 0 ≤ M.splitFactor 1 := by
    unfold splitFactor
    apply Real.sSup_nonneg
    rintro x ⟨I, hI, J, hJ, rfl⟩
    unfold subOpNorm spectralNorm
    split_ifs <;> positivity
  have hnn2 : 0 ≤ M.splitFactor 2 := by
    unfold splitFactor
    apply Real.sSup_nonneg
    rintro x ⟨I, hI, J, hJ, rfl⟩
    unfold subOpNorm spectralNorm
    split_ifs <;> positivity
  have h0 : M.splitFactor 0 ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) := by
    unfold splitFactor
    apply Real.sSup_le
    · rintro x ⟨I, hI, J, hJ, rfl⟩
      simp only [admFamily] at hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      exact (statopia_math_node_3028656565_84cd488f d hd (Rstar d B alpha beta) (Real.sqrt_nonneg _)).1 I
    · exact Real.sqrt_nonneg _
  have h1 : M.splitFactor 1 ≤ 1 := by
    unfold splitFactor
    apply Real.sSup_le
    · rintro x ⟨I, hI, J, hJ, rfl⟩
      exact statopia_math_node_2835278474_3cd50a68 d hd B hB alpha beta hR I J hI hJ
    · norm_num
  have h2 : M.splitFactor 2 ≤ 1 := by
    unfold splitFactor
    apply Real.sSup_le
    · rintro x ⟨I, hI, J, hJ, rfl⟩
      simp only [admFamily] at hI
      rw [if_neg (by omega), Finset.mem_singleton] at hI
      subst hI
      exact statopia_math_node_546647489_0636337d d hd B hB alpha beta hR J hJ
    · norm_num
  rw [hrho]
  have hs : (0:ℝ) ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) := Real.sqrt_nonneg _
  have hA : M.splitFactor 0 * M.splitFactor 1 ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) * 1 :=
    mul_le_mul h0 h1 hnn1 hs
  have hB : M.splitFactor 0 * M.splitFactor 1 * M.splitFactor 2
      ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) * 1 * 1 :=
    mul_le_mul hA h2 hnn2 (by positivity)
  calc M.splitFactor 0 * M.splitFactor 1 * M.splitFactor 2
      ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) * 1 * 1 := hB
    _ = Real.sqrt (1 + Rstar d B alpha beta ^ 2) := by ring
  /- @proof-region region.target-node.session.64dc49542b45d711 end -/

end

end Statlib.Imported

