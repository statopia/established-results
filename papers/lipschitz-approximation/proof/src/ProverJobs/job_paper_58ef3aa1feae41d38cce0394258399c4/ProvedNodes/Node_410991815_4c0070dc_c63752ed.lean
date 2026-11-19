import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3177955072_dae58be7_b84405d4

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_410991815_4c0070dc : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (f : (Fin d → ℝ) → ℝ)
    (hf : InHolderBall d s f)
    (h : Fin d → ℝ) (hh_pos : ∀ j : Fin d, 0 < h j) (hh_le_one : ∀ j : Fin d, h j ≤ 1)
    (w : Fin d → ℕ) (U : Finset (Fin d)) (k : Fin d) (hk : k ∉ U) (K : ℝ)
    (hbud : ((∑ j : Fin d, w j : ℕ) : ℝ) + 2 < s)
    (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hadm : ∀ j ∈ insert k U, h j / 2 ≤ y j ∧ y j ≤ 1 - h j / 2)
    (hK : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
      |∑ mu ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            partialDeriv (Function.update w k (w k + 2)) f
              (fun j : Fin d => (if j = k then y j + t else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))| ≤ K),
    (let Ψ : ℝ → ℝ := fun t =>
      ∑ mu ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          partialDeriv w f
            (fun j : Fin d => (if j = k then y j + t else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2));
    ContinuousOn Ψ (Set.Icc (-(h k / 2)) (h k / 2)) ∧
      (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ Ψ t) ∧
        (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ (deriv Ψ) t) ∧
          (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), |deriv (deriv Ψ) t| ≤ K)) := by
  /- @proof-region region.target-node.session.746c08595c7407aa begin -/
  intro d hd s hs f hf h hh_pos hh_le_one w U k hk K hbud y hy hadm hK
  have hk_mem : k ∈ insert k U := by simp
  obtain ⟨hyk_lo, hyk_hi⟩ := hadm k hk_mem
  let Ψ : ℝ → ℝ := fun t =>
    ∑ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
      (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
        partialDeriv w f
          (fun j : Fin d => (if j = k then y j + t else y j) +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2))
  change ContinuousOn Ψ (Set.Icc (-(h k / 2)) (h k / 2)) ∧
    (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ Ψ t) ∧
      (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), DifferentiableAt ℝ (deriv Ψ) t) ∧
        (∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), |deriv (deriv Ψ) t| ≤ K)
  have hceil_ge : s ≤ (⌈s⌉ : ℝ) := Int.le_ceil s
  have hm_lt : (∑ j : Fin d, w j) + 1 < holderOrder s := by
    have htoNat : ((holderOrder s : ℕ) : ℤ) = ⌈s⌉ - 1 := by
      unfold holderOrder
      exact Int.toNat_of_nonneg (by
        have h0 : (0 : ℝ) < (⌈s⌉ : ℝ) := lt_of_lt_of_le hs hceil_ge
        have h1 : (0 : ℤ) < ⌈s⌉ := by exact_mod_cast h0
        omega)
    have htoNatR : ((holderOrder s : ℕ) : ℝ) = (⌈s⌉ : ℝ) - 1 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) htoNat
      push_cast at h
      exact h
    have h1 : ((∑ j : Fin d, w j : ℕ) : ℝ) + 2 < (⌈s⌉ : ℝ) := by linarith
    have h2 : (((∑ j : Fin d, w j) + 1 : ℕ) : ℝ) < ((holderOrder s : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast h2
  have hpush1 : ∀ x ∈ unitCube d, coordDerivWithin k (partialDeriv w f) x =
      partialDeriv (Function.update w k (w k + 1)) f x := by
    intro x hx
    have hmi : (w + fun j : Fin d => if j = k then (1 : ℕ) else 0) =
        Function.update w k (w k + 1) := by
      funext j
      by_cases hjk : j = k
      · simp [Function.update, hjk]
      · simp [Function.update, hjk]
    have h := statopia_math_node_3177955072_dae58be7 d (holderOrder s) f w hf.1
      (by omega) k x hx
    rw [hmi] at h
    exact h
  have hpush2 : ∀ x ∈ unitCube d,
      coordDerivWithin k (coordDerivWithin k (partialDeriv w f)) x =
        partialDeriv (Function.update w k (w k + 2)) f x := by
    intro x hx
    have hsum_upd : (∑ j : Fin d, Function.update w k (w k + 1) j) < holderOrder s := by
      have hsplit : (∑ j : Fin d, Function.update w k (w k + 1) j) = (∑ j : Fin d, w j) + 1 := by
        have hpoint : (fun j : Fin d => Function.update w k (w k + 1) j) =
            fun j : Fin d => w j + (if j = k then 1 else 0) := by
          funext j
          by_cases hjk : j = k
          · simp [Function.update, hjk]
          · simp [Function.update, hjk]
        rw [hpoint, Finset.sum_add_distrib]
        simp
      rw [hsplit]
      exact hm_lt
    have hmi2 : ((Function.update w k (w k + 1)) + fun j : Fin d => if j = k then (1 : ℕ) else 0) =
        Function.update w k (w k + 2) := by
      funext j
      by_cases hjk : j = k
      · simp [Function.update, hjk]
      · simp [Function.update, hjk]
    have hcongr : coordDerivWithin k (coordDerivWithin k (partialDeriv w f)) x =
        coordDerivWithin k (partialDeriv (Function.update w k (w k + 1)) f) x := by
      have hEqOn : Set.EqOn (coordDerivWithin k (partialDeriv w f))
          (partialDeriv (Function.update w k (w k + 1)) f) (unitCube d) :=
        fun y hy => hpush1 y hy
      have hfd := fderivWithin_congr' (𝕜 := ℝ)
        (f₁ := coordDerivWithin k (partialDeriv w f)) hEqOn hx
      exact congrArg (fun L => L (Pi.single k 1)) hfd
    have hB := statopia_math_node_3177955072_dae58be7 d (holderOrder s) f
      (Function.update w k (w k + 1)) hf.1 hsum_upd k x hx
    rw [hmi2] at hB
    rw [hcongr]
    exact hB
  have hcont : ContinuousOn (partialDeriv w f) (unitCube d) :=
    (hf.1 w (by omega)).continuousOn
  have hEbd : ∀ (mu : Fin d → DiffSign) (j : Fin d),
      -(h j / 2) ≤ (match mu j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2) ∧
        (match mu j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2) ≤ h j / 2 := by
    intro mu j
    have hh : (0 : ℝ) < h j := hh_pos j
    have key : ∀ s : DiffSign,
        -(h j / 2) ≤ (match s with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2) ∧
          (match s with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2) ≤ h j / 2 := by
      intro s
      cases s <;> (constructor <;> simp <;> linarith)
    exact key (mu j)
  have hpt : ∀ (mu : Fin d → DiffSign) (t : ℝ),
      (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        = (fun j : Fin d => y j +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)) + t • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
    intro mu t
    funext j
    by_cases hjk : j = k
    · simp [hjk, Pi.smul_apply, smul_eq_mul, add_assoc, add_comm, add_left_comm]
    · simp [hjk, Pi.smul_apply, smul_eq_mul]
  have hmem : ∀ (mu : Fin d → DiffSign), (∀ j : Fin d, j ∉ U → mu j = DiffSign.zero) →
      ∀ t ∈ Set.Icc (-(h k / 2)) (h k / 2),
        (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)) ∈ unitCube d := by
    intro mu hmu t ht
    have htlo : -(h k / 2) ≤ t := ht.1
    have hthi : t ≤ h k / 2 := ht.2
    intro j
    show (if j = k then y j + t else y j) +
        (match mu j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2) ∈ Set.Icc (0 : ℝ) 1
    by_cases hjk : j = k
    · rw [hjk]
      have hz0 : mu k = DiffSign.zero := hmu k hk
      have hE : (match mu k with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) = 0 := by simp [hz0]
      have hkadm := hadm k hk_mem
      have hgoal : y k + t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hkadm.1], by linarith [hkadm.2]⟩
      simpa [hE] using hgoal
    · by_cases hjU : j ∈ U
      · have hjadm := hadm j (Finset.mem_insert_of_mem hjU)
        obtain ⟨hb1, hb2⟩ := hEbd mu j
        have hif : (if j = k then y j + t else y j) = y j := by simp [hjk]
        rw [hif]
        exact ⟨by linarith [hjadm.1, hb1], by linarith [hjadm.2, hb2]⟩
      · have hz0 : mu j = DiffSign.zero := hmu j hjU
        have hE : (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) = 0 := by simp [hz0]
        have hif : (if j = k then y j + t else y j) = y j := by simp [hjk]
        have hgoal : y j ∈ Set.Icc (0 : ℝ) 1 := hy j
        simpa [hE, hif] using hgoal
  have hterm : ∀ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
      ContinuousOn (fun t : ℝ => partialDeriv w f
        (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        (Set.Icc (-(h k / 2)) (h k / 2)) := by
    intro mu hmu
    have hmu' : ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero := (Finset.mem_filter.1 hmu).2
    have hraw : ContinuousOn (fun t : ℝ => (fun j : Fin d =>
        (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        (Set.Icc (-(h k / 2)) (h k / 2)) := by
      have h2 : Continuous (fun t : ℝ => (fun j : Fin d => y j +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)) + t • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := by
        fun_prop
      have heq : (fun t : ℝ => (fun j : Fin d => y j +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)) + t • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          = (fun t : ℝ => (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2))) :=
        funext (fun t => (hpt mu t).symm)
      rw [heq] at h2
      exact h2.continuousOn
    exact ContinuousOn.comp' hcont hraw (fun t ht => hmem mu hmu' t ht)
  have hsum : ContinuousOn Ψ (Set.Icc (-(h k / 2)) (h k / 2)) := by
    have hΨ : Ψ = fun t : ℝ => ∑ mu ∈ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          partialDeriv w f (fun j : Fin d => (if j = k then y j + t else y j) +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)) := rfl
    rw [hΨ]
    classical
    have hgen : ∀ s : Finset (Fin d → DiffSign),
        s ⊆ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) →
        ContinuousOn (fun t : ℝ => ∑ mu ∈ s,
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            partialDeriv w f (fun j : Fin d => (if j = k then y j + t else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
          (Set.Icc (-(h k / 2)) (h k / 2)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _
        simpa using (continuous_const (y := (0 : ℝ))).continuousOn
      · intro a s' has' ih hsub
        have ha : a ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) :=
          hsub (Finset.mem_insert_self a s')
        have hsub' : s' ⊆ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) :=
          fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have h1 : ContinuousOn (fun t : ℝ =>
            (∏ j : Fin d, if j ∈ U then DiffSign.weight (a j) else (1 : ℝ)) *
              partialDeriv w f (fun j : Fin d => (if j = k then y j + t else y j) +
                (match a j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
            (Set.Icc (-(h k / 2)) (h k / 2)) := by
          have hc : ContinuousOn (fun _ : ℝ =>
              (∏ j : Fin d, if j ∈ U then DiffSign.weight (a j) else (1 : ℝ)))
              (Set.Icc (-(h k / 2)) (h k / 2)) := continuous_const.continuousOn
          exact hc.mul (hterm a ha)
        have h2 := h1.add (ih hsub')
        simpa only [Finset.sum_insert has'] using h2
    exact hgen _ (fun x hx => hx)
  have hline_d : ∀ (mu : Fin d → DiffSign) (t : ℝ),
      HasDerivAt (fun t' : ℝ => (fun j : Fin d => (if j = k then y j + t' else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        (Pi.single k (1 : ℝ) : Fin d → ℝ) t := by
    intro mu t
    have hshift : HasDerivAt (fun t' : ℝ => (fun j : Fin d => y j +
        (match mu j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2)) + t' • (Pi.single k (1 : ℝ) : Fin d → ℝ))
        (Pi.single k (1 : ℝ) : Fin d → ℝ) t := by
      have h1 : HasDerivAt (fun t' : ℝ => t' • (Pi.single k (1 : ℝ) : Fin d → ℝ))
          (Pi.single k (1 : ℝ) : Fin d → ℝ) t := by
        simpa using (hasDerivAt_id t).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
      exact h1.const_add _
    have heq : (fun t' : ℝ => (fun j : Fin d => (if j = k then y j + t' else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        = (fun t' : ℝ => (fun j : Fin d => y j +
        (match mu j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2)) + t' • (Pi.single k (1 : ℝ) : Fin d → ℝ)) :=
      funext (fun t' => hpt mu t')
    rw [heq]
    exact hshift
  have hchain : ∀ (g : (Fin d → ℝ) → ℝ), DifferentiableOn ℝ g (unitCube d) →
      ∀ (mu : Fin d → DiffSign), (∀ j : Fin d, j ∉ U → mu j = DiffSign.zero) →
      ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
        HasDerivAt (fun t' : ℝ => g (fun j : Fin d => (if j = k then y j + t' else y j) +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
          (coordDerivWithin k g (fun j : Fin d => (if j = k then y j + t else y j) +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t := by
    intro g hg mu hmu t ht
    have hfw : HasFDerivWithinAt g
        (fderivWithin ℝ g (unitCube d) (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        (unitCube d) (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)) :=
      (hg (fun j : Fin d => (if j = k then y j + t else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        (hmem mu hmu t (Set.Ioo_subset_Icc_self ht))).hasFDerivWithinAt
    have hev : Filter.Eventually
        (fun t' : ℝ => (fun j : Fin d => (if j = k then y j + t' else y j) +
          (match mu j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)) ∈ unitCube d) (nhds t) :=
      Filter.Eventually.mono
        (show Set.Ioo (-(h k / 2)) (h k / 2) ∈ nhds t from isOpen_Ioo.mem_nhds ht)
        (fun t' ht' => hmem mu hmu t' (Set.Ioo_subset_Icc_self ht'))
    exact hfw.comp_hasDerivAt t (hline_d mu t) hev
  have hsum_deriv : ∀ (g : (Fin d → ℝ) → ℝ), DifferentiableOn ℝ g (unitCube d) →
      ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
        HasDerivAt (fun t' : ℝ => ∑ mu ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            g (fun j : Fin d => (if j = k then y j + t' else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
          (∑ mu ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
            (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
              coordDerivWithin k g (fun j : Fin d => (if j = k then y j + t else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t := by
    intro g hg t ht
    classical
    have key : ∀ s : Finset (Fin d → DiffSign),
        s ⊆ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) →
        HasDerivAt (fun t' : ℝ => ∑ mu ∈ s,
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            g (fun j : Fin d => (if j = k then y j + t' else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
          (∑ mu ∈ s,
            (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
              coordDerivWithin k g (fun j : Fin d => (if j = k then y j + t else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _
        simpa using hasDerivAt_const t (0 : ℝ)
      · intro a s' has' ih hsub
        have ha : a ∈ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) :=
          hsub (Finset.mem_insert_self a s')
        have hsub' : s' ⊆ (Finset.univ.filter
            (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)) :=
          fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have h1 : HasDerivAt (fun t' : ℝ =>
            (∏ j : Fin d, if j ∈ U then DiffSign.weight (a j) else (1 : ℝ)) *
              g (fun j : Fin d => (if j = k then y j + t' else y j) +
                (match a j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
            ((∏ j : Fin d, if j ∈ U then DiffSign.weight (a j) else (1 : ℝ)) *
              coordDerivWithin k g (fun j : Fin d => (if j = k then y j + t else y j) +
                (match a j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t :=
          (hchain g hg a (Finset.mem_filter.1 ha).2 t ht).const_mul _
        have h2 := h1.add (ih hsub')
        simpa only [Finset.sum_insert has'] using h2
    exact key _ (fun x hx => hx)
  have hupd_lt : (∑ j : Fin d, Function.update w k (w k + 1) j) < holderOrder s := by
    have hsplit : (∑ j : Fin d, Function.update w k (w k + 1) j) = (∑ j : Fin d, w j) + 1 := by
      have hpoint : (fun j : Fin d => Function.update w k (w k + 1) j) =
          fun j : Fin d => w j + (if j = k then 1 else 0) := by
        funext j
        by_cases hjk : j = k
        · simp [Function.update, hjk]
        · simp [Function.update, hjk]
      rw [hpoint, Finset.sum_add_distrib]
      simp
    rw [hsplit]
    exact hm_lt
  have hderiv_eq : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), deriv Ψ t =
      ∑ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          coordDerivWithin k (partialDeriv w f) (fun j : Fin d => (if j = k then y j + t else y j) +
            (match mu j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)) := by
    intro t ht
    exact (hsum_deriv (partialDeriv w f) (hf.1 w (by omega)) t ht).deriv
  have hderiv_eq2 : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2), deriv Ψ t =
      ∑ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          partialDeriv (Function.update w k (w k + 1)) f
            (fun j : Fin d => (if j = k then y j + t else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2)) := by
    intro t ht
    rw [hderiv_eq t ht]
    refine Finset.sum_congr rfl (fun mu hmu => ?_)
    rw [hpush1 _ (hmem mu (Finset.mem_filter.1 hmu).2 t (Set.Ioo_subset_Icc_self ht))]
  have hpush2' : ∀ x ∈ unitCube d,
      coordDerivWithin k (partialDeriv (Function.update w k (w k + 1)) f) x =
        partialDeriv (Function.update w k (w k + 2)) f x := by
    intro x hx
    have hmi2 : ((Function.update w k (w k + 1)) + fun j : Fin d => if j = k then (1 : ℕ) else 0) =
        Function.update w k (w k + 2) := by
      funext j
      by_cases hjk : j = k
      · simp [Function.update, hjk]
      · simp [Function.update, hjk]
    have hB := statopia_math_node_3177955072_dae58be7 d (holderOrder s) f
      (Function.update w k (w k + 1)) hf.1 hupd_lt k x hx
    rw [hmi2] at hB
    exact hB
  have hhas2 : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
      HasDerivAt (deriv Ψ)
        (∑ mu ∈ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            coordDerivWithin k (partialDeriv (Function.update w k (w k + 1)) f)
              (fun j : Fin d => (if j = k then y j + t else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t := by
    intro t ht
    have hF : HasDerivAt (fun t' : ℝ => ∑ mu ∈ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            partialDeriv (Function.update w k (w k + 1)) f
              (fun j : Fin d => (if j = k then y j + t' else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        (∑ mu ∈ (Finset.univ.filter
          (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
          (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
            coordDerivWithin k (partialDeriv (Function.update w k (w k + 1)) f)
              (fun j : Fin d => (if j = k then y j + t else y j) +
                (match mu j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) t :=
      hsum_deriv (partialDeriv (Function.update w k (w k + 1)) f) (hf.1 _ hupd_lt) t ht
    have hFE := Filter.Eventually.mono
      (show Set.Ioo (-(h k / 2)) (h k / 2) ∈ nhds t from isOpen_Ioo.mem_nhds ht)
      (fun t' ht' => hderiv_eq2 t' ht')
    exact (Filter.EventuallyEq.hasDerivAt_iff hFE).mpr hF
  have hV2 : ∀ t ∈ Set.Ioo (-(h k / 2)) (h k / 2),
      (∑ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          coordDerivWithin k (partialDeriv (Function.update w k (w k + 1)) f)
            (fun j : Fin d => (if j = k then y j + t else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
      = (∑ mu ∈ (Finset.univ.filter
        (fun mu : Fin d → DiffSign => ∀ j : Fin d, j ∉ U → mu j = DiffSign.zero)),
        (∏ j : Fin d, if j ∈ U then DiffSign.weight (mu j) else (1 : ℝ)) *
          partialDeriv (Function.update w k (w k + 2)) f
            (fun j : Fin d => (if j = k then y j + t else y j) +
              (match mu j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2))) := by
    intro t ht
    refine Finset.sum_congr rfl (fun mu hmu => ?_)
    rw [hpush2' _ (hmem mu (Finset.mem_filter.1 hmu).2 t (Set.Ioo_subset_Icc_self ht))]



  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsum
  · intro t ht
    exact (hsum_deriv (partialDeriv w f) (hf.1 w (by omega)) t ht).differentiableAt
  · intro t ht
    exact (hhas2 t ht).differentiableAt
  · intro t ht
    rw [(hhas2 t ht).deriv, hV2 t ht]
    exact hK t ht
  /- @proof-region region.target-node.session.746c08595c7407aa end -/

end
end Statlib.Imported

