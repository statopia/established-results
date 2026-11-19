import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.FNN

open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
attribute [local instance] Classical.propDecidable

set_option autoImplicit false in
theorem statopia_math_node_3935696611_e0840b5e : ∀ (d : ℕ) (hd : 2 ≤ d) (c : ℝ)
    (M : Idx d → ℝ) (hM0 : MStar c M = 0),
    let Ms : ℝ := MStar c M
    let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    ∀ J : Finset (Fin (2 * d + 2)),
      opNormMat (A.submatrix (id : Fin (d + 2) → Fin (d + 2))
        (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1)) ≤ 1 := by
  /- @proof-region region.target-node.session.67f7106b46ad0d8d begin -/
  intro d hd c M hM0
  dsimp only
  intro J
  have hrow : ∀ (r : Fin (d + 2)) (j : Fin (2 * d + 2)),
      (fun r j =>
        if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
        else if r.1 = 1 then
          ((if j.1 = d + 1 then -(c / MStar c M) else 0) + (if j.1 = d + 2 then -(c / MStar c M) else 0)
            + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / MStar c M) else 0))
        else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
        else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)) r j
      = if r.1 = 1 then 0 else if j.1 = r.1 - 1 then 1 else 0 := by
    intro r j
    rcases Nat.lt_trichotomy r.1 1 with h | h | h
    · have h0 : r.1 = 0 := by omega
      simp [h0]
    · have h1 : r.1 = 1 := h
      have hc : c / MStar c M = 0 := by rw [hM0, div_zero]
      have hk : ∀ k : Idx d, M k / MStar c M = 0 := fun k => by rw [hM0, div_zero]
      simp [h1, hc, hk]
    · have h0 : r.1 ≠ 0 := by omega
      have h1 : r.1 ≠ 1 := by omega
      by_cases h2 : r.1 = 2
      · have h21 : (2 : ℕ) - 1 = 1 := by norm_num
        simp [h2, h21]
      · simp [h0, h1, h2]
  have hlam : (fun (r : Fin (d + 2)) (j : Fin (2 * d + 2)) =>
        if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
        else if r.1 = 1 then
          ((if j.1 = d + 1 then -(c / MStar c M) else 0) + (if j.1 = d + 2 then -(c / MStar c M) else 0)
            + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / MStar c M) else 0))
        else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
        else (if j.1 = r.1 - 1 then (1 : ℝ) else 0))
      = fun (r : Fin (d + 2)) (j : Fin (2 * d + 2)) =>
          if r.1 = 1 then 0 else if j.1 = r.1 - 1 then 1 else 0 := by
    funext r j
    exact hrow r j
  simp only [hlam]
  set C : Matrix (Fin (d + 2)) {j : Fin (2 * d + 2) // j ∈ J} ℝ :=
    Matrix.submatrix
      (fun (r : Fin (d + 2)) (j : Fin (2 * d + 2)) =>
        if r.1 = 1 then 0 else if j.1 = r.1 - 1 then 1 else 0)
      (id : Fin (d + 2) → Fin (d + 2)) (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1) with hC
  have hCapply : ∀ (i : Fin (d + 2)) (j : {j : Fin (2 * d + 2) // j ∈ J}),
      C i j = if i.1 = 1 then 0 else if j.1.1 = i.1 - 1 then 1 else 0 := by
    intro i j
    rw [hC]
    rfl
  have hmain : ∀ x : EuclideanSpace ℝ {j : Fin (2 * d + 2) // j ∈ J},
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)) x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    have hx2 : ‖x‖ ^ 2 = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (x.ofLp j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : {j : Fin (2 * d + 2) // j ∈ J} => ℝ)]
      exact Finset.sum_congr rfl (fun j _ => by rw [Real.norm_eq_abs, sq_abs])
    have pick : ∀ (c : Fin (2 * d + 2)) (v : {j : Fin (2 * d + 2) // j ∈ J} → ℝ),
        (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1 = c then v j else 0))
          = if h : c ∈ J then v ⟨c, h⟩ else 0 := by
      intro c v
      by_cases h : c ∈ J
      · rw [dif_pos h]
        have hsingle : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1 = c then v j else 0))
            = (if (⟨c, h⟩ : {j : Fin (2 * d + 2) // j ∈ J}).1 = c then v ⟨c, h⟩ else 0) :=
          Finset.sum_eq_single (a := (⟨c, h⟩ : {j : Fin (2 * d + 2) // j ∈ J}))
            (fun b _ hb => by
              by_cases hbc : b.1 = c
              · exact absurd (Subtype.ext hbc) hb
              · rw [if_neg hbc])
            (fun hmem => absurd (Finset.mem_univ _) hmem)
        rw [hsingle, if_pos rfl]
      · rw [dif_neg h]
        exact Finset.sum_eq_zero (fun b _ => by
          by_cases hbc : b.1 = c
          · exact absurd (hbc ▸ b.2) h
          · rw [if_neg hbc])
    have pick2 : ∀ (c : Fin (2 * d + 2)) (v : {j : Fin (2 * d + 2) // j ∈ J} → ℝ),
        (if h : c ∈ J then v ⟨c, h⟩ else 0) ^ 2
          = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1 = c then (v j) ^ 2 else 0) := by
      intro c v
      rw [pick c (fun j => (v j) ^ 2)]
      by_cases h : c ∈ J <;> simp [h]
    have hrow2 : (∑ i : Fin (d + 2), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, C i j * x.ofLp j) ^ 2)
        = ∑ i : Fin (d + 2),
            (if i.1 = 1 then 0 else
              (if h : (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) ∈ J then
                x.ofLp ⟨⟨i.1 - 1, by omega⟩, h⟩ else 0)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i.1 = 1
      · have hzero : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, C i j * x.ofLp j) = 0 :=
          Finset.sum_eq_zero (fun j _ => by rw [hCapply i j, if_pos hi, zero_mul])
        rw [hzero, if_pos hi]
      · have hpick : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, C i j * x.ofLp j)
            = (∑ j : {j : Fin (2 * d + 2) // j ∈ J},
                (if j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) then x.ofLp j else 0)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hCapply i j, if_neg hi]
          by_cases hjc : j.1.1 = i.1 - 1
          · have hjeq : j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) := Fin.ext hjc
            rw [if_pos hjc, if_pos hjeq, one_mul]
          · have hjeq : ¬ (j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2))) := by
              intro e
              exact hjc (by rw [e])
            rw [if_neg hjc, if_neg hjeq, zero_mul]
        rw [hpick, pick (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) x.ofLp, if_neg hi]
    have hsq : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hx2]
      have h1 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)) x
          = (Matrix.toEuclideanLin C) x := rfl
      rw [h1]
      have hC2 : ‖(Matrix.toEuclideanLin C) x‖ ^ 2
          = ∑ i : Fin (d + 2), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, C i j * x.ofLp j) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + 2) => ℝ)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
        rfl
      rw [hC2, hrow2]
      calc ∑ i : Fin (d + 2),
              (if i.1 = 1 then 0 else
                (if h : (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) ∈ J then
                  x.ofLp ⟨⟨i.1 - 1, by omega⟩, h⟩ else 0)) ^ 2
          ≤ ∑ i : Fin (d + 2), ∑ j : {j : Fin (2 * d + 2) // j ∈ J},
              (if i.1 = 1 then 0 else
                if j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) then (x.ofLp j) ^ 2 else 0) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            by_cases hi : i.1 = 1
            · simp [hi]
            · rw [if_neg hi]
              rw [pick2 (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) x.ofLp]
              refine Finset.sum_le_sum (fun j _ => ?_)
              refine le_of_eq ?_
              rw [if_neg hi]
        _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, ∑ i : Fin (d + 2),
              (if i.1 = 1 then 0 else
                if j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) then (x.ofLp j) ^ 2 else 0) :=
            Finset.sum_comm
        _ ≤ ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (x.ofLp j) ^ 2 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            set n : ℕ := j.1.1 with hn
            have htake : (∑ i : Fin (d + 2),
                (if i.1 = 1 then 0 else
                  if j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) then (x.ofLp j) ^ 2 else 0))
                = ∑ i : Fin (d + 2),
                  (if i.1 = 1 then 0 else if n = i.1 - 1 then (x.ofLp j) ^ 2 else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases hi : i.1 = 1
              · rw [if_pos hi, if_pos hi]
              · rw [if_neg hi, if_neg hi]
                by_cases hk : n = i.1 - 1
                · rw [if_pos hk]
                  have hfin : j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2)) := by
                    refine Fin.ext ?_
                    show j.1.1 = i.1 - 1
                    rw [← hn]
                    exact hk
                  rw [if_pos hfin]
                · rw [if_neg hk]
                  have hfin : ¬ (j.1 = (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 2))) := by
                    intro e
                    apply hk
                    have hv := congrArg Fin.val e
                    show n = i.1 - 1
                    rw [hn]
                    exact hv
                  rw [if_neg hfin]
            rw [htake]
            by_cases hn0 : n = 0
            · have hsingle : (∑ i : Fin (d + 2),
                  (if i.1 = 1 then 0 else if n = i.1 - 1 then (x.ofLp j) ^ 2 else 0))
                  = (if (⟨0, by omega⟩ : Fin (d + 2)).1 = 1 then 0 else
                      if n = (⟨0, by omega⟩ : Fin (d + 2)).1 - 1 then (x.ofLp j) ^ 2 else 0) :=
                Finset.sum_eq_single (a := (⟨0, by omega⟩ : Fin (d + 2)))
                  (fun b _ hb => by
                    by_cases hb1 : b.1 = 1
                    · rw [if_pos hb1]
                    · rw [if_neg hb1]
                      by_cases hbn : n = b.1 - 1
                      · exfalso
                        have hb0 : b.1 = 0 := by omega
                        exact hb (Fin.ext hb0)
                      · rw [if_neg hbn])
                  (fun hmem => absurd (Finset.mem_univ _) hmem)
              rw [hsingle]
              show (if (0 : ℕ) = 1 then 0 else if n = 0 - 1 then (x.ofLp j) ^ 2 else 0)
                ≤ (x.ofLp j) ^ 2
              rw [if_neg (by norm_num : ¬ ((0 : ℕ) = 1)), if_pos (by omega)]
            · have hn1 : 1 ≤ n := by omega
              by_cases hw : n + 1 < d + 2
              · have hsingle : (∑ i : Fin (d + 2),
                    (if i.1 = 1 then 0 else if n = i.1 - 1 then (x.ofLp j) ^ 2 else 0))
                    = (if (⟨n + 1, hw⟩ : Fin (d + 2)).1 = 1 then 0 else
                        if n = (⟨n + 1, hw⟩ : Fin (d + 2)).1 - 1 then (x.ofLp j) ^ 2 else 0) :=
                  Finset.sum_eq_single (a := (⟨n + 1, hw⟩ : Fin (d + 2)))
                    (fun b _ hb => by
                      by_cases hb1 : b.1 = 1
                      · rw [if_pos hb1]
                      · rw [if_neg hb1]
                        by_cases hbn : n = b.1 - 1
                        · exfalso
                          have hb0 : b.1 = n + 1 := by omega
                          exact hb (Fin.ext hb0)
                        · rw [if_neg hbn])
                    (fun hmem => absurd (Finset.mem_univ _) hmem)
                rw [hsingle]
                show (if n + 1 = 1 then 0 else if n = n + 1 - 1 then (x.ofLp j) ^ 2 else 0)
                  ≤ (x.ofLp j) ^ 2
                rw [if_neg (by omega), if_pos (by omega)]
              · have hzero : (∑ i : Fin (d + 2),
                    (if i.1 = 1 then 0 else if n = i.1 - 1 then (x.ofLp j) ^ 2 else 0)) = 0 := by
                  refine Finset.sum_eq_zero (fun b _ => ?_)
                  by_cases hb1 : b.1 = 1
                  · rw [if_pos hb1]
                  · rw [if_neg hb1]
                    by_cases hbn : n = b.1 - 1
                    · exfalso
                      omega
                    · rw [if_neg hbn]
                rw [hzero]
                positivity
    calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)) x‖
        = Real.sqrt (‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C)) x‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  simp only [opNormMat]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one hmain
  /- @proof-region region.target-node.session.67f7106b46ad0d8d end -/

end

end Statlib.Imported

