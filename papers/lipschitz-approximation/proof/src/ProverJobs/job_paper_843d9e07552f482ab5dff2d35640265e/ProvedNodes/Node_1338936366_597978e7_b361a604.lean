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
theorem statopia_math_node_1338936366_597978e7 : ∀ (d : ℕ) (hd : 2 ≤ d) (Ms : ℝ) (t : ℝ) (β : Idx d → ℝ),
    (let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ :=
        fun i j =>
          if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
          else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
          else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
          else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
          else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
          else (if j.1 = i.1 - (d + 1) then -Ms else 0)
     let b : Fin (2 * d + 2) → ℝ :=
        fun i =>
          if i.1 = d + 1 then -Ms * t
          else if i.1 = d + 2 then Ms * t
          else if h : d + 2 < i.1 then
            Ms * β ⟨⟨i.1 - (d + 1), by omega⟩,
              by
                show 2 ≤ i.1 - (d + 1)
                omega⟩
          else 0
     ∀ (I : Finset (Fin (2 * d + 2))),
       (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
         ((V i, b i) : (Fin (d + 1) → ℝ) × ℝ) ≠ -(V j, b j)) →
       ∃ (coord : Fin (2 * d + 2) → Fin (d + 1)) (val : Fin (2 * d + 2) → ℝ),
         (∀ (i : Fin (2 * d + 2)) (j : Fin (d + 1)),
             V i j = if j = coord i then val i else 0) ∧
         (∀ j : Fin (d + 1),
             (∑ i : {i : Fin (2 * d + 2) // i ∈ I},
                 (if j = coord i.1 then (val i.1) ^ 2 else 0)) ≤ 1 + Ms ^ 2)) := by
  /- @proof-region region.target-node.session.f7946ff342540030 begin -/
  intro d hd Ms t β
  intro V b
  let cfun : Fin (2 * d + 2) → ℕ := fun i =>
    if i.1 = 0 then 0
    else if i.1 = 1 then 1
    else if i.1 ≤ d then i.1
    else if i.1 = d + 1 then 1
    else if i.1 = d + 2 then 1
    else i.1 - (d + 1)
  have cfun_lt : ∀ i, cfun i < d + 1 := by
    intro i
    have hi2 : i.1 < 2 * d + 2 := i.2
    simp only [cfun]
    split_ifs with h0 h1 hle hd1 hd2 <;> omega
  let coord : Fin (2 * d + 2) → Fin (d + 1) := fun i => ⟨cfun i, cfun_lt i⟩
  let val : Fin (2 * d + 2) → ℝ := fun i =>
    if i.1 = 0 then (1 : ℝ)
    else if i.1 = 1 then 1
    else if i.1 ≤ d then 1
    else if i.1 = d + 1 then Ms
    else if i.1 = d + 2 then -Ms
    else -Ms
  intro I hI
  refine ⟨coord, val, ?_, ?_⟩
  · intro i j
    have hRHS : ∀ (c : Fin (d + 1)) (v : ℝ),
        (if j = c then v else 0) = (if j.1 = c.1 then v else 0) := by
      intro c v
      by_cases h : j = c
      · rw [if_pos h, if_pos (Fin.ext_iff.mp h)] <;> rfl
      · have h' : ¬ (j.1 = c.1) := fun hh => h (Fin.ext hh)
        rw [if_neg h, if_neg h'] <;> rfl
    have hVeq : V i j = (if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
        else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
        else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
        else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
        else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
        else (if j.1 = i.1 - (d + 1) then -Ms else 0)) := rfl
    have hC : cfun i = (if i.1 = 0 then (0 : ℕ) else if i.1 = 1 then 1
        else if i.1 ≤ d then i.1 else if i.1 = d + 1 then 1
        else if i.1 = d + 2 then 1 else i.1 - (d + 1)) := rfl
    have hB : val i = (if i.1 = 0 then (1 : ℝ) else if i.1 = 1 then 1
        else if i.1 ≤ d then 1 else if i.1 = d + 1 then Ms
        else if i.1 = d + 2 then -Ms else -Ms) := rfl
    have hcval : (coord i).1 = cfun i := rfl
    rw [hRHS (coord i) (val i), hcval]
    by_cases h0 : i.1 = 0
    · rw [show cfun i = (0:ℕ) by rw [hC, if_pos h0] <;> rfl,
          show val i = (1:ℝ) by rw [hB, if_pos h0] <;> rfl,
          show V i j = (if j.1 = 0 then (1:ℝ) else 0) by rw [hVeq, if_pos h0] <;> rfl]
    by_cases h1 : i.1 = 1
    · rw [show cfun i = (1:ℕ) by rw [hC, if_neg h0, if_pos h1] <;> rfl,
          show val i = (1:ℝ) by rw [hB, if_neg h0, if_pos h1] <;> rfl,
          show V i j = (if j.1 = 1 then (1:ℝ) else 0) by rw [hVeq, if_neg h0, if_pos h1] <;> rfl]
    by_cases hle : i.1 ≤ d
    · rw [show cfun i = i.1 by rw [hC, if_neg h0, if_neg h1, if_pos hle] <;> rfl,
          show val i = (1:ℝ) by rw [hB, if_neg h0, if_neg h1, if_pos hle] <;> rfl,
          show V i j = (if j.1 = i.1 then (1:ℝ) else 0) by rw [hVeq, if_neg h0, if_neg h1, if_pos hle] <;> rfl]
    by_cases hd1 : i.1 = d + 1
    · rw [show cfun i = (1:ℕ) by rw [hC, if_neg h0, if_neg h1, if_neg hle, if_pos hd1] <;> rfl,
          show val i = Ms by rw [hB, if_neg h0, if_neg h1, if_neg hle, if_pos hd1] <;> rfl,
          show V i j = (if j.1 = 1 then Ms else 0) by rw [hVeq, if_neg h0, if_neg h1, if_neg hle, if_pos hd1] <;> rfl]
    by_cases hd2 : i.1 = d + 2
    · rw [show cfun i = (1:ℕ) by rw [hC, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_pos hd2] <;> rfl,
          show val i = -Ms by rw [hB, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_pos hd2] <;> rfl,
          show V i j = (if j.1 = 1 then -Ms else 0) by rw [hVeq, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_pos hd2] <;> rfl]
    · rw [show cfun i = i.1 - (d + 1) by rw [hC, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_neg hd2] <;> rfl,
          show val i = -Ms by rw [hB, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_neg hd2] <;> rfl,
          show V i j = (if j.1 = i.1 - (d + 1) then -Ms else 0) by rw [hVeq, if_neg h0, if_neg h1, if_neg hle, if_neg hd1, if_neg hd2] <;> rfl]
  · intro j
    have hcv : ∀ i : Fin (2 * d + 2), (coord i).1 = cfun i := fun i => rfl
    have hCgen : ∀ i : Fin (2 * d + 2), cfun i = (if i.1 = 0 then (0 : ℕ) else if i.1 = 1 then 1 else if i.1 ≤ d then i.1 else if i.1 = d + 1 then 1 else if i.1 = d + 2 then 1 else i.1 - (d + 1)) := fun i => rfl
    have hBgen : ∀ i : Fin (2 * d + 2), val i = (if i.1 = 0 then (1 : ℝ) else if i.1 = 1 then 1 else if i.1 ≤ d then 1 else if i.1 = d + 1 then Ms else if i.1 = d + 2 then -Ms else -Ms) := fun i => rfl
    have hfib : ∀ (i : Fin (2 * d + 2)) (k : Fin (d + 1)), coord i = k →
        i.1 = k.1 ∨ (k.1 = 1 ∧ (i.1 = d + 1 ∨ i.1 = d + 2)) ∨ (2 ≤ k.1 ∧ i.1 = d + 1 + k.1) := by
      intro i k h
      have hk : cfun i = k.1 := by
        have hh := congrArg Fin.val h
        rwa [hcv] at hh
      by_cases hi0 : i.1 = 0
      · left; rw [hCgen] at hk; rw [if_pos hi0] at hk; omega
      by_cases hi1 : i.1 = 1
      · left; rw [hCgen] at hk; rw [if_neg hi0, if_pos hi1] at hk; omega
      by_cases hle : i.1 ≤ d
      · left; rw [hCgen] at hk; rw [if_neg hi0, if_neg hi1, if_pos hle] at hk; omega
      by_cases hd1 : i.1 = d + 1
      · right; left
        rw [hCgen] at hk
        rw [if_neg hi0, if_neg hi1, if_neg hle, if_pos hd1] at hk
        exact ⟨by omega, Or.inl hd1⟩
      by_cases hd2 : i.1 = d + 2
      · right; left
        rw [hCgen] at hk
        rw [if_neg hi0, if_neg hi1, if_neg hle, if_neg hd1, if_pos hd2] at hk
        exact ⟨by omega, Or.inr hd2⟩
      · right; right
        rw [hCgen] at hk
        rw [if_neg hi0, if_neg hi1, if_neg hle, if_neg hd1, if_neg hd2] at hk
        exact ⟨by omega, by omega⟩
    have hconv : (∑ i : {i : Fin (2 * d + 2) // i ∈ I}, (if j = coord i.1 then (val i.1) ^ 2 else 0))
        = ∑ i ∈ I, (if j = coord i then (val i) ^ 2 else 0) := by
      simpa only [] using (Finset.sum_coe_sort I (fun i => (if j = coord i then (val i) ^ 2 else 0)))
    rw [hconv]
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hia : ∀ i : Fin (2*d+2), i ≠ (⟨0, by omega⟩ : Fin (2*d+2)) → (if j = coord i then (val i)^2 else 0) = 0 := by
        intro i hi
        exact if_neg (by
          intro hjc
          apply hi
          rcases hfib i j hjc.symm with h | ⟨h1e, _⟩ | ⟨h2e, _⟩
          · exact Fin.ext (by show i.1 = 0; omega)
          · omega
          · omega)
      have e1 : ∑ i ∈ I ∩ ({⟨0, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0)
          = ∑ i ∈ I, (if j = coord i then (val i)^2 else 0) := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro x hxI hxnot
        apply hia x
        intro hx
        exact hxnot (Finset.mem_inter.mpr ⟨hxI, Finset.mem_singleton.mpr hx⟩)
      have e2 : ∑ i ∈ I ∩ ({⟨0, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0)
          ≤ ∑ i ∈ ({⟨0, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro x _ _
        split_ifs <;> positivity
      have e3 : ∑ i ∈ ({⟨0, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ 1 + Ms^2 := by
        rw [Finset.sum_singleton]
        have hc0 : j = coord (⟨0, by omega⟩ : Fin (2*d+2)) := by
          apply Fin.ext
          rw [hcv, hCgen, if_pos (rfl : (⟨0, by omega⟩ : Fin (2*d+2)).1 = 0)]
          exact hj0
        have hv0 : val (⟨0, by omega⟩ : Fin (2*d+2)) = 1 := by
          rw [hBgen, if_pos (rfl : (⟨0, by omega⟩ : Fin (2*d+2)).1 = 0)] <;> rfl
        rw [if_pos hc0, hv0]
        have hs := sq_nonneg Ms
        nlinarith
      linarith [e1, e2, e3]
    · rcases eq_or_ne j.1 1 with hj1 | hj1
      · have hj_eq : j = (⟨1, by omega⟩ : Fin (d + 1)) := Fin.ext (by simpa using hj1)
        have hvm1 : (⟨1, by omega⟩ : Fin (2*d+2)).1 = 1 := rfl
        have hvm2 : (⟨d+1, by omega⟩ : Fin (2*d+2)).1 = d + 1 := rfl
        have hvm3 : (⟨d+2, by omega⟩ : Fin (2*d+2)).1 = d + 2 := rfl
        have hVgen : ∀ (i : Fin (2*d+2)) (k : Fin (d+1)), V i k = (if i.1 = 0 then (if k.1 = 0 then (1:ℝ) else 0) else if i.1 = 1 then (if k.1 = 1 then (1:ℝ) else 0) else if i.1 ≤ d then (if k.1 = i.1 then (1:ℝ) else 0) else if i.1 = d+1 then (if k.1 = 1 then Ms else 0) else if i.1 = d+2 then (if k.1 = 1 then -Ms else 0) else (if k.1 = i.1 - (d+1) then -Ms else 0)) := fun i k => rfl
        have hbgen : ∀ i : Fin (2*d+2), b i = (if i.1 = d + 1 then -Ms * t
            else if i.1 = d + 2 then Ms * t
            else if h : d + 2 < i.1 then
              Ms * β ⟨⟨i.1 - (d + 1), by omega⟩,
                by
                  show 2 ≤ i.1 - (d + 1)
                  omega⟩
            else 0) := fun i => rfl
        have hc1 : coord (⟨1, by omega⟩ : Fin (2*d+2)) = (⟨1, by omega⟩ : Fin (d+1)) := by
          apply Fin.ext
          rw [hcv, hCgen, if_neg (by rw [hvm1]; omega), if_pos (rfl : (⟨1, by omega⟩ : Fin (2*d+2)).1 = 1)] <;> rfl
        have hv1 : val (⟨1, by omega⟩ : Fin (2*d+2)) = 1 := by
          rw [hBgen, if_neg (by rw [hvm1]; omega), if_pos (rfl : (⟨1, by omega⟩ : Fin (2*d+2)).1 = 1)] <;> rfl
        have hcr1 : coord (⟨d+1, by omega⟩ : Fin (2*d+2)) = (⟨1, by omega⟩ : Fin (d+1)) := by
          apply Fin.ext
          rw [hcv, hCgen, if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_pos (rfl : (⟨d+1, by omega⟩ : Fin (2*d+2)).1 = d + 1)] <;> rfl
        have hvr1 : val (⟨d+1, by omega⟩ : Fin (2*d+2)) = Ms := by
          rw [hBgen, if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_pos (rfl : (⟨d+1, by omega⟩ : Fin (2*d+2)).1 = d + 1)] <;> rfl
        have hcr2 : coord (⟨d+2, by omega⟩ : Fin (2*d+2)) = (⟨1, by omega⟩ : Fin (d+1)) := by
          apply Fin.ext
          rw [hcv, hCgen, if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_pos (rfl : (⟨d+2, by omega⟩ : Fin (2*d+2)).1 = d + 2)] <;> rfl
        have hvr2 : val (⟨d+2, by omega⟩ : Fin (2*d+2)) = -Ms := by
          rw [hBgen, if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_pos (rfl : (⟨d+2, by omega⟩ : Fin (2*d+2)).1 = d + 2)] <;> rfl
        have hVr1 : ∀ k : Fin (d+1), V (⟨d+1, by omega⟩ : Fin (2*d+2)) k = (if k.1 = 1 then Ms else 0) := by
          intro k
          rw [hVgen, if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_neg (by rw [hvm2]; omega), if_pos (rfl : (⟨d+1, by omega⟩ : Fin (2*d+2)).1 = d + 1)] <;> rfl
        have hVr2 : ∀ k : Fin (d+1), V (⟨d+2, by omega⟩ : Fin (2*d+2)) k = (if k.1 = 1 then -Ms else 0) := by
          intro k
          rw [hVgen, if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_neg (by rw [hvm3]; omega), if_pos (rfl : (⟨d+2, by omega⟩ : Fin (2*d+2)).1 = d + 2)] <;> rfl
        have hVneg : V (⟨d+1, by omega⟩ : Fin (2*d+2)) = -(V (⟨d+2, by omega⟩ : Fin (2*d+2))) := by
          funext k
          show V (⟨d+1, by omega⟩ : Fin (2*d+2)) k = -(V (⟨d+2, by omega⟩ : Fin (2*d+2)) k)
          rw [hVr1 k, hVr2 k]
          by_cases hk : k.1 = 1
          · rw [if_pos hk, if_pos hk]; ring
          · rw [if_neg hk, if_neg hk]; ring
        have hb1 : b (⟨d+1, by omega⟩ : Fin (2*d+2)) = -Ms * t := by
          rw [hbgen, if_pos (rfl : (⟨d+1, by omega⟩ : Fin (2*d+2)).1 = d + 1)] <;> rfl
        have hb2 : b (⟨d+2, by omega⟩ : Fin (2*d+2)) = Ms * t := by
          rw [hbgen, if_neg (by rw [hvm3]; omega), if_pos (rfl : (⟨d+2, by omega⟩ : Fin (2*d+2)).1 = d + 2)] <;> rfl
        have hbneg : b (⟨d+1, by omega⟩ : Fin (2*d+2)) = -(b (⟨d+2, by omega⟩ : Fin (2*d+2))) := by
          rw [hb1, hb2]; ring
        have hrow_nb : ¬ ((⟨d+1, by omega⟩ : Fin (2*d+2)) ∈ I ∧ (⟨d+2, by omega⟩ : Fin (2*d+2)) ∈ I) := by
          rintro ⟨h1, h2⟩
          have hne : (⟨d+1, by omega⟩ : Fin (2*d+2)) ≠ ⟨d+2, by omega⟩ := by
            intro h
            have e : d + 1 = d + 2 := by simpa using congrArg Fin.val h
            omega
          exact (hI _ h1 _ h2 hne) (Prod.ext hVneg hbneg)
        by_cases hr1 : (⟨d+1, by omega⟩ : Fin (2*d+2)) ∈ I
        · have hr2 : (⟨d+2, by omega⟩ : Fin (2*d+2)) ∉ I := fun h2 => hrow_nb ⟨hr1, h2⟩
          have hvan : ∀ i : Fin (2*d+2), i ∈ I → i ∉ ({⟨1, by omega⟩, ⟨d+1, by omega⟩} : Finset (Fin (2*d+2))) → (if j = coord i then (val i)^2 else 0) = 0 := by
            intro i hiI hi
            exact if_neg (by
              intro hjc
              rcases hfib i j hjc.symm with h | ⟨h1e, hd⟩ | ⟨h2e, _⟩
              · apply hi
                rw [Finset.mem_insert, Finset.mem_singleton]; left
                exact Fin.ext (by show i.1 = 1; rw [h, hj1])
              · rcases hd with hd | hd
                · apply hi
                  rw [Finset.mem_insert, Finset.mem_singleton]; right
                  exact Fin.ext (by show i.1 = d + 1; exact hd)
                · have hie : i = (⟨d+2, by omega⟩ : Fin (2*d+2)) := Fin.ext (by show i.1 = d + 2; exact hd)
                  rw [hie] at hiI
                  exact hr2 hiI
              · omega)
          have e1 : ∑ i ∈ I ∩ ({⟨1, by omega⟩, ⟨d+1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) = ∑ i ∈ I, (if j = coord i then (val i)^2 else 0) := by
            apply Finset.sum_subset Finset.inter_subset_left
            intro x hxI hxnot
            exact hvan x hxI (by intro hxT; exact hxnot (Finset.mem_inter.mpr ⟨hxI, hxT⟩))
          have e2 : ∑ i ∈ I ∩ ({⟨1, by omega⟩, ⟨d+1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ ∑ i ∈ ({⟨1, by omega⟩, ⟨d+1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            intro x _ _
            split_ifs <;> positivity
          have hne1 : (⟨1, by omega⟩ : Fin (2*d+2)) ≠ ⟨d+1, by omega⟩ := by
            intro h
            have e : (1:ℕ) = d + 1 := by simpa using congrArg Fin.val h
            omega
          have e3 : ∑ i ∈ ({⟨1, by omega⟩, ⟨d+1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ 1 + Ms^2 := by
            rw [Finset.sum_pair hne1, if_pos (by rw [hj_eq]; exact hc1.symm), if_pos (by rw [hj_eq]; exact hcr1.symm), hv1, hvr1]
            nlinarith
          linarith [e1, e2, e3]
        · have hr1' : (⟨d+1, by omega⟩ : Fin (2*d+2)) ∉ I := hr1
          have hvan : ∀ i : Fin (2*d+2), i ∈ I → i ∉ ({⟨1, by omega⟩, ⟨d+2, by omega⟩} : Finset (Fin (2*d+2))) → (if j = coord i then (val i)^2 else 0) = 0 := by
            intro i hiI hi
            exact if_neg (by
              intro hjc
              rcases hfib i j hjc.symm with h | ⟨h1e, hd⟩ | ⟨h2e, _⟩
              · apply hi
                rw [Finset.mem_insert, Finset.mem_singleton]; left
                exact Fin.ext (by show i.1 = 1; rw [h, hj1])
              · rcases hd with hd | hd
                · have hie : i = (⟨d+1, by omega⟩ : Fin (2*d+2)) := Fin.ext (by show i.1 = d + 1; exact hd)
                  rw [hie] at hiI
                  exact hr1' hiI
                · apply hi
                  rw [Finset.mem_insert, Finset.mem_singleton]; right
                  exact Fin.ext (by show i.1 = d + 2; exact hd)
              · omega)
          have e1 : ∑ i ∈ I ∩ ({⟨1, by omega⟩, ⟨d+2, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) = ∑ i ∈ I, (if j = coord i then (val i)^2 else 0) := by
            apply Finset.sum_subset Finset.inter_subset_left
            intro x hxI hxnot
            exact hvan x hxI (by intro hxT; exact hxnot (Finset.mem_inter.mpr ⟨hxI, hxT⟩))
          have e2 : ∑ i ∈ I ∩ ({⟨1, by omega⟩, ⟨d+2, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ ∑ i ∈ ({⟨1, by omega⟩, ⟨d+2, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            intro x _ _
            split_ifs <;> positivity
          have hne2 : (⟨1, by omega⟩ : Fin (2*d+2)) ≠ ⟨d+2, by omega⟩ := by
            intro h
            have e : (1:ℕ) = d + 2 := by simpa using congrArg Fin.val h
            omega
          have e3 : ∑ i ∈ ({⟨1, by omega⟩, ⟨d+2, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ 1 + Ms^2 := by
            rw [Finset.sum_pair hne2, if_pos (by rw [hj_eq]; exact hc1.symm), if_pos (by rw [hj_eq]; exact hcr2.symm), hv1, hvr2]
            nlinarith
          linarith [e1, e2, e3]
      · have hj2 : 2 ≤ j.1 := by omega
        have hjd : j.1 ≤ d := by have := j.2; omega
        have hvj : (⟨j.1, by omega⟩ : Fin (2*d+2)).1 = j.1 := rfl
        have hvp : (⟨d+1+j.1, by omega⟩ : Fin (2*d+2)).1 = d + 1 + j.1 := rfl
        have hne_ab : (⟨j.1, by omega⟩ : Fin (2*d+2)) ≠ ⟨d+1+j.1, by omega⟩ := by
          intro h
          have e : j.1 = d + 1 + j.1 := by simpa using congrArg Fin.val h
          omega
        have hca : coord (⟨j.1, by omega⟩ : Fin (2*d+2)) = j := by
          apply Fin.ext
          rw [hcv, hCgen, if_neg (by rw [hvj]; exact hj0), if_neg (by rw [hvj]; exact hj1), if_pos (by rw [hvj]; exact hjd)] <;> rfl
        have hva : val (⟨j.1, by omega⟩ : Fin (2*d+2)) = 1 := by
          rw [hBgen, if_neg (by rw [hvj]; exact hj0), if_neg (by rw [hvj]; exact hj1), if_pos (by rw [hvj]; exact hjd)] <;> rfl
        have hcb : coord (⟨d+1+j.1, by omega⟩ : Fin (2*d+2)) = j := by
          apply Fin.ext
          rw [hcv, hCgen, if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega)]
          show d + 1 + j.1 - (d + 1) = j.1
          omega
        have hvb : val (⟨d+1+j.1, by omega⟩ : Fin (2*d+2)) = -Ms := by
          rw [hBgen, if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega), if_neg (by rw [hvp]; omega)] <;> rfl
        have hvan : ∀ i : Fin (2*d+2), i ∉ ({⟨j.1, by omega⟩, ⟨d+1+j.1, by omega⟩} : Finset (Fin (2*d+2))) → (if j = coord i then (val i)^2 else 0) = 0 := by
          intro i hi
          exact if_neg (by
            intro hjc
            apply hi
            rcases hfib i j hjc.symm with h | ⟨h1e, _⟩ | ⟨h2e, h3e⟩
            · rw [Finset.mem_insert, Finset.mem_singleton]; left
              exact Fin.ext (by show i.1 = j.1; omega)
            · omega
            · rw [Finset.mem_insert, Finset.mem_singleton]; right
              exact Fin.ext (by show i.1 = d + 1 + j.1; omega))
        have e1 : ∑ i ∈ I ∩ ({⟨j.1, by omega⟩, ⟨d+1+j.1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) = ∑ i ∈ I, (if j = coord i then (val i)^2 else 0) := by
          apply Finset.sum_subset Finset.inter_subset_left
          intro x hxI hxnot
          exact hvan x (by intro hxT; exact hxnot (Finset.mem_inter.mpr ⟨hxI, hxT⟩))
        have e2 : ∑ i ∈ I ∩ ({⟨j.1, by omega⟩, ⟨d+1+j.1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ ∑ i ∈ ({⟨j.1, by omega⟩, ⟨d+1+j.1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          intro x _ _
          split_ifs <;> positivity
        have e3 : ∑ i ∈ ({⟨j.1, by omega⟩, ⟨d+1+j.1, by omega⟩} : Finset (Fin (2*d+2))), (if j = coord i then (val i)^2 else 0) ≤ 1 + Ms^2 := by
          rw [Finset.sum_pair hne_ab, if_pos hca.symm, if_pos hcb.symm, hva, hvb]
          nlinarith
        linarith [e1, e2, e3]
  /- @proof-region region.target-node.session.f7946ff342540030 end -/

end

end Statlib.Imported

