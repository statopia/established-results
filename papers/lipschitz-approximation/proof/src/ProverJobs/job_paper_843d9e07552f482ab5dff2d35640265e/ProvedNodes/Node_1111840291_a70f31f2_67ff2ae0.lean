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
theorem statopia_math_node_1111840291_a70f31f2 : ∀ (d : ℕ) (hd : 2 ≤ d) (c h : ℝ) (M : Idx d → ℝ),
    let Ms : ℝ := MStar c M
    let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    let dM : Fin (d + 2) → ℝ := fun r => if r.1 = 1 then c * h / 2 else 0
    let sq2 : ℝ := Real.sqrt 2
    let P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := fun r j =>
      if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 1 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 2 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else if r.1 = 3 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
    ∀ I : Finset (Fin (d + 4)),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (((P * A) i, (P.mulVec dM) i) : (Fin (2 * d + 2) → ℝ) × ℝ)
          ≠ -((P * A) j, (P.mulVec dM) j)) →
      opNormMat (P.submatrix (fun i : {i : Fin (d + 4) // i ∈ I} => i.1) id) ≤ 1 := by
  /- @proof-region region.target-node.session.7d3e82d935622440 begin -/
  classical
  intro d hd c h M
  intro Ms A dM sq2 P
  intro I hI
  obtain ⟨i0, hi0⟩ : ∃ x : Fin (d + 4), x.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ x : Fin (d + 4), x.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ x : Fin (d + 4), x.1 = 2 := ⟨⟨2, by omega⟩, rfl⟩
  obtain ⟨i3, hi3⟩ : ∃ x : Fin (d + 4), x.1 = 3 := ⟨⟨3, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ x : Fin (d + 2), x.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j1, hj1⟩ : ∃ x : Fin (d + 2), x.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hProw0 : ∀ (r : Fin (d + 4)) (m : Fin (d + 2)), r.1 = 0 →
      P r m = (if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then 1 / sq2 else 0) := by
    intro r m hr
    simp only [P]
    rw [if_pos hr]
  have hProw2 : ∀ (r : Fin (d + 4)) (m : Fin (d + 2)), r.1 = 2 →
      P r m = (if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then -(1 / sq2) else 0) := by
    intro r m hr
    simp only [P]
    rw [if_neg (by omega : ¬ (r.1 = 0)), if_neg (by omega : ¬ (r.1 = 1)), if_pos hr]
  have hProw1 : ∀ (r : Fin (d + 4)) (m : Fin (d + 2)), r.1 = 1 →
      P r m = -((if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then 1 / sq2 else 0)) := by
    intro r m hr
    simp only [P]
    rw [if_neg (by omega : ¬ (r.1 = 0)), if_pos hr]
  have hProw3 : ∀ (r : Fin (d + 4)) (m : Fin (d + 2)), r.1 = 3 →
      P r m = -((if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then -(1 / sq2) else 0)) := by
    intro r m hr
    simp only [P]
    rw [if_neg (by omega : ¬ (r.1 = 0)), if_neg (by omega : ¬ (r.1 = 1)),
      if_neg (by omega : ¬ (r.1 = 2)), if_pos hr]
  have hrow0 : ∀ m : Fin (d + 2), P i0 m
      = (if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then 1 / sq2 else 0) :=
    fun m => hProw0 i0 m hi0
  have hrow2 : ∀ m : Fin (d + 2), P i2 m
      = (if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then -(1 / sq2) else 0) :=
    fun m => hProw2 i2 m hi2
  have hrow1 : ∀ m : Fin (d + 2), P i1 m = - P i0 m := by
    intro m
    rw [hProw1 i1 m hi1, hProw0 i0 m hi0]
  have hrow3 : ∀ m : Fin (d + 2), P i3 m = - P i2 m := by
    intro m
    rw [hProw3 i3 m hi3, hProw2 i2 m hi2]
  have hmv : ∀ (w : Fin (d + 2) → ℝ) (i : Fin (d + 4)),
      (P.mulVec w) i = ∑ m : Fin (d + 2), P i m * w m :=
    fun w i => rfl
  have hpick : ∀ (c : ℕ) (hc : c < d + 2) (g : Fin (d + 2) → ℝ),
      ∑ m : Fin (d + 2), (if m.1 = c then g m else 0) = g ⟨c, hc⟩ := by
    intro c hc g
    have hset : Finset.univ.filter (fun m : Fin (d + 2) => m.1 = c) = {⟨c, hc⟩} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hh; exact Fin.ext hh
      · intro hh; rw [hh]
    calc ∑ m : Fin (d + 2), (if m.1 = c then g m else 0)
        = ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 2) => m.1 = c), g m := by
          rw [Finset.sum_filter]
      _ = ∑ m ∈ ({⟨c, hc⟩} : Finset (Fin (d + 2))), g m := by rw [hset]
      _ = g ⟨c, hc⟩ := by simp
  have hpickI : ∀ (s : Finset (Fin (d + 4))) (b : Fin (d + 4)) (a : ℝ),
      ∑ i ∈ s, (if b = i then a else 0) = if b ∈ s then a else 0 := by
    intro s b a
    rw [← Finset.sum_filter]
    rw [Finset.filter_eq]
    split_ifs with hb
    · simp
    · simp
  have hb0 : (⟨0, by omega⟩ : Fin (d + 2)) = j0 := Fin.ext (by rw [hj0])
  have hb1 : (⟨1, by omega⟩ : Fin (d + 2)) = j1 := Fin.ext (by rw [hj1])
  have hPy0 : ∀ y : Fin (d + 2) → ℝ,
      (P.mulVec y) i0 = (1 / sq2) * y j0 + (1 / sq2) * y j1 := by
    intro y
    rw [hmv]
    calc ∑ m : Fin (d + 2), P i0 m * y m
        = ∑ m : Fin (d + 2),
            ((if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then 1 / sq2 else 0)) * y m := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hrow0 m]
      _ = ∑ m : Fin (d + 2), (if m.1 = 0 then (1 / sq2) * y m else 0)
            + ∑ m : Fin (d + 2), (if m.1 = 1 then (1 / sq2) * y m else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          split_ifs <;> ring
      _ = (1 / sq2) * y j0 + (1 / sq2) * y j1 := by
          rw [hpick 0 (by omega) (fun m => (1 / sq2) * y m),
            hpick 1 (by omega) (fun m => (1 / sq2) * y m), hb0, hb1]
  have hPy2 : ∀ y : Fin (d + 2) → ℝ,
      (P.mulVec y) i2 = (1 / sq2) * y j0 + -(1 / sq2) * y j1 := by
    intro y
    rw [hmv]
    calc ∑ m : Fin (d + 2), P i2 m * y m
        = ∑ m : Fin (d + 2),
            ((if m.1 = 0 then 1 / sq2 else 0) + (if m.1 = 1 then -(1 / sq2) else 0)) * y m := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hrow2 m]
      _ = ∑ m : Fin (d + 2), (if m.1 = 0 then (1 / sq2) * y m else 0)
            + ∑ m : Fin (d + 2), (if m.1 = 1 then (-(1 / sq2)) * y m else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          split_ifs <;> ring
      _ = (1 / sq2) * y j0 + (-(1 / sq2)) * y j1 := by
          rw [hpick 0 (by omega) (fun m => (1 / sq2) * y m),
            hpick 1 (by omega) (fun m => (-(1 / sq2)) * y m), hb0, hb1]
  have hPyT : ∀ (y : Fin (d + 2) → ℝ) (i : Fin (d + 4)), 4 ≤ i.1 →
      (P.mulVec y) i = y ⟨i.1 - 2, by omega⟩ := by
    intro y i hi
    rw [hmv]
    have hrow : ∀ m : Fin (d + 2), P i m = if m.1 = i.1 - 2 then (1 : ℝ) else 0 := by
      intro m
      simp only [P]
      rw [if_neg (by omega : ¬ (i.1 = 0)), if_neg (by omega : ¬ (i.1 = 1)),
        if_neg (by omega : ¬ (i.1 = 2)), if_neg (by omega : ¬ (i.1 = 3))]
    calc ∑ m : Fin (d + 2), P i m * y m
        = ∑ m : Fin (d + 2), (if m.1 = i.1 - 2 then (1 : ℝ) else 0) * y m := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hrow m]
      _ = ∑ m : Fin (d + 2), (if m.1 = i.1 - 2 then y m else 0) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          split_ifs <;> ring
      _ = y ⟨i.1 - 2, by omega⟩ := by
          rw [hpick (i.1 - 2) (by omega) (fun m => y m)]
  have hmvneg1 : ∀ w : Fin (d + 2) → ℝ,
      (P.mulVec w) i1 = -(P.mulVec w) i0 := by
    intro w
    rw [hmv, hmv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [hrow1 m]; ring)
  have hmvneg3 : ∀ w : Fin (d + 2) → ℝ,
      (P.mulVec w) i3 = -(P.mulVec w) i2 := by
    intro w
    rw [hmv, hmv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [hrow3 m]; ring)
  have hPA1 : (P * A) i1 = -(P * A) i0 := by
    funext j
    simp only [Matrix.mul_apply, Pi.neg_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [hrow1 m]; ring)
  have hPA3 : (P * A) i3 = -(P * A) i2 := by
    funext j
    simp only [Matrix.mul_apply, Pi.neg_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [hrow3 m]; ring)
  have hw01 : (((P * A) i0, (P.mulVec dM) i0) : (Fin (2 * d + 2) → ℝ) × ℝ)
      = -((P * A) i1, (P.mulVec dM) i1) := by
    have e1 : -((P * A) i1) = (P * A) i0 := by rw [hPA1]; simp
    have e2 : -((P.mulVec dM) i1) = (P.mulVec dM) i0 := by rw [hmvneg1]; simp
    show ((P * A) i0, (P.mulVec dM) i0) = (-((P * A) i1), -((P.mulVec dM) i1))
    rw [e1, e2]
  have hw23 : (((P * A) i2, (P.mulVec dM) i2) : (Fin (2 * d + 2) → ℝ) × ℝ)
      = -((P * A) i3, (P.mulVec dM) i3) := by
    have e1 : -((P * A) i3) = (P * A) i2 := by rw [hPA3]; simp
    have e2 : -((P.mulVec dM) i3) = (P.mulVec dM) i2 := by rw [hmvneg3]; simp
    show ((P * A) i2, (P.mulVec dM) i2) = (-((P * A) i3), -((P.mulVec dM) i3))
    rw [e1, e2]
  have h01ne : i0 ≠ i1 := by
    intro hh
    have hv := congrArg Fin.val hh
    rw [hi0, hi1] at hv
    exact absurd hv (by norm_num)
  have h23ne : i2 ≠ i3 := by
    intro hh
    have hv := congrArg Fin.val hh
    rw [hi2, hi3] at hv
    exact absurd hv (by norm_num)
  have hne01 : ¬ (i0 ∈ I ∧ i1 ∈ I) := by
    rintro ⟨h0, h1⟩
    exact hI i0 h0 i1 h1 h01ne hw01
  have hne23 : ¬ (i2 ∈ I ∧ i3 ∈ I) := by
    rintro ⟨h2, h3⟩
    exact hI i2 h2 i3 h3 h23ne hw23
  have hs1 : ∀ y : Fin (d + 2) → ℝ, ((P.mulVec y) i1) ^ 2 = ((P.mulVec y) i0) ^ 2 := by
    intro y
    rw [hmvneg1 y]
    ring
  have hs3 : ∀ y : Fin (d + 2) → ℝ, ((P.mulVec y) i3) ^ 2 = ((P.mulVec y) i2) ^ 2 := by
    intro y
    rw [hmvneg3 y]
    ring
  have hpair : ∀ y : Fin (d + 2) → ℝ,
      ((P.mulVec y) i0) ^ 2 + ((P.mulVec y) i2) ^ 2 = (y j0) ^ 2 + (y j1) ^ 2 := by
    intro y
    have hk : (1 / sq2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow]
      have h2 : sq2 ^ 2 = 2 := by
        show (Real.sqrt 2) ^ 2 = 2
        exact Real.sq_sqrt (by norm_num)
      rw [h2]
    rw [hPy0 y, hPy2 y]
    nlinarith [hk]
  have hcombined : ∀ y : Fin (d + 2) → ℝ,
      ∑ i ∈ I, ((P.mulVec y) i) ^ 2
        ≤ ((P.mulVec y) i0) ^ 2 + ((P.mulVec y) i2) ^ 2
          + ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2 := by
    intro y
    have hper : ∀ i ∈ I, ((P.mulVec y) i) ^ 2
        = (if i0 = i then ((P.mulVec y) i0) ^ 2 else 0)
          + (if i1 = i then ((P.mulVec y) i0) ^ 2 else 0)
          + (if i2 = i then ((P.mulVec y) i2) ^ 2 else 0)
          + (if i3 = i then ((P.mulVec y) i2) ^ 2 else 0)
          + (if 4 ≤ i.1 then ((P.mulVec y) i) ^ 2 else 0) := by
      intro i _
      by_cases h4 : 4 ≤ i.1
      · have e0 : ¬ (i0 = i) := by
          intro hh
          have hv := congrArg Fin.val hh
          rw [hi0] at hv
          omega
        have e1 : ¬ (i1 = i) := by
          intro hh
          have hv := congrArg Fin.val hh
          rw [hi1] at hv
          omega
        have e2 : ¬ (i2 = i) := by
          intro hh
          have hv := congrArg Fin.val hh
          rw [hi2] at hv
          omega
        have e3 : ¬ (i3 = i) := by
          intro hh
          have hv := congrArg Fin.val hh
          rw [hi3] at hv
          omega
        rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_pos h4]
        ring
      · have hle : i.1 ≤ 3 := by omega
        have hc : i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := by
          have h0 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
          rcases h0 with h | h | h | h
          · exact Or.inl (Fin.ext (by rw [h]; exact hi0.symm))
          · exact Or.inr (Or.inl (Fin.ext (by rw [h]; exact hi1.symm)))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; exact hi2.symm))))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (by rw [h]; exact hi3.symm))))
        rcases hc with hA | hB | hC | hD
        · rw [hA]; simp [Fin.ext_iff, hi0, hi1, hi2, hi3]
        · rw [hB, hs1 y]; simp [Fin.ext_iff, hi0, hi1, hi2, hi3]
        · rw [hC]; simp [Fin.ext_iff, hi0, hi1, hi2, hi3]
        · rw [hD, hs3 y]; simp [Fin.ext_iff, hi0, hi1, hi2, hi3]
    have hA0 : (if i0 ∈ I then ((P.mulVec y) i0) ^ 2 else 0)
        + (if i1 ∈ I then ((P.mulVec y) i0) ^ 2 else 0)
        ≤ ((P.mulVec y) i0) ^ 2 := by
      split_ifs with h0 h1
      · exact absurd ⟨h0, h1⟩ hne01
      · linarith
      · linarith
      · linarith [sq_nonneg ((P.mulVec y) i0)]
    have hA2 : (if i2 ∈ I then ((P.mulVec y) i2) ^ 2 else 0)
        + (if i3 ∈ I then ((P.mulVec y) i2) ^ 2 else 0)
        ≤ ((P.mulVec y) i2) ^ 2 := by
      split_ifs with h2 h3
      · exact absurd ⟨h2, h3⟩ hne23
      · linarith
      · linarith
      · linarith [sq_nonneg ((P.mulVec y) i2)]
    calc ∑ i ∈ I, ((P.mulVec y) i) ^ 2
        = ((if i0 ∈ I then ((P.mulVec y) i0) ^ 2 else 0)
            + (if i1 ∈ I then ((P.mulVec y) i0) ^ 2 else 0)
            + (if i2 ∈ I then ((P.mulVec y) i2) ^ 2 else 0)
            + (if i3 ∈ I then ((P.mulVec y) i2) ^ 2 else 0))
          + ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2 := by
          rw [Finset.sum_congr rfl hper]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
          rw [hpickI I i0 (((P.mulVec y) i0) ^ 2), hpickI I i1 (((P.mulVec y) i0) ^ 2),
            hpickI I i2 (((P.mulVec y) i2) ^ 2), hpickI I i3 (((P.mulVec y) i2) ^ 2)]
          rw [← Finset.sum_filter]
      _ ≤ ((P.mulVec y) i0) ^ 2 + ((P.mulVec y) i2) ^ 2
          + ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2 := by
          linarith [hA0, hA2]
  have hstep2 : ∀ y : Fin (d + 2) → ℝ,
      ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2
        ≤ ∑ m : Fin (d + 2), (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by
    intro y
    have hS : ∀ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2
        = ∑ m : Fin (d + 2), (if m.1 = i.1 - 2 then (y m) ^ 2 else 0) := by
      intro i hi
      rw [hPyT y i (Finset.mem_filter.mp hi).2]
      exact (hpick (i.1 - 2) (by omega) (fun m => (y m) ^ 2)).symm
    have hpt : ∀ m : Fin (d + 2),
        ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
          (if m.1 = i.1 - 2 then (y m) ^ 2 else 0)
          ≤ (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by
      intro m
      by_cases hm : 2 ≤ m.1
      · have hle : ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
            (if m.1 = i.1 - 2 then (y m) ^ 2 else 0)
            ≤ ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
              (if (⟨m.1 + 2, by omega⟩ : Fin (d + 4)) = i then (y m) ^ 2 else 0) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi4 : 4 ≤ i.1 := (Finset.mem_filter.mp hi).2
          by_cases hii : i = (⟨m.1 + 2, by omega⟩ : Fin (d + 4))
          · have hv : m.1 = i.1 - 2 := by rw [hii]; simp
            rw [if_pos hv, if_pos hii.symm]
          · have hv : ¬ (m.1 = i.1 - 2) := by
              intro hcon
              have hi : i.1 = m.1 + 2 := by omega
              exact hii (Fin.ext hi)
            rw [if_neg hv, if_neg (fun hh => hii hh.symm)]
        calc ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
              (if m.1 = i.1 - 2 then (y m) ^ 2 else 0)
            ≤ ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
                (if (⟨m.1 + 2, by omega⟩ : Fin (d + 4)) = i then (y m) ^ 2 else 0) := hle
          _ = (if (⟨m.1 + 2, by omega⟩ : Fin (d + 4)) ∈
                I.filter (fun i : Fin (d + 4) => 4 ≤ i.1) then (y m) ^ 2 else 0) :=
              hpickI _ _ _
          _ ≤ (y m) ^ 2 := by
              split_ifs
              · exact le_rfl
              · exact sq_nonneg (y m)
          _ = (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by rw [if_pos hm]
      · have hz : ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
            (if m.1 = i.1 - 2 then (y m) ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hi4 : 4 ≤ i.1 := (Finset.mem_filter.mp hi).2
          rw [if_neg (by omega : ¬ (m.1 = i.1 - 2))]
        rw [hz, if_neg hm]
    calc ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1), ((P.mulVec y) i) ^ 2
        = ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
            ∑ m : Fin (d + 2), (if m.1 = i.1 - 2 then (y m) ^ 2 else 0) :=
          Finset.sum_congr rfl hS
      _ = ∑ m : Fin (d + 2), ∑ i ∈ I.filter (fun i : Fin (d + 4) => 4 ≤ i.1),
            (if m.1 = i.1 - 2 then (y m) ^ 2 else 0) := Finset.sum_comm
      _ ≤ ∑ m : Fin (d + 2), (if 2 ≤ m.1 then (y m) ^ 2 else 0) :=
          Finset.sum_le_sum (fun m _ => hpt m)
  have hmain : ∀ y : Fin (d + 2) → ℝ,
      ∑ i ∈ I, ((P.mulVec y) i) ^ 2 ≤ ∑ m : Fin (d + 2), (y m) ^ 2 := by
    intro y
    have hpt1 : ∀ m : Fin (d + 2), (y m) ^ 2
        = (if m.1 ≤ 1 then (y m) ^ 2 else 0) + (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by
      intro m
      by_cases hc1 : m.1 ≤ 1
      · have hc2 : ¬ 2 ≤ m.1 := by omega
        rw [if_pos hc1, if_neg hc2]
        ring
      · have hc2 : 2 ≤ m.1 := by omega
        rw [if_neg hc1, if_pos hc2]
        ring
    have hsplit1 : ∑ m : Fin (d + 2), (if m.1 ≤ 1 then (y m) ^ 2 else 0)
        = (y j0) ^ 2 + (y j1) ^ 2 := by
      have hpt2 : ∀ m : Fin (d + 2), (if m.1 ≤ 1 then (y m) ^ 2 else 0)
          = (if m.1 = 0 then (y m) ^ 2 else 0) + (if m.1 = 1 then (y m) ^ 2 else 0) := by
        intro m
        by_cases hc1 : m.1 ≤ 1
        · rcases (by omega : m.1 = 0 ∨ m.1 = 1) with h0 | h1
          · rw [if_pos hc1, if_pos h0, if_neg (by omega : ¬ (m.1 = 1))]
            ring
          · rw [if_pos hc1, if_neg (by omega : ¬ (m.1 = 0)), if_pos h1]
            ring
        · rw [if_neg hc1, if_neg (by omega : ¬ (m.1 = 0)),
            if_neg (by omega : ¬ (m.1 = 1))]
          ring
      calc ∑ m : Fin (d + 2), (if m.1 ≤ 1 then (y m) ^ 2 else 0)
          = ∑ m : Fin (d + 2),
              ((if m.1 = 0 then (y m) ^ 2 else 0) + (if m.1 = 1 then (y m) ^ 2 else 0)) :=
            Finset.sum_congr rfl (fun m _ => hpt2 m)
        _ = ∑ m : Fin (d + 2), (if m.1 = 0 then (y m) ^ 2 else 0)
              + ∑ m : Fin (d + 2), (if m.1 = 1 then (y m) ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ = (y ⟨0, by omega⟩) ^ 2 + (y ⟨1, by omega⟩) ^ 2 := by
            rw [hpick 0 (by omega) (fun m => (y m) ^ 2),
              hpick 1 (by omega) (fun m => (y m) ^ 2)]
        _ = (y j0) ^ 2 + (y j1) ^ 2 := by rw [← hb0, ← hb1]
    have hsplit : ∑ m : Fin (d + 2), (y m) ^ 2
        = (y j0) ^ 2 + (y j1) ^ 2
          + ∑ m : Fin (d + 2), (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by
      calc ∑ m : Fin (d + 2), (y m) ^ 2
          = ∑ m : Fin (d + 2),
              ((if m.1 ≤ 1 then (y m) ^ 2 else 0) + (if 2 ≤ m.1 then (y m) ^ 2 else 0)) :=
            Finset.sum_congr rfl (fun m _ => hpt1 m)
        _ = ∑ m : Fin (d + 2), (if m.1 ≤ 1 then (y m) ^ 2 else 0)
              + ∑ m : Fin (d + 2), (if 2 ≤ m.1 then (y m) ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ = (y j0) ^ 2 + (y j1) ^ 2
              + ∑ m : Fin (d + 2), (if 2 ≤ m.1 then (y m) ^ 2 else 0) := by rw [hsplit1]
    linarith [hcombined y, hstep2 y, hpair y, hsplit]
  have hconv : ∀ f : Fin (d + 4) → ℝ,
      ∑ i : {i : Fin (d + 4) // i ∈ I}, f i.1 = ∑ i ∈ I, f i := by
    intro f
    exact Finset.sum_attach I f
  have hbound : ∀ x : EuclideanSpace ℝ (Fin (d + 2)),
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (P.submatrix (fun i : {i : Fin (d + 4) // i ∈ I} => i.1) id))) x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    show ‖(Matrix.toEuclideanLin
      (P.submatrix (fun i : {i : Fin (d + 4) // i ∈ I} => i.1) id)) x‖ ≤ ‖x‖
    rw [Matrix.toEuclideanLin_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hinner : ∑ i : {i : Fin (d + 4) // i ∈ I}, ((P.mulVec x.ofLp) i.1) ^ 2
        ≤ ∑ m : Fin (d + 2), (x.ofLp m) ^ 2 := by
      rw [hconv (fun i => ((P.mulVec x.ofLp) i) ^ 2)]
      exact hmain x.ofLp
    exact Real.sqrt_le_sqrt hinner
  show ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (P.submatrix (fun i : {i : Fin (d + 4) // i ∈ I} => i.1) id)))‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one hbound
  /- @proof-region region.target-node.session.7d3e82d935622440 end -/

end

end Statlib.Imported

