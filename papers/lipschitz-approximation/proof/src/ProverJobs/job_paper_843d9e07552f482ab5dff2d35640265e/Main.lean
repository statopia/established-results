import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ExternalNodes.Node_6e73c42e3a7044b495bc
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ExternalNodes.Node_8490fc8b35274c1392a6
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e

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

theorem paper_843d9e07552f482ab5dff2d35640265e
    (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (h : ℝ) (hh : 0 < h)
    (M : Idx d → ℝ) (hM : ∀ k, 0 ≤ M k)
    (α β : Idx d → ℝ) (hαβ : ∀ k, α k < β k)
    (hmask : ∀ k : Idx d, linftyNorm01 (qPlus c t h) ≤ M k * (β k - α k)) :
    ∃ Φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ),
      Φ ∈ FSSNN 2 (2 * d + 2) (d + 1) (d + 1) (Real.sqrt (1 + (MStar c M) ^ 2)) ∧
      (∀ v : Fin (d + 1) → ℝ, 0 ≤ coordH v →
        (∀ i : Fin (d + 1), i.1 ≠ 0 → v i ∈ Set.Icc (0 : ℝ) 1) →
        Φ v = mmaskFun c t h (Nat.le_of_lt (Nat.lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hd)) M β v) ∧
      (∀ v : Fin (d + 1) → ℝ, 0 ≤ coordH v →
        (∀ i : Fin (d + 1), i.1 ≠ 0 → v i ∈ Set.Icc (0 : ℝ) 1) →
        (∃ k : Idx d, coordZ k v ≤ α k) →
        coordH (Φ v) = coordH v) ∧
      (∀ v : Fin (d + 1) → ℝ, 0 ≤ coordH v →
        (∀ i : Fin (d + 1), i.1 ≠ 0 → v i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ k : Idx d, β k ≤ coordZ k v) →
        coordH (Φ v) =
          max (coordH v)
            (qfun c t h (coordX (Nat.le_of_lt (Nat.lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hd)) v)))
:= by
  /- @proof-region region.root.5b1e14cb6192 begin -/
  classical
  have hd1 : 1 ≤ d := Nat.le_of_lt (Nat.lt_of_lt_of_le (by norm_num) hd)
  let Ms : ℝ := MStar c M
  let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
    if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
    else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
    else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
    else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
    else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
    else (if j.1 = i.1 - (d + 1) then -Ms else 0)
  let bV : Fin (2 * d + 2) → ℝ := fun i =>
    if i.1 = d + 1 then -Ms * t
    else if i.1 = d + 2 then Ms * t
    else if hlate : d + 2 < i.1 then
      (by
        have hlt : i.1 - (d + 1) < d + 1 := by omega
        have hge : 2 ≤ i.1 - (d + 1) := by omega
        exact Ms * β ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
    else 0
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
    else if r.1 = 1 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
    else if r.1 = 2 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else if r.1 = 3 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
  let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
    if i.1 = 0 then
      ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
        + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
    else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
  let Φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i =>
    ∑ j : Fin (d + 4), W2 i j *
      relu ((∑ k : Fin (2 * d + 2), (P * A) j k *
        relu ((∑ l : Fin (d + 1), V k l * x l) + bV k)) + (P.mulVec dM) j)
  have hval : ∀ v : Fin (d + 1) → ℝ, 0 ≤ coordH v →
      (∀ i : Fin (d + 1), i.1 ≠ 0 → v i ∈ Set.Icc (0 : ℝ) 1) →
      Φ v = mmaskFun c t h hd1 M β v := by
    intro v hv hcoord
    set H : ℝ := v ⟨0, Nat.succ_pos d⟩ with hHdef
    set X : ℝ := v ⟨1, Nat.lt_succ_of_le hd1⟩ with hXdef
    have hHnn : (0 : ℝ) ≤ H := hHdef ▸ hv
    have hXprop : X ∈ Set.Icc (0 : ℝ) 1 :=
      hXdef ▸ hcoord ⟨1, Nat.lt_succ_of_le hd1⟩ (by simp)
    have hZprop : ∀ k : Idx d, v k.1 ∈ Set.Icc (0 : ℝ) 1 := fun k =>
      hcoord k.1 (by have h2 := k.2; omega)
    have hsingle : ∀ (k : Fin (2 * d + 2)) (a : ℕ) (ha : a < d + 1) (c0 : ℝ),
        (∀ l : Fin (d + 1), V k l = if l.1 = a then c0 else 0) →
        (∑ l : Fin (d + 1), V k l * v l) = c0 * v ⟨a, ha⟩ := by
      intro k a ha c0 hVl
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (d + 1))))
        (f := fun l : Fin (d + 1) => V k l * v l) (⟨a, ha⟩ : Fin (d + 1))
        (by
          intro b _ hb
          have hb' : b.1 ≠ a := fun hh => hb (Fin.ext hh)
          show V k b * v b = 0
          rw [hVl b, if_neg hb', zero_mul])
        (by intro hmem; exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin (d + 1))) hmem)
      rw [hs]
      show V k ⟨a, ha⟩ * v ⟨a, ha⟩ = c0 * v ⟨a, ha⟩
      rw [hVl ⟨a, ha⟩, if_pos rfl]
    set hst : Fin (2 * d + 2) → ℝ :=
      fun k => relu ((∑ l : Fin (d + 1), V k l * v l) + bV k) with hstdef
    set S : ℝ := qfun c t h X - ∑ k : Idx d, M k * relu (β k - v k.1) with hSdef
    have hMs : (0 : ℝ) ≤ Ms := show (0 : ℝ) ≤ MStar c M from Real.sqrt_nonneg _
    have hrelu_mul : ∀ s : ℝ, relu (Ms * s) = Ms * relu s := by
      intro s
      rcases le_total 0 s with hs | hs
      · have h1 : (0 : ℝ) ≤ Ms * s := mul_nonneg hMs hs
        rw [show relu (Ms * s) = Ms * s from by unfold relu; exact max_eq_left h1,
          show relu s = s from by unfold relu; exact max_eq_left hs]
      · have h1 : Ms * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMs hs
        rw [show relu (Ms * s) = 0 from by unfold relu; exact max_eq_right h1,
          show relu s = 0 from by unfold relu; exact max_eq_right hs, mul_zero]
    have hbV0 : bV ⟨0, Nat.succ_pos (2 * d + 1)⟩ = 0 := by
      have h0 : (⟨0, Nat.succ_pos (2 * d + 1)⟩ : Fin (2 * d + 2)).1 = 0 := rfl
      simp only [bV, h0]
      rw [if_neg (by omega : ¬ ((0:ℕ) = d + 1)), if_neg (by omega : ¬ ((0:ℕ) = d + 2)),
        dif_neg (by omega : ¬ (d + 2 < 0))]
    have hVl0 : ∀ l : Fin (d + 1),
        V ⟨0, Nat.succ_pos (2 * d + 1)⟩ l = if l.1 = 0 then (1:ℝ) else 0 := by
      intro l
      simp only [V]
      simp
    have hst_0 : hst ⟨0, Nat.succ_pos (2 * d + 1)⟩ = H := by
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨0, Nat.succ_pos (2 * d + 1)⟩ l * v l)
        + bV ⟨0, Nat.succ_pos (2 * d + 1)⟩) = H
      rw [hsingle ⟨0, Nat.succ_pos (2 * d + 1)⟩ 0 (Nat.succ_pos d) 1 hVl0,
        hbV0, add_zero, one_mul]
      unfold relu
      rw [← hHdef]
      exact max_eq_left hHnn
    have hst_1 : hst ⟨1, by omega⟩ = X := by
      have hbV : bV ⟨1, by omega⟩ = 0 := by
        have h0 : (⟨1, by omega⟩ : Fin (2 * d + 2)).1 = 1 := rfl
        simp only [bV, h0]
        rw [if_neg (by omega : ¬ ((1:ℕ) = d + 1)), if_neg (by omega : ¬ ((1:ℕ) = d + 2)),
          dif_neg (by omega : ¬ (d + 2 < 1))]
      have hVl : ∀ l : Fin (d + 1), V ⟨1, by omega⟩ l = if l.1 = 1 then (1:ℝ) else 0 := by
        intro l
        simp only [V]
        simp
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨1, by omega⟩ l * v l) + bV ⟨1, by omega⟩) = X
      rw [hsingle ⟨1, by omega⟩ 1 (Nat.lt_succ_of_le hd1) 1 hVl, hbV, add_zero, one_mul]
      unfold relu
      rw [← hXdef]
      exact max_eq_left hXprop.1
    have hst_z : ∀ (k : Idx d) (hk : k.1.1 < 2 * d + 2),
        hst ⟨k.1.1, hk⟩ = v k.1 := by
      intro k hk
      have hklt : k.1.1 < d + 1 := k.1.isLt
      have hkge : 2 ≤ k.1.1 := k.2
      have hbV : bV ⟨k.1.1, hk⟩ = 0 := by
        have h0 : (⟨k.1.1, hk⟩ : Fin (2 * d + 2)).1 = k.1.1 := rfl
        simp only [bV, h0]
        rw [if_neg (by omega : ¬ (k.1.1 = d + 1)), if_neg (by omega : ¬ (k.1.1 = d + 2)),
          dif_neg (by omega : ¬ (d + 2 < k.1.1))]
      have hVl : ∀ l : Fin (d + 1), V ⟨k.1.1, hk⟩ l = if l.1 = k.1.1 then (1:ℝ) else 0 := by
        intro l
        have h0 : (⟨k.1.1, hk⟩ : Fin (2 * d + 2)).1 = k.1.1 := rfl
        simp only [V, h0]
        rw [if_neg (by omega : ¬ (k.1.1 = 0)), if_neg (by omega : ¬ (k.1.1 = 1)),
          if_pos (by omega : k.1.1 ≤ d)]
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨k.1.1, hk⟩ l * v l) + bV ⟨k.1.1, hk⟩) = v k.1
      rw [hsingle ⟨k.1.1, hk⟩ k.1.1 k.1.2 1 hVl, hbV, add_zero, one_mul]
      unfold relu
      exact max_eq_left (hZprop k).1
    have hst_p : hst ⟨d + 1, by omega⟩ = Ms * relu (X - t) := by
      have hbV : bV ⟨d + 1, by omega⟩ = -Ms * t := by
        have h0 : (⟨d + 1, by omega⟩ : Fin (2 * d + 2)).1 = d + 1 := rfl
        simp only [bV, h0]
        rw [if_pos trivial]
      have hVl : ∀ l : Fin (d + 1),
          V ⟨d + 1, by omega⟩ l = if l.1 = 1 then Ms else 0 := by
        intro l
        have h0 : (⟨d + 1, by omega⟩ : Fin (2 * d + 2)).1 = d + 1 := rfl
        simp only [V, h0]
        rw [if_neg (by omega : ¬ (d + 1 = 0)), if_neg (by omega : ¬ (d + 1 = 1)),
          if_neg (by omega : ¬ (d + 1 ≤ d)), if_pos trivial]
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨d + 1, by omega⟩ l * v l)
        + bV ⟨d + 1, by omega⟩) = Ms * relu (X - t)
      rw [hsingle ⟨d + 1, by omega⟩ 1 (Nat.lt_succ_of_le hd1) Ms hVl, hbV]
      show relu (Ms * X + -Ms * t) = Ms * relu (X - t)
      rw [show Ms * X + -Ms * t = Ms * (X - t) by ring]
      exact hrelu_mul (X - t)
    have hst_m : hst ⟨d + 2, by omega⟩ = Ms * relu (t - X) := by
      have hbV : bV ⟨d + 2, by omega⟩ = Ms * t := by
        have h0 : (⟨d + 2, by omega⟩ : Fin (2 * d + 2)).1 = d + 2 := rfl
        simp only [bV, h0]
        rw [if_neg (by omega : ¬ (d + 2 = d + 1)), if_pos trivial]
      have hVl : ∀ l : Fin (d + 1),
          V ⟨d + 2, by omega⟩ l = if l.1 = 1 then -Ms else 0 := by
        intro l
        have h0 : (⟨d + 2, by omega⟩ : Fin (2 * d + 2)).1 = d + 2 := rfl
        simp only [V, h0]
        rw [if_neg (by omega : ¬ (d + 2 = 0)), if_neg (by omega : ¬ (d + 2 = 1)),
          if_neg (by omega : ¬ (d + 2 ≤ d)), if_neg (by omega : ¬ (d + 2 = d + 1)),
          if_pos trivial]
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨d + 2, by omega⟩ l * v l)
        + bV ⟨d + 2, by omega⟩) = Ms * relu (t - X)
      rw [hsingle ⟨d + 2, by omega⟩ 1 (Nat.lt_succ_of_le hd1) (-Ms) hVl, hbV]
      show relu (-Ms * X + Ms * t) = Ms * relu (t - X)
      rw [show -Ms * X + Ms * t = Ms * (t - X) by ring]
      exact hrelu_mul (t - X)
    have hst_q : ∀ (k : Idx d) (hk : d + 1 + k.1.1 < 2 * d + 2),
        hst ⟨d + 1 + k.1.1, hk⟩ = Ms * relu (β k - v k.1) := by
      intro k hk
      have hklt : k.1.1 < d + 1 := k.1.isLt
      have hkge : 2 ≤ k.1.1 := k.2
      have hsub : d + 1 + k.1.1 - (d + 1) = k.1.1 := by omega
      have hbV : bV ⟨d + 1 + k.1.1, hk⟩ = Ms * β k := by
        have h0 : (⟨d + 1 + k.1.1, hk⟩ : Fin (2 * d + 2)).1 = d + 1 + k.1.1 := rfl
        simp only [bV, h0]
        rw [if_neg (by omega : ¬ (d + 1 + k.1.1 = d + 1)),
          if_neg (by omega : ¬ (d + 1 + k.1.1 = d + 2)),
          dif_pos (by omega : d + 2 < d + 1 + k.1.1)]
        have hidx : ∀ (h1 : d + 1 + k.1.1 - (d + 1) < d + 1)
            (h2 : 2 ≤ d + 1 + k.1.1 - (d + 1)),
            Ms * β (⟨⟨d + 1 + k.1.1 - (d + 1), h1⟩, h2⟩ : Idx d) = Ms * β k := by
          intro h1 h2
          have he : (⟨⟨d + 1 + k.1.1 - (d + 1), h1⟩, h2⟩ : Idx d) = k := by
            apply Subtype.ext
            apply Fin.ext
            show d + 1 + k.1.1 - (d + 1) = k.1.1
            exact hsub
          rw [he]
        exact hidx _ _
      have hVl : ∀ l : Fin (d + 1),
          V ⟨d + 1 + k.1.1, hk⟩ l = if l.1 = k.1.1 then -Ms else 0 := by
        intro l
        have h0 : (⟨d + 1 + k.1.1, hk⟩ : Fin (2 * d + 2)).1 = d + 1 + k.1.1 := rfl
        simp only [V, h0]
        rw [if_neg (by omega : ¬ (d + 1 + k.1.1 = 0)),
          if_neg (by omega : ¬ (d + 1 + k.1.1 = 1)),
          if_neg (by omega : ¬ (d + 1 + k.1.1 ≤ d)),
          if_neg (by omega : ¬ (d + 1 + k.1.1 = d + 1)),
          if_neg (by omega : ¬ (d + 1 + k.1.1 = d + 2))]
        rw [hsub]
      rw [hstdef]
      show relu ((∑ l : Fin (d + 1), V ⟨d + 1 + k.1.1, hk⟩ l * v l)
        + bV ⟨d + 1 + k.1.1, hk⟩) = Ms * relu (β k - v k.1)
      rw [hsingle ⟨d + 1 + k.1.1, hk⟩ k.1.1 k.1.2 (-Ms) hVl, hbV]
      show relu (-Ms * v k.1 + Ms * β k) = Ms * relu (β k - v k.1)
      rw [show -Ms * v k.1 + Ms * β k = Ms * (β k - v k.1) by ring]
      exact hrelu_mul (β k - v k.1)
    have hsingleA : ∀ (r : Fin (d + 2)) (a : ℕ) (ha : a < 2 * d + 2) (c0 : ℝ),
        (∀ j : Fin (2 * d + 2), A r j = if j.1 = a then c0 else 0) →
        (∑ j : Fin (2 * d + 2), A r j * hst j) = c0 * hst ⟨a, ha⟩ := by
      intro r a ha c0 hAl
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (2 * d + 2))))
        (f := fun j : Fin (2 * d + 2) => A r j * hst j) (⟨a, ha⟩ : Fin (2 * d + 2))
        (by
          intro b _ hb
          have hb' : b.1 ≠ a := fun hh => hb (Fin.ext hh)
          show A r b * hst b = 0
          rw [hAl b, if_neg hb', zero_mul])
        (by intro hmem; exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin (2 * d + 2))) hmem)
      rw [hs]
      show A r ⟨a, ha⟩ * hst ⟨a, ha⟩ = c0 * hst ⟨a, ha⟩
      rw [hAl ⟨a, ha⟩, if_pos rfl]
    have hdM0 : dM ⟨0, by omega⟩ = 0 := by
      have h0 : (⟨0, by omega⟩ : Fin (d + 2)).1 = 0 := rfl
      simp only [dM, h0]
      rw [if_neg (by omega : ¬ ((0:ℕ) = 1))]
    have hdM2 : dM ⟨2, by omega⟩ = 0 := by
      have h0 : (⟨2, by omega⟩ : Fin (d + 2)).1 = 2 := rfl
      simp only [dM, h0]
      rw [if_neg (by omega : ¬ ((2:ℕ) = 1))]
    have hdMz : ∀ (k : Idx d) (hk : k.1.1 + 1 < d + 2), dM ⟨k.1.1 + 1, hk⟩ = 0 := by
      intro k hk
      have h0 : (⟨k.1.1 + 1, hk⟩ : Fin (d + 2)).1 = k.1.1 + 1 := rfl
      have hk2 : 2 ≤ k.1.1 := k.2
      simp only [dM, h0]
      rw [if_neg (by omega : ¬ (k.1.1 + 1 = 1))]
    have hA0 : (∑ j : Fin (2 * d + 2), A ⟨0, by omega⟩ j * hst j) + dM ⟨0, by omega⟩ = H := by
      have hAl : ∀ j : Fin (2 * d + 2), A ⟨0, by omega⟩ j = if j.1 = 0 then (1:ℝ) else 0 := by
        intro j
        simp only [A]
        simp
      rw [hsingleA ⟨0, by omega⟩ 0 (by omega) 1 hAl, hdM0, add_zero, one_mul]
      exact hst_0
    have hA2 : (∑ j : Fin (2 * d + 2), A ⟨2, by omega⟩ j * hst j) + dM ⟨2, by omega⟩ = X := by
      have hAl : ∀ j : Fin (2 * d + 2), A ⟨2, by omega⟩ j = if j.1 = 1 then (1:ℝ) else 0 := by
        intro j
        simp only [A]
        simp
      rw [hsingleA ⟨2, by omega⟩ 1 (by omega) 1 hAl, hdM2, add_zero, one_mul]
      exact hst_1
    have hAz : ∀ (k : Idx d) (hk : k.1.1 + 1 < d + 2),
        (∑ j : Fin (2 * d + 2), A ⟨k.1.1 + 1, hk⟩ j * hst j) + dM ⟨k.1.1 + 1, hk⟩ = v k.1 := by
      intro k hk
      have hk2 : 2 ≤ k.1.1 := k.2
      have hklt : k.1.1 < d + 1 := k.1.isLt
      have hsub : k.1.1 + 1 - 1 = k.1.1 := by omega
      have hAl : ∀ j : Fin (2 * d + 2),
          A ⟨k.1.1 + 1, hk⟩ j = if j.1 = k.1.1 then (1:ℝ) else 0 := by
        intro j
        have h0 : (⟨k.1.1 + 1, hk⟩ : Fin (d + 2)).1 = k.1.1 + 1 := rfl
        simp only [A, h0]
        rw [if_neg (by omega : ¬ (k.1.1 + 1 = 0)), if_neg (by omega : ¬ (k.1.1 + 1 = 1)),
          if_neg (by omega : ¬ (k.1.1 + 1 = 2))]
        rw [hsub]
      rw [hsingleA ⟨k.1.1 + 1, hk⟩ k.1.1 (by omega) 1 hAl, hdMz k hk, add_zero, one_mul]
      exact hst_z k (by omega)
    have hdM1 : dM ⟨1, by omega⟩ = c * h / 2 := by
      have h0 : (⟨1, by omega⟩ : Fin (d + 2)).1 = 1 := rfl
      simp only [dM, h0]
      rw [if_pos trivial]
    have hAr1 : ∀ j : Fin (2 * d + 2), A ⟨1, by omega⟩ j =
        (if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0) := by
      intro j
      simp only [A]
      simp
    have hsingleH : ∀ (a : ℕ) (ha : a < 2 * d + 2) (c0 : ℝ),
        (∑ j : Fin (2 * d + 2), (if j.1 = a then c0 else 0) * hst j) = c0 * hst ⟨a, ha⟩ := by
      intro a ha c0
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (2 * d + 2))))
        (f := fun j : Fin (2 * d + 2) => (if j.1 = a then c0 else 0) * hst j)
        (⟨a, ha⟩ : Fin (2 * d + 2))
        (by
          intro b _ hb
          have hb' : b.1 ≠ a := fun hh => hb (Fin.ext hh)
          show (if b.1 = a then c0 else 0) * hst b = 0
          rw [if_neg hb', zero_mul])
        (by intro hmem; exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin (2 * d + 2))) hmem)
      rw [hs]
      show (if (⟨a, ha⟩ : Fin (2 * d + 2)).1 = a then c0 else 0) * hst ⟨a, ha⟩
        = c0 * hst ⟨a, ha⟩
      rw [if_pos rfl]
    have hsq : Ms ^ 2 = c ^ 2 + ∑ k : Idx d, (M k) ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg c) (Finset.sum_nonneg fun k _ => sq_nonneg (M k)))
    have hcoef : Ms = 0 → ∀ k : Idx d, M k = 0 := by
      intro h0 k
      have hsq0 : c ^ 2 + ∑ j : Idx d, (M j) ^ 2 = 0 := by
        rw [← hsq, h0]
        ring
      have hle : (M k) ^ 2 ≤ ∑ j : Idx d, (M j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
      have hk2 : (M k) ^ 2 = 0 := by linarith [sq_nonneg c, sq_nonneg (M k)]
      have hkk : M k * M k = 0 := by rwa [pow_two] at hk2
      exact mul_self_eq_zero.mp hkk
    have hcancelM : ∀ k : Idx d, M k / Ms * Ms = M k := by
      intro k
      by_cases h0 : Ms = 0
      · rw [h0, div_zero, zero_mul, hcoef h0 k]
      · field_simp
    have hcancel : c / Ms * Ms = c := by
      by_cases h0 : Ms = 0
      · have hsq0 : c ^ 2 + ∑ j : Idx d, (M j) ^ 2 = 0 := by
          rw [← hsq, h0]
          ring
        have hs : (0:ℝ) ≤ ∑ j : Idx d, (M j) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg (M j)
        have h1 : c ^ 2 = 0 := by linarith [sq_nonneg c]
        have hcc : c * c = 0 := by rwa [pow_two] at h1
        rw [h0, div_zero, zero_mul, mul_self_eq_zero.mp hcc]
      · field_simp
    have hstp' : ∀ (hk : d + 1 < 2 * d + 2), hst ⟨d + 1, hk⟩ = Ms * relu (X - t) :=
      fun _ => hst_p
    have hstm' : ∀ (hk : d + 2 < 2 * d + 2), hst ⟨d + 2, hk⟩ = Ms * relu (t - X) :=
      fun _ => hst_m
    have hstq' : ∀ (k : Idx d) (hk : d + 1 + k.1.1 < 2 * d + 2),
        hst ⟨d + 1 + k.1.1, hk⟩ = Ms * relu (β k - v k.1) := fun k hk => hst_q k hk
    have hA1 : (∑ j : Fin (2 * d + 2), A ⟨1, by omega⟩ j * hst j) + dM ⟨1, by omega⟩ = S := by
      have hexp : (∑ j : Fin (2 * d + 2), A ⟨1, by omega⟩ j * hst j)
          = (∑ j : Fin (2 * d + 2), (if j.1 = d + 1 then -(c / Ms) else 0) * hst j)
            + (∑ j : Fin (2 * d + 2), (if j.1 = d + 2 then -(c / Ms) else 0) * hst j)
            + (∑ j : Fin (2 * d + 2),
                (∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0)) * hst j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hAr1 j]
        ring
      have hthird : (∑ j : Fin (2 * d + 2),
            (∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0)) * hst j)
          = ∑ k : Idx d, (-(M k / Ms)) * hst ⟨d + 1 + k.1.1, by omega⟩ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => hsingleH (d + 1 + k.1.1) (by omega) (-(M k / Ms))
      rw [hexp, hthird, hdM1]
      have e1 : (∑ j : Fin (2 * d + 2), (if j.1 = d + 1 then -(c / Ms) else 0) * hst j)
          = -(c / Ms) * (Ms * relu (X - t)) := by
        rw [hsingleH (d + 1) (by omega) (-(c / Ms))]
        simp only [hstp']
      have e2 : (∑ j : Fin (2 * d + 2), (if j.1 = d + 2 then -(c / Ms) else 0) * hst j)
          = -(c / Ms) * (Ms * relu (t - X)) := by
        rw [hsingleH (d + 2) (by omega) (-(c / Ms))]
        simp only [hstm']
      have e3 : (∑ k : Idx d, (-(M k / Ms)) * hst ⟨d + 1 + k.1.1, by omega⟩)
          = ∑ k : Idx d, (-(M k / Ms)) * (Ms * relu (β k - v k.1)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        simp only [hstq']
      rw [e1, e2, e3]
      have hc1 : (-(c / Ms)) * (Ms * relu (X - t)) = -(c * relu (X - t)) := by
        calc (-(c / Ms)) * (Ms * relu (X - t))
            = -((c / Ms) * Ms) * relu (X - t) := by ring
          _ = -(c) * relu (X - t) := by rw [hcancel]
          _ = -(c * relu (X - t)) := by ring
      have hc2 : (-(c / Ms)) * (Ms * relu (t - X)) = -(c * relu (t - X)) := by
        calc (-(c / Ms)) * (Ms * relu (t - X))
            = -((c / Ms) * Ms) * relu (t - X) := by ring
          _ = -(c) * relu (t - X) := by rw [hcancel]
          _ = -(c * relu (t - X)) := by ring
      have hc3 : (∑ k : Idx d, (-(M k / Ms)) * (Ms * relu (β k - v k.1)))
          = ∑ k : Idx d, -(M k * relu (β k - v k.1)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        calc (-(M k / Ms)) * (Ms * relu (β k - v k.1))
            = -((M k / Ms) * Ms) * relu (β k - v k.1) := by ring
          _ = -(M k) * relu (β k - v k.1) := by rw [hcancelM k]
          _ = -(M k * relu (β k - v k.1)) := by ring
      rw [hc1, hc2, hc3]
      have hsumneg : (∑ k : Idx d, -(M k * relu (β k - v k.1)))
          = -(∑ k : Idx d, M k * relu (β k - v k.1)) :=
        Finset.sum_neg_distrib (f := fun k : Idx d => M k * relu (β k - v k.1))
      rw [hsumneg, hSdef]
      unfold qfun tau
      ring
    set Ah : Fin (d + 2) → ℝ := fun r => (∑ k : Fin (2 * d + 2), A r k * hst k) + dM r with hAhdef
    set L : Fin (d + 4) → ℝ :=
      fun j => (∑ k : Fin (2 * d + 2), (P * A) j k * hst k) + (P.mulVec dM) j with hLdef
    have ah0 : Ah ⟨0, by omega⟩ = H := hA0
    have ah1 : Ah ⟨1, by omega⟩ = S := hA1
    have ah2 : Ah ⟨2, by omega⟩ = X := hA2
    have ahz : ∀ (k : Idx d) (hk : k.1.1 + 1 < d + 2), Ah ⟨k.1.1 + 1, hk⟩ = v k.1 :=
      fun k hk => hAz k hk
    have hsingleGA : ∀ (a : ℕ) (ha : a < d + 2) (c0 : ℝ),
        (∑ r : Fin (d + 2), (if r.1 = a then c0 else 0) * Ah r) = c0 * Ah ⟨a, ha⟩ := by
      intro a ha c0
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (d + 2))))
        (f := fun r : Fin (d + 2) => (if r.1 = a then c0 else 0) * Ah r) (⟨a, ha⟩ : Fin (d + 2))
        (by
          intro b _ hb
          have hb' : b.1 ≠ a := fun hh => hb (Fin.ext hh)
          show (if b.1 = a then c0 else 0) * Ah b = 0
          rw [if_neg hb', zero_mul])
        (by intro hmem; exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin (d + 2))) hmem)
      rw [hs]
      show (if (⟨a, ha⟩ : Fin (d + 2)).1 = a then c0 else 0) * Ah ⟨a, ha⟩ = c0 * Ah ⟨a, ha⟩
      rw [if_pos rfl]
    have hL : ∀ j : Fin (d + 4), L j = ∑ r : Fin (d + 2), P j r * Ah r := by
      intro j
      show (∑ k : Fin (2 * d + 2), (P * A) j k * hst k) + (P.mulVec dM) j
        = ∑ r : Fin (d + 2), P j r * Ah r
      have h1 : (∑ k : Fin (2 * d + 2), (P * A) j k * hst k)
          = ∑ k : Fin (2 * d + 2), ∑ r : Fin (d + 2), P j r * A r k * hst k := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Matrix.mul_apply, Finset.sum_mul]
      have h2 : (∑ k : Fin (2 * d + 2), ∑ r : Fin (d + 2), P j r * A r k * hst k)
          = ∑ r : Fin (d + 2), P j r * (∑ k : Fin (2 * d + 2), A r k * hst k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : (P.mulVec dM) j = ∑ r : Fin (d + 2), P j r * dM r := rfl
      rw [h1, h2, h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      show P j r * (∑ k : Fin (2 * d + 2), A r k * hst k) + P j r * dM r = P j r * Ah r
      rw [← mul_add]
    have hLsum2 : ∀ (a b : ℕ) (ha : a < d + 2) (hb : b < d + 2) (c1 c2 : ℝ),
        (∑ r : Fin (d + 2), ((if r.1 = a then c1 else 0) + (if r.1 = b then c2 else 0)) * Ah r)
          = c1 * Ah ⟨a, ha⟩ + c2 * Ah ⟨b, hb⟩ := by
      intro a b ha hb c1 c2
      have hsplit : (∑ r : Fin (d + 2),
            ((if r.1 = a then c1 else 0) + (if r.1 = b then c2 else 0)) * Ah r)
          = (∑ r : Fin (d + 2), (if r.1 = a then c1 else 0) * Ah r)
            + (∑ r : Fin (d + 2), (if r.1 = b then c2 else 0) * Ah r) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hsplit, hsingleGA a ha c1, hsingleGA b hb c2]
    have hnegrow : ∀ (j : Fin (d + 4)) (a b : ℕ) (ha : a < d + 2) (hb : b < d + 2)
        (c1 c2 : ℝ),
        (∀ r : Fin (d + 2),
          P j r = -((if r.1 = a then c1 else 0) + (if r.1 = b then c2 else 0))) →
        (∑ r : Fin (d + 2), P j r * Ah r) = -(c1 * Ah ⟨a, ha⟩ + c2 * Ah ⟨b, hb⟩) := by
      intro j a b ha hb c1 c2 hrow
      have hstep : (∑ r : Fin (d + 2), P j r * Ah r)
          = ∑ r : Fin (d + 2),
              -(((if r.1 = a then c1 else 0) + (if r.1 = b then c2 else 0)) * Ah r) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [hrow r]
        ring
      rw [hstep, Finset.sum_neg_distrib (f := fun r : Fin (d + 2) =>
        ((if r.1 = a then c1 else 0) + (if r.1 = b then c2 else 0)) * Ah r),
        hLsum2 a b ha hb c1 c2]
    have hL0 : L ⟨0, by omega⟩ = (1 / sq2) * (H + S) := by
      rw [hL ⟨0, by omega⟩]
      have hrow : ∀ r : Fin (d + 2), P ⟨0, by omega⟩ r
          = (if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then 1 / sq2 else 0) := by
        intro r
        simp only [P]
        simp
      rw [show (∑ r : Fin (d + 2), P ⟨0, by omega⟩ r * Ah r)
          = (∑ r : Fin (d + 2),
              ((if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then 1 / sq2 else 0)) * Ah r) from
        Finset.sum_congr rfl fun r _ => by rw [hrow r]]
      rw [hLsum2 0 1 (by omega) (by omega) (1 / sq2) (1 / sq2), ah0, ah1]
      ring
    have hL1 : L ⟨1, by omega⟩ = -((1 / sq2) * (H + S)) := by
      rw [hL ⟨1, by omega⟩]
      have hrow : ∀ r : Fin (d + 2), P ⟨1, by omega⟩ r
          = -((if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then 1 / sq2 else 0)) := by
        intro r
        simp only [P]
        simp
      rw [hnegrow ⟨1, by omega⟩ 0 1 (by omega) (by omega) (1 / sq2) (1 / sq2) hrow]
      rw [ah0, ah1]
      ring
    have hL2 : L ⟨2, by omega⟩ = (1 / sq2) * (H - S) := by
      rw [hL ⟨2, by omega⟩]
      have hrow : ∀ r : Fin (d + 2), P ⟨2, by omega⟩ r
          = (if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then -(1 / sq2) else 0) := by
        intro r
        simp only [P]
        simp
      rw [show (∑ r : Fin (d + 2), P ⟨2, by omega⟩ r * Ah r)
          = (∑ r : Fin (d + 2),
              ((if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then -(1 / sq2) else 0)) * Ah r) from
        Finset.sum_congr rfl fun r _ => by rw [hrow r]]
      rw [hLsum2 0 1 (by omega) (by omega) (1 / sq2) (-(1 / sq2)), ah0, ah1]
      ring
    have hL3 : L ⟨3, by omega⟩ = -((1 / sq2) * (H - S)) := by
      rw [hL ⟨3, by omega⟩]
      have hrow : ∀ r : Fin (d + 2), P ⟨3, by omega⟩ r
          = -((if r.1 = 0 then 1 / sq2 else 0) + (if r.1 = 1 then -(1 / sq2) else 0)) := by
        intro r
        simp only [P]
        simp
      rw [hnegrow ⟨3, by omega⟩ 0 1 (by omega) (by omega) (1 / sq2) (-(1 / sq2)) hrow]
      rw [ah0, ah1]
      ring
    have hsq2m : sq2 * sq2 = 2 := by
      have h : sq2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [← pow_two]
      exact h
    have hsq2pos : (0 : ℝ) < sq2 := by
      have hnn : (0 : ℝ) ≤ sq2 := Real.sqrt_nonneg 2
      rcases lt_or_eq_of_le hnn with h | h
      · exact h
      · rw [← h] at hsq2m
        linarith
    have h1sq : (1 / sq2) * (1 / sq2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, hsq2m]
    have hrelu_sub : ∀ a : ℝ, relu a - relu (-a) = a := by
      intro a
      rcases le_total 0 a with ha | ha
      · rw [show relu a = a from by unfold relu; exact max_eq_left ha,
          show relu (-a) = 0 from by unfold relu; rw [max_eq_right (by linarith)]]
        ring
      · rw [show relu a = 0 from by unfold relu; exact max_eq_right ha,
          show relu (-a) = -a from by unfold relu; exact max_eq_left (by linarith)]
        ring
    have hrelu_add : ∀ a : ℝ, relu a + relu (-a) = |a| := by
      intro a
      rcases le_total 0 a with ha | ha
      · rw [show relu a = a from by unfold relu; exact max_eq_left ha,
          show relu (-a) = 0 from by unfold relu; rw [max_eq_right (by linarith)],
          abs_of_nonneg ha]
        ring
      · rw [show relu a = 0 from by unfold relu; exact max_eq_right ha,
          show relu (-a) = -a from by unfold relu; exact max_eq_left (by linarith),
          abs_of_nonpos ha]
        ring
    have hmaxH : H + relu (S - H) = max H S := by
      rcases le_total H S with h | h
      · rw [max_eq_right h,
          show relu (S - H) = S - H from by unfold relu; exact max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h,
          show relu (S - H) = 0 from by unfold relu; exact max_eq_right (by linarith)]
        ring
    have hmax2 : (H + S) / 2 + |H - S| / 2 = max H S := by
      rcases le_total H S with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]
        ring
    have hP4 : ∀ (t : Fin d) (hk : 4 + t.1 < d + 4) (r : Fin (d + 2)),
        P ⟨4 + t.1, hk⟩ r = (if r.1 = 4 + t.1 - 2 then (1 : ℝ) else 0) := by
      intro t hk r
      have h0 : (⟨4 + t.1, hk⟩ : Fin (d + 4)).1 = 4 + t.1 := rfl
      simp only [P, h0]
      rw [if_neg (by omega : ¬ (4 + t.1 = 0)), if_neg (by omega : ¬ (4 + t.1 = 1)),
        if_neg (by omega : ¬ (4 + t.1 = 2)), if_neg (by omega : ¬ (4 + t.1 = 3))]
    have hLP4 : ∀ (t : Fin d) (hk : 4 + t.1 < d + 4),
        L ⟨4 + t.1, hk⟩ = Ah ⟨2 + t.1, by omega⟩ := by
      intro t hk
      rw [hL ⟨4 + t.1, hk⟩]
      rw [show (∑ r : Fin (d + 2), P ⟨4 + t.1, hk⟩ r * Ah r)
          = (∑ r : Fin (d + 2), (if r.1 = 4 + t.1 - 2 then (1 : ℝ) else 0) * Ah r) from
        Finset.sum_congr rfl fun r _ => by rw [hP4 t hk r]]
      rw [hsingleGA (4 + t.1 - 2) (by omega) 1, one_mul]
      have hidx : ∀ (h : 4 + t.1 - 2 < d + 2),
          Ah ⟨4 + t.1 - 2, h⟩ = Ah ⟨2 + t.1, (by omega : 2 + t.1 < d + 2)⟩ := by
        intro h
        have he : (⟨4 + t.1 - 2, h⟩ : Fin (d + 2))
            = ⟨2 + t.1, (by omega : 2 + t.1 < d + 2)⟩ := by
          apply Fin.ext
          show 4 + t.1 - 2 = 2 + t.1
          omega
        rw [he]
      exact hidx _
    have hAhgen : ∀ (n : ℕ) (h2 : 2 ≤ n) (hn : n < d + 2) (h' : n - 1 < d + 1),
        Ah ⟨n, hn⟩ = v ⟨n - 1, h'⟩ := by
      intro n h2 hn h'
      rcases eq_or_lt_of_le h2 with h2' | h3
      · have he : (⟨n, hn⟩ : Fin (d + 2)) = ⟨2, by omega⟩ := by
          apply Fin.ext
          show n = 2
          omega
        rw [he]
        have he2 : (⟨n - 1, h'⟩ : Fin (d + 1)) = ⟨1, Nat.lt_succ_of_le hd1⟩ := by
          apply Fin.ext
          show n - 1 = 1
          omega
        rw [he2]
        exact ah2
      · have he : (⟨n, hn⟩ : Fin (d + 2)) = ⟨(n - 1) + 1, by omega⟩ := by
          apply Fin.ext
          show n = (n - 1) + 1
          omega
        rw [he]
        have hn2 : 2 ≤ n - 1 := by omega
        have hn3 : n - 1 < d + 1 := by omega
        have hk : (n - 1) + 1 < d + 2 := by omega
        exact ahz ⟨⟨n - 1, hn3⟩, hn2⟩ hk
    have hsingleWL : ∀ (a : ℕ) (ha : a < d + 4) (c0 : ℝ),
        (∑ j : Fin (d + 4), (if j.1 = a then c0 else 0) * relu (L j))
          = c0 * relu (L ⟨a, ha⟩) := by
      intro a ha c0
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (d + 4))))
        (f := fun j : Fin (d + 4) => (if j.1 = a then c0 else 0) * relu (L j))
        (⟨a, ha⟩ : Fin (d + 4))
        (by
          intro b _ hb
          have hb' : b.1 ≠ a := fun hh => hb (Fin.ext hh)
          show (if b.1 = a then c0 else 0) * relu (L b) = 0
          rw [if_neg hb', zero_mul])
        (by intro hmem; exact absurd (Finset.mem_univ (⟨a, ha⟩ : Fin (d + 4))) hmem)
      rw [hs]
      show (if (⟨a, ha⟩ : Fin (d + 4)).1 = a then c0 else 0) * relu (L ⟨a, ha⟩)
        = c0 * relu (L ⟨a, ha⟩)
      rw [if_pos rfl]
    have hW0 : ∀ j : Fin (d + 4), W2 ⟨0, Nat.succ_pos d⟩ j
        = (if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
          + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0) := by
      intro j
      simp only [W2]
      simp
    have hWN : ∀ (i : Fin (d + 1)), i.1 ≠ 0 →
        ∀ j : Fin (d + 4), W2 i j = (if j.1 = i.1 + 3 then (1 : ℝ) else 0) := by
      intro i hi j
      simp only [W2]
      rw [if_neg hi]
    funext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, Nat.succ_pos d⟩ := by
        apply Fin.ext
        show i.1 = 0
        exact hi
      subst hi0
      have hmm : mmaskFun c t h hd1 M β v ⟨0, Nat.succ_pos d⟩ = H + relu (S - H) := by
        have hval' : mmaskFun c t h hd1 M β v ⟨0, Nat.succ_pos d⟩
            = coordH v + relu (qfun c t h (coordX hd1 v)
              - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v) := by
          show (if ((⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).1 = 0) then
              coordH v + relu (qfun c t h (coordX hd1 v)
                - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v)
            else v ⟨0, Nat.succ_pos d⟩) = _
          rw [if_pos rfl]
        have harg : qfun c t h (coordX hd1 v)
            - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v = S - H := rfl
        rw [hval', harg]
        show v ⟨0, Nat.succ_pos d⟩ + relu (S - H) = H + relu (S - H)
        rw [← hHdef]
      have hPhi0 : Φ v ⟨0, Nat.succ_pos d⟩
          = (1 / sq2) * relu (L ⟨0, by omega⟩) + (-(1 / sq2)) * relu (L ⟨1, by omega⟩)
            + (1 / sq2) * relu (L ⟨2, by omega⟩) + (1 / sq2) * relu (L ⟨3, by omega⟩) := by
        show (∑ j : Fin (d + 4), W2 ⟨0, Nat.succ_pos d⟩ j * relu (L j)) = _
        rw [show (∑ j : Fin (d + 4), W2 ⟨0, Nat.succ_pos d⟩ j * relu (L j))
            = (∑ j : Fin (d + 4), ((if j.1 = 0 then 1 / sq2 else 0) * relu (L j)
                + (if j.1 = 1 then -(1 / sq2) else 0) * relu (L j)
                + (if j.1 = 2 then 1 / sq2 else 0) * relu (L j)
                + (if j.1 = 3 then 1 / sq2 else 0) * relu (L j))) from
          Finset.sum_congr rfl fun j _ => by rw [hW0 j]; ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hsingleWL 0 (by omega) (1 / sq2), hsingleWL 1 (by omega) (-(1 / sq2)),
          hsingleWL 2 (by omega) (1 / sq2), hsingleWL 3 (by omega) (1 / sq2)]
      have hfinal : (1 / sq2) * relu ((1 / sq2) * (H + S))
            + (-(1 / sq2)) * relu (-((1 / sq2) * (H + S)))
            + (1 / sq2) * relu ((1 / sq2) * (H - S))
            + (1 / sq2) * relu (-((1 / sq2) * (H - S))) = H + relu (S - H) := by
        have hA : (1 / sq2) * relu ((1 / sq2) * (H + S))
              + (-(1 / sq2)) * relu (-((1 / sq2) * (H + S)))
            = (1 / sq2) * ((1 / sq2) * (H + S)) := by
          have h1 : (-(1 / sq2)) * relu (-((1 / sq2) * (H + S)))
              = -((1 / sq2) * relu (-((1 / sq2) * (H + S)))) := by ring
          rw [h1, ← sub_eq_add_neg, ← mul_sub, hrelu_sub]
        have hB : (1 / sq2) * relu ((1 / sq2) * (H - S))
              + (1 / sq2) * relu (-((1 / sq2) * (H - S)))
            = (1 / sq2) * |(1 / sq2) * (H - S)| := by
          rw [← mul_add, hrelu_add]
        rw [show (1 / sq2) * relu ((1 / sq2) * (H + S))
              + (-(1 / sq2)) * relu (-((1 / sq2) * (H + S)))
              + (1 / sq2) * relu ((1 / sq2) * (H - S))
              + (1 / sq2) * relu (-((1 / sq2) * (H - S)))
              = ((1 / sq2) * relu ((1 / sq2) * (H + S))
                  + (-(1 / sq2)) * relu (-((1 / sq2) * (H + S))))
                + ((1 / sq2) * relu ((1 / sq2) * (H - S))
                  + (1 / sq2) * relu (-((1 / sq2) * (H - S)))) from by ring]
        rw [hA, hB]
        have hpos1 : (0 : ℝ) < 1 / sq2 := div_pos one_pos hsq2pos
        have habs : (1 / sq2) * |(1 / sq2) * (H - S)| = |H - S| / 2 := by
          rw [abs_mul, abs_of_pos hpos1, ← mul_assoc, h1sq]
          ring
        rw [habs,
          show (1 / sq2) * ((1 / sq2) * (H + S)) = (H + S) / 2 from by
            rw [← mul_assoc, h1sq]; ring,
          hmax2, hmaxH]
      rw [hPhi0, hL0, hL1, hL2, hL3, hmm]
      exact hfinal
    · have hmm : mmaskFun c t h hd1 M β v i = v i := by
        show (if (i.1 = 0) then coordH v + relu (qfun c t h (coordX hd1 v)
            - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v) else v i) = v i
        rw [if_neg hi]
      have hLa : Φ v i = relu (L ⟨i.1 + 3, by omega⟩) := by
        show (∑ j : Fin (d + 4), W2 i j * relu (L j)) = relu (L ⟨i.1 + 3, by omega⟩)
        rw [show (∑ j : Fin (d + 4), W2 i j * relu (L j))
            = (∑ j : Fin (d + 4), (if j.1 = i.1 + 3 then (1 : ℝ) else 0) * relu (L j)) from
          Finset.sum_congr rfl fun j _ => by rw [hWN i hi j]]
        rw [hsingleWL (i.1 + 3) (by omega) 1, one_mul]
      rw [hLa, hmm]
      have hi1 : 1 ≤ i.1 := by omega
      rcases lt_or_eq_of_le hi1 with h1 | h1
      · have hLz : relu (L ⟨i.1 + 3, by omega⟩) = v i := by
          have hidx : (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) = ⟨4 + (i.1 - 1), by omega⟩ := by
            apply Fin.ext
            show i.1 + 3 = 4 + (i.1 - 1)
            omega
          rw [hidx, hLP4 ⟨i.1 - 1, by omega⟩ (by omega)]
          have h2 : ∀ (h : 2 + (i.1 - 1) < d + 2), Ah ⟨2 + (i.1 - 1), h⟩ = v i := by
            intro h
            have he : (⟨2 + (i.1 - 1), h⟩ : Fin (d + 2)) = ⟨i.1 + 1, by omega⟩ := by
              apply Fin.ext
              show 2 + (i.1 - 1) = i.1 + 1
              omega
            rw [he, hAhgen (i.1 + 1) (by omega) (by omega) (by omega)]
            have hfin : (⟨i.1 + 1 - 1, (by omega : i.1 + 1 - 1 < d + 1)⟩ : Fin (d + 1)) = i := by
              apply Fin.ext
              show i.1 + 1 - 1 = i.1
              omega
            exact congrArg v hfin
          rw [h2]
          show relu (v i) = v i
          unfold relu
          exact max_eq_left (hcoord i hi).1
        rw [hLz]
      · have hLx : relu (L ⟨i.1 + 3, by omega⟩) = X := by
          have hidx : (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) = ⟨4 + 0, by omega⟩ := by
            apply Fin.ext
            show i.1 + 3 = 4 + 0
            omega
          rw [hidx, hLP4 ⟨0, by omega⟩ (by omega)]
          have h2 : ∀ (h : 2 + 0 < d + 2), Ah ⟨2 + 0, h⟩ = X := fun h => ah2
          rw [h2]
          show relu X = X
          unfold relu
          exact max_eq_left hXprop.1
        rw [hLx]
        show X = v i
        rw [hXdef]
        congr 1
        apply Fin.ext
        show 1 = i.1
        omega
  refine ⟨Φ, ?_, hval, ?_, ?_⟩
  · exact statopia_math_node_2311508482_eccbf604 d hd c t h M β
  · intro v hv hcoord hz
    rw [hval v hv hcoord]
    obtain ⟨r, hr⟩ := hz
    have hx : coordX hd1 v ∈ Set.Icc (0:ℝ) 1 :=
      hcoord ⟨1, Nat.lt_succ_of_le hd1⟩ (by simp)
    have hqnn : ∀ y : ℝ, (0:ℝ) ≤ qPlus c t h y := fun y => by
      unfold qPlus relu
      exact le_max_right _ _
    have relu_nonpos : ∀ a : ℝ, a ≤ 0 → relu a = 0 := by
      intro a ha
      unfold relu
      exact max_eq_right ha
    have htau_le : ∀ y : ℝ, tau t h y ≤ h / 2 := by
      intro y
      have h1 : (0:ℝ) ≤ relu (y - t) := by unfold relu; exact le_max_right _ _
      have h2 : (0:ℝ) ≤ relu (t - y) := by unfold relu; exact le_max_right _ _
      unfold tau
      linarith
    have hqPlus_le : ∀ y : ℝ, qPlus c t h y ≤ c * (h / 2) := by
      intro y
      have hch : (0:ℝ) ≤ c * (h / 2) := mul_nonneg hc (by linarith)
      rcases le_total (0:ℝ) (qfun c t h y) with hq | hq
      · have hEq : qPlus c t h y = qfun c t h y := by
          unfold qPlus relu
          exact max_eq_left hq
        rw [hEq]
        unfold qfun
        exact mul_le_mul_of_nonneg_left (htau_le y) hc
      · have hEq : qPlus c t h y = 0 := by
          unfold qPlus relu
          exact max_eq_right hq
        rw [hEq]
        exact hch
    have hbdd : BddAbove ((fun x : ℝ => |qPlus c t h x|) '' Set.Icc (0:ℝ) 1) := by
      refine ⟨c * (h / 2), ?_⟩
      rintro _ ⟨y, -, rfl⟩
      show |qPlus c t h y| ≤ c * (h / 2)
      rw [abs_of_nonneg (hqnn y)]
      exact hqPlus_le y
    have hmem : qPlus c t h (coordX hd1 v)
        ∈ (fun x : ℝ => |qPlus c t h x|) '' Set.Icc (0:ℝ) 1 :=
      ⟨coordX hd1 v, hx, abs_of_nonneg (hqnn _)⟩
    have hqx_le : qfun c t h (coordX hd1 v) ≤ linftyNorm01 (qPlus c t h) := by
      have h1 : qPlus c t h (coordX hd1 v) ≤ linftyNorm01 (qPlus c t h) := by
        unfold linftyNorm01
        exact le_csSup hbdd hmem
      have h2 : qfun c t h (coordX hd1 v) ≤ qPlus c t h (coordX hd1 v) := by
        unfold qPlus relu
        exact le_max_left _ _
      linarith
    have hterm : ∀ k : Idx d, (0:ℝ) ≤ M k * relu (β k - coordZ k v) := fun k =>
      mul_nonneg (hM k) (by unfold relu; exact le_max_right _ _)
    have hdrop : M r * relu (β r - coordZ r v)
        ≤ ∑ k : Idx d, M k * relu (β k - coordZ k v) :=
      Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ r)
    have hMrelu : M r * (β r - α r) ≤ M r * relu (β r - coordZ r v) := by
      refine mul_le_mul_of_nonneg_left ?_ (hM r)
      have h1 : β r - coordZ r v ≤ relu (β r - coordZ r v) := by
        unfold relu; exact le_max_left _ _
      linarith
    have hS : qfun c t h (coordX hd1 v)
        - (∑ k : Idx d, M k * relu (β k - coordZ k v)) ≤ 0 := by
      have hm := hmask r
      linarith
    have hX : qfun c t h (coordX hd1 v)
        - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v ≤ 0 := by
      linarith
    have hrelu0 : relu (qfun c t h (coordX hd1 v)
        - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v) = 0 :=
      relu_nonpos _ hX
    show (if (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).1 = 0 then
        coordH v + relu (qfun c t h (coordX hd1 v)
          - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v)
      else v ⟨0, Nat.succ_pos d⟩) = coordH v
    rw [if_pos rfl, hrelu0, add_zero]
  · intro v hv hcoord hbeta
    rw [hval v hv hcoord]
    have hsum : (∑ k : Idx d, M k * relu (β k - coordZ k v)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have h0 : relu (β k - coordZ k v) = 0 := by
        rw [relu, max_eq_right]
        linarith [hbeta k]
      rw [h0, mul_zero]
    have key : coordH v + relu (qfun c t h (coordX hd1 v)
          - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v)
        = max (coordH v) (qfun c t h (coordX hd1 v)) := by
      rw [hsum, sub_zero]
      set H := coordH v
      set Q := qfun c t h (coordX hd1 v)
      rw [relu]
      rcases le_total Q H with hq | hq
      · rw [max_eq_right (by linarith : Q - H ≤ 0), max_eq_left hq]
        ring
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ Q - H), max_eq_right hq]
        ring
    show (if (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).1 = 0 then
        coordH v + relu (qfun c t h (coordX hd1 v)
          - (∑ k : Idx d, M k * relu (β k - coordZ k v)) - coordH v)
      else v ⟨0, Nat.succ_pos d⟩)
      = max (coordH v) (qfun c t h (coordX hd1 v))
    rw [if_pos rfl]
    exact key
  /- @proof-region region.root.5b1e14cb6192 end -/

end

end Statlib.Imported

