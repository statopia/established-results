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
theorem statopia_math_node_3213321852_18b94f0d : ∀ (d : ℕ) (hd : 2 ≤ d) (c h : ℝ)
    (M : Idx d → ℝ),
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
    let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
      if i.1 = 0 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
          + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
      else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
    ∀ J : Finset (Fin (d + 4)),
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        (((P * A) i, (P.mulVec dM) i) : (Fin (2 * d + 2) → ℝ) × ℝ)
          ≠ -((P * A) j, (P.mulVec dM) j)) →
      opNormMat (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)) ≤ 1 := by
  /- @proof-region region.target-node.session.f13db8c98179f76e begin -/
  intro d hd c h M
  dsimp only
  intro J hJ
  set A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := (fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        ((if j.1 = d + 1 then -(c / MStar c M) else 0) + (if j.1 = d + 2 then -(c / MStar c M) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / MStar c M) else 0))
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)) with hA
  set dM : Fin (d + 2) → ℝ := (fun r => if r.1 = 1 then c * h / 2 else 0) with hdM
  set sq2 : ℝ := Real.sqrt 2 with hsq2
  set P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := (fun r j =>
      if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 1 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 2 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else if r.1 = 3 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)) with hP
  set W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := (fun i j =>
      if i.1 = 0 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
          + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
      else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)) with hW2
  have hv0 : ((0 : Fin (d + 4)) : ℕ) = 0 := by simp
  have hv1 : ((1 : Fin (d + 4)) : ℕ) = 1 := by simp
  have hv2 : ((2 : Fin (d + 4)) : ℕ) = 2 := by
    show 2 % (d + 4) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hv3 : ((3 : Fin (d + 4)) : ℕ) = 3 := by
    show 3 % (d + 4) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hw0 : ((0 : Fin (d + 1)) : ℕ) = 0 := by simp
  have hq : (1 / sq2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, hsq2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hm2 : 2 % (d + 4) = 2 := Nat.mod_eq_of_lt (by omega)
  have hm3 : 3 % (d + 4) = 3 := Nat.mod_eq_of_lt (by omega)
  have hP1 : ∀ k : Fin (d + 2), P 1 k = - P 0 k := by
    intro k
    rw [hP]
    simp
  have hP3 : ∀ k : Fin (d + 2), P 3 k = - P 2 k := by
    intro k
    rw [hP]
    simp [hm2, hm3]
  have hA1 : (P * A) 1 = -(P * A) 0 := by
    funext j
    show (∑ k : Fin (d + 2), P 1 k * A k j) = -(∑ k : Fin (d + 2), P 0 k * A k j)
    have e : (∑ k : Fin (d + 2), P 1 k * A k j) = ∑ k : Fin (d + 2), -(P 0 k * A k j) :=
      Finset.sum_congr rfl (fun k _ => by rw [hP1 k, neg_mul])
    rw [e, Finset.sum_neg_distrib]
  have hb1 : P.mulVec dM 1 = -(P.mulVec dM 0) := by
    show (∑ k : Fin (d + 2), P 1 k * dM k) = -(∑ k : Fin (d + 2), P 0 k * dM k)
    have e : (∑ k : Fin (d + 2), P 1 k * dM k) = ∑ k : Fin (d + 2), -(P 0 k * dM k) :=
      Finset.sum_congr rfl (fun k _ => by rw [hP1 k, neg_mul])
    rw [e, Finset.sum_neg_distrib]
  have hA3 : (P * A) 3 = -(P * A) 2 := by
    funext j
    show (∑ k : Fin (d + 2), P 3 k * A k j) = -(∑ k : Fin (d + 2), P 2 k * A k j)
    have e : (∑ k : Fin (d + 2), P 3 k * A k j) = ∑ k : Fin (d + 2), -(P 2 k * A k j) :=
      Finset.sum_congr rfl (fun k _ => by rw [hP3 k, neg_mul])
    rw [e, Finset.sum_neg_distrib]
  have hb3 : P.mulVec dM 3 = -(P.mulVec dM 2) := by
    show (∑ k : Fin (d + 2), P 3 k * dM k) = -(∑ k : Fin (d + 2), P 2 k * dM k)
    have e : (∑ k : Fin (d + 2), P 3 k * dM k) = ∑ k : Fin (d + 2), -(P 2 k * dM k) :=
      Finset.sum_congr rfl (fun k _ => by rw [hP3 k, neg_mul])
    rw [e, Finset.sum_neg_distrib]
  have hJf : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      (((P * A) i, (P.mulVec dM) i) : (Fin (2 * d + 2) → ℝ) × ℝ) ≠ -((P * A) j, (P.mulVec dM) j) := by
    intro i hi j hj hij
    rw [hP, hA, hdM]
    exact hJ i hi j hj hij
  have hne01 : ¬ ((0 : Fin (d + 4)) ∈ J ∧ (1 : Fin (d + 4)) ∈ J) := by
    rintro ⟨h0, h1⟩
    exact (hJf 0 h0 1 h1 (by simp)) (by rw [hA1, hb1]; simp)
  have hne23 : ¬ ((2 : Fin (d + 4)) ∈ J ∧ (3 : Fin (d + 4)) ∈ J) := by
    rintro ⟨h2, h3⟩
    exact (hJf 2 h2 3 h3 (by simp; omega)) (by rw [hA3, hb3]; simp)
  have hW2zero : ∀ t : Fin (d + 4), W2 0 t = (1 / sq2) *
      ((if t.1 = 0 then (1:ℝ) else 0) - (if t.1 = 1 then (1:ℝ) else 0)
        + (if t.1 = 2 then (1:ℝ) else 0) + (if t.1 = 3 then (1:ℝ) else 0)) := by
    intro t
    obtain ⟨n, hn⟩ := t
    rw [hW2]
    simp only [hw0, Nat.zero_add]
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> simp <;> ring
    · have e0 : ¬ (n = 0) := by omega
      have e1 : ¬ (n = 1) := by omega
      have e2 : ¬ (n = 2) := by omega
      have e3 : ¬ (n = 3) := by omega
      simp [e0, e1, e2, e3]
  have hW2ne : ∀ (i : Fin (d + 1)), i.1 ≠ 0 → ∀ t : Fin (d + 4),
      W2 i t = (if t = (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) then (1:ℝ) else 0) := by
    intro i hi t
    rw [hW2]
    simp [hi, Fin.ext_iff]
  have hW2z : ∀ t : Fin (d + 4), W2 0 t = (1 / sq2) *
      ((if t = 0 then (1:ℝ) else 0) - (if t = 1 then (1:ℝ) else 0)
        + (if t = 2 then (1:ℝ) else 0) + (if t = 3 then (1:ℝ) else 0)) := by
    intro t
    rw [hW2zero t]
    congr 1
    have h0i : (t = (0 : Fin (d + 4))) ↔ (t.1 = 0) := by
      constructor
      · intro hh; rw [hh, hv0]
      · intro hh; exact Fin.ext (by rw [hh, hv0])
    have h1i : (t = (1 : Fin (d + 4))) ↔ (t.1 = 1) := by
      constructor
      · intro hh; rw [hh, hv1]
      · intro hh; exact Fin.ext (by rw [hh, hv1])
    have h2i : (t = (2 : Fin (d + 4))) ↔ (t.1 = 2) := by
      constructor
      · intro hh; rw [hh, hv2]
      · intro hh; exact Fin.ext (by rw [hh, hv2])
    have h3i : (t = (3 : Fin (d + 4))) ↔ (t.1 = 3) := by
      constructor
      · intro hh; rw [hh, hv3]
      · intro hh; exact Fin.ext (by rw [hh, hv3])
    simp only [h0i, h1i, h2i, h3i]
  have hto0 : ∀ t : Fin (d + 4), t.1 = 0 → t = (0 : Fin (d + 4)) := by
    intro t ht; exact Fin.ext (by rw [ht, hv0])
  have hto1 : ∀ t : Fin (d + 4), t.1 = 1 → t = (1 : Fin (d + 4)) := by
    intro t ht; exact Fin.ext (by rw [ht, hv1])
  have hto2 : ∀ t : Fin (d + 4), t.1 = 2 → t = (2 : Fin (d + 4)) := by
    intro t ht; exact Fin.ext (by rw [ht, hv2])
  have hto3 : ∀ t : Fin (d + 4), t.1 = 3 → t = (3 : Fin (d + 4)) := by
    intro t ht; exact Fin.ext (by rw [ht, hv3])
  have hSsum : ∀ f : Fin (d + 4) → ℝ,
      (∑ t : Fin (d + 4), (if t.1 ≤ 3 then f t else 0)) = f 0 + f 1 + f 2 + f 3 := by
    intro f
    have hmem : ∀ t : Fin (d + 4),
        t ∈ ({(0 : Fin (d + 4)), 1, 2, 3} : Finset (Fin (d + 4))) → t.1 ≤ 3 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h
      · rw [h, hv0]; omega
      · rw [h, hv1]; omega
      · rw [h, hv2]; omega
      · rw [h, hv3]
    have d01 : (0 : Fin (d + 4)) ≠ 1 := by simp
    have d02 : (0 : Fin (d + 4)) ≠ 2 := by
      intro hh
      have h2 : ((0 : Fin (d + 4)) : ℕ) = ((2 : Fin (d + 4)) : ℕ) :=
        congrArg (fun x : Fin (d + 4) => (x : ℕ)) hh
      rw [hv0, hv2] at h2
      exact absurd h2 (by norm_num)
    have d03 : (0 : Fin (d + 4)) ≠ 3 := by
      intro hh
      have h2 : ((0 : Fin (d + 4)) : ℕ) = ((3 : Fin (d + 4)) : ℕ) :=
        congrArg (fun x : Fin (d + 4) => (x : ℕ)) hh
      rw [hv0, hv3] at h2
      exact absurd h2 (by norm_num)
    have d12 : (1 : Fin (d + 4)) ≠ 2 := by
      intro hh
      have h2 : ((1 : Fin (d + 4)) : ℕ) = ((2 : Fin (d + 4)) : ℕ) :=
        congrArg (fun x : Fin (d + 4) => (x : ℕ)) hh
      rw [hv1, hv2] at h2
      exact absurd h2 (by norm_num)
    have d13 : (1 : Fin (d + 4)) ≠ 3 := by
      intro hh
      have h2 : ((1 : Fin (d + 4)) : ℕ) = ((3 : Fin (d + 4)) : ℕ) :=
        congrArg (fun x : Fin (d + 4) => (x : ℕ)) hh
      rw [hv1, hv3] at h2
      exact absurd h2 (by norm_num)
    have d23 : (2 : Fin (d + 4)) ≠ 3 := by
      intro hh
      have h2 : ((2 : Fin (d + 4)) : ℕ) = ((3 : Fin (d + 4)) : ℕ) :=
        congrArg (fun x : Fin (d + 4) => (x : ℕ)) hh
      rw [hv2, hv3] at h2
      exact absurd h2 (by norm_num)
    have hstep : (∑ t : Fin (d + 4), (if t.1 ≤ 3 then f t else 0))
        = ∑ t ∈ ({(0 : Fin (d + 4)), 1, 2, 3} : Finset (Fin (d + 4))), f t := by
      rw [← Finset.sum_subset (Finset.subset_univ ({(0 : Fin (d + 4)), 1, 2, 3} : Finset (Fin (d + 4))))
        (fun t _ ht => by
          have h4 : ¬ (t.1 ≤ 3) := by
            intro hle
            apply ht
            have hc : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
            rcases hc with h | h | h | h
            · rw [hto0 t h]; simp
            · rw [hto1 t h]; simp
            · rw [hto2 t h]; simp
            · rw [hto3 t h]; simp
          rw [if_neg h4])]
      exact (Finset.sum_congr rfl (fun t ht => by rw [if_pos (hmem t ht)])).symm
    rw [hstep]
    rw [Finset.sum_insert (by simp [d01, d02, d03]),
      Finset.sum_insert (by simp [d12, d13]),
      Finset.sum_insert (by simp [d23]),
      Finset.sum_singleton]
    ring
  have hmain : ∀ x : {j : Fin (d + 4) // j ∈ J} → ℝ,
      ∑ i : Fin (d + 1), ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec x i) ^ 2
        ≤ ∑ j : {j : Fin (d + 4) // j ∈ J}, x j ^ 2 := by
    intro x
    set X : Fin (d + 4) → ℝ := (fun t => if h : t ∈ J then x ⟨t, h⟩ else 0) with hX
    have hXmem : ∀ (t : Fin (d + 4)) (h : t ∈ J), X t = x ⟨t, h⟩ := by
      intro t h
      show (if h : t ∈ J then x ⟨t, h⟩ else 0) = x ⟨t, h⟩
      exact dif_pos h
    have hXout : ∀ (t : Fin (d + 4)), t ∉ J → X t = 0 := by
      intro t h
      show (if h : t ∈ J then x ⟨t, h⟩ else 0) = 0
      exact dif_neg h
    have hsingle : ∀ (c : Fin (d + 4)),
        (∑ j : {j : Fin (d + 4) // j ∈ J}, (if j.1 = c then (1:ℝ) else 0) * x j) = X c := by
      intro c
      have e1 : (∑ j : {j : Fin (d + 4) // j ∈ J}, (if j.1 = c then (1:ℝ) else 0) * x j)
          = ∑ j : {j : Fin (d + 4) // j ∈ J}, (if j.1 = c then (1:ℝ) else 0) * X j.1 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hXmem j.1 j.2]
      rw [e1, Finset.sum_coe_sort J (fun t : Fin (d + 4) => (if t = c then (1:ℝ) else 0) * X t)]
      have e2 : (∑ t ∈ J, (if t = c then (1:ℝ) else 0) * X t)
          = ∑ t ∈ J, (if t = c then X t else 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases h : t = c
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      rw [e2, Finset.sum_ite_eq']
      by_cases hc : c ∈ J
      · rw [if_pos hc]
      · rw [if_neg hc, hXout c hc]
    have hr0 : (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 0 j.1 * x j)
        = (1 / sq2) * (X 0 - X 1 + X 2 + X 3) := by
      have e1 : (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 0 j.1 * x j)
          = ∑ j : {j : Fin (d + 4) // j ∈ J}, (1 / sq2) * (((if j.1 = 0 then (1:ℝ) else 0)
              - (if j.1 = 1 then (1:ℝ) else 0) + (if j.1 = 2 then (1:ℝ) else 0)
              + (if j.1 = 3 then (1:ℝ) else 0)) * x j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hW2z j.1]
        ring
      rw [e1, ← Finset.mul_sum]
      congr 1
      have e2 : ∀ j : {j : Fin (d + 4) // j ∈ J},
          (((if j.1 = 0 then (1:ℝ) else 0) - (if j.1 = 1 then (1:ℝ) else 0)
            + (if j.1 = 2 then (1:ℝ) else 0) + (if j.1 = 3 then (1:ℝ) else 0)) * x j)
          = (if j.1 = 0 then (1:ℝ) else 0) * x j + -((if j.1 = 1 then (1:ℝ) else 0) * x j)
            + (if j.1 = 2 then (1:ℝ) else 0) * x j + (if j.1 = 3 then (1:ℝ) else 0) * x j := by
        intro j; ring
      rw [Finset.sum_congr rfl (fun j _ => e2 j)]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [hsingle 0, hsingle 1, hsingle 2, hsingle 3]
      ring
    have hz01 : X 0 * X 1 = 0 := by
      by_cases h0 : (0 : Fin (d + 4)) ∈ J
      · by_cases h1 : (1 : Fin (d + 4)) ∈ J
        · exact absurd ⟨h0, h1⟩ hne01
        · rw [hXout 1 h1]; ring
      · rw [hXout 0 h0]; ring
    have hz23 : X 2 * X 3 = 0 := by
      by_cases h2 : (2 : Fin (d + 4)) ∈ J
      · by_cases h3 : (3 : Fin (d + 4)) ∈ J
        · exact absurd ⟨h2, h3⟩ hne23
        · rw [hXout 3 h3]; ring
      · rw [hXout 2 h2]; ring
    have hr0sq : (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 0 j.1 * x j) ^ 2
        ≤ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
      rw [hr0]
      have h1 : ((1 / sq2) * (X 0 - X 1 + X 2 + X 3)) ^ 2
          = (1 / 2) * (X 0 - X 1 + X 2 + X 3) ^ 2 := by
        rw [mul_pow, hq]
      rw [h1]
      nlinarith [sq_nonneg (X 0 - X 1 - (X 2 + X 3)), sq_nonneg (X 0 - X 1 + (X 2 + X 3)),
        sq_nonneg (X 0 - X 1), sq_nonneg (X 2 + X 3), hz01, hz23]
    set S : Finset (Fin (d + 4)) := (Finset.univ.filter (fun i : Fin (d + 1) => i.1 ≠ 0)).image
      (fun i => (⟨i.1 + 3, by omega⟩ : Fin (d + 4))) with hS
    have hrowval : ∀ (i : Fin (d + 1)), i.1 ≠ 0 →
        (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec x i
          = X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) := by
      intro i hi
      show (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 i j.1 * x j) = X (⟨i.1 + 3, by omega⟩ : Fin (d + 4))
      have e : (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 i j.1 * x j)
          = ∑ j : {j : Fin (d + 4) // j ∈ J},
              (if j.1 = (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) then (1:ℝ) else 0) * x j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hW2ne i hi j.1]
      rw [e, hsingle]
    have hshift : (∑ i : Fin (d + 1), (if i.1 = 0 then (0:ℝ)
          else X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) ^ 2))
        ≤ ∑ t : Fin (d + 4), (if 4 ≤ t.1 then X t ^ 2 else 0) := by
      have hA : (∑ i : Fin (d + 1), (if i.1 = 0 then (0:ℝ)
            else X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) ^ 2))
          = ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 ≠ 0),
              X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i.1 = 0
        · rw [if_pos hi, if_neg (by omega : ¬ (i.1 ≠ 0))]
        · rw [if_neg hi, if_pos hi]
      have hB2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 ≠ 0),
            X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) ^ 2)
          = ∑ t ∈ S, X t ^ 2 := by
        rw [hS]
        have hinj : Set.InjOn (fun i : Fin (d + 1) => (⟨i.1 + 3, by omega⟩ : Fin (d + 4)))
            ↑(Finset.univ.filter (fun i : Fin (d + 1) => i.1 ≠ 0)) := by
          intro a ha b hb hab
          have h3 := congrArg (fun x : Fin (d + 4) => (x : ℕ)) hab
          have h2 : a.1 + 3 = b.1 + 3 := by simpa using h3
          exact Fin.ext (by omega)
        rw [Finset.sum_image hinj]
      have hC : (∑ t ∈ S, X t ^ 2) ≤ ∑ t : Fin (d + 4), (if 4 ≤ t.1 then X t ^ 2 else 0) := by
        have himg : ∀ t : Fin (d + 4), t ∈ S → 4 ≤ t.1 := by
          intro t ht
          rw [hS] at ht
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨i, hi, hg⟩ := ht
          rw [← hg]
          show 4 ≤ i.1 + 3
          omega
        have e1 : (∑ t ∈ S, X t ^ 2) = ∑ t : Fin (d + 4), (if t ∈ S then X t ^ 2 else 0) := by
          have h1 : (∑ t ∈ S, X t ^ 2) = ∑ t ∈ S, (if t ∈ S then X t ^ 2 else 0) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            rw [if_pos ht]
          rw [h1, Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => by rw [if_neg ht])]
        rw [e1]
        refine Finset.sum_le_sum (fun t _ => ?_)
        by_cases ht : t ∈ S
        · rw [if_pos ht, if_pos (himg t ht)]
        · rw [if_neg ht]
          by_cases h4 : 4 ≤ t.1
          · rw [if_pos h4]
            nlinarith [sq_nonneg (X t)]
          · rw [if_neg h4]
      rw [hA, hB2]
      exact hC
    have hsplit : ∀ f : Fin (d + 1) → ℝ,
        (∑ i : Fin (d + 1), f i) = f 0 + ∑ i : Fin (d + 1), (if i.1 = 0 then (0:ℝ) else f i) := by
      intro f
      have e : ∀ i : Fin (d + 1),
          f i = (if i.1 = 0 then f i else 0) + (if i.1 = 0 then (0:ℝ) else f i) := by
        intro i
        by_cases hi : i.1 = 0 <;> simp [hi]
      trans ∑ i : Fin (d + 1),
        ((if i.1 = 0 then f i else 0) + (if i.1 = 0 then (0:ℝ) else f i))
      · exact Finset.sum_congr rfl (fun i _ => e i)
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin (d + 1), (if i.1 = 0 then f i else 0)) = f 0 := by
        have e2 : (∑ i : Fin (d + 1), (if i.1 = 0 then f i else 0))
            = ∑ i : Fin (d + 1), (if i = (0 : Fin (d + 1)) then f i else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i.1 = 0
          · have hz : i = (0 : Fin (d + 1)) := Fin.ext (by rw [hi, hw0])
            rw [if_pos hi, if_pos hz]
          · have hz : ¬ (i = (0 : Fin (d + 1))) := by
              intro hh
              exact hi (by rw [hh, hw0])
            rw [if_neg hi, if_neg hz]
        rw [e2, Finset.sum_ite_eq']
        simp
      rw [h1]
    have hxsq : (∑ j : {j : Fin (d + 4) // j ∈ J}, x j ^ 2)
        = (∑ t : Fin (d + 4), (if t.1 ≤ 3 then X t ^ 2 else 0))
          + ∑ t : Fin (d + 4), (if 4 ≤ t.1 then X t ^ 2 else 0) := by
      have hx1 : (∑ j : {j : Fin (d + 4) // j ∈ J}, x j ^ 2) = ∑ t : Fin (d + 4), X t ^ 2 := by
        have e : (∑ j : {j : Fin (d + 4) // j ∈ J}, x j ^ 2)
            = ∑ j : {j : Fin (d + 4) // j ∈ J}, X j.1 ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hXmem j.1 j.2]
        rw [e, Finset.sum_coe_sort J (fun t : Fin (d + 4) => X t ^ 2)]
        rw [Finset.sum_subset (Finset.subset_univ J) (fun t _ ht => by rw [hXout t ht]; ring)]
      have hx2 : (∑ t : Fin (d + 4), X t ^ 2)
          = (∑ t : Fin (d + 4), (if t.1 ≤ 3 then X t ^ 2 else 0))
            + ∑ t : Fin (d + 4), (if 4 ≤ t.1 then X t ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases h : t.1 ≤ 3
        · rw [if_pos h, if_neg (by omega : ¬ (4 ≤ t.1))]
          ring
        · rw [if_neg h, if_pos (by omega : 4 ≤ t.1)]; ring
      rw [hx1, hx2]
    rw [hsplit (fun i => ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec x i) ^ 2)]
    have hrow0 : ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec x 0) ^ 2
        ≤ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
      show (∑ j : {j : Fin (d + 4) // j ∈ J}, W2 0 j.1 * x j) ^ 2
        ≤ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2
      exact hr0sq
    have hAsum : (∑ i : Fin (d + 1), (if i.1 = 0 then (0:ℝ)
          else ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec x i) ^ 2))
        = ∑ i : Fin (d + 1), (if i.1 = 0 then (0:ℝ)
            else X (⟨i.1 + 3, by omega⟩ : Fin (d + 4)) ^ 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i.1 = 0
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, hrowval i hi]
    rw [hAsum, hxsq]
    have h4 : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2
        ≤ ∑ t : Fin (d + 4), (if t.1 ≤ 3 then X t ^ 2 else 0) := by
      rw [hSsum (fun t => X t ^ 2)]
    linarith [hrow0, h4, hshift]
  have hgoal : opNormMat (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)) ≤ 1 := by
    show ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1))))‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_mul]
    show ‖(Matrix.toEuclideanLin (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1))) v‖ ≤ ‖v‖
    have hv1 : ‖(Matrix.toEuclideanLin (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1))) v‖ ^ 2
        = ∑ i : Fin (d + 1), ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec v.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
    have hv2 : ‖v‖ ^ 2 = ∑ j : {j : Fin (d + 4) // j ∈ J}, (v.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
    have hvv : ‖v‖ = Real.sqrt (∑ j : {j : Fin (d + 4) // j ∈ J}, (v.ofLp j) ^ 2) := by
      rw [← hv2, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg v)]
    have hww : ‖(Matrix.toEuclideanLin (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1))) v‖
        = Real.sqrt (∑ i : Fin (d + 1), ((W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1)).mulVec v.ofLp i) ^ 2) := by
      rw [← hv1, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [hww, hvv]
    exact Real.sqrt_le_sqrt (hmain v.ofLp)
  exact hgoal



  /- @proof-region region.target-node.session.f13db8c98179f76e end -/

end

end Statlib.Imported

