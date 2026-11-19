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
theorem statopia_math_node_3701650223_92a711f9 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t : ℝ) (M β : Idx d → ℝ) (hMstar : 0 < MStar c M),
    let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
      else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
      else if i.1 = d + 1 then (if j.1 = 1 then MStar c M else 0)
      else if i.1 = d + 2 then (if j.1 = 1 then - MStar c M else 0)
      else (if j.1 = i.1 - (d + 1) then - MStar c M else 0)
    let b : Fin (2 * d + 2) → ℝ := fun i =>
      if i.1 ≤ d then 0
      else if i.1 = d + 1 then - (MStar c M * t)
      else if i.1 = d + 2 then MStar c M * t
      else if h2 : 2 ≤ i.1 - (d + 1) then
        (if h3 : i.1 - (d + 1) < d + 1 then
          MStar c M * β ⟨⟨i.1 - (d + 1), h3⟩, h2⟩
         else 0)
      else 0
    let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        (if j.1 = d + 1 then - (c / MStar c M)
         else if j.1 = d + 2 then - (c / MStar c M)
         else if h2 : 2 ≤ j.1 - (d + 1) then
           (if h3 : j.1 - (d + 1) < d + 1 then
             - (M ⟨⟨j.1 - (d + 1), h3⟩, h2⟩ / MStar c M)
            else 0)
         else 0)
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    ∀ J : Finset (Fin (2 * d + 2)),
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (V i, b i) ≠ -(V j, b j)) →
      opNormMat (A.submatrix (fun i : Fin (d + 2) => i)
        (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1)) ≤ 1 := by
  /- @proof-region region.target-node.session.8c9b454750d0f0db begin -/
  intro d hd c t M β hMstar V b A J hJ
  have hAeq : A = fun r j => (if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0) else if r.1 = 1 then (if j.1 = d + 1 then - (c / MStar c M) else if j.1 = d + 2 then - (c / MStar c M) else if h2 : 2 ≤ j.1 - (d + 1) then (if h3 : j.1 - (d + 1) < d + 1 then - (M ⟨⟨j.1 - (d + 1), h3⟩, h2⟩ / MStar c M) else 0) else 0) else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0) else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)) := rfl
  have hVeq : V = fun i j => (if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0) else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0) else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0) else if i.1 = d + 1 then (if j.1 = 1 then MStar c M else 0) else if i.1 = d + 2 then (if j.1 = 1 then - MStar c M else 0) else (if j.1 = i.1 - (d + 1) then - MStar c M else 0)) := rfl
  have hbeq : b = fun i => (if i.1 ≤ d then 0 else if i.1 = d + 1 then - (MStar c M * t) else if i.1 = d + 2 then MStar c M * t else if h2 : 2 ≤ i.1 - (d + 1) then (if h3 : i.1 - (d + 1) < d + 1 then MStar c M * β ⟨⟨i.1 - (d + 1), h3⟩, h2⟩ else 0) else 0) := rfl
  set i1 : Fin (d + 2) := ⟨1, by omega⟩ with hi1
  have hi1v : i1.1 = 1 := rfl
  have hA1 : ∀ (r : Fin (d + 2)) (k : Fin (2 * d + 2)), r.1 ≠ 1 →
      A r k = if k.1 = (if r.1 = 0 then 0 else r.1 - 1) then (1 : ℝ) else 0 := by
    intro r k hr
    simp only [hAeq]
    by_cases h0 : r.1 = 0
    · have hc : (if r.1 = 0 then 0 else r.1 - 1) = 0 := by rw [if_pos h0]
      simp [h0, hc]
    · by_cases h2 : r.1 = 2
      · have hc : (if r.1 = 0 then 0 else r.1 - 1) = 1 := by rw [if_neg h0, h2]
        simp [h0, hr, h2, hc]
      · simp [h0, hr, h2]
  have hA1z : ∀ k : Fin (2 * d + 2), k.1 ≤ d → A i1 k = 0 := by
    intro k hk
    have h1 : k.1 ≠ d + 1 := by omega
    have h2 : k.1 ≠ d + 2 := by omega
    have h3 : ¬ (2 ≤ k.1 - (d + 1)) := by omega
    simp only [hAeq]
    simp [hi1v, h1, h2, h3]
  have hsq : ∀ (r : Fin (d + 2)) (k : Fin (2 * d + 2)), r.1 ≠ 1 → (A r k) ^ 2 = A r k := by
    intro r k hr
    rw [hA1 r k hr]
    by_cases h : k.1 = (if r.1 = 0 then 0 else r.1 - 1)
    · rw [if_pos h]; norm_num
    · rw [if_neg h]; norm_num
  have hzero : ∀ (r : Fin (d + 2)) (k l : Fin (2 * d + 2)), r.1 ≠ 1 → k ≠ l → A r k * A r l = 0 := by
    intro r k l hr hkl
    rw [hA1 r k hr, hA1 r l hr]
    by_cases h : k.1 = (if r.1 = 0 then 0 else r.1 - 1)
    · by_cases h' : l.1 = (if r.1 = 0 then 0 else r.1 - 1)
      · exact absurd (Fin.ext (h.trans h'.symm)) hkl
      · rw [if_pos h, if_neg h']; ring
    · rw [if_neg h]; ring
  have hcol : ∀ k : Fin (2 * d + 2), (∑ r ∈ Finset.univ.erase i1, A r k) = if k.1 ≤ d then 1 else 0 := by
    intro k
    by_cases hk : k.1 ≤ d
    · rw [if_pos hk]
      set m : ℕ := (if k.1 = 0 then 0 else k.1 + 1) with hm
      have hmlt : m < d + 2 := by
        rw [hm]
        by_cases h0 : k.1 = 0
        · rw [if_pos h0]; omega
        · rw [if_neg h0]; omega
      set r0 : Fin (d + 2) := ⟨m, hmlt⟩ with hr0
      have hr0v : r0.1 = m := rfl
      have hr0ne : r0.1 ≠ 1 := by
        rw [hr0v, hm]
        by_cases h0 : k.1 = 0
        · rw [if_pos h0]; omega
        · rw [if_neg h0]; omega
      have hr0i1 : r0 ≠ i1 := by
        intro h
        have h2 : r0.1 = m := hr0v
        rw [h, hi1v] at h2
        rw [hm] at h2
        by_cases h0 : k.1 = 0
        · rw [if_pos h0] at h2; omega
        · rw [if_neg h0] at h2; omega
      have hval : A r0 k = 1 := by
        rw [hA1 r0 k hr0ne]
        have hc : (if r0.1 = 0 then 0 else r0.1 - 1) = k.1 := by
          rw [hr0v, hm]
          by_cases h0 : k.1 = 0
          · rw [if_pos h0, if_pos rfl, h0]
          · rw [if_neg h0, if_neg (by omega : ¬ (k.1 + 1 = 0))]
            omega
        rw [hc, if_pos rfl]
      have hsum : (∑ r ∈ Finset.univ.erase i1, A r k) = A r0 k := by
        refine Finset.sum_eq_single r0 ?_ ?_
        · intro r hr hri
          have hri1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
          have hrne : r.1 ≠ 1 := by
            intro h
            exact hri1 (Fin.ext (by rw [h, hi1v]))
          rw [hA1 r k hrne]
          have hmain : k.1 ≠ (if r.1 = 0 then 0 else r.1 - 1) := by
            intro hcon
            by_cases hr0' : r.1 = 0
            · rw [if_pos hr0'] at hcon
              have hrv : r0.1 = 0 := by rw [hr0v, hm]; rw [if_pos hcon]
              exact hri (Fin.ext (by rw [hr0', hrv]))
            · rw [if_neg hr0'] at hcon
              have hrv : r0.1 = r.1 := by
                rw [hr0v, hm]
                by_cases h0 : k.1 = 0
                · rw [if_pos h0]; omega
                · rw [if_neg h0]; omega
              exact hri (Fin.ext (by rw [hrv]))
          rw [if_neg hmain]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hr0i1, Finset.mem_univ r0⟩) hmem
      rw [hsum, hval]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero ?_
      intro r hr
      have hri1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
      have hrne : r.1 ≠ 1 := by
        intro h
        exact hri1 (Fin.ext (by rw [h, hi1v]))
      have hlt : r.1 < d + 2 := r.2
      rw [hA1 r k hrne]
      have hmain : k.1 ≠ (if r.1 = 0 then 0 else r.1 - 1) := by
        intro hcon
        by_cases hr0' : r.1 = 0
        · rw [if_pos hr0'] at hcon; omega
        · rw [if_neg hr0'] at hcon; omega
      rw [if_neg hmain]
  have key : ∀ v : {j : Fin (2 * d + 2) // j ∈ J} → ℝ,
      (∑ r : Fin (d + 2), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2)
        ≤ ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (v j) ^ 2 := by
    intro v
    have hrest : (∑ r ∈ (Finset.univ.erase i1), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2)
        = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 ≤ d then (v j) ^ 2 else 0) := by
      have hone : ∀ r ∈ (Finset.univ.erase i1),
          (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2
            = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * (v j) ^ 2 := by
        intro r hr
        have hrne : r.1 ≠ 1 := by
          intro h
          exact (Finset.mem_erase.mp hr).1 (Fin.ext (by rw [h, hi1v]))
        rw [pow_two, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hinner : (∑ l : {j : Fin (2 * d + 2) // j ∈ J}, (A r j.1 * v j) * (A r l.1 * v l))
            = (A r j.1 * v j) * (A r j.1 * v j) := by
          refine Finset.sum_eq_single j ?_ ?_
          · intro l _ hlj
            have hz : A r j.1 * A r l.1 = 0 := by
              refine hzero r j.1 l.1 hrne ?_
              intro h
              exact hlj (Subtype.ext h.symm)
            calc (A r j.1 * v j) * (A r l.1 * v l) = (A r j.1 * A r l.1) * (v j * v l) := by ring
              _ = 0 := by rw [hz]; ring
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [hinner]
        have hAA : A r j.1 * A r j.1 = A r j.1 := by
          nlinarith [hsq r j.1 hrne]
        calc (A r j.1 * v j) * (A r j.1 * v j) = (A r j.1 * A r j.1) * (v j * v j) := by ring
          _ = A r j.1 * (v j) ^ 2 := by rw [hAA]; ring
      calc (∑ r ∈ (Finset.univ.erase i1), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2)
          = ∑ r ∈ (Finset.univ.erase i1), ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * (v j) ^ 2 :=
            Finset.sum_congr rfl hone
        _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, ∑ r ∈ (Finset.univ.erase i1), A r j.1 * (v j) ^ 2 :=
            Finset.sum_comm
        _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (∑ r ∈ (Finset.univ.erase i1), A r j.1) * (v j) ^ 2 :=
            Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
        _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 ≤ d then 1 else 0) * (v j) ^ 2 :=
            Finset.sum_congr rfl (fun j _ => by rw [hcol j.1])
        _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 ≤ d then (v j) ^ 2 else 0) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases h : j.1.1 ≤ d
            · rw [if_pos h, one_mul, if_pos h]
            · rw [if_neg h, zero_mul, if_neg h]
    have hrow1 : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A i1 j.1 * v j) ^ 2
        ≤ ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0) := by
      have hstep : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A i1 j.1 * v j)
          = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then A i1 j.1 else 0) * (if d + 1 ≤ j.1.1 then v j else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : d + 1 ≤ j.1.1
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, hA1z j.1 (by omega)]
          ring
      rw [hstep]
      have hnn : (0 : ℝ) ≤ ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0) := by
        refine Finset.sum_nonneg (fun j _ => ?_)
        by_cases h : d + 1 ≤ j.1.1
        · rw [if_pos h]; positivity
        · rw [if_neg h]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}))
        (f := fun j : {j : Fin (2 * d + 2) // j ∈ J} => if d + 1 ≤ j.1.1 then A i1 j.1 else 0)
        (g := fun j : {j : Fin (2 * d + 2) // j ∈ J} => if d + 1 ≤ j.1.1 then v j else 0)
      have hv : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then v j else 0) ^ 2)
          = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : d + 1 ≤ j.1.1
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]; norm_num
      rw [hv] at hcs
      have hw : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then A i1 j.1 else 0) ^ 2) ≤ 1 := by
        have hnotboth : ¬ ((⟨d + 1, by omega⟩ : Fin (2 * d + 2)) ∈ J ∧ (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) ∈ J) := by
          rintro ⟨h1, h2⟩
          have hne : (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) ≠ (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) := by
            intro h
            have hv : d + 1 = d + 2 := congrArg Fin.val h
            omega
          have hcontra := hJ (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) h1 (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) h2 hne
          apply hcontra
          have hV1 : V (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) = fun j => if j.1 = 1 then MStar c M else 0 := by
            rw [hVeq]
            funext j
            dsimp only
            rw [if_neg (by omega : ¬ (d + 1 = 0)), if_neg (by omega : ¬ (d + 1 = 1)),
              if_neg (by omega : ¬ (d + 1 ≤ d)), if_pos (by omega : d + 1 = d + 1)]
          have hV2 : V (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) = fun j => if j.1 = 1 then - MStar c M else 0 := by
            rw [hVeq]
            funext j
            dsimp only
            rw [if_neg (by omega : ¬ (d + 2 = 0)), if_neg (by omega : ¬ (d + 2 = 1)),
              if_neg (by omega : ¬ (d + 2 ≤ d)), if_neg (by omega : ¬ (d + 2 = d + 1)),
              if_pos (by omega : d + 2 = d + 2)]
          have hb1 : b (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) = - (MStar c M * t) := by
            rw [hbeq]
            dsimp only
            rw [if_neg (by omega : ¬ (d + 1 ≤ d)), if_pos (by omega : d + 1 = d + 1)]
          have hb2 : b (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) = MStar c M * t := by
            rw [hbeq]
            dsimp only
            rw [if_neg (by omega : ¬ (d + 2 ≤ d)), if_neg (by omega : ¬ (d + 2 = d + 1)),
              if_pos (by omega : d + 2 = d + 2)]
          rw [hV1, hV2, hb1, hb2]
          rw [show -((fun j : Fin (d + 1) => if j.1 = 1 then -MStar c M else 0), MStar c M * t)
              = (-(fun j : Fin (d + 1) => if j.1 = 1 then -MStar c M else 0), -(MStar c M * t)) from rfl]
          refine Prod.ext ?_ ?_
          · funext j
            simp only [Pi.neg_apply]
            by_cases hj : j.1 = 1
            · rw [if_pos hj, if_pos hj]; ring
            · rw [if_neg hj, if_neg hj, neg_zero]
          · ring
        have hconv : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then A i1 j.1 else 0) ^ 2)
            = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (A i1 j.1) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : d + 1 ≤ j.1.1
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; norm_num
        rw [hconv]
        suffices hkey : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (A i1 j.1) ^ 2 else 0)) * (MStar c M) ^ 2
            ≤ (MStar c M) ^ 2 by
          by_contra hcon
          push_neg at hcon
          have hpos : (0 : ℝ) < (MStar c M) ^ 2 := pow_pos hMstar 2
          have hlt := mul_lt_mul_of_pos_left hcon hpos
          nlinarith [hkey, hlt]
        have hMs2 : (MStar c M) ^ 2 = c ^ 2 + ∑ k : Idx d, (M k) ^ 2 := by
          have h0 : (0 : ℝ) ≤ c ^ 2 + ∑ k : Idx d, (M k) ^ 2 := by
            have h1 : (0 : ℝ) ≤ ∑ k : Idx d, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
            linarith [sq_nonneg c]
          rw [MStar, Real.sq_sqrt h0]
        have hA_c1 : ∀ k : Fin (2 * d + 2), k.1 = d + 1 → A i1 k = -(c / MStar c M) := by
          intro k hk
          rw [hAeq, hi1]
          dsimp only
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl, if_pos hk]
        have hA_c2 : ∀ k : Fin (2 * d + 2), k.1 = d + 2 → A i1 k = -(c / MStar c M) := by
          intro k hk
          rw [hAeq, hi1]
          dsimp only
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl,
            if_neg (by omega : ¬ (k.1 = d + 1)), if_pos hk]
        have hA_m : ∀ (k : Fin (2 * d + 2)) (h2 : 2 ≤ k.1 - (d + 1)) (h3 : k.1 - (d + 1) < d + 1),
            A i1 k = -(M ⟨⟨k.1 - (d + 1), h3⟩, h2⟩ / MStar c M) := by
          intro k h2 h3
          rw [hAeq, hi1]
          dsimp only
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl,
            if_neg (by omega : ¬ (k.1 = d + 1)), if_neg (by omega : ¬ (k.1 = d + 2)),
            dif_pos h2, dif_pos h3]
        have hs1 : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (A i1 j.1) ^ 2 else 0) * (MStar c M) ^ 2)
            = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : d + 1 ≤ j.1.1
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; ring
        have hs2 : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0))
            = (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 = d + 1 ∨ j.1.1 = d + 2 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0))
              + (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 3 ≤ j.1.1 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hc' : j.1.1 = d + 1 ∨ j.1.1 = d + 2
          · rw [if_pos (by omega : d + 1 ≤ j.1.1), if_pos hc', if_neg (by omega : ¬ (d + 3 ≤ j.1.1))]
            ring
          · by_cases h3 : d + 3 ≤ j.1.1
            · rw [if_pos (by omega : d + 1 ≤ j.1.1), if_neg hc', if_pos h3]
              ring
            · rw [if_neg (by omega : ¬ (d + 1 ≤ j.1.1)), if_neg hc', if_neg h3]
              ring
        have hc : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 = d + 1 ∨ j.1.1 = d + 2 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0)) ≤ c ^ 2 := by
          have hptc : ∀ j ∈ (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => j.1.1 = d + 1 ∨ j.1.1 = d + 2),
              (A i1 j.1) ^ 2 * (MStar c M) ^ 2 = c ^ 2 := by
            intro j hj
            have hjc : j.1.1 = d + 1 ∨ j.1.1 = d + 2 := (Finset.mem_filter.mp hj).2
            have hMsq : MStar c M ≠ 0 := ne_of_gt hMstar
            rcases hjc with h | h
            · rw [hA_c1 j.1 h]
              field_simp
            · rw [hA_c2 j.1 h]
              field_simp
          have hcard : ((Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => j.1.1 = d + 1 ∨ j.1.1 = d + 2)).card ≤ 1 := by
            by_contra hcon
            push_neg at hcon
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcon
            have haJ : a.1 ∈ J := a.2
            have hbJ : b.1 ∈ J := b.2
            have ha' : a.1.1 = d + 1 ∨ a.1.1 = d + 2 := (Finset.mem_filter.mp ha).2
            have hb' : b.1.1 = d + 1 ∨ b.1.1 = d + 2 := (Finset.mem_filter.mp hb).2
            rcases ha' with ha1 | ha1 <;> rcases hb' with hb1 | hb1
            · exact hab (Subtype.ext (Fin.ext (by rw [ha1, hb1])))
            · exact hnotboth ⟨by
                have hfin : (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) = a.1 := by
                  apply Fin.ext
                  show d + 1 = a.1.1
                  omega
                simpa only [hfin] using haJ,
              by
                have hfin : (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) = b.1 := by
                  apply Fin.ext
                  show d + 2 = b.1.1
                  omega
                simpa only [hfin] using hbJ⟩
            · exact hnotboth ⟨by
                have hfin : (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) = b.1 := by
                  apply Fin.ext
                  show d + 1 = b.1.1
                  omega
                simpa only [hfin] using hbJ,
              by
                have hfin : (⟨d + 2, by omega⟩ : Fin (2 * d + 2)) = a.1 := by
                  apply Fin.ext
                  show d + 2 = a.1.1
                  omega
                simpa only [hfin] using haJ⟩
            · exact hab (Subtype.ext (Fin.ext (by rw [ha1, hb1])))
          rw [← Finset.sum_filter]
          refine (Finset.sum_le_sum (fun j hj => le_of_eq (hptc j hj))).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h2 : (((Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => j.1.1 = d + 1 ∨ j.1.1 = d + 2)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          calc (((Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => j.1.1 = d + 1 ∨ j.1.1 = d + 2)).card : ℝ) * c ^ 2
              ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg c)
            _ = c ^ 2 := by ring
        have hM : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 3 ≤ j.1.1 then (A i1 j.1) ^ 2 * (MStar c M) ^ 2 else 0)) ≤ ∑ t : Idx d, (M t) ^ 2 := by
          set kB : {j : Fin (2 * d + 2) // j ∈ J} → Idx d := fun j =>
            if h : d + 3 ≤ j.1.1 then
              ⟨⟨j.1.1 - (d + 1), by have := j.1.2; omega⟩, by
                have hv : 2 ≤ j.1.1 - (d + 1) := by omega
                exact hv⟩
            else ⟨⟨2, by omega⟩, le_refl 2⟩ with hkB
          have hpt : ∀ j ∈ (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => d + 3 ≤ j.1.1),
              (A i1 j.1) ^ 2 * (MStar c M) ^ 2 = (M (kB j)) ^ 2 := by
            intro j hj
            have hj3 : d + 3 ≤ j.1.1 := (Finset.mem_filter.mp hj).2
            have hlt : j.1.1 < 2 * d + 2 := j.1.2
            have h2' : 2 ≤ j.1.1 - (d + 1) := by omega
            have h3' : j.1.1 - (d + 1) < d + 1 := by omega
            have hA := hA_m j.1 h2' h3'
            have hkBeq : kB j = ⟨⟨j.1.1 - (d + 1), h3'⟩, h2'⟩ := by
              simp only [hkB]
              exact dif_pos hj3
            rw [hA, hkBeq]
            have hMsq : MStar c M ≠ 0 := ne_of_gt hMstar
            field_simp
          have hinj : ∀ x ∈ (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => d + 3 ≤ j.1.1),
              ∀ y ∈ (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => d + 3 ≤ j.1.1),
              kB x = kB y → x = y := by
            intro x hx y hy hxy
            have hx3 : d + 3 ≤ x.1.1 := (Finset.mem_filter.mp hx).2
            have hy3 : d + 3 ≤ y.1.1 := (Finset.mem_filter.mp hy).2
            have hxlt : x.1.1 < 2 * d + 2 := x.1.2
            have hylt : y.1.1 < 2 * d + 2 := y.1.2
            have h1 : (kB x).1.1 = x.1.1 - (d + 1) := by
              simp only [hkB]
              rw [dif_pos hx3]
            have h2 : (kB y).1.1 = y.1.1 - (d + 1) := by
              simp only [hkB]
              rw [dif_pos hy3]
            have h3 : (kB x).1.1 = (kB y).1.1 := congrArg (fun t : Idx d => t.1.1) hxy
            rw [h1, h2] at h3
            exact Subtype.ext (Fin.ext (by omega))
          rw [← Finset.sum_filter]
          rw [Finset.sum_congr rfl hpt]
          have hSI : (∑ t ∈ ((Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => d + 3 ≤ j.1.1)).image kB,
                (M t) ^ 2)
              = ∑ j ∈ (Finset.univ : Finset {j : Fin (2 * d + 2) // j ∈ J}).filter (fun j => d + 3 ≤ j.1.1), (M (kB j)) ^ 2 :=
            Finset.sum_image hinj
          rw [← hSI]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x) (fun t _ _ => by positivity)
        rw [Finset.sum_mul, hs1, hs2]
        linarith [hc, hM, hMs2]

      have hfin : (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then A i1 j.1 else 0) ^ 2)
            * (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0))
          ≤ ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0) := by
        have hmul := mul_le_mul_of_nonneg_right hw hnn
        rwa [one_mul] at hmul
      linarith [hcs, hfin]
    have hsplit : (∑ r : Fin (d + 2), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2)
        = (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A i1 j.1 * v j) ^ 2
          + ∑ r ∈ (Finset.univ.erase i1), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun r => (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * v j) ^ 2) (Finset.mem_univ i1)]
    rw [hsplit, hrest]
    calc (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A i1 j.1 * v j) ^ 2
          + ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 ≤ d then (v j) ^ 2 else 0)
        ≤ (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if d + 1 ≤ j.1.1 then (v j) ^ 2 else 0))
          + ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (if j.1.1 ≤ d then (v j) ^ 2 else 0) := by
          linarith [hrow1]
      _ = ∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (v j) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : j.1.1 ≤ d
          · rw [if_neg (by omega : ¬ (d + 1 ≤ j.1.1)), if_pos h, zero_add]
          · rw [if_pos (by omega : d + 1 ≤ j.1.1), if_neg h, add_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  change ‖(Matrix.toEuclideanLin (A.submatrix (fun i : Fin (d + 2) => i) (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1))) x‖ ≤ ‖x‖
  have h1 : ‖(Matrix.toEuclideanLin (A.submatrix (fun i : Fin (d + 2) => i) (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1))) x‖
      = Real.sqrt (∑ r : Fin (d + 2), (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, A r j.1 * x.ofLp j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ‖x‖ = Real.sqrt (∑ j : {j : Fin (2 * d + 2) // j ∈ J}, (x.ofLp j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt (key x.ofLp)
  /- @proof-region region.target-node.session.8c9b454750d0f0db end -/

end

end Statlib.Imported

