import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b

open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1236660412_5015f780 : ∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ)
    (J : Finset (Fin q)) (o : Fin p) (S : Finset (Fin q)) (hS_sub : S ⊆ J) (a : Fin q → ℝ)
    (oj : Fin q → Fin p) (hoj_ne : ∀ j ∈ J \ S, oj j ≠ o)
    (hoj_inj : ∀ j1 ∈ J \ S, ∀ j2 ∈ J \ S, oj j1 = oj j2 → j1 = j2)
    (hcolS : ∀ j ∈ S, W o j = a j ∧ ∀ i : Fin p, i ≠ o → W i j = 0)
    (hcolJ : ∀ j ∈ J \ S, W (oj j) j = 1 ∧ ∀ i : Fin p, i ≠ oj j → W i j = 0)
    (y : EuclideanSpace ℝ {j // j ∈ J}),
    ‖(LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y‖ ^ 2 =
      (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2 +
        ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0) := by
  /- @proof-region region.target-node.session.00a3bee505692c74 begin -/
  intro p q W J o S hS_sub a oj hoj_ne hoj_inj hcolS hcolJ y
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : {i // i ∈ Finset.univ},
      ((LinearMap.toContinuousLinearMap (subMat W Finset.univ J).toEuclideanLin) y).ofLp i ^ 2
        = ((subMat W Finset.univ J).mulVec y.ofLp i) ^ 2 := by
    intro i
    show ((Matrix.toEuclideanLin (subMat W Finset.univ J)) y).ofLp i ^ 2
        = ((subMat W Finset.univ J).mulVec y.ofLp i) ^ 2
    rw [Matrix.ofLp_toEuclideanLin_apply]
  simp only [hrow]
  have hmv : ∀ i : {i // i ∈ Finset.univ},
      (subMat W Finset.univ J).mulVec y.ofLp i
        = ∑ j : {j // j ∈ J}, W i.val j.val * y.ofLp j := fun i => rfl
  simp only [hmv]
  have hsingle : ∀ (i0 : Fin p) (c : ℝ),
      (∑ x : {i // i ∈ (Finset.univ : Finset (Fin p))}, (if x.val = i0 then c else 0)) = c := by
    intro i0 c
    rw [Finset.sum_eq_single (⟨i0, Finset.mem_univ i0⟩ :
      {i // i ∈ (Finset.univ : Finset (Fin p))})]
    · simp
    · intro b _ hb
      have hbo : b.val ≠ i0 := fun h => hb (Subtype.ext h)
      simp [hbo]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hW : ∀ (x : Fin p) (j : Fin q), j ∈ J →
      W x j = if j ∈ S then (if x = o then a j else 0) else (if x = oj j then 1 else 0) := by
    intro x j hjJ
    by_cases hS : j ∈ S
    · rw [if_pos hS]
      obtain ⟨h1, h2⟩ := hcolS j hS
      by_cases hx : x = o
      · rw [if_pos hx, hx]; exact h1
      · rw [if_neg hx]; exact h2 x hx
    · rw [if_neg hS]
      have hJS : j ∈ J \ S := Finset.mem_sdiff.mpr ⟨hjJ, hS⟩
      obtain ⟨h1, h2⟩ := hcolJ j hJS
      by_cases hx : x = oj j
      · rw [if_pos hx, hx]; exact h1
      · rw [if_neg hx]; exact h2 x hx
  have hrow_split : ∀ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      (∑ j : {j // j ∈ J}, W x.val j.val * y.ofLp j)
        = (if x.val = o then (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) else 0)
          + (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) := by
    intro x
    have e1 : ∀ j : {j // j ∈ J},
        (if (j : Fin q) ∈ S then ((if x.val = o then a (j : Fin q) else 0) * y.ofLp j) else 0)
          = (if x.val = o then (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0) else 0) := by
      intro j
      by_cases hS : (j : Fin q) ∈ S <;> by_cases hx : x.val = o <;> simp [hS, hx]
    have e2 : ∀ j : {j // j ∈ J},
        (if (j : Fin q) ∈ S then (0:ℝ) else ((if x.val = oj (j : Fin q) then 1 else 0) * y.ofLp j))
          = (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0) := by
      intro j
      have hjJ : (j : Fin q) ∈ J := j.property
      by_cases hS : (j : Fin q) ∈ S
      · have hJS : (j : Fin q) ∉ J \ S := fun h => (Finset.mem_sdiff.mp h).2 hS
        simp [hS, hJS]
      · have hJS : (j : Fin q) ∈ J \ S := Finset.mem_sdiff.mpr ⟨hjJ, hS⟩
        by_cases hx : x.val = oj (j : Fin q) <;> simp [hS, hJS, hx]
    have hpt : ∀ j : {j // j ∈ J}, W x.val j.val * y.ofLp j
        = (if (j : Fin q) ∈ S then ((if x.val = o then a (j : Fin q) else 0) * y.ofLp j) else 0)
          + (if (j : Fin q) ∈ S then (0:ℝ) else ((if x.val = oj (j : Fin q) then 1 else 0) * y.ofLp j)) := by
      intro j
      rw [hW x.val j.val j.property]
      by_cases hS : (j : Fin q) ∈ S <;> simp [hS]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib]
    have hA1 : (∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ S then ((if x.val = o then a (j : Fin q) else 0) * y.ofLp j) else 0))
        = (if x.val = o then (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) else 0) := by
      simp only [e1]
      by_cases hx : x.val = o
      · simp only [if_pos hx]
      · simp only [if_neg hx]
        simp
    have hA2 : (∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ S then (0:ℝ) else ((if x.val = oj (j : Fin q) then 1 else 0) * y.ofLp j)))
        = (∑ j : {j // j ∈ J},
            (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) := by
      simp only [e2]
    rw [hA1, hA2]
  have hsquare : ∀ (g : {j // j ∈ J} → ℝ),
      (∀ j k : {j // j ∈ J}, j ≠ k → g j * g k = 0) →
      (∑ j : {j // j ∈ J}, g j) ^ 2 = ∑ j : {j // j ∈ J}, (g j) ^ 2 := by
    intro g hg
    have h1 : (∑ j : {j // j ∈ J}, g j) ^ 2
        = (∑ j : {j // j ∈ J}, g j) * (∑ j : {j // j ∈ J}, g j) := pow_two _
    rw [h1, Finset.sum_mul_sum]
    have hinner : ∀ i : {j // j ∈ J},
        (∑ j : {j // j ∈ J}, g i * g j) = g i * g i := by
      intro i
      exact Finset.sum_eq_single i (fun b _ hb => hg i b (Ne.symm hb))
        (fun h => absurd (Finset.mem_univ i) h)
    simp only [hinner, pow_two]
  have hBsq : ∀ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      (∑ j : {j // j ∈ J}, W x.val j.val * y.ofLp j) ^ 2
        = (if x.val = o then (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) else 0) ^ 2
          + (∑ j : {j // j ∈ J},
              (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) ^ 2 := by
    intro x
    have hT0 : x.val = o →
        (∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) = 0 := by
      intro hx
      have hzero : ∀ j : {j // j ∈ J},
          (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0) = 0 := by
        intro j
        by_cases hJS : (j : Fin q) ∈ J \ S
        · rw [if_pos hJS]
          have hne : oj (j : Fin q) ≠ o := hoj_ne (j : Fin q) hJS
          rw [if_neg (fun h => hne (h.symm.trans hx))]
        · rw [if_neg hJS]
      simp only [hzero]
      simp
    rw [hrow_split x]
    by_cases hx : x.val = o
    · rw [if_pos hx, hT0 hx]
      ring
    · rw [if_neg hx]
      ring
  have hC : (∑ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      (if x.val = o then (∑ j : {j // j ∈ J},
        (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) else 0) ^ 2)
      = (∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2 := by
    have hx : ∀ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
        (if x.val = o then (∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) else 0) ^ 2
          = (if x.val = o then (∑ j : {j // j ∈ J},
            (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2 else 0) := by
      intro x
      by_cases h : x.val = o <;> simp [h]
    simp only [hx]
    exact hsingle o ((∑ j : {j // j ∈ J},
      (if (j : Fin q) ∈ S then a (j : Fin q) * y.ofLp j else 0)) ^ 2)
  have hD1 : ∀ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      (∑ j : {j // j ∈ J},
        (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) ^ 2
        = ∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then (y.ofLp j) ^ 2 else 0) else 0) := by
    intro x
    have hg : ∀ j k : {j // j ∈ J}, j ≠ k →
        (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)
          * (if (k : Fin q) ∈ J \ S then (if x.val = oj (k : Fin q) then y.ofLp k else 0) else 0) = 0 := by
      intro j k hjk
      by_cases hj : (j : Fin q) ∈ J \ S
      · by_cases hk : (k : Fin q) ∈ J \ S
        · by_cases hxj : x.val = oj (j : Fin q)
          · by_cases hxk : x.val = oj (k : Fin q)
            · exfalso
              exact hjk (Subtype.ext (hoj_inj (j : Fin q) hj (k : Fin q) hk (hxj.symm.trans hxk)))
            · have hk0 : (if (k : Fin q) ∈ J \ S then (if x.val = oj (k : Fin q) then y.ofLp k else 0) else 0) = 0 := by
                rw [if_pos hk, if_neg hxk]
              rw [hk0, mul_zero]
          · have hj0 : (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0) = 0 := by
              rw [if_pos hj, if_neg hxj]
            rw [hj0, zero_mul]
        · have hk0 : (if (k : Fin q) ∈ J \ S then (if x.val = oj (k : Fin q) then y.ofLp k else 0) else 0) = 0 := by
            rw [if_neg hk]
          rw [hk0, mul_zero]
      · have hj0 : (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0) = 0 := by
          rw [if_neg hj]
        rw [hj0, zero_mul]
    have hsq : (∑ j : {j // j ∈ J},
          (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) ^ 2
        = ∑ j : {j // j ∈ J},
          ((if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) ^ 2 :=
      hsquare (fun j : {j // j ∈ J} =>
        (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) hg
    rw [hsq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j : Fin q) ∈ J \ S
    · by_cases hxj : x.val = oj (j : Fin q)
      · simp [hj, hxj]
      · simp [hj, hxj]
    · simp [hj]
  have hD2 : (∑ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      ∑ j : {j // j ∈ J},
        (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then (y.ofLp j) ^ 2 else 0) else 0))
      = ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j : Fin q) ∈ J \ S
    · simp only [if_pos hj]
      exact hsingle (oj (j : Fin q)) ((y.ofLp j) ^ 2)
    · simp only [if_neg hj]
      simp
  have hD : (∑ x : {i // i ∈ (Finset.univ : Finset (Fin p))},
      (∑ j : {j // j ∈ J},
        (if (j : Fin q) ∈ J \ S then (if x.val = oj (j : Fin q) then y.ofLp j else 0) else 0)) ^ 2)
      = ∑ j : {j // j ∈ J}, (if (j : Fin q) ∈ J \ S then (y.ofLp j) ^ 2 else 0) := by
    rw [Finset.sum_congr rfl (fun x _ => hD1 x)]
    exact hD2
  simp only [hBsq]
  rw [Finset.sum_add_distrib]
  rw [hC, hD]
  /- @proof-region region.target-node.session.00a3bee505692c74 end -/

end Statlib.Imported

