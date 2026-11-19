import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2444471136_e47a9f05 : ∀ (c t : ℝ) (hc : 0 ≤ c) (Θ : Net)
    (hD : Θ.D = 1) (hp0 : Θ.p 0 = 2) (hp1 : Θ.p 1 = 4)
    (hW : ∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
      Θ.W 0 i j =
        (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
         else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
         else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
         else (if (j : ℕ) = 0 then (0 : ℝ) else -c)))
    (hb : ∀ (i : Fin (Θ.p 1)),
      Θ.b 0 i =
        (if (i : ℕ) = 0 then (0 : ℝ)
         else if (i : ℕ) = 1 then (0 : ℝ)
         else if (i : ℕ) = 2 then -(c * t) else c * t))
    (I : Finset (Fin (Θ.p 1))) (hIadm : I ∈ admissible (Θ.W 0) (Θ.b 0)),
    opNorm (subMat Θ 0 I Finset.univ) ≤ Real.sqrt (1 + c ^ 2) := by
  /- @proof-region region.target-node.session.6553e5baaf56f4eb begin -/
  intro c t hc Θ hD hp0 hp1 hW hb I hIadm
  let j0 : Fin (Θ.p 0) := ⟨0, by omega⟩
  let j1 : Fin (Θ.p 0) := ⟨1, by omega⟩
  let col0 : ↥(Finset.univ : Finset (Fin (Θ.p 0))) := ⟨j0, Finset.mem_univ _⟩
  let col1 : ↥(Finset.univ : Finset (Fin (Θ.p 0))) := ⟨j1, Finset.mem_univ _⟩
  have hcol_ne : col0 ≠ col1 := by
    intro h
    have h2 : (j0 : ℕ) = (j1 : ℕ) := congrArg (fun z => (z.1 : ℕ)) h
    simp [j0, j1] at h2
  have hcol_mem : ∀ j : ↥(Finset.univ : Finset (Fin (Θ.p 0))), j = col0 ∨ j = col1 := by
    intro j
    obtain ⟨jj, hjj⟩ := j
    have hv : (jj : ℕ) = 0 ∨ (jj : ℕ) = 1 := by
      have := jj.isLt
      omega
    rcases hv with h | h
    · left; exact Subtype.ext (Fin.ext (by simp [h, j0, col0]))
    · right; exact Subtype.ext (Fin.ext (by simp [h, j1, col1]))
  have hcol_sum : ∀ g : ↥(Finset.univ : Finset (Fin (Θ.p 0))) → ℝ,
      ∑ j, g j = g col0 + g col1 := by
    intro g
    have hcol : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin (Θ.p 0)))) = {col0, col1} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ => hcol_mem j, fun _ => trivial⟩
    rw [hcol, Finset.sum_insert (by simp [hcol_ne]), Finset.sum_singleton]

  rw [opNorm]
  apply ContinuousLinearMap.opNorm_le_bound
  · exact Real.sqrt_nonneg _
  · intro x
    change ‖(Matrix.toEuclideanLin (subMat Θ 0 I Finset.univ)) x‖ ≤ Real.sqrt (1 + c ^ 2) * ‖x‖
    set P : ℝ := x.ofLp col0 with hP
    set Q : ℝ := x.ofLp col1 with hQ
    have hxnorm : ‖x‖ ^ 2 = ∑ j : ↥(Finset.univ : Finset (Fin (Θ.p 0))), (x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Real.norm_eq_abs, sq_abs]
    have hxval : ∑ j : ↥(Finset.univ : Finset (Fin (Θ.p 0))), (x.ofLp j) ^ 2 = P ^ 2 + Q ^ 2 := by
      rw [hcol_sum (fun j => (x.ofLp j) ^ 2), hP, hQ]
    rw [Matrix.toEuclideanLin_apply]
    have hnorm : ‖WithLp.toLp 2 ((subMat Θ 0 I Finset.univ).mulVec x.ofLp)‖ ^ 2
        = ∑ i : ↥I, ((subMat Θ 0 I Finset.univ).mulVec x.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    let r0 : Fin (Θ.p 1) := ⟨0, by omega⟩
    let r1 : Fin (Θ.p 1) := ⟨1, by omega⟩
    let r2 : Fin (Θ.p 1) := ⟨2, by omega⟩
    let r3 : Fin (Θ.p 1) := ⟨3, by omega⟩
    have hfin : ∀ i : Fin (Θ.p 1), i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 := by
      intro i
      have hi : (i : ℕ) < 4 := by have := i.isLt; omega
      have hc : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
      rcases hc with h | h | h | h
      · left; exact Fin.ext (by simp [h, r0])
      · right; left; exact Fin.ext (by simp [h, r1])
      · right; right; left; exact Fin.ext (by simp [h, r2])
      · right; right; right; exact Fin.ext (by simp [h, r3])
    have hadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (Θ.W 0 i, Θ.b 0 i) ≠ -(Θ.W 0 j, Θ.b 0 j) := by
      simpa only [admissible, Set.mem_setOf_eq] using hIadm
    have hnotboth : ¬ (r2 ∈ I ∧ r3 ∈ I) := by
      rintro ⟨h2, h3⟩
      have hne : r2 ≠ r3 := by simp [r2, r3]
      have hneg : (Θ.W 0 r2, Θ.b 0 r2) = (-(Θ.W 0 r3), -(Θ.b 0 r3)) := by
        refine Prod.ext ?_ ?_
        · funext j
          by_cases hj : (j : ℕ) = 0
          · simp [hW r2 j, hW r3 j, r2, r3, hj]
          · simp [hW r2 j, hW r3 j, r2, r3, hj]
        · simp [hb r2, hb r3, r2, r3]
      exact hadm r2 h2 r3 h3 hne hneg
    let rt : Fin (Θ.p 1) → ℝ := fun i =>
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) * P
        + (if (i : ℕ) = 0 then (0 : ℝ) else if (i : ℕ) = 1 then 1 else if (i : ℕ) = 2 then c else -c) * Q
    have hrt0 : rt r0 = P := by simp [rt, r0]
    have hrt1 : rt r1 = Q := by simp [rt, r1]
    have hrt2 : rt r2 = c * Q := by simp [rt, r2]
    have hrt3 : rt r3 = -c * Q := by simp [rt, r3]
    have hY_eq : ∀ i : ↥I, (subMat Θ 0 I Finset.univ).mulVec x.ofLp i = rt i.1 := by
      intro i
      show (∑ j : ↥(Finset.univ : Finset (Fin (Θ.p 0))), Θ.W 0 i.1 j.1 * x.ofLp j) = rt i.1
      rw [hcol_sum (fun j => Θ.W 0 i.1 j.1 * x.ofLp j)]
      rw [show col0.1 = j0 from rfl, show col1.1 = j1 from rfl, ← hP, ← hQ, hW i.1 j0, hW i.1 j1]
      have hc : (i.1 : ℕ) = 0 ∨ (i.1 : ℕ) = 1 ∨ (i.1 : ℕ) = 2 ∨ (i.1 : ℕ) = 3 := by
        have := i.1.isLt; omega
      rcases hc with h | h | h | h <;> simp [j0, j1, rt, h] <;> ring
    have hreindex : (∑ i : ↥I, (rt i.1)^2) = Finset.sum I (fun i => (rt i)^2) :=
      Finset.sum_attach I (fun v => (rt v)^2)
    have hbound : Finset.sum I (fun i => (rt i)^2) ≤ P^2 + Q^2 + c^2 * Q^2 := by
      by_cases h3 : r3 ∈ I
      · have h2 : r2 ∉ I := fun h2 => hnotboth ⟨h2, h3⟩
        have hsub : I ⊆ ({r0, r1, r3} : Finset (Fin (Θ.p 1))) := by
          intro i hi
          rcases hfin i with h | h | h | h
          · rw [h]; simp
          · rw [h]; simp
          · rw [h] at hi; exact absurd hi h2
          · rw [h]; simp
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (rt i))
        have hsum3 : Finset.sum ({r0, r1, r3} : Finset (Fin (Θ.p 1))) (fun i => (rt i)^2) = P^2 + Q^2 + c^2 * Q^2 := by
          rw [Finset.sum_insert (by simp [r0, r1, r3]), Finset.sum_insert (by simp [r1, r3]), Finset.sum_singleton, hrt0, hrt1, hrt3]
          ring
        rw [hsum3] at hle
        exact hle
      · have hsub : I ⊆ ({r0, r1, r2} : Finset (Fin (Θ.p 1))) := by
          intro i hi
          rcases hfin i with h | h | h | h
          · rw [h]; simp
          · rw [h]; simp
          · rw [h]; simp
          · rw [h] at hi; exact absurd hi h3
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (rt i))
        have hsum3 : Finset.sum ({r0, r1, r2} : Finset (Fin (Θ.p 1))) (fun i => (rt i)^2) = P^2 + Q^2 + c^2 * Q^2 := by
          rw [Finset.sum_insert (by simp [r0, r1, r2]), Finset.sum_insert (by simp [r1, r2]), Finset.sum_singleton, hrt0, hrt1, hrt2]
          ring
        rw [hsum3] at hle
        exact hle
    have hYsum : (∑ i : ↥I, ((subMat Θ 0 I Finset.univ).mulVec x.ofLp i) ^ 2) = Finset.sum I (fun i => (rt i)^2) := by
      rw [← hreindex]
      apply Finset.sum_congr rfl
      intro i _
      rw [hY_eq i]
    have hkey : (∑ i : ↥I, ((subMat Θ 0 I Finset.univ).mulVec x.ofLp i) ^ 2) ≤ (1 + c^2) * (P^2 + Q^2) := by
      rw [hYsum]
      nlinarith [hbound, mul_nonneg (sq_nonneg c) (sq_nonneg P)]
    have hkey' : ‖WithLp.toLp 2 ((subMat Θ 0 I Finset.univ).mulVec x.ofLp)‖^2 ≤ (1 + c^2) * ‖x‖^2 := by
      rw [hnorm, hxnorm, hxval]
      exact hkey
    have hsqrt : ‖WithLp.toLp 2 ((subMat Θ 0 I Finset.univ).mulVec x.ofLp)‖ ≤ Real.sqrt (1 + c^2) * ‖x‖ := by
      calc ‖WithLp.toLp 2 ((subMat Θ 0 I Finset.univ).mulVec x.ofLp)‖
          = Real.sqrt (‖WithLp.toLp 2 ((subMat Θ 0 I Finset.univ).mulVec x.ofLp)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 + c^2) * ‖x‖^2) := Real.sqrt_le_sqrt hkey'
        _ = Real.sqrt (1 + c^2) * Real.sqrt (‖x‖^2) := Real.sqrt_mul (show (0:ℝ) ≤ 1 + c^2 by positivity) (‖x‖^2)
        _ = Real.sqrt (1 + c^2) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    exact hsqrt





  /- @proof-region region.target-node.session.6553e5baaf56f4eb end -/

end Statlib.Imported

