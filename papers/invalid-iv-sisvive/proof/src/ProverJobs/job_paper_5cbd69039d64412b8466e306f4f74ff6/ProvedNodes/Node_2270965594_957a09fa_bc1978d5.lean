import Lean
import ProverJobs.job_paper_5cbd69039d64412b8466e306f4f74ff6.Vocabulary
import ProverJobs.job_paper_5cbd69039d64412b8466e306f4f74ff6.Base

namespace PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported
open scoped BigOperators Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators Matrix

set_option autoImplicit false in
theorem rip_endpoint_bounds_957a09fa : ∀ {m p : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (k : ℕ),
    sisVIVERIPLowerConstant k M ≤ sisVIVERIPUpperConstant k M ∧
      (∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
        sisVIVERIPLowerConstant k M * sisVIVEROCSqNorm z ≤
            sisVIVEROCSqNorm (M.mulVec z) ∧
          sisVIVEROCSqNorm (M.mulVec z) ≤
            sisVIVERIPUpperConstant k M * sisVIVEROCSqNorm z) := by
  /- @proof-region region.target-node.session.3b0d12a8504c45ec begin -/
  intro m p M k
  classical
  have hzNorm (n : ℕ) : sisVIVEROCSqNorm (0 : Fin n → ℝ) = 0 := by
    simp [sisVIVEROCSqNorm]
  have hmem (z : Fin p → ℝ) (j : Fin p) :
      j ∈ sisVIVEROCSupport z ↔ z j ≠ 0 := by
    simp [sisVIVEROCSupport]
  by_cases hdeg : p = 0 ∨ k = 0
  · simp only [sisVIVERIPLowerConstant, sisVIVERIPUpperConstant, if_pos hdeg]
    refine ⟨le_rfl, ?_⟩
    intro z hz
    have hzero : z = 0 := by
      cases hdeg with
      | inl hp =>
          subst p
          funext j
          exact Fin.elim0 j
      | inr hk =>
          rw [hk] at hz
          have hs := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
          funext j
          by_contra hj
          have hjmem := (hmem z j).2 hj
          simp [hs] at hjmem
    simp [hzero, Matrix.mulVec_zero, hzNorm]
  simp only [sisVIVERIPLowerConstant, sisVIVERIPUpperConstant, if_neg hdeg]
  let L : Set ℝ := {c | ∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
    c * sisVIVEROCSqNorm z ≤ sisVIVEROCSqNorm (M.mulVec z)}
  let U : Set ℝ := {c | ∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
    sisVIVEROCSqNorm (M.mulVec z) ≤ c * sisVIVEROCSqNorm z}
  change sSup L ≤ sInf U ∧ (∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
    sSup L * sisVIVEROCSqNorm z ≤ sisVIVEROCSqNorm (M.mulVec z) ∧
    sisVIVEROCSqNorm (M.mulVec z) ≤ sInf U * sisVIVEROCSqNorm z)
  have hL : L.Nonempty := by
    refine ⟨0, ?_⟩
    change ∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
      0 * sisVIVEROCSqNorm z ≤ sisVIVEROCSqNorm (M.mulVec z)
    intro z _
    rw [zero_mul, sisVIVEROCSqNorm]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU : U.Nonempty := by
    refine ⟨∑ i : Fin m, ∑ j : Fin p, M i j ^ 2, ?_⟩
    change ∀ z : Fin p → ℝ, (sisVIVEROCSupport z).card ≤ k →
      sisVIVEROCSqNorm (M.mulVec z) ≤
        (∑ i : Fin m, ∑ j : Fin p, M i j ^ 2) * sisVIVEROCSqNorm z
    intro z _
    rw [Finset.sum_mul]
    unfold sisVIVEROCSqNorm
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) z
  have hbounds (z : Fin p → ℝ) (hz : (sisVIVEROCSupport z).card ≤ k) :
      sSup L * sisVIVEROCSqNorm z ≤ sisVIVEROCSqNorm (M.mulVec z) ∧
      sisVIVEROCSqNorm (M.mulVec z) ≤ sInf U * sisVIVEROCSqNorm z := by
    by_cases hzero : z = 0
    · simp [hzero, Matrix.mulVec_zero, hzNorm]
    have hpos : 0 < sisVIVEROCSqNorm z := by
      have hex : ∃ j, z j ≠ 0 := by
        by_contra hn
        apply hzero
        funext j
        by_contra hj
        exact hn ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hex
      have hsingle : z j ^ 2 ≤ sisVIVEROCSqNorm z :=
        Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (by simp)
      have hjpos : 0 < z j ^ 2 := by positivity
      exact hjpos.trans_le hsingle
    constructor
    · apply (le_div_iff₀ hpos).1
      apply csSup_le hL
      intro c hc
      change (∀ x : Fin p → ℝ, (sisVIVEROCSupport x).card ≤ k →
        c * sisVIVEROCSqNorm x ≤ sisVIVEROCSqNorm (M.mulVec x)) at hc
      exact (le_div_iff₀ hpos).2 (hc z hz)
    · apply (div_le_iff₀ hpos).1
      apply le_csInf hU
      intro c hc
      change (∀ x : Fin p → ℝ, (sisVIVEROCSupport x).card ≤ k →
        sisVIVEROCSqNorm (M.mulVec x) ≤ c * sisVIVEROCSqNorm x) at hc
      exact (div_le_iff₀ hpos).2 (hc z hz)
  refine ⟨?_, hbounds⟩
  have hp : 0 < p := by
    by_contra hn
    exact hdeg (Or.inl (by omega))
  have hk : 1 ≤ k := by
    by_contra hn
    exact hdeg (Or.inr (by omega))
  let j : Fin p := ⟨0, hp⟩
  let e : Fin p → ℝ := fun i => if i = j then 1 else 0
  have heSupport : sisVIVEROCSupport e = {j} := by
    apply Finset.ext
    intro i
    rw [hmem, Finset.mem_singleton]
    by_cases hi : i = j <;> simp [e, hi]
  have heCard : (sisVIVEROCSupport e).card ≤ k := by
    simpa [heSupport, Finset.card_singleton] using hk
  have heNorm : sisVIVEROCSqNorm e = 1 := by
    unfold sisVIVEROCSqNorm
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hi
      simp [e, hi]
    · simp
  obtain ⟨hl, hu⟩ := hbounds e heCard
  simpa [heNorm] using hl.trans hu
  /- @proof-region region.target-node.session.3b0d12a8504c45ec end -/

end Statlib.Imported

