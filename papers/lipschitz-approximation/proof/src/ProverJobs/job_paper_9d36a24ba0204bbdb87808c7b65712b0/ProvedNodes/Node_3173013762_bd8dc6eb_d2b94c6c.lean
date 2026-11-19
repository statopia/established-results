import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1416413092_e6b11857_95a1d6c5
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3173013762_bd8dc6eb : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d D W : ℕ) (s : Finset ι)
    (Nf : ι → Net d D) (Γf : ι → ℝ)
    (hwidth : ∀ i, (Nf i).width ≤ W)
    (hrho : ∀ i, (Nf i).rho ≤ Γf i)
    (hGamma : ∀ i, 0 ≤ Γf i),
    ∃ (E : ℕ) (A : Net (d + 1) E),
      E ≤ s.card * (D + 1) ∧
      A.width ≤ (d + 1) + W ∧
      (∀ I0 : Finset (Finset (Fin (d + 1))), A.rhoAux I0 ≤ ∏ i ∈ s, (1 + Γf i)) ∧
      (∀ (x : Fin d → ℝ) (S : ℝ) (y : Fin (d + 1) → ℝ), y 0 = S →
        (∀ j : Fin d, y ⟨(j : ℕ) + 1, by omega⟩ = x j) →
        (∀ j : Fin d, 0 ≤ x j) →
        (∀ R : Finset ι, R ⊆ s → 0 ≤ S + ∑ i ∈ R, (Nf i).eval x) →
        A.eval y = (S - 1) + ∑ i ∈ s, (Nf i).eval x) := by
  /- @proof-region region.target-node.session.094f3e0bbc43a2c0 begin -/
  classical
  intro ι instFintype instDecEq d D W s Nf Γf hwidth hrho hGamma
  induction s using Finset.induction with
  | empty =>
      refine ⟨0, Net.base (d + 1) (fun _ c => if c = 0 then (1:ℝ) else 0) (fun _ => -1),
        ?_, ?_, ?_, ?_⟩
      · simp
      · show max (d + 1) 1 ≤ (d + 1) + W
        omega
      · intro I0
        rw [Finset.prod_empty]
        refine Real.sSup_le ?_ zero_le_one
        rintro c ⟨I, hI, J, hJ, rfl⟩
        rw [Finset.mem_singleton] at hI
        subst hI
        refine Real.sSup_le ?_ zero_le_one
        rintro c' ⟨x, hx, rfl⟩
        show Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
          (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j) ^ 2) ≤ 1
        have hinner : ∀ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j) ^ 2 ≤ 1 := by
          intro i
          by_cases h0 : ((0 : Fin (d + 1)) ∈ J)
          · have hsingle : (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j)
                = x ⟨(0 : Fin (d + 1)), h0⟩ := by
              rw [Finset.sum_eq_single (⟨(0 : Fin (d + 1)), h0⟩ : ↥J)]
              · simp
              · intro b _ hb
                have hb0 : (b : Fin (d + 1)) ≠ 0 := fun h => hb (Subtype.ext h)
                simp [hb0]
              · intro h
                exact absurd (Finset.mem_univ _) h
            rw [hsingle]
            have hle : x ⟨(0 : Fin (d + 1)), h0⟩ ^ 2 ≤ ∑ j : ↥J, x j ^ 2 := by
              simpa using Finset.single_le_sum (s := (Finset.univ : Finset ↥J))
                (fun j _ => sq_nonneg (x j))
                (Finset.mem_univ (⟨(0 : Fin (d + 1)), h0⟩ : ↥J))
            rw [hx] at hle
            simpa using hle
          · have hz : ∀ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) = 0 := by
              intro j
              have hj : (j : Fin (d + 1)) ≠ 0 := fun h => h0 (h ▸ j.2)
              simp [hj]
            simp [hz]
        have hsum_le : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j) ^ 2) ≤ 1 := by
          have step1 : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
              (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j) ^ 2)
              ≤ ∑ i : ↥(Finset.univ : Finset (Fin 1)), (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => hinner i)
          have hcard : (∑ i : ↥(Finset.univ : Finset (Fin 1)), (1:ℝ)) = 1 := by
            simp
          linarith
        calc Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥J, (if ((j : Fin (d + 1)) = 0) then (1:ℝ) else 0) * x j) ^ 2)
            ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum_le
          _ = 1 := Real.sqrt_one
      · intro x S y hy0 hyx hxpos hmarg
        have hev : Net.eval (Net.base (d + 1) (fun _ c => if c = 0 then (1:ℝ) else 0)
            (fun _ => -1)) y = (S - 1) := by
          simp [Net.eval, hy0]
          ring
        simpa using hev
  | insert i₀ s hnot ih =>
      obtain ⟨Es, As, hEs, hAw, hAr, hAe⟩ := ih
      have hP_nonneg : 0 ≤ ∏ i ∈ s, (1 + Γf i) :=
        Finset.prod_nonneg (fun i _ => by linarith [hGamma i])
      obtain ⟨A, hAwA, hArA, hAeA⟩ :=
        statopia_math_node_1416413092_e6b11857 d D Es W (Nf i₀) As (Γf i₀)
          (∏ i ∈ s, (1 + Γf i)) (hGamma i₀) (hrho i₀) (hwidth i₀) hAw hP_nonneg hAr
      refine ⟨Es + (D + 1), A, ?_, hAwA, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, Nat.add_mul, one_mul]
        omega
      · intro I0
        rw [Finset.prod_insert hnot]
        exact hArA I0
      · intro x S y hy0 hyx hxpos hmarg
        have hS : 0 ≤ S := by
          simpa using hmarg ∅ (Finset.empty_subset _)
        have hSv : 0 ≤ S + (Nf i₀).eval x := by
          have h1 : ({i₀} : Finset ι) ⊆ insert i₀ s :=
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i₀ s)
          simpa using hmarg {i₀} h1
        let w : Fin (d + 1) → ℝ := fun r =>
          if h : (r : ℕ) = 0 then S + (Nf i₀).eval x else x ⟨(r : ℕ) - 1, by omega⟩
        have hw0 : w 0 = S + (Nf i₀).eval x := by
          have h0 : (((0 : Fin (d + 1)) : ℕ) = 0) := rfl
          simp only [w, dif_pos h0]
        have hwx : ∀ j : Fin d, w ⟨(j : ℕ) + 1, by omega⟩ = x j := by
          intro j
          have hidx : ¬ (((⟨(j : ℕ) + 1, by omega⟩ : Fin (d + 1)) : ℕ) = 0) := by simp
          simp only [w, dif_neg hidx]
          congr 1
        have hsub : s ⊆ insert i₀ s := fun a ha => Finset.mem_insert_of_mem ha
        have hmarg' : ∀ R : Finset ι, R ⊆ s →
            0 ≤ (S + (Nf i₀).eval x) + ∑ i ∈ R, (Nf i).eval x := by
          intro R hR
          have hR' : insert i₀ R ⊆ insert i₀ s :=
            Finset.insert_subset (Finset.mem_insert_self i₀ s) (fun a ha => hsub (hR ha))
          have h := hmarg (insert i₀ R) hR'
          rw [Finset.sum_insert (fun hmem => hnot (hR hmem))] at h
          linarith
        have hstep := hAeA x S y hy0 hyx hxpos hS hSv
        have hstep' : A.eval y = As.eval w := hstep
        have hcont := hAe x (S + (Nf i₀).eval x) w hw0 hwx hxpos hmarg'
        rw [hstep', hcont, Finset.sum_insert hnot]
        ring
  /- @proof-region region.target-node.session.094f3e0bbc43a2c0 end -/

end Statlib.Imported

