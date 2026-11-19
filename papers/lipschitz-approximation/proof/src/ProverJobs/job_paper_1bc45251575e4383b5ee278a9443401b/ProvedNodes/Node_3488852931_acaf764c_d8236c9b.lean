import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_2657459391_a23b5837_de975bf2

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_3488852931_acaf764c : ∀ (j k : ℕ) (a : ℝ),
    let V1 : Matrix (Fin 5) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1]
    let b1 : Fin 5 → ℝ := ![0, 0, 0, -(mjk j k), mjk j k]
    0 ≤ splitNorm (admissibleSet V1 b1) (startSet 4) V1 ∧
      splitNorm (admissibleSet V1 b1) (startSet 4) V1 ≤ 1 := by
  /- @proof-region region.target-node.session.19c146d970be1b7d begin -/
  classical
  intro j k a
  dsimp only
  set V : Matrix (Fin 5) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, -1] with hV
  set b : Fin 5 → ℝ := ![0, 0, 0, -(mjk j k), mjk j k] with hb
  unfold splitNorm
  have hsumκ : ∀ (g : {j : Fin 4 // j ∈ (Finset.univ : Finset (Fin 4))} → ℝ),
      (∑ j, g j) = ∑ j : Fin 4, g ⟨j, Finset.mem_univ j⟩ := by
    intro g
    have h1 : (∑ j : {j : Fin 4 // j ∈ (Finset.univ : Finset (Fin 4))}, g j)
        = ∑ j ∈ (Finset.univ : Finset (Fin 4)).attach, g j := by
      rw [Finset.attach_eq_univ]
    rw [h1]
    have h2 : (∑ j ∈ (Finset.univ : Finset (Fin 4)).attach, g j)
        = ∑ j ∈ (Finset.univ : Finset (Fin 4)).attach,
            (fun i : Fin 4 => g ⟨i, Finset.mem_univ i⟩) (j : Fin 4) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      show g j = g ⟨j.1, Finset.mem_univ j.1⟩
      exact congrArg g (Subtype.ext rfl)
    rw [h2]
    exact Finset.sum_attach (Finset.univ : Finset (Fin 4))
      (fun i : Fin 4 => g ⟨i, Finset.mem_univ i⟩)
  have hstep : ∀ I ∈ admissibleSet V b,
      matOpNorm (V.submatrix (fun i : {i // i ∈ I} => (i : Fin 5))
        (fun j : {j // j ∈ (Finset.univ : Finset (Fin 4))} => (j : Fin 4))) ≤ 1 := by
    intro I hI
    have hadm : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → (V i, b i) ≠ -(V i', b i') := by
      have h := hI
      simp only [admissibleSet, Finset.mem_filter] at h
      exact h.2
    have heq34 : ((V 3, b 3) : (Fin 4 → ℝ) × ℝ) = -(V 4, b 4) := by
      apply Prod.ext
      · funext x
        fin_cases x <;> simp [hV]
      · simp [hV, hb]
    have heq43 : ((V 4, b 4) : (Fin 4 → ℝ) × ℝ) = -(V 3, b 3) := by
      rw [heq34]; simp
    apply statopia_math_node_2657459391_a23b5837
    · intro i i' hne
      obtain ⟨a, ha⟩ := i
      obtain ⟨a', ha'⟩ := i'
      have hne' : a ≠ a' := fun h => hne (Subtype.ext h)
      simp only [Matrix.submatrix_apply]
      simp only [hsumκ]
      by_cases h34 : (a = 3 ∧ a' = 4) ∨ (a = 4 ∧ a' = 3)
      · rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd heq34 (hadm 3 ha 4 ha' (by decide))
        · exact absurd heq43 (hadm 4 ha 3 ha' (by decide))
      · fin_cases a <;> fin_cases a' <;>
          simp_all [hV, Fin.sum_univ_succ]
    · intro i
      obtain ⟨a, ha⟩ := i
      simp only [Matrix.submatrix_apply]
      simp only [hsumκ]
      fin_cases a <;> simp [hV, Fin.sum_univ_succ]
  have hbridge : ∀ (s : Finset ℝ),
      (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) → 0 ≤ s.max.getD 0 ∧ s.max.getD 0 ≤ 1 := by
    intro s hs
    have hmem : ∀ {m : ℝ}, s.max = ↑m → m ∈ s := by
      intro m hm
      have h1 := Finset.max_mem_insert_bot_image_coe (s := s)
      rw [hm] at h1
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · rcases Finset.mem_image.mp h2 with ⟨x, hx, hx'⟩
        have hxm : x = m := by simpa using hx'
        subst hxm
        exact hx
    constructor
    · rcases hm : s.max with _ | m
      · exact le_refl (0 : ℝ)
      · exact (hs m (hmem hm)).1
    · rcases hm : s.max with _ | m
      · exact zero_le_one
      · exact (hs m (hmem hm)).2

  have hbound : ∀ x ∈ ((admissibleSet V b).product (startSet 4)).image (fun p =>
      matOpNorm (V.submatrix (fun (i : {i // i ∈ p.1}) => (i : Fin 5))
        (fun (j : {j // j ∈ p.2}) => (j : Fin 4)))), 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨I, J⟩, hp, hpx⟩
    rw [← hpx]
    rcases Finset.mem_product.mp hp with ⟨hI, hJ⟩
    simp only [startSet, Finset.mem_singleton] at hJ
    subst hJ
    exact ⟨norm_nonneg _, hstep I hI⟩
  exact hbridge _ hbound
  /- @proof-region region.target-node.session.19c146d970be1b7d end -/

end Statlib.Imported

