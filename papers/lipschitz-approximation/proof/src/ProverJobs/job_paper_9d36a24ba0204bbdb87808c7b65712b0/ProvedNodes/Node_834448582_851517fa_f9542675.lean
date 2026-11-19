import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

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
theorem statopia_math_node_834448582_851517fa : ∀ (I : Finset (Fin 6)) (J : Finset (Fin 3)) (x : ↥J → ℝ)
    (hI : I ∈ admissibleIdx
        (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
           0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
        (![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0] : Fin 6 → ℝ))
    (hJ : J ∈ admissibleIdx
        (!![1, 1; 1, -1; -1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
        (![0, 0, 0] : Fin 3 → ℝ))
    (hx : ∑ j : ↥J, x j ^ 2 = 1),
    (∑ i : ↥I, (∑ j : ↥J,
        (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
           0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
          (i : Fin 6) (j : Fin 3) * x j) ^ 2) ≤ 1 / 2 := by
  /- @proof-region region.target-node.session.726edb4d620629e7 begin -/
  classical
  intro I J x hI hJ hx
  set W : Matrix (Fin 6) (Fin 3) ℝ :=
    !![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
       0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] with hW
  set b : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0] with hb
  set Wf : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1] with hWf
  set bf : Fin 3 → ℝ := ![0, 0, 0] with hbf
  have hPI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j) := by
    unfold admissibleIdx at hI
    exact (Finset.mem_filter.mp hI).2
  have hPJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (Wf i, bf i) ≠ -(Wf j, bf j) := by
    unfold admissibleIdx at hJ
    exact (Finset.mem_filter.mp hJ).2
  have h01 : ¬((0 : Fin 6) ∈ I ∧ (1 : Fin 6) ∈ I) := by
    rintro ⟨h0, h1⟩
    have hne := hPI 0 h0 1 h1 (by decide)
    apply hne
    have hf : W 0 = -W 1 := by
      funext k; fin_cases k <;> simp [hW] <;> norm_num
    have hb01 : b 0 = -b 1 := by simp [hb]; norm_num
    rw [hf, hb01]
    rfl
  have h34 : ¬((3 : Fin 6) ∈ I ∧ (4 : Fin 6) ∈ I) := by
    rintro ⟨h3, h4⟩
    have hne := hPI 3 h3 4 h4 (by decide)
    apply hne
    have hf : W 3 = -W 4 := by
      funext k; fin_cases k <;> simp [hW] <;> norm_num
    have hb34 : b 3 = -b 4 := by simp [hb]; norm_num
    rw [hf, hb34]
    rfl
  have hJ12 : ¬((1 : Fin 3) ∈ J ∧ (2 : Fin 3) ∈ J) := by
    rintro ⟨h1, h2⟩
    have hne := hPJ 1 h1 2 h2 (by decide)
    apply hne
    have hf : Wf 1 = -Wf 2 := by
      funext k; fin_cases k <;> simp [hWf] <;> norm_num
    have hb12 : bf 1 = -bf 2 := by simp [hbf]
    rw [hf, hb12]
    rfl
  set y : Fin 3 → ℝ := fun j => if h : j ∈ J then x ⟨j, h⟩ else 0 with hy
  have hy2 : (∑ j : Fin 3, y j ^ 2) = 1 := by
    rw [← hx]
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hy, hj])]
    rw [← Finset.sum_attach J (fun j : Fin 3 => y j ^ 2)]
    rw [Finset.univ_eq_attach J]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : y (j : Fin 3) = x j := by
      simp only [hy]
      rw [dif_pos j.2]
    rw [h1]
  have hy12 : y 1 * y 2 = 0 := by
    by_cases h1 : (1 : Fin 3) ∈ J
    · have h2 : (2 : Fin 3) ∉ J := fun h2 => hJ12 ⟨h1, h2⟩
      simp [hy, h1, h2]
    · simp [hy, h1]
  have hinn : ∀ i : Fin 6, (∑ j : ↥J, W i j * x j) = ∑ j : Fin 3, W i j * y j := by
    intro i
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hy, hj])]
    rw [← Finset.sum_attach J (fun j : Fin 3 => W i j * y j)]
    rw [Finset.univ_eq_attach J]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : y (j : Fin 3) = x j := by
      simp only [hy]
      rw [dif_pos j.2]
    rw [h1]
  have hFS0 : ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
      (∑ j : ↥J, W i j * x j) ^ 2 = y 0 ^ 2 / 4 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hinn 0]; rw [Fin.sum_univ_three]; simp [hW]; ring
    · rw [hinn 1]; rw [Fin.sum_univ_three]; simp [hW]; ring
    · rw [hinn 2]; rw [Fin.sum_univ_three]; simp [hW]; ring
  have hFS1 : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
      (∑ j : ↥J, W i j * x j) ^ 2 = (y 1 + y 2) ^ 2 / 4 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hinn 3]; rw [Fin.sum_univ_three]; simp [hW]; ring
    · rw [hinn 4]; rw [Fin.sum_univ_three]; simp [hW]; ring
    · rw [hinn 5]; rw [Fin.sum_univ_three]; simp [hW]; ring
  have hcard0 : (I ∩ ({0, 1, 2} : Finset (Fin 6))).card ≤ 2 := by
    by_contra h
    push_neg at h
    have hge : 3 ≤ (I ∩ ({0, 1, 2} : Finset (Fin 6))).card := by omega
    have hsub : I ∩ ({0, 1, 2} : Finset (Fin 6)) ⊆ ({0, 1, 2} : Finset (Fin 6)) := Finset.inter_subset_right
    have hcard3 : (({0, 1, 2} : Finset (Fin 6))).card = 3 := by decide
    have heq : I ∩ ({0, 1, 2} : Finset (Fin 6)) = ({0, 1, 2} : Finset (Fin 6)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hge)
    have h0mem : (0 : Fin 6) ∈ I := by
      have hmem : (0 : Fin 6) ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)) := by rw [heq]; decide
      exact (Finset.mem_inter.mp hmem).1
    have h1mem : (1 : Fin 6) ∈ I := by
      have hmem : (1 : Fin 6) ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)) := by rw [heq]; decide
      exact (Finset.mem_inter.mp hmem).1
    exact h01 ⟨h0mem, h1mem⟩
  have hcard1 : (I ∩ ({3, 4, 5} : Finset (Fin 6))).card ≤ 2 := by
    by_contra h
    push_neg at h
    have hge : 3 ≤ (I ∩ ({3, 4, 5} : Finset (Fin 6))).card := by omega
    have hsub : I ∩ ({3, 4, 5} : Finset (Fin 6)) ⊆ ({3, 4, 5} : Finset (Fin 6)) := Finset.inter_subset_right
    have hcard3 : (({3, 4, 5} : Finset (Fin 6))).card = 3 := by decide
    have heq : I ∩ ({3, 4, 5} : Finset (Fin 6)) = ({3, 4, 5} : Finset (Fin 6)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hge)
    have h3mem : (3 : Fin 6) ∈ I := by
      have hmem : (3 : Fin 6) ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)) := by rw [heq]; decide
      exact (Finset.mem_inter.mp hmem).1
    have h4mem : (4 : Fin 6) ∈ I := by
      have hmem : (4 : Fin 6) ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)) := by rw [heq]; decide
      exact (Finset.mem_inter.mp hmem).1
    exact h34 ⟨h3mem, h4mem⟩
  have hS0bound : (∑ i ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2)
      ≤ 2 * (y 0 ^ 2 / 4) := by
    have hcongr : (∑ i ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2)
        = (I ∩ ({0, 1, 2} : Finset (Fin 6))).card • (y 0 ^ 2 / 4) := by
      rw [Finset.sum_congr rfl (fun i hi => hFS0 i (Finset.mem_inter.mp hi).2), Finset.sum_const]
    rw [hcongr, nsmul_eq_mul]
    have hc : ((I ∩ ({0, 1, 2} : Finset (Fin 6))).card : ℝ) ≤ 2 := by exact_mod_cast hcard0
    have hpos : (0 : ℝ) ≤ y 0 ^ 2 / 4 := by positivity
    exact mul_le_mul_of_nonneg_right hc hpos
  have hS1bound : (∑ i ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2)
      ≤ 2 * ((y 1 + y 2) ^ 2 / 4) := by
    have hcongr : (∑ i ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2)
        = (I ∩ ({3, 4, 5} : Finset (Fin 6))).card • ((y 1 + y 2) ^ 2 / 4) := by
      rw [Finset.sum_congr rfl (fun i hi => hFS1 i (Finset.mem_inter.mp hi).2), Finset.sum_const]
    rw [hcongr, nsmul_eq_mul]
    have hc : ((I ∩ ({3, 4, 5} : Finset (Fin 6))).card : ℝ) ≤ 2 := by exact_mod_cast hcard1
    have hpos : (0 : ℝ) ≤ (y 1 + y 2) ^ 2 / 4 := by positivity
    exact mul_le_mul_of_nonneg_right hc hpos
  have hstar : (∑ i : ↥I, (∑ j : ↥J, W i j * x j) ^ 2)
      = ∑ i ∈ I, (∑ j : ↥J, W i j * x j) ^ 2 := by
    rw [Finset.univ_eq_attach I]
    exact Finset.sum_attach I (fun i : Fin 6 => (∑ j : ↥J, W i j * x j) ^ 2)
  have hdisj : Disjoint (I ∩ ({0, 1, 2} : Finset (Fin 6))) (I ∩ ({3, 4, 5} : Finset (Fin 6))) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi hi2
    obtain ⟨-, h0⟩ := hi
    obtain ⟨-, h1⟩ := hi2
    rcases h0 with rfl | rfl | rfl <;> (rcases h1 with h | h | h <;> exact absurd h (by decide))
  have hunion : I ∩ ({0, 1, 2} : Finset (Fin 6)) ∪ I ∩ ({3, 4, 5} : Finset (Fin 6)) = I := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      have hmem : i ∈ ({0, 1, 2} : Finset (Fin 6)) ∪ ({3, 4, 5} : Finset (Fin 6)) := by
        rw [show (({0, 1, 2} : Finset (Fin 6)) ∪ {3, 4, 5}) = Finset.univ from by decide]
        exact Finset.mem_univ i
      rcases Finset.mem_union.mp hmem with hm | hm
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr ⟨h, hm⟩
  have hsplit : (∑ i ∈ I, (∑ j : ↥J, W i j * x j) ^ 2)
      = ∑ i ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2
      + ∑ i ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2 := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
  have hy2e : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    rw [← hy2, Fin.sum_univ_three]
  calc (∑ i : ↥I, (∑ j : ↥J, W i j * x j) ^ 2)
      = ∑ i ∈ I, (∑ j : ↥J, W i j * x j) ^ 2 := hstar
    _ = ∑ i ∈ I ∩ ({0, 1, 2} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2
        + ∑ i ∈ I ∩ ({3, 4, 5} : Finset (Fin 6)), (∑ j : ↥J, W i j * x j) ^ 2 := hsplit
    _ ≤ 2 * (y 0 ^ 2 / 4) + 2 * ((y 1 + y 2) ^ 2 / 4) := add_le_add hS0bound hS1bound
    _ ≤ 1 / 2 := by
      have h1 := hy2e
      have h2 := hy12
      nlinarith [h1, h2]





  /- @proof-region region.target-node.session.726edb4d620629e7 end -/

end Statlib.Imported

