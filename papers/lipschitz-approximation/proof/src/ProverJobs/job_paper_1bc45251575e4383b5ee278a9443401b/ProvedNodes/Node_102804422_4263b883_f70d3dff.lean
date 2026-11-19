import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_1693713774_051f48f1_1a310fd7
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_2657459391_a23b5837_de975bf2
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_3020702434_45eda6f6_d1f3c0f1
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_3414639992_143d9355_bdd07965
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_626511147_34be244a_4af8b131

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
theorem statopia_math_node_102804422_4263b883 : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := hj j
    let m : ℝ := mjk j k
    let ap : ℝ := coeffPlus a
    let am : ℝ := coeffMinus a
    let V1 : Matrix (Fin 5) (Fin 4) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0],
          ![0, 1, 0, 0],
          ![0, 0, 1, 0],
          ![0, 0, 0, 1],
          ![0, 0, 0, -1]]
    let b1 : Fin 5 → ℝ := ![0, 0, 0, -m, m]
    let R1 : Matrix (Fin 6) (Fin 5) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, -ap, -ap],
          ![0, 0, 0, -am, -am],
          ![0, 0, 0, 1, -1]]
    let c1 : Fin 6 → ℝ := ![0, 0, 0, ap * h / 2, am * h / 2, m]
    let V2 : Matrix (Fin 10) (Fin 6) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
          ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
          ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
          ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 1]]
    let b2 : Fin 10 → ℝ := 0
    let beta : Fin 10 → ℝ := V2.mulVec c1 + b2
    let B : ℝ := splitNorm (admissibleSet (V2 * R1) beta) (admissibleSet V1 b1) (V2 * R1)
    0 ≤ B ∧ B ≤ Real.sqrt (1 + a ^ 2) := by
  /- @proof-region region.target-node.session.bc0e0c9e71e83d52 begin -/
  intro j k a
  dsimp only
  set V1 : Matrix (Fin 5) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]]
    with hV1
  set b1 : Fin 5 → ℝ := ![0, 0, 0, -(mjk j k), mjk j k] with hb1
  set R1 : Matrix (Fin 6) (Fin 5) ℝ :=
    Matrix.of
      ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
        ![0, 0, 0, -(coeffPlus a), -(coeffPlus a)],
        ![0, 0, 0, -(coeffMinus a), -(coeffMinus a)], ![0, 0, 0, 1, -1]]
    with hR1
  set c1 : Fin 6 → ℝ :=
    ![0, 0, 0, coeffPlus a * hj j / 2, coeffMinus a * hj j / 2, mjk j k] with hc1
  set V2 : Matrix (Fin 10) (Fin 6) ℝ :=
    Matrix.of
      ![![1, 0, 0, 0, 0, 0],
        ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0, 0],
        ![0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0, 0],
        ![0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0, 0],
        ![0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0, 0],
        ![0, 0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0],
        ![0, 0, -(1 / Real.sqrt 2), 0, -(1 / Real.sqrt 2), 0],
        ![0, 0, 1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2), 0],
        ![0, 0, -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 0],
        ![0, 0, 0, 0, 0, 1]]
    with hV2
  set b2 : Fin 10 → ℝ := 0 with hb2
  set beta : Fin 10 → ℝ := V2.mulVec c1 + b2 with hbeta
  have hnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (A : Matrix ι κ ℝ), 0 ≤ matOpNorm A := by
    intro ι κ _ _ _ A
    unfold matOpNorm
    exact norm_nonneg _
  have key_le : ∀ (s : Finset ℝ) (γ : ℝ), 0 ≤ γ → (∀ x ∈ s, x ≤ γ) → s.max.getD 0 ≤ γ := by
    intro s γ hγ hs
    have hmem := Finset.max_mem_insert_bot_image_coe s
    rcases Finset.mem_insert.mp hmem with hbot | himg
    · rw [hbot]
      simpa using hγ
    · obtain ⟨x, hxmem, hx⟩ := Finset.mem_image.mp himg
      rw [← hx]
      simpa using hs x hxmem
  have key_nn : ∀ (s : Finset ℝ), (∀ x ∈ s, 0 ≤ x) → 0 ≤ s.max.getD 0 := by
    intro s hs
    have hmem := Finset.max_mem_insert_bot_image_coe s
    rcases Finset.mem_insert.mp hmem with hbot | himg
    · rw [hbot]
      exact le_refl 0
    · obtain ⟨x, hxmem, hx⟩ := Finset.mem_image.mp himg
      rw [← hx]
      simpa using hs x hxmem
  have hγ0 : 0 ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_nonneg _
  have hrow : ∀ I : Finset (Fin 10), I ∈ admissibleSet (V2 * R1) beta →
      matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l))
        ≤ 1 := by
    intro I hI
    have hs := statopia_math_node_626511147_34be244a j k a I hI
    refine statopia_math_node_2657459391_a23b5837
      (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)) ?_ ?_
    · rintro ⟨i, hi⟩ ⟨i', hi'⟩ hne
      show (∑ l : Fin 6, V2 i l * V2 i' l) = 0
      exact hs.2.1 i hi i' hi' (fun h => hne (Subtype.ext h))
    · rintro ⟨i, hi⟩
      have h1 : Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) = 1 := hs.2.2 i hi
      show Real.sqrt (∑ l : Fin 6, (V2 i l) ^ 2) ≤ 1
      exact le_of_eq h1
  have hcol : ∀ J : Finset (Fin 5), J ∈ admissibleSet V1 b1 →
      matOpNorm (R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)))
        ≤ Real.sqrt (1 + a ^ 2) := by
    intro J hJ
    have hnot : ¬ ((3 : Fin 5) ∈ J ∧ (4 : Fin 5) ∈ J) := by
      rintro ⟨h3, h4⟩
      have hadm : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → (V1 i, b1 i) ≠ -(V1 i', b1 i') := by
        have h := hJ
        simp only [admissibleSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and] at h
        exact h
      have hV : V1 (3 : Fin 5) = -(V1 (4 : Fin 5)) := by
        funext l
        fin_cases l <;> simp [hV1, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_succ]
      have hb : b1 (3 : Fin 5) = -(b1 (4 : Fin 5)) := by
        simp [hb1, Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hpair : (V1 (3 : Fin 5), b1 (3 : Fin 5)) = -(V1 (4 : Fin 5), b1 (4 : Fin 5)) := by
        rw [hV, hb]
        rfl
      exact absurd hpair (hadm 3 h3 4 h4 (by decide))
    refine statopia_math_node_3020702434_45eda6f6
      (R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)))
      (Real.sqrt (1 + a ^ 2)) (Real.sqrt_nonneg _) ?_ ?_
    · rintro ⟨j, hj⟩ ⟨j', hj'⟩ hne
      have hne' : j ≠ j' := fun h => hne (Subtype.ext h)
      show (∑ i : Fin 6, R1 i j * R1 i j') = 0
      fin_cases j
      · fin_cases j'
        · exact absurd rfl hne'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
      · fin_cases j'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · exact absurd rfl hne'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
      · fin_cases j'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · exact absurd rfl hne'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
      · fin_cases j'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · exact absurd rfl hne'
        · exact absurd hj' (fun h4 => hnot ⟨hj, h4⟩)
      · fin_cases j'
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        · exact absurd hj (fun h4 => hnot ⟨hj', h4⟩)
        · exact absurd rfl hne'
    · rintro ⟨j, hj⟩
      show Real.sqrt (∑ i : Fin 6, (R1 i j) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
      fin_cases j
      · show Real.sqrt (∑ i : Fin 6, (R1 i (0 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
        refine Real.sqrt_le_sqrt ?_
        simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        nlinarith [sq_nonneg a]
      · show Real.sqrt (∑ i : Fin 6, (R1 i (1 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
        refine Real.sqrt_le_sqrt ?_
        simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        nlinarith [sq_nonneg a]
      · show Real.sqrt (∑ i : Fin 6, (R1 i (2 : Fin 5)) ^ 2) ≤ Real.sqrt (1 + a ^ 2)
        refine Real.sqrt_le_sqrt ?_
        simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero]
        nlinarith [sq_nonneg a]
      · have hC := (statopia_math_node_3414639992_143d9355).2.2.1 a
        have hsum : (∑ i : Fin 6, (R1 i (3 : Fin 5)) ^ 2) = 1 + a ^ 2 := by
          simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_succ]
          nlinarith [hC.2.2.2.2]
        exact Real.sqrt_le_sqrt (le_of_eq hsum)
      · have hC := (statopia_math_node_3414639992_143d9355).2.2.1 a
        have hsum : (∑ i : Fin 6, (R1 i (4 : Fin 5)) ^ 2) = 1 + a ^ 2 := by
          simp [hR1, Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_succ]
          nlinarith [hC.2.2.2.2]
        exact Real.sqrt_le_sqrt (le_of_eq hsum)
  have hfam : ∀ p ∈ (admissibleSet (V2 * R1) beta).product (admissibleSet V1 b1),
      matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
        (fun j : {j // j ∈ p.2} => (j : Fin 5))) ≤ Real.sqrt (1 + a ^ 2) := by
    rintro ⟨I, J⟩ hp
    obtain ⟨hI, hJ⟩ : I ∈ admissibleSet (V2 * R1) beta ∧ J ∈ admissibleSet V1 b1 := by
      simpa using hp
    have hfac : (V2 * R1).submatrix (fun i : {i // i ∈ I} => (i : Fin 10))
        (fun j : {j // j ∈ J} => (j : Fin 5))
        = V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)
          * R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5)) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.submatrix]
    calc matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ I} => (i : Fin 10))
          (fun j : {j // j ∈ J} => (j : Fin 5)))
        = matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l)
            * R1.submatrix (fun l : Fin 6 => l) (fun j : {j // j ∈ J} => (j : Fin 5))) := by
          rw [hfac]
      _ ≤ matOpNorm (V2.submatrix (fun i : {i // i ∈ I} => (i : Fin 10)) (fun l : Fin 6 => l))
            * matOpNorm (R1.submatrix (fun l : Fin 6 => l)
              (fun j : {j // j ∈ J} => (j : Fin 5))) :=
          statopia_math_node_1693713774_051f48f1 _ _
      _ ≤ 1 * Real.sqrt (1 + a ^ 2) :=
          mul_le_mul (hrow I hI) (hcol J hJ) (hnn _) zero_le_one
      _ = Real.sqrt (1 + a ^ 2) := by rw [one_mul]
  have himg_le : ∀ x ∈ ((admissibleSet (V2 * R1) beta).product (admissibleSet V1 b1)).image
      (fun p => matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
        (fun j : {j // j ∈ p.2} => (j : Fin 5)))), x ≤ Real.sqrt (1 + a ^ 2) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hfam p hp
  have himg_nn : ∀ x ∈ ((admissibleSet (V2 * R1) beta).product (admissibleSet V1 b1)).image
      (fun p => matOpNorm ((V2 * R1).submatrix (fun i : {i // i ∈ p.1} => (i : Fin 10))
        (fun j : {j // j ∈ p.2} => (j : Fin 5)))), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hnn _
  exact ⟨key_nn _ himg_nn, key_le _ _ hγ0 himg_le⟩
  /- @proof-region region.target-node.session.bc0e0c9e71e83d52 end -/

end Statlib.Imported

