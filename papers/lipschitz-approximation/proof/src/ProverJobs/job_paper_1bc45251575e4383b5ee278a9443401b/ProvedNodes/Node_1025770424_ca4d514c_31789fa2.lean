import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.ProvedNodes.Node_2657459391_a23b5837_de975bf2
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
theorem statopia_math_node_1025770424_ca4d514c : ∀ (j k : ℕ) (a : ℝ),
    let h : ℝ := hj j
    let m : ℝ := mjk j k
    let ap : ℝ := coeffPlus a
    let am : ℝ := coeffMinus a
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
    let W2 : Matrix (Fin 4) (Fin 10) ℝ :=
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
            0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
            1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
    0 ≤ splitNorm (endSet 4) (admissibleSet (V2 * R1) beta) W2 ∧
      splitNorm (endSet 4) (admissibleSet (V2 * R1) beta) W2 ≤ 1 := by
  /- @proof-region region.target-node.session.a8190bb56b0c0cf9 begin -/
  intro j k a
  simp only [splitNorm, endSet]
  have key_norm : ∀ (J : Finset (Fin 10)),
      ¬ ((1 : Fin 10) ∈ J ∧ (2 : Fin 10) ∈ J) → ¬ ((3 : Fin 10) ∈ J ∧ (4 : Fin 10) ∈ J) →
      ¬ ((5 : Fin 10) ∈ J ∧ (6 : Fin 10) ∈ J) → ¬ ((7 : Fin 10) ∈ J ∧ (8 : Fin 10) ∈ J) →
      matOpNorm (((Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
            0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
            1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]])).submatrix
          (fun i : {i : Fin 4 // i ∈ Finset.univ} => (i : Fin 4))
          (fun j : {j : Fin 10 // j ∈ J} => (j : Fin 10))) ≤ 1 := by
    intro J h1 h2 h3 h4
    refine statopia_math_node_2657459391_a23b5837 _ ?_ ?_
    · intro i i' hne
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨a, ha⟩ := i
      obtain ⟨b, hb⟩ := i'
      obtain ⟨c, hc⟩ := j
      have hab : a ≠ b := fun h => hne (Subtype.ext h)
      simp only [Matrix.submatrix_apply]
      fin_cases a <;> fin_cases b <;> first
        | (exfalso; exact hab rfl)
        | (fin_cases c <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
            Matrix.head_cons])
    · intro i
      set W : Matrix (Fin 4) (Fin 10) ℝ := Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2,
            0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 1 / Real.sqrt 2,
            1 / Real.sqrt 2, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]] with hW
      have hconv : ∀ (g : Fin 10 → ℝ),
          (∑ j : {j : Fin 10 // j ∈ J}, g ↑j) = ∑ j ∈ J, g j := by
        intro g
        rw [Finset.univ_eq_attach J]
        exact Finset.sum_attach J g
      have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      have hrow_bound : ∀ (r : Fin 4),
          ¬ ((1 : Fin 10) ∈ J ∧ (2 : Fin 10) ∈ J) → ¬ ((3 : Fin 10) ∈ J ∧ (4 : Fin 10) ∈ J) →
          ¬ ((5 : Fin 10) ∈ J ∧ (6 : Fin 10) ∈ J) → ¬ ((7 : Fin 10) ∈ J ∧ (8 : Fin 10) ∈ J) →
          (∑ j ∈ J, (W r j) ^ 2) ≤ 1 := by
        intro r h1' h2' h3' h4'
        fin_cases r
        · change (∑ j ∈ J, (W (0 : Fin 4) j) ^ 2) ≤ 1
          have hpt : ∀ j : Fin 10, (W (0 : Fin 4) j) ^ 2 = if (0 : Fin 10) = j then 1 else 0 := by
            intro j
            fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero]
          rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
          have hb : (∑ j ∈ J, (if (0 : Fin 10) = j then (1:ℝ) else 0))
              = if (0 : Fin 10) ∈ J then 1 else 0 := by
            simpa using Finset.sum_boole_mul J (fun _ => (1:ℝ)) (0 : Fin 10)
          rw [hb]
          by_cases h0 : (0 : Fin 10) ∈ J <;> simp [h0]
        · change (∑ j ∈ J, (W (1 : Fin 4) j) ^ 2) ≤ 1
          have hpt : ∀ j : Fin 10, (W (1 : Fin 4) j) ^ 2
              = (1/2) * (if j ∈ ({1,2} : Finset (Fin 10)) then 1 else 0)
                + (1/2) * (if j ∈ ({3,4} : Finset (Fin 10)) then 1 else 0) := by
            intro j
            fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.head_cons, hsq]
          rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_boole, Finset.sum_boole]
          have hc12 : (J.filter (fun j => j ∈ ({1,2} : Finset (Fin 10)))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
            obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
            · rw [ha, hb]
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h1' ⟨haJ, hbJ⟩
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h1' ⟨hbJ, haJ⟩
            · rw [ha, hb]
          have hc34 : (J.filter (fun j => j ∈ ({3,4} : Finset (Fin 10)))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
            obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
            · rw [ha, hb]
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h2' ⟨haJ, hbJ⟩
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h2' ⟨hbJ, haJ⟩
            · rw [ha, hb]
          have h12 : ((J.filter (fun j => j ∈ ({1,2} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
            exact_mod_cast hc12
          have h34 : ((J.filter (fun j => j ∈ ({3,4} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
            exact_mod_cast hc34
          nlinarith [h12, h34]
        · change (∑ j ∈ J, (W (2 : Fin 4) j) ^ 2) ≤ 1
          have hpt : ∀ j : Fin 10, (W (2 : Fin 4) j) ^ 2
              = (1/2) * (if j ∈ ({5,6} : Finset (Fin 10)) then 1 else 0)
                + (1/2) * (if j ∈ ({7,8} : Finset (Fin 10)) then 1 else 0) := by
            intro j
            fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_succ, Matrix.head_cons, hsq]
          rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_boole, Finset.sum_boole]
          have hc56 : (J.filter (fun j => j ∈ ({5,6} : Finset (Fin 10)))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
            obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
            · rw [ha, hb]
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h3' ⟨haJ, hbJ⟩
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h3' ⟨hbJ, haJ⟩
            · rw [ha, hb]
          have hc78 : (J.filter (fun j => j ∈ ({7,8} : Finset (Fin 10)))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
            obtain ⟨haJ, ha | ha⟩ := ha <;> obtain ⟨hbJ, hb | hb⟩ := hb
            · rw [ha, hb]
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h4' ⟨haJ, hbJ⟩
            · exfalso; rw [ha] at haJ; rw [hb] at hbJ; exact h4' ⟨hbJ, haJ⟩
            · rw [ha, hb]
          have h56 : ((J.filter (fun j => j ∈ ({5,6} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
            exact_mod_cast hc56
          have h78 : ((J.filter (fun j => j ∈ ({7,8} : Finset (Fin 10)))).card : ℝ) ≤ 1 := by
            exact_mod_cast hc78
          nlinarith [h56, h78]
        · change (∑ j ∈ J, (W (3 : Fin 4) j) ^ 2) ≤ 1
          have hpt : ∀ j : Fin 10, (W (3 : Fin 4) j) ^ 2 = if (9 : Fin 10) = j then 1 else 0 := by
            intro j
            fin_cases j <;> simp [hW, Matrix.of_apply, Matrix.cons_val_zero]
          rw [Finset.sum_congr (rfl : J = J) (fun j _ => hpt j)]
          have hb : (∑ j ∈ J, (if (9 : Fin 10) = j then (1:ℝ) else 0))
              = if (9 : Fin 10) ∈ J then 1 else 0 := by
            simpa using Finset.sum_boole_mul J (fun _ => (1:ℝ)) (9 : Fin 10)
          rw [hb]
          by_cases h9 : (9 : Fin 10) ∈ J <;> simp [h9]
      simp only [Matrix.submatrix_apply]
      rw [hconv (fun b => (W (↑i) b) ^ 2)]
      have hb := hrow_bound (↑i) h1 h2 h3 h4
      have hX0 : 0 ≤ ∑ j ∈ J, (W (↑i) j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg (W (↑i) j))
      nlinarith [Real.sq_sqrt hX0, Real.sqrt_nonneg (∑ j ∈ J, (W (↑i) j) ^ 2), hb]
  have max_getD_le : ∀ (s : Finset ℝ), (∀ y ∈ s, y ≤ 1) → s.max.getD 0 ≤ 1 := by
    intro s h1
    classical
    have hmem := Finset.max_mem_insert_bot_image_coe s
    rw [Finset.mem_insert] at hmem
    rcases hmem with hbot | himg
    · rw [hbot]; exact zero_le_one
    · rw [Finset.mem_image] at himg
      obtain ⟨y, hy, hyeq⟩ := himg
      rw [← hyeq]
      exact h1 y hy
  have max_getD_nonneg : ∀ (s : Finset ℝ), (∀ y ∈ s, 0 ≤ y) → 0 ≤ s.max.getD 0 := by
    intro s h0
    classical
    have hmem := Finset.max_mem_insert_bot_image_coe s
    rw [Finset.mem_insert] at hmem
    rcases hmem with hbot | himg
    · rw [hbot]; exact le_refl 0
    · rw [Finset.mem_image] at himg
      obtain ⟨y, hy, hyeq⟩ := himg
      rw [← hyeq]
      exact h0 y hy
  refine ⟨?_, ?_⟩
  · refine max_getD_nonneg _ ?_
    intro y hy
    obtain ⟨p, hp, hfeq⟩ := Finset.mem_image.mp hy
    rw [← hfeq]
    exact norm_nonneg _
  · refine max_getD_le _ ?_
    intro y hy
    obtain ⟨⟨I, Jv⟩, hp, hfeq⟩ := Finset.mem_image.mp hy
    rw [← hfeq]
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hI : I = Finset.univ := Finset.mem_singleton.mp hp1
    subst hI
    obtain ⟨h1, h2, h3, h4⟩ := (statopia_math_node_626511147_34be244a j k a Jv hp2).1
    exact key_norm Jv h1 h2 h3 h4
  /- @proof-region region.target-node.session.a8190bb56b0c0cf9 end -/

end Statlib.Imported

