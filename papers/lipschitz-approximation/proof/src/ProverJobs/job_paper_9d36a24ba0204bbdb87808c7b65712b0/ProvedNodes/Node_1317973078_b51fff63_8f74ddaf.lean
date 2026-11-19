import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1751651382_6c1196c1_76f1fbbd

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
theorem statopia_math_node_1317973078_b51fff63 : ∀ (ns d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
    (I0 : Finset (Finset (Fin (ns + d)))) (I0' : Finset (Finset (Fin d)))
    (hH2 : ∀ J ∈ I0,
      (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
        (fun c => (⟨(c.1 : ℕ) - ns, by
          have hc : (c.1 : ℕ) < ns + d := c.1.isLt
          have h1 : ns ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
          omega⟩ : Fin d)) ∈ I0')
    (I : Finset (Fin ns)) (J : Finset (Fin (ns + d))) (hJ : J ∈ I0) (x : ↥J → ℝ),
    let Mp : Matrix (Fin ns) (Fin (ns + d)) ℝ :=
      Matrix.of (fun (r : Fin ns) (c : Fin (ns + d)) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if (r : ℕ) = 0 then
          W 0 ⟨(c : ℕ) - ns, by
            have hc : (c : ℕ) < ns + d := c.isLt
            omega⟩
        else 0)
    ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2
      ≤ (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) * ∑ j : ↥J, (x j) ^ 2 := by
  /- @proof-region region.target-node.session.168d7c9060160b10 begin -/
  classical
  intro ns d W b I0 I0' hH2 I J hJ x
  let Mp : Matrix (Fin ns) (Fin (ns + d)) ℝ :=
    Matrix.of (fun (r : Fin ns) (c : Fin (ns + d)) =>
      if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
      else if (r : ℕ) = 0 then
        W 0 (⟨(c : ℕ) - ns, by
          have hc : (c : ℕ) < ns + d := c.isLt
          omega⟩ : Fin d)
      else 0)
  change ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2 ≤
    (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) * ∑ j : ↥J, (x j) ^ 2
  let P : ℝ := ∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) < ns then (x j) ^ 2 else 0)
  let Xh : ℝ := ∑ j : ↥J, (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0)
  let W2 : ℝ := ∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
    (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
      have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
      omega⟩ : Fin d)) else 0) ^ 2
  have hPX : P + Xh = ∑ j : ↥J, (x j) ^ 2 := by
    have e1 : P = ∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) < ns then (x j) ^ 2 else 0) := rfl
    have e2 : Xh = ∑ j : ↥J, (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0) := rfl
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : ((↑j : Fin (ns + d)) : ℕ) < ns
    · simp [hj]
    · simp [hj]
  have hPX_nonneg : 0 ≤ P + Xh := by
    rw [hPX]; exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hrowsum : ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2
      ≤ (1 + W2) * P + (1 + W2) * Xh := by
    let B : ↥I → ℝ := fun i => ∑ j : ↥J,
      (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0)
    let H : ↥I → ℝ := fun i => ∑ j : ↥J,
      (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
        (if ((↑i : Fin ns) : ℕ) = 0 then
          (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
            have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
            omega⟩ : Fin d)) else 0) * x j else 0)
    have hsplit : ∀ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) = B i + H i := by
      intro i
      have hB' : B i = ∑ j : ↥J,
          (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0) := rfl
      have hH' : H i = ∑ j : ↥J,
          (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
            (if ((↑i : Fin ns) : ℕ) = 0 then
              (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
                have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
                omega⟩ : Fin d)) else 0) * x j else 0) := rfl
      rw [hB', hH', ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hMp : Mp (↑i) (↑j) = (if h : ((↑j : Fin (ns + d)) : ℕ) < ns then
            (if ((↑i : Fin ns) : ℕ) = ((↑j : Fin (ns + d)) : ℕ) then (1 : ℝ) else 0)
          else if ((↑i : Fin ns) : ℕ) = 0 then
            (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
              have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
              omega⟩ : Fin d))
          else 0) := rfl
      rw [hMp]
      by_cases hc : ((↑j : Fin (ns + d)) : ℕ) < ns
      · rw [dif_pos hc, dif_neg (fun h => h hc), add_zero]
        by_cases he : ((↑i : Fin ns) : ℕ) = ((↑j : Fin (ns + d)) : ℕ)
        · rw [if_pos he, if_pos he.symm, one_mul]
        · rw [if_neg he, if_neg (fun h => he h.symm), zero_mul]
      · rw [dif_neg hc, dif_pos hc]
        have hne : ((↑i : Fin ns) : ℕ) ≠ ((↑j : Fin (ns + d)) : ℕ) := by
          have hi : ((↑i : Fin ns) : ℕ) < ns := (↑i : Fin ns).isLt
          omega
        have hz : (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0) = 0 := by
          rw [if_neg (fun h => hne h.symm)]
        rw [hz, zero_add]
    have hstep1 : ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2
        = ∑ i : ↥I, (B i + H i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hsplit i]
    have hExpand : ∑ i : ↥I, (B i + H i) ^ 2
        = (∑ i : ↥I, (B i) ^ 2) + 2 * (∑ i : ↥I, B i * H i) + ∑ i : ↥I, (H i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hP_nonneg : 0 ≤ P := by
      have hPe : P = ∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) < ns then (x j) ^ 2 else 0) := rfl
      rw [hPe]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    have hXh_nonneg : 0 ≤ Xh := by
      have hXe : Xh = ∑ j : ↥J, (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0) := rfl
      rw [hXe]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    have hW2_nonneg : 0 ≤ W2 := by
      have hWe : W2 = ∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
        (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
          have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
          omega⟩ : Fin d)) else 0) ^ 2 := rfl
      rw [hWe]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hcardJ : ∀ v : ℕ, (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = v then (1 : ℝ) else 0)) ≤ 1 := by
      intro v
      rw [Finset.sum_boole (fun j : ↥J => ((↑j : Fin (ns + d)) : ℕ) = v) (Finset.univ)]
      have hc : (Finset.filter (fun j : ↥J => ((↑j : Fin (ns + d)) : ℕ) = v) Finset.univ).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Subtype.ext (Fin.ext (by omega))
      exact_mod_cast hc
    have hcardI : ∀ v : ℕ, (∑ i : ↥I, (if ((↑i : Fin ns) : ℕ) = v then (1 : ℝ) else 0)) ≤ 1 := by
      intro v
      rw [Finset.sum_boole (fun i : ↥I => ((↑i : Fin ns) : ℕ) = v) (Finset.univ)]
      have hc : (Finset.filter (fun i : ↥I => ((↑i : Fin ns) : ℕ) = v) Finset.univ).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Subtype.ext (Fin.ext (by omega))
      exact_mod_cast hc
    have hB : ∑ i : ↥I, (B i) ^ 2 ≤ P := by
      have hrow : ∀ i : ↥I, (B i) ^ 2
          ≤ ∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0) := by
        intro i
        have hBe : B i = ∑ j : ↥J,
            (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0) := rfl
        rw [hBe]
        have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := (Finset.univ : Finset ↥J))
          (r := fun j : ↥J => (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0))
          (f := fun j : ↥J => (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (1 : ℝ) else 0))
          (g := fun j : ↥J => (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0))
          (fun j _ => by by_cases hh : ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) <;> simp [hh])
          (fun j _ => by
            by_cases hh : ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) <;> simp [hh] <;> positivity)
          (fun j _ => by by_cases hh : ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) <;> simp [hh])
        have hgnn : 0 ≤ ∑ j : ↥J,
            (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0) :=
          Finset.sum_nonneg (fun j _ => by
            by_cases hh : ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) <;> simp [hh] <;> positivity)
        calc (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then x j else 0)) ^ 2
            ≤ (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (1 : ℝ) else 0))
                * (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0)) := hcs
          _ ≤ 1 * (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0)) :=
              mul_le_mul_of_nonneg_right (hcardJ ((↑i : Fin ns) : ℕ)) hgnn
          _ = (∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0)) := by
              rw [one_mul]
      have hPe : P = ∑ j : ↥J, (if ((↑j : Fin (ns + d)) : ℕ) < ns then (x j) ^ 2 else 0) := rfl
      rw [hPe]
      refine le_trans (Finset.sum_le_sum (fun i _ => hrow i)) ?_
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : ((↑j : Fin (ns + d)) : ℕ) < ns
      · rw [if_pos hj]
        have hmul : (∑ i : ↥I,
              (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0))
            = (x j) ^ 2 * (∑ i : ↥I,
              (if ((↑i : Fin ns) : ℕ) = ((↑j : Fin (ns + d)) : ℕ) then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ)
          · rw [if_pos hi, if_pos hi.symm, mul_one]
          · rw [if_neg hi, if_neg (fun h => hi h.symm), mul_zero]
        rw [hmul]
        nlinarith [hcardI ((↑j : Fin (ns + d)) : ℕ), sq_nonneg (x j)]
      · rw [if_neg hj]
        have hz : ∀ i : ↥I,
            (if ((↑j : Fin (ns + d)) : ℕ) = ((↑i : Fin ns) : ℕ) then (x j) ^ 2 else 0) = 0 := by
          intro i
          have hine : ((↑j : Fin (ns + d)) : ℕ) ≠ ((↑i : Fin ns) : ℕ) := by
            have hi := (↑i : Fin ns).isLt
            omega
          rw [if_neg hine]
        rw [Finset.sum_eq_zero (fun i _ => hz i)]
    have hH : ∑ i : ↥I, (H i) ^ 2 ≤ W2 * Xh := by
      let wd : ↥J → ℝ := fun j =>
        (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
          (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
            have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
            omega⟩ : Fin d)) else 0)
      have hwd : ∀ j : ↥J, wd j = (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
          (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
            have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
            omega⟩ : Fin d)) else 0) := fun j => rfl
      let Ht : ℝ := ∑ j : ↥J, wd j * x j
      have hHtd : Ht = ∑ j : ↥J, wd j * x j := rfl
      have hW2d : W2 = ∑ j : ↥J, (wd j) ^ 2 := rfl
      have hXhd : Xh = ∑ j : ↥J, (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0) := rfl
      have hHt2 : 0 ≤ Ht ^ 2 := sq_nonneg Ht
      have hCS : Ht ^ 2 ≤ W2 * Xh := by
        have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := (Finset.univ : Finset ↥J))
          (r := fun j : ↥J => wd j * x j)
          (f := fun j : ↥J => (wd j) ^ 2)
          (g := fun j : ↥J => (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0))
          (fun j _ => sq_nonneg (wd j))
          (fun j _ => by
            show 0 ≤ (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0)
            split_ifs <;> positivity)
          (fun j _ => by
            show (wd j * x j) ^ 2 = (wd j) ^ 2
              * (if ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then (x j) ^ 2 else 0)
            by_cases hh : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns)
            · rw [hwd j, dif_pos hh, if_pos hh]; ring
            · rw [hwd j, dif_neg hh, if_neg hh]; ring)
        rw [hW2d, hXhd]
        exact hcs
      have hHi : ∀ i : ↥I, H i = (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0) * Ht := by
        intro i
        have hHe : H i = ∑ j : ↥J,
            (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
              (if ((↑i : Fin ns) : ℕ) = 0 then
                (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
                  have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
                  omega⟩ : Fin d)) else 0) * x j else 0) := rfl
        rw [hHe, hHtd, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        show (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
            (if ((↑i : Fin ns) : ℕ) = 0 then
              (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
                have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
                omega⟩ : Fin d)) else 0) * x j else 0)
          = (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0) * (wd j * x j)
        rw [hwd j]
        by_cases hh : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns)
        · rw [dif_pos hh, dif_pos hh]
          by_cases hv : ((↑i : Fin ns) : ℕ) = 0
          · rw [if_pos hv, if_pos hv]; ring
          · rw [if_neg hv, if_neg hv]; ring
        · rw [dif_neg hh, dif_neg hh, zero_mul, mul_zero]
      have hstepH : ∑ i : ↥I, (H i) ^ 2
          = (∑ i : ↥I, (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0)) * Ht ^ 2 := by
        have key : (∑ i : ↥I, (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0)) * Ht ^ 2
            = ∑ i : ↥I, (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0) * Ht ^ 2 := by
          rw [mul_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [key]
        apply Finset.sum_congr rfl
        intro i _
        rw [hHi i]
        by_cases hv : ((↑i : Fin ns) : ℕ) = 0 <;> simp [hv]
      calc ∑ i : ↥I, (H i) ^ 2
          = (∑ i : ↥I, (if ((↑i : Fin ns) : ℕ) = 0 then (1 : ℝ) else 0)) * Ht ^ 2 := hstepH
        _ ≤ Ht ^ 2 := by
            have hc0 := hcardI 0
            have hmul := mul_le_mul_of_nonneg_right hc0 hHt2
            linarith [hmul]
        _ ≤ W2 * Xh := hCS
    have hcross : 2 * (∑ i : ↥I, B i * H i) ≤ W2 * P + Xh := by
      have h1 : ∑ i : ↥I, B i * H i
          ≤ Real.sqrt (∑ i : ↥I, (B i) ^ 2) * Real.sqrt (∑ i : ↥I, (H i) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ B H
      have h2 : Real.sqrt (∑ i : ↥I, (B i) ^ 2) * Real.sqrt (∑ i : ↥I, (H i) ^ 2)
          ≤ Real.sqrt P * Real.sqrt (W2 * Xh) :=
        mul_le_mul (Real.sqrt_le_sqrt hB) (Real.sqrt_le_sqrt hH)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : 2 * (Real.sqrt P * Real.sqrt (W2 * Xh)) ≤ W2 * P + Xh := by
        have hWX : 0 ≤ W2 * Xh := mul_nonneg hW2_nonneg hXh_nonneg
        have hWP : 0 ≤ W2 * P := mul_nonneg hW2_nonneg hP_nonneg
        have hux : Real.sqrt (W2 * P) * Real.sqrt Xh = Real.sqrt P * Real.sqrt (W2 * Xh) := by
          rw [← Real.sqrt_mul hWP, ← Real.sqrt_mul hP_nonneg]
          congr 1
          ring
        rw [← hux]
        nlinarith [Real.sq_sqrt hWP, Real.sq_sqrt hXh_nonneg,
          sq_nonneg (Real.sqrt (W2 * P) - Real.sqrt Xh)]
      linarith [h1, h2, h3]
    calc ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2
        = ∑ i : ↥I, (B i + H i) ^ 2 := hstep1
      _ = (∑ i : ↥I, (B i) ^ 2) + 2 * (∑ i : ↥I, B i * H i) + ∑ i : ↥I, (H i) ^ 2 := hExpand
      _ ≤ P + (W2 * P + Xh) + W2 * Xh := by linarith [hB, hcross, hH]
      _ = (1 + W2) * P + (1 + W2) * Xh := by ring
  have hW2le : W2 ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 :=
    statopia_math_node_1751651382_6c1196c1 ns d W b I0 I0' hH2 J hJ
  calc ∑ i : ↥I, (∑ j : ↥J, Mp (↑i) (↑j) * x j) ^ 2
      ≤ (1 + W2) * P + (1 + W2) * Xh := hrowsum
    _ = (1 + W2) * (P + Xh) := by ring
    _ ≤ (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) * (P + Xh) := by
        apply mul_le_mul_of_nonneg_right _ hPX_nonneg
        nlinarith [hW2le]
    _ = (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) * ∑ j : ↥J, (x j) ^ 2 := by
        rw [hPX]
  /- @proof-region region.target-node.session.168d7c9060160b10 end -/

end Statlib.Imported

