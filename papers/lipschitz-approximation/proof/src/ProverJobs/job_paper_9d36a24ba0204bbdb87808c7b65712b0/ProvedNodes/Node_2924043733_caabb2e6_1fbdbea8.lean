import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1396127886_c9f04eb4_80177a70
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3151547171_294579a2_26aeeae0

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
theorem statopia_math_node_2924043733_caabb2e6 : ∀ (d m : ℕ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
    (∀ (I : Finset (Fin ((d + 1) + m))),
      I ∈ admissibleIdx
        (Matrix.of fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
          if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
          else if h2 : (c : ℕ) = 0 then 0
          else W ⟨(r : ℕ) - (d + 1), by
                  have hr := r.isLt
                  omega⟩
                ⟨(c : ℕ) - 1, by
                  have hc := c.isLt
                  omega⟩)
        (fun (r : Fin ((d + 1) + m)) =>
          if h : (r : ℕ) < d + 1 then 0
          else b ⟨(r : ℕ) - (d + 1), by
                  have hr := r.isLt
                  omega⟩) →
      ((I.filter (fun (r : Fin ((d + 1) + m)) => d + 1 ≤ (r : ℕ))).attach.image (fun r =>
          (⟨(r.1 : ℕ) - (d + 1), by
              have hr : (r.1 : ℕ) < (d + 1) + m := r.1.isLt
              have h2 : d + 1 ≤ (r.1 : ℕ) := (Finset.mem_filter.mp r.2).2
              omega⟩ : Fin m))) ∈ admissibleIdx W b) ∧
    (∀ (I0 : Finset (Finset (Fin (d + 1)))) (I0' : Finset (Finset (Fin d))),
      (∀ J ∈ I0,
          ((J.filter (fun (c : Fin (d + 1)) => 1 ≤ (c : ℕ))).attach.image (fun c =>
              (⟨(c.1 : ℕ) - 1, by
                  have hc : (c.1 : ℕ) < d + 1 := c.1.isLt
                  have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
                  omega⟩ : Fin d))) ∈ I0') →
      ssnpNorm
          (admissibleIdx
            (Matrix.of fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
              if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
              else if h2 : (c : ℕ) = 0 then 0
              else W ⟨(r : ℕ) - (d + 1), by
                      have hr := r.isLt
                      omega⟩
                    ⟨(c : ℕ) - 1, by
                      have hc := c.isLt
                      omega⟩)
            (fun (r : Fin ((d + 1) + m)) =>
              if h : (r : ℕ) < d + 1 then 0
              else b ⟨(r : ℕ) - (d + 1), by
                      have hr := r.isLt
                      omega⟩))
          I0
          (Matrix.of fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
            if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : (c : ℕ) = 0 then 0
            else W ⟨(r : ℕ) - (d + 1), by
                    have hr := r.isLt
                    omega⟩
                  ⟨(c : ℕ) - 1, by
                    have hc := c.isLt
                    omega⟩)
        ≤ Real.sqrt (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2)) := by
  /- @proof-region region.target-node.session.b5f221db609b2552 begin -/
  intro d m W b
  classical
  let Mc : Matrix (Fin ((d + 1) + m)) (Fin (d + 1)) ℝ :=
    Matrix.of fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
      if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
      else if h2 : (c : ℕ) = 0 then 0
      else W ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
            ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩
  let βc : Fin ((d + 1) + m) → ℝ := fun r =>
      if h : (r : ℕ) < d + 1 then 0
      else b ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
  have keyA : ∀ (I : Finset (Fin ((d + 1) + m))),
      I ∈ admissibleIdx Mc βc →
      ((I.filter (fun (r : Fin ((d + 1) + m)) => d + 1 ≤ (r : ℕ))).attach.image (fun r =>
        (⟨(r.1 : ℕ) - (d + 1), by
          have hr : (r.1 : ℕ) < (d + 1) + m := r.1.isLt
          have h2 : d + 1 ≤ (r.1 : ℕ) := (Finset.mem_filter.mp r.2).2
          omega⟩ : Fin m))) ∈ admissibleIdx W b := by
    intro I hI
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    obtain ⟨-, hIadm⟩ := hI
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_univ x
    · intro u hu v hv huv
      obtain ⟨ru, -, hru_eq⟩ := Finset.mem_image.mp hu
      obtain ⟨rv, -, hrv_eq⟩ := Finset.mem_image.mp hv
      have hruI : ru.1 ∈ I := (Finset.mem_filter.mp ru.2).1
      have hruge : d + 1 ≤ (ru.1 : ℕ) := (Finset.mem_filter.mp ru.2).2
      have hrvI : rv.1 ∈ I := (Finset.mem_filter.mp rv.2).1
      have hrvge : d + 1 ≤ (rv.1 : ℕ) := (Finset.mem_filter.mp rv.2).2
      have hz_u : (⟨(ru.1 : ℕ) - (d + 1), by
          have hr : (ru.1 : ℕ) < (d + 1) + m := ru.1.isLt
          have h2 : d + 1 ≤ (ru.1 : ℕ) := (Finset.mem_filter.mp ru.2).2
          omega⟩ : Fin m) = u := hru_eq
      have hz_v : (⟨(rv.1 : ℕ) - (d + 1), by
          have hr : (rv.1 : ℕ) < (d + 1) + m := rv.1.isLt
          have h2 : d + 1 ≤ (rv.1 : ℕ) := (Finset.mem_filter.mp rv.2).2
          omega⟩ : Fin m) = v := hrv_eq
      have hnsub : ru.1 ≠ rv.1 := by
        intro h
        refine huv ?_
        have hsub : ru = rv := Subtype.ext h
        rw [← hru_eq, ← hrv_eq, hsub]
      have hMentry : ∀ (r : Fin ((d + 1) + m)), d + 1 ≤ (r : ℕ) → ∀ (z : Fin m),
          (⟨(r : ℕ) - (d + 1), by
            have hr : (r : ℕ) < (d + 1) + m := r.isLt
            omega⟩ : Fin m) = z →
          ∀ c : Fin (d + 1),
            Mc r c = (if h2 : (c : ℕ) = 0 then 0
              else W z ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩) := by
        intro r hge z hz c
        have hlt : ¬ ((r : ℕ) < d + 1) := by omega
        rw [show Mc r c = (if h : (r : ℕ) < d + 1 then
            (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
          else if h2 : (c : ℕ) = 0 then 0
          else W ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
                ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩) from rfl]
        rw [hz]
        rw [dif_neg hlt]
      have hMu := hMentry ru.1 hruge u hz_u
      have hMv := hMentry rv.1 hrvge v hz_v
      have hβu : βc ru.1 = b u := by
        have hlt : ¬ ((ru.1 : ℕ) < d + 1) := by omega
        simp only [βc]
        rw [dif_neg hlt, hz_u]
      have hβv : βc rv.1 = b v := by
        have hlt : ¬ ((rv.1 : ℕ) < d + 1) := by omega
        simp only [βc]
        rw [dif_neg hlt, hz_v]
      intro hneg
      have hW : W u = -(W v) := congrArg Prod.fst hneg
      have hb : b u = -(b v) := congrArg Prod.snd hneg
      refine hIadm ru.1 hruI rv.1 hrvI hnsub ?_
      have hWpt : ∀ k : Fin d, W u k = -(W v k) := fun k => congrFun hW k
      have hMc : Mc ru.1 = -(Mc rv.1) := by
        funext c
        show Mc ru.1 c = -(Mc rv.1 c)
        rw [hMu c, hMv c]
        by_cases hc0 : (c : ℕ) = 0
        · have hc0' : c = (0 : Fin (d + 1)) := Fin.ext (by simpa using hc0)
          simp [hc0']
        · rw [dif_neg hc0, dif_neg hc0]
          exact hWpt ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩
      have hβ : βc ru.1 = -(βc rv.1) := by
        rw [hβu, hβv, hb]
      refine Prod.ext ?_ ?_
      · show Mc ru.1 = -(Mc rv.1)
        exact hMc
      · show βc ru.1 = -(βc rv.1)
        exact hβ
  have keyB : ∀ (I0 : Finset (Finset (Fin (d + 1)))) (I0' : Finset (Finset (Fin d))),
      (∀ J ∈ I0,
          ((J.filter (fun (c : Fin (d + 1)) => 1 ≤ (c : ℕ))).attach.image (fun c =>
              (⟨(c.1 : ℕ) - 1, by
                  have hc : (c.1 : ℕ) < d + 1 := c.1.isLt
                  have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
                  omega⟩ : Fin d))) ∈ I0') →
      ssnpNorm (admissibleIdx Mc βc) I0 Mc
        ≤ Real.sqrt (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) := by
    intro I0 I0' hcols
    have hbnd : ∀ (I : Finset (Fin ((d + 1) + m))) (J : Finset (Fin (d + 1))),
        I ∈ admissibleIdx Mc βc → J ∈ I0 →
        opNormSpectral (Mc.submatrix (fun i : ↥I => (i : Fin ((d + 1) + m)))
          (fun j : ↥J => (j : Fin (d + 1))))
          ≤ Real.sqrt (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) := by
      intro I J hI hJ
      rw [opNormSpectral]
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro c ⟨x, hx, rfl⟩
      have hnn : (0 : ℝ) ≤ 1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 := by positivity
      rw [Real.sqrt_le_sqrt_iff hnn]
      simp only [Matrix.submatrix_apply]
      have hstate : ∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
          (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2 else 0)
          ≤ ∑ j : ↥J, x j ^ 2 := by
        set xe : Fin (d + 1) → ℝ := fun r => if h : r ∈ J then x ⟨r, h⟩ else 0 with hxe
        have hrow : ∀ (i : ↥I) (hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1),
            (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j)
              = xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ := by
          intro i hi
          have hbase : (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j)
              = ∑ j : ↥J,
                (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j else 0) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [show Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) =
                (if h : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
                  (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then (1 : ℝ) else 0)
                 else if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                 else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                        by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩) from rfl]
            rw [dif_pos hi]
            by_cases hc : ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)
            · simp only [if_pos hc]
              ring
            · simp only [if_neg hc]
              ring
          rw [hbase]
          by_cases hJ : (⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ : Fin (d + 1)) ∈ J
          · have hx1 : xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩
                = x ⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ := by
              rw [hxe]
              exact dif_pos hJ
            rw [hx1]
            have hcongr : (∑ j : ↥J,
                (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j else 0))
                = ∑ j : ↥J,
                  (if (⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j then x j else 0) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hc : ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)
              · have hje : (⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j :=
                  Subtype.ext (Fin.ext hc)
                rw [if_pos hc, if_pos hje]
              · have hje : ¬ ((⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j) := by
                  intro hh
                  exact hc (congrArg (fun z : ↥J => ((z : Fin (d + 1)) : ℕ)) hh)
                rw [if_neg hc, if_neg hje]
            rw [hcongr]
            simp
          · have hx0 : xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ = 0 := by
              rw [hxe]
              exact dif_neg hJ
            rw [hx0]
            refine Finset.sum_eq_zero ?_
            intro j _
            have hne : ¬ (((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)) := by
              intro he
              have hfin : (⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ : Fin (d + 1)) = (j : Fin (d + 1)) :=
                Fin.ext he
              rw [hfin] at hJ
              exact hJ j.2
            rw [if_neg hne]
        have hstep1 : (∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
            (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2 else 0))
            = ∑ i : ↥I, (if hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
                (xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩) ^ 2 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1
          · rw [if_pos hi, dif_pos hi, hrow i hi]
          · rw [if_neg hi, dif_neg hi]
        rw [hstep1]
        have hpt : ∀ i : ↥I, (if hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
            (xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩) ^ 2 else 0)
            = ∑ j : ↥J,
              (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j ^ 2 else 0) := by
          intro i
          by_cases hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1
          · rw [dif_pos hi]
            by_cases hJ : (⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ : Fin (d + 1)) ∈ J
            · have hx1 : xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩
                  = x ⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ := by
                rw [hxe]
                exact dif_pos hJ
              rw [hx1]
              have hcongr : (∑ j : ↥J,
                  (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j ^ 2 else 0))
                  = ∑ j : ↥J,
                    (if (⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j then x j ^ 2 else 0) := by
                refine Finset.sum_congr rfl ?_
                intro j _
                by_cases hc : ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)
                · have hje : (⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j :=
                    Subtype.ext (Fin.ext hc)
                  rw [if_pos hc, if_pos hje]
                · have hje : ¬ ((⟨⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩, hJ⟩ : ↥J) = j) := by
                    intro hh
                    exact hc (congrArg (fun z : ↥J => ((z : Fin (d + 1)) : ℕ)) hh)
                  rw [if_neg hc, if_neg hje]
              rw [hcongr]
              simp
            · have hx0 : xe ⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ = 0 := by
                rw [hxe]
                exact dif_neg hJ
              rw [hx0, show (0 : ℝ) ^ 2 = 0 from by norm_num]
              exact (Finset.sum_eq_zero (by
                intro j _
                have hne : ¬ (((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)) := by
                  intro he
                  have hfin : (⟨((i : Fin ((d + 1) + m)) : ℕ), hi⟩ : Fin (d + 1))
                      = (j : Fin (d + 1)) := Fin.ext he
                  rw [hfin] at hJ
                  exact hJ j.2
                rw [if_neg hne])).symm
          · rw [dif_neg hi]
            exact (Finset.sum_eq_zero (by
              intro j _
              have hne : ¬ (((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)) := by
                intro he
                have h2 := (j : Fin (d + 1)).isLt
                omega
              rw [if_neg hne])).symm
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_comm]
        refine Finset.sum_le_sum ?_
        intro j _
        by_cases hmem : (⟨((j : Fin (d + 1)) : ℕ), by
            have := (j : Fin (d + 1)).isLt; omega⟩ : Fin ((d + 1) + m)) ∈ I
        · have hkey : ∑ i : ↥I,
              (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j ^ 2 else 0)
              = ∑ i : ↥I, (if i = (⟨⟨((j : Fin (d + 1)) : ℕ), by
                    have := (j : Fin (d + 1)).isLt; omega⟩, hmem⟩ : ↥I) then x j ^ 2 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            by_cases hc : ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)
            · have hie : i = (⟨⟨((j : Fin (d + 1)) : ℕ), by
                  have := (j : Fin (d + 1)).isLt; omega⟩, hmem⟩ : ↥I) :=
                Subtype.ext (Fin.ext hc)
              rw [if_pos hc, if_pos hie]
            · have hie : ¬ (i = (⟨⟨((j : Fin (d + 1)) : ℕ), by
                  have := (j : Fin (d + 1)).isLt; omega⟩, hmem⟩ : ↥I)) := by
                intro hh
                exact hc (congrArg (fun z : ↥I => ((z : Fin ((d + 1) + m)) : ℕ)) hh)
              rw [if_neg hc, if_neg hie]
          rw [hkey]
          simp
        · have hz : ∑ i : ↥I,
              (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then x j ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i _
            have hne : ¬ (((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ)) := by
              intro he
              refine hmem ?_
              rw [show (⟨((j : Fin (d + 1)) : ℕ), by
                  have := (j : Fin (d + 1)).isLt; omega⟩ : Fin ((d + 1) + m)) = (i : Fin ((d + 1) + m))
                from Fin.ext he.symm]
              exact i.2
            rw [if_neg hne]
          rw [hz]
          positivity
      have hhidden : ∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then 0 else
          (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2)
          ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 := by
        set xe : Fin (d + 1) → ℝ := fun r => if h : r ∈ J then x ⟨r, h⟩ else 0 with hxe
        have hext : (∑ r : Fin (d + 1), xe r ^ 2) = ∑ j : ↥J, x j ^ 2 := by
          have hA : (∑ r : Fin (d + 1), xe r ^ 2) = ∑ r ∈ J, xe r ^ 2 := by
            rw [show (∑ r : Fin (d + 1), xe r ^ 2)
                = ∑ r : Fin (d + 1), (if r ∈ J then xe r ^ 2 else 0) from by
              refine Finset.sum_congr rfl ?_
              intro r _
              by_cases h : r ∈ J
              · rw [if_pos h]
              · rw [if_neg h, hxe]
                show (if h' : r ∈ J then x ⟨r, h'⟩ else 0) ^ 2 = (0 : ℝ)
                rw [dif_neg h]
                ring]
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
          rw [hA, ← Finset.attach_eq_univ, ← Finset.sum_attach]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hxe]
          show (if h' : (↑j : Fin (d + 1)) ∈ J then x ⟨(↑j : Fin (d + 1)), h'⟩ else 0) ^ 2 = x j ^ 2
          rw [dif_pos j.2]
        let Wp : Matrix (Fin ((d + 1) + m)) (Fin ((d + 1) + d)) ℝ :=
          Matrix.of fun (r : Fin ((d + 1) + m)) (c : Fin ((d + 1) + d)) =>
            if h : (c : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : d + 1 ≤ (r : ℕ) then
              W ⟨(r : ℕ) - (d + 1), by have := r.isLt; omega⟩
                ⟨(c : ℕ) - (d + 1), by have := c.isLt; omega⟩
            else 0
        let φ : ↥(J.filter (fun c : Fin (d + 1) => 1 ≤ (c : ℕ))) → Fin ((d + 1) + d) :=
          fun c => ⟨(d + 1) + ((c.1 : ℕ) - 1), by
            have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
            have hc : (c.1 : ℕ) < d + 1 := c.1.isLt
            omega⟩
        let Jc : Finset (Fin ((d + 1) + d)) :=
          (J.filter (fun c : Fin (d + 1) => 1 ≤ (c : ℕ))).attach.image φ
        let ψ : ↥Jc → Fin (d + 1) := fun j =>
          ⟨(j : ℕ) - d, by
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp j.2
            have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
            have hc' : (c.1 : ℕ) < d + 1 := c.1.isLt
            have hv : (j : ℕ) = (d + 1) + ((c.1 : ℕ) - 1) := by
              rw [← hc]
            omega⟩
        let xc : ↥Jc → ℝ := fun j => xe (ψ j)
        have hrow : ∀ (i : ↥I), ¬ (((i : Fin ((d + 1) + m)) : ℕ) < d + 1) →
            (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j)
              = ∑ j : ↥Jc, Wp (i : Fin ((d + 1) + m)) (j : Fin ((d + 1) + d)) * xc j := by
          intro i hi
          have hMc : ∀ j : Fin (d + 1),
              Mc (i : Fin ((d + 1) + m)) j
                = (if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                   else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                          by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩) := by
            intro j
            rw [show Mc (i : Fin ((d + 1) + m)) j =
                (if h : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
                  (if ((i : Fin ((d + 1) + m)) : ℕ) = ((j : Fin (d + 1)) : ℕ) then (1 : ℝ) else 0)
                 else if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                 else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                        by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩) from rfl]
            rw [dif_neg hi]
          have hL : (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j)
              = ∑ j : ↥J, (if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                   else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                          by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩) * x j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [hMc (j : Fin (d + 1))]
          have hcomm : (∑ j : ↥J, (if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                   else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                          by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩) * x j)
              = ∑ j : ↥Jc, Wp (i : Fin ((d + 1) + m)) (j : Fin ((d + 1) + d)) * xc j := by
            have hge : ∀ p : ↥Jc, d + 1 ≤ (p : ℕ) := by
              intro p
              obtain ⟨c, -, hc⟩ := Finset.mem_image.mp p.2
              have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
              have h2 : ((φ c : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c.1 : ℕ) - 1) := rfl
              rw [hc] at h2
              omega
            have hψval : ∀ p : ↥Jc, ((ψ p : Fin (d + 1)) : ℕ) = (p : ℕ) - d :=
              fun p => rfl
            have hpt : ∀ p : ↥Jc,
                Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * xc p
                = ∑ j : ↥J, (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0) := by
              intro p
              rw [show xc p = xe (ψ p) from rfl]
              by_cases hJ : ψ p ∈ J
              · have hx1 : xe (ψ p) = x ⟨ψ p, hJ⟩ := by
                  rw [hxe]
                  exact dif_pos hJ
                rw [hx1]
                have hcongr : (∑ j : ↥J,
                    (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                      Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                    = ∑ j : ↥J, (if j = (⟨ψ p, hJ⟩ : ↥J) then
                        Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  by_cases hc : ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ)
                  · have hje : j = (⟨ψ p, hJ⟩ : ↥J) := Subtype.ext (Fin.ext hc)
                    rw [if_pos hc, if_pos hje]
                  · have hje : ¬ (j = (⟨ψ p, hJ⟩ : ↥J)) := by
                      intro hh
                      exact hc (by rw [hh])
                    rw [if_neg hc, if_neg hje]
                rw [hcongr]
                simp
              · have hx0 : xe (ψ p) = 0 := by
                  rw [hxe]
                  exact dif_neg hJ
                rw [hx0, mul_zero]
                exact (Finset.sum_eq_zero (by
                  intro j _
                  have hne : ¬ (((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ)) := by
                    intro he
                    refine hJ ?_
                    rw [show (ψ p : Fin (d + 1)) = (j : Fin (d + 1)) from Fin.ext he.symm]
                    exact j.2
                  rw [if_neg hne])).symm
            have hswap : (∑ p : ↥Jc, ∑ j : ↥J,
                  (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                = ∑ j : ↥J, ∑ p : ↥Jc,
                  (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0) :=
              Finset.sum_comm
            have hperj : ∀ j : ↥J,
                (∑ p : ↥Jc, (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                = (if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                    else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                           by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                         ⟨((j : Fin (d + 1)) : ℕ) - 1,
                           by have := (j : Fin (d + 1)).isLt; omega⟩) * x j := by
              intro j
              by_cases hj0 : ((j : Fin (d + 1)) : ℕ) = 0
              · have hzero : (∑ p : ↥Jc,
                    (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                      Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0)) = 0 := by
                  refine Finset.sum_eq_zero ?_
                  intro p _
                  have hne : ¬ (((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ)) := by
                    intro he
                    have h1 := hψval p
                    have h2 := hge p
                    omega
                  rw [if_neg hne]
                rw [hzero, dif_pos hj0, zero_mul]
              · have hj1 : 1 ≤ ((j : Fin (d + 1)) : ℕ) := by omega
                have hcf : (j : Fin (d + 1)) ∈ J.filter (fun c : Fin (d + 1) => 1 ≤ (c : ℕ)) :=
                  Finset.mem_filter.mpr ⟨j.2, hj1⟩
                have hφmem : φ ⟨(j : Fin (d + 1)), hcf⟩ ∈ Jc :=
                  Finset.mem_image.mpr
                    ⟨⟨(j : Fin (d + 1)), hcf⟩, by rw [Finset.attach_eq_univ]; exact Finset.mem_univ _,
                      rfl⟩
                let p0 : ↥Jc := ⟨φ ⟨(j : Fin (d + 1)), hcf⟩, hφmem⟩
                have hp0val : ((p0 : Fin ((d + 1) + d)) : ℕ)
                    = (d + 1) + (((j : Fin (d + 1)) : ℕ) - 1) := rfl
                have hp0ge : d + 1 ≤ ((p0 : Fin ((d + 1) + d)) : ℕ) := by omega
                have hψj : ((ψ p0 : Fin (d + 1)) : ℕ) = ((j : Fin (d + 1)) : ℕ) := by
                  have h1 := hψval p0
                  omega
                have hkey : (∑ p : ↥Jc,
                    (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                      Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                    = ∑ p : ↥Jc, (if p = p0 then
                        Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro p _
                  by_cases hh : ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ)
                  · have hpv : (p : ℕ) = ((j : Fin (d + 1)) : ℕ) + d := by
                      have h1 := hψval p
                      have h2 := hge p
                      omega
                    have hpe : p = p0 := by
                      refine Subtype.ext (Fin.ext ?_)
                      show (p : ℕ) = ((p0 : Fin ((d + 1) + d)) : ℕ)
                      omega
                    rw [if_pos hh, if_pos hpe]
                  · have hpe : ¬ (p = p0) := by
                      intro hh'
                      refine hh ?_
                      rw [hh', hψj]
                    rw [if_neg hh, if_neg hpe]
                have hlast : (∑ p : ↥Jc, (if p = p0 then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                    = Wp (i : Fin ((d + 1) + m)) (p0 : Fin ((d + 1) + d)) * x j := by
                  simp
                have hfind : (⟨((p0 : Fin ((d + 1) + d)) : ℕ) - (d + 1),
                      by have h1 := (p0 : Fin ((d + 1) + d)).isLt; have h2 := hp0ge; omega⟩ : Fin d)
                    = ⟨((j : Fin (d + 1)) : ℕ) - 1,
                        by have := (j : Fin (d + 1)).isLt; omega⟩ := by
                  refine Fin.ext ?_
                  show ((p0 : Fin ((d + 1) + d)) : ℕ) - (d + 1) = ((j : Fin (d + 1)) : ℕ) - 1
                  omega
                have hWpP0 : Wp (i : Fin ((d + 1) + m)) (p0 : Fin ((d + 1) + d))
                    = W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                          by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                        ⟨((j : Fin (d + 1)) : ℕ) - 1,
                          by have := (j : Fin (d + 1)).isLt; omega⟩ := by
                  have hgei : d + 1 ≤ ((i : Fin ((d + 1) + m)) : ℕ) := by omega
                  have hp0lt : ¬ (((p0 : Fin ((d + 1) + d)) : ℕ) < d + 1) := by omega
                  rw [show Wp (i : Fin ((d + 1) + m)) (p0 : Fin ((d + 1) + d)) =
                      (if h : ((p0 : Fin ((d + 1) + d)) : ℕ) < d + 1 then
                        (if ((i : Fin ((d + 1) + m)) : ℕ) = ((p0 : Fin ((d + 1) + d)) : ℕ) then
                          (1 : ℝ) else 0)
                       else if h2 : d + 1 ≤ ((i : Fin ((d + 1) + m)) : ℕ) then
                         W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                              by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                           ⟨((p0 : Fin ((d + 1) + d)) : ℕ) - (d + 1),
                              by have h1 := (p0 : Fin ((d + 1) + d)).isLt; have h2 := hp0ge; omega⟩
                       else 0) from rfl]
                  rw [dif_neg hp0lt, dif_pos hgei]
                  simp only [hfind]
                rw [hkey, hlast, dif_neg hj0, hWpP0]
            have hRHS' : (∑ p : ↥Jc,
                Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * xc p)
                = ∑ p : ↥Jc, ∑ j : ↥J,
                  (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0) :=
              Finset.sum_congr rfl (fun p _ => hpt p)
            have hperj' : (∑ j : ↥J, ∑ p : ↥Jc,
                  (if ((j : Fin (d + 1)) : ℕ) = ((ψ p : Fin (d + 1)) : ℕ) then
                    Wp (i : Fin ((d + 1) + m)) (p : Fin ((d + 1) + d)) * x j else 0))
                = ∑ j : ↥J, (if h2 : ((j : Fin (d + 1)) : ℕ) = 0 then 0
                    else W ⟨((i : Fin ((d + 1) + m)) : ℕ) - (d + 1),
                           by have := (i : Fin ((d + 1) + m)).isLt; omega⟩
                         ⟨((j : Fin (d + 1)) : ℕ) - 1,
                           by have := (j : Fin (d + 1)).isLt; omega⟩) * x j :=
              Finset.sum_congr rfl (fun j _ => hperj j)
            rw [hRHS', hswap, hperj']
          rw [hL, hcomm]
        have hJdep : (Jc.filter (fun c : Fin ((d + 1) + d) => d + 1 ≤ (c : ℕ))).attach.image
            (fun c => (⟨(c.1 : ℕ) - (d + 1), by
              have hc : (c.1 : ℕ) < (d + 1) + d := c.1.isLt
              have h2 : d + 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
              omega⟩ : Fin d)) ∈ I0' := by
          have hset : (Jc.filter (fun c : Fin ((d + 1) + d) => d + 1 ≤ (c : ℕ))).attach.image
              (fun c => (⟨(c.1 : ℕ) - (d + 1), by
                have hc : (c.1 : ℕ) < (d + 1) + d := c.1.isLt
                have h2 : d + 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
                omega⟩ : Fin d))
              = (J.filter (fun c : Fin (d + 1) => 1 ≤ (c : ℕ))).attach.image (fun c =>
                  (⟨(c.1 : ℕ) - 1, by
                    have hc : (c.1 : ℕ) < d + 1 := c.1.isLt
                    have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
                    omega⟩ : Fin d)) := by
            refine Finset.ext ?_
            intro k
            constructor
            · intro hk
              obtain ⟨c, -, hkc⟩ := Finset.mem_image.mp hk
              obtain ⟨cJc, hcge⟩ := Finset.mem_filter.mp c.2
              obtain ⟨c0, hc0U, hc0⟩ := Finset.mem_image.mp cJc
              have h1 : 1 ≤ (c0.1 : ℕ) := (Finset.mem_filter.mp c0.2).2
              have hφval : ((φ c0 : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c0.1 : ℕ) - 1) := rfl
              have hval : ((c.1 : Fin ((d + 1) + d)) : ℕ) = ((φ c0 : Fin ((d + 1) + d)) : ℕ) := by
                simp only [← hc0]
              have hv : ((c.1 : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c0.1 : ℕ) - 1) := by omega
              have hk2 : ((k : Fin d) : ℕ) = ((c.1 : Fin ((d + 1) + d)) : ℕ) - (d + 1) := by
                simp only [← hkc]
              refine Finset.mem_image.mpr ⟨c0, hc0U, ?_⟩
              refine Fin.ext ?_
              show (c0.1 : ℕ) - 1 = (k : ℕ)
              omega
            · intro hk
              obtain ⟨c0, hc0U, hkc⟩ := Finset.mem_image.mp hk
              have h1 : 1 ≤ (c0.1 : ℕ) := (Finset.mem_filter.mp c0.2).2
              have hφval : ((φ c0 : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c0.1 : ℕ) - 1) := rfl
              have hk2 : ((k : Fin d) : ℕ) = (c0.1 : ℕ) - 1 := by
                simp only [← hkc]
              have hpos : d + 1 ≤ ((φ c0 : Fin ((d + 1) + d)) : ℕ) := by omega
              refine Finset.mem_image.mpr
                ⟨⟨φ c0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c0, hc0U, rfl⟩, hpos⟩⟩, ?_, ?_⟩
              · rw [Finset.attach_eq_univ]
                exact Finset.mem_univ _
              · refine Fin.ext ?_
                show ((φ c0 : Fin ((d + 1) + d)) : ℕ) - (d + 1) = (k : ℕ)
                omega
          rw [hset]
          exact hcols J hJ
        have hdep := statopia_math_node_1396127886_c9f04eb4 (d + 1) m d W b I0' Wp
          (fun r c => rfl) I Jc xc (keyA I hI) hJdep
        have hLHS : (∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then 0 else
            (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2))
            = ∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then 0 else
              (∑ j : ↥Jc, Wp (i : Fin ((d + 1) + m)) (j : Fin ((d + 1) + d)) * xc j) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hi : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1
          · rw [if_pos hi, if_pos hi]
          · rw [if_neg hi, if_neg hi, hrow i hi]
        have hRHS : (∑ j : ↥Jc, (if ((j : Fin ((d + 1) + d)) : ℕ) < d + 1 then 0 else xc j ^ 2))
            ≤ 1 := by
          have hge : ∀ j : ↥Jc, d + 1 ≤ (j : ℕ) := by
            intro j
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp j.2
            have h1 : 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
            have h2 : ((φ c : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c.1 : ℕ) - 1) := rfl
            rw [hc] at h2
            omega
          have hψval : ∀ j : ↥Jc, ((ψ j : Fin (d + 1)) : ℕ) = (j : ℕ) - d :=
            fun j => rfl
          have hstep1 : (∑ j : ↥Jc, (if ((j : Fin ((d + 1) + d)) : ℕ) < d + 1 then 0 else xc j ^ 2))
              = ∑ j : ↥Jc, xc j ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [if_neg (by have := hge j; omega)]
          have hpt : ∀ j : ↥Jc, xc j ^ 2
              = ∑ c : ↥J,
                  (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0) := by
            intro j
            rw [show xc j = xe (ψ j) from rfl]
            by_cases hJ : ψ j ∈ J
            · have hx1 : xe (ψ j) = x ⟨ψ j, hJ⟩ := by
                rw [hxe]
                exact dif_pos hJ
              rw [hx1]
              have hcongr : (∑ c : ↥J,
                  (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0))
                  = ∑ c : ↥J, (if (⟨ψ j, hJ⟩ : ↥J) = c then x c ^ 2 else 0) := by
                refine Finset.sum_congr rfl ?_
                intro c _
                by_cases hc : ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ)
                · have hce : (⟨ψ j, hJ⟩ : ↥J) = c := Subtype.ext (Fin.ext hc.symm)
                  rw [if_pos hc, if_pos hce]
                · have hce : ¬ ((⟨ψ j, hJ⟩ : ↥J) = c) := by
                    intro hh
                    exact hc (by rw [← hh])
                  rw [if_neg hc, if_neg hce]
              rw [hcongr]
              simp
            · have hx0 : xe (ψ j) = 0 := by
                rw [hxe]
                exact dif_neg hJ
              rw [hx0, show (0 : ℝ) ^ 2 = 0 from by norm_num]
              exact (Finset.sum_eq_zero (by
                intro c _
                have hne : ¬ (((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ)) := by
                  intro he
                  refine hJ ?_
                  rw [show (ψ j : Fin (d + 1)) = (c : Fin (d + 1)) from Fin.ext he.symm]
                  exact c.2
                rw [if_neg hne])).symm
          have hbound : ∀ c : ↥J, (∑ j : ↥Jc,
              (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0))
              ≤ x c ^ 2 := by
            intro c
            by_cases hc1 : 1 ≤ (c : ℕ)
            · have hcf : c.1 ∈ J.filter (fun c : Fin (d + 1) => 1 ≤ (c : ℕ)) :=
                Finset.mem_filter.mpr ⟨c.2, hc1⟩
              have hφval : ((φ ⟨c.1, hcf⟩ : Fin ((d + 1) + d)) : ℕ) = (d + 1) + ((c.1 : ℕ) - 1) := rfl
              have hφmem : φ ⟨c.1, hcf⟩ ∈ Jc :=
                Finset.mem_image.mpr
                  ⟨⟨c.1, hcf⟩, by rw [Finset.attach_eq_univ]; exact Finset.mem_univ _, rfl⟩
              have hψc : ((ψ ⟨φ ⟨c.1, hcf⟩, hφmem⟩ : Fin (d + 1)) : ℕ) = (c.1 : ℕ) := by
                have hunit : (((⟨φ ⟨c.1, hcf⟩, hφmem⟩ : ↥Jc) : Fin ((d + 1) + d)) : ℕ)
                    = (d + 1) + ((c.1 : ℕ) - 1) := hφval
                have hkey := hψval ⟨φ ⟨c.1, hcf⟩, hφmem⟩
                omega
              have hkey : (∑ j : ↥Jc,
                  (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0))
                  = ∑ j : ↥Jc,
                    (if j = (⟨φ ⟨c.1, hcf⟩, hφmem⟩ : ↥Jc) then x c ^ 2 else 0) := by
                refine Finset.sum_congr rfl ?_
                intro j _
                by_cases hh : ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ)
                · have hje : j = (⟨φ ⟨c.1, hcf⟩, hφmem⟩ : ↥Jc) := by
                    have hvj : (j : ℕ) = (c.1 : ℕ) + d := by
                      have h1 := hψval j
                      have h2 := hge j
                      omega
                    have hfv : ((φ ⟨c.1, hcf⟩ : Fin ((d + 1) + d)) : ℕ) = (c.1 : ℕ) + d := by
                      have h3 := hφval
                      have h4 : 1 ≤ (c.1 : ℕ) := hc1
                      omega
                    refine Subtype.ext (Fin.ext ?_)
                    show (j : ℕ) = ((φ ⟨c.1, hcf⟩ : Fin ((d + 1) + d)) : ℕ)
                    omega
                  rw [if_pos hh, if_pos hje]
                · have hje : ¬ (j = (⟨φ ⟨c.1, hcf⟩, hφmem⟩ : ↥Jc)) := by
                    intro hh'
                    refine hh ?_
                    rw [hh', hψc]
                  rw [if_neg hh, if_neg hje]
              rw [hkey]
              simp
            · have hz : (∑ j : ↥Jc,
                  (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0)) = 0 := by
                refine Finset.sum_eq_zero ?_
                intro j _
                have hne : ¬ (((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ)) := by
                  intro he
                  have h1 := hψval j
                  have h2 := hge j
                  omega
                rw [if_neg hne]
              rw [hz]
              positivity
          have hsum1 : (∑ j : ↥Jc, xc j ^ 2)
              = ∑ c : ↥J, ∑ j : ↥Jc,
                  (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0) := by
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_comm]
          have hle : (∑ c : ↥J, ∑ j : ↥Jc,
              (if ((c : Fin (d + 1)) : ℕ) = ((ψ j : Fin (d + 1)) : ℕ) then x c ^ 2 else 0))
              ≤ ∑ c : ↥J, x c ^ 2 :=
            Finset.sum_le_sum (fun c _ => hbound c)
          rw [hx] at hle
          rw [hstep1, hsum1]
          exact hle
        rw [hLHS]
        have hmul : (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 *
            (∑ j : ↥Jc, (if ((j : Fin ((d + 1) + d)) : ℕ) < d + 1 then 0 else xc j ^ 2))
            ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hRHS (by positivity)
        linarith [hdep, hmul]
      have hsplit : (∑ i : ↥I,
          (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2)
          = (∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then
              (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2 else 0))
            + (∑ i : ↥I, (if ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 then 0 else
              (∑ j : ↥J, Mc (i : Fin ((d + 1) + m)) (j : Fin (d + 1)) * x j) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases h : ((i : Fin ((d + 1) + m)) : ℕ) < d + 1 <;> simp [h]
      rw [hx] at hstate
      rw [hsplit]
      linarith [hstate, hhidden]
    rw [ssnpNorm]
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact hbnd I J hI hJ
  exact ⟨keyA, keyB⟩
  /- @proof-region region.target-node.session.b5f221db609b2552 end -/

end Statlib.Imported

