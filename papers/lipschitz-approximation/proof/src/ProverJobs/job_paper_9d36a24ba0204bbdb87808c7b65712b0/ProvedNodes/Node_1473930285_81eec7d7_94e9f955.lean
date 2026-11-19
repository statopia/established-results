import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2188818677_15e9784b_ce5106ba
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2603956917_bcfef6f4_10bf7ad5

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
theorem statopia_math_node_1473930285_81eec7d7 : ∀ (ns : ℕ),
    (∀ (m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
        (I : Finset (Fin (ns + m))),
      I ∈ admissibleIdx
          (Matrix.of (fun r : Fin (ns + m) => fun c : Fin (ns + d) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : ns ≤ (r : ℕ) then
              W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0))
          (fun r : Fin (ns + m) =>
            if h2 : ns ≤ (r : ℕ) then b ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩ else 0) →
      (I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ))).attach.image (fun r =>
          (⟨(r.1 : ℕ) - ns, by have h1 := r.1.isLt; have h2 := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin m))
        ∈ admissibleIdx W b) ∧
    (∀ (d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ) (I : Finset (Fin ns)),
      I ∈ admissibleIdx
          (Matrix.of (fun r : Fin ns => fun c : Fin (ns + d) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if (r : ℕ) = 0 then
              W 0 ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0))
          (fun r : Fin ns => if (r : ℕ) = 0 then b 0 else 0) →
      (I.filter (fun r : Fin ns => ns ≤ (r : ℕ))).attach.image (fun r =>
          (⟨(r.1 : ℕ) - ns, by have h1 := r.1.isLt; have h2 := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin 1))
        ∈ admissibleIdx W b) ∧
    (∀ (m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
        (I0 : Finset (Finset (Fin (ns + d)))) (I0' : Finset (Finset (Fin d))),
      (∀ J ∈ I0,
          (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image (fun c =>
              (⟨(c.1 : ℕ) - ns, by have h1 := c.1.isLt; have h2 := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d))
            ∈ I0') →
      ssnpNorm
          (admissibleIdx
            (Matrix.of (fun r : Fin (ns + m) => fun c : Fin (ns + d) =>
              if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
              else if h2 : ns ≤ (r : ℕ) then
                W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                  ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
              else 0))
            (fun r : Fin (ns + m) =>
              if h2 : ns ≤ (r : ℕ) then b ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩ else 0))
          I0
          (Matrix.of (fun r : Fin (ns + m) => fun c : Fin (ns + d) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : ns ≤ (r : ℕ) then
              W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0))
        ≤ max 1 (ssnpNorm (admissibleIdx W b) I0' W)) ∧
    (∀ (d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
        (I0 : Finset (Finset (Fin (ns + d)))) (I0' : Finset (Finset (Fin d))),
      (∀ J ∈ I0,
          (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image (fun c =>
              (⟨(c.1 : ℕ) - ns, by have h1 := c.1.isLt; have h2 := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d))
            ∈ I0') →
      ssnpNorm
          (admissibleIdx
            (Matrix.of (fun r : Fin ns => fun c : Fin (ns + d) =>
              if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
              else if (r : ℕ) = 0 then
                W 0 ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
              else 0))
            (fun r : Fin ns => if (r : ℕ) = 0 then b 0 else 0))
          I0
          (Matrix.of (fun r : Fin ns => fun c : Fin (ns + d) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if (r : ℕ) = 0 then
              W 0 ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0))
        ≤ Real.sqrt (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2)) := by
  /- @proof-region region.target-node.session.66661b161ba5c652 begin -/
  intro ns
  have h1 : ∀ (m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (I : Finset (Fin (ns + m))),
    I ∈ admissibleIdx
          (Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : ns ≤ (r : ℕ) then
              W ⟨(r : ℕ) - ns, by
                  have hr := r.isLt
                  omega⟩
                ⟨(c : ℕ) - ns, by
                  have hc := c.isLt
                  omega⟩
            else 0)
          (fun (r : Fin (ns + m)) =>
            if h2 : ns ≤ (r : ℕ) then
              b ⟨(r : ℕ) - ns, by
                  have hr := r.isLt
                  omega⟩
            else 0) →
    ((I.filter (fun (r : Fin (ns + m)) => ns ≤ (r : ℕ))).attach.image (fun r =>
        (⟨(r.1 : ℕ) - ns, by
            have hr : (r.1 : ℕ) < ns + m := r.1.isLt
            have h2 : ns ≤ (r.1 : ℕ) := (Finset.mem_filter.mp r.2).2
            omega⟩ : Fin m))) ∈ admissibleIdx W b := by
    intro m d W b I hI
    let Wp : Matrix (Fin (ns + m)) (Fin (ns + d)) ℝ :=
      Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if h2 : ns ≤ (r : ℕ) then
          W ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩
            ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩
        else 0
    let bp : Fin (ns + m) → ℝ :=
      fun (r : Fin (ns + m)) =>
        if h2 : ns ≤ (r : ℕ) then b ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩ else 0
    have hI' : I ∈ admissibleIdx Wp bp := hI
    rw [admissibleIdx, Finset.mem_filter] at hI'
    obtain ⟨-, hIadm⟩ := hI'
    rw [admissibleIdx, Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro k hk k' hk' hne
    rw [Finset.mem_image] at hk hk'
    obtain ⟨r, -, hrk⟩ := hk
    obtain ⟨r', -, hr'k'⟩ := hk'
    have hrI : r.1 ∈ I := (Finset.mem_filter.mp r.2).1
    have hrn : ns ≤ (r.1 : ℕ) := (Finset.mem_filter.mp r.2).2
    have hr'I : r'.1 ∈ I := (Finset.mem_filter.mp r'.2).1
    have hr'n : ns ≤ (r'.1 : ℕ) := (Finset.mem_filter.mp r'.2).2
    have e1 : (⟨(r.1 : ℕ) - ns, by have hr := r.1.isLt; omega⟩ : Fin m) = k := by
      rw [← hrk]
    have e2 : (⟨(r'.1 : ℕ) - ns, by have hr := r'.1.isLt; omega⟩ : Fin m) = k' := by
      rw [← hr'k']
    have hne' : r.1 ≠ r'.1 := by
      intro h
      apply hne
      rw [← hrk, ← hr'k']
      have hv : (r.1 : ℕ) = (r'.1 : ℕ) := by rw [h]
      exact Fin.ext (by show (r.1 : ℕ) - ns = (r'.1 : ℕ) - ns; omega)
    intro hcon
    have hW : W k = -W k' := congrArg Prod.fst hcon
    have hb : b k = -b k' := congrArg Prod.snd hcon
    apply hIadm r.1 hrI r'.1 hr'I hne'
    show (Wp r.1, bp r.1) = (-Wp r'.1, -bp r'.1)
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext c
      show Wp r.1 c = -(Wp r'.1 c)
      simp only [Wp, Matrix.of_apply]
      by_cases hc : (c : ℕ) < ns
      · rw [dif_pos hc, dif_pos hc]
        have hrc : (r.1 : ℕ) ≠ (c : ℕ) := by omega
        have hr'c : (r'.1 : ℕ) ≠ (c : ℕ) := by omega
        rw [if_neg hrc, if_neg hr'c, neg_zero]
      · rw [dif_neg hc, dif_neg hc, dif_pos hrn, dif_pos hr'n, e1, e2, hW]
        rfl
    · simp only [bp]
      rw [dif_pos hrn, dif_pos hr'n, e1, e2, hb]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro d W b I hI
    have hmem : (I.filter (fun r : Fin ns => ns ≤ (r : ℕ))).attach.image (fun r =>
        (⟨(r.1 : ℕ) - ns, by have h1 := r.1.isLt; have h2 := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, -, -⟩ := hx
      exact Nat.not_le.mpr r.1.isLt (Finset.mem_filter.mp r.2).2
    rw [hmem]
    simp [admissibleIdx, Finset.mem_powerset]
  · intro m d W b I0 I0' hH2
    exact statopia_math_node_2188818677_15e9784b ns m d W b I0 I0' (h1 m d W b) hH2
  · intro d W b I0 I0' hH2
    exact statopia_math_node_2603956917_bcfef6f4 ns d W b I0 I0' hH2
  /- @proof-region region.target-node.session.66661b161ba5c652 end -/

end Statlib.Imported

