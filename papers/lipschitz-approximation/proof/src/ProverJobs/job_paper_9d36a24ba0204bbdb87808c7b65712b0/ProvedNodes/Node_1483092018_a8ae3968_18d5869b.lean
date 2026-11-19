import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_4214929389_ec0cf8ba_d4c5ec4d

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
theorem statopia_math_node_1483092018_a8ae3968 : ∀ (m P c n : ℕ) (W0 : Matrix (Fin 1) (Fin m) ℝ) (b0 : Fin 1 → ℝ)
    (sigma : ℝ) (hsigma : 0 < sigma) (hc_le_one : c ≤ 1),
    ∃ S : Matrix (Fin n) (Fin (P * m + c)) ℝ, ∃ bS : Fin n → ℝ,
      (∀ (y : Fin (P * m + c) → ℝ) (q : Fin n) (hq : (q : ℕ) < P),
        (∑ j : Fin (P * m + c), S q j * y j) + bS q =
          sigma * (∑ i : Fin m, W0 0 i *
            y ⟨(q : ℕ) * m + (i : ℕ), by
              have hi : (i : ℕ) < m := i.isLt
              have hq1 : (q : ℕ) + 1 ≤ P := Nat.succ_le_of_lt hq
              have h2 : (q : ℕ) * m + m = ((q : ℕ) + 1) * m :=
                (Nat.succ_mul (q : ℕ) m).symm
              calc (q : ℕ) * m + (i : ℕ) < (q : ℕ) * m + m := by omega
                _ = ((q : ℕ) + 1) * m := h2
                _ ≤ P * m := Nat.mul_le_mul hq1 (le_refl m)
                _ ≤ P * m + c := Nat.le_add_right _ _⟩) + b0 0) ∧
      (∀ (y : Fin (P * m + c) → ℝ) (q : Fin n) (hq : (q : ℕ) = P) (hc1 : 1 ≤ c),
        (∑ j : Fin (P * m + c), S q j * y j) + bS q =
          y ⟨P * m, by omega⟩) ∧
      (∀ (y : Fin (P * m + c) → ℝ) (q : Fin n) (hq : P < (q : ℕ)),
        (∑ j : Fin (P * m + c), S q j * y j) + bS q = 1) ∧
      (∀ (Irows : Finset (Finset (Fin (P * m + c)))) (J0 : Finset (Finset (Fin m))),
        (∀ J ∈ Irows, ∀ (q : Fin n) (hq : (q : ℕ) < P),
          ((Finset.univ : Finset (Fin m)).filter (fun (i : Fin m) =>
            (⟨(q : ℕ) * m + (i : ℕ), by
              have hi : (i : ℕ) < m := i.isLt
              have hq1 : (q : ℕ) + 1 ≤ P := Nat.succ_le_of_lt hq
              have h2 : (q : ℕ) * m + m = ((q : ℕ) + 1) * m :=
                (Nat.succ_mul (q : ℕ) m).symm
              calc (q : ℕ) * m + (i : ℕ) < (q : ℕ) * m + m := by omega
                _ = ((q : ℕ) + 1) * m := h2
                _ ≤ P * m := Nat.mul_le_mul hq1 (le_refl m)
                _ ≤ P * m + c := Nat.le_add_right _ _⟩ : Fin (P * m + c)) ∈ J)) ∈ J0) →
        ssnpNorm (admissibleIdx S bS) Irows S ≤
          max 1 (sigma * ssnpNorm {(Finset.univ : Finset (Fin 1))} J0 W0)) := by
  /- @proof-region region.target-node.session.c7b1a96b0649952f begin -/
  intro m P c n W0 b0 sigma hsigma hc_le_one
  classical
  set S : Matrix (Fin n) (Fin (P * m + c)) ℝ := fun q j =>
    if (q : ℕ) < P then
      sigma * (∑ i : Fin m, if ((j : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0)
    else if (q : ℕ) = P ∧ (j : ℕ) = P * m then 1 else 0 with hSdef
  set bS : Fin n → ℝ := fun q =>
    if (q : ℕ) < P then b0 0 else if (q : ℕ) = P ∧ 1 ≤ c then 0 else 1 with hbSdef
  refine ⟨S, bS, ?_, ?_, ?_, ?_⟩
  · intro y q hq
    have hb : bS q = b0 0 := by
      rw [hbSdef]
      simp only [if_pos hq]
    have hcol : ∀ i : Fin m, (q : ℕ) * m + (i : ℕ) < P * m + c := by
      intro i
      have hi : (i : ℕ) < m := i.isLt
      have hstep : ((q : ℕ) + 1) * m = (q : ℕ) * m + m := by
        rw [Nat.add_mul, Nat.one_mul]
      have h1 : (q : ℕ) * m + (i : ℕ) < ((q : ℕ) + 1) * m := by
        rw [hstep]
        exact Nat.add_lt_add_left hi ((q : ℕ) * m)
      have h2 : ((q : ℕ) + 1) * m ≤ P * m :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hq) (le_refl m)
      have h3 : P * m ≤ P * m + c := by omega
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3
    set col : Fin m → Fin (P * m + c) := fun i => ⟨(q : ℕ) * m + (i : ℕ), hcol i⟩ with hcoldef
    have hinj : Function.Injective col := by
      intro i i' h
      have hv : (q : ℕ) * m + (i : ℕ) = (q : ℕ) * m + (i' : ℕ) := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hval : ∀ i : Fin m, S q (col i) = sigma * W0 0 i := by
      intro i
      rw [hSdef]
      simp only [if_pos hq]
      congr 1
      rw [Finset.sum_eq_single i
        (fun i' _ hi' => by
          have hne : ¬ ((col i : ℕ) = (q : ℕ) * m + (i' : ℕ)) := by
            intro h
            have hv' : (i' : ℕ) = (i : ℕ) := by
              have h2 : (q : ℕ) * m + (i : ℕ) = (q : ℕ) * m + (i' : ℕ) := h
              omega
            exact hi' (Fin.ext hv')
          rw [if_neg hne])
        (fun hmem => False.elim (absurd (Finset.mem_univ i) hmem))]
      rw [if_pos (show ((col i : ℕ) = (q : ℕ) * m + (i : ℕ)) from rfl)]
    have hzero : ∀ j : Fin (P * m + c), (∀ i : Fin m, j ≠ col i) → S q j = 0 := by
      intro j hj
      rw [hSdef]
      simp only [if_pos hq]
      have hs : (∑ i : Fin m, (if ((j : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i _
        have hne : ¬ ((j : ℕ) = (q : ℕ) * m + (i : ℕ)) := by
          intro h
          exact hj i (Fin.ext h)
        rw [if_neg hne]
      rw [hs, mul_zero]
    have hA : (∑ j : Fin (P * m + c),
          (if j ∈ (Finset.univ : Finset (Fin m)).image col then S q j * y j else 0))
        = ∑ j : Fin (P * m + c), S q j * y j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : j ∈ (Finset.univ : Finset (Fin m)).image col
      · rw [if_pos hj]
      · have hx : ∀ i : Fin m, j ≠ col i :=
          fun i hi => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        rw [if_neg hj, hzero j hx, zero_mul]
    have hB : (∑ j ∈ (Finset.univ : Finset (Fin (P * m + c))).filter
          (fun j => j ∈ (Finset.univ : Finset (Fin m)).image col), S q j * y j)
        = ∑ j : Fin (P * m + c),
            (if j ∈ (Finset.univ : Finset (Fin m)).image col then S q j * y j else 0) := by
      rw [Finset.sum_filter]
    have hC : (Finset.univ : Finset (Fin (P * m + c))).filter
          (fun j => j ∈ (Finset.univ : Finset (Fin m)).image col)
        = (Finset.univ : Finset (Fin m)).image col := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmain : (∑ j : Fin (P * m + c), S q j * y j) = ∑ i : Fin m, S q (col i) * y (col i) := by
      rw [← hA, ← hB, hC, Finset.sum_image (fun x _ z _ h => hinj h)]
    have hfin : (∑ i : Fin m, S q (col i) * y (col i))
        = sigma * (∑ i : Fin m, W0 0 i * y (col i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hval i]
      ring
    rw [hmain, hfin, hb]
  · intro y q hqp hc
    have hlt : ¬ ((q : ℕ) < P) := by omega
    have hb : bS q = 0 := by
      rw [hbSdef]
      simp only [if_neg hlt, if_pos (show (q : ℕ) = P ∧ 1 ≤ c from ⟨hqp, hc⟩)]
    have hS : ∀ j : Fin (P * m + c), S q j = if ((j : ℕ) = P * m) then (1 : ℝ) else 0 := by
      intro j
      rw [hSdef]
      by_cases hj : ((j : ℕ) = P * m)
      · simp only [if_neg hlt,
          if_pos (show (q : ℕ) = P ∧ (j : ℕ) = P * m from ⟨hqp, hj⟩), if_pos hj]
      · simp only [if_neg hlt,
          if_neg (show ¬ ((q : ℕ) = P ∧ (j : ℕ) = P * m) from fun h => hj h.2), if_neg hj]
    have hy : P * m < P * m + c := by omega
    let pt : Fin (P * m + c) := ⟨P * m, hy⟩
    have hpt1 : S q pt = 1 := by
      rw [hS pt]
      rw [if_pos (show ((pt : ℕ) = P * m) from rfl)]
    have hsum : (∑ j : Fin (P * m + c), S q j * y j) = y pt := by
      rw [Finset.sum_eq_single pt
        (fun j _ hj => by
          have hjm : (j : ℕ) ≠ P * m := fun h => hj (Fin.ext h)
          rw [hS j, if_neg hjm, zero_mul])
        (fun hpt => False.elim (absurd (Finset.mem_univ pt) hpt))]
      rw [hpt1, one_mul]
    rw [hsum, hb, add_zero]
  · intro y q hq
    have hlt : ¬ ((q : ℕ) < P) := by omega
    have hne : ¬ ((q : ℕ) = P ∧ 1 ≤ c) := by omega
    have hb : bS q = 1 := by
      rw [hbSdef]
      simp only [if_neg hlt, if_neg hne]
    have hS0 : ∀ j : Fin (P * m + c), S q j = 0 := by
      intro j
      rw [hSdef]
      have hc2 : ¬ ((q : ℕ) = P ∧ (j : ℕ) = P * m) := by
        intro h
        exact absurd h.1 (by omega)
      simp only [if_neg hlt, if_neg hc2]
    have hsum0 : (∑ j : Fin (P * m + c), S q j * y j) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hS0 j, zero_mul])
    rw [hsum0, hb, zero_add]
  · intro Irows J0 hJ
    refine statopia_math_node_4214929389_ec0cf8ba m P c n W0 b0 sigma hsigma hc_le_one S bS
      hSdef hbSdef Irows J0 ?_
    exact hJ
  /- @proof-region region.target-node.session.c7b1a96b0649952f end -/

end Statlib.Imported

