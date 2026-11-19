import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1396127886_c9f04eb4_80177a70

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
theorem statopia_math_node_2188818677_15e9784b : ∀ (ns m d : ℕ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (I0 : Finset (Finset (Fin (ns + d))))
    (I0' : Finset (Finset (Fin d)))
    (hH1 : ∀ (I : Finset (Fin (ns + m))),
      I ∈ admissibleIdx
          (Matrix.of (fun r : Fin (ns + m) => fun c : Fin (ns + d) =>
            if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : ns ≤ (r : ℕ) then
              W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
            else 0))
          (fun r : Fin (ns + m) =>
            if h2 : ns ≤ (r : ℕ) then b ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩ else 0) →
      (I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ))).attach.image
          (fun r => (⟨(r.1 : ℕ) - ns,
            by have := r.1.isLt; have := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin m))
        ∈ admissibleIdx W b)
    (hH2 : ∀ J ∈ I0,
      (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
          (fun c => (⟨(c.1 : ℕ) - ns,
            by have := c.1.isLt; have := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d))
        ∈ I0'),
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
      ≤ max 1 (ssnpNorm (admissibleIdx W b) I0' W) := by
  /- @proof-region region.target-node.session.cd664bc8a61515ec begin -/
  classical
  intro ns m d W b I0 I0' hH1 hH2
  set Wp : Matrix (Fin (ns + m)) (Fin (ns + d)) ℝ :=
    Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
      if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
      else if h2 : ns ≤ (r : ℕ) then
        W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
          ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
      else 0 with hWp
  set bp : Fin (ns + m) → ℝ := fun (r : Fin (ns + m)) =>
      if h2 : ns ≤ (r : ℕ) then
        b ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
      else 0 with hbp
  set s : ℝ := ssnpNorm (admissibleIdx W b) I0' W with hs
  have hopnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ), 0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hMs : (0 : ℝ) ≤ max 1 s := le_trans zero_le_one (le_max_left 1 s)
  have hsnn : 0 ≤ s := by
    rw [hs]
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact hopnn _
  have key : ∀ (I : Finset (Fin (ns + m))), I ∈ admissibleIdx Wp bp →
      ∀ (J : Finset (Fin (ns + d))), J ∈ I0 →
      opNormSpectral (Wp.submatrix (fun i : ↥I => (i : Fin (ns + m)))
        (fun j : ↥J => (j : Fin (ns + d)))) ≤ max 1 s := by
    intro I hI J hJ
    set A : Matrix ↥I ↥J ℝ := Wp.submatrix (fun i : ↥I => (i : Fin (ns + m)))
      (fun j : ↥J => (j : Fin (ns + d))) with hA
    have hcore : ∀ (x : ↥J → ℝ), (∑ j, x j ^ 2) = 1 →
        ∑ i : ↥I, (∑ j : ↥J, A i j * x j) ^ 2 ≤ (max 1 s) ^ 2 := by
      intro x hx
      set P : ↥I → Prop := fun i => ((i : Fin (ns + m)) : ℕ) < ns with hP
      set Q : ↥J → Prop := fun j => ((j : Fin (ns + d)) : ℕ) < ns with hQ
      set hb : ↥I → ↥J → ℝ :=
        fun i j => if (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ)) then (1 : ℝ) else 0 with hhb
      have hcount01 : ∀ {α : Type} [Fintype α] (cc : α → Prop) [DecidablePred cc],
          (∀ a b, cc a → cc b → a = b) → (∑ i, (if cc i then (1 : ℝ) else 0)) ≤ 1 := by
        intro α _ cc _ hc
        have hcard : (Finset.univ.filter cc).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha bb' hb'
          exact hc a bb' (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb').2
        have hsum : (∑ i, (if cc i then (1 : ℝ) else 0)) = ((Finset.univ.filter cc).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp
        rw [hsum]
        exact_mod_cast hcard
      have hbval : ∀ (i : ↥I) (j : ↥J), P i → A i j = hb i j := by
        intro i j hi
        simp only [hA, hWp, Matrix.submatrix_apply, Matrix.of_apply]
        by_cases hj : ((j : Fin (ns + d)) : ℕ) < ns
        · rw [dif_pos hj]
        · rw [dif_neg hj]
          have hlt : ¬ ns ≤ ((i : Fin (ns + m)) : ℕ) := by
            have hi' : ((i : Fin (ns + m)) : ℕ) < ns := hi
            omega
          rw [dif_neg hlt]
          have hne : ¬ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ)) := by omega
          simp [hhb, hne]
      have hrow : ∀ (i : ↥I), P i →
          (∑ j : ↥J, A i j * x j) ^ 2 = ∑ j : ↥J, hb i j * x j ^ 2 := by
        intro i hi
        set bb : ↥J → ℝ := hb i with hbb
        have hsum_eq : (∑ j : ↥J, A i j * x j) = ∑ j : ↥J, bb j * x j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hbval i j hi]
        have hbb0 : ∀ c : ↥J, bb c = 0 ∨ bb c = 1 := by
          intro c
          by_cases h : (((i : Fin (ns + m)) : ℕ) = ((c : Fin (ns + d)) : ℕ))
          · right; simp [hbb, hhb, h]
          · left; simp [hbb, hhb, h]
        have hbbne : ∀ c : ↥J, bb c ≠ 0 → (((i : Fin (ns + m)) : ℕ) = ((c : Fin (ns + d)) : ℕ)) := by
          intro c hc
          by_contra h
          simp [hbb, hhb, h] at hc
        have hsq : (∑ j : ↥J, bb j * x j) ^ 2 = ∑ j : ↥J, bb j * x j ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.sum_eq_single j]
          · rcases hbb0 j with h | h <;> simp [h, sq]
          · intro k _ hkj
            by_cases hbj : bb j = 0
            · simp [hbj]
            · have h1 : (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ)) := hbbne j hbj
              have hk : bb k = 0 := by
                have hne : ¬ (((i : Fin (ns + m)) : ℕ) = ((k : Fin (ns + d)) : ℕ)) := by
                  intro hik
                  exact hkj (Subtype.ext (Fin.ext (by rw [← h1, hik])))
                simp [hbb, hhb, hne]
              simp [hk]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [hsum_eq, hsq]
      have hsplit : (∑ i : ↥I, (∑ j : ↥J, A i j * x j) ^ 2)
          = (∑ i : ↥I, if P i then (∑ j : ↥J, A i j * x j) ^ 2 else 0)
          + (∑ i : ↥I, if P i then 0 else (∑ j : ↥J, A i j * x j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases hi : P i <;> simp [hi]
      have hxsplit : (∑ j : ↥J, x j ^ 2)
          = (∑ j : ↥J, if Q j then x j ^ 2 else 0)
          + (∑ j : ↥J, if Q j then 0 else x j ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : Q j <;> simp [hj]
      have hstate : (∑ i : ↥I, if P i then (∑ j : ↥J, A i j * x j) ^ 2 else 0)
          ≤ ∑ j : ↥J, if Q j then x j ^ 2 else 0 := by
        have hper : ∀ (i : ↥I) (j : ↥J), (if P i then hb i j * x j ^ 2 else 0)
            = (if (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) then x j ^ 2 else 0) := by
          intro i j
          by_cases hp : P i
          · by_cases hq : (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))
            · simp [hp, hq, hhb]
            · simp [hp, hq, hhb]
          · simp [hp]
        have s1 : (∑ i : ↥I, if P i then (∑ j : ↥J, A i j * x j) ^ 2 else 0)
            ≤ ∑ i : ↥I, if P i then (∑ j : ↥J, hb i j * x j ^ 2) else 0 := by
          refine Finset.sum_le_sum ?_
          intro i _
          by_cases hi : P i
          · rw [if_pos hi, if_pos hi]
            exact le_of_eq (hrow i hi)
          · simp [hi]
        have s2 : (∑ i : ↥I, if P i then (∑ j : ↥J, hb i j * x j ^ 2) else 0)
            = ∑ i : ↥I, ∑ j : ↥J, (if P i then hb i j * x j ^ 2 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hi : P i
          · rw [if_pos hi]
            refine (Finset.sum_congr rfl ?_).symm
            intro j _
            rw [if_pos hi]
          · rw [if_neg hi]
            exact (Finset.sum_eq_zero (fun j _ => by simp [hi])).symm
        have s3 : (∑ j : ↥J, ∑ i : ↥I, (if P i then hb i j * x j ^ 2 else 0))
            ≤ ∑ j : ↥J, if Q j then x j ^ 2 else 0 := by
          refine Finset.sum_le_sum ?_
          intro j _
          have hinner : (∑ i : ↥I, (if P i then hb i j * x j ^ 2 else 0))
              = ∑ i : ↥I, (if (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) then x j ^ 2 else 0) :=
            Finset.sum_congr rfl (fun i _ => hper i j)
          rw [hinner]
          by_cases hj : Q j
          · rw [if_pos hj]
            have hcnt : (∑ i : ↥I, (if (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) then (1 : ℝ) else 0)) ≤ 1 := by
              refine hcount01 (fun i : ↥I => P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) ?_
              intro a b ha hb'
              exact Subtype.ext (Fin.ext (by rw [ha.2, hb'.2]))
            calc (∑ i : ↥I, (if (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) then x j ^ 2 else 0))
                = (∑ i : ↥I, (if (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) then (1 : ℝ) else 0)) * x j ^ 2 := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun i _ => by
                    by_cases h : (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ)))
                    · simp [h]
                    · simp [h])
              _ ≤ 1 * x j ^ 2 := mul_le_mul_of_nonneg_right hcnt (by positivity)
              _ = x j ^ 2 := one_mul _
          · rw [if_neg hj]
            refine le_of_eq ?_
            refine Finset.sum_eq_zero ?_
            intro i _
            have hcon : ¬ (P i ∧ (((i : Fin (ns + m)) : ℕ) = ((j : Fin (ns + d)) : ℕ))) := by
              rintro ⟨h1, h2⟩
              have h1' : ((i : Fin (ns + m)) : ℕ) < ns := h1
              have hj' : ¬ (((j : Fin (ns + d)) : ℕ) < ns) := hj
              omega
            simp [hcon]
        calc (∑ i : ↥I, if P i then (∑ j : ↥J, A i j * x j) ^ 2 else 0)
            ≤ (∑ i : ↥I, if P i then (∑ j : ↥J, hb i j * x j ^ 2) else 0) := s1
          _ = (∑ i : ↥I, ∑ j : ↥J, (if P i then hb i j * x j ^ 2 else 0)) := s2
          _ = (∑ j : ↥J, ∑ i : ↥I, (if P i then hb i j * x j ^ 2 else 0)) := Finset.sum_comm
          _ ≤ (∑ j : ↥J, if Q j then x j ^ 2 else 0) := s3
      have hhidden : (∑ i : ↥I, if P i then 0 else (∑ j : ↥J, A i j * x j) ^ 2)
          ≤ s ^ 2 * (∑ j : ↥J, if Q j then 0 else x j ^ 2) := by
        have hWp' : ∀ (r : Fin (ns + m)) (c : Fin (ns + d)),
            Wp r c =
              (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
               else if h2 : ns ≤ (r : ℕ) then
                 W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
                   ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
               else 0) := by
          intro r c
          simp only [hWp, Matrix.of_apply]
        have hchild := statopia_math_node_1396127886_c9f04eb4 ns m d W b I0' Wp hWp' I J x
          (hH1 I hI) (hH2 J hJ)
        rw [← hs] at hchild
        exact hchild
      have hCs_nn : 0 ≤ ∑ j : ↥J, if Q j then x j ^ 2 else 0 := by
        refine Finset.sum_nonneg ?_
        intro j _
        by_cases hj : Q j
        · rw [if_pos hj]; positivity
        · simp [if_neg hj]
      have hAh_nn : 0 ≤ ∑ j : ↥J, if Q j then 0 else x j ^ 2 := by
        refine Finset.sum_nonneg ?_
        intro j _
        by_cases hj : Q j
        · simp [if_pos hj]
        · rw [if_neg hj]; positivity
      have hsum1 : (∑ j : ↥J, if Q j then x j ^ 2 else 0)
          + (∑ j : ↥J, if Q j then 0 else x j ^ 2) = 1 := by
        rw [← hxsplit]
        exact hx
      have hM1 : (1 : ℝ) ≤ (max 1 s) ^ 2 := by
        have h1 : (1 : ℝ) ≤ max 1 s := le_max_left 1 s
        nlinarith [h1, hMs]
      have hMsq : s ^ 2 ≤ (max 1 s) ^ 2 := by
        have h1 : s ≤ max 1 s := le_max_right 1 s
        nlinarith [h1, hsnn]
      have h1 : (∑ j : ↥J, if Q j then x j ^ 2 else 0)
          ≤ (max 1 s) ^ 2 * (∑ j : ↥J, if Q j then x j ^ 2 else 0) := by
        simpa using mul_le_mul_of_nonneg_right hM1 hCs_nn
      have h2 : s ^ 2 * (∑ j : ↥J, if Q j then 0 else x j ^ 2)
          ≤ (max 1 s) ^ 2 * (∑ j : ↥J, if Q j then 0 else x j ^ 2) :=
        mul_le_mul_of_nonneg_right hMsq hAh_nn
      rw [hsplit]
      calc (∑ i : ↥I, if P i then (∑ j : ↥J, A i j * x j) ^ 2 else 0)
            + (∑ i : ↥I, if P i then 0 else (∑ j : ↥J, A i j * x j) ^ 2)
          ≤ (∑ j : ↥J, if Q j then x j ^ 2 else 0) + s ^ 2 * (∑ j : ↥J, if Q j then 0 else x j ^ 2) := by
            exact add_le_add hstate hhidden
        _ ≤ (max 1 s) ^ 2 * (∑ j : ↥J, if Q j then x j ^ 2 else 0)
            + (max 1 s) ^ 2 * (∑ j : ↥J, if Q j then 0 else x j ^ 2) := add_le_add h1 h2
        _ = (max 1 s) ^ 2 := by
            rw [← mul_add, hsum1, mul_one]

    unfold opNormSpectral
    refine Real.sSup_le ?_ hMs
    rintro c ⟨x, hx1, rfl⟩
    have hx2 := hcore x hx1
    calc Real.sqrt (∑ i : ↥I, (∑ j : ↥J, A i j * x j) ^ 2)
        ≤ Real.sqrt ((max 1 s) ^ 2) := Real.sqrt_le_sqrt hx2
      _ = max 1 s := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hMs]

  unfold ssnpNorm
  refine Real.sSup_le ?_ hMs
  rintro c ⟨I, hI, J, hJ, rfl⟩
  exact key I hI J hJ

  /- @proof-region region.target-node.session.cd664bc8a61515ec end -/

end Statlib.Imported

