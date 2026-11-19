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
theorem statopia_math_node_1751651382_6c1196c1 : ∀ (ns d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
    (I0 : Finset (Finset (Fin (ns + d)))) (I0' : Finset (Finset (Fin d)))
    (hH2 : ∀ J ∈ I0,
      (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
        (fun c => (⟨(c.1 : ℕ) - ns, by
          have hc : (c.1 : ℕ) < ns + d := c.1.isLt
          have h1 : ns ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
          omega⟩ : Fin d)) ∈ I0')
    (J : Finset (Fin (ns + d))) (hJ : J ∈ I0),
    (∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
      (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
        have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
        omega⟩ : Fin d)) else 0) ^ 2)
    ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 := by
  /- @proof-region region.target-node.session.a29d5d7de285384e begin -/
  classical
  intro ns d W b I0 I0' hH2 J hJ
  set Hid : Finset (Fin d) := (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
    (fun c => (⟨(c.1 : ℕ) - ns, by
      have hc : (c.1 : ℕ) < ns + d := c.1.isLt
      have h1 : ns ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
      omega⟩ : Fin d)) with hHiddef
  have hHid : Hid ∈ I0' := by
    rw [hHiddef]
    exact hH2 J hJ
  have hrow : (∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
      (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
        have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
        omega⟩ : Fin d)) else 0) ^ 2)
      = ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2 := by
    let T' : Fin (ns + d) → ℝ := fun c =>
      (if h : ¬ ((c : ℕ) < ns) then
        (W 0 (⟨(c : ℕ) - ns, by
          have hlt : (c : ℕ) < ns + d := c.isLt
          omega⟩ : Fin d)) else 0) ^ 2
    have hcoe : ∀ {α : Type} (s : Finset α) (f : α → ℝ),
        (∑ x : ↥s, f ↑x) = ∑ x ∈ s, f x := by
      intro α s f
      rw [Finset.univ_eq_attach s]
      exact Finset.sum_attach s f
    have hL2 : (∑ j : ↥J, T' ↑j) = ∑ j ∈ J, T' j := hcoe J T'
    have hL3 : (∑ j ∈ J, T' j)
        = ∑ j ∈ J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ)), T' j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hp : ns ≤ (j : ℕ)
      · exact (if_pos hp).symm
      · rw [if_neg hp]
        refine Eq.trans (congrArg (fun z : ℝ => z ^ 2) (dif_neg (show ¬ ¬ ((j : ℕ) < ns) from
          fun hc => hc (not_le.mp hp)))) ?_
        ring
    have hL4 : (∑ j ∈ J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ)), T' j)
        = ∑ k ∈ Hid, (W 0 k) ^ 2 := by
      rw [hHiddef]
      refine Finset.sum_bij (fun j hj => (⟨(j : ℕ) - ns, by
          have hlt : (j : ℕ) < ns + d := j.isLt
          have hge : ns ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
          omega⟩ : Fin d)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hval : (j₁ : ℕ) - ns = (j₂ : ℕ) - ns := congrArg Fin.val heq
        have h1 : ns ≤ (j₁ : ℕ) := (Finset.mem_filter.mp hj₁).2
        have h2 : ns ≤ (j₂ : ℕ) := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨c, hc, rfl⟩ := hk
        exact ⟨c.1, c.2, rfl⟩
      · intro j hj
        refine Eq.trans (congrArg (fun z : ℝ => z ^ 2)
          (dif_pos (not_lt.mpr (Finset.mem_filter.mp hj).2))) ?_
        rfl
    have hL5 : (∑ k ∈ Hid, (W 0 k) ^ 2)
        = ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2 :=
      (hcoe Hid (fun t => (W 0 t) ^ 2)).symm
    calc (∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
        (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
          have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
          omega⟩ : Fin d)) else 0) ^ 2)
        = ∑ j : ↥J, T' ↑j := rfl
      _ = ∑ j ∈ J, T' j := hL2
      _ = ∑ j ∈ J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ)), T' j := hL3
      _ = ∑ k ∈ Hid, (W 0 k) ^ 2 := hL4
      _ = ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2 := hL5
  have hadm : ({0} : Finset (Fin 1)) ∈ admissibleIdx W b := by
    rw [admissibleIdx]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro i hi j hj hne
      exfalso
      apply hne
      apply Fin.ext
      have hi1 : (i : ℕ) < 1 := i.isLt
      have hj1 : (j : ℕ) < 1 := j.isLt
      omega
  have hA0 : (0:ℝ) ≤ opNormSpectral (W.submatrix (fun i : ↥({0} : Finset (Fin 1)) => ((↑i : Fin 1)))
      (fun k : ↥Hid => ((↑k : Fin d)))) := by
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hnorm : (∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2) ≤
      opNormSpectral (W.submatrix (fun i : ↥({0} : Finset (Fin 1)) => ((↑i : Fin 1)))
        (fun k : ↥Hid => ((↑k : Fin d)))) ^ 2 := by
    let A : Matrix ↥({0} : Finset (Fin 1)) ↥Hid ℝ :=
      W.submatrix (fun i : ↥({0} : Finset (Fin 1)) => ((↑i : Fin 1)))
        (fun k : ↥Hid => ((↑k : Fin d)))
    let S : ℝ := ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hcard : Fintype.card ↥({0} : Finset (Fin 1)) = 1 := by
      rw [Fintype.card_coe, Finset.card_singleton]
    have hAi : ∀ (i : ↥({0} : Finset (Fin 1))) (j : ↥Hid), A i j = W 0 ((↑j : Fin d)) := by
      intro i j
      have hi : ((i : Fin 1)) = 0 := by
        apply Fin.ext
        have := (i : Fin 1).isLt
        omega
      show W ((i : Fin 1)) ((j : Fin d)) = W 0 ((j : Fin d))
      rw [hi]
    have hsingle : ∀ (y : ↥Hid → ℝ),
        (∑ i : ↥({0} : Finset (Fin 1)), (∑ j : ↥Hid, A i j * y j) ^ 2)
          = (∑ j : ↥Hid, W 0 ((↑j : Fin d)) * y j) ^ 2 := by
      intro y
      have hc : (∑ i : ↥({0} : Finset (Fin 1)), (∑ j : ↥Hid, A i j * y j) ^ 2)
          = ∑ _i : ↥({0} : Finset (Fin 1)), (∑ j : ↥Hid, W 0 ((↑j : Fin d)) * y j) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by
          rw [Finset.sum_congr rfl (fun j _ => by rw [hAi i j])])
      rw [hc, Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
    have hbdd : BddAbove {c : ℝ | ∃ y : ↥Hid → ℝ, (∑ j, y j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i : ↥({0} : Finset (Fin 1)), (∑ j : ↥Hid, A i j * y j) ^ 2)} := by
      refine ⟨Real.sqrt S, ?_⟩
      rintro c ⟨y, hy, rfl⟩
      refine Real.sqrt_le_sqrt ?_
      rw [hsingle y]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥Hid)
        (fun j => W 0 ((↑j : Fin d))) y
      rw [hy, mul_one] at hcs
      exact hcs
    have hsqrt_le : Real.sqrt S ≤ opNormSpectral A := by
      rcases eq_or_lt_of_le hS0 with h0 | hpos
      · rw [← h0, Real.sqrt_zero]
        exact hA0
      · have hs2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
        have hsne : Real.sqrt S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        let x : ↥Hid → ℝ := fun k => W 0 ((↑k : Fin d)) / Real.sqrt S
        have hxnorm : (∑ k : ↥Hid, x k ^ 2) = 1 := by
          have h1 : ∀ k : ↥Hid, x k ^ 2 = (W 0 ((↑k : Fin d))) ^ 2 / S := by
            intro k
            change (W 0 ((↑k : Fin d)) / Real.sqrt S) ^ 2 = (W 0 ((↑k : Fin d))) ^ 2 / S
            rw [div_pow, hs2]
          have hc : (∑ k : ↥Hid, x k ^ 2) = ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2 / S :=
            Finset.sum_congr rfl (fun k _ => h1 k)
          rw [hc, ← Finset.sum_div]
          exact div_self (ne_of_gt hpos)
        have hsum : (∑ j : ↥Hid, W 0 ((↑j : Fin d)) * x j) = Real.sqrt S := by
          have h1 : ∀ j : ↥Hid,
              W 0 ((↑j : Fin d)) * x j = (W 0 ((↑j : Fin d))) ^ 2 / Real.sqrt S := by
            intro j
            change W 0 ((↑j : Fin d)) * (W 0 ((↑j : Fin d)) / Real.sqrt S)
              = (W 0 ((↑j : Fin d))) ^ 2 / Real.sqrt S
            rw [pow_two, mul_div_assoc]
          have hc : (∑ j : ↥Hid, W 0 ((↑j : Fin d)) * x j)
              = ∑ j : ↥Hid, (W 0 ((↑j : Fin d))) ^ 2 / Real.sqrt S :=
            Finset.sum_congr rfl (fun j _ => h1 j)
          rw [hc, ← Finset.sum_div]
          rw [show (∑ j : ↥Hid, (W 0 ((↑j : Fin d))) ^ 2) = S from rfl]
          field_simp
          linarith [hs2]
        have hinner : (∑ i : ↥({0} : Finset (Fin 1)), (∑ j : ↥Hid, A i j * x j) ^ 2) = S := by
          rw [hsingle x, hsum, hs2]
        exact le_csSup hbdd ⟨x, hxnorm, by rw [hinner]⟩
    have hstep1 := mul_self_le_mul_self (Real.sqrt_nonneg S) hsqrt_le
    calc (∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2) = Real.sqrt S * Real.sqrt S := by
          rw [← pow_two, Real.sq_sqrt hS0]
      _ ≤ opNormSpectral A * opNormSpectral A := hstep1
      _ = opNormSpectral A ^ 2 := by rw [pow_two]
  have hle : opNormSpectral (W.submatrix (fun i : ↥({0} : Finset (Fin 1)) => ((↑i : Fin 1)))
      (fun k : ↥Hid => ((↑k : Fin d)))) ≤ ssnpNorm (admissibleIdx W b) I0' W := by
    have hbdd : BddAbove {c : ℝ | ∃ I ∈ admissibleIdx W b, ∃ Jj ∈ I0',
        c = opNormSpectral (W.submatrix (fun i : ↥I => ((i : Fin 1)))
          (fun j : ↥Jj => ((j : Fin d))))} := by
      have hEq : {c : ℝ | ∃ I ∈ admissibleIdx W b, ∃ Jj ∈ I0',
          c = opNormSpectral (W.submatrix (fun i : ↥I => ((i : Fin 1)))
            (fun j : ↥Jj => ((j : Fin d))))}
          = Set.range (fun p : {p : Finset (Fin 1) × Finset (Fin d) //
              p.1 ∈ admissibleIdx W b ∧ p.2 ∈ I0'} =>
            opNormSpectral (W.submatrix (fun i : ↥p.1.1 => ((i : Fin 1)))
              (fun j : ↥p.1.2 => ((j : Fin d))))) := by
        ext c
        constructor
        · rintro ⟨I, hI, Jj, hJj, rfl⟩
          exact ⟨⟨(I, Jj), hI, hJj⟩, rfl⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩
      rw [hEq]
      exact Finite.bddAbove_range _
    exact le_csSup hbdd ⟨{0}, hadm, Hid, hHid, rfl⟩
  calc (∑ j : ↥J, (if h : ¬ (((↑j : Fin (ns + d)) : ℕ) < ns) then
      (W 0 (⟨((↑j : Fin (ns + d)) : ℕ) - ns, by
        have hlt : ((↑j : Fin (ns + d)) : ℕ) < ns + d := (↑j : Fin (ns + d)).isLt
        omega⟩ : Fin d)) else 0) ^ 2)
      = ∑ k : ↥Hid, (W 0 ((↑k : Fin d))) ^ 2 := hrow
    _ ≤ opNormSpectral (W.submatrix (fun i : ↥({0} : Finset (Fin 1)) => ((↑i : Fin 1)))
        (fun k : ↥Hid => ((↑k : Fin d)))) ^ 2 := hnorm
    _ ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 := by
        have hfin := mul_self_le_mul_self hA0 hle
        simpa [pow_two] using hfin
  /- @proof-region region.target-node.session.a29d5d7de285384e end -/

end Statlib.Imported

