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
theorem statopia_math_node_1739440943_ea5a7ce2 : ∀ (mpre P c : ℕ) (hmpre : 1 ≤ mpre) (hP : 1 ≤ P) (hcle : c ≤ 1)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (r : ℕ) (hr : r ≤ 1)
    (J : Finset (Fin (P * mpre + c))),
    opNormSpectral
        (Matrix.submatrix
          ((fun (_ : Fin r) (j : Fin (P * mpre + c)) =>
            if (j : ℕ) = P * mpre then (1 : ℝ) else 0) :
            Matrix (Fin r) (Fin (P * mpre + c)) ℝ)
          (fun e : Fin r => e) (fun j : ↥J => (j : Fin (P * mpre + c))))
        ≤ max 1 (opNormSpectral Wpre) ∧
      opNormSpectral
        (Matrix.submatrix
          ((fun (_ : Fin r) (j : Fin (P * mpre + c)) =>
            ∑ ip : Fin mpre,
              if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) :
            Matrix (Fin r) (Fin (P * mpre + c)) ℝ)
          (fun e : Fin r => e) (fun j : ↥J => (j : Fin (P * mpre + c))))
        ≤ max 1 (opNormSpectral Wpre) := by
  /- @proof-region region.target-node.session.006025c2be33e591 begin -/
  intro mpre P c hmpre hP hcle Wpre r hr J
  classical
  have frob_elem : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) {c : ℝ},
      (∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)) →
      c ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A c hc
    obtain ⟨x, hx, rfl⟩ := hc
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) x
      _ = ∑ i, ∑ j, A i j ^ 2 := by simp [hx]
  have frob_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    exact Real.sSup_le (fun c hc => frob_elem A hc) (Real.sqrt_nonneg _)
  have hsingle : ∀ {ι : Type} [Fintype ι] (s : ι → Prop) [DecidablePred s] (C : ℝ),
      0 ≤ C → (∀ a b : ι, s a → s b → a = b) → ∑ i, (if s i then C else 0) ≤ C := by
    intro ι _ s _ C hC huniq
    have hboole : ∑ i : ι, (if s i then (1 : ℝ) else 0) = ((Finset.univ.filter s).card : ℝ) := by
      simpa using Finset.sum_boole (R := ℝ) s (Finset.univ : Finset ι)
    have hcard : (Finset.univ.filter s).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      exact huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hmul : ∑ i : ι, (if s i then C else 0) = C * ∑ i : ι, (if s i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : s i <;> simp [h]
    rw [hmul, hboole]
    calc C * ((Finset.univ.filter s).card : ℝ) ≤ C * 1 := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact_mod_cast hcard
      _ = C := mul_one C
  refine ⟨?_, ?_⟩
  · show opNormSpectral (fun (_ : Fin r) (j : ↥J) =>
        if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ≤ max 1 (opNormSpectral Wpre)
    have hK0 : 0 ≤ ∑ j : ↥J, (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsq : ∀ j : ↥J, (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2
        = (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) := by
      intro j
      split_ifs <;> norm_num
    have hK : ∑ j : ↥J, (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
      rw [Finset.sum_congr rfl (fun j _ => hsq j)]
      exact hsingle (fun j : ↥J => ((j : Fin (P * mpre + c)) : ℕ) = P * mpre) 1 zero_le_one
        (by
          intro a b ha hb
          exact Subtype.ext (Fin.ext (by rw [ha, hb])))
    have hsum_const : ∑ i : Fin r,
          (∑ j : ↥J, (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2)
        = (r : ℝ) * ∑ j : ↥J, (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc opNormSpectral (fun (_ : Fin r) (j : ↥J) =>
            if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0)
        ≤ Real.sqrt (∑ i : Fin r, ∑ j : ↥J,
            (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2) :=
          frob_le (fun (_ : Fin r) (j : ↥J) =>
            if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0)
      _ = Real.sqrt ((r : ℝ) * ∑ j : ↥J,
            (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2) := by
          rw [hsum_const]
      _ ≤ Real.sqrt (∑ j : ↥J,
            (if ((j : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (r : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hK0
            _ = _ := one_mul _
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hK
      _ = 1 := Real.sqrt_one
      _ ≤ max 1 (opNormSpectral Wpre) := le_max_left _ _
  · show opNormSpectral (fun (_ : Fin r) (j : ↥J) =>
        ∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0)
      ≤ max 1 (opNormSpectral Wpre)
    have hW0 : 0 ≤ opNormSpectral Wpre :=
      Real.sSup_nonneg (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact Real.sqrt_nonneg _)
    have hBdd : BddAbove {x : ℝ | ∃ y : Fin mpre → ℝ,
        (∑ j, y j ^ 2) = 1 ∧ x = Real.sqrt (∑ i : Fin 1, (∑ j, Wpre i j * y j) ^ 2)} :=
      ⟨Real.sqrt (∑ i : Fin 1, ∑ j : Fin mpre, (Wpre i j) ^ 2), fun x hx => frob_elem Wpre hx⟩
    have hsnorm : Real.sqrt (∑ ip : Fin mpre, (Wpre 0 ip) ^ 2) ≤ opNormSpectral Wpre := by
      set S : ℝ := ∑ ip : Fin mpre, (Wpre 0 ip) ^ 2 with hSdef
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      rcases eq_or_lt_of_le hS0 with hS | hS
      · rw [← hS, Real.sqrt_zero]
        exact hW0
      · set s : ℝ := Real.sqrt S with hsdef
        have hs0 : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hS
        have hs2 : s ^ 2 = S := by rw [hsdef]; exact Real.sq_sqrt hS0
        have hssq : s * s = S := by rw [← pow_two]; exact hs2
        have hx1 : ∑ j : Fin mpre, (Wpre 0 j / s) ^ 2 = 1 := by
          have hxC : ∀ j : Fin mpre, (Wpre 0 j / s) ^ 2 = (Wpre 0 j) ^ 2 / s ^ 2 := by
            intro j; rw [div_pow]
          rw [Finset.sum_congr rfl (fun j _ => hxC j), ← Finset.sum_div, hs2,
            show (∑ j : Fin mpre, (Wpre 0 j) ^ 2) = S from hSdef.symm]
          exact div_self (ne_of_gt hS)
        have hxval : ∑ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s) = s := by
          have hstep : ∀ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s) = Wpre 0 j * Wpre 0 j / s := by
            intro j; rw [mul_div_assoc]
          rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.sum_div]
          have hnum : ∑ j : Fin mpre, Wpre 0 j * Wpre 0 j = S := by
            rw [hSdef]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hnum, div_eq_iff (ne_of_gt hs0)]
          exact hssq.symm
        have hsum1 : ∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * (Wpre 0 j / s)) ^ 2 = s ^ 2 := by
          have hconst : ∀ i : Fin 1, (∑ j : Fin mpre, Wpre i j * (Wpre 0 j / s)) ^ 2
              = (∑ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s)) ^ 2 := by
            intro i
            rw [Subsingleton.elim i 0]
          rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul, hxval]
        have hval : Real.sqrt (∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * (Wpre 0 j / s)) ^ 2) = s := by
          rw [hsum1]
          exact Real.sqrt_sq (le_of_lt hs0)
        have hmem : Real.sqrt (∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * (Wpre 0 j / s)) ^ 2)
            ∈ {x : ℝ | ∃ y : Fin mpre → ℝ,
                (∑ j, y j ^ 2) = 1 ∧ x = Real.sqrt (∑ i : Fin 1, (∑ j, Wpre i j * y j) ^ 2)} :=
          ⟨fun j => Wpre 0 j / s, hx1, rfl⟩
        have hle : Real.sqrt (∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * (Wpre 0 j / s)) ^ 2)
            ≤ opNormSpectral Wpre := le_csSup hBdd hmem
        rwa [hval] at hle
    have hK0 : 0 ≤ ∑ j : ↥J, (∑ ip : Fin mpre,
        if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum_const : ∑ i : Fin r, (∑ j : ↥J, (∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2)
        = (r : ℝ) * ∑ j : ↥J, (∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpt : ∀ j : ↥J, (∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2
        ≤ ∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0 := by
      intro j
      have hL2 : ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
              * Wpre 0 ip
          = ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) := by
        refine Finset.sum_congr rfl fun ip _ => ?_
        split_ifs <;> ring
      rw [← hL2]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mpre))
        (fun ip : Fin mpre =>
          (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
            * Wpre 0 ip)
        (fun ip : Fin mpre =>
          (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0))
      simp only [] at hcs
      have hL : ∑ ip : Fin mpre,
            ((if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
              * Wpre 0 ip)
              * (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
          = ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
              * Wpre 0 ip := by
        refine Finset.sum_congr rfl fun ip _ => ?_
        split_ifs <;> ring
      have hR1 : ∑ ip : Fin mpre,
            ((if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
              * Wpre 0 ip) ^ 2
          = ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun ip _ => ?_
        split_ifs <;> ring
      have hR2 : ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0) ^ 2
          = ∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun ip _ => ?_
        split_ifs <;> ring
      rw [hL, hR1, hR2] at hcs
      have hcle1 : ∑ ip : Fin mpre,
          (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0) ≤ 1 :=
        hsingle (fun ip : Fin mpre =>
          ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ)) 1 zero_le_one
          (by
            intro a b ha hb
            exact Fin.ext (by omega))
      calc (∑ ip : Fin mpre,
            (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0)
              * Wpre 0 ip) ^ 2
          ≤ (∑ ip : Fin mpre,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0))
            * ∑ ip : Fin mpre,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (1 : ℝ) else 0) := hcs
        _ ≤ (∑ ip : Fin mpre,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0)) * 1 := by
            apply mul_le_mul_of_nonneg_left hcle1
            exact Finset.sum_nonneg fun ip _ => by
              split_ifs
              · exact sq_nonneg _
              · exact le_rfl
        _ = ∑ ip : Fin mpre,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0) :=
            mul_one _
    have hKb : ∑ j : ↥J, (∑ ip : Fin mpre,
          if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2
        ≤ ∑ ip : Fin mpre, (Wpre 0 ip) ^ 2 := by
      calc ∑ j : ↥J, (∑ ip : Fin mpre,
            if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2
          ≤ ∑ j : ↥J, ∑ ip : Fin mpre,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = ∑ ip : Fin mpre, ∑ j : ↥J,
              (if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then (Wpre 0 ip) ^ 2 else 0) :=
            Finset.sum_comm
        _ ≤ ∑ ip : Fin mpre, (Wpre 0 ip) ^ 2 := by
            refine Finset.sum_le_sum fun ip _ => ?_
            exact hsingle (fun j : ↥J =>
              ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ)) ((Wpre 0 ip) ^ 2) (sq_nonneg _)
              (by
                intro a b ha hb
                exact Subtype.ext (Fin.ext (by omega)))
    calc opNormSpectral (fun (_ : Fin r) (j : ↥J) =>
            ∑ ip : Fin mpre,
              if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0)
        ≤ Real.sqrt (∑ i : Fin r, ∑ j : ↥J, (∑ ip : Fin mpre,
            if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2) :=
          frob_le (fun (_ : Fin r) (j : ↥J) =>
            ∑ ip : Fin mpre,
              if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0)
      _ = Real.sqrt ((r : ℝ) * ∑ j : ↥J, (∑ ip : Fin mpre,
            if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2) := by
          rw [hsum_const]
      _ ≤ Real.sqrt (∑ j : ↥J, (∑ ip : Fin mpre,
            if ((j : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (r : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hK0
            _ = _ := one_mul _
      _ ≤ Real.sqrt (∑ ip : Fin mpre, (Wpre 0 ip) ^ 2) := Real.sqrt_le_sqrt hKb
      _ ≤ opNormSpectral Wpre := hsnorm
      _ ≤ max 1 (opNormSpectral Wpre) := le_max_right _ _
  /- @proof-region region.target-node.session.006025c2be33e591 end -/

end Statlib.Imported

