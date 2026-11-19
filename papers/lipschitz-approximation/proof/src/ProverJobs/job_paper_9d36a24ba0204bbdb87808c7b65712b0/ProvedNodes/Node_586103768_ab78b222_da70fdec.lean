import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1162217960_4ee735ea_da22b12c
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2011403856_c319f8f9_08be8f8f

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
theorem statopia_math_node_586103768_ab78b222 : ∀ (B : ℕ) (hB : 1 ≤ B),
    ∃ N : Net 2 B,
      N.width ≤ 20 ∧
      N.rho ≤ 3 ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        0 ≤ N.eval y ∧ N.eval y ≤ 1) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        (y 0 = 0 ∨ y 1 = 0) → N.eval y = 0) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        |N.eval y - y 0 * y 1| ≤ 3 * (2 : ℝ) ^ (-(2 * (B : ℤ)))) := by
  /- @proof-region region.target-node.session.5c749865349fc763 begin -/
  intro B hB
  have reduce : ∀ (ε : ℝ) (N : Net 2 B) (g : (Fin 2 → ℝ) → ℝ),
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → N.eval y = max (g y) 0) →
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → g y ≤ y 0 * y 1) →
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        y 0 * y 1 - ε ≤ N.eval y) →
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → (y 0 = 0 ∨ y 1 = 0) → g y ≤ 0) →
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → 0 ≤ N.eval y ∧ N.eval y ≤ 1) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        (y 0 = 0 ∨ y 1 = 0) → N.eval y = 0) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        |N.eval y - y 0 * y 1| ≤ ε) := by
    intro ε N g hA hB1 hC hD
    refine ⟨?_, ?_, ?_⟩
    · intro y h0 hy1 h2 hy3
      have hA' := hA y h0 hy1 h2 hy3
      have hB1' := hB1 y h0 hy1 h2 hy3
      have hp : (0:ℝ) ≤ y 0 * y 1 := mul_nonneg h0 h2
      have hq : y 0 * y 1 ≤ 1 := by nlinarith
      rw [hA']
      exact ⟨le_max_right _ _, le_trans (max_le hB1' hp) hq⟩
    · intro y h0 hy1 h2 hy3 hz
      rw [hA y h0 hy1 h2 hy3]
      exact le_antisymm (max_le (hD y h0 hy1 h2 hy3 hz) le_rfl) (le_max_right _ _)
    · intro y h0 hy1 h2 hy3
      have hA' := hA y h0 hy1 h2 hy3
      have hC' := hC y h0 hy1 h2 hy3
      have hp : (0:ℝ) ≤ y 0 * y 1 := mul_nonneg h0 h2
      rw [hA'] at hC' ⊢
      by_cases hg : 0 ≤ g y
      · have hval : max (g y) 0 = g y := le_antisymm (max_le le_rfl hg) (le_max_left _ _)
        rw [hval] at hC'
        have hle1 : g y ≤ y 0 * y 1 := hB1 y h0 hy1 h2 hy3
        have hpos : (0:ℝ) ≤ y 0 * y 1 - g y := by linarith
        rw [hval, abs_sub_comm, abs_of_nonneg hpos]
        linarith
      · have hlt : g y < 0 := not_le.mp hg
        have hval : max (g y) 0 = 0 := le_antisymm (max_le (le_of_lt hlt) le_rfl) (le_max_right _ _)
        rw [hval] at hC'
        rw [hval, zero_sub, abs_neg, abs_of_nonneg hp]
        linarith
  have op_le_frob : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
    intro ι κ _ _ A
    unfold opNormSpectral
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro c ⟨x, hx, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hrow : ∀ i, (∑ j, A i j * x j) ^ 2 ≤ ∑ j, (A i j) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) (fun j => x j)
      simpa [hx] using h
    exact Finset.sum_le_sum (fun i _ => hrow i)
  have frob_le_card : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ),
      (∀ i j, (A i j) ^ 2 ≤ c) →
      (∑ i, ∑ j, (A i j) ^ 2) ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * c := by
    intro ι κ _ _ A c hc
    calc (∑ i, ∑ j, (A i j) ^ 2) ≤ ∑ i : ι, (Fintype.card κ : ℝ) * c := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          calc ∑ j : κ, (A i j) ^ 2 ≤ ∑ j : κ, c := Finset.sum_le_sum (fun j _ => hc i j)
            _ = (Fintype.card κ : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) * c) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * c := by ring
  have ssnp_le_card : ∀ {nrows ncols : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (a b c : ℝ), 0 ≤ c →
      (∀ i j, (W i j) ^ 2 ≤ c) →
      (∀ I ∈ Irows, (I.card : ℝ) ≤ a) →
      (∀ J ∈ Jcols, (J.card : ℝ) ≤ b) →
      ssnpNorm Irows Jcols W ≤ Real.sqrt (a * b * c) := by
    intro nrows ncols Irows Jcols W a b c hc0 hc hI hJ
    unfold ssnpNorm
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro d ⟨I, hIm, J, hJm, rfl⟩
    have hcardI : (Fintype.card ↥I : ℝ) ≤ a := by
      rw [Fintype.card_coe]; exact hI I hIm
    have hcardJ : (Fintype.card ↥J : ℝ) ≤ b := by
      rw [Fintype.card_coe]; exact hJ J hJm
    have hcI : (0:ℝ) ≤ (Fintype.card ↥I : ℝ) := by positivity
    have hcJ : (0:ℝ) ≤ (Fintype.card ↥J : ℝ) := by positivity
    have hcJc : (0:ℝ) ≤ (Fintype.card ↥J : ℝ) * c := mul_nonneg hcJ hc0
    have ha : (0:ℝ) ≤ a := le_trans hcI hcardI
    refine le_trans (op_le_frob _) (Real.sqrt_le_sqrt ?_)
    refine le_trans (frob_le_card _ c (fun i j => hc _ _)) ?_
    calc (Fintype.card ↥I : ℝ) * (Fintype.card ↥J : ℝ) * c
        = (Fintype.card ↥I : ℝ) * ((Fintype.card ↥J : ℝ) * c) := by ring
      _ ≤ a * ((Fintype.card ↥J : ℝ) * c) := mul_le_mul_of_nonneg_right hcardI hcJc
      _ ≤ a * (b * c) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardJ hc0) ha
      _ = a * b * c := by ring

  have hmain : ∃ N : Net 2 B, N.width ≤ 20 ∧ N.rho ≤ 3 ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        0 ≤ N.eval y ∧ N.eval y ≤ 1) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        (y 0 = 0 ∨ y 1 = 0) → N.eval y = 0) ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
        |N.eval y - y 0 * y 1| ≤ 3 * (2 : ℝ) ^ (-(2 * (B : ℤ)))) := by
    by_cases hB1 : B = 1
    · subst hB1
      have ssnpnn : ∀ {nrows ncols : ℕ} (Irows : Finset (Finset (Fin nrows)))
          (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
          0 ≤ ssnpNorm Irows Jcols W := by
        intro nrows ncols Irows Jcols W
        unfold ssnpNorm
        refine Real.sSup_nonneg ?_
        rintro c ⟨I, -, J, -, rfl⟩
        unfold opNormSpectral
        exact Real.sSup_nonneg (by rintro d ⟨x, -, rfl⟩; exact Real.sqrt_nonneg _)
      let N1 : Net 2 1 := Net.step 1 (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ))
        (Net.base 1 (fun _ _ => (1:ℝ)) (fun _ => (0:ℝ)))
      have hE : ∀ y : Fin 2 → ℝ, N1.eval y = max (y 0 + y 1 - 1) 0 := by
        intro y
        show (Net.step 1 (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ))
          (Net.base 1 (fun _ _ => (1:ℝ)) (fun _ => (0:ℝ)))).eval y = max (y 0 + y 1 - 1) 0
        simp [Net.eval, Fin.sum_univ_two, sub_eq_add_neg]
      have hWid : N1.width ≤ 20 := by
        show (Net.step 1 (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ))
          (Net.base 1 (fun _ _ => (1:ℝ)) (fun _ => (0:ℝ)))).width ≤ 20
        simp [Net.width]
      have hRho : N1.rho ≤ 3 := by
        show (Net.step 1 (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ))
          (Net.base 1 (fun _ _ => (1:ℝ)) (fun _ => (0:ℝ)))).rho ≤ 3
        simp only [Net.rho, Net.rhoAux]
        have hW1 : ∀ i j, ((fun _ _ => (1:ℝ)) : Fin 1 → Fin 2 → ℝ) i j ^ 2 ≤ (1:ℝ) := by
          intro i j; norm_num
        have hI1 : ∀ I ∈ admissibleIdx (ncols := 2) (nrows := 1) (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ)),
            (I.card : ℝ) ≤ 1 := by
          intro I hI
          have hsub : I ⊆ Finset.univ := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
          have hc : I.card ≤ 1 := by
            have h2 := Finset.card_le_card hsub
            simpa using h2
          exact_mod_cast hc
        have hJ2 : ∀ J ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
            (J.card : ℝ) ≤ 2 := by
          intro J hJ
          rw [Finset.mem_singleton] at hJ
          subst hJ
          simp
        have hW2 : ∀ i j, ((fun _ _ => (1:ℝ)) : Fin 1 → Fin 1 → ℝ) i j ^ 2 ≤ (1:ℝ) := by
          intro i j; norm_num
        have hI2 : ∀ I ∈ ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))),
            (I.card : ℝ) ≤ 1 := by
          intro J hJ
          rw [Finset.mem_singleton] at hJ
          subst hJ
          simp
        have hb1 : ssnpNorm (admissibleIdx (ncols := 2) (nrows := 1) (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ)))
            {(Finset.univ : Finset (Fin 2))} (fun _ _ => (1:ℝ)) ≤ Real.sqrt 2 := by
          refine le_trans (ssnp_le_card _ _ (fun _ _ => (1:ℝ)) 1 2 1 (by norm_num) hW1 hI1 hJ2) ?_
          norm_num
        have hb2 : ssnpNorm {(Finset.univ : Finset (Fin 1))}
            (admissibleIdx (ncols := 2) (nrows := 1) (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ)))
            (fun _ _ => (1:ℝ)) ≤ 1 := by
          refine le_trans (ssnp_le_card _ _ (fun _ _ => (1:ℝ)) 1 1 1 (by norm_num) hW2 hI2 hI1) ?_
          norm_num
        have hprod : ssnpNorm (admissibleIdx (ncols := 2) (nrows := 1) (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ)))
            {(Finset.univ : Finset (Fin 2))} (fun _ _ => (1:ℝ)) *
            ssnpNorm {(Finset.univ : Finset (Fin 1))}
              (admissibleIdx (ncols := 2) (nrows := 1) (fun _ _ => (1:ℝ)) (fun _ => (-1:ℝ)))
              (fun _ _ => (1:ℝ)) ≤ Real.sqrt 2 * 1 :=
          mul_le_mul hb1 hb2 (ssnpnn _ _ _) (by positivity)
        nlinarith [hprod, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hpkg : (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
            N1.eval y = max (y 0 + y 1 - 1) 0) ∧
          (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
            y 0 + y 1 - 1 ≤ y 0 * y 1) ∧
          (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
            y 0 * y 1 - 3 * (2 : ℝ) ^ (-(2 * ((1:ℕ) : ℤ))) ≤ N1.eval y) ∧
          (∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
            (y 0 = 0 ∨ y 1 = 0) → y 0 + y 1 - 1 ≤ 0) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro y h0 hy1 h2 hy3
          exact hE y
        · intro y h0 hy1 h2 hy3
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - y 0) (by linarith : (0:ℝ) ≤ 1 - y 1)]
        · intro y h0 hy1 h2 hy3
          rw [hE y]
          have hnum : (3:ℝ) * (2:ℝ) ^ (-(2 * ((1:ℕ) : ℤ))) = 3/4 := by norm_num [zpow_neg]
          rw [hnum]
          by_cases hs : 1 ≤ y 0 + y 1
          · have hval : max (y 0 + y 1 - 1) 0 = y 0 + y 1 - 1 :=
              le_antisymm (max_le le_rfl (by linarith)) (le_max_left _ _)
            rw [hval]
            nlinarith [sq_nonneg (y 0 - y 1), mul_nonpos_of_nonneg_of_nonpos
              (by linarith : (0:ℝ) ≤ y 0 + y 1 - 1) (by linarith : y 0 + y 1 - 3 ≤ 0)]
          · have hval : max (y 0 + y 1 - 1) 0 = 0 :=
              le_antisymm (max_le (by linarith) le_rfl) (le_max_right _ _)
            rw [hval]
            nlinarith [mul_nonneg h0 h2, sq_nonneg (y 0 - y 1)]
        · intro y h0 hy1 h2 hy3 hz
          rcases hz with hz | hz
          · show y 0 + y 1 - 1 ≤ 0
            rw [hz]
            linarith
          · show y 0 + y 1 - 1 ≤ 0
            rw [hz]
            linarith
      obtain ⟨hA1, hB1', hC1, hD1⟩ := hpkg
      have hred := reduce (3 * (2 : ℝ) ^ (-(2 * ((1:ℕ) : ℤ)))) N1 (fun y => y 0 + y 1 - 1)
        hA1 hB1' hC1 hD1
      exact ⟨N1, hWid, hRho, hred.1, hred.2.1, hred.2.2⟩
    · obtain ⟨C, hC⟩ : ∃ C : ℕ, B = C + 2 :=
        ⟨B - 2, (Nat.sub_add_cancel (by omega : 2 ≤ B)).symm⟩
      subst hC
      let a : ℕ → ℝ := fun i => (1/2 : ℝ) ^ i
      have ha2 : ∀ i : ℕ, a i = 2 * a (i + 1) := by
        intro i
        simp only [a, pow_succ]
        ring
      have hapos : ∀ i : ℕ, 0 < a i := by
        intro i
        simp only [a]
        positivity
      have ha1 : ∀ i : ℕ, a i ≤ 1 := by
        intro i
        induction i with
        | zero => simp [a]
        | succ i ih =>
            have h3 : a (i + 1) = a i * (1/2 : ℝ) := by
              simp only [a, pow_succ]
            rw [h3]
            nlinarith [hapos i]
      have hcomp : ∀ (f : ℝ → ℝ) (η : ℝ), 0 ≤ η → f 0 = 0 → f 1 = 1 →
          (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → f a ≤ f b) →
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 ≤ f t) →
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ t ^ 2 + η) →
          ∀ (y : Fin 2 → ℝ), 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
            0 ≤ f ((y 0 + y 1) / 2) - f (|y 0 - y 1| / 2) ∧
            f ((y 0 + y 1) / 2) - f (|y 0 - y 1| / 2) ≤ 1 ∧
            ((y 0 = 0 ∨ y 1 = 0) → f ((y 0 + y 1) / 2) - f (|y 0 - y 1| / 2) = 0) ∧
            |f ((y 0 + y 1) / 2) - f (|y 0 - y 1| / 2) - y 0 * y 1| ≤ 2 * η := by
        intro f η hη h0 h1 hmono hlow hhigh y hx0 hx1 hy0 hy1
        set tA := (y 0 + y 1) / 2 with htA
        set w := |y 0 - y 1| / 2 with hw
        have htA0 : (0:ℝ) ≤ tA := by rw [htA]; linarith
        have htA1 : tA ≤ 1 := by rw [htA]; linarith
        have hw0 : (0:ℝ) ≤ w := by rw [hw]; positivity
        have habs1 : |y 0 - y 1| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hw1 : w ≤ 1 := by rw [hw]; linarith
        have hle : w ≤ tA := by
          rw [hw, htA]
          have h2 : |y 0 - y 1| ≤ y 0 + y 1 := by
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
          linarith
        have hsq2 : (|y 0 - y 1| / 2) ^ 2 = ((y 0 - y 1) / 2) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        have hsq : tA ^ 2 - w ^ 2 = y 0 * y 1 := by
          rw [htA, hw, hsq2]
          ring
        have hfw0 : f w ≤ f tA := hmono w tA hw0 hle htA1
        have hftA1 : f tA ≤ 1 := by
          have h2 := hmono tA 1 htA0 htA1 le_rfl
          rwa [h1] at h2
        have hfwle : f w ≤ 1 := le_trans hfw0 hftA1
        have hfwpos : (0:ℝ) ≤ f w := le_trans (by positivity : (0:ℝ) ≤ w ^ 2) (hlow w hw0 hw1)
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · intro hz
          have hEq : tA = w := by
            rcases hz with hz | hz
            · rw [htA, hw, hz, zero_add, zero_sub, abs_neg, abs_of_nonneg hy0]
            · rw [htA, hw, hz, add_zero, sub_zero, abs_of_nonneg hx0]
          rw [hEq, sub_self]
        · have hRA : f tA - tA ^ 2 ≤ η := by
            have h2 := hhigh tA htA0 htA1
            linarith
          have hRA0 : (0:ℝ) ≤ f tA - tA ^ 2 := by
            have h2 := hlow tA htA0 htA1
            linarith
          have hRw : f w - w ^ 2 ≤ η := by
            have h2 := hhigh w hw0 hw1
            linarith
          have hRw0 : (0:ℝ) ≤ f w - w ^ 2 := by
            have h2 := hlow w hw0 hw1
            linarith
          have hkey : f tA - f w - y 0 * y 1 = (f tA - tA ^ 2) - (f w - w ^ 2) := by
            rw [← hsq]
            ring
          rw [hkey, abs_le]
          constructor <;> linarith
      let Wini : Matrix (Fin 6) (Fin 3) ℝ :=
        !![1/2, 0, 0; -1/2, 0, 0; 1/2, 0, 0; 0, 1/2, 1/2; 0, -1/2, -1/2; 0, 1/2, 1/2]
      let bini : Fin 6 → ℝ := ![-1/2, 1/2, 0, -1/2, 1/2, 0]
      have hWini : ∀ (k : Fin 6) (u : Fin 3 → ℝ),
          (∑ l, Wini k l * u l) + bini k
            = ![(u 0) / 2 - 1/2, 1/2 - (u 0) / 2, (u 0) / 2,
                (u 1 + u 2) / 2 - 1/2, 1/2 - ((u 1 + u 2) / 2),
                (u 1 + u 2) / 2] k := by
        intro k u
        fin_cases k <;> simp [Wini, bini, Fin.sum_univ_succ] <;> ring
      let Wref : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun i =>
        !![ -1, -1, 0, 0, 0, 0;
            1, 1, 0, 0, 0, 0;
            a i, a i, 1, 0, 0, 0;
            0, 0, 0, -1, -1, 0;
            0, 0, 0, 1, 1, 0;
            0, 0, 0, a i, a i, 1]
      let bref : ℕ → Fin 6 → ℝ := fun i =>
        ![a (i + 1), -(a (i + 1)), -(a i * a i), a (i + 1), -(a (i + 1)), -(a i * a i)]
      have hWref : ∀ (i : ℕ) (k : Fin 6) (h : Fin 6 → ℝ),
          (∑ l, Wref i k l * h l) + bref i k
            = ![-((h 0 + h 1)) + a (i + 1), h 0 + h 1 - a (i + 1),
                a i * (h 0 + h 1) + h 2 - a i * a i,
                -((h 3 + h 4)) + a (i + 1), h 3 + h 4 - a (i + 1),
                a i * (h 3 + h 4) + h 5 - a i * a i] k := by
        intro i k h
        fin_cases k <;> simp [Wref, bref, Fin.sum_univ_succ] <;> ring
      let Wrd : ℕ → Matrix (Fin 1) (Fin 6) ℝ := fun D =>
        !![a D, a D, 1, -(a D), -(a D), -1]
      let brd : ℕ → Fin 1 → ℝ := fun _ _ => 0
      have hWrd : ∀ (D : ℕ) (k : Fin 1) (h : Fin 6 → ℝ),
          (∑ l, Wrd D k l * h l) + brd D k
            = ![a D * (h 0 + h 1) + h 2 - (a D * (h 3 + h 4) + h 5)] k := by
        intro D k h
        fin_cases k <;> simp [Wrd, brd, Fin.sum_univ_succ] <;> ring
      let Wifc : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1]
      let bifc : Fin 3 → ℝ := ![0, 0, 0]
      have hWifc : ∀ (k : Fin 3) (y : Fin 2 → ℝ),
          (∑ l, Wifc k l * y l) + bifc k
            = ![y 0 + y 1, y 0 - y 1, y 1 - y 0] k := by
        intro k y
        fin_cases k <;> simp [Wifc, bifc, Fin.sum_univ_succ] <;> ring
      let Nch : (k : ℕ) → Net 6 k := fun k =>
        Nat.rec (motive := fun n => Net 6 n) (Net.base 6 (Wrd (C + 1)) (brd (C + 1)))
          (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k
      let N2 : Net 2 (C + 2) :=
        Net.step 3 Wifc bifc (Net.step 6 Wini bini (Nch C))
      have hNchW : ∀ k : ℕ, (Nch k).width ≤ 6 := by
        intro k
        induction k with
        | zero =>
            show (Net.base 6 (Wrd (C + 1)) (brd (C + 1))).width ≤ 6
            simp [Net.width]
        | succ n ih =>
            show (Net.step 6 (Wref (C - n)) (bref (C - n)) (Nch n)).width ≤ 6
            simp only [Net.width]
            exact max_le (by norm_num) ih
      have hN2W : N2.width ≤ 20 := by
        show (Net.step 3 Wifc bifc (Net.step 6 Wini bini (Nch C))).width ≤ 20
        simp only [Net.width]
        exact max_le (by norm_num) (max_le (by norm_num) (le_trans (hNchW C) (by norm_num)))
      have hfold : ∀ u c : ℝ, max (u - c) 0 + max (c - u) 0 = |u - c| := by
        intro u c
        rcases le_total (u - c) 0 with h | h
        · have h1 : max (u - c) 0 = 0 := max_eq_right h
          have h2 : max (c - u) 0 = c - u := max_eq_left (by linarith)
          rw [h1, h2, abs_of_nonpos h]
          ring
        · have h1 : max (u - c) 0 = u - c := max_eq_left h
          have h2 : max (c - u) 0 = 0 := max_eq_right (by linarith)
          rw [h1, h2, abs_of_nonneg h]
          ring
      have hminadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / 2 - |x - y| / 2 = min x y := by
        intro x y hx hy
        rcases le_total x y with h | h
        · have h1 : |x - y| = y - x := by
            rw [abs_of_nonpos (by linarith)]
            ring
          rw [h1, min_eq_left h]
          ring
        · have h1 : |x - y| = x - y := abs_of_nonneg (by linarith)
          rw [h1, min_eq_right h]
          ring
      have hinit1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          max (t - a 1) 0 + max (a 1 - t) 0 = a 1 - min t (1 - t) := by
        intro t h0 h1
        rw [hfold]
        have h2 : a (1:ℕ) = 1/2 := by
          simp [a]
        rw [h2]
        rcases le_total t (1/2) with h | h
        · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
          ring

      let Z : ℝ → ℕ → ℝ := fun t n =>
        Nat.rec (motive := fun _ => ℝ) t (fun k z => a k / 2 - |z - a k / 2|) n
      let F : ℕ → ℝ → ℝ := fun D t => t - ∑ j ∈ Finset.Icc 1 D, Z t j / (2:ℝ)^j
      have hchild :
          (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ j : ℕ, 1 ≤ j → j ≤ C + 1 → Z t j ∈ Set.Icc 0 (a j)) ∧
          (F (C + 1) 0 = 0 ∧ F (C + 1) 1 = 1) ∧
          (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → F (C + 1) s ≤ F (C + 1) t) ∧
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 ≤ F (C + 1) t ∧
            F (C + 1) t ≤ t ^ 2 + (2:ℝ) ^ (-(2 * (((C+1):ℕ) : ℤ) + 2))) ∧
          (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F (C + 1) t) :=
        statopia_math_node_2011403856_c319f8f9 (C + 1) (by omega : 1 ≤ C + 1)
      obtain ⟨-, hf0', hfmono', hfsq', -⟩ := hchild
      have hdiv : ∀ (j : ℕ) (z : ℝ), a j * z = z / (2:ℝ)^j := by
        intro j z
        have h : a j = 1 / (2:ℝ)^j := by
          simp only [a, div_pow, one_pow]
        rw [h, one_div, div_eq_inv_mul]
      have hZsucc : ∀ (t : ℝ) (n : ℕ), Z t (n + 1) = a n / 2 - |Z t n - a n / 2| := by
        intro t n
        rfl
      have hF0 : ∀ t : ℝ, F 0 t = t := by
        intro t
        have hempty : Finset.Icc 1 (0:ℕ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_Icc] at hj
          omega
        show t - (∑ j ∈ Finset.Icc 1 (0:ℕ), Z t j / (2:ℝ)^j) = t
        rw [hempty, Finset.sum_empty]
        ring
      have hFsucc : ∀ (D : ℕ) (t : ℝ), F (D + 1) t = F D t - a (D + 1) * Z t (D + 1) := by
        intro D t
        have hins : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hni : (D + 1) ∉ Finset.Icc 1 D := by
          rw [Finset.mem_Icc]
          omega
        have hsum : (∑ j ∈ Finset.Icc 1 (D + 1), Z t j / (2:ℝ)^j)
            = (∑ j ∈ Finset.Icc 1 D, Z t j / (2:ℝ)^j) + Z t (D + 1) / (2:ℝ)^(D + 1) := by
          rw [hins, Finset.sum_insert hni]
          ring
        show t - (∑ j ∈ Finset.Icc 1 (D + 1), Z t j / (2:ℝ)^j)
            = (t - ∑ j ∈ Finset.Icc 1 D, Z t j / (2:ℝ)^j) - a (D + 1) * Z t (D + 1)
        rw [hsum, hdiv (D + 1) (Z t (D + 1))]
        ring
      have ha1' : a (1:ℕ) = 1/2 := by simp [a]
      let U : (Fin 2 → ℝ) → Fin 3 → ℝ := fun y k => max ((∑ l, Wifc k l * y l) + bifc k) 0
      have hU0 : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → U y 0 = y 0 + y 1 := by
        intro y h0 h1
        have h1' : (∑ l, Wifc (0:Fin 3) l * y l) + bifc 0 = y 0 + y 1 := by
          simpa using hWifc (0:Fin 3) y
        show max ((∑ l, Wifc (0:Fin 3) l * y l) + bifc 0) 0 = y 0 + y 1
        rw [h1']
        exact max_eq_left (by linarith)
      have hU1 : ∀ y : Fin 2 → ℝ, U y 1 = max (y 0 - y 1) 0 := by
        intro y
        have h1' : (∑ l, Wifc (1:Fin 3) l * y l) + bifc 1 = y 0 - y 1 := by
          simpa using hWifc (1:Fin 3) y
        show max ((∑ l, Wifc (1:Fin 3) l * y l) + bifc 1) 0 = max (y 0 - y 1) 0
        rw [h1']
      have hU2 : ∀ y : Fin 2 → ℝ, U y 2 = max (y 1 - y 0) 0 := by
        intro y
        have h1' : (∑ l, Wifc (2:Fin 3) l * y l) + bifc 2 = y 1 - y 0 := by
          simpa using hWifc (2:Fin 3) y
        show max ((∑ l, Wifc (2:Fin 3) l * y l) + bifc 2) 0 = max (y 1 - y 0) 0
        rw [h1']
      have hUsum : ∀ y : Fin 2 → ℝ, U y 1 + U y 2 = |y 0 - y 1| := by
        intro y
        rw [hU1 y, hU2 y]
        exact hfold (y 0) (y 1)
      let H : (Fin 2 → ℝ) → Fin 6 → ℝ := fun y k => max ((∑ l, Wini k l * U y l) + bini k) 0
      have hH0 : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
          H y 0 = max ((y 0 + y 1) / 2 - 1/2) 0 := by
        intro y h0 h1
        have h1' : (∑ l, Wini (0:Fin 6) l * U y l) + bini 0 = (U y 0) / 2 - 1/2 := by
          simpa using hWini (0:Fin 6) (U y)
        show max ((∑ l, Wini (0:Fin 6) l * U y l) + bini 0) 0 = max ((y 0 + y 1) / 2 - 1/2) 0
        rw [h1', hU0 y h0 h1]
      have hH1 : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
          H y 1 = max (1/2 - (y 0 + y 1) / 2) 0 := by
        intro y h0 h1
        have h1' : (∑ l, Wini (1:Fin 6) l * U y l) + bini 1 = 1/2 - (U y 0) / 2 := by
          simpa using hWini (1:Fin 6) (U y)
        show max ((∑ l, Wini (1:Fin 6) l * U y l) + bini 1) 0 = max (1/2 - (y 0 + y 1) / 2) 0
        rw [h1', hU0 y h0 h1]
      have hH2 : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → H y 2 = (y 0 + y 1) / 2 := by
        intro y h0 h1
        have h1' : (∑ l, Wini (2:Fin 6) l * U y l) + bini 2 = (U y 0) / 2 := by
          simpa using hWini (2:Fin 6) (U y)
        show max ((∑ l, Wini (2:Fin 6) l * U y l) + bini 2) 0 = (y 0 + y 1) / 2
        rw [h1', hU0 y h0 h1]
        exact max_eq_left (by linarith)
      have hH3 : ∀ y : Fin 2 → ℝ, H y 3 = max (|y 0 - y 1| / 2 - 1/2) 0 := by
        intro y
        have h1' : (∑ l, Wini (3:Fin 6) l * U y l) + bini 3 = (U y 1 + U y 2) / 2 - 1/2 := by
          simpa using hWini (3:Fin 6) (U y)
        show max ((∑ l, Wini (3:Fin 6) l * U y l) + bini 3) 0
            = max (|y 0 - y 1| / 2 - 1/2) 0
        rw [h1', hUsum y]
      have hH4 : ∀ y : Fin 2 → ℝ, H y 4 = max (1/2 - |y 0 - y 1| / 2) 0 := by
        intro y
        have h1' : (∑ l, Wini (4:Fin 6) l * U y l) + bini 4 = 1/2 - (U y 1 + U y 2) / 2 := by
          simpa using hWini (4:Fin 6) (U y)
        show max ((∑ l, Wini (4:Fin 6) l * U y l) + bini 4) 0
            = max (1/2 - |y 0 - y 1| / 2) 0
        rw [h1', hUsum y]
      have hH5 : ∀ y : Fin 2 → ℝ, H y 5 = |y 0 - y 1| / 2 := by
        intro y
        have h1' : (∑ l, Wini (5:Fin 6) l * U y l) + bini 5 = (U y 1 + U y 2) / 2 := by
          simpa using hWini (5:Fin 6) (U y)
        show max ((∑ l, Wini (5:Fin 6) l * U y l) + bini 5) 0 = |y 0 - y 1| / 2
        rw [h1', hUsum y]
        exact max_eq_left (by positivity)
      have hZt1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Z t 1 = min t (1 - t) := by
        intro t h0 h1
        have hZ : Z t 1 = a (0:ℕ) / 2 - |t - a (0:ℕ) / 2| := rfl
        have ha0 : a (0:ℕ) = 1 := by simp [a]
        rw [hZ, ha0]
        rcases le_total t (1/2) with h | h
        · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
          ring
      have hlevA : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
          H y 0 + H y 1 = a 1 - Z ((y 0 + y 1) / 2) 1 := by
        intro y h0 hy0 h2 hy2
        rw [hH0 y h0 h2, hH1 y h0 h2, ← ha1']
        rw [hinit1 ((y 0 + y 1) / 2) (by linarith) (by linarith)]
        rw [hZt1 ((y 0 + y 1) / 2) (by linarith) (by linarith)]
      have hlevB : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
          H y 3 + H y 4 = a 1 - Z (|y 0 - y 1| / 2) 1 := by
        intro y h0 hy0 h2 hy2
        have hw1 : |y 0 - y 1| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        rw [hH3 y, hH4 y, ← ha1']
        rw [hinit1 (|y 0 - y 1| / 2) (by positivity) (by linarith)]
        rw [hZt1 (|y 0 - y 1| / 2) (by positivity) (by linarith)]
      have haccA : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
          H y 2 = F 0 ((y 0 + y 1) / 2) := by
        intro y h0 h1
        rw [hH2 y h0 h1, hF0]
      have haccB : ∀ y : Fin 2 → ℝ, H y 5 = F 0 (|y 0 - y 1| / 2) := by
        intro y
        rw [hH5 y, hF0]


      have hFnn : ∀ (D : ℕ), 1 ≤ D → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ F D t := by
        intro D hD t ht0 ht1
        have h := statopia_math_node_2011403856_c319f8f9 D hD
        have h5 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F D t := h.2.2.2.2
        exact h5 t ⟨ht0, ht1⟩
      have heval : ∀ (y : Fin 2 → ℝ), 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
          N2.eval y = F (C + 1) ((y 0 + y 1) / 2) - F (C + 1) (|y 0 - y 1| / 2) := by
        intro y h0 hy0 h1 hy1
        have hchain : ∀ (k : ℕ), k ≤ C → ∀ (h : Fin 6 → ℝ) (t s : ℝ),
            0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
            h 0 + h 1 = a (C + 1 - k) - Z t (C + 1 - k) →
            h 2 = F (C - k) t →
            h 3 + h 4 = a (C + 1 - k) - Z s (C + 1 - k) →
            h 5 = F (C - k) s →
            (Nch k).eval h = F (C + 1) t - F (C + 1) s := by
          intro k
          induction k with
          | zero =>
              intro _ h t s ht0 ht1 hs0 hs1 hA1 hA2 hB1 hB2
              have hA1' : h 0 + h 1 = a (C + 1) - Z t (C + 1) := hA1
              have hA2' : h 2 = F C t := hA2
              have hB1' : h 3 + h 4 = a (C + 1) - Z s (C + 1) := hB1
              have hB2' : h 5 = F C s := hB2
              show (Net.base 6 (Wrd (C + 1)) (brd (C + 1))).eval h
                  = F (C + 1) t - F (C + 1) s
              have hbase : (Net.base 6 (Wrd (C + 1)) (brd (C + 1))).eval h
                  = a (C + 1) * (h 0 + h 1) + h 2 - (a (C + 1) * (h 3 + h 4) + h 5) := by
                show (∑ j, Wrd (C + 1) 0 j * h j) + brd (C + 1) 0 = _
                rw [hWrd]
                simp
              rw [hbase, hA1', hA2', hB1', hB2', hFsucc C t, hFsucc C s]
              ring
          | succ n ih =>
              intro hn h t s ht0 ht1 hs0 hs1 hA1 hA2 hB1 hB2
              have hI1 : C + 1 - (n + 1) = C - n := by omega
              have hI2 : C - (n + 1) = C - n - 1 := by omega
              have hI3 : C + 1 - n = C - n + 1 := by omega
              have hn1 : 1 ≤ C - n := by omega
              have hnC : n ≤ C := by omega
              rw [hI1] at hA1 hB1
              rw [hI2] at hA2 hB2
              set h' : Fin 6 → ℝ := fun k => max ((∑ j, Wref (C - n) k j * h j) + bref (C - n) k) 0
                with hh'
              have hstep : (Nch (n + 1)).eval h = (Nch n).eval h' := rfl
              rw [hstep]
              have hh'0 : h' 0 = max (-(h 0 + h 1) + a (C - n + 1)) 0 := by
                show max ((∑ j, Wref (C - n) 0 j * h j) + bref (C - n) 0) 0
                    = max (-(h 0 + h 1) + a (C - n + 1)) 0
                rw [hWref]
                simp
              have hh'1 : h' 1 = max (h 0 + h 1 - a (C - n + 1)) 0 := by
                show max ((∑ j, Wref (C - n) 1 j * h j) + bref (C - n) 1) 0
                    = max (h 0 + h 1 - a (C - n + 1)) 0
                rw [hWref]
                simp
              have hh'2 : h' 2
                  = max (a (C - n) * (h 0 + h 1) + h 2 - a (C - n) * a (C - n)) 0 := by
                show max ((∑ j, Wref (C - n) 2 j * h j) + bref (C - n) 2) 0
                    = max (a (C - n) * (h 0 + h 1) + h 2 - a (C - n) * a (C - n)) 0
                rw [hWref]
                simp
              have hh'3 : h' 3 = max (-(h 3 + h 4) + a (C - n + 1)) 0 := by
                show max ((∑ j, Wref (C - n) 3 j * h j) + bref (C - n) 3) 0
                    = max (-(h 3 + h 4) + a (C - n + 1)) 0
                rw [hWref]
                simp
              have hh'4 : h' 4 = max (h 3 + h 4 - a (C - n + 1)) 0 := by
                show max ((∑ j, Wref (C - n) 4 j * h j) + bref (C - n) 4) 0
                    = max (h 3 + h 4 - a (C - n + 1)) 0
                rw [hWref]
                simp
              have hh'5 : h' 5
                  = max (a (C - n) * (h 3 + h 4) + h 5 - a (C - n) * a (C - n)) 0 := by
                show max ((∑ j, Wref (C - n) 5 j * h j) + bref (C - n) 5) 0
                    = max (a (C - n) * (h 3 + h 4) + h 5 - a (C - n) * a (C - n)) 0
                rw [hWref]
                simp
              have hZs : Z t (C - n + 1) = a (C - n + 1) - |a (C - n + 1) - Z t (C - n)| := by
                rw [hZsucc t (C - n)]
                have h2 : a (C - n) / 2 = a (C - n + 1) := by
                  rw [ha2 (C - n)]
                  ring
                rw [h2, abs_sub_comm]
              have hkey : a (C - n + 1) - (a (C - n) - Z t (C - n))
                  = -(a (C - n + 1) - Z t (C - n)) := by
                rw [ha2 (C - n)]
                ring
              have hA1' : h' 0 + h' 1 = a (C + 1 - n) - Z t (C + 1 - n) := by
                rw [hh'0, hh'1, show -(h 0 + h 1) + a (C - n + 1) = a (C - n + 1) - (h 0 + h 1)
                  from by ring, hfold, hA1]
                rw [hI3, hZs, hkey, abs_neg]
                ring
              have hA2' : h' 2 = F (C - n) t := by
                have hFs : F (C - n) t = F (C - n - 1) t - a (C - n) * Z t (C - n) := by
                  have h := hFsucc (C - n - 1) t
                  rw [show C - n - 1 + 1 = C - n from by omega] at h
                  exact h
                have hnn : 0 ≤ F (C - n) t := hFnn (C - n) hn1 t ht0 ht1
                rw [hh'2, hA1, hA2]
                rw [show a (C - n) * (a (C - n) - Z t (C - n)) + F (C - n - 1) t
                    - a (C - n) * a (C - n) = F (C - n) t from by rw [hFs]; ring]
                exact max_eq_left hnn
              have hZs' : Z s (C - n + 1) = a (C - n + 1) - |a (C - n + 1) - Z s (C - n)| := by
                rw [hZsucc s (C - n)]
                have h2 : a (C - n) / 2 = a (C - n + 1) := by
                  rw [ha2 (C - n)]
                  ring
                rw [h2, abs_sub_comm]
              have hkey' : a (C - n + 1) - (a (C - n) - Z s (C - n))
                  = -(a (C - n + 1) - Z s (C - n)) := by
                rw [ha2 (C - n)]
                ring
              have hB1' : h' 3 + h' 4 = a (C + 1 - n) - Z s (C + 1 - n) := by
                rw [hh'3, hh'4, show -(h 3 + h 4) + a (C - n + 1) = a (C - n + 1) - (h 3 + h 4)
                  from by ring, hfold, hB1]
                rw [hI3, hZs', hkey', abs_neg]
                ring
              have hB2' : h' 5 = F (C - n) s := by
                have hFs : F (C - n) s = F (C - n - 1) s - a (C - n) * Z s (C - n) := by
                  have h := hFsucc (C - n - 1) s
                  rw [show C - n - 1 + 1 = C - n from by omega] at h
                  exact h
                have hnn : 0 ≤ F (C - n) s := hFnn (C - n) hn1 s hs0 hs1
                rw [hh'5, hB1, hB2]
                rw [show a (C - n) * (a (C - n) - Z s (C - n)) + F (C - n - 1) s
                    - a (C - n) * a (C - n) = F (C - n) s from by rw [hFs]; ring]
                exact max_eq_left hnn
              exact ih hnC h' t s ht0 ht1 hs0 hs1 hA1' hA2' hB1' hB2'
        have hCs : |y 0 - y 1| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hstep0 : N2.eval y = (Nch C).eval (H y) := rfl
        rw [hstep0]
        exact hchain C le_rfl (H y) ((y 0 + y 1) / 2) (|y 0 - y 1| / 2)
          (by linarith) (by linarith) (by positivity) (by linarith)
          (by rw [show C + 1 - C = 1 from by omega]; exact hlevA y h0 hy0 h1 hy1)
          (by rw [show C - C = 0 from by omega]; exact haccA y h0 h1)
          (by rw [show C + 1 - C = 1 from by omega]; exact hlevB y h0 hy0 h1 hy1)
          (by rw [show C - C = 0 from by omega]; exact haccB y)
      have hH : ∀ (y : Fin 2 → ℝ), 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
          0 ≤ F (C + 1) ((y 0 + y 1) / 2) - F (C + 1) (|y 0 - y 1| / 2) ∧
          F (C + 1) ((y 0 + y 1) / 2) - F (C + 1) (|y 0 - y 1| / 2) ≤ 1 ∧
          ((y 0 = 0 ∨ y 1 = 0) →
            F (C + 1) ((y 0 + y 1) / 2) - F (C + 1) (|y 0 - y 1| / 2) = 0) ∧
          |F (C + 1) ((y 0 + y 1) / 2) - F (C + 1) (|y 0 - y 1| / 2) - y 0 * y 1|
            ≤ 2 * ((2:ℝ) ^ (-(2 * (((C+1):ℕ) : ℤ) + 2))) := by
        intro y h0 h1 h2 h3
        exact hcomp (F (C + 1)) ((2:ℝ) ^ (-(2 * (((C+1):ℕ) : ℤ) + 2))) (by positivity)
          hf0'.1 hf0'.2 hfmono' (fun t ht0 ht1 => (hfsq' t ht0 ht1).1)
          (fun t ht0 ht1 => (hfsq' t ht0 ht1).2) y h0 h1 h2 h3
      refine ⟨N2, hN2W, ?_, ?_, ?_, ?_⟩
      · exact statopia_math_node_1162217960_4ee735ea C
      · intro y h0 h1 h2 h3
        have hh := hH y h0 h1 h2 h3
        rw [heval y h0 h1 h2 h3]
        exact ⟨hh.1, hh.2.1⟩
      · intro y h0 h1 h2 h3 hz
        have hh := hH y h0 h1 h2 h3
        rw [heval y h0 h1 h2 h3]
        exact hh.2.2.1 hz
      · intro y h0 h1 h2 h3
        have hh := hH y h0 h1 h2 h3
        rw [heval y h0 h1 h2 h3]
        have hη : (2:ℝ) ^ (-(2 * (((C+1):ℕ) : ℤ) + 2)) = (2:ℝ) ^ (-(2 * (((C+2):ℕ) : ℤ))) := by
          rw [show (-(2 * (((C+1):ℕ) : ℤ) + 2)) = (-(2 * (((C+2):ℕ) : ℤ))) from by
            push_cast
            ring]
        have hpos : (0:ℝ) ≤ (2:ℝ) ^ (-(2 * (((C+2):ℕ) : ℤ))) := by positivity
        rw [hη] at hh
        linarith [hh.2.2.2]
  exact hmain
  /- @proof-region region.target-node.session.5c749865349fc763 end -/

end Statlib.Imported

