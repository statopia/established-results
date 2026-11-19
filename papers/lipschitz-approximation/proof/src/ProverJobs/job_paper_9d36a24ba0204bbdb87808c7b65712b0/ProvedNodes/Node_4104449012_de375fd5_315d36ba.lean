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
theorem statopia_math_node_4104449012_de375fd5 : ∀ {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ)
    (b : Fin 1 → ℝ) (I0 : Finset (Finset (Fin d))),
    ssnpNorm (admissibleIdx W (fun _ => b 0 + 3 / 8)) I0 W
        * ssnpNorm {(Finset.univ : Finset (Fin 1))} (admissibleIdx W (fun _ => b 0 + 3 / 8))
            (fun _ _ => (1 : ℝ))
      ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := by
  /- @proof-region region.target-node.session.a4ac5e1e69f6bc72 begin -/
  intro d W b I0
  classical
  set b' : Fin 1 → ℝ := fun _ => b 0 + 3 / 8 with hb'
  set W1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (1 : ℝ) with hW1
  haveI : Subsingleton (Fin 1) :=
    ⟨fun i j => Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)⟩
  have hcases : ∀ I : Finset (Fin 1), I = ∅ ∨ I = Finset.univ := by
    intro I
    rcases Finset.eq_empty_or_nonempty I with h | ⟨x, hx⟩
    · exact Or.inl h
    · refine Or.inr (Finset.eq_univ_iff_forall.mpr ?_)
      intro y
      rw [Subsingleton.elim y x]
      exact hx
  have hop_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    rw [opNormSpectral]
    refine Real.sSup_nonneg (fun c hc => ?_)
    obtain ⟨x, -, rfl⟩ := hc
    exact Real.sqrt_nonneg _
  have hop_zero : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [IsEmpty ι] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ 0 := by
    intro ι κ _ _ _ A
    rw [opNormSpectral]
    refine Real.sSup_le (fun c hc => ?_) (le_refl 0)
    obtain ⟨x, -, rfl⟩ := hc
    have hz : (∑ i : ι, (∑ j, A i j * x j) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact isEmptyElim i
    exact le_of_eq (by rw [hz, Real.sqrt_zero])
  have hop_one : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [Subsingleton ι] [Subsingleton κ]
      (A : Matrix ι κ ℝ), (∀ i j, A i j = 1) → opNormSpectral A ≤ 1 := by
    intro ι κ _ _ _ _ A hA
    rw [opNormSpectral]
    refine Real.sSup_le (fun c hc => ?_) zero_le_one
    obtain ⟨x, hx, rfl⟩ := hc
    have hcardκ : ((Fintype.card κ : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton κ))
    have hcardι : ((Fintype.card ι : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton ι))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun _ : κ => (1 : ℝ)) x
    have hcs' : (∑ j : κ, x j) ^ 2 ≤ (∑ _j : κ, (1 : ℝ)) * (∑ j : κ, x j ^ 2) := by
      simpa using hcs
    have hb1 : (∑ _j : κ, (1 : ℝ)) ≤ 1 := by
      have h2' : (∑ _j : κ, (1 : ℝ)) = ((Fintype.card κ : ℕ) : ℝ) := by simp
      rw [h2']
      exact hcardκ
    have hb0 : (0 : ℝ) ≤ ∑ _j : κ, (1 : ℝ) := by
      have h2' : (∑ _j : κ, (1 : ℝ)) = ((Fintype.card κ : ℕ) : ℝ) := by simp
      rw [h2']
      positivity
    have hκsq : (∑ j : κ, x j) ^ 2 ≤ 1 := by nlinarith [hcs', hx, hb1, hb0]
    have hterm : ∀ i : ι, (∑ j, A i j * x j) ^ 2 ≤ 1 := by
      intro i
      have hrow : (∑ j, A i j * x j) = ∑ j, x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hA i j, one_mul]
      rw [hrow]
      exact hκsq
    have hsum : (∑ i : ι, (∑ j, A i j * x j) ^ 2) ≤ 1 := by
      have hle : (∑ i : ι, (∑ j, A i j * x j) ^ 2) ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      have h2' : (∑ _i : ι, (1 : ℝ)) = ((Fintype.card ι : ℕ) : ℝ) := by simp
      rw [h2'] at hle
      linarith
    calc Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
      _ = 1 := Real.sqrt_one
  have h0s : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := by
    rw [ssnpNorm]
    refine Real.sSup_nonneg (fun c hc => ?_)
    obtain ⟨I, -, J, -, rfl⟩ := hc
    exact hop_nonneg _
  have h1 : ssnpNorm (admissibleIdx W b') I0 W ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := by
    rw [ssnpNorm, ssnpNorm]
    refine Real.sSup_le (fun c hc => ?_) h0s
    obtain ⟨I, hI, J, hJ, rfl⟩ := hc
    rcases hcases I with hI' | hI'
    · rw [hI']
      haveI : IsEmpty ↥(∅ : Finset (Fin 1)) := Finset.isEmpty_coe_sort.mpr rfl
      exact le_trans (hop_zero _) h0s
    · rw [hI']
      refine le_csSup ?_ ⟨Finset.univ, Finset.mem_singleton_self _, J, hJ, rfl⟩
      rcases I0.eq_empty_or_nonempty with h0 | h0
      · refine ⟨0, ?_⟩
        rintro c ⟨I, _, J, hJ, _⟩
        rw [h0] at hJ
        exact absurd hJ (Finset.notMem_empty J)
      · obtain ⟨J0, hJ0, hmax⟩ := Finset.exists_max_image I0 (fun J : Finset (Fin d) =>
          opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
            (fun j : ↥J => (j : Fin d)))) h0
        refine ⟨opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
          (fun j : ↥J0 => (j : Fin d))), fun c hc => ?_⟩
        obtain ⟨I, hIsing, J, hJ, rfl⟩ := hc
        rw [Finset.mem_singleton] at hIsing
        subst hIsing
        exact hmax J hJ
  have h0c : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} (admissibleIdx W b') W1 := by
    rw [ssnpNorm]
    refine Real.sSup_nonneg (fun c hc => ?_)
    obtain ⟨I, -, J, -, rfl⟩ := hc
    exact hop_nonneg _
  have h2 : ssnpNorm {(Finset.univ : Finset (Fin 1))} (admissibleIdx W b') W1 ≤ 1 := by
    rw [ssnpNorm]
    refine Real.sSup_le (fun c hc => ?_) zero_le_one
    obtain ⟨I, hI, J, hJ, rfl⟩ := hc
    rw [Finset.mem_singleton] at hI
    subst hI
    haveI : Subsingleton ↥(Finset.univ : Finset (Fin 1)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    haveI : Subsingleton ↥J := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact hop_one _ (fun i j => by simp [Matrix.submatrix, hW1])
  calc ssnpNorm (admissibleIdx W b') I0 W *
        ssnpNorm {(Finset.univ : Finset (Fin 1))} (admissibleIdx W b') W1
      ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W * 1 := mul_le_mul h1 h2 h0c h0s
    _ = ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := mul_one _
  /- @proof-region region.target-node.session.a4ac5e1e69f6bc72 end -/

end Statlib.Imported

