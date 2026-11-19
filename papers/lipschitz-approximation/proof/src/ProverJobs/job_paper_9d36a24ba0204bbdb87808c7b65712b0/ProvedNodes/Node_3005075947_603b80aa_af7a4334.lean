import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1899681843_128fb315_2cd62390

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
theorem statopia_math_node_3005075947_603b80aa : ssnpNorm
        (admissibleIdx
          (!![1, 1; 1, -1; -1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
          (![0, 0, 0] : Fin 3 → ℝ))
        ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2)))
        (!![1, 1; 1, -1; -1, 1] : Matrix (Fin 3) (Fin 2) ℝ) *
      ssnpNorm
        (admissibleIdx
          (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
             0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
          (![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0] : Fin 6 → ℝ))
        (admissibleIdx
          (!![1, 1; 1, -1; -1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
          (![0, 0, 0] : Fin 3 → ℝ))
        (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
           0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
      ≤ 1 := by
  /- @proof-region region.target-node.session.7c7e86e743b81784 begin -/
  let Wifc : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1]
  let bifc : Fin 3 → ℝ := ![0, 0, 0]
  let Wini : Matrix (Fin 6) (Fin 3) ℝ :=
    !![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
       0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2]
  let bini : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0]
  change ssnpNorm (admissibleIdx Wifc bifc) {(Finset.univ : Finset (Fin 2))} Wifc
      * ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini ≤ 1
  have hssnp_le : ∀ {m n : ℕ} (Irows : Finset (Finset (Fin m)))
      (Jcols : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ) (M : ℝ), 0 ≤ M →
      (∀ I ∈ Irows, ∀ J ∈ Jcols,
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m))
          (fun j : ↥J => (j : Fin n))) ≤ M) →
      ssnpNorm Irows Jcols W ≤ M := by
    intro m n Irows Jcols W M hM hb
    unfold ssnpNorm
    apply Real.sSup_le _ hM
    rintro c ⟨I, hI, J, hJ, hc⟩
    rw [hc]
    exact hb I hI J hJ
  have hopnorm_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (A : Matrix ι κ ℝ) (M : ℝ), 0 ≤ M →
      (∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ M) →
      opNormSpectral A ≤ M := by
    intro ι κ _ _ A M hM hb
    unfold opNormSpectral
    apply Real.sSup_le _ hM
    rintro c ⟨x, hx, hc⟩
    rw [hc]
    exact hb x hx
  have hIfc : ssnpNorm (admissibleIdx Wifc bifc) {(Finset.univ : Finset (Fin 2))} Wifc
      ≤ Real.sqrt 2 := by
    have hcol2 : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
        (∑ j, g j) = g ⟨0, Finset.mem_univ 0⟩ + g ⟨1, Finset.mem_univ 1⟩ := by
      intro g
      have h1 : (∑ j : ↥(Finset.univ : Finset (Fin 2)), g j)
          = ∑ j ∈ (Finset.univ : Finset (Fin 2)).attach, g j := by
        rw [Finset.univ_eq_attach (Finset.univ : Finset (Fin 2))]
      have h2 : (∑ j ∈ (Finset.univ : Finset (Fin 2)).attach, g j)
          = ∑ j ∈ (Finset.univ : Finset (Fin 2)).attach,
              g ⟨j.1, Finset.mem_univ j.1⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg g (Subtype.ext rfl)
      have h3 : (∑ j ∈ (Finset.univ : Finset (Fin 2)).attach,
            g ⟨j.1, Finset.mem_univ j.1⟩)
          = ∑ k ∈ (Finset.univ : Finset (Fin 2)), g ⟨k, Finset.mem_univ k⟩ := by
        exact Finset.sum_attach (Finset.univ : Finset (Fin 2))
          (fun k => g ⟨k, Finset.mem_univ k⟩)
      rw [h1, h2, h3, Fin.sum_univ_two]
    apply hssnp_le
    · exact Real.sqrt_nonneg 2
    · intro I hI J hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      have hstruct : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          (Wifc i, bifc i) ≠ -(Wifc j, bifc j) := by
        have h := hI
        unfold admissibleIdx at h
        rw [Finset.mem_filter] at h
        exact h.2
      have h12 : ¬ ((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I) := by
        rintro ⟨h1, h2⟩
        have hne : (1 : Fin 3) ≠ 2 := by decide
        exact hstruct 1 h1 2 h2 hne (by
          show (Wifc 1, bifc 1) = (-(Wifc 2), -(bifc 2))
          rw [Prod.mk.injEq]
          constructor
          · funext k; fin_cases k <;> simp [Wifc]
          · simp [bifc])
      apply hopnorm_le
      · exact Real.sqrt_nonneg 2
      · intro x hx
        simp only [Matrix.submatrix_apply]
        set a : ℝ := x ⟨0, Finset.mem_univ 0⟩ with ha
        set b : ℝ := x ⟨1, Finset.mem_univ 1⟩ with hb
        have hab : a ^ 2 + b ^ 2 = 1 := by
          have hh : (∑ j : ↥(Finset.univ : Finset (Fin 2)), x j ^ 2)
              = x ⟨0, Finset.mem_univ 0⟩ ^ 2 + x ⟨1, Finset.mem_univ 1⟩ ^ 2 := by
            simpa using hcol2 (fun j => x j ^ 2)
          rw [hh] at hx
          rw [← ha, ← hb] at hx
          exact hx
        have hinner : ∀ i : Fin 3,
            (∑ j : ↥(Finset.univ : Finset (Fin 2)), Wifc i (↑j) * x j)
              = Wifc i 0 * a + Wifc i 1 * b := by
          intro i
          have hh : (∑ j : ↥(Finset.univ : Finset (Fin 2)), Wifc i (↑j) * x j)
              = Wifc i 0 * x ⟨0, Finset.mem_univ 0⟩ + Wifc i 1 * x ⟨1, Finset.mem_univ 1⟩ := by
            simpa using hcol2 (fun j => Wifc i (↑j) * x j)
          rw [hh, ← ha, ← hb]
        have hsumI : ∀ G : Fin 3 → ℝ, (∑ i : ↥I, G (↑i)) = ∑ i ∈ I, G i := by
          intro G
          rw [Finset.univ_eq_attach I, Finset.sum_attach I G]
        have hrewrite : (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin 2)),
              Wifc (↑i) (↑j) * x j) ^ 2)
            = ∑ i ∈ I, (Wifc i 0 * a + Wifc i 1 * b) ^ 2 := by
          have step1 : (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin 2)),
                Wifc (↑i) (↑j) * x j) ^ 2)
              = ∑ i : ↥I, (Wifc (↑i) 0 * a + Wifc (↑i) 1 * b) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hinner (↑i)]
          rw [step1, hsumI (fun i => (Wifc i 0 * a + Wifc i 1 * b) ^ 2)]
        have hFle : ∀ (J : Finset (Fin 3)), I ⊆ J →
            ∑ i ∈ I, (Wifc i 0 * a + Wifc i 1 * b) ^ 2
              ≤ ∑ i ∈ J, (Wifc i 0 * a + Wifc i 1 * b) ^ 2 := by
          intro J hsub
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
        rw [hrewrite]
        have hw00 : Wifc 0 0 = 1 := by simp [Wifc]
        have hw01 : Wifc 0 1 = 1 := by simp [Wifc]
        have hw10 : Wifc 1 0 = 1 := by simp [Wifc]
        have hw11 : Wifc 1 1 = -1 := by simp [Wifc]
        have hw20 : Wifc 2 0 = -1 := by simp [Wifc]
        have hw21 : Wifc 2 1 = 1 := by simp [Wifc]
        have hbound : ∑ i ∈ I, (Wifc i 0 * a + Wifc i 1 * b) ^ 2 ≤ 2 := by
          rcases not_and_or.mp h12 with h1not | h2not
          · have hsub : I ⊆ ({0, 2} : Finset (Fin 3)) := by
              intro i hi
              fin_cases i
              · simp
              · exact absurd hi h1not
              · simp
            have h02 : ∑ i ∈ ({0, 2} : Finset (Fin 3)),
                (Wifc i 0 * a + Wifc i 1 * b) ^ 2 ≤ 2 := by
              have hexp : (∑ i ∈ ({0, 2} : Finset (Fin 3)),
                    (Wifc i 0 * a + Wifc i 1 * b) ^ 2)
                  = (Wifc 0 0 * a + Wifc 0 1 * b) ^ 2
                    + (Wifc 2 0 * a + Wifc 2 1 * b) ^ 2 := by
                simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
                  Finset.sum_singleton]
              rw [hexp, hw00, hw01, hw20, hw21]
              nlinarith [hab]
            linarith [hFle ({0, 2} : Finset (Fin 3)) hsub, h02]
          · have hsub : I ⊆ ({0, 1} : Finset (Fin 3)) := by
              intro i hi
              fin_cases i
              · simp
              · simp
              · exact absurd hi h2not
            have h01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)),
                (Wifc i 0 * a + Wifc i 1 * b) ^ 2 ≤ 2 := by
              have hexp : (∑ i ∈ ({0, 1} : Finset (Fin 3)),
                    (Wifc i 0 * a + Wifc i 1 * b) ^ 2)
                  = (Wifc 0 0 * a + Wifc 0 1 * b) ^ 2
                    + (Wifc 1 0 * a + Wifc 1 1 * b) ^ 2 := by
                simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
                  Finset.sum_singleton]
              rw [hexp, hw00, hw01, hw10, hw11]
              nlinarith [hab]
            linarith [hFle ({0, 1} : Finset (Fin 3)) hsub, h01]
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ∑ i ∈ I,
            (Wifc i 0 * a + Wifc i 1 * b) ^ 2 from
          Finset.sum_nonneg (fun i _ => sq_nonneg _)) with hS | hS
        · rw [← hS, Real.sqrt_zero]; exact Real.sqrt_nonneg 2
        · rw [Real.sqrt_le_sqrt_iff' hS]; exact hbound
  have hIni : ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini
      ≤ 1 / Real.sqrt 2 := statopia_math_node_1899681843_128fb315
  have hLIni0 : (0 : ℝ) ≤
      ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini := by
    unfold ssnpNorm
    apply Real.sSup_nonneg
    rintro c ⟨I, hI, J, hJ, hc⟩
    rw [hc]
    unfold opNormSpectral
    apply Real.sSup_nonneg
    rintro d ⟨x, hx, hd⟩
    rw [hd]
    exact Real.sqrt_nonneg _
  have hfac : ssnpNorm (admissibleIdx Wifc bifc) {(Finset.univ : Finset (Fin 2))} Wifc
      * ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini
      ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
    mul_le_mul hIfc hIni hLIni0 (Real.sqrt_nonneg 2)
  have hsq : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  linarith [hfac, hsq]
  /- @proof-region region.target-node.session.7c7e86e743b81784 end -/

end Statlib.Imported

