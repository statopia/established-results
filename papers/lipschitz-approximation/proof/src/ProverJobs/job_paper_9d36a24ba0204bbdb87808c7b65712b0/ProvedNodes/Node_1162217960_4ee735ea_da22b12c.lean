import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2875420843_94d720c8_535c0fa7
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3005075947_603b80aa_af7a4334

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported
open Matrix
open scoped Matrix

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
theorem statopia_math_node_1162217960_4ee735ea : ∀ (C : ℕ),
    (let a : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i
     let Wref : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun i =>
       !![ -1, -1, 0, 0, 0, 0;
           1, 1, 0, 0, 0, 0;
           a i, a i, 1, 0, 0, 0;
           0, 0, 0, -1, -1, 0;
           0, 0, 0, 1, 1, 0;
           0, 0, 0, a i, a i, 1]
     let bref : ℕ → Fin 6 → ℝ := fun i =>
       ![a (i + 1), -(a (i + 1)), -(a i * a i), a (i + 1), -(a (i + 1)), -(a i * a i)]
     let Wini : Matrix (Fin 6) (Fin 3) ℝ :=
       !![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
          0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2]
     let bini : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0]
     let Wrd : ℕ → Matrix (Fin 1) (Fin 6) ℝ := fun D =>
       !![a D, a D, 1, -(a D), -(a D), -1]
     let brd : ℕ → Fin 1 → ℝ := fun _ _ => 0
     let Wifc : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1]
     let bifc : Fin 3 → ℝ := ![0, 0, 0]
     let Nch : (k : ℕ) → Net 6 k := fun k =>
       Nat.rec (motive := fun n => Net 6 n)
         (Net.base 6 (Wrd (C + 1)) (brd (C + 1)))
         (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k
     (Net.step 3 Wifc bifc (Net.step 6 Wini bini (Nch C))).rho ≤ 3) := by
  /- @proof-region region.target-node.session.85c8fb58bc816395 begin -/
  intro C a Wref bref Wini bini Wrd brd Wifc bifc Nch
  simp only [Net.rho, Net.rhoAux]
  have hssnp_nonneg : ∀ {nr nc : ℕ} (I : Finset (Finset (Fin nr)))
      (J : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ), 0 ≤ ssnpNorm I J W := by
    intro nr nc I J W
    unfold ssnpNorm
    apply Real.sSup_nonneg
    rintro c ⟨Ii, -, Ji, -, rfl⟩
    unfold opNormSpectral
    apply Real.sSup_nonneg
    rintro c' ⟨x, -, rfl⟩
    exact Real.sqrt_nonneg _
  have hrho : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))), 0 ≤ N.rhoAux I0 := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0
        simp only [Net.rhoAux]
        exact hssnp_nonneg _ _ _
    | step m W b rest ih =>
        intro I0
        simp only [Net.rhoAux]
        exact mul_nonneg (hssnp_nonneg _ _ _) (ih (admissibleIdx W b))
  have hAB : ssnpNorm (admissibleIdx Wifc bifc) {Finset.univ} Wifc *
      ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini ≤ 1 :=
    statopia_math_node_3005075947_603b80aa
  have hR0 : 0 ≤ (Nch C).rhoAux (admissibleIdx Wini bini) :=
    hrho 6 C (Nch C) (admissibleIdx Wini bini)
  have hR : (Nch C).rhoAux (admissibleIdx Wini bini) ≤ 3 :=
    statopia_math_node_2875420843_94d720c8 C
  calc ssnpNorm (admissibleIdx Wifc bifc) {Finset.univ} Wifc *
        (ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini *
          (Nch C).rhoAux (admissibleIdx Wini bini))
      = (ssnpNorm (admissibleIdx Wifc bifc) {Finset.univ} Wifc *
          ssnpNorm (admissibleIdx Wini bini) (admissibleIdx Wifc bifc) Wini) *
          (Nch C).rhoAux (admissibleIdx Wini bini) := by ring
    _ ≤ 1 * 3 := mul_le_mul hAB hR hR0 (by norm_num)
    _ ≤ 3 := by norm_num
  /- @proof-region region.target-node.session.85c8fb58bc816395 end -/

end Statlib.Imported

