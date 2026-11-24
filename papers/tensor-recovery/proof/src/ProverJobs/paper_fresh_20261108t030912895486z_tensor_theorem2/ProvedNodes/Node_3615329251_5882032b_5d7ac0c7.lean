import Lean
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Vocabulary
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Base
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.ExternalNodes.Node_b54a79c8f8344b2b9866

namespace PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3615329251_5882032b : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (s : ↥D.loc) (Mloc : ↥D.loc → E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
    (hX2 : ∀ j, MemLp (X j) 2 ℙ)
    (hBint : Integrable (fun ω => Bhat D X y ω) ℙ)
    (hSint : ∀ H : E,
      Integrable (fun ω => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω) H) • X j ω) ℙ)
    (lamGEO lamAR φ : ℝ) (tmode : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hphi : |φ| < 1) (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (ωLR ωSP ωF : ℝ → ℝ)
    (Mtilde : ℝ → Ω → E)
    (t : ℝ) (ht : 1 ≤ t) (hactive : 0 < I_LR.card + I_SP.card)
    (hmin : ∀ (ω : Ω) (M : E),
      Ltilde D X y ℙ ω (Mtilde t ω)
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP
              (Mtilde t ω)
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω) ≤
        Ltilde D X y ℙ ω M
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg M),
    ∀ ω : Ω, ω ∈ ScoreEvent D F X y ℙ I_LR I_SP ωLR ωSP ωF t →
      ‖Mtilde t ω - Mloc s‖ ≤
          min (oracleBound1 (xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t)
                  (PsiStat F I_LR I_SP (Mloc s) ωLR ωSP t) μ
                  (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)))
              (oracleBound2 (xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t) μ
                  (Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t)
                      I_LR I_SP (Mloc s))
                  (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)))
        ∧
        Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s) ≤
          Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
            + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ) := by
  /- @proof-region region.target-node.session.9bb2256356afd47f begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F s Mloc X y
  intro hX hy hX2 hBint hSint lamGEO lamAR φ tmode I_LR I_SP I_GEO Lg hLg hphi hlamGEO hlamAR
  intro μ hμ hcurve ωLR ωSP ωF Mtilde t ht hactive hmin
  intro ω hω
  have hmem : (0 < I_LR.card → WLR F I_LR (Zscore D X y ℙ ω) ≤ ωLR t) ∧
      (0 < I_SP.card → WSP F I_SP (Zscore D X y ℙ ω) ≤ ωSP t) := by
    simpa only [ScoreEvent, if_pos hactive, Set.mem_setOf_eq] using hω
  have htuneLR : 0 < I_LR.card → lamLRstat I_LR I_SP ωLR t * (I_LR.card : ℝ) ≥ WLR F I_LR (Zscore D X y ℙ ω) / (1 + (if 0 < I_SP.card then (1:ℝ) else 0)) := by
    intro hLR
    have hWLR : WLR F I_LR (Zscore D X y ℙ ω) ≤ ωLR t := hmem.1 hLR
    have hIne : ¬ I_LR.card = 0 := by omega
    have hKne : (I_LR.card : ℝ) ≠ 0 := by exact_mod_cast hIne
    simp only [lamLRstat, if_neg hIne]
    by_cases hSP : 0 < I_SP.card
    · simp only [if_pos hSP]
      have hL : ωLR t / (2 * (I_LR.card : ℝ)) * (I_LR.card : ℝ) = ωLR t / 2 := by
        field_simp
      rw [hL]
      linarith [hWLR]
    · simp only [if_neg hSP]
      have hL : ωLR t / (I_LR.card : ℝ) * (I_LR.card : ℝ) = ωLR t := by
        field_simp
      rw [hL]
      linarith [hWLR]
  have htuneSP : 0 < I_SP.card → lamSPstat I_LR I_SP ωSP t * (I_SP.card : ℝ) ≥ WSP F I_SP (Zscore D X y ℙ ω) / (1 + (if 0 < I_LR.card then (1:ℝ) else 0)) := by
    intro hSP
    have hWSP : WSP F I_SP (Zscore D X y ℙ ω) ≤ ωSP t := hmem.2 hSP
    have hIne : ¬ I_SP.card = 0 := by omega
    have hKne : (I_SP.card : ℝ) ≠ 0 := by exact_mod_cast hIne
    simp only [lamSPstat, if_neg hIne]
    by_cases hLR : 0 < I_LR.card
    · simp only [if_pos hLR]
      have hL : ωSP t / (2 * (I_SP.card : ℝ)) * (I_SP.card : ℝ) = ωSP t / 2 := by
        field_simp
      rw [hL]
      linarith [hWSP]
    · simp only [if_neg hLR]
      have hL : ωSP t / (I_SP.card : ℝ) * (I_SP.card : ℝ) = ωSP t := by
        field_simp
      rw [hL]
      linarith [hWSP]
  have hres := PaperProofTasks.job_paper_536ca7b617ad43d59d0980b8aab5669b.Statlib.Imported.paper_536ca7b617ad43d59d0980b8aab5669b
    D F X y hX hy hX2 hBint hSint (Mloc s) (Mtilde t ω) ω
    (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) lamGEO lamAR φ tmode
    I_LR I_SP I_GEO Lg hLg hlamGEO hlamAR hphi μ hμ hcurve htuneLR htuneSP (hmin ω)
  have hxi : xiVal D X y ℙ (Mloc s) I_LR I_SP ω = xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t := by
    simp only [xiVal, xiStat, if_pos hactive]
  have heta : etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t
      = xiVal D X y ℙ (Mloc s) I_LR I_SP ω + 2 * PsiComplex F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP (Mloc s) := by
    simp only [etaStat, PsiStat, hxi]
  obtain ⟨h1, h2⟩ := hres
  refine ⟨?_, ?_⟩
  · simpa only [hxi, PsiStat] using h1
  · simpa only [← heta] using h2
  /- @proof-region region.target-node.session.9bb2256356afd47f end -/

end Statlib.Imported

