import Lean
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Vocabulary
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.ProvedNodes
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Base

namespace PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

theorem Theorem_2_thm_independent_trace_recovery_statistical_recovery_under_independent_trace_regression
    {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (s : ↥D.loc) (Mloc : ↥D.loc → E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (ε : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hε : ∀ j, Measurable (ε j)) (hy : ∀ j, Measurable (y j))
    (hreg : ∀ (j : Σ v : ↥D.loc, Fin (D.mc v)) (ω : Ω),
      y j ω = inner ℝ (X j ω) (Mloc j.1) + ε j ω)
    (hnoise : ∀ j, CondMeanZero ℙ (X j) (ε j))
    (hX2 : ∀ j, MemLp (X j) 2 ℙ)
    (hBint : Integrable (fun ω => Bhat D X y ω) ℙ)
    (hSint : ∀ H : E,
      Integrable (fun ω => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω) H) • X j ω) ℙ)
    (hindep : ProbabilityTheory.iIndepFun
      (fun j : ↥(Jidx D) => fun ω => (X j.1 ω, ε j.1 ω)) ℙ)
    (lamGEO lamAR φ : ℝ) (tmode : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hphi : |φ| < 1) (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (ωLR ωSP ωF : ℝ → ℝ)
    (hscore : ∀ t : ℝ, 1 ≤ t →
      1 - 2 * Real.exp (-t) ≤
        ℙ.real (ScoreEvent D F X y ℙ I_LR I_SP ωLR ωSP ωF t))
    (Mtilde : ℝ → Ω → E)
    (hmin : ∀ (t : ℝ), 1 ≤ t → ∀ (ω : Ω) (M : E),
      Ltilde D X y ℙ ω (Mtilde t ω)
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP
              (Mtilde t ω)
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω) ≤
        Ltilde D X y ℙ ω M
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg M) :
    ∀ t : ℝ, 1 ≤ t →
      1 - 2 * Real.exp (-t) ≤
        ℙ.real {ω : Ω |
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
              + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ)}
:= by
  /- @proof-region region.root.e7a58d9f0d09 begin -/
  intro t ht
  refine le_trans (hscore t ht) ?_
  refine MeasureTheory.measureReal_mono ?_ (measure_ne_top ℙ _)
  intro ω hω
  by_cases hK : 0 < I_LR.card + I_SP.card
  · exact statopia_math_node_3615329251_5882032b D F s Mloc X y
      hX hy hX2 hBint hSint lamGEO lamAR φ tmode I_LR I_SP I_GEO Lg hLg hphi
      hlamGEO hlamAR μ hμ hcurve ωLR ωSP ωF Mtilde t ht hK (hmin t ht) ω hω
  · have hcard : I_LR.card + I_SP.card = 0 := by omega
    exact statopia_math_node_1019889822_9ad9f386 D F s Mloc X y
      hX hy hX2 hBint hSint lamGEO lamAR φ tmode I_LR I_SP I_GEO Lg hLg hphi
      hlamGEO hlamAR μ hμ hcurve ωLR ωSP ωF Mtilde t ht hcard (hmin t ht) hω
  /- @proof-region region.root.e7a58d9f0d09 end -/

end Statlib.Imported

-- Paper root revision 048c40e3-2c4d-4dbb-b59f-a6413b3bf56c

