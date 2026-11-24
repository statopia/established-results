import Lean
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Main

namespace PaperProofTasks.job_paper_536ca7b617ad43d59d0980b8aab5669b

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

theorem paper_536ca7b617ad43d59d0980b8aab5669b
    {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
    (hX2 : ∀ j, MemLp (X j) 2 ℙ)
    (hBint : Integrable (fun ω => Bhat D X y ω) ℙ)
    (hSint : ∀ H : E,
      Integrable (fun ω => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω) H) • X j ω) ℙ)
    (Mstar Mtilde : E) (ω : Ω)
    (lamLR lamSP lamGEO lamAR φ : ℝ) (t : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hlamGEO : 0 ≤ lamGEO)
    (hlamAR : 0 ≤ lamAR)
    (hphi : |φ| < 1)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + if 0 < I_SP.card then (1 : ℝ) else 0))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + if 0 < I_LR.card then (1 : ℝ) else 0))
    (hmin : ∀ M : E,
      Ltilde D X y ℙ ω Mtilde + Rpen F lamLR lamSP I_LR I_SP Mtilde
          + Qpen F lamGEO lamAR I_GEO φ t Lg Mtilde ≤
        Ltilde D X y ℙ ω M + Rpen F lamLR lamSP I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ t Lg M) :
    ‖Mtilde - Mstar‖ ≤
        min (oracleBound1 (xiVal D X y ℙ Mstar I_LR I_SP ω)
                (PsiComplex F lamLR lamSP I_LR I_SP Mstar) μ
                (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar))
            (oracleBound2 (xiVal D X y ℙ Mstar I_LR I_SP ω) μ
                (Rpen F lamLR lamSP I_LR I_SP Mstar)
                (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar))
      ∧
      Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar) ≤
        Qpen F lamGEO lamAR I_GEO φ t Lg Mstar
          + (xiVal D X y ℙ Mstar I_LR I_SP ω
              + 2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar) ^ 2 / (8 * μ)
:= by
  /- @proof-region region.root.604b271a8f97 begin -/
  exact _root_.Statlib.Imported.heterogeneous_deterministic_bound (ℙ := ℙ)
    D F X y hX hy hX2 hBint hSint Mstar Mtilde ω
    lamLR lamSP lamGEO lamAR φ t I_LR I_SP I_GEO Lg hLg
    hlamGEO hlamAR hphi μ hμ hcurve htuneLR htuneSP hmin
  /- @proof-region region.root.604b271a8f97 end -/

end Statlib.Imported

