import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_124871735_c0d03ec6_736c5603
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2851232268_70a9b5a2_7b2f6b1f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_347961510_78744c38_a26667db
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3893310817_82cc95a6_df31862b
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_4197509073_ddcdc5dc_325fb204
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_661690433_af59b830_a0b23e3b
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_755660480_eeb1d56f_ed167416








open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_260531927_35bed4c0 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (Mstar Mtilde : E) (ω : Ω)
    (lamLR lamSP lamGEO lamAR φ : ℝ) (t : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hSint : ∀ H : E,
      Integrable (fun ω' => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) • X j ω') ℙ)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (hLR : I_LR.Nonempty → 0 ≤ lamLR) (hSP : I_SP.Nonempty → 0 ≤ lamSP)
    (hscore : ∀ H : E,
      - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H ≤
        xiVal D X y ℙ Mstar I_LR I_SP ω * ‖H‖ + Rpen F lamLR lamSP I_LR I_SP H)
    (hmin : ∀ M : E,
      Ltilde D X y ℙ ω Mtilde + Rpen F lamLR lamSP I_LR I_SP Mtilde
          + Qpen F lamGEO lamAR I_GEO φ t Lg Mtilde ≤
        Ltilde D X y ℙ ω M + Rpen F lamLR lamSP I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ t Lg M),
    μ * ‖Mtilde - Mstar‖ ^ 2 ≤
      xiVal D X y ℙ Mstar I_LR I_SP ω * ‖Mtilde - Mstar‖
        + 2 * Rpen F lamLR lamSP I_LR I_SP Mstar
        + Qpen F lamGEO lamAR I_GEO φ t Lg Mstar := by
  /- @proof-region region.target-node.session.1560e02c884806e0 begin -/
  intro k d E _ _ _ _ Omega _ P _ D F X y Mstar Mtilde omega
    lamLR lamSP lamGEO lamAR phi t I_LR I_SP I_GEO Lg hSint mu hmu
    hcurve hLg hlamGEO hlamAR hLR hSP hscore hmin
  haveI : Module.Finite ℝ (Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ) := inferInstance
  haveI : Module.Finite ℝ E :=
    Module.Finite.of_surjective (F.unf t).symm.toLinearMap (F.unf t).symm.surjective
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hexp := (statopia_math_node_661690433_af59b830 D X y omega mu hSint hmu hcurve).2.1.1
  have hR := statopia_math_node_124871735_c0d03ec6 F lamLR lamSP I_LR I_SP hLR hSP
  have hQnn : 0 ≤ Qpen F lamGEO lamAR I_GEO phi t Lg Mtilde := by
    obtain ⟨_, -, -, -, -, -, -, -, hQnnB, -, -⟩ :=
      statopia_math_node_4197509073_ddcdc5dc F lamGEO lamAR phi t I_GEO Lg hlamGEO hlamAR hLg
    exact hQnnB Mtilde
  have hexpΔ : Ltilde D X y P omega Mtilde
      = Ltilde D X y P omega Mstar
        + inner ℝ ((2 : ℝ) • Sfun D X P Mstar - (2 : ℝ) • Bhat D X y omega) (Mtilde - Mstar)
        + inner ℝ (Mtilde - Mstar) (Sfun D X P (Mtilde - Mstar)) := by
    have hsub : Mstar + (Mtilde - Mstar) = Mtilde := by abel
    have h := hexp Mstar (Mtilde - Mstar)
    simpa [hsub] using h
  have hkey : mu * ‖Mtilde - Mstar‖ ^ 2 ≤
      - inner ℝ ((2 : ℝ) • Sfun D X P Mstar - (2 : ℝ) • Bhat D X y omega) (Mtilde - Mstar)
        + (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde)
        + (Qpen F lamGEO lamAR I_GEO phi t Lg Mstar
            - Qpen F lamGEO lamAR I_GEO phi t Lg Mtilde) := by
    have hbre := hcurve (Mtilde - Mstar)
    have hsum := hmin Mstar
    rw [hexpΔ] at hsum
    linarith
  have hsc := hscore (Mtilde - Mstar)
  have hRAB := hR.2.2.2.2.2 Mtilde Mstar
  linarith [hkey, hsc, hRAB, hQnn]
  /- @proof-region region.target-node.session.1560e02c884806e0 end -/

end Statlib.Imported
