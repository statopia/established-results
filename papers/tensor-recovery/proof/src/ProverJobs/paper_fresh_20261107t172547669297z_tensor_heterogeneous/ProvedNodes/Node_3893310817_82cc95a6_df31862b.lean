import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3782139043_d3aaaf1a_be1d9e72
open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3893310817_82cc95a6 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (Mstar : E) (ω : Ω)
    (lamLR lamSP φ : ℝ) (t : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + if 0 < I_SP.card then (1 : ℝ) else 0))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + if 0 < I_LR.card then (1 : ℝ) else 0))
    (H : E),
    - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H ≤
      xiVal D X y ℙ Mstar I_LR I_SP ω * ‖H‖ +
        Rpen F lamLR lamSP I_LR I_SP H := by
  /- @proof-region region.target-node.session.d7f6dc9dbb17544c begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F X y Mstar ω lamLR lamSP φ t I_LR I_SP I_GEO Lg htuneLR htuneSP H
  by_cases hne : 0 < I_LR.card + I_SP.card
  · rw [xiVal, if_pos hne]
    have hkey :
        (2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω =
          ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) +
            Zscore D X y ℙ ω := by
      rw [Zscore]
      module
    have hbias :
        -inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H ≤
          biasB D X y ℙ Mstar * ‖H‖ := by
      have h :=
        real_inner_le_norm (-((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ)) H
      rw [inner_neg_left, norm_neg] at h
      rw [biasB]
      exact h
    have hnoise :
        -inner ℝ (Zscore D X y ℙ ω) H ≤ Rpen F lamLR lamSP I_LR I_SP H := by
      exact statopia_math_node_3782139043_d3aaaf1a D F X y ω lamLR lamSP I_LR I_SP
        htuneLR htuneSP hne H
    rw [hkey, inner_add_left, neg_add]
    linarith [hbias, hnoise]
  · have hLR0 : I_LR.card = 0 := by omega
    have hSP0 : I_SP.card = 0 := by omega
    have hLR : I_LR = ∅ := Finset.card_eq_zero.mp hLR0
    have hSP : I_SP = ∅ := Finset.card_eq_zero.mp hSP0
    have hR : Rpen F lamLR lamSP I_LR I_SP H = 0 := by
      rw [hLR, hSP]
      simp [Rpen, RLR, RSP]
    rw [xiVal, if_neg hne, hR, add_zero]
    have hnorm :
        ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ ≤
          biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖ := by
      have hkey :
          (2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω =
            ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) +
              Zscore D X y ℙ ω := by
        rw [Zscore]
        module
      rw [hkey, biasB]
      exact norm_add_le _ _
    have hle :
        -inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H ≤
          ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ * ‖H‖ := by
      have h :=
        real_inner_le_norm (-((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω)) H
      rw [inner_neg_left, norm_neg] at h
      exact h
    calc
      -inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
          ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ * ‖H‖ := hle
      _ ≤ (biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖) * ‖H‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg H)
  /- @proof-region region.target-node.session.d7f6dc9dbb17544c end -/

end Statlib.Imported
