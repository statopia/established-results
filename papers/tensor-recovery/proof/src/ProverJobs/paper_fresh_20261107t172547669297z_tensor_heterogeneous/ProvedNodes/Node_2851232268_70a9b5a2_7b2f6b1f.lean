import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_4007658740_17b05639_9f68736d

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2851232268_70a9b5a2 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k)) (Mstar : E)
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_LR.card then (1 : ℝ) else 0))),
    (∀ H : E,
        - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H ≤
          xiVal D X y ℙ Mstar I_LR I_SP ω * ‖H‖ + Rpen F lamLR lamSP I_LR I_SP H) ∧
      (I_LR.Nonempty → 0 ≤ lamLR) ∧ (I_SP.Nonempty → 0 ≤ lamSP) := by
  /- @proof-region region.target-node.session.88423884ea9c7cd8 begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F X y ω lamLR lamSP I_LR I_SP Mstar htuneLR htuneSP
  refine ⟨?_, ?_, ?_⟩
  · intro H
    by_cases hfam : 0 < I_LR.card + I_SP.card
    · have hxi : xiVal D X y ℙ Mstar I_LR I_SP ω = biasB D X y ℙ Mstar := by
        unfold xiVal
        rw [if_pos hfam]
      have hgrad : (2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω
          = ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) + Zscore D X y ℙ ω := by
        unfold Zscore
        simp only [smul_sub, neg_smul]
        abel
      have hval : - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
          = - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H
            - inner ℝ (Zscore D X y ℙ ω) H := by
        rw [hgrad, inner_add_left]
        ring
      have hβ : - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H
          ≤ biasB D X y ℙ Mstar * ‖H‖ := by
        calc - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H
            ≤ |inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H| := neg_le_abs _
          _ ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ‖ * ‖H‖ := by
              simpa using norm_inner_le_norm (𝕜 := ℝ) ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) H
          _ = biasB D X y ℙ Mstar * ‖H‖ := by rw [biasB]
      have hZ := statopia_math_node_4007658740_17b05639 (ℙ := ℙ) D F X y ω lamLR lamSP I_LR I_SP htuneLR htuneSP hfam H
      rw [hxi, hval]
      linarith [hβ, hZ]
    · have hsum0 : I_LR.card + I_SP.card = 0 := by omega
      have hLR0 : I_LR.card = 0 := by omega
      have hSP0 : I_SP.card = 0 := by omega
      have hLR : I_LR = ∅ := Finset.card_eq_zero.mp hLR0
      have hSP : I_SP = ∅ := Finset.card_eq_zero.mp hSP0
      have hxi : xiVal D X y ℙ Mstar I_LR I_SP ω = biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖ := by
        unfold xiVal
        rw [if_neg hfam]
      have hRpen : Rpen F lamLR lamSP I_LR I_SP H = 0 := by
        unfold Rpen RLR RSP
        rw [hLR, hSP]
        simp
      rw [hxi, hRpen]
      have hgrad : (2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω
          = ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) + Zscore D X y ℙ ω := by
        unfold Zscore
        simp only [smul_sub, neg_smul]
        abel
      have hle_norm : ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖
          ≤ biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖ := by
        rw [hgrad]
        calc ‖((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ) + Zscore D X y ℙ ω‖
            ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • BhatBar D X y ℙ‖ + ‖Zscore D X y ℙ ω‖ :=
              norm_add_le _ _
          _ = biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖ := by rw [biasB]
      have hCS : - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
          ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ * ‖H‖ := by
        calc - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
            ≤ |inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H| := neg_le_abs _
          _ ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ * ‖H‖ := by
              simpa using norm_inner_le_norm (𝕜 := ℝ) ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
      calc - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H
          ≤ ‖(2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω‖ * ‖H‖ := hCS
        _ ≤ (biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖) * ‖H‖ :=
            mul_le_mul_of_nonneg_right hle_norm (norm_nonneg H)
        _ = (biasB D X y ℙ Mstar + ‖Zscore D X y ℙ ω‖) * ‖H‖ + 0 := by ring
  · intro hne
    have hcard : 0 < I_LR.card := Finset.card_pos.mpr hne
    have hWnn : 0 ≤ WLR F I_LR (Zscore D X y ℙ ω) := by
      unfold WLR
      rw [dif_pos hne]
      obtain ⟨l, hl⟩ := hne
      exact le_trans (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _)
        (Finset.le_sup' (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y ℙ ω))) hl)
    have hden : (0 : ℝ) < 1 + (if 0 < I_SP.card then (1 : ℝ) else 0) := by
      have h1 : (0 : ℝ) ≤ (if 0 < I_SP.card then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    have hWR : (0 : ℝ) ≤ WLR F I_LR (Zscore D X y ℙ ω) / (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)) :=
      div_nonneg hWnn (le_of_lt hden)
    have ht := htuneLR hcard
    have hmul : (0 : ℝ) ≤ lamLR * (I_LR.card : ℝ) := le_trans hWR ht
    have hcardpos : (0 : ℝ) < (I_LR.card : ℝ) := by exact_mod_cast hcard
    exact le_of_mul_le_mul_right (by simpa using hmul) hcardpos
  · intro hne
    have hcard : 0 < I_SP.card := Finset.card_pos.mpr hne
    have hWnn : 0 ≤ WSP F I_SP (Zscore D X y ℙ ω) := by
      unfold WSP
      rw [dif_pos hne]
      obtain ⟨p, hp⟩ := hne
      refine le_trans ?_ (Finset.le_sup' (fun p => l2InfNorm (F.unf p (Zscore D X y ℙ ω))) hp)
      unfold l2InfNorm
      split_ifs with hm
      · obtain ⟨i, hi⟩ := hm
        exact le_trans (Real.sqrt_nonneg _)
          (Finset.le_sup' (fun i => rowL2 ((F.unf p (Zscore D X y ℙ ω)) i)) hi)
      · exact le_refl (0 : ℝ)
    have hden : (0 : ℝ) < 1 + (if 0 < I_LR.card then (1 : ℝ) else 0) := by
      have h1 : (0 : ℝ) ≤ (if 0 < I_LR.card then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    have hWR : (0 : ℝ) ≤ WSP F I_SP (Zscore D X y ℙ ω) / (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)) :=
      div_nonneg hWnn (le_of_lt hden)
    have ht := htuneSP hcard
    have hmul : (0 : ℝ) ≤ lamSP * (I_SP.card : ℝ) := le_trans hWR ht
    have hcardpos : (0 : ℝ) < (I_SP.card : ℝ) := by exact_mod_cast hcard
    exact le_of_mul_le_mul_right (by simpa using hmul) hcardpos
  /- @proof-region region.target-node.session.88423884ea9c7cd8 end -/

end Statlib.Imported
