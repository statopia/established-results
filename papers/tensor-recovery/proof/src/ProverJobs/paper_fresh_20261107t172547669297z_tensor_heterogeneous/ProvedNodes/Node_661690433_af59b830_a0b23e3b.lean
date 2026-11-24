import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_661690433_af59b830 : ∀ {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (μ : ℝ)
    (hSint : ∀ H : E,
      Integrable (fun ω' => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) • X j ω') ℙ)
    (hmu : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H)),
    ((∀ H1 H2 : E, Sfun D X ℙ (H1 + H2) = Sfun D X ℙ H1 + Sfun D X ℙ H2) ∧
      (∀ (c : ℝ) (H : E), Sfun D X ℙ (c • H) = c • Sfun D X ℙ H) ∧
      (∀ H H' : E, inner ℝ H' (Sfun D X ℙ H) = inner ℝ H (Sfun D X ℙ H'))) ∧
    ((∀ M H : E,
        Ltilde D X y ℙ ω (M + H) =
          Ltilde D X y ℙ ω M
            + inner ℝ ((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω) H
            + inner ℝ H (Sfun D X ℙ H)) ∧
      (∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))) ∧
    (∀ M M' : E,
      inner ℝ (((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)) (M - M')
        = 2 * inner ℝ (M - M') (Sfun D X ℙ (M - M')) ∧
      inner ℝ (((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)) (M - M')
        ≥ 2 * μ * ‖M - M'‖ ^ 2) := by
  /- @proof-region region.target-node.session.d6a56835a2f1c1b1 begin -/
  intro d E hNACG hIPS hComplete hMeas hBorel Ω hMeasΩ ℙ hProb D X y ω mu hSint hmu hcurve
  have hadd : ∀ H1 H2 : E, Sfun D X ℙ (H1 + H2) = Sfun D X ℙ H1 + Sfun D X ℙ H2 := by
    intro H1 H2
    have hcongr : ∀ ω' : Ω, (∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') (H1 + H2)) • X j ω')
        = (∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H1) • X j ω')
          + ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H2) • X j ω' := by
      intro ω'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [inner_add_right, mul_add, add_smul]
    unfold Sfun
    simp only [hcongr]
    exact integral_add (hSint H1) (hSint H2)
  have hsmul : ∀ (c : ℝ) (H : E), Sfun D X ℙ (c • H) = c • Sfun D X ℙ H := by
    intro c H
    have hcongr : ∀ ω' : Ω, (∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') (c • H)) • X j ω')
        = c • ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) • X j ω' := by
      intro ω'
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [inner_smul_right, smul_smul]
        congr 1
        ring
    unfold Sfun
    simp only [hcongr]
    exact integral_smul c _
  have hsymm : ∀ H H' : E, inner ℝ H' (Sfun D X ℙ H) = inner ℝ H (Sfun D X ℙ H') := by
    intro H H'
    have h1 : inner ℝ H' (Sfun D X ℙ H)
        = ∫ ω' : Ω,
            ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) * inner ℝ (X j ω') H' ∂ℙ := by
      unfold Sfun
      rw [← integral_inner (hSint H) H']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
      change inner ℝ H' (∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) • X j ω')
        = ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) * inner ℝ (X j ω') H'
      rw [inner_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [inner_smul_right, real_inner_comm (X j ω') H']
    have h2 : inner ℝ H (Sfun D X ℙ H')
        = ∫ ω' : Ω,
            ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H') * inner ℝ (X j ω') H ∂ℙ := by
      unfold Sfun
      rw [← integral_inner (hSint H') H]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
      change inner ℝ H (∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H') • X j ω')
        = ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H') * inner ℝ (X j ω') H
      rw [inner_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [inner_smul_right, real_inner_comm (X j ω') H]
    rw [h1, h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω' => ?_)
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hexp : ∀ M H : E,
      Ltilde D X y ℙ ω (M + H) =
        Ltilde D X y ℙ ω M
          + inner ℝ ((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω) H
          + inner ℝ H (Sfun D X ℙ H) := by
    intro M H
    have h1 : inner ℝ (M + H) (Sfun D X ℙ (M + H))
        = inner ℝ M (Sfun D X ℙ M) + inner ℝ M (Sfun D X ℙ H)
          + inner ℝ H (Sfun D X ℙ M) + inner ℝ H (Sfun D X ℙ H) := by
      rw [hadd M H, inner_add_left, inner_add_right, inner_add_right]
      ring
    have h2 : inner ℝ (Bhat D X y ω) (M + H)
        = inner ℝ (Bhat D X y ω) M + inner ℝ (Bhat D X y ω) H := by
      rw [inner_add_right]
    have h3 : inner ℝ ((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω) H
        = 2 * inner ℝ (Sfun D X ℙ M) H - 2 * inner ℝ (Bhat D X y ω) H := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h4 : inner ℝ M (Sfun D X ℙ H) = inner ℝ (Sfun D X ℙ M) H := by
      rw [hsymm H M, real_inner_comm]
    have h5 : inner ℝ H (Sfun D X ℙ M) = inner ℝ (Sfun D X ℙ M) H :=
      real_inner_comm _ _
    unfold Ltilde
    rw [h1, h2, h3, h4, h5]
    ring
  have hgrad : ∀ M M' : E,
      inner ℝ (((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)) (M - M')
        = 2 * inner ℝ (M - M') (Sfun D X ℙ (M - M')) ∧
      inner ℝ (((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)) (M - M')
        ≥ 2 * mu * ‖M - M'‖ ^ 2 := by
    intro M M'
    have hdiff : Sfun D X ℙ (M - M') = Sfun D X ℙ M - Sfun D X ℙ M' := by
      have hneg : Sfun D X ℙ (-M') = -Sfun D X ℙ M' := by
        have h := hsmul (-1 : ℝ) M'
        simpa using h
      rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
    have hgrad1 : ((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)
        = (2 : ℝ) • Sfun D X ℙ (M - M') := by
      rw [hdiff, smul_sub]
      abel
    have hkey : inner ℝ (((2 : ℝ) • Sfun D X ℙ M - (2 : ℝ) • Bhat D X y ω)
          - ((2 : ℝ) • Sfun D X ℙ M' - (2 : ℝ) • Bhat D X y ω)) (M - M')
        = 2 * inner ℝ (M - M') (Sfun D X ℙ (M - M')) := by
      rw [hgrad1, real_inner_smul_left,
        real_inner_comm (Sfun D X ℙ (M - M')) (M - M')]
    refine ⟨hkey, ?_⟩
    rw [hkey]
    have h := hcurve (M - M')
    nlinarith [h]
  exact ⟨⟨hadd, hsmul, hsymm⟩, ⟨hexp, hcurve⟩, hgrad⟩


  /- @proof-region region.target-node.session.d6a56835a2f1c1b1 end -/

end Statlib.Imported
