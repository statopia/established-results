import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_2067302113_50cc03ce_bc676376
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_3259048506_01911e13_1f8fcfcc

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3151990935_ee482c0e : ∀ {Ωs : Type*} [MeasurableSpace Ωs] {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure Ωs) (hPx : IsProbabilityMeasure Px)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ))
    (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1),
          ∫ ω, ∫ ω', ((S.sup (fun f =>
              Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  ((f (X ω' i j) - f0 (X ω' i j)) ^ 2
                    - (f (X ω i j) - f0 (X ω i j)) ^ 2))) : ℝ≥0) : ℝ) ∂μ ∂μ
            ≤ 2 * ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ∑ σ : Fin n → Fin m → Bool, ((S.sup (fun f =>
                  Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ i : Fin n, ∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j)
                        * (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ)) ∂μ := by
  /- @proof-region region.target-node.session.203756ce2fa49b3c begin -/
  intro Ωs _ Ωp _ μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
  let G : ((Fin n × Fin m) → Ωs × Ωs) → ℝ := fun y =>
    finsetSupZero S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|)
  let Φ : (Fin n → Fin m → Bool) → Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs := fun σ p q =>
    if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)
  let R : (Fin n → Fin m → Bool) → (Fin n → Fin m → Ωs) → ℝ := fun σ a =>
    finsetSupZero S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|)
  let arr : Ωp → (Fin n → Fin m → Ωs) := fun ω => X ω
  have hcoe : ∀ (D : (Ωs → ℝ) → ℝ), (((S.sup (fun f => Real.nnabs (D f))) : ℝ≥0) : ℝ) = finsetSupZero S (fun f => |D f|) := by
    intro D
    rcases Finset.eq_empty_or_nonempty S with hS | hS
    · rw [hS]
      simp [finsetSupZero]
    · obtain ⟨f₀, hf₀⟩ := hS
      have hne : S.Nonempty := ⟨f₀, hf₀⟩
      have hsup' : S.sup (fun f => Real.nnabs (D f)) = S.sup' hne (fun f => Real.nnabs (D f)) :=
        (Finset.sup'_eq_sup hne _).symm
      have hnn : 0 ≤ S.sup' hne (fun f => |D f|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun f => |D f|) hf₀)
      rw [finsetSupZero, dif_pos hne, hsup']
      apply le_antisymm
      · have h1 : S.sup' hne (fun f => Real.nnabs (D f)) ≤ (⟨S.sup' hne (fun f => |D f|), hnn⟩ : ℝ≥0) := by
          rw [Finset.sup'_le_iff]
          intro f hf
          rw [← NNReal.coe_le_coe, Real.coe_nnabs]
          exact Finset.le_sup' (fun f => |D f|) hf
        calc ((S.sup' hne (fun f => Real.nnabs (D f)) : ℝ≥0) : ℝ)
            ≤ ((⟨S.sup' hne (fun f => |D f|), hnn⟩ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h1
          _ = S.sup' hne (fun f => |D f|) := rfl
      · rw [Finset.sup'_le_iff]
        intro f hf
        calc |D f| = ((Real.nnabs (D f) : ℝ≥0) : ℝ) := (Real.coe_nnabs _).symm
          _ ≤ ((S.sup' hne (fun f => Real.nnabs (D f)) : ℝ≥0) : ℝ) :=
              NNReal.coe_le_coe.mpr (Finset.le_sup' (fun f => Real.nnabs (D f)) hf)
  have hswap : ∀ σ : Fin n → Fin m → Bool,
      ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ = ∫ ω, ∫ ω', G (Φ (fun _ _ => true) (ω, ω')) ∂μ ∂μ := by
    intro σ
    exact (statopia_math_node_3259048506_01911e13 μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound).2.2.2 σ
  have hbnd : ∀ σ : Fin n → Fin m → Bool,
      ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ ≤ 2 * ∫ ω, R σ (arr ω) ∂μ := by
    intro σ
    exact (statopia_math_node_2067302113_50cc03ce μ hμ n m hn hm X hX_meas f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound σ).2
  have hInt : ∀ σ : Fin n → Fin m → Bool, Integrable (fun ω => R σ (arr ω)) μ := by
    intro σ
    exact (statopia_math_node_2067302113_50cc03ce μ hμ n m hn hm X hX_meas f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound σ).1
  have hcard : (Fintype.card (Fin n → Fin m → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hmain : ∫ ω, ∫ ω', G (Φ (fun _ _ => true) (ω, ω')) ∂μ ∂μ
      ≤ 2 * ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, R σ (arr ω)) ∂μ := by
    have hsum : ∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (∫ ω, ∫ ω', G (Φ (fun _ _ => true) (ω, ω')) ∂μ ∂μ) := by
      rw [Finset.sum_congr rfl (fun σ _ => hswap σ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hkey : ∫ ω, ∫ ω', G (Φ (fun _ _ => true) (ω, ω')) ∂μ ∂μ
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ := by
      rw [hsum, inv_mul_cancel_left₀ hcard]
    rw [hkey]
    have hstep : (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ
        ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, 2 * ∫ ω, R σ (arr ω) ∂μ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum (fun σ _ => hbnd σ)
    refine le_trans hstep ?_
    have h1 : ∑ σ : Fin n → Fin m → Bool, (2 * ∫ ω, R σ (arr ω) ∂μ)
        = 2 * ∑ σ : Fin n → Fin m → Bool, ∫ ω, R σ (arr ω) ∂μ := by
      rw [Finset.mul_sum]
    have h2 : ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, R σ (arr ω)) ∂μ
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, ∫ ω, R σ (arr ω) ∂μ := by
      rw [integral_const_mul]
      congr 1
      exact integral_finset_sum Finset.univ (fun σ _ => hInt σ)
    rw [h2, h1]
    exact le_of_eq (by ring)
  simpa only [G, Φ, R, arr, hcoe] using hmain
  /- @proof-region region.target-node.session.203756ce2fa49b3c end -/

end
end Statlib.Imported

