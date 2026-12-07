import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_938525780_9f6fd2b0_d4ff3517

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
theorem statopia_math_node_3259048506_01911e13 : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure Ωs) (hPx : IsProbabilityMeasure Px)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ)) (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1),
    let G : ((Fin n × Fin m) → Ωs × Ωs) → ℝ :=
      fun y => finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
              (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|)
    let Φ : (Fin n → Fin m → Bool) → Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs :=
      fun σ p q => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
        else (X p.2 q.1 q.2, X p.1 q.1 q.2)
    (∀ σ : Fin n → Fin m → Bool, Measurable (Φ σ)) ∧ Measurable G ∧
      (∀ y : (Fin n × Fin m) → Ωs × Ωs, |G y| ≤ 4 * b1 ^ 2) ∧
      ∀ σ : Fin n → Fin m → Bool,
        ∫ ω, ∫ ω', G (Φ σ (ω, ω')) ∂μ ∂μ =
          ∫ ω, ∫ ω', G (Φ (fun _ _ => true) (ω, ω')) ∂μ ∂μ := by
  /- @proof-region region.target-node.session.b0c037ccbcb22b0e begin -/
  intro Ωs _ Ωp _ μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
  have hΦmeas : ∀ σ : Fin n → Fin m → Bool, Measurable (fun (p : Ωp × Ωp) (q : Fin n × Fin m) => if σ q.1 q.2 = true then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) := by
    intro σ
    show Measurable (fun (p : Ωp × Ωp) (q : Fin n × Fin m) =>
      if σ q.1 q.2 = true then (X p.1 q.1 q.2, X p.2 q.1 q.2)
      else (X p.2 q.1 q.2, X p.1 q.1 q.2))
    rw [measurable_pi_iff]
    intro q
    by_cases hq : σ q.1 q.2 = true
    · simp only [if_pos hq]
      exact Measurable.prodMk ((hX_meas q.1 q.2).comp measurable_fst)
        ((hX_meas q.1 q.2).comp measurable_snd)
    · simp only [if_neg hq]
      exact Measurable.prodMk ((hX_meas q.1 q.2).comp measurable_snd)
        ((hX_meas q.1 q.2).comp measurable_fst)
  have hGmeas : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => finsetSupZero S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f (y (i, j)).2 - f0 (y (i, j)).2) ^ 2 - (f (y (i, j)).1 - f0 (y (i, j)).1) ^ 2)|)) := by
    have key : ∀ (F : ((Fin n × Fin m) → Ωs × Ωs) → (Ωs → ℝ) → ℝ),
        (∀ f ∈ S, Measurable (fun y => F y f)) →
          Measurable (fun y => finsetSupZero S (fun f => F y f)) := by
      intro F hF
      by_cases hS : S.Nonempty
      · rw [show (fun y => finsetSupZero S (fun f => F y f)) = (fun y => S.sup' hS (fun f => F y f)) from by
            funext y; exact dif_pos hS]
        convert Finset.measurable_sup' hS (fun f hf => hF f hf) using 1
        funext y
        rw [Finset.sup'_apply]
      · rw [show (fun y => finsetSupZero S (fun f => F y f)) = (fun _ => (0 : ℝ)) from by
            funext y; exact dif_neg hS]
        exact measurable_const
    refine key (fun y f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) ?_
    intro f hf
    have hterm : ∀ (i : Fin n) (j : Fin m), Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs =>
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)) := by
      intro i j
      have hproj : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => y (i, j)) := measurable_pi_apply (i, j)
      have hsnd : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (y (i, j)).2) := measurable_snd.comp hproj
      have hfst : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (y (i, j)).1) := measurable_fst.comp hproj
      have h2 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2) := by
        have ha : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => f ((y (i, j)).2) - f0 ((y (i, j)).2)) :=
          ((hS_meas f hf).comp hsnd).sub (hf0_meas.comp hsnd)
        simpa [pow_two] using ha.mul ha
      have h1 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2) := by
        have ha : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => f ((y (i, j)).1) - f0 ((y (i, j)).1)) :=
          ((hS_meas f hf).comp hfst).sub (hf0_meas.comp hfst)
        simpa [pow_two] using ha.mul ha
      exact h2.sub h1
    have hQ : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)) := by
      apply Finset.measurable_sum
      intro i _
      apply Finset.measurable_sum
      intro j _
      exact hterm i j
    exact (measurable_const.mul hQ).abs
  have hGbdd : ∀ y : (Fin n × Fin m) → Ωs × Ωs, |finsetSupZero S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f (y (i, j)).2 - f0 (y (i, j)).2) ^ 2 - (f (y (i, j)).1 - f0 (y (i, j)).1) ^ 2)|)| ≤ 4 * b1 ^ 2 := by
    intro y
    have key : ∀ (F : (Ωs → ℝ) → ℝ), (∀ f ∈ S, 0 ≤ F f) →
        (∀ f ∈ S, F f ≤ 4 * b1 ^ 2) → |finsetSupZero S F| ≤ 4 * b1 ^ 2 := by
      intro F h0 hle
      by_cases hS : S.Nonempty
      · rw [show finsetSupZero S F = S.sup' hS F from dif_pos hS]
        apply abs_le.mpr
        constructor
        · rw [Finset.le_sup'_iff hS]
          obtain ⟨f0, hf0⟩ := hS
          exact ⟨f0, hf0, by linarith [h0 f0 hf0, sq_nonneg b1]⟩
        · rw [Finset.sup'_le_iff hS F]
          exact hle
      · rw [show finsetSupZero S F = 0 from dif_neg hS, abs_zero]
        linarith [sq_nonneg b1]
    refine key (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|)
      (fun f hf => abs_nonneg _) ?_
    intro f hf
    have hx_le : ∀ x : Ωs, |f x - f0 x| ≤ 2 * b1 := by
      intro x
      calc |f x - f0 x| = |f x + -f0 x| := by rw [sub_eq_add_neg]
        _ ≤ |f x| + |-f0 x| := abs_add_le _ _
        _ = |f x| + |f0 x| := by rw [abs_neg]
        _ ≤ b1 + b1 := add_le_add (hS_bound f hf x) (hf0_bound x)
        _ = 2 * b1 := by ring
    have hterm : ∀ (i : Fin n) (j : Fin m),
        |(f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2| ≤ 4 * b1 ^ 2 := by
      intro i j
      have hA : (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 ≤ 4 * b1 ^ 2 := by
        have h := abs_le.mp (hx_le ((y (i, j)).2))
        calc (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 ≤ (2 * b1) ^ 2 := sq_le_sq' h.1 h.2
          _ = 4 * b1 ^ 2 := by ring
      have hB : (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2 ≤ 4 * b1 ^ 2 := by
        have h := abs_le.mp (hx_le ((y (i, j)).1))
        calc (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2 ≤ (2 * b1) ^ 2 := sq_le_sq' h.1 h.2
          _ = 4 * b1 ^ 2 := by ring
      have hA0 : 0 ≤ (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 := sq_nonneg _
      have hB0 : 0 ≤ (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hQbound : |∑ i : Fin n, ∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|
        ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 ^ 2) := by
      calc |∑ i : Fin n, ∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|
          ≤ ∑ i : Fin n, |∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, |(f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ Finset.univ)
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 ^ 2) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    have hsumval : ∑ i : Fin n, ∑ j : Fin m, (4 * b1 ^ 2) = (n : ℝ) * (m : ℝ) * (4 * b1 ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hNpos : 0 < ((n : ℝ) * (m : ℝ)) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < n)
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < m)
      exact mul_pos hn0 hm0
    have hNinv_nonneg : 0 ≤ ((n : ℝ) * (m : ℝ))⁻¹ := le_of_lt (inv_pos.mpr hNpos)
    calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|
        = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 - (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (4 * b1 ^ 2)) :=
          mul_le_mul_of_nonneg_left (hQbound.trans_eq hsumval) hNinv_nonneg
      _ = 4 * b1 ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hΦmeas
  · exact hGmeas
  · exact hGbdd
  · intro σ
    let Gfun : ((Fin n × Fin m) → Ωs × Ωs) → ℝ := fun y => finsetSupZero S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f (y (i, j)).2 - f0 (y (i, j)).2) ^ 2 - (f (y (i, j)).1 - f0 (y (i, j)).1) ^ 2)|)
    let Φσ : Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs := fun z q => if σ q.1 q.2 then (X z.1 q.1 q.2, X z.2 q.1 q.2) else (X z.2 q.1 q.2, X z.1 q.1 q.2)
    let Φt : Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs := fun z q => if (fun x x_1 => true) q.1 q.2 then (X z.1 q.1 q.2, X z.2 q.1 q.2) else (X z.2 q.1 q.2, X z.1 q.1 q.2)
    change ∫ (ω : Ωp), ∫ (ω' : Ωp), Gfun (Φσ (ω, ω')) ∂μ ∂μ = ∫ (ω : Ωp), ∫ (ω' : Ωp), Gfun (Φt (ω, ω')) ∂μ ∂μ
    haveI : IsProbabilityMeasure μ := hμ
    haveI : IsProbabilityMeasure Px := hPx
    have hchild := statopia_math_node_938525780_9f6fd2b0 μ Px n m X hX_meas hX_indep hX_law
    have hΦσ_meas : Measurable Φσ := (hchild.2.2.1 σ).1
    have hΦt_meas : Measurable Φt := (hchild.2.2.1 (fun x x_1 => true)).1
    have hΦtY : Φt = (fun z : Ωp × Ωp => fun q : Fin n × Fin m => (X z.1 q.1 q.2, X z.2 q.1 q.2)) := by
      funext z q; simp [Φt]
    have hlawσ : (μ.prod μ).map Φσ = (μ.prod μ).map (fun z : Ωp × Ωp => fun q : Fin n × Fin m => (X z.1 q.1 q.2, X z.2 q.1 q.2)) := hchild.2.2.2 σ
    have hlaw : (μ.prod μ).map Φσ = (μ.prod μ).map Φt := by rw [hΦtY]; exact hlawσ
    have hconv : ∀ (Φ : Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs), Measurable Φ →
        ∫ (ω : Ωp), ∫ (ω' : Ωp), Gfun (Φ (ω, ω')) ∂μ ∂μ = ∫ y, Gfun y ∂((μ.prod μ).map Φ) := by
      intro Φ hΦ
      have hInt : Integrable (fun z => Gfun (Φ z)) (μ.prod μ) := by
        refine Integrable.of_bound (hGmeas.comp hΦ).aestronglyMeasurable (4 * b1 ^ 2) ?_
        filter_upwards with z
        rw [Real.norm_eq_abs]
        exact hGbdd (Φ z)
      rw [← integral_prod (fun z => Gfun (Φ z)) hInt]
      exact (integral_map hΦ.aemeasurable hGmeas.aestronglyMeasurable).symm
    rw [hconv Φσ hΦσ_meas, hconv Φt hΦt_meas, hlaw]
  /- @proof-region region.target-node.session.b0c037ccbcb22b0e end -/

end
end Statlib.Imported

