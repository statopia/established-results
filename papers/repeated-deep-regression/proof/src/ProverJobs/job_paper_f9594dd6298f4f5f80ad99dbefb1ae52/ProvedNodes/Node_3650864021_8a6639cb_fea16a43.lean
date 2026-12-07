import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3650864021_8a6639cb : ∀ (C1 C2 C3 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3),
    ∃ c111 c112 : ℝ,
      1 ≤ c111 ∧ 0 < c112 ∧
        ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
          {Ωp : Type*} [MeasurableSpace Ωp]
          (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
          (μ : Measure Ωp) [IsProbabilityMeasure μ]
          (Px : Measure 𝒳) [IsProbabilityMeasure Px]
          (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
          (b1 b3 rstar : ℝ)
          (hb1 : 0 < b1) (hb3 : 0 ≤ b3) (hrstar : 0 < rstar)
          (φ : ℝ → ℝ)
          (hf0_meas : Measurable f0)
          (hF_meas : IsMeasurableClass 𝓕)
          (hf0_bound : ∀ x, |f0 x| ≤ b1)
          (hF_bound : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
          (X : Ωp → Fin n → Fin m → 𝒳)
          (ε : Ωp → Fin n → Fin m → ℝ)
          (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
          (hpair_ind : iIndepFun
            (fun p : Fin n × Fin m => fun ω => (ε ω p.1 p.2, X ω p.1 p.2)) μ)
          (hεX_ind : ∀ p : Fin n × Fin m,
            IndepFun (fun ω => ε ω p.1 p.2) (fun ω => X ω p.1 p.2) μ)
          (hnoise_int : ∀ p : Fin n × Fin m,
            Integrable (fun ω => Real.exp (|ε ω p.1 p.2| / b3)) μ)
          (hnoise_bound : ∀ p : Fin n × Fin m,
            ∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ ≤ 2)
          (hnoise_zero : b3 = 0 → ∀ p : Fin n × Fin m, ∀ᵐ ω ∂μ, ε ω p.1 p.2 = 0)
          (hmoment : ∀ f ∈ 𝓕, ∀ p : Fin n × Fin m,
            ∫ ω, (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2 ∂μ =
              integratedSquaredError Px f f0)
          (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
          (hε_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => ε ω p.1 p.2))
          (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
          (hratio : ∀ (beta : ℝ), 0 ≤ beta → ∀ (r : ℝ), b1 ^ 2 * rstar ≤ r →
            ∀ t : ℝ, 0 ≤ t →
              1 - Real.exp (-t) ≤
                μ.real {ω |
                  (⨆ (G : {G : Finset (𝒳 → ℝ) // ∀ f ∈ G, f ∈ 𝓕}),
                    if hne : G.1.Nonempty then
                      G.1.sup' hne (fun f =>
                        |((n : ℝ) * (m : ℝ))⁻¹ *
                          ∑ i : Fin n, ∑ j : Fin m,
                            (truncateNoise beta (ε ω i j) -
                                truncatedNoiseExpectation μ beta ε i j) *
                              (f (X ω i j) - f0 (X ω i j)) /
                                (integratedSquaredError Px f f0 + r)|)
                    else 0)
                  ≤ C1 * beta * b1 * φ (r / b1 ^ 2) / r
                      + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
                      + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r)}),
          ∀ (beta : ℝ), 0 ≤ beta → ∀ t : ℝ, 0 ≤ t →
            (let r3 : ℝ := (b1 ^ 2 + c111 * beta ^ 2) * rstar
                + c112 * (b1 * beta + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ));
              b1 ^ 2 * rstar ≤ r3 ∧ 0 < r3 ∧
                1 - Real.exp (-t) ≤
                  μ.real {ω |
                    (⨆ (G : {G : Finset (𝒳 → ℝ) // ∀ f ∈ G, f ∈ 𝓕}),
                      if hne : G.1.Nonempty then
                        G.1.sup' hne (fun f =>
                          |((n : ℝ) * (m : ℝ))⁻¹ *
                            ∑ i : Fin n, ∑ j : Fin m,
                              (truncateNoise beta (ε ω i j) -
                                  truncatedNoiseExpectation μ beta ε i j) *
                                (f (X ω i j) - f0 (X ω i j)) /
                                  (integratedSquaredError Px f f0 + r3)|)
                      else 0)
                    ≤ 1 / 16}) := by
  /- @proof-region region.target-node.session.c2678298bdb12004 begin -/
  intro C1 C2 C3 hC1 hC2 hC3
  let c111 : ℝ := max 1 ((48 * C1) ^ 2)
  let c112 : ℝ := max (max 1 ((48 * C2) ^ 2)) (48 * C3)
  have hc111_ge1 : (1 : ℝ) ≤ c111 := le_max_left (1 : ℝ) ((48 * C1) ^ 2)
  have hc111_pos : (0 : ℝ) < c111 := lt_of_lt_of_le zero_lt_one hc111_ge1
  have hc111_big : (48 * C1) ^ 2 ≤ c111 := le_max_right (1 : ℝ) ((48 * C1) ^ 2)
  have hc112_ge1 : (1 : ℝ) ≤ c112 := by
    have h1 : (1 : ℝ) ≤ max 1 ((48 * C2) ^ 2) := le_max_left _ _
    exact le_trans h1 (le_max_left _ _)
  have hc112_pos : (0 : ℝ) < c112 := lt_of_lt_of_le zero_lt_one hc112_ge1
  have hc112_big2 : (48 * C2) ^ 2 ≤ c112 := by
    have h1 : (48 * C2) ^ 2 ≤ max 1 ((48 * C2) ^ 2) := le_max_right _ _
    exact le_trans h1 (le_max_left _ _)
  have hc112_big3 : 48 * C3 ≤ c112 := le_max_right _ _
  refine ⟨c111, c112, hc111_ge1, hc112_pos, ?_⟩
  intro 𝒳 inst𝒳 Ωp instΩ n m hn hm μ instμ Px instPx 𝓕 f0 b1 b3 rstar hb1 hb3 hrstar φ hf0_meas h𝓕_meas hf0_bound h𝓕_bound X ε hXlaw hpair_indep hεX_ind hnoiseExpInt hnoiseExpLe hnoiseZero hsecond_moment hXmeas hεmeas hfix hratio beta hbeta t ht
  simp only []
  unfold IsRademacherFixedPoint at hfix
  have hsub : IsSubRootFrom φ rstar := hfix.1
  have hphi_le : φ rstar ≤ rstar := hfix.2.1
  unfold IsSubRootFrom at hsub
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := by positivity
  have hNpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    positivity
  have hb1beta_nonneg : 0 ≤ b1 * beta := by positivity
  have hb3sq_nonneg : 0 ≤ b3 ^ 2 := by positivity
  set r3 : ℝ := (b1 ^ 2 + c111 * beta ^ 2) * rstar + c112 * (b1 * beta + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) with hr3_def
  have hfirst_nonneg : 0 ≤ (b1 ^ 2 + c111 * beta ^ 2) * rstar := by positivity
  have hsec_nonneg : 0 ≤ c112 * (b1 * beta + b3 ^ 2) * t / ((n : ℝ) * (m : ℝ)) := by positivity
  have hr3_ge : b1 ^ 2 * rstar ≤ r3 := by
    rw [hr3_def]
    have hfirst : b1 ^ 2 * rstar ≤ (b1 ^ 2 + c111 * beta ^ 2) * rstar := by
      have hnn : 0 ≤ c111 * beta ^ 2 * rstar := by positivity
      rw [add_mul]; linarith [hnn]
    linarith [hfirst, hsec_nonneg]
  have hr3_pos : 0 < r3 := lt_of_lt_of_le (mul_pos hb1sq_pos hrstar) hr3_ge
  refine ⟨hr3_ge, hr3_pos, ?_⟩
  have hratio' := hratio beta hbeta r3 hr3_ge t ht
  have hr3N : ((n : ℝ) * (m : ℝ)) * r3 = ((n : ℝ) * (m : ℝ)) * ((b1 ^ 2 + c111 * beta ^ 2) * rstar) + c112 * (b1 * beta + b3 ^ 2) * t := by
    rw [hr3_def]; field_simp
  have hρ_ge : rstar ≤ r3 / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq_pos]
    nlinarith [hr3_ge]
  have hsqrt_rstar_pos : (0 : ℝ) < Real.sqrt rstar := Real.sqrt_pos.mpr hrstar
  have hφstar : φ rstar / Real.sqrt rstar ≤ Real.sqrt rstar := by
    have hsq : Real.sqrt rstar * Real.sqrt rstar = rstar := Real.mul_self_sqrt (le_of_lt hrstar)
    field_simp
    nlinarith [hsq, hphi_le]
  have hchain : φ (r3 / b1 ^ 2) / Real.sqrt (r3 / b1 ^ 2) ≤ Real.sqrt rstar :=
    le_trans (hsub.2 rstar (r3 / b1 ^ 2) (le_refl rstar) hρ_ge) hφstar
  have hsqdiv : Real.sqrt (r3 / b1 ^ 2) = Real.sqrt r3 / b1 := by
    rw [Real.sqrt_div (le_of_lt hr3_pos), Real.sqrt_sq (le_of_lt hb1)]
  have hsqrt_ρ_pos : (0 : ℝ) < Real.sqrt (r3 / b1 ^ 2) := by rw [hsqdiv]; positivity
  have hφ_le : φ (r3 / b1 ^ 2) ≤ Real.sqrt (r3 * rstar) / b1 := by
    have h1 : φ (r3 / b1 ^ 2) ≤ Real.sqrt rstar * Real.sqrt (r3 / b1 ^ 2) := by
      have hthis := mul_le_mul_of_nonneg_right hchain (le_of_lt hsqrt_ρ_pos)
      have heq : φ (r3 / b1 ^ 2) / Real.sqrt (r3 / b1 ^ 2) * Real.sqrt (r3 / b1 ^ 2) = φ (r3 / b1 ^ 2) := by
        field_simp
      linarith [hthis, heq]
    calc φ (r3 / b1 ^ 2) ≤ Real.sqrt rstar * Real.sqrt (r3 / b1 ^ 2) := h1
      _ = Real.sqrt (r3 * rstar) / b1 := by
          rw [hsqdiv, Real.sqrt_mul (le_of_lt hr3_pos)]
          ring
  have hA : C1 * (beta * b1 * φ (r3 / b1 ^ 2) / r3) ≤ 1 / 48 := by
    have hble : b1 * φ (r3 / b1 ^ 2) ≤ Real.sqrt (r3 * rstar) := by
      have h := mul_le_mul_of_nonneg_left hφ_le (le_of_lt hb1)
      have heq : b1 * (Real.sqrt (r3 * rstar) / b1) = Real.sqrt (r3 * rstar) := by field_simp
      linarith [h, heq]
    have hkey : (48 * C1) ^ 2 * beta ^ 2 * rstar ≤ r3 := by
      rw [hr3_def]
      have hstep : (48 * C1) ^ 2 * (beta ^ 2 * rstar) ≤ c111 * (beta ^ 2 * rstar) :=
        mul_le_mul_of_nonneg_right hc111_big (by positivity : (0 : ℝ) ≤ beta ^ 2 * rstar)
      have hprod : 0 ≤ b1 ^ 2 * rstar := by positivity
      linarith [hstep, hsec_nonneg, hprod]
    have hsq2 : Real.sqrt rstar ^ 2 = rstar := Real.sq_sqrt (le_of_lt hrstar)
    have hsq : (48 * C1 * beta * Real.sqrt rstar) ^ 2 ≤ r3 := by
      nlinarith [hkey, hsq2]
    have h48 : 48 * C1 * beta * Real.sqrt rstar ≤ Real.sqrt r3 := by
      refine (Real.le_sqrt (by positivity : (0 : ℝ) ≤ 48 * C1 * beta * Real.sqrt rstar) (le_of_lt hr3_pos)).mpr ?_
      exact hsq
    have step2 : 48 * C1 * beta * Real.sqrt (r3 * rstar) ≤ r3 := by
      have hspr : Real.sqrt (r3 * rstar) = Real.sqrt r3 * Real.sqrt rstar := Real.sqrt_mul (le_of_lt hr3_pos) rstar
      rw [hspr]
      have hm := mul_le_mul_of_nonneg_right h48 (Real.sqrt_nonneg r3)
      nlinarith [hm, Real.sq_sqrt (le_of_lt hr3_pos)]
    have step1 : 48 * (C1 * beta * b1 * φ (r3 / b1 ^ 2)) ≤ 48 * C1 * beta * Real.sqrt (r3 * rstar) := by
      have hb : (0 : ℝ) ≤ 48 * C1 * beta := by positivity
      have h := mul_le_mul_of_nonneg_left hble hb
      linarith [h]
    have hnum48 : 48 * (C1 * beta * b1 * φ (r3 / b1 ^ 2)) ≤ r3 := le_trans step1 step2
    have hinv : (0 : ℝ) < r3⁻¹ := inv_pos.mpr hr3_pos
    have hm := mul_le_mul_of_nonneg_right hnum48 (le_of_lt hinv)
    have h1 : r3 * r3⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr3_pos)
    rw [h1] at hm
    have hgoal48 : 48 * (C1 * (beta * b1 * φ (r3 / b1 ^ 2) / r3)) ≤ 1 := by
      have e : 48 * (C1 * (beta * b1 * φ (r3 / b1 ^ 2) / r3)) = 48 * (C1 * beta * b1 * φ (r3 / b1 ^ 2)) * r3⁻¹ := by ring
      rw [e]; exact hm
    linarith [hgoal48]
  have hN2 : (48 * C2) ^ 2 * b3 ^ 2 * t ≤ ((n : ℝ) * (m : ℝ)) * r3 := by
    have hA_nonneg : 0 ≤ ((n : ℝ) * (m : ℝ)) * ((b1 ^ 2 + c111 * beta ^ 2) * rstar) := by positivity
    have hb3le : b3 ^ 2 ≤ b1 * beta + b3 ^ 2 := by linarith [hb1beta_nonneg]
    have hB1' : (48 * C2) ^ 2 * b3 ^ 2 ≤ c112 * b3 ^ 2 := mul_le_mul_of_nonneg_right hc112_big2 hb3sq_nonneg
    have hB1 : (48 * C2) ^ 2 * b3 ^ 2 * t ≤ c112 * b3 ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hB1' ht; linarith [this]
    have hB2' : c112 * b3 ^ 2 ≤ c112 * (b1 * beta + b3 ^ 2) := mul_le_mul_of_nonneg_left hb3le (le_of_lt hc112_pos)
    have hB2 : c112 * b3 ^ 2 * t ≤ c112 * (b1 * beta + b3 ^ 2) * t := by
      have := mul_le_mul_of_nonneg_right hB2' ht; linarith [this]
    have hmid : (48 * C2) ^ 2 * b3 ^ 2 * t ≤ c112 * (b1 * beta + b3 ^ 2) * t := le_trans hB1 hB2
    linarith [hmid, hA_nonneg, hr3N]
  have hY : b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3) ≤ (1 / (48 * C2)) ^ 2 := by
    field_simp
    nlinarith [hN2]
  have hB2b : Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3)) ≤ 1 / (48 * C2) := by
    have hc_nonneg : (0 : ℝ) ≤ 1 / (48 * C2) := by positivity
    calc Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3))
        ≤ Real.sqrt ((1 / (48 * C2)) ^ 2) := Real.sqrt_le_sqrt hY
      _ = 1 / (48 * C2) := Real.sqrt_sq hc_nonneg
  have hB : C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3)) ≤ 1 / 48 := by
    have h := mul_le_mul_of_nonneg_left hB2b (le_of_lt hC2)
    have he : C2 * (1 / (48 * C2)) = 1 / 48 := by field_simp
    linarith [h, he]
  have hN3 : 48 * C3 * b1 * beta * t ≤ ((n : ℝ) * (m : ℝ)) * r3 := by
    have hA_nonneg : 0 ≤ ((n : ℝ) * (m : ℝ)) * ((b1 ^ 2 + c111 * beta ^ 2) * rstar) := by positivity
    have hble3 : b1 * beta ≤ b1 * beta + b3 ^ 2 := by linarith [hb3sq_nonneg]
    have hC1' : 48 * C3 * (b1 * beta) ≤ c112 * (b1 * beta) := mul_le_mul_of_nonneg_right hc112_big3 hb1beta_nonneg
    have hC1 : 48 * C3 * b1 * beta * t ≤ c112 * b1 * beta * t := by
      have := mul_le_mul_of_nonneg_right hC1' ht; linarith [this]
    have hC2' : c112 * (b1 * beta) ≤ c112 * (b1 * beta + b3 ^ 2) := mul_le_mul_of_nonneg_left hble3 (le_of_lt hc112_pos)
    have hC2 : c112 * b1 * beta * t ≤ c112 * (b1 * beta + b3 ^ 2) * t := by
      have := mul_le_mul_of_nonneg_right hC2' ht; linarith [this]
    have hmid : 48 * C3 * b1 * beta * t ≤ c112 * (b1 * beta + b3 ^ 2) * t := le_trans hC1 hC2
    linarith [hmid, hA_nonneg, hr3N]
  have hX3 : beta * b1 * t / ((n : ℝ) * (m : ℝ) * r3) ≤ 1 / (48 * C3) := by
    field_simp
    nlinarith [hN3]
  have hC : C3 * (beta * b1 * t / ((n : ℝ) * (m : ℝ) * r3)) ≤ 1 / 48 := by
    have h := mul_le_mul_of_nonneg_left hX3 (le_of_lt hC3)
    have he : C3 * (1 / (48 * C3)) = 1 / 48 := by field_simp
    linarith [h, he]
  have hTle : C1 * (beta * b1 * φ (r3 / b1 ^ 2) / r3)
      + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3))
      + C3 * (beta * b1 * t / ((n : ℝ) * (m : ℝ) * r3)) ≤ 1 / 16 := by
    linarith [hA, hB, hC]
  refine le_trans hratio' (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hTeq : C1 * beta * b1 * φ (r3 / b1 ^ 2) / r3
        + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3))
        + C3 * beta * b1 * t / ((n : ℝ) * (m : ℝ) * r3)
      = C1 * (beta * b1 * φ (r3 / b1 ^ 2) / r3)
        + C2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r3))
        + C3 * (beta * b1 * t / ((n : ℝ) * (m : ℝ) * r3)) := by ring
  linarith [hω, hTle, hTeq]
  /- @proof-region region.target-node.session.c2678298bdb12004 end -/

end
end Statlib.Imported

