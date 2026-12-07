import Statlib.Nonparametric.Approximation.Metric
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
theorem statopia_math_node_1493640170_60b3e6e2 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → 𝒳) (f0 : 𝒳 → ℝ) (b1 rstar r : ℝ) (φ : ℝ → ℝ)
    (G : Finset (𝒳 → ℝ)) (hG : G.Nonempty)
    (hf0_meas : Measurable f0)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hG_meas : ∀ f ∈ G, Measurable f)
    (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (hG_bound : ∀ f ∈ G, ∀ x, |f x| ≤ b1)
    (hb1 : 0 < b1) (hrstar : 0 < rstar)
    (hsubroot : IsSubRootFrom φ rstar)
    (hr : b1 ^ 2 * rstar ≤ r)
    (hL : ∀ ρ, rstar ≤ ρ → ∀ G' : Finset (𝒳 → ℝ), (∀ f ∈ G', f ∈ G) →
      (∀ f ∈ G', integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
      ∫ ω, finiteSubclassRademacherSup f0 (X ω) G' ∂μ ≤ b1 * φ ρ),
    ∫ ω, ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool,
          G.sup' hG (fun f => |∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (σ p) *
              (((n : ℝ) * (m : ℝ))⁻¹ *
                ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                  (integratedSquaredError Px f f0 + r)))|)) ∂μ
      ≤ 5 * b1 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.6f344248e3a238ee begin -/
  classical
  intro 𝒳 h𝒳 Px hPx Ωp hΩp μ hμ n m hn hm X f0 b1 rstar r φ G hG
    hf0_meas hX_meas hG_meas hf0_bound hG_bound hb1 hrstar hsubroot hr hL
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos (pow_pos hb1 2) hrstar) hr
  have hb1sq : (0:ℝ) < b1 ^ 2 := pow_pos hb1 2
  have hNpos : (0:ℝ) < (n : ℝ) * (m : ℝ) := by
    have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm0 : (0:ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hcardpos : 0 < Fintype.card (Fin n × Fin m → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => true⟩
  have hcardpos' : 0 < Fintype.card (Fin n → Fin m → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => true⟩
  have t_prod : ∀ (hh : Fin n × Fin m → ℝ),
      (∑ p : Fin n × Fin m, hh p) = ∑ i : Fin n, ∑ j : Fin m, hh (i, j) := by
    intro hh
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have t_prod2 : ∀ (u : Fin n → Fin m → ℝ),
      (∑ p : Fin n × Fin m, u p.1 p.2) = ∑ i : Fin n, ∑ j : Fin m, u i j := by
    intro u
    have h := t_prod (fun p : Fin n × Fin m => u p.1 p.2)
    simpa using h
  have t_le_sup' : ∀ (H : Finset (𝒳 → ℝ)) (hH : H.Nonempty) (g : (𝒳 → ℝ) → ℝ)
      (b : 𝒳 → ℝ), b ∈ H → g b ≤ H.sup' hH g := by
    intro H hH g b hb
    exact Finset.le_sup' g hb
  have t_sup'_le : ∀ (C : ℝ) (g : (𝒳 → ℝ) → ℝ), (∀ b ∈ G, g b ≤ C) → G.sup' hG g ≤ C := by
    intro C g hg
    exact Finset.sup'_le hG g hg
  have t_sqrt : ∀ (k : ℕ) (ρ : ℝ), 0 ≤ ρ → Real.sqrt ((4:ℝ)^k * ρ) = (2:ℝ)^k * Real.sqrt ρ := by
    intro k ρ hρ
    have key : ((2:ℝ)^k * Real.sqrt ρ)^2 = (4:ℝ)^k * ρ := by
      rw [mul_pow, Real.sq_sqrt hρ, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [← key, Real.sqrt_sq (by positivity)]
  have t_geo : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1/2:ℝ)^j ≤ 2 := by
    intro k
    have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1/2:ℝ)^j = 2 - 2*(1/2)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [h k]
    have hp : (0:ℝ) ≤ (1/2)^k := pow_nonneg (by norm_num) k
    linarith
  have t_dif : ∀ (P : Prop) (a : P → ℝ) (b : ℝ) (h : P),
      (if h' : P then a h' else b) = a h := by
    intro P a b h
    exact dif_pos h
  let eD : (Fin n → Fin m → Bool) ≃ (Fin n × Fin m → Bool) :=
    { toFun := fun τ p => τ p.1 p.2
      invFun := fun σ i j => σ (i, j)
      left_inv := fun τ => by funext i j; rfl
      right_inv := fun σ => by funext p; rcases p with ⟨i, j⟩; rfl }
  have t_sum_curry : ∀ (g : (Fin n × Fin m → Bool) → ℝ),
      (∑ σ : Fin n × Fin m → Bool, g σ) = ∑ τ : Fin n → Fin m → Bool, g (fun p => τ p.1 p.2) := by
    intro g
    rw [← Equiv.sum_comp eD g]
    apply Finset.sum_congr rfl
    intro τ _
    have hfun : eD τ = (fun p => τ p.1 p.2) := by
      funext p
      rcases p with ⟨i, j⟩
      rfl
    rw [hfun]
  have t_card_curry : Fintype.card (Fin n × Fin m → Bool) = Fintype.card (Fin n → Fin m → Bool) :=
    (Fintype.card_congr eD).symm
  have hpow_bound : ∀ k : ℕ, (k:ℝ) ≤ (4:ℝ)^k := by
    have hstrong : ∀ k : ℕ, (k:ℝ) + 1 ≤ (4:ℝ)^k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h4 : (0:ℝ) < (4:ℝ)^k := pow_pos (by norm_num) k
        have hps : (4:ℝ)^(k+1) = (4:ℝ)^k * 4 := pow_succ 4 k
        have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith [ih, h4, hps, hk0]
    intro k
    have := hstrong k
    linarith
  have hex : ∀ f : 𝒳 → ℝ, ∃ k : ℕ, integratedSquaredError Px f f0 ≤ 4 ^ k * r := by
    intro f
    obtain ⟨k, hk⟩ := exists_nat_gt (integratedSquaredError Px f f0 / r)
    refine ⟨k, ?_⟩
    have h1 : integratedSquaredError Px f f0 / r < (4:ℝ)^k := lt_of_lt_of_le hk (hpow_bound k)
    rw [div_lt_iff₀ hrpos] at h1
    linarith
  let kf : (𝒳 → ℝ) → ℕ := fun f => Nat.find (hex f)
  have hkf_spec : ∀ f : 𝒳 → ℝ, integratedSquaredError Px f f0 ≤ 4 ^ (kf f) * r :=
    fun f => Nat.find_spec (hex f)
  have hkf_min : ∀ (f : 𝒳 → ℝ) (k : ℕ), integratedSquaredError Px f f0 ≤ 4 ^ k * r → kf f ≤ k :=
    fun f k hk => Nat.find_min' (hex f) hk
  let K : ℕ := G.sup' hG kf
  have hkf_le : ∀ f ∈ G, kf f ≤ K := fun f hf => Finset.le_sup' kf hf
  let ck : ℕ → ℝ := fun k => if k = 0 then 1 / r else 4 / ((4:ℝ)^k * r)
  let Hc : ℕ → Finset (𝒳 → ℝ) :=
    fun k => G.filter (fun f => integratedSquaredError Px f f0 ≤ 4 ^ k * r)
  let Fs : ℕ → Ωp → ℝ := fun k ω => finiteSubclassRademacherSup f0 (X ω) (Hc k)
  let Ls : ℕ → Ωp → (Fin n → Fin m → Bool) → ℝ := fun k ω τ =>
    if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
        (g (X ω i j) - f0 (X ω i j))|) else 0
  have hF_eq : ∀ (k : ℕ) (ω : Ωp), Fs k ω = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
      ∑ τ : Fin n → Fin m → Bool, Ls k ω τ := by
    intro k ω
    show finiteSubclassRademacherSup f0 (X ω) (Hc k) = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
      ∑ τ : Fin n → Fin m → Bool, Ls k ω τ
    rw [finiteSubclassRademacherSup]
    by_cases hH : (Hc k).Nonempty
    · rw [dif_pos hH]
      congr 1
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      show (Hc k).sup' hH _ = Ls k ω τ
      rw [show Ls k ω τ = (Hc k).sup' hH (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
          (g (X ω i j) - f0 (X ω i j))|) from dif_pos hH]
    · rw [dif_neg hH]
      simp only [Ls, dif_neg hH, Finset.sum_const_zero, mul_zero]
  have hISE_nonneg : ∀ f : 𝒳 → ℝ, 0 ≤ integratedSquaredError Px f f0 :=
    fun f => Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
  have hDpos : ∀ f : 𝒳 → ℝ, 0 < integratedSquaredError Px f f0 + r := by
    intro f
    have := hISE_nonneg f
    linarith
  have hck_nonneg : ∀ k : ℕ, 0 ≤ ck k := by
    intro k
    show 0 ≤ (if k = 0 then 1 / r else 4 / ((4:ℝ)^k * r))
    split_ifs with h
    · positivity
    · positivity
  have hLs_nonneg : ∀ (k : ℕ) (ω : Ωp) (τ : Fin n → Fin m → Bool), 0 ≤ Ls k ω τ := by
    intro k ω τ
    show 0 ≤ (if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
        (g (X ω i j) - f0 (X ω i j))|) else 0)
    split_ifs with hH
    · have hb := t_le_sup' (Hc k) hH
        (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|)
        hH.choose hH.choose_spec
      exact le_trans (abs_nonneg _) hb
    · exact le_refl 0
  have hden : ∀ f ∈ G, 1 / (integratedSquaredError Px f f0 + r) ≤ ck (kf f) := by
    intro f hf
    rcases Nat.eq_zero_or_pos (kf f) with h0 | hpos
    · show 1 / (integratedSquaredError Px f f0 + r) ≤
        (if kf f = 0 then 1 / r else 4 / ((4:ℝ)^(kf f) * r))
      rw [if_pos h0]
      refine one_div_le_one_div_of_le hrpos ?_
      have := hISE_nonneg f
      linarith
    · have hmin : ¬ (integratedSquaredError Px f f0 ≤ 4 ^ (kf f - 1) * r) := by
        intro hcon
        have h1 : kf f ≤ kf f - 1 := hkf_min f (kf f - 1) hcon
        omega
      have hlt : 4 ^ (kf f - 1) * r < integratedSquaredError Px f f0 := lt_of_not_ge hmin
      have hpos4 : (0:ℝ) < 4 ^ (kf f - 1) * r := by positivity
      have hD : 4 ^ (kf f - 1) * r ≤ integratedSquaredError Px f f0 + r := by linarith
      have h1 : 1 / (integratedSquaredError Px f f0 + r) ≤ 1 / (4 ^ (kf f - 1) * r) :=
        one_div_le_one_div_of_le hpos4 hD
      have h2 : (1:ℝ) / (4 ^ (kf f - 1) * r) = ck (kf f) := by
        show (1:ℝ) / (4 ^ (kf f - 1) * r) =
          (if kf f = 0 then 1 / r else 4 / ((4:ℝ)^(kf f) * r))
        rw [if_neg (Nat.pos_iff_ne_zero.mp hpos)]
        have hpow : (4:ℝ)^(kf f) = 4 ^ (kf f - 1) * 4 := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos]
          rw [pow_succ]
        rw [hpow]
        field_simp
      linarith
  have hpoint : ∀ (ω : Ωp) (τ : Fin n → Fin m → Bool),
      G.sup' hG (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p.1 p.2) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|)
      ≤ ∑ k ∈ Finset.range (K+1), ck k * Ls k ω τ := by
    intro ω τ
    refine t_sup'_le _ _ (fun f hf => ?_)
    set Df : ℝ := integratedSquaredError Px f f0 + r with hDfdef
    have hDfpos : 0 < Df := by rw [hDfdef]; exact hDpos f
    have hZ : (∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p.1 p.2) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) / Df)))
        = ((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
            (f (X ω i j) - f0 (X ω i j))) / Df := by
      rw [t_prod]
      dsimp only
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have hW : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| / Df
        ≤ ck (kf f) * |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| := by
      have h1 : 1 / Df ≤ ck (kf f) := hden f hf
      have h2 : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| / Df
          = |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| * (1 / Df) := by
        ring
      rw [h2]
      calc |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| * (1 / Df)
          ≤ |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| * ck (kf f) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = ck (kf f) * |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| := by ring
    have hLs2 : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| ≤ Ls (kf f) ω τ := by
      have hmemH : f ∈ Hc (kf f) := Finset.mem_filter.mpr ⟨hf, hkf_spec f⟩
      have hne : (Hc (kf f)).Nonempty := ⟨f, hmemH⟩
      have hstep : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))|
          ≤ (if h : (Hc (kf f)).Nonempty then (Hc (kf f)).sup' h
            (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) else 0) := by
        rw [dif_pos hne]
        exact t_le_sup' (Hc (kf f)) hne
          (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) f hmemH
      exact hstep
    rw [hZ]
    have habs : |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j))) / Df|
        = |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| / Df := by
      rw [abs_div, abs_of_pos hDfpos]
    rw [habs]
    calc |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| / Df
        ≤ ck (kf f) * |((n:ℝ)*(m:ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (f (X ω i j) - f0 (X ω i j)))| := hW
      _ ≤ ck (kf f) * Ls (kf f) ω τ := mul_le_mul_of_nonneg_left hLs2 (hck_nonneg (kf f))
      _ ≤ ∑ k ∈ Finset.range (K+1), ck k * Ls k ω τ :=
          Finset.single_le_sum (fun k _ => mul_nonneg (hck_nonneg k) (hLs_nonneg k ω τ))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkf_le f hf)))
  have hpoint_d : ∀ (ω : Ωp) (τ : Fin n → Fin m → Bool),
      G.sup' hG (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|)
      ≤ ∑ k ∈ Finset.range (K+1), ck k * Ls k ω τ := by
    intro ω τ
    have heq : (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|)
        = (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p.1 p.2) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|) := by
      funext f
      rw [t_prod]
    rw [heq]
    exact hpoint ω τ
  have sup'_insert_val : ∀ (s : Finset (𝒳 → ℝ)) (a : 𝒳 → ℝ) (hs : s.Nonempty)
      (h : (insert a s).Nonempty) (G' : (𝒳 → ℝ) → ℝ),
      (insert a s).sup' h G' = max (G' a) (s.sup' hs G') := by
    intro s a hs h G'
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h G' (fun b hb => ?_)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact le_max_left _ _
      · exact le_trans (Finset.le_sup' G' hb) (le_max_right _ _)
    · refine max_le ?_ ?_
      · exact Finset.le_sup' G' (Finset.mem_insert_self a s)
      · exact Finset.sup'_le hs G' (fun b hb => Finset.le_sup' G' (Finset.mem_insert_of_mem hb))
  have sup'_insert_empty_val : ∀ (a : 𝒳 → ℝ) (h : (insert a ∅ : Finset (𝒳 → ℝ)).Nonempty)
      (G' : (𝒳 → ℝ) → ℝ), (insert a ∅ : Finset (𝒳 → ℝ)).sup' h G' = G' a := by
    intro a h G'
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h G' (fun b hb => ?_)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact le_refl _
      · exact absurd hb (by simp)
    · exact Finset.le_sup' G' (Finset.mem_insert_self a ∅)
  have hsup_meas : ∀ (s : Finset (𝒳 → ℝ)) (h : s.Nonempty) (τ : Fin n → Fin m → Bool),
      (∀ g ∈ s, Measurable (fun ω => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|)) →
      Measurable (fun ω => s.sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro h
      exact absurd h Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro h τ hF
      rcases Classical.em (s.Nonempty) with hs | hs
      · have heq : (fun ω => (insert a s).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|))
            = (fun ω => max (|((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (τ i j) * (a (X ω i j) - f0 (X ω i j))|)
              (s.sup' hs (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|))) := by
          funext ω
          exact sup'_insert_val s a hs h _
        rw [heq]
        exact Measurable.max (hF a (Finset.mem_insert_self a s))
          (ih hs τ (fun g hg => hF g (Finset.mem_insert_of_mem hg)))
      · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs'
        have heq : (fun ω => (insert a (∅ : Finset (𝒳 → ℝ))).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|))
            = (fun ω => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (τ i j) * (a (X ω i j) - f0 (X ω i j))|) := by
          funext ω
          exact sup'_insert_empty_val a h _
        rw [heq]
        exact hF a (by simp)
  have hterm_meas : ∀ (τ : Fin n → Fin m → Bool) (g : 𝒳 → ℝ), Measurable g →
      Measurable (fun ω => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) := by
    intro τ g hg
    refine Measurable.abs ?_
    refine (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))).const_mul _
    refine Measurable.const_mul ?_ (repeatedMeasuresRademacherSign (τ i j))
    exact (hg.comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
  have hLs_meas : ∀ (k : ℕ) (τ : Fin n → Fin m → Bool), Measurable (fun ω => Ls k ω τ) := by
    intro k τ
    by_cases hH : (Hc k).Nonempty
    · have heq : (fun ω => Ls k ω τ) = (fun ω => (Hc k).sup' hH (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|)) := by
        funext ω
        show (if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) else 0)
          = (Hc k).sup' hH (fun g => |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|)
        rw [dif_pos hH]
      rw [heq]
      exact hsup_meas (Hc k) hH τ
        (fun g hg => hterm_meas τ g (hG_meas g (Finset.mem_filter.mp hg).1))
    · have heq : (fun ω => Ls k ω τ) = (fun _ => (0:ℝ)) := by
        funext ω
        show (if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) else 0) = 0
        rw [dif_neg hH]
      rw [heq]
      exact measurable_const
  have hFs_meas : ∀ k : ℕ, Measurable (fun ω => Fs k ω) := by
    intro k
    have heq : (fun ω => Fs k ω)
        = (fun ω => (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ τ, Ls k ω τ) := by
      funext ω
      exact hF_eq k ω
    rw [heq]
    exact (Finset.measurable_sum _ (fun τ _ => hLs_meas k τ)).const_mul _
  have h4k : ∀ k : ℕ, (1:ℝ) ≤ (4:ℝ)^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : (0:ℝ) < (4:ℝ)^k := pow_pos (by norm_num) k
      rw [pow_succ]
      nlinarith
  have hbd_term : ∀ (g : 𝒳 → ℝ) (ω : Ωp) (τ : Fin n → Fin m → Bool), (∀ x, |g x| ≤ b1) →
      |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
    intro g ω τ hgb
    have hcard : (∑ i : Fin n, ∑ j : Fin m, (2 * b1 : ℝ)) = ((n:ℝ)*(m:ℝ)) * (2*b1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hS : |∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|
        ≤ ((n:ℝ)*(m:ℝ)) * (2*b1) := by
      rw [← hcard]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul]
      have h2 : |repeatedMeasuresRademacherSign (τ i j)| = 1 := by
        cases τ i j <;> simp [repeatedMeasuresRademacherSign]
      rw [h2, one_mul]
      have h5 : |f0 (X ω i j)| ≤ b1 := hf0_bound _
      have h4 : |g (X ω i j)| ≤ b1 := hgb _
      have h3 : |g (X ω i j) - f0 (X ω i j)| ≤ |g (X ω i j)| + |f0 (X ω i j)| := by
        calc |g (X ω i j) - f0 (X ω i j)| = |g (X ω i j) + -(f0 (X ω i j))| := by rw [sub_eq_add_neg]
          _ ≤ |g (X ω i j)| + |-(f0 (X ω i j))| := abs_add_le _ _
          _ = |g (X ω i j)| + |f0 (X ω i j)| := by rw [abs_neg]
      linarith
    rw [abs_mul]
    have hN0 : (0:ℝ) < ((n:ℝ)*(m:ℝ))⁻¹ := inv_pos.mpr hNpos
    rw [abs_of_pos hN0]
    refine le_trans (mul_le_mul_of_nonneg_left hS (le_of_lt hN0)) (le_of_eq ?_)
    have hNne : (n:ℝ)*(m:ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
  have hLs_bd : ∀ (k : ℕ) (ω : Ωp) (τ : Fin n → Fin m → Bool), Ls k ω τ ≤ 2 * b1 := by
    intro k ω τ
    by_cases hH : (Hc k).Nonempty
    · show (if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) else 0) ≤ 2 * b1
      rw [dif_pos hH]
      exact Finset.sup'_le hH _ (fun g hg => hbd_term g ω τ (hG_bound g (Finset.mem_filter.mp hg).1))
    · show (if h : (Hc k).Nonempty then (Hc k).sup' h (fun g => |((n:ℝ)*(m:ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (τ i j) * (g (X ω i j) - f0 (X ω i j))|) else 0) ≤ 2 * b1
      rw [dif_neg hH]
      linarith
  have hFs_abs : ∀ (k : ℕ) (ω : Ωp), |Fs k ω| ≤ 2 * b1 := by
    intro k ω
    have hcpos : (0:ℝ) < ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ := by
      refine inv_pos.mpr ?_
      exact_mod_cast hcardpos'
    have hsum : (∑ τ : Fin n → Fin m → Bool, Ls k ω τ)
        ≤ ∑ _τ : Fin n → Fin m → Bool, (2 * b1 : ℝ) :=
      Finset.sum_le_sum (fun τ _ => hLs_bd k ω τ)
    have hsum2 : (∑ _τ : Fin n → Fin m → Bool, (2 * b1 : ℝ))
        = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardne : ((Fintype.card (Fin n → Fin m → Bool) : ℝ)) ≠ 0 := by
      have : (0:ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by exact_mod_cast hcardpos'
      exact ne_of_gt this
    have hle : Fs k ω ≤ 2 * b1 := by
      rw [hF_eq k ω]
      refine le_trans (mul_le_mul_of_nonneg_left hsum (le_of_lt hcpos)) (le_of_eq ?_)
      rw [hsum2]
      field_simp
    have hge : 0 ≤ Fs k ω := by
      rw [hF_eq k ω]
      exact mul_nonneg (le_of_lt hcpos) (Finset.sum_nonneg (fun τ _ => hLs_nonneg k ω τ))
    exact abs_le.mpr ⟨by linarith, hle⟩
  have hFs_int : ∀ k : ℕ, Integrable (fun ω => Fs k ω) μ := by
    intro k
    refine Integrable.of_bound (hFs_meas k).aestronglyMeasurable (2 * b1)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact hFs_abs k ω
  have hcpos : (0:ℝ) < ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ := by
    refine inv_pos.mpr ?_
    exact_mod_cast hcardpos'
  have hInt_pt : ∀ ω : Ωp,
      (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ τ : Fin n → Fin m → Bool,
        G.sup' hG (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)
      ≤ ∑ k ∈ Finset.range (K+1), ck k * Fs k ω := by
    intro ω
    have h1 : (∑ τ : Fin n → Fin m → Bool,
        G.sup' hG (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|))
        ≤ ∑ τ : Fin n → Fin m → Bool, ∑ k ∈ Finset.range (K+1), ck k * Ls k ω τ :=
      Finset.sum_le_sum (fun τ _ => hpoint_d ω τ)
    refine le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)) (le_of_eq ?_)
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hF_eq k ω, ← Finset.mul_sum]
    ring
  have hInt1 : ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ τ : Fin n → Fin m → Bool,
          G.sup' hG (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
            (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)))|)) ∂μ
      ≤ ∫ ω, ∑ k ∈ Finset.range (K+1), ck k * Fs k ω ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => ?_)) ?_
      (Filter.Eventually.of_forall (fun ω => hInt_pt ω))
    · refine mul_nonneg (le_of_lt hcpos) (Finset.sum_nonneg (fun τ _ => ?_))
      exact le_trans (abs_nonneg _) (t_le_sup' G hG
        (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)))|)
        (Classical.choose hG) (Classical.choose_spec hG))
    · refine integrable_finset_sum _ (fun k _ => ?_)
      exact (hFs_int k).const_mul (ck k)
  have hInt2 : ∫ ω, ∑ k ∈ Finset.range (K+1), ck k * Fs k ω ∂μ
      = ∑ k ∈ Finset.range (K+1), ck k * ∫ ω, Fs k ω ∂μ := by
    rw [integral_finset_sum _ (fun k _ => (hFs_int k).const_mul (ck k))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact integral_const_mul (ck k) (fun ω => Fs k ω)
  have hInt3 : ∀ k ∈ Finset.range (K+1), ∫ ω, Fs k ω ∂μ ≤ b1 * φ (4 ^ k * r / b1 ^ 2) := by
    intro k hk
    have hρ : rstar ≤ 4 ^ k * r / b1 ^ 2 := by
      rw [le_div_iff₀ hb1sq]
      nlinarith [hr, h4k k, hrpos]
    have hcancel : b1 ^ 2 * (4 ^ k * r / b1 ^ 2) = 4 ^ k * r := by
      field_simp
    have hISE : ∀ f ∈ Hc k, integratedSquaredError Px f f0 ≤ b1 ^ 2 * (4 ^ k * r / b1 ^ 2) := by
      intro f hf
      rw [hcancel]
      exact (Finset.mem_filter.mp hf).2
    have hsub : ∀ f ∈ Hc k, f ∈ G := fun f hf => (Finset.mem_filter.mp hf).1
    exact hL (4 ^ k * r / b1 ^ 2) hρ (Hc k) hsub hISE
  have hρ0ge : rstar ≤ r / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    linarith [hr]
  have hρ0pos : 0 < r / b1 ^ 2 := lt_of_lt_of_le hrstar hρ0ge
  have hφ0nn : 0 ≤ φ (r / b1 ^ 2) := by
    have h := hsubroot.1 (r / b1 ^ 2) hρ0ge
    have hsq : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.mpr hρ0pos
    have h2 := mul_nonneg h (le_of_lt hsq)
    rwa [div_mul_cancel₀ _ (ne_of_gt hsq)] at h2
  have hφk : ∀ k : ℕ, φ ((4:ℝ)^k * (r / b1 ^ 2)) ≤ (2:ℝ)^k * φ (r / b1 ^ 2) := by
    intro k
    have hle : r / b1 ^ 2 ≤ (4:ℝ)^k * (r / b1 ^ 2) := by nlinarith [hρ0pos, h4k k]
    have hmono := hsubroot.2 (r / b1^2) ((4:ℝ)^k * (r / b1^2)) hρ0ge hle
    have hposk : 0 < (4:ℝ)^k * (r / b1 ^ 2) := by nlinarith [hρ0pos, h4k k]
    have hnn : 0 ≤ Real.sqrt ((4:ℝ)^k * (r / b1 ^ 2)) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hmono hnn
    have h2 : φ ((4:ℝ)^k * (r / b1^2)) / Real.sqrt ((4:ℝ)^k * (r / b1^2)) *
        Real.sqrt ((4:ℝ)^k * (r / b1^2)) = φ ((4:ℝ)^k * (r / b1^2)) :=
      div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hposk))
    have h3 : φ (r / b1^2) / Real.sqrt (r / b1^2) * Real.sqrt ((4:ℝ)^k * (r / b1^2))
        = (2:ℝ)^k * φ (r / b1^2) := by
      rw [t_sqrt k (r / b1^2) (le_of_lt hρ0pos)]
      field_simp
    rw [h2, h3] at h1
    exact h1
  have hρk : ∀ k : ℕ, (4:ℝ)^k * r / b1 ^ 2 = (4:ℝ)^k * (r / b1^2) := by
    intro k
    rw [mul_div_assoc]
  have h4pow : ∀ k : ℕ, (4:ℝ)^k = (2:ℝ)^k * (2:ℝ)^k := by
    intro k
    rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]
  have hinv2 : ∀ k : ℕ, (1/2:ℝ)^k = 1/(2:ℝ)^k := by
    intro k
    rw [div_pow]
    simp
  have hck0 : ck 0 = 1 / r := by
    show (if (0:ℕ) = 0 then 1/r else 4/((4:ℝ)^0 * r)) = 1/r
    rw [if_pos rfl]
  have hck_geom : ∀ k : ℕ, ck (k+1) * (2:ℝ)^(k+1) = (2/r) * (1/2)^k := by
    intro k
    have hck : ck (k+1) = 4 / ((4:ℝ)^(k+1) * r) := by
      show (if k+1 = 0 then 1/r else 4/((4:ℝ)^(k+1) * r)) = 4/((4:ℝ)^(k+1) * r)
      rw [if_neg (Nat.succ_ne_zero k)]
    have h4s : (4:ℝ)^(k+1) = 4 * ((2:ℝ)^k * (2:ℝ)^k) := by
      rw [pow_succ, h4pow k]
      ring
    have h2s : (2:ℝ)^(k+1) = 2 * (2:ℝ)^k := by
      rw [pow_succ]
      ring
    rw [hck, h4s, h2s, hinv2 k]
    have h2k : (0:ℝ) < (2:ℝ)^k := pow_pos (by norm_num) k
    have hrne : (r:ℝ) ≠ 0 := ne_of_gt hrpos
    field_simp
  have hck_sum : ∑ k ∈ Finset.range (K+1), ck k * (2:ℝ)^k ≤ 5 / r := by
    rw [Finset.sum_range_succ']
    have h0 : ck 0 * (2:ℝ)^0 = 1/r := by rw [pow_zero, mul_one, hck0]
    rw [h0]
    have hstep : (∑ k ∈ Finset.range K, ck (k+1) * (2:ℝ)^(k+1))
        = (2/r) * ∑ k ∈ Finset.range K, (1/2:ℝ)^k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hck_geom k)
    rw [hstep]
    have hgeo := t_geo K
    have h2r : (0:ℝ) ≤ 2 / r := by positivity
    have h1 : (2/r) * (∑ k ∈ Finset.range K, (1/2:ℝ)^k) ≤ (2/r) * 2 :=
      mul_le_mul_of_nonneg_left hgeo h2r
    have h2 : (2/r) * 2 = 4/r := by ring
    have h3 : 1/r + 4/r = 5/r := by ring
    linarith [h1, h2, h3]
  have hInt4 : ∑ k ∈ Finset.range (K+1), ck k * (b1 * φ (4 ^ k * r / b1 ^ 2))
      ≤ 5 * b1 * φ (r / b1 ^ 2) / r := by
    have step1 : ∀ k ∈ Finset.range (K+1),
        ck k * (b1 * φ (4 ^ k * r / b1 ^ 2))
        ≤ ck k * (b1 * ((2:ℝ)^k * φ (r / b1^2))) := by
      intro k hk
      refine mul_le_mul_of_nonneg_left ?_ (hck_nonneg k)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hb1)
      rw [hρk k]
      exact hφk k
    refine le_trans (Finset.sum_le_sum step1) ?_
    have heq1 : (∑ k ∈ Finset.range (K+1), ck k * (b1 * ((2:ℝ)^k * φ (r / b1^2))))
        = b1 * φ (r / b1^2) * ∑ k ∈ Finset.range (K+1), ck k * (2:ℝ)^k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [heq1]
    have hb1φ : 0 ≤ b1 * φ (r / b1 ^ 2) := mul_nonneg (le_of_lt hb1) hφ0nn
    refine le_trans (mul_le_mul_of_nonneg_left hck_sum hb1φ) (le_of_eq ?_)
    ring
  have hmain_eq : (∫ ω, ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool,
          G.sup' hG (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
            (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r)))|)) ∂μ)
      = ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ τ : Fin n → Fin m → Bool,
          G.sup' hG (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
            (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)))|)) ∂μ := by
    congr 1
    funext ω
    rw [t_card_curry]
    congr 1
    rw [show (∑ σ : Fin n × Fin m → Bool,
        G.sup' hG (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))|))
        = ∑ τ : Fin n → Fin m → Bool,
        G.sup' hG (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p.1 p.2) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))|) from by
      simpa using t_sum_curry (fun σ : Fin n × Fin m → Bool => G.sup' hG (fun f =>
        |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (σ p) *
          (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px f f0 + r)))|))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have heq : (fun f => |∑ p : Fin n × Fin m, repeatedMeasuresRademacherSign (τ p.1 p.2) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px f f0 + r)))|)
        = (fun f => |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (τ i j) *
        (((n:ℝ)*(m:ℝ))⁻¹ * ((f (X ω i j) - f0 (X ω i j)) /
          (integratedSquaredError Px f f0 + r)))|) := by
      funext f
      rw [t_prod]
    rw [heq]
  rw [hmain_eq]
  refine le_trans hInt1 ?_
  rw [hInt2]
  refine le_trans (Finset.sum_le_sum (fun k hk => ?_)) hInt4
  exact mul_le_mul_of_nonneg_left (hInt3 k hk) (hck_nonneg k)
  /- @proof-region region.target-node.session.6f344248e3a238ee end -/

end
end Statlib.Imported

