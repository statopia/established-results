import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3121985978_2eca40d7_560d7da9

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1318276716_b3b7808b : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (hXnn : ∀ ω, 0 ≤ X ω)
    (K σ C1 : ℝ) (hK : 0 < K) (hsigma : 0 < σ) (hC1 : 4 ≤ C1)
    (hpsi : wobPsi1Norm X μ ≤ ENNReal.ofReal K)
    (hX2int : Integrable (fun ω => X ω ^ 2) μ)
    (hX2 : ∫ ω, X ω ^ 2 ∂μ ≤ σ ^ 2)
    (q : ℕ) (hq : 2 ≤ q),
    (∫ ω, X ω ^ q ∂μ ≤
        (q.factorial : ℝ) / 2 * σ ^ 2 * (32 * K * wobEll C1 K σ) ^ (q - 2)) ∧
      (∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂μ ≤
        ENNReal.ofReal ((q.factorial : ℝ) / 2 * σ ^ 2 * (32 * K * wobEll C1 K σ) ^ (q - 2))) := by
  /- @proof-region region.target-node.session.d621f0b83a82db5c begin -/
  intro Ω instΩ μ instμ X hX hXnn K σ C1 hK hσ hC1 hpsi hX2_int hX2 q hq
  have pow_le_pow_left : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ n : ℕ, a ^ n ≤ b ^ n := by
    intro a b ha hab n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) k)
  have hℓ1 : 1 ≤ wobEll C1 K σ := by
    rw [wobEll]
    split
    · exact le_rfl
    · have h0 : 0 ≤ wobLogPlus (C1 * K / σ) := by
        rw [wobLogPlus]
        exact le_max_right _ _
      linarith
  have hℓpos : 0 < wobEll C1 K σ := lt_of_lt_of_le zero_lt_one hℓ1
  have hexp_int : Integrable (fun ω => Real.exp (X ω / (2 * K))) μ := by
    classical
    have h2K : (0 : ℝ) < 2 * K := by linarith
    have h3K : (0 : ℝ) < 3 * K / 2 := by linarith
    have hlt : ENNReal.ofReal K < ENNReal.ofReal (3 * K / 2) := by
      rw [ENNReal.ofReal_lt_ofReal_iff h3K]
      linarith
    have hpe : ∀ y : ℝ,
        Statlib.StatFoundation.Vocabulary.psiOrlicz 1 y = Real.exp y - 1 := by
      intro y
      unfold Statlib.StatFoundation.Vocabulary.psiOrlicz
      simp
    set S : Set ℝ≥0∞ := {t : ℝ≥0∞ | 0 < t ∧ ∫⁻ (ω : Ω), ENNReal.ofReal
        (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|X ω| / t.toReal)) ∂μ ≤ 1} with hS
    have hle : sInf S ≤ ENNReal.ofReal K := by
      rw [hS]
      have h := hpsi
      unfold wobPsi1Norm at h
      unfold Statlib.StatFoundation.Vocabulary.orliczNorm at h
      exact h
    have htop : (⊤ : ℝ≥0∞) ∈ S := by
      rw [hS]
      refine ⟨by simp, ?_⟩
      have hz : ∀ ω : Ω, ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
          (|X ω| / (⊤ : ℝ≥0∞).toReal)) = 0 := by
        intro ω
        rw [ENNReal.toReal_top, div_zero, hpe 0, Real.exp_zero]
        simp
      simp only [hz]
      simp
    have hwit : ∃ u ∈ S, u < ENNReal.ofReal (3 * K / 2) := by
      by_contra hcon
      push_neg at hcon
      exact absurd (le_trans (le_csInf ⟨⊤, htop⟩ hcon) hle) (not_le.mpr hlt)
    obtain ⟨t, htS, htlt⟩ := hwit
    rw [hS] at htS
    obtain ⟨ht0, hint_t⟩ := htS
    have ht_top : t ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le htlt le_top)
    have htpos : (0 : ℝ) < t.toReal := ENNReal.toReal_pos (ne_of_gt ht0) ht_top
    have htt : t.toReal ≤ 3 * K / 2 := by
      have h1 : ENNReal.ofReal t.toReal ≤ ENNReal.ofReal (3 * K / 2) := by
        rw [ENNReal.ofReal_toReal ht_top]
        exact le_of_lt htlt
      exact (ENNReal.ofReal_le_ofReal_iff h3K.le).mp h1
    have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)))
        ≤ ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|X ω| / t.toReal))
          + 1 := by
      intro ω
      have hXω : (0 : ℝ) ≤ X ω := hXnn ω
      have hinv : 1 / (2 * K) ≤ 1 / t.toReal :=
        one_div_le_one_div_of_le htpos (by linarith)
      have hstep : X ω / (2 * K) ≤ X ω / t.toReal := by
        have hinv' : (2 * K)⁻¹ ≤ t.toReal⁻¹ := by
          simpa [one_div] using hinv
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv' hXω
      have hexp : Real.exp (X ω / (2 * K)) ≤ Real.exp (X ω / t.toReal) :=
        Real.exp_le_exp.mpr hstep
      have hpsiω : Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|X ω| / t.toReal)
          = Real.exp (X ω / t.toReal) - 1 := by
        rw [hpe (|X ω| / t.toReal), abs_of_nonneg hXω]
      have hP0 : (0 : ℝ) ≤
          Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|X ω| / t.toReal) := by
        rw [hpsiω]
        have hx0 : (0 : ℝ) ≤ X ω / t.toReal := div_nonneg hXω (le_of_lt htpos)
        have h := Real.add_one_le_exp (X ω / t.toReal)
        linarith
      have harg : Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|X ω| / t.toReal) + 1
          = Real.exp (X ω / t.toReal) := by
        rw [hpsiω]; ring
      calc ENNReal.ofReal (Real.exp (X ω / (2 * K)))
          ≤ ENNReal.ofReal (Real.exp (X ω / t.toReal)) := ENNReal.ofReal_le_ofReal hexp
        _ = ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal) + 1) := by
            rw [harg]
        _ = ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) + 1 := by
            rw [ENNReal.ofReal_add hP0 zero_le_one, ENNReal.ofReal_one]
    have hfin : ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂μ ≤ 2 := by
      have h1 : ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂μ
          ≤ ∫⁻ (ω : Ω), (ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) + 1) ∂μ := lintegral_mono hpt
      have h2 : ∫⁻ (ω : Ω), (ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) + 1) ∂μ
          = (∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) ∂μ) + ∫⁻ (_ : Ω), (1 : ℝ≥0∞) ∂μ :=
        lintegral_add_right _ measurable_const
      have h3 : ∫⁻ (_ : Ω), (1 : ℝ≥0∞) ∂μ = 1 := by
        rw [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂μ
          ≤ ∫⁻ (ω : Ω), (ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) + 1) ∂μ := h1
        _ = (∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) ∂μ) + ∫⁻ (_ : Ω), (1 : ℝ≥0∞) ∂μ := h2
        _ = (∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1
              (|X ω| / t.toReal)) ∂μ) + 1 := by rw [h3]
        _ ≤ 2 := by
            have h := add_le_add hint_t (le_refl (1 : ℝ≥0∞))
            have h2' : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
            rw [h2'] at h
            exact h
    have hmeas : AEStronglyMeasurable (fun ω => Real.exp (X ω / (2 * K))) μ :=
      (Real.measurable_exp.comp (hX.div_const (2 * K))).aestronglyMeasurable
    have hnn : 0 ≤ᶠ[ae μ] fun ω => Real.exp (X ω / (2 * K)) :=
      Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)
    have hne_top : (∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂μ) ≠ ⊤ := by
      intro h
      rw [h] at hfin
      exact absurd hfin (by simp)
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne_top
  obtain ⟨hexp_le, htail⟩ :=
    statopia_math_node_3121985978_2eca40d7 μ X hX hXnn K hK hpsi hexp_int
  rcases eq_or_lt_of_le hq with hq2 | hq3
  · subst hq2
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    refine ⟨?_, ?_⟩
    · rw [hfac]
      norm_num
      simpa using hX2
    · rw [hfac]
      norm_num
      have hnn : 0 ≤ᵐ[μ] fun ω => X ω ^ 2 :=
        Filter.Eventually.of_forall (fun ω => pow_nonneg (hXnn ω) 2)
      have hbridge : ENNReal.ofReal (∫ ω, X ω ^ 2 ∂μ)
          = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hX2_int hnn
      rw [← hbridge]
      simpa using ENNReal.ofReal_le_ofReal hX2
  · have hkey : K / σ ≤ Real.exp (wobEll C1 K σ - 1) / C1 := by
      have hC1pos : 0 < C1 := by linarith
      have hne : σ ≠ 0 := ne_of_gt hσ
      have hs : 0 < C1 * K / σ := by positivity
      have hval : wobEll C1 K σ = 1 + wobLogPlus (C1 * K / σ) := by
        rw [wobEll, if_neg hne]
      rw [hval, wobLogPlus]
      by_cases h1 : 1 ≤ C1 * K / σ
      · rw [max_eq_left (Real.log_nonneg h1)]
        have harg : (1 : ℝ) + Real.log (C1 * K / σ) - 1 = Real.log (C1 * K / σ) := by
          ring
        rw [harg, Real.exp_log hs]
        have hsimp : C1 * K / σ / C1 = K / σ := by
          field_simp
        rw [hsimp]
      · push_neg at h1
        rw [max_eq_right (le_of_lt (Real.log_neg hs h1)), add_zero, sub_self, Real.exp_zero]
        rw [div_le_iff₀ hσ]
        have h2 : C1 * K < 1 * σ := (div_lt_iff₀ hσ).mp h1
        have hC1ne : C1 ≠ 0 := ne_of_gt hC1pos
        have h4 : (1 / C1) * C1 = 1 := div_mul_cancel₀ 1 hC1ne
        have h5 : (1 / C1) * (C1 * K) = K := by
          calc (1 / C1) * (C1 * K) = ((1 / C1) * C1) * K := by ring
            _ = 1 * K := by rw [h4]
            _ = K := by ring
        have h6 : (1 / C1) * (C1 * K) < (1 / C1) * (1 * σ) :=
          mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 1 / C1)
        have h8 : (1 / C1) * (1 * σ) = (1 / C1) * σ := by ring
        rw [h8, h5] at h6
        linarith
    have hmain : (∫ ω, X ω ^ q ∂μ
          ≤ ((q.factorial : ℝ) / 2) * σ ^ 2 * (32 * K * wobEll C1 K σ) ^ (q - 2)) ∧
        (∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂μ ≤
          ENNReal.ofReal ((q.factorial : ℝ) / 2 * σ ^ 2 * (32 * K * wobEll C1 K σ) ^ (q - 2))) := by
      set L : ℝ := wobEll C1 K σ with hL
      have hL1 : 1 ≤ L := by rw [hL]; exact hℓ1
      have hLpos : 0 < L := by linarith
      set A : ℝ := 8 * K * L with hA
      have hApos : 0 < A := by rw [hA]; positivity
      have hA2K : A / (2 * K) = 4 * L := by
        rw [hA, div_eq_iff (by positivity : ((2 : ℝ) * K) ≠ 0)]
        ring
      set C : ℝ := 2 ^ q * Real.exp (-(4 * L)) * (A ^ q + (2 * K) ^ q * (q.factorial : ℝ)) with hC
      have hCnonneg : (0 : ℝ) ≤ C := by rw [hC]; positivity
      have hsplit_pow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
        intro a b ha hb
        rcases le_total a b with h | h
        · have h1 : a + b ≤ 2 * b := by linarith
          have h2 : (a + b) ^ q ≤ (2 * b) ^ q := pow_le_pow_left (by linarith) h1 q
          have h3 : (2 * b) ^ q = 2 ^ q * b ^ q := by rw [mul_pow]
          have hb0 : (0 : ℝ) ≤ b ^ q := pow_nonneg hb q
          have ha0 : (0 : ℝ) ≤ a ^ q := pow_nonneg ha q
          calc (a + b) ^ q ≤ (2 * b) ^ q := h2
            _ = 2 ^ q * b ^ q := h3
            _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
                have hle : b ^ q ≤ a ^ q + b ^ q := by linarith
                exact mul_le_mul_of_nonneg_left hle (by positivity)
        · have h1 : a + b ≤ 2 * a := by linarith
          have h2 : (a + b) ^ q ≤ (2 * a) ^ q := pow_le_pow_left (by linarith) h1 q
          have h3 : (2 * a) ^ q = 2 ^ q * a ^ q := by rw [mul_pow]
          have hb0 : (0 : ℝ) ≤ b ^ q := pow_nonneg hb q
          have ha0 : (0 : ℝ) ≤ a ^ q := pow_nonneg ha q
          calc (a + b) ^ q ≤ (2 * a) ^ q := h2
            _ = 2 ^ q * a ^ q := h3
            _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
                have hle : a ^ q ≤ a ^ q + b ^ q := by linarith
                exact mul_le_mul_of_nonneg_left hle (by positivity)
      have hfac_pow : ∀ z : ℝ, 0 ≤ z →
          z ^ q ≤ (2 * K) ^ q * (q.factorial : ℝ) * Real.exp (z / (2 * K)) := by
        intro z hz
        have h2K : (0 : ℝ) < 2 * K := by linarith
        have hbase : (0 : ℝ) ≤ z / (2 * K) := div_nonneg hz (le_of_lt h2K)
        have h1 := Real.pow_div_factorial_le_exp (z / (2 * K)) hbase q
        have hqpos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
        have h2 : (z / (2 * K)) ^ q ≤ Real.exp (z / (2 * K)) * (q.factorial : ℝ) :=
          (div_le_iff₀ hqpos).mp h1
        have hzp : z ^ q = (2 * K) ^ q * (z / (2 * K)) ^ q := by
          have hmul : z / (2 * K) * (2 * K) = z := div_mul_cancel₀ z (ne_of_gt h2K)
          calc z ^ q = (z / (2 * K) * (2 * K)) ^ q := by rw [hmul]
            _ = (z / (2 * K)) ^ q * (2 * K) ^ q := by rw [mul_pow]
            _ = (2 * K) ^ q * (z / (2 * K)) ^ q := by rw [mul_comm]
        rw [hzp]
        have h3 : (0 : ℝ) ≤ (2 * K) ^ q := pow_nonneg (le_of_lt h2K) q
        calc (2 * K) ^ q * (z / (2 * K)) ^ q
            ≤ (2 * K) ^ q * (Real.exp (z / (2 * K)) * (q.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 h3
          _ = (2 * K) ^ q * (q.factorial : ℝ) * Real.exp (z / (2 * K)) := by ring
      have hpt : ∀ x : ℝ, 0 ≤ x → x ^ q ≤ A ^ (q - 2) * x ^ 2 + C * Real.exp (x / (2 * K)) := by
        intro x hx
        by_cases hxA : x ≤ A
        · have hxq : x ^ q = x ^ (q - 2) * x ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hq3)]
          rw [hxq]
          have h2 : (0 : ℝ) ≤ x ^ 2 := pow_nonneg hx 2
          have h3 : x ^ (q - 2) ≤ A ^ (q - 2) := pow_le_pow_left hx hxA (q - 2)
          have h4 : x ^ (q - 2) * x ^ 2 ≤ A ^ (q - 2) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h3 h2
          have h5 : (0 : ℝ) ≤ C * Real.exp (x / (2 * K)) :=
            mul_nonneg hCnonneg (le_of_lt (Real.exp_pos _))
          linarith
        · have hAx : A < x := not_le.mp hxA
          set y : ℝ := x - A with hy
          have hy0 : 0 ≤ y := by rw [hy]; linarith
          have hxy : x = A + y := by rw [hy]; ring
          have hstep1 : x ^ q ≤ 2 ^ q * (A ^ q + y ^ q) := by
            rw [hxy]
            exact hsplit_pow A y (le_of_lt hApos) hy0
          have hstep2 : y ^ q ≤ (2 * K) ^ q * (q.factorial : ℝ) * Real.exp (y / (2 * K)) :=
            hfac_pow y hy0
          have hargy : x / (2 * K) - 4 * L = y / (2 * K) := by
            rw [hy, ← hA2K]
            ring
          have hexpy : Real.exp (y / (2 * K))
              = Real.exp (x / (2 * K)) * Real.exp (-(4 * L)) := by
            rw [← hargy, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
          have hone : (1 : ℝ) ≤ Real.exp (y / (2 * K)) := by
            have h0 : (0 : ℝ) ≤ y / (2 * K) := by positivity
            have h := Real.add_one_le_exp (y / (2 * K))
            linarith
          have hmid : x ^ q ≤ 2 ^ q *
              (A ^ q + (2 * K) ^ q * (q.factorial : ℝ) * Real.exp (y / (2 * K))) := by
            have hb2 : A ^ q + y ^ q
                ≤ A ^ q + ((2 * K) ^ q * (q.factorial : ℝ) * Real.exp (y / (2 * K))) := by
              linarith [hstep2]
            have hpow : (0 : ℝ) ≤ 2 ^ q := by positivity
            calc x ^ q ≤ 2 ^ q * (A ^ q + y ^ q) := hstep1
              _ ≤ 2 ^ q * (A ^ q + ((2 * K) ^ q * (q.factorial : ℝ) * Real.exp (y / (2 * K)))) :=
                  mul_le_mul_of_nonneg_left hb2 hpow
          have hfinal : 2 ^ q *
                (A ^ q + (2 * K) ^ q * (q.factorial : ℝ) *
                  (Real.exp (x / (2 * K)) * Real.exp (-(4 * L))))
              ≤ C * Real.exp (x / (2 * K)) := by
            rw [hC]
            have hAq : (0 : ℝ) ≤ A ^ q := pow_nonneg (le_of_lt hApos) q
            have hAterm : A ^ q ≤ Real.exp (-(4 * L)) * A ^ q * Real.exp (x / (2 * K)) := by
              have h1 : Real.exp (y / (2 * K))
                  = Real.exp (-(4 * L)) * Real.exp (x / (2 * K)) := by
                rw [hexpy, mul_comm]
              have h2 : A ^ q * 1
                  ≤ A ^ q * (Real.exp (-(4 * L)) * Real.exp (x / (2 * K))) := by
                rw [← h1]
                exact mul_le_mul_of_nonneg_left hone hAq
              calc A ^ q = A ^ q * 1 := by ring
                _ ≤ A ^ q * (Real.exp (-(4 * L)) * Real.exp (x / (2 * K))) := h2
                _ = Real.exp (-(4 * L)) * A ^ q * Real.exp (x / (2 * K)) := by ring
            have hBterm : (2 * K) ^ q * (q.factorial : ℝ) *
                  (Real.exp (x / (2 * K)) * Real.exp (-(4 * L)))
                = Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ)) *
                    Real.exp (x / (2 * K)) := by ring
            have key : A ^ q + (2 * K) ^ q * (q.factorial : ℝ) *
                  (Real.exp (x / (2 * K)) * Real.exp (-(4 * L)))
                ≤ Real.exp (-(4 * L)) * (A ^ q + (2 * K) ^ q * (q.factorial : ℝ)) *
                    Real.exp (x / (2 * K)) := by
              rw [hBterm]
              have hsum : A ^ q + Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ))
                    * Real.exp (x / (2 * K))
                  ≤ Real.exp (-(4 * L)) * A ^ q * Real.exp (x / (2 * K))
                    + Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ))
                      * Real.exp (x / (2 * K)) :=
                add_le_add hAterm (le_refl _)
              have he : Real.exp (-(4 * L)) * A ^ q * Real.exp (x / (2 * K))
                    + Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ))
                      * Real.exp (x / (2 * K))
                  = Real.exp (-(4 * L)) * (A ^ q + (2 * K) ^ q * (q.factorial : ℝ))
                    * Real.exp (x / (2 * K)) := by
                ring
              rw [he] at hsum
              exact hsum
            have h2q : (0 : ℝ) ≤ 2 ^ q := by positivity
            calc 2 ^ q * (A ^ q + (2 * K) ^ q * (q.factorial : ℝ) *
                  (Real.exp (x / (2 * K)) * Real.exp (-(4 * L))))
                ≤ 2 ^ q * (Real.exp (-(4 * L)) *
                    (A ^ q + (2 * K) ^ q * (q.factorial : ℝ)) * Real.exp (x / (2 * K))) :=
                  mul_le_mul_of_nonneg_left key h2q
              _ = 2 ^ q * Real.exp (-(4 * L)) *
                    (A ^ q + (2 * K) ^ q * (q.factorial : ℝ)) * Real.exp (x / (2 * K)) := by ring
          calc x ^ q ≤ 2 ^ q *
                (A ^ q + (2 * K) ^ q * (q.factorial : ℝ) * Real.exp (y / (2 * K))) := hmid
            _ = 2 ^ q * (A ^ q + (2 * K) ^ q * (q.factorial : ℝ) *
                  (Real.exp (x / (2 * K)) * Real.exp (-(4 * L)))) := by rw [hexpy]
            _ ≤ C * Real.exp (x / (2 * K)) := hfinal
            _ ≤ A ^ (q - 2) * x ^ 2 + C * Real.exp (x / (2 * K)) := by
                have h0 : (0 : ℝ) ≤ A ^ (q - 2) * x ^ 2 := by positivity
                linarith
      have hRHS_int : Integrable (fun ω => A ^ (q - 2) * X ω ^ 2
          + C * Real.exp (X ω / (2 * K))) μ :=
        (hX2_int.const_mul (A ^ (q - 2))).add (hexp_int.const_mul C)
      have hXq_nonneg : 0 ≤ᵐ[μ] fun ω => X ω ^ q :=
        Filter.Eventually.of_forall (fun ω => by
          simpa using pow_nonneg (hXnn ω) q)
      have hXq_le : (fun ω => X ω ^ q) ≤ᵐ[μ]
          fun ω => A ^ (q - 2) * X ω ^ 2 + C * Real.exp (X ω / (2 * K)) :=
        Filter.Eventually.of_forall (fun ω => hpt (X ω) (hXnn ω))
      have hint : ∫ ω, X ω ^ q ∂μ
          ≤ A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ)
            + C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) := by
        have hmono : ∫ ω, X ω ^ q ∂μ
            ≤ ∫ ω, (A ^ (q - 2) * X ω ^ 2 + C * Real.exp (X ω / (2 * K))) ∂μ :=
          integral_mono_of_nonneg hXq_nonneg hRHS_int hXq_le
        have hsplit : ∫ ω, (A ^ (q - 2) * X ω ^ 2
              + C * Real.exp (X ω / (2 * K))) ∂μ
            = A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ)
              + C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) := by
          rw [integral_add (hX2_int.const_mul (A ^ (q - 2))) (hexp_int.const_mul C),
            integral_const_mul, integral_const_mul]
        linarith [hsplit]
      have hfin : A ^ (q - 2) * σ ^ 2 + C * 2
          ≤ ((q.factorial : ℝ) / 2) * σ ^ 2 * (32 * K * L) ^ (q - 2) := by
        set B : ℝ := ((q.factorial : ℝ) / 2) * σ ^ 2 * (32 * K * L) ^ (q - 2) with hB
        have hpone : ∀ (a : ℝ), 1 ≤ a → ∀ n : ℕ, (1 : ℝ) ≤ a ^ n := by
          intro a ha n
          have h := pow_le_pow_left (zero_le_one : (0 : ℝ) ≤ 1) ha n
          simpa using h
        have hC1pos : (0 : ℝ) < C1 := by linarith
        have hσ2pos : (0 : ℝ) < σ ^ 2 := by positivity
        have hC1sq : (16 : ℝ) ≤ C1 ^ 2 := by nlinarith [hC1]
        have hfac6 : (6 : ℝ) ≤ (q.factorial : ℝ) := by
          have h3 : Nat.factorial 3 ≤ q.factorial := Nat.factorial_le (by omega)
          have h3' : ((Nat.factorial 3 : ℕ) : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast h3
          have h3'' : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
          linarith [h3', h3'']
        have hE4 : Real.exp (-4) ≤ 1 / 16 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have h := Real.add_one_le_exp 1
            linarith
          have h4 : (16 : ℝ) ≤ Real.exp 1 ^ 4 := by
            have h := pow_le_pow_left (by norm_num : (0 : ℝ) ≤ 2) h2 4
            have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
            rwa [h16] at h
          have hexp4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
            have h := (Real.exp_nat_mul 1 4).symm
            simpa using h
          have hpos : (0 : ℝ) < Real.exp 1 ^ 4 := by positivity
          have key : (Real.exp 1 ^ 4)⁻¹ ≤ (16 : ℝ)⁻¹ := by
            have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h4
            simpa [one_div] using h
          calc Real.exp (-4) = (Real.exp 1 ^ 4)⁻¹ := by rw [Real.exp_neg, hexp4]
            _ ≤ (16 : ℝ)⁻¹ := key
            _ = 1 / 16 := by norm_num
        have hKsq : K ^ 2 ≤ σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) := by
          have hexpsq : (Real.exp (L - 1)) ^ 2 = Real.exp (2 * L - 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          have hsq0 : (K / σ) ^ 2 ≤ (Real.exp (L - 1) / C1) ^ 2 :=
            pow_le_pow_left (by positivity : (0 : ℝ) ≤ K / σ) hkey 2
          rw [div_pow, div_pow, hexpsq] at hsq0
          have h := (div_le_iff₀ hσ2pos).mp hsq0
          calc K ^ 2 ≤ Real.exp (2 * L - 2) / C1 ^ 2 * σ ^ 2 := h
            _ = σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) := by ring
        have hLexp : L ^ 2 * Real.exp (-(2 * L)) ≤ Real.exp (-2) := by
          have h1 : L ≤ Real.exp (L - 1) := by
            have h := Real.add_one_le_exp (L - 1)
            linarith
          have h2 : L ^ 2 ≤ (Real.exp (L - 1)) ^ 2 :=
            pow_le_pow_left (le_of_lt hLpos) h1 2
          have hexpsq : (Real.exp (L - 1)) ^ 2 = Real.exp (2 * L - 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          have h3 : L ^ 2 ≤ Real.exp (2 * L - 2) := by rw [← hexpsq]; exact h2
          have h4 : L ^ 2 * Real.exp (-(2 * L)) ≤ Real.exp (2 * L - 2) * Real.exp (-(2 * L)) :=
            mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos _))
          have h5 : Real.exp (2 * L - 2) * Real.exp (-(2 * L)) = Real.exp (-2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h5] at h4
          exact h4
        have hKL : K ^ 2 * L ^ 2 * Real.exp (-(4 * L)) ≤ σ ^ 2 * Real.exp (-4) / C1 ^ 2 := by
          have hexp_split : Real.exp (-(4 * L)) = Real.exp (-(2 * L)) * Real.exp (-(2 * L)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hstep1 : K ^ 2 * L ^ 2 * Real.exp (-(4 * L))
              = K ^ 2 * (L ^ 2 * Real.exp (-(2 * L))) * Real.exp (-(2 * L)) := by
            rw [hexp_split]; ring
          rw [hstep1]
          have hK2 : (0 : ℝ) ≤ K ^ 2 := by positivity
          have hE2 : (0 : ℝ) ≤ Real.exp (-(2 * L)) := le_of_lt (Real.exp_pos _)
          have hE1 : (0 : ℝ) ≤ Real.exp (-2) := le_of_lt (Real.exp_pos _)
          have h1 : K ^ 2 * (L ^ 2 * Real.exp (-(2 * L))) * Real.exp (-(2 * L))
              ≤ K ^ 2 * Real.exp (-2) * Real.exp (-(2 * L)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLexp hK2) hE2
          have h2 : K ^ 2 * Real.exp (-2) * Real.exp (-(2 * L))
              ≤ σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) * Real.exp (-2) * Real.exp (-(2 * L)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKsq hE1) hE2
          have h3 : σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) * Real.exp (-2) * Real.exp (-(2 * L))
              = σ ^ 2 * Real.exp (-4) / C1 ^ 2 := by
            have hexp4 : Real.exp (2 * L - 2) * Real.exp (-2) * Real.exp (-(2 * L))
                = Real.exp (-4) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) * Real.exp (-2) * Real.exp (-(2 * L))
                = σ ^ 2 * ((Real.exp (2 * L - 2) * Real.exp (-2) * Real.exp (-(2 * L))) / C1 ^ 2) := by
                  ring
              _ = σ ^ 2 * (Real.exp (-4) / C1 ^ 2) := by rw [hexp4]
              _ = σ ^ 2 * Real.exp (-4) / C1 ^ 2 := by ring
          linarith [h1, h2, h3]
        have hBpow : ((32 : ℝ) * K * L) ^ (q - 2)
            = 2 ^ (5 * (q - 2)) * K ^ (q - 2) * L ^ (q - 2) := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, mul_pow, mul_pow, pow_mul]
        have hBform : B = ((q.factorial : ℝ) / 2) * σ ^ 2
            * (2 ^ (5 * (q - 2)) * K ^ (q - 2) * L ^ (q - 2)) := by
          rw [hB, hBpow]
        have hfac3 : (3 : ℝ) ≤ (q.factorial : ℝ) / 2 := by
          have h := mul_le_mul_of_nonneg_right hfac6 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have e : (6 : ℝ) * (1 / 2) = 3 := by norm_num
          have e2 : (q.factorial : ℝ) * (1 / 2) = (q.factorial : ℝ) / 2 := by ring
          rw [e, e2] at h
          exact h
        have hi : 2 * (A ^ (q - 2) * σ ^ 2) ≤ B := by
          have h4 : (1 : ℝ) ≤ 4 ^ (q - 2) := hpone 4 (by norm_num) _
          have hcoef : (2 : ℝ) ≤ ((q.factorial : ℝ) / 2) * 4 ^ (q - 2) := by
            calc (2 : ℝ) = 2 * 1 := by ring
              _ ≤ ((q.factorial : ℝ) / 2) * 4 ^ (q - 2) :=
                  mul_le_mul (le_trans (by norm_num : (2 : ℝ) ≤ 3) hfac3) h4
                    (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 3) hfac3)
          have hA32 : (32 : ℝ) * K * L = 4 * A := by rw [hA]; ring
          have hpow : ((32 : ℝ) * K * L) ^ (q - 2) = 4 ^ (q - 2) * A ^ (q - 2) := by
            rw [hA32, mul_pow]
          have hx : (0 : ℝ) ≤ A ^ (q - 2) * σ ^ 2 :=
            mul_nonneg (pow_nonneg (le_of_lt hApos) _) (le_of_lt hσ2pos)
          calc 2 * (A ^ (q - 2) * σ ^ 2)
              ≤ (((q.factorial : ℝ) / 2) * 4 ^ (q - 2)) * (A ^ (q - 2) * σ ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef hx
            _ = ((q.factorial : ℝ) / 2) * σ ^ 2 * (32 * K * L) ^ (q - 2) := by
                rw [hpow]; ring
            _ = B := by rw [hB]
        have hP1 : (2 : ℝ) ^ (4 * q + 1) ≤ (2 : ℝ) ^ (5 * (q - 2)) * 256 := by
          have h1 : (2 : ℝ) ^ (5 * (q - 2)) * 2 ^ 8 = (2 : ℝ) ^ (5 * (q - 2) + 8) := by
            rw [← pow_add]
          have h2 : 5 * (q - 2) + 8 = 4 * q + 1 + (q - 3) := by omega
          have h3 : (2 : ℝ) ^ (4 * q + 1 + (q - 3))
              = (2 : ℝ) ^ (4 * q + 1) * 2 ^ (q - 3) := by
            rw [pow_add]
          have h4 : (1 : ℝ) ≤ 2 ^ (q - 3) := hpone 2 (by norm_num) _
          have h6 : (2 : ℝ) ^ 8 = 256 := by norm_num
          have h7 : (2 : ℝ) ^ (4 * q + 1) ≤ 2 ^ (4 * q + 1) * 2 ^ (q - 3) := by
            have hx : (0 : ℝ) ≤ 2 ^ (4 * q + 1) := pow_nonneg (by norm_num) _
            calc (2 : ℝ) ^ (4 * q + 1) = 2 ^ (4 * q + 1) * 1 := by ring
              _ ≤ 2 ^ (4 * q + 1) * 2 ^ (q - 3) := mul_le_mul_of_nonneg_left h4 hx
          rw [← h3, ← h2, ← h1, h6] at h7
          exact h7
        have hnum1 : 3 * (2 : ℝ) ^ (4 * q + 1) * Real.exp (-4)
            ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * C1 ^ 2 := by
          have hstep1 : 3 * (2 : ℝ) ^ (4 * q + 1) * Real.exp (-4)
              ≤ 48 * 2 ^ (5 * (q - 2)) := by
            have hc1 : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (4 * q + 1) := by positivity
            have h2 : 3 * (2 : ℝ) ^ (4 * q + 1) * Real.exp (-4)
                ≤ 3 * (2 : ℝ) ^ (4 * q + 1) * (1 / 16) :=
              mul_le_mul_of_nonneg_left hE4 hc1
            have h3 : 3 * (2 : ℝ) ^ (4 * q + 1) * (1 / 16) ≤ 48 * 2 ^ (5 * (q - 2)) := by
              linarith [hP1]
            exact le_trans h2 h3
          have hstep2 : 48 * 2 ^ (5 * (q - 2))
              ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * C1 ^ 2 := by
            have hQp : (0 : ℝ) ≤ 2 ^ (5 * (q - 2)) := pow_nonneg (by norm_num) _
            have hcoef : (48 : ℝ) ≤ ((q.factorial : ℝ) / 2) * C1 ^ 2 := by
              have h := mul_le_mul hfac3 hC1sq (by norm_num : (0 : ℝ) ≤ 16)
                (le_trans (by norm_num : (0 : ℝ) ≤ 3) hfac3)
              have e : (3 : ℝ) * 16 = 48 := by norm_num
              rwa [e] at h
            have h1 := mul_le_mul_of_nonneg_right hcoef hQp
            have h2 : ((q.factorial : ℝ) / 2) * C1 ^ 2 * 2 ^ (5 * (q - 2))
                = ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * C1 ^ 2 := by ring
            rw [h2] at h1
            exact h1
          exact le_trans hstep1 hstep2
        have hS1 : 3 * (2 ^ (q + 1) * Real.exp (-(4 * L)) * A ^ q) ≤ B := by
          have hAq : A ^ q = 8 ^ q * K ^ q * L ^ q := by rw [hA, mul_pow, mul_pow]
          have h8 : (8 : ℝ) ^ q = 2 ^ (3 * q) := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, pow_mul]
          have h2pow : (2 : ℝ) ^ (q + 1) * 2 ^ (3 * q) = (2 : ℝ) ^ (4 * q + 1) := by
            rw [← pow_add]; congr 1; ring
          have hKq : K ^ q = K ^ (q - 2) * K ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ q)]
          have hLq : L ^ q = L ^ (q - 2) * L ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ q)]
          have hid : 3 * (2 ^ (q + 1) * Real.exp (-(4 * L)) * A ^ q)
              = 3 * (2 ^ (4 * q + 1)
                  * (K ^ (q - 2) * L ^ (q - 2)) * (K ^ 2 * L ^ 2) * Real.exp (-(4 * L))) := by
            rw [hAq, h8, hKq, hLq]
            calc 3 * (2 ^ (q + 1) * Real.exp (-(4 * L))
                  * (2 ^ (3 * q) * (K ^ (q - 2) * K ^ 2) * (L ^ (q - 2) * L ^ 2)))
                = 3 * ((2 ^ (q + 1) * 2 ^ (3 * q)) * (K ^ (q - 2) * L ^ (q - 2))
                    * (K ^ 2 * L ^ 2) * Real.exp (-(4 * L))) := by ring
              _ = 3 * (2 ^ (4 * q + 1) * (K ^ (q - 2) * L ^ (q - 2))
                    * (K ^ 2 * L ^ 2) * Real.exp (-(4 * L))) := by rw [h2pow]
          rw [hid, hBform]
          have hK2q : (0 : ℝ) ≤ K ^ (q - 2) * L ^ (q - 2) := by positivity
          have hstep : K ^ (q - 2) * L ^ (q - 2) * (K ^ 2 * L ^ 2 * Real.exp (-(4 * L)))
              ≤ K ^ (q - 2) * L ^ (q - 2) * (σ ^ 2 * Real.exp (-4) / C1 ^ 2) :=
            mul_le_mul_of_nonneg_left hKL hK2q
          have hmul : 3 * 2 ^ (4 * q + 1) * Real.exp (-4)
                * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2)
              ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2) := by
            have hx : (0 : ℝ) ≤ (K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2 := by positivity
            have h := mul_le_mul_of_nonneg_right hnum1 hx
            have hc1 : ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2) * C1 ^ 2
                = (K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 :=
              div_mul_cancel₀ ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2)
                (by positivity : C1 ^ 2 ≠ 0)
            have he : ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * C1 ^ 2
                  * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2)
                = ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                  * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2) := by
              calc ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * C1 ^ 2
                    * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2)
                  = ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                    * (((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2) * C1 ^ 2) := by ring
                _ = ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                    * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2) := by rw [hc1]
            rw [he] at h
            exact h
          have hCs : (0 : ℝ) < C1 ^ 2 := by linarith
          have hstep2 : 3 * 2 ^ (4 * q + 1)
                * (K ^ (q - 2) * L ^ (q - 2) * (K ^ 2 * L ^ 2 * Real.exp (-(4 * L))))
              ≤ 3 * 2 ^ (4 * q + 1)
                * (K ^ (q - 2) * L ^ (q - 2) * (σ ^ 2 * Real.exp (-4) / C1 ^ 2)) := by
            have hx : (0 : ℝ) ≤ 3 * 2 ^ (4 * q + 1) := by positivity
            exact mul_le_mul_of_nonneg_left hstep hx
          calc 3 * (2 ^ (4 * q + 1) * (K ^ (q - 2) * L ^ (q - 2)) * (K ^ 2 * L ^ 2)
                * Real.exp (-(4 * L)))
              = 3 * 2 ^ (4 * q + 1)
                  * (K ^ (q - 2) * L ^ (q - 2) * (K ^ 2 * L ^ 2 * Real.exp (-(4 * L)))) := by ring
            _ ≤ 3 * 2 ^ (4 * q + 1)
                  * (K ^ (q - 2) * L ^ (q - 2) * (σ ^ 2 * Real.exp (-4) / C1 ^ 2)) := hstep2
            _ = 3 * 2 ^ (4 * q + 1) * Real.exp (-4)
                  * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2 / C1 ^ 2) := by ring
            _ ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                  * ((K ^ (q - 2) * L ^ (q - 2)) * σ ^ 2) := hmul
            _ = ((q.factorial : ℝ) / 2) * σ ^ 2
                  * (2 ^ (5 * (q - 2)) * K ^ (q - 2) * L ^ (q - 2)) := by ring
        have hP2 : (2 : ℝ) ^ (2 * q + 1) ≤ (2 : ℝ) ^ (5 * (q - 2)) * 16 := by
          have h1 : (2 : ℝ) ^ (5 * (q - 2)) * 2 ^ 4 = (2 : ℝ) ^ (5 * (q - 2) + 4) := by
            rw [← pow_add]
          have h2 : 5 * (q - 2) + 4 = 2 * q + 1 + (3 * q - 7) := by omega
          have h3 : (2 : ℝ) ^ (2 * q + 1 + (3 * q - 7))
              = (2 : ℝ) ^ (2 * q + 1) * 2 ^ (3 * q - 7) := by
            rw [pow_add]
          have h4 : (1 : ℝ) ≤ 2 ^ (3 * q - 7) := hpone 2 (by norm_num) _
          have h6 : (2 : ℝ) ^ 4 = 16 := by norm_num
          have h7 : (2 : ℝ) ^ (2 * q + 1) ≤ 2 ^ (2 * q + 1) * 2 ^ (3 * q - 7) := by
            have hx : (0 : ℝ) ≤ 2 ^ (2 * q + 1) := pow_nonneg (by norm_num) _
            calc (2 : ℝ) ^ (2 * q + 1) = 2 ^ (2 * q + 1) * 1 := by ring
              _ ≤ 2 ^ (2 * q + 1) * 2 ^ (3 * q - 7) := mul_le_mul_of_nonneg_left h4 hx
          rw [← h3, ← h2, ← h1, h6] at h7
          exact h7
        have hnum2 : 12 * (2 : ℝ) ^ (2 * q + 1) * Real.exp (-4)
            ≤ (2 : ℝ) ^ (5 * (q - 2)) * C1 ^ 2 := by
          have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ (5 * (q - 2)) := pow_nonneg (by norm_num) _
          have hX : (0 : ℝ) ≤ 12 * (2 : ℝ) ^ (2 * q + 1) := by positivity
          have hstep1 : 12 * (2 : ℝ) ^ (2 * q + 1) * Real.exp (-4)
              ≤ 12 * (2 : ℝ) ^ (2 * q + 1) * (1 / 16) :=
            mul_le_mul_of_nonneg_left hE4 hX
          have hstep2 : 12 * (2 : ℝ) ^ (2 * q + 1) * (1 / 16)
              ≤ 12 * (2 : ℝ) ^ (5 * (q - 2)) := by
            have hc : (0 : ℝ) ≤ 12 * (1 / 16) := by norm_num
            have h := mul_le_mul_of_nonneg_left hP2 hc
            have e1 : (12 * (1 / 16)) * (2 : ℝ) ^ (2 * q + 1)
                = 12 * (2 : ℝ) ^ (2 * q + 1) * (1 / 16) := by ring
            have e2 : (12 * (1 / 16)) * ((2 : ℝ) ^ (5 * (q - 2)) * 16)
                = 12 * (2 : ℝ) ^ (5 * (q - 2)) := by ring
            rw [e1, e2] at h
            exact h
          have hstep3 : 12 * (2 : ℝ) ^ (5 * (q - 2))
              ≤ (2 : ℝ) ^ (5 * (q - 2)) * C1 ^ 2 := by
            have h12 : (12 : ℝ) ≤ C1 ^ 2 := le_trans (by norm_num : (12 : ℝ) ≤ 16) hC1sq
            have h := mul_le_mul_of_nonneg_right h12 hQ
            have he : C1 ^ 2 * (2 : ℝ) ^ (5 * (q - 2))
                = (2 : ℝ) ^ (5 * (q - 2)) * C1 ^ 2 := by ring
            rw [he] at h
            exact h
          exact le_trans hstep1 (le_trans hstep2 hstep3)
        have hS2 : 6 * (2 ^ (q + 1) * Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ))) ≤ B := by
          have h2Kq : (2 * K) ^ q = 2 ^ q * K ^ q := by rw [mul_pow]
          have hKq : K ^ q = K ^ (q - 2) * K ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ q)]
          have h2pow : (2 : ℝ) ^ (q + 1) * 2 ^ q = (2 : ℝ) ^ (2 * q + 1) := by
            rw [← pow_add]; congr 1; ring
          have hLq2 : (1 : ℝ) ≤ L ^ (q - 2) := hpone L hL1 _
          have hCs : (0 : ℝ) < C1 ^ 2 := by linarith
          have hσ2 : (0 : ℝ) ≤ σ ^ 2 := le_of_lt hσ2pos
          have hK2q : (0 : ℝ) ≤ K ^ (q - 2) := by positivity
          have hid : 6 * (2 ^ (q + 1) * Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ)))
              = 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ) * (K ^ (q - 2) * K ^ 2)
                * Real.exp (-(4 * L)) := by
            rw [h2Kq, hKq]
            calc 6 * (2 ^ (q + 1) * Real.exp (-(4 * L))
                  * (2 ^ q * (K ^ (q - 2) * K ^ 2) * (q.factorial : ℝ)))
                = 6 * (2 ^ (q + 1) * 2 ^ q) * (q.factorial : ℝ) * (K ^ (q - 2) * K ^ 2)
                    * Real.exp (-(4 * L)) := by ring
              _ = 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ) * (K ^ (q - 2) * K ^ 2)
                    * Real.exp (-(4 * L)) := by rw [h2pow]
          have hKsq' : K ^ 2 ≤ σ ^ 2 * Real.exp (2 * L - 2) / C1 ^ 2 := by
            calc K ^ 2 ≤ σ ^ 2 * (Real.exp (2 * L - 2) / C1 ^ 2) := hKsq
              _ = σ ^ 2 * Real.exp (2 * L - 2) / C1 ^ 2 := by ring
          have hexpL : Real.exp (2 * L - 2) * Real.exp (-(4 * L)) ≤ Real.exp (-4) := by
            have hle : Real.exp (2 * L - 2) * Real.exp (-(4 * L)) = Real.exp (-2 * L - 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hle]
            have harg : -2 * L - 2 ≤ (-4 : ℝ) := by linarith
            exact Real.exp_le_exp.mpr harg
          have hKL3 : K ^ (q - 2) * K ^ 2 * Real.exp (-(4 * L))
              ≤ K ^ (q - 2) * σ ^ 2 * Real.exp (-4) / C1 ^ 2 := by
            have hE : (0 : ℝ) ≤ Real.exp (-(4 * L)) := le_of_lt (Real.exp_pos _)
            have h1 : K ^ (q - 2) * K ^ 2 * Real.exp (-(4 * L))
                ≤ K ^ (q - 2) * (σ ^ 2 * Real.exp (2 * L - 2) / C1 ^ 2) * Real.exp (-(4 * L)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsq' hK2q) hE
            have hx : (0 : ℝ) ≤ K ^ (q - 2) * σ ^ 2 / C1 ^ 2 := by positivity
            have h2 : Real.exp (2 * L - 2) * Real.exp (-(4 * L)) * (K ^ (q - 2) * σ ^ 2 / C1 ^ 2)
                ≤ Real.exp (-4) * (K ^ (q - 2) * σ ^ 2 / C1 ^ 2) :=
              mul_le_mul_of_nonneg_right hexpL hx
            have e1 : K ^ (q - 2) * (σ ^ 2 * Real.exp (2 * L - 2) / C1 ^ 2) * Real.exp (-(4 * L))
                = Real.exp (2 * L - 2) * Real.exp (-(4 * L)) * (K ^ (q - 2) * σ ^ 2 / C1 ^ 2) := by
              ring
            have e2 : Real.exp (-4) * (K ^ (q - 2) * σ ^ 2 / C1 ^ 2)
                = K ^ (q - 2) * σ ^ 2 * Real.exp (-4) / C1 ^ 2 := by ring
            rw [e1] at h1
            rw [← e2]
            exact le_trans h1 h2
          have hscal : 6 * 2 ^ (2 * q + 1) * Real.exp (-4) / C1 ^ 2 ≤ 2 ^ (5 * (q - 2)) / 2 := by
            rw [div_le_iff₀ hCs]
            have hhalf : (2 : ℝ) ^ (5 * (q - 2)) / 2 * C1 ^ 2
                = (2 : ℝ) ^ (5 * (q - 2)) * C1 ^ 2 * (1 / 2) := by ring
            rw [hhalf]
            calc 6 * 2 ^ (2 * q + 1) * Real.exp (-4)
                = 12 * 2 ^ (2 * q + 1) * Real.exp (-4) * (1 / 2) := by ring
              _ ≤ ((2 : ℝ) ^ (5 * (q - 2)) * C1 ^ 2) * (1 / 2) :=
                  mul_le_mul_of_nonneg_right hnum2 (by norm_num)
          have hmulB : 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ)
                * (K ^ (q - 2) * σ ^ 2 * Real.exp (-4) / C1 ^ 2)
              ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2) := by
            have hx : (0 : ℝ) ≤ (q.factorial : ℝ) * (K ^ (q - 2) * σ ^ 2) := by positivity
            have h := mul_le_mul_of_nonneg_right hscal hx
            calc 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ)
                  * (K ^ (q - 2) * σ ^ 2 * Real.exp (-4) / C1 ^ 2)
                = (6 * 2 ^ (2 * q + 1) * Real.exp (-4) / C1 ^ 2)
                  * ((q.factorial : ℝ) * (K ^ (q - 2) * σ ^ 2)) := by ring
              _ ≤ (2 ^ (5 * (q - 2)) / 2)
                  * ((q.factorial : ℝ) * (K ^ (q - 2) * σ ^ 2)) := h
              _ = ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2) := by ring
          rw [hid, hBform]
          calc 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ) * (K ^ (q - 2) * K ^ 2)
                * Real.exp (-(4 * L))
              = 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ)
                  * (K ^ (q - 2) * K ^ 2 * Real.exp (-(4 * L))) := by ring
            _ ≤ 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ)
                  * (K ^ (q - 2) * σ ^ 2 * Real.exp (-4) / C1 ^ 2) := by
                have hx : (0 : ℝ) ≤ 6 * 2 ^ (2 * q + 1) * (q.factorial : ℝ) := by positivity
                exact mul_le_mul_of_nonneg_left hKL3 hx
            _ ≤ ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2) := hmulB
            _ ≤ ((q.factorial : ℝ) / 2) * σ ^ 2
                  * (2 ^ (5 * (q - 2)) * K ^ (q - 2) * L ^ (q - 2)) := by
                have hx : (0 : ℝ) ≤
                    ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2) := by positivity
                have hy : (1 : ℝ)
                      * (((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2))
                    ≤ L ^ (q - 2)
                      * (((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2)) :=
                  mul_le_mul_of_nonneg_right hLq2 hx
                calc ((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2)
                    = 1 * (((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2))
                        * (K ^ (q - 2) * σ ^ 2)) := by ring
                  _ ≤ L ^ (q - 2)
                        * (((q.factorial : ℝ) / 2) * 2 ^ (5 * (q - 2)) * (K ^ (q - 2) * σ ^ 2)) := hy
                  _ = ((q.factorial : ℝ) / 2) * σ ^ 2
                        * (2 ^ (5 * (q - 2)) * K ^ (q - 2) * L ^ (q - 2)) := by ring
        have h2C : C * 2 = 2 ^ (q + 1) * Real.exp (-(4 * L)) * A ^ q
            + 2 ^ (q + 1) * Real.exp (-(4 * L)) * ((2 * K) ^ q * (q.factorial : ℝ)) := by
          rw [hC]; ring
        rw [h2C]
        clear hpt hint hRHS_int hXq_le hXq_nonneg hsplit_pow hfac_pow hKL hLexp hKsq hBpow hBform
          hnum1 hnum2 hP1 hP2 hE4 hfac6 hC1sq hσ2pos hC1pos hpone hfac3 htail hexp_le hexp_int
          hkey hCnonneg hX2 hX2_int hpsi hX hXnn pow_le_pow_left hℓ1 hℓpos hL1 hA2K hB hK hσ hC1
        linarith [hi, hS1, hS2]
      have hstep : A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ)
            + C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ)
          ≤ A ^ (q - 2) * σ ^ 2 + C * 2 := by
        have h1 : (0 : ℝ) ≤ A ^ (q - 2) := pow_nonneg (le_of_lt hApos) _
        have hb1 : A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ) ≤ A ^ (q - 2) * σ ^ 2 :=
          mul_le_mul_of_nonneg_left hX2 h1
        have hb2 : C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) ≤ C * 2 :=
          mul_le_mul_of_nonneg_left hexp_le hCnonneg
        exact add_le_add hb1 hb2
      constructor
      · calc ∫ ω, X ω ^ q ∂μ
            ≤ A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ)
                + C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) := hint
          _ ≤ A ^ (q - 2) * σ ^ 2 + C * 2 := hstep
          _ ≤ ((q.factorial : ℝ) / 2) * σ ^ 2 * (32 * K * L) ^ (q - 2) := hfin
      · have hRHSnn : 0 ≤ᵐ[μ] fun ω => A ^ (q - 2) * X ω ^ 2
            + C * Real.exp (X ω / (2 * K)) :=
          Filter.Eventually.of_forall (fun ω => by
            have h1 : (0 : ℝ) ≤ A ^ (q - 2) * X ω ^ 2 :=
              mul_nonneg (pow_nonneg (le_of_lt hApos) _) (pow_nonneg (hXnn ω) 2)
            have h2 : (0 : ℝ) ≤ C * Real.exp (X ω / (2 * K)) :=
              mul_nonneg hCnonneg (le_of_lt (Real.exp_pos _))
            exact add_nonneg h1 h2)
        calc ∫⁻ (ω : Ω), ENNReal.ofReal (X ω ^ q) ∂μ
            ≤ ∫⁻ (ω : Ω), ENNReal.ofReal (A ^ (q - 2) * X ω ^ 2
                + C * Real.exp (X ω / (2 * K))) ∂μ :=
              lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hpt (X ω) (hXnn ω)))
          _ = ENNReal.ofReal (∫ ω, (A ^ (q - 2) * X ω ^ 2
                + C * Real.exp (X ω / (2 * K))) ∂μ) :=
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hRHS_int hRHSnn).symm
          _ = ENNReal.ofReal (A ^ (q - 2) * (∫ ω, X ω ^ 2 ∂μ)
                + C * (∫ ω, Real.exp (X ω / (2 * K)) ∂μ)) := by
              rw [integral_add (hX2_int.const_mul (A ^ (q - 2))) (hexp_int.const_mul C),
                integral_const_mul, integral_const_mul]
          _ ≤ ENNReal.ofReal (A ^ (q - 2) * σ ^ 2 + C * 2) :=
              ENNReal.ofReal_le_ofReal hstep
          _ ≤ ENNReal.ofReal (((q.factorial : ℝ) / 2) * σ ^ 2
                * (32 * K * wobEll C1 K σ) ^ (q - 2)) := ENNReal.ofReal_le_ofReal hfin
    exact hmain
  /- @proof-region region.target-node.session.d621f0b83a82db5c end -/

end Statlib.Imported
end

