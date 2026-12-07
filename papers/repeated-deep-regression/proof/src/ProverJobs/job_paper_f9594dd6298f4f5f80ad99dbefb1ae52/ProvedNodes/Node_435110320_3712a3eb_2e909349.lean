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
theorem statopia_math_node_435110320_3712a3eb : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (h𝓕meas : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1)
    (hf0bound : ∀ x, |f0 x| ≤ b1)
    (h𝓕bound : IsUniformlyBoundedClass 𝓕 b1)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (hXmeas : ∀ i j, Measurable (fun ω => X ω i j))
    (rstar : ℝ) (hrstar : 0 < rstar)
    (φ : ℝ → ℝ) (hφsubroot : IsSubRootFrom φ rstar) (hφfix : φ rstar ≤ rstar)
    (r : ℝ) (hr : b1 ^ 2 * rstar ≤ r)
    (hfix : ∀ ρ : ℝ, rstar ≤ ρ → ∀ H : Finset (𝒳 → ℝ),
      (∀ f ∈ H, f ∈ 𝓕) →
      (∀ f ∈ H, integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
      ∫ ω, (if hH : H.Nonempty then
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              H.sup' hH (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|)
        else 0) ∂μ ≤ b1 * φ ρ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (if hGne : G.Nonempty then
        ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            G.sup' hGne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) *
                  ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))|)
      else 0) ∂μ ≤ 8 * b1 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.66cd127c52ce68f7 begin -/
  intro 𝒳 inst𝒳 Px hPx 𝓕 h𝓕meas f0 hf0 b1 hb1 hf0bound h𝓕bound n m hn hm Ωp instΩp μ hμ X hXmeas
    rstar hrstar φ hφsubroot hφfix r hr hfix G hG
  have hb1pos : (0 : ℝ) < b1 := hb1
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := by positivity
  have hr_pos : (0 : ℝ) < r := by
    have h := mul_pos hb1sq_pos hrstar
    linarith
  classical
  have hGmeas : ∀ f ∈ G, Measurable f := fun f hf => h𝓕meas f (hG f hf)
  have hGbound : ∀ f ∈ G, ∀ x, |f x| ≤ b1 := fun f hf => h𝓕bound f (hG f hf)
  have hdiv_le : ∀ a c : ℝ, a ≤ c → a / b1 ^ 2 ≤ c / b1 ^ 2 := by
    intro a c hac
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hac (by positivity)
  have hρ0 : rstar ≤ r / b1 ^ 2 := by
    have h1 : b1 ^ 2 * rstar / b1 ^ 2 ≤ r / b1 ^ 2 := hdiv_le _ _ hr
    have h2 : b1 ^ 2 * rstar / b1 ^ 2 = rstar := by field_simp
    linarith
  have hρ_ge : ∀ k : ℕ, rstar ≤ (4 : ℝ) ^ k * r / b1 ^ 2 := by
    intro k
    have hp : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h1 : r / b1 ^ 2 ≤ (4 : ℝ) ^ k * r / b1 ^ 2 := by
      apply hdiv_le
      nlinarith
    linarith
  have meas_sup' : ∀ (s : Finset (𝒳 → ℝ)) (hs : s.Nonempty) (g : (𝒳 → ℝ) → Ωp → ℝ),
      (∀ f ∈ s, Measurable (g f)) → Measurable (fun ω => s.sup' hs (fun f => g f ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs (by simp)
    | insert a t ha ih =>
      intro hs g hg
      by_cases ht : t.Nonempty
      · simp only [Finset.sup'_insert ht]
        exact (hg a (Finset.mem_insert_self a t)).sup
          (ih ht g (fun f hf => hg f (Finset.mem_insert_of_mem hf)))
      · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        have hins : insert a t = ({a} : Finset (𝒳 → ℝ)) := by rw [hte]; ext x; simp
        simp only [hins, Finset.sup'_singleton]
        exact hg a (by rw [hins]; exact Finset.mem_singleton_self a)
  set Aexp : (Fin n → Fin m → Bool) → (𝒳 → ℝ) → Ωp → ℝ := fun σ f ω =>
    ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) with hAexp
  set Gk : ℕ → Finset (𝒳 → ℝ) := fun k =>
    G.filter (fun f => integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ k * r) with hGk
  have hGk_mem : ∀ (k : ℕ) (f : 𝒳 → ℝ),
      f ∈ Gk k ↔ f ∈ G ∧ integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ k * r := by
    intro k f
    simp only [hGk, Finset.mem_filter]
  have hKex : ∃ K : ℕ, ∀ f ∈ G, integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ K * r := by
    by_cases hG0 : G.Nonempty
    · obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
        (G.sup' hG0 (fun f => integratedSquaredError Px f f0) / r)
        (show (1 : ℝ) < 4 by norm_num)
      refine ⟨K, fun f hf => ?_⟩
      have h1 : integratedSquaredError Px f f0 ≤
          G.sup' hG0 (fun g => integratedSquaredError Px g f0) :=
        Finset.le_sup' (fun g => integratedSquaredError Px g f0) hf
      have h3 := mul_lt_mul_of_pos_right hK hr_pos
      rw [div_mul_cancel₀ _ hr_pos.ne'] at h3
      linarith
    · exact ⟨0, fun f hf => absurd ⟨f, hf⟩ hG0⟩
  obtain ⟨K, hKbound⟩ := hKex
  have hfix_form : ∀ k : ℕ,
      ∫ ω, (if h : (Gk k).Nonempty then
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, (Gk k).sup' h (fun f => |Aexp σ f ω|)
        else 0) ∂μ ≤ b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2) := by
    intro k
    have h := hfix ((4 : ℝ) ^ k * r / b1 ^ 2) (hρ_ge k) (Gk k)
      (fun f hf => hG f ((hGk_mem k f).mp hf).1)
      (fun f hf => by
        have h1 := ((hGk_mem k f).mp hf).2
        have h2 : b1 ^ 2 * ((4 : ℝ) ^ k * r / b1 ^ 2) = (4 : ℝ) ^ k * r := by field_simp
        linarith)
    simpa only [hAexp] using h
  set Fk : ℕ → Ωp → ℝ := fun k ω =>
    ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
      ∑ σ : Fin n → Fin m → Bool,
        (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) with hFk
  have hFk_shift : ∀ (k : ℕ) (ω : Ωp),
      Fk k ω = (if h : (Gk k).Nonempty then
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, (Gk k).sup' h (fun f => |Aexp σ f ω|)
        else 0) := by
    intro k ω
    simp only [hFk]
    by_cases h : (Gk k).Nonempty
    · simp only [dif_pos h]
    · simp only [dif_neg h, Finset.sum_const_zero, mul_zero]
  have hFk_bound : ∀ k : ℕ, ∫ ω, Fk k ω ∂μ ≤ b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2) := by
    intro k
    refine le_of_eq_of_le ?_ (hfix_form k)
    congr 1
    funext ω
    exact hFk_shift k ω
  have hAfac : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ) (ω : Ωp),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))
        = Aexp σ f ω / (integratedSquaredError Px f f0 + r) := by
    intro σ f ω
    have hterm : ∀ i : Fin n,
        (∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))
        = (∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
          (f (X ω i j) - f0 (X ω i j))) / (integratedSquaredError Px f f0 + r) := by
      intro i
      have hstep : ∀ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r))
          = repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r) := fun j => (mul_div_assoc _ _ _).symm
      rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.sum_div]
    rw [hAexp]
    show ((n : ℝ) * (m : ℝ))⁻¹ *
        (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
          ((f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)))
      = ((n : ℝ) * (m : ℝ))⁻¹ *
        (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) *
          (f (X ω i j) - f0 (X ω i j))) / (integratedSquaredError Px f f0 + r)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
    exact (mul_div_assoc _ _ _).symm
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
    exact mul_pos h1 h2
  have hAexp_bound : ∀ (σ : Fin n → Fin m → Bool) (f : 𝒳 → ℝ) (ω : Ωp), f ∈ 𝓕 →
      |Aexp σ f ω| ≤ 2 * b1 := by
    intro σ f ω hf
    have hterm : ∀ (i : Fin n) (j : Fin m),
        |repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
      intro i j
      have hsgn : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
        cases σ i j <;> simp [repeatedMeasuresRademacherSign]
      have h1 : |f (X ω i j)| ≤ b1 := h𝓕bound f hf (X ω i j)
      have h2 : |f0 (X ω i j)| ≤ b1 := hf0bound (X ω i j)
      rw [abs_mul, hsgn, one_mul]
      calc |f (X ω i j) - f0 (X ω i j)| ≤ |f (X ω i j)| + |f0 (X ω i j)| := abs_sub _ _
        _ ≤ 2 * b1 := by linarith
    have hinner : ∀ i : Fin n,
        |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ (m : ℝ) * (2 * b1) := by
      intro i
      have h1 : |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ ∑ j : Fin m, 2 * b1 := Finset.sum_le_sum (fun j _ => hterm i j)
      have h3 : ∑ j : Fin m, (2 * b1) = (m : ℝ) * (2 * b1) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    have hsum : |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
        ≤ (n : ℝ) * (m : ℝ) * (2 * b1) := by
      have h1 : |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i : Fin n, |∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
          ≤ ∑ i : Fin n, (m : ℝ) * (2 * b1) := Finset.sum_le_sum (fun i _ => hinner i)
      have h3 : ∑ i : Fin n, ((m : ℝ) * (2 * b1)) = (n : ℝ) * ((m : ℝ) * (2 * b1)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h4 : (n : ℝ) * ((m : ℝ) * (2 * b1)) = (n : ℝ) * (m : ℝ) * (2 * b1) := by ring
      linarith
    rw [hAexp]
    have h1 : |((n : ℝ) * (m : ℝ))⁻¹ *
        (∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)))|
        = ((n : ℝ) * (m : ℝ))⁻¹ *
          |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnm_pos)]
    rw [h1]
    calc ((n : ℝ) * (m : ℝ))⁻¹ *
          |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j))|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hnm_pos))
      _ = 2 * b1 := by
          rw [← mul_assoc, inv_mul_cancel₀ hnm_pos.ne', one_mul]
  have hpeel : ∀ f ∈ G, ∃ k : ℕ, k ≤ K ∧ integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ k * r ∧
      ∀ j : ℕ, j < k → ¬ (integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ j * r) := by
    intro f hf
    have hex : ∃ k : ℕ, k ≤ K ∧ integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ k * r :=
      ⟨K, le_rfl, hKbound f hf⟩
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hk1, hk2, ?_⟩
    intro j hj hC
    exact Nat.find_min hex hj ⟨by omega, hC⟩
  have hφ0_nn : 0 ≤ φ (r / b1 ^ 2) := by
    have h1 := hφsubroot.1 (r / b1 ^ 2) hρ0
    have h2 : (0 : ℝ) < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.mpr (div_pos hr_pos hb1sq_pos)
    have h3 : 0 ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) * Real.sqrt (r / b1 ^ 2) :=
      mul_nonneg h1 (le_of_lt h2)
    rwa [div_mul_cancel₀ _ h2.ne'] at h3
  have hpow4 : ∀ k : ℕ, (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    intro k
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, sq]
  have hφk : ∀ k : ℕ, φ ((4 : ℝ) ^ k * r / b1 ^ 2) ≤ (2 : ℝ) ^ k * φ (r / b1 ^ 2) := by
    intro k
    have hspos : (0 : ℝ) < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.mpr (div_pos hr_pos hb1sq_pos)
    have hρkpos : (0 : ℝ) < (4 : ℝ) ^ k * r / b1 ^ 2 :=
      div_pos (mul_pos (pow_pos (by norm_num) k) hr_pos) hb1sq_pos
    have hsk_pos : (0 : ℝ) < Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) := Real.sqrt_pos.mpr hρkpos
    have hρ0_le : r / b1 ^ 2 ≤ (4 : ℝ) ^ k * r / b1 ^ 2 := by
      apply hdiv_le
      have hp : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hmono : φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2)
        ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) := hφsubroot.2 _ _ hρ0 hρ0_le
    have hsk : Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) = (2 : ℝ) ^ k * Real.sqrt (r / b1 ^ 2) := by
      rw [hpow4 k]
      rw [show ((2 : ℝ) ^ k) ^ 2 * r / b1 ^ 2 = ((2 : ℝ) ^ k) ^ 2 * (r / b1 ^ 2) by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsplit1 : φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) *
        Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) = φ ((4 : ℝ) ^ k * r / b1 ^ 2) :=
      div_mul_cancel₀ _ hsk_pos.ne'
    have hsplit2 : φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) * Real.sqrt (r / b1 ^ 2)
        = φ (r / b1 ^ 2) := div_mul_cancel₀ _ hspos.ne'
    rw [← hsplit1]
    calc φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) *
          Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2)
        = φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) *
            ((2 : ℝ) ^ k * Real.sqrt (r / b1 ^ 2)) := by rw [hsk]
      _ ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) *
            ((2 : ℝ) ^ k * Real.sqrt (r / b1 ^ 2)) :=
          mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = (φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) * Real.sqrt (r / b1 ^ 2)) * (2 : ℝ) ^ k := by ring
      _ = φ (r / b1 ^ 2) * (2 : ℝ) ^ k := by rw [hsplit2]
      _ = (2 : ℝ) ^ k * φ (r / b1 ^ 2) := by ring
  have hgeom_formula : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 * ((1 : ℝ) / 2) ^ (n + 1) = ((1 : ℝ) / 2) ^ n := by
        rw [pow_succ]
        ring
      linarith
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    intro n
    rw [hgeom_formula n]
    have hnn : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ n := by positivity
    linarith
  have hgeom' : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((2 : ℝ) ^ k / (4 : ℝ) ^ k) ≤ 2 := by
    intro n
    have hstep : ∀ k : ℕ, ((2 : ℝ) ^ k / (4 : ℝ) ^ k) = ((1 : ℝ) / 2) ^ k := by
      intro k
      rw [← div_pow]
      norm_num
    calc ∑ k ∈ Finset.range n, ((2 : ℝ) ^ k / (4 : ℝ) ^ k)
        = ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k := Finset.sum_congr rfl (fun k _ => hstep k)
      _ ≤ 2 := hgeom n
  have hfinsum : ∑ k ∈ Finset.range (K + 1),
        ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2))
      ≤ 8 * b1 * φ (r / b1 ^ 2) / r := by
    have h1 : ∀ k : ℕ, ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2))
        ≤ ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * ((2 : ℝ) ^ k * φ (r / b1 ^ 2))) := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num)
        (le_of_lt (mul_pos (pow_pos (by norm_num) k) hr_pos)))
      exact mul_le_mul_of_nonneg_left (hφk k) (le_of_lt hb1pos)
    have h2 : ∀ k : ℕ, ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * ((2 : ℝ) ^ k * φ (r / b1 ^ 2)))
        = ((4 * b1 * φ (r / b1 ^ 2)) / r) * ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := by
      intro k
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have h3 : ∑ k ∈ Finset.range (K + 1), ((4 * b1 * φ (r / b1 ^ 2)) / r) *
          ((2 : ℝ) ^ k / (4 : ℝ) ^ k)
        = ((4 * b1 * φ (r / b1 ^ 2)) / r) *
            ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
    have h4 : (0 : ℝ) ≤ (4 * b1 * φ (r / b1 ^ 2)) / r :=
      div_nonneg (by nlinarith [hb1pos, hφ0_nn]) (le_of_lt hr_pos)
    calc ∑ k ∈ Finset.range (K + 1),
          ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2))
        ≤ ∑ k ∈ Finset.range (K + 1),
            ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (b1 * ((2 : ℝ) ^ k * φ (r / b1 ^ 2))) :=
          Finset.sum_le_sum (fun k _ => h1 k)
      _ = ∑ k ∈ Finset.range (K + 1), ((4 * b1 * φ (r / b1 ^ 2)) / r) * ((2 : ℝ) ^ k / (4 : ℝ) ^ k) :=
          Finset.sum_congr rfl (fun k _ => h2 k)
      _ = ((4 * b1 * φ (r / b1 ^ 2)) / r) *
            ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ k / (4 : ℝ) ^ k) := h3
      _ ≤ ((4 * b1 * φ (r / b1 ^ 2)) / r) * 2 :=
          mul_le_mul_of_nonneg_left (hgeom' (K + 1)) h4
      _ = 8 * b1 * φ (r / b1 ^ 2) / r := by ring
  by_cases hGne : G.Nonempty
  · have hT_nonneg : ∀ (k : ℕ) (σ : Fin n → Fin m → Bool) (ω : Ωp),
        0 ≤ (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) := by
      intro k σ ω
      by_cases h : (Gk k).Nonempty
      · rw [dif_pos h]
        obtain ⟨g0, hg0⟩ := h
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun f => |Aexp σ f ω|) hg0)
      · rw [dif_neg h]
    have hcoef_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ (4 : ℝ) / ((4 : ℝ) ^ k * r) := fun k =>
      div_nonneg (by norm_num) (le_of_lt (mul_pos (pow_pos (by norm_num) k) hr_pos))
    have hpt : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp),
        G.sup' hGne (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|)
          ≤ ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) *
              (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) := by
      intro σ ω
      refine Finset.sup'_le hGne (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|)
        (fun f hf => ?_)
      obtain ⟨kf, hkfK, hkfC, hkfmin⟩ := hpeel f hf
      have hCnn : (0 : ℝ) ≤ integratedSquaredError Px f f0 :=
        _root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
      have hden_pos : (0 : ℝ) < integratedSquaredError Px f f0 + r := by linarith
      have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ kf * r := mul_pos (pow_pos (by norm_num) kf) hr_pos
      have hden : (integratedSquaredError Px f f0 + r)⁻¹ ≤ 4 * ((4 : ℝ) ^ kf * r)⁻¹ := by
        have hkey : (4 : ℝ) ^ kf * r ≤ 4 * (integratedSquaredError Px f f0 + r) := by
          rcases Nat.eq_zero_or_pos kf with h0 | hpos
          · subst h0
            simp only [pow_zero, one_mul]
            nlinarith
          · obtain ⟨j, rfl⟩ : ∃ j, kf = j + 1 := ⟨kf - 1, by omega⟩
            have hmin : ¬ (integratedSquaredError Px f f0 ≤ (4 : ℝ) ^ j * r) := hkfmin j (by omega)
            have hgt : (4 : ℝ) ^ j * r < integratedSquaredError Px f f0 := not_le.mp hmin
            rw [pow_succ]
            nlinarith
        have hAne : integratedSquaredError Px f f0 + r ≠ 0 := hden_pos.ne'
        have hBne : (4 : ℝ) ^ kf * r ≠ 0 := hpow_pos.ne'
        field_simp
        linarith
      have hGkne : (Gk kf).Nonempty := ⟨f, (hGk_mem kf f).mpr ⟨hf, hkfC⟩⟩
      have hsupge : |Aexp σ f ω| ≤ (Gk kf).sup' hGkne (fun f => |Aexp σ f ω|) :=
        Finset.le_sup' (fun f => |Aexp σ f ω|) ((hGk_mem kf f).mpr ⟨hf, hkfC⟩)
      have hmain : |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|
          ≤ (4 / ((4 : ℝ) ^ kf * r)) * ((Gk kf).sup' hGkne (fun f => |Aexp σ f ω|)) := by
        have e1 : |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|
            = |Aexp σ f ω| / (integratedSquaredError Px f f0 + r) := by
          rw [abs_div, abs_of_pos hden_pos]
        rw [e1]
        have e2 : |Aexp σ f ω| / (integratedSquaredError Px f f0 + r)
            ≤ |Aexp σ f ω| * (4 / ((4 : ℝ) ^ kf * r)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        have e3 : |Aexp σ f ω| * (4 / ((4 : ℝ) ^ kf * r))
            ≤ (4 / ((4 : ℝ) ^ kf * r)) * ((Gk kf).sup' hGkne (fun f => |Aexp σ f ω|)) := by
          rw [mul_comm (|Aexp σ f ω|) (4 / ((4 : ℝ) ^ kf * r))]
          exact mul_le_mul_of_nonneg_left hsupge (hcoef_nonneg kf)
        linarith
      have hEqT : (if h : (Gk kf).Nonempty then (Gk kf).sup' h (fun f => |Aexp σ f ω|) else 0)
          = (Gk kf).sup' hGkne (fun f => |Aexp σ f ω|) := by
        rw [dif_pos hGkne]
      have hsingle : (4 / ((4 : ℝ) ^ kf * r)) * ((Gk kf).sup' hGkne (fun f => |Aexp σ f ω|))
          ≤ ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) *
              (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) := by
        rw [← hEqT]
        refine Finset.single_le_sum (f := fun k => ((4 : ℝ) / ((4 : ℝ) ^ k * r)) *
          (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0)) ?_ ?_
        · intro k _
          exact mul_nonneg (hcoef_nonneg k) (hT_nonneg k σ ω)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkfK)
      linarith
    have havg : ∀ ω : Ωp,
        ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            G.sup' hGne (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|)
        ≤ ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * Fk k ω := by
      intro ω
      have h1 : ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            G.sup' hGne (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|)
          ≤ ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, ∑ k ∈ Finset.range (K + 1),
              ((4 : ℝ) / ((4 : ℝ) ^ k * r)) *
                (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hpt σ ω)) (by positivity)
      refine le_trans h1 ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      simp only [hFk]
      rw [← Finset.mul_sum]
      exact le_of_eq (by ring)
    have hT_meas : ∀ (k : ℕ) (σ : Fin n → Fin m → Bool),
        Measurable (fun ω : Ωp =>
          if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) := by
      intro k σ
      by_cases h : (Gk k).Nonempty
      · simp only [dif_pos h]
        refine meas_sup' (Gk k) h (fun f ω => |Aexp σ f ω|) (fun f hf => ?_)
        have hfm : Measurable f := hGmeas f ((hGk_mem k f).mp hf).1
        have hm : Measurable (fun ω : Ωp => Aexp σ f ω) := by
          simp only [hAexp]
          fun_prop
        exact hm.abs
      · simp only [dif_neg h]
        exact measurable_const
    have hFk_meas : ∀ k : ℕ, Measurable (Fk k) := by
      intro k
      simp only [hFk]
      exact measurable_const.mul (Finset.measurable_sum _ (fun σ _ => hT_meas k σ))
    have hFk_abs : ∀ (k : ℕ) (ω : Ωp), |Fk k ω| ≤ 2 * b1 := by
      intro k ω
      have hTle : ∀ σ : Fin n → Fin m → Bool,
          (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0) ≤ 2 * b1 := by
        intro σ
        by_cases h : (Gk k).Nonempty
        · simp only [dif_pos h]
          refine Finset.sup'_le h (fun f => |Aexp σ f ω|) (fun f hf => ?_)
          exact hAexp_bound σ f ω (hG f ((hGk_mem k f).mp hf).1)
        · simp only [dif_neg h]
          linarith
      have hcardpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
        haveI : Nonempty (Fin n → Fin m → Bool) := ⟨fun _ _ => true⟩
        exact_mod_cast Fintype.card_pos
      have e1 : |Fk k ω| = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          |∑ σ : Fin n → Fin m → Bool,
            (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0)| := by
        simp only [hFk]
        rw [abs_mul, abs_of_nonneg (le_of_lt (inv_pos.mpr hcardpos))]
      have e2 : |∑ σ : Fin n → Fin m → Bool,
            (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0)|
          ≤ ∑ σ : Fin n → Fin m → Bool, (2 * b1) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun σ _ => ?_))
        rw [abs_of_nonneg (hT_nonneg k σ ω)]
        exact hTle σ
      have e3 : ∑ σ : Fin n → Fin m → Bool, (2 * b1)
          = (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * b1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc |Fk k ω|
          = ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            |∑ σ : Fin n → Fin m → Bool,
              (if h : (Gk k).Nonempty then (Gk k).sup' h (fun f => |Aexp σ f ω|) else 0)| := e1
        _ ≤ ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            (∑ σ : Fin n → Fin m → Bool, (2 * b1)) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 2 * b1 := by
            rw [e3, ← mul_assoc, inv_mul_cancel₀ hcardpos.ne', one_mul]
    have hFk_int : ∀ k : ℕ, Integrable (Fk k) μ := by
      intro k
      refine Integrable.of_bound (hFk_meas k).aestronglyMeasurable (2 * b1) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact hFk_abs k ω
    simp only [dif_pos hGne, hAfac]
    calc ∫ ω, (((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            G.sup' hGne (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|)) ∂μ
        ≤ ∫ ω, (∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * Fk k ω) ∂μ := by
          apply integral_mono_of_nonneg
          · filter_upwards with ω
            refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => ?_))
            obtain ⟨g0, hg0⟩ := hGne
            exact le_trans (abs_nonneg _)
              (Finset.le_sup' (fun f => |Aexp σ f ω / (integratedSquaredError Px f f0 + r)|) hg0)
          · have hmeas : Measurable (fun ω : Ωp => ∑ k ∈ Finset.range (K + 1),
                ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * Fk k ω) :=
              Finset.measurable_sum _ (fun k _ => measurable_const.mul (hFk_meas k))
            refine Integrable.of_bound hmeas.aestronglyMeasurable
              (∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (2 * b1)) ?_
            filter_upwards with ω
            rw [Real.norm_eq_abs]
            calc |∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * Fk k ω|
                ≤ ∑ k ∈ Finset.range (K + 1), |((4 : ℝ) / ((4 : ℝ) ^ k * r)) * Fk k ω| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * (2 * b1) := by
                  refine Finset.sum_le_sum (fun k _ => ?_)
                  rw [abs_mul, abs_of_nonneg (hcoef_nonneg k)]
                  exact mul_le_mul_of_nonneg_left (hFk_abs k ω) (hcoef_nonneg k)
          · filter_upwards with ω
            exact havg ω
      _ = ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) * ∫ ω, Fk k ω ∂μ := by
          rw [integral_finset_sum]
          · refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [integral_const_mul]
          · intro k _
            exact (hFk_int k).const_mul _
      _ ≤ ∑ k ∈ Finset.range (K + 1), ((4 : ℝ) / ((4 : ℝ) ^ k * r)) *
            (b1 * φ ((4 : ℝ) ^ k * r / b1 ^ 2)) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hFk_bound k) (hcoef_nonneg k))
      _ ≤ 8 * b1 * φ (r / b1 ^ 2) / r := hfinsum
  · simp only [dif_neg hGne, integral_zero]
    exact div_nonneg (by nlinarith [hb1pos, hφ0_nn]) (le_of_lt hr_pos)
  /- @proof-region region.target-node.session.66cd127c52ce68f7 end -/

end
end Statlib.Imported

