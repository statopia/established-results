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
theorem statopia_math_node_2773126744_31a7edbd : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
    (hf0_meas : Measurable f0)
    (hF_meas : IsMeasurableClass 𝓕)
    (b1 rstar : ℝ) (hb1 : 0 < b1) (hrstar : 0 < rstar)
    (φ : ℝ → ℝ)
    (hsub : IsSubRootFrom φ rstar)
    (hphi_le : φ rstar ≤ rstar)
    (X : Ωp → Fin n → Fin m → 𝒳)
    (σ : Ωp → Fin n → Fin m → Bool)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (hσ_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => σ ω p.1 p.2))
    (hσ_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => σ ω p.1 p.2) μ)
    (hσ_law : ∀ p : Fin n × Fin m, μ.real {ω | σ ω p.1 p.2 = true} = (1 / 2 : ℝ))
    (hfix : ∀ (rho : ℝ), rstar ≤ rho → ∀ G : Finset (𝒳 → ℝ),
      (∀ f ∈ G, f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ b1 ^ 2 * rho) →
      ∫ ω, (if hne : G.Nonempty then
              G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ ω i j) *
                    (f (X ω i j) - f0 (X ω i j))|)
            else 0) ∂μ ≤ b1 * φ rho),
    ∀ (r : ℝ), b1 ^ 2 * rstar ≤ r →
      ∀ G : Finset (𝒳 → ℝ), (∀ f ∈ G, f ∈ 𝓕) →
      ∫ ω, (if hne : G.Nonempty then
              G.sup' hne (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                (∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ ω i j) *
                    (f (X ω i j) - f0 (X ω i j))) /
                (integratedSquaredError Px f f0 + r)|)
            else 0) ∂μ ≤ 8 * b1 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.6f9b1d06d44235fa begin -/
  intro 𝒳 _ Ωp _ n m hn hm μ _ Px _ 𝓕 f0 hf0_meas hF_meas b1 rstar hb1 hrstar φ hsub hphi_le X σ
    hX_meas hX_ind hX_law hσ_meas hσ_ind hσ_law hfix
  intro r hr G hG
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := by positivity
  have hr_pos : 0 < r := by
    have h0 : 0 < b1 ^ 2 * rstar := mul_pos hb1sq_pos hrstar
    linarith
  have hCnn : ∀ f : 𝒳 → ℝ, 0 ≤ integratedSquaredError Px f f0 := fun f =>
    _root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
  let C : (𝒳 → ℝ) → ℝ := fun f => integratedSquaredError Px f f0
  let A : (𝒳 → ℝ) → Ωp → ℝ := fun f ω =>
    ((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ ω i j) * (f (X ω i j) - f0 (X ω i j))
  have hA_meas : ∀ f : 𝒳 → ℝ, f ∈ 𝓕 → Measurable (fun ω => A f ω) := by
    intro f hf
    have hf_meas : Measurable f := hF_meas f hf
    have hterm : ∀ (i : Fin n) (j : Fin m),
        Measurable (fun ω => repeatedMeasuresRademacherSign (σ ω i j) *
          (f (X ω i j) - f0 (X ω i j))) := by
      intro i j
      have hsign : Measurable (fun ω => repeatedMeasuresRademacherSign (σ ω i j)) := by
        have hif : Measurable (fun ω => if σ ω i j = true then (1 : ℝ) else -1) :=
          Measurable.ite (p := fun ω : Ωp => σ ω i j = true)
            (hσ_meas (i, j) (measurableSet_singleton true))
            (measurable_const : Measurable fun _ : Ωp => (1 : ℝ))
            (measurable_const : Measurable fun _ : Ωp => (-1 : ℝ))
        simpa only [repeatedMeasuresRademacherSign] using hif
      have hdiff : Measurable (fun ω => f (X ω i j) - f0 (X ω i j)) :=
        (hf_meas.comp (hX_meas (i, j))).sub (hf0_meas.comp (hX_meas (i, j)))
      exact hsign.mul hdiff
    exact Measurable.const_mul (Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ => hterm i j))) _
  let M : Ωp → ℝ := fun ω =>
    if h : G.Nonempty then G.sup' h (fun f => |A f ω / (C f + r)|) else 0
  let S : ℕ → Ωp → ℝ := fun k ω =>
    if h : (G.filter (fun f => C f ≤ 4 ^ k * r)).Nonempty then
      (G.filter (fun f => C f ≤ 4 ^ k * r)).sup' h (fun f => |A f ω|) else 0
  have hCnnC : ∀ f : 𝒳 → ℝ, 0 ≤ C f := fun f => hCnn f
  have hCpos : ∀ f : 𝒳 → ℝ, 0 < C f + r := by
    intro f
    linarith [hCnnC f]
  have hex : ∀ f : 𝒳 → ℝ, ∃ k : ℕ, C f ≤ 4 ^ k * r := by
    intro f
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C f / r) (by norm_num : (1 : ℝ) < 4)
    rw [div_lt_iff₀ hr_pos] at hk
    exact ⟨k, le_of_lt hk⟩
  let kf : (𝒳 → ℝ) → ℕ := fun f => Nat.find (hex f)
  have hkf_spec : ∀ f : 𝒳 → ℝ, C f ≤ 4 ^ (kf f) * r := fun f => Nat.find_spec (hex f)
  have hkf_min : ∀ (f : 𝒳 → ℝ) (j : ℕ), C f ≤ 4 ^ j * r → kf f ≤ j :=
    fun f j hj => Nat.find_min' (hex f) hj
  let K : ℕ := G.sup kf
  have hkf_le_K : ∀ f ∈ G, kf f ≤ K := by
    intro f hf
    exact Finset.le_sup (f := kf) hf
  have hden4 : ∀ f : 𝒳 → ℝ, 4 ^ (kf f) * r ≤ 4 * (C f + r) := by
    intro f
    rcases Nat.eq_zero_or_pos (kf f) with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      linarith [hCnnC f]
    · have hne : kf f ≠ 0 := Nat.pos_iff_ne_zero.1 hpos
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hj]
      have hnot : ¬ C f ≤ 4 ^ j * r := by
        intro hle
        have hle' := hkf_min f j hle
        rw [hj] at hle'
        omega
      have hgt : 4 ^ j * r < C f := not_le.1 hnot
      have h4 : 4 ^ (j + 1) * r = 4 * (4 ^ j * r) := by ring
      rw [h4]
      linarith
  have hone : ∀ f : 𝒳 → ℝ, 1 ≤ (4 / (4 ^ (kf f) * r)) * (C f + r) := by
    intro f
    have hpos : 0 < 4 ^ (kf f) * r := by positivity
    have hq : (1 : ℝ) ≤ 4 * (C f + r) / (4 ^ (kf f) * r) := by
      rw [le_div_iff₀ hpos]
      simpa using hden4 f
    calc (1 : ℝ) ≤ 4 * (C f + r) / (4 ^ (kf f) * r) := hq
      _ = (4 / (4 ^ (kf f) * r)) * (C f + r) := by ring
  have hS_meas : ∀ (s : Finset (𝒳 → ℝ)), (∀ f ∈ s, f ∈ 𝓕) →
      Measurable (fun ω => if h : s.Nonempty then s.sup' h (fun f => |A f ω|) else 0) := by
    intro s hs
    by_cases hne : s.Nonempty
    · have hfun : (fun ω => if h : s.Nonempty then s.sup' h (fun f => |A f ω|) else 0)
          = fun ω => s.sup' hne (fun f => |A f ω|) := by
        funext ω
        rw [dif_pos hne]
      rw [hfun]
      have hEq : (fun ω => s.sup' hne (fun f => |A f ω|))
          = s.sup' hne (fun f => fun x => |A f x|) := by
        funext ω
        exact (Finset.sup'_apply hne (fun f => fun x => |A f x|) ω).symm
      rw [hEq]
      exact Finset.measurable_sup' hne (fun f hf => (hA_meas f (hs f hf)).abs)
    · have hfun : (fun ω => if h : s.Nonempty then s.sup' h (fun f => |A f ω|) else 0)
          = fun _ => (0 : ℝ) := by
        funext ω
        rw [dif_neg hne]
      rw [hfun]
      exact measurable_const
  have hSnn : ∀ (k : ℕ) (ω : Ωp), 0 ≤ S k ω := by
    intro k ω
    by_cases hne : (G.filter (fun f => C f ≤ 4 ^ k * r)).Nonempty
    · have hne' := hne
      dsimp only [S]
      rw [dif_pos hne]
      obtain ⟨g, hg⟩ := hne'
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun f => |A f ω|) hg)
    · dsimp only [S]
      rw [dif_neg hne]
  have hMnn : ∀ ω : Ωp, 0 ≤ M ω := by
    intro ω
    by_cases hGne : G.Nonempty
    · have hGne' := hGne
      dsimp only [M]
      rw [dif_pos hGne]
      obtain ⟨g, hg⟩ := hGne'
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun f => |A f ω / (C f + r)|) hg)
    · dsimp only [M]
      rw [dif_neg hGne]
  have hpt_f : ∀ f ∈ G, ∀ ω : Ωp,
      |A f ω / (C f + r)| ≤ (4 / (4 ^ (kf f) * r)) * S (kf f) ω := by
    intro f hfG ω
    have hmemf : f ∈ G.filter (fun g => C g ≤ 4 ^ (kf f) * r) :=
      Finset.mem_filter.2 ⟨hfG, hkf_spec f⟩
    have hne : (G.filter (fun g => C g ≤ 4 ^ (kf f) * r)).Nonempty := ⟨f, hmemf⟩
    have hSval : S (kf f) ω =
        (G.filter (fun g => C g ≤ 4 ^ (kf f) * r)).sup' hne (fun g => |A g ω|) := by
      dsimp only [S]
      rw [dif_pos hne]
    have hSle : |A f ω| ≤ S (kf f) ω := by
      rw [hSval]
      exact Finset.le_sup' (fun g => |A g ω|) hmemf
    have hpos : 0 < C f + r := hCpos f
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |A f ω| ≤ S (kf f) ω := hSle
      _ = S (kf f) ω * 1 := by ring
      _ ≤ S (kf f) ω * ((4 / (4 ^ (kf f) * r)) * (C f + r)) :=
          mul_le_mul_of_nonneg_left (hone f) (hSnn (kf f) ω)
      _ = (4 / (4 ^ (kf f) * r)) * S (kf f) ω * (C f + r) := by ring
  have hpt : ∀ ω : Ωp, M ω ≤ ∑ k ∈ Finset.range (K + 1), (4 / (4 ^ k * r)) * S k ω := by
    intro ω
    by_cases hGne : G.Nonempty
    · dsimp only [M]
      rw [dif_pos hGne, Finset.sup'_le_iff]
      intro f hfG
      have hmem : kf f ∈ Finset.range (K + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hkf_le_K f hfG))
      have hnn : ∀ k ∈ Finset.range (K + 1), 0 ≤ (4 / (4 ^ k * r)) * S k ω :=
        fun k _ => mul_nonneg (by positivity) (hSnn k ω)
      exact le_trans (hpt_f f hfG ω) (Finset.single_le_sum hnn hmem)
    · dsimp only [M]
      rw [dif_neg hGne]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (hSnn k ω))
  have hSbound : ∀ (k : ℕ) (ω : Ωp), S k ω ≤ (4 ^ k * r + r) * M ω := by
    intro k ω
    by_cases hne : (G.filter (fun f => C f ≤ 4 ^ k * r)).Nonempty
    · have hGne : G.Nonempty := by
        obtain ⟨g, hg⟩ := hne
        exact ⟨g, (Finset.mem_filter.1 hg).1⟩
      dsimp only [S]
      rw [dif_pos hne, Finset.sup'_le_iff]
      intro f hf
      obtain ⟨hfG, hCf⟩ := Finset.mem_filter.1 hf
      have hMle : |A f ω / (C f + r)| ≤ M ω := by
        dsimp only [M]
        rw [dif_pos hGne]
        exact Finset.le_sup' (fun g => |A g ω / (C g + r)|) hfG
      have hone' : |A f ω| = (C f + r) * |A f ω / (C f + r)| := by
        rw [mul_comm, abs_div, abs_of_pos (hCpos f), div_mul_cancel₀ _ (hCpos f).ne']
      rw [hone']
      calc (C f + r) * |A f ω / (C f + r)| ≤ (C f + r) * M ω :=
            mul_le_mul_of_nonneg_left hMle (le_of_lt (hCpos f))
        _ ≤ (4 ^ k * r + r) * M ω := by
            refine mul_le_mul_of_nonneg_right ?_ (hMnn ω)
            linarith
    · dsimp only [S]
      rw [dif_neg hne]
      exact mul_nonneg (by positivity) (hMnn ω)
  have hρ0_ge : rstar ≤ r / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq_pos]
    linarith
  have hρ0_pos : 0 < r / b1 ^ 2 := lt_of_lt_of_le hrstar hρ0_ge
  have hρk_ge : ∀ k : ℕ, rstar ≤ 4 ^ k * r / b1 ^ 2 := by
    intro k
    have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ r / b1 ^ 2 := le_trans hrstar.le hρ0_ge
    have h4 : 4 ^ k * r / b1 ^ 2 = 4 ^ k * (r / b1 ^ 2) := by rw [mul_div_assoc]
    rw [h4]
    exact le_trans hρ0_ge (le_mul_of_one_le_left h3 h2)
  have hφ0_nonneg : 0 ≤ φ (r / b1 ^ 2) := by
    have h := hsub.1 (r / b1 ^ 2) hρ0_ge
    have hs : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.2 hρ0_pos
    have h2 := mul_nonneg h hs.le
    rwa [div_mul_cancel₀ _ hs.ne'] at h2
  have hshell : ∀ k : ℕ, ∫ ω, S k ω ∂μ ≤ b1 * φ (4 ^ k * r / b1 ^ 2) := by
    intro k
    have hclass : ∀ f ∈ G.filter (fun f => C f ≤ 4 ^ k * r),
        f ∈ 𝓕 ∧ C f ≤ b1 ^ 2 * (4 ^ k * r / b1 ^ 2) := by
      intro f hf
      obtain ⟨hfG, hCf⟩ := Finset.mem_filter.1 hf
      refine ⟨hG f hfG, ?_⟩
      have hEq : b1 ^ 2 * (4 ^ k * r / b1 ^ 2) = 4 ^ k * r := by
        rw [mul_comm, div_mul_cancel₀ _ hb1sq_pos.ne']
      rw [hEq]
      exact hCf
    have hres := hfix (4 ^ k * r / b1 ^ 2) (hρk_ge k) (G.filter (fun f => C f ≤ 4 ^ k * r)) hclass
    simpa only [S, C, A] using hres
  have hφ_step : ∀ k : ℕ, φ (4 ^ k * r / b1 ^ 2) ≤ 2 ^ k * φ (r / b1 ^ 2) := by
    intro k
    have h4 : 4 ^ k * r / b1 ^ 2 = 4 ^ k * (r / b1 ^ 2) := by rw [mul_div_assoc]
    have hsq : Real.sqrt (4 ^ k * r / b1 ^ 2) = 2 ^ k * Real.sqrt (r / b1 ^ 2) := by
      rw [h4]
      have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]
      rw [h4k, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hle : r / b1 ^ 2 ≤ 4 ^ k * r / b1 ^ 2 := by
      rw [h4]
      exact le_mul_of_one_le_left hρ0_pos.le (one_le_pow₀ (by norm_num))
    have hmono := hsub.2 (r / b1 ^ 2) (4 ^ k * r / b1 ^ 2) hρ0_ge hle
    rw [hsq] at hmono
    have hs : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.2 hρ0_pos
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hpos2 : 0 < 2 ^ k * Real.sqrt (r / b1 ^ 2) := mul_pos h2k hs
    have hstep := mul_le_mul_of_nonneg_right hmono hpos2.le
    rw [div_mul_cancel₀ _ hpos2.ne'] at hstep
    calc φ (4 ^ k * r / b1 ^ 2)
        ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) * (2 ^ k * Real.sqrt (r / b1 ^ 2)) := hstep
      _ = 2 ^ k * φ (r / b1 ^ 2) := by field_simp
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have hsplit : ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ (k + 1) =
          ((1 : ℝ) / 2) * ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [pow_succ]
        ring
      rw [hsplit]
      simp only [pow_zero]
      nlinarith [ih]
  have hsum_bound :
      ∑ k ∈ Finset.range (K + 1), (4 / (4 ^ k * r)) * (b1 * φ (4 ^ k * r / b1 ^ 2))
        ≤ 8 * b1 * φ (r / b1 ^ 2) / r := by
    calc ∑ k ∈ Finset.range (K + 1), (4 / (4 ^ k * r)) * (b1 * φ (4 ^ k * r / b1 ^ 2))
        ≤ ∑ k ∈ Finset.range (K + 1),
            (4 / (4 ^ k * r)) * (b1 * (2 ^ k * φ (r / b1 ^ 2))) := by
          refine Finset.sum_le_sum ?_
          intro k _
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (hφ_step k) hb1.le
      _ = (4 * b1 * φ (r / b1 ^ 2) / r) * ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / 2) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          field_simp
          have h2 : (4 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k = 2 ^ k := by
            rw [← mul_pow]
            norm_num
          rw [← h2]
          ring
      _ ≤ (4 * b1 * φ (r / b1 ^ 2) / r) * 2 := by
          refine mul_le_mul_of_nonneg_left (hgeom (K + 1)) (by positivity)
      _ = 8 * b1 * φ (r / b1 ^ 2) / r := by ring
  have hmain : ∫ ω, M ω ∂μ ≤ 8 * b1 * φ (r / b1 ^ 2) / r := by
    by_cases hMint : Integrable M μ
    · have hSint : ∀ k : ℕ, Integrable (S k) μ := by
        intro k
        have hmem : ∀ f ∈ G.filter (fun f => C f ≤ 4 ^ k * r), f ∈ 𝓕 :=
          fun f hf => hG f (Finset.mem_filter.1 hf).1
        have hmeas : Measurable (S k) := hS_meas (G.filter (fun f => C f ≤ 4 ^ k * r)) hmem
        refine (hMint.const_mul (4 ^ k * r + r)).mono' hmeas.aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hSnn k ω)]
        exact hSbound k ω
      have hIntSum : Integrable (fun ω => ∑ k ∈ Finset.range (K + 1),
          (4 / (4 ^ k * r)) * S k ω) μ :=
        integrable_finset_sum (s := Finset.range (K + 1))
          (fun k _ => (hSint k).const_mul _)
      calc ∫ ω, M ω ∂μ
          ≤ ∫ ω, ∑ k ∈ Finset.range (K + 1), (4 / (4 ^ k * r)) * S k ω ∂μ :=
            integral_mono hMint hIntSum hpt
        _ = ∑ k ∈ Finset.range (K + 1), (4 / (4 ^ k * r)) * ∫ ω, S k ω ∂μ := by
            rw [integral_finset_sum (s := Finset.range (K + 1))
              (f := fun k ω => (4 / (4 ^ k * r)) * S k ω)
              (fun k _ => (hSint k).const_mul _)]
            exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1),
              (4 / (4 ^ k * r)) * (b1 * φ (4 ^ k * r / b1 ^ 2)) := by
            refine Finset.sum_le_sum ?_
            intro k _
            exact mul_le_mul_of_nonneg_left (hshell k) (by positivity)
        _ ≤ 8 * b1 * φ (r / b1 ^ 2) / r := hsum_bound
    · rw [integral_undef hMint]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb1.le) hφ0_nonneg) hr_pos.le
  exact hmain
  /- @proof-region region.target-node.session.6f9b1d06d44235fa end -/

end
end Statlib.Imported

