import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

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
theorem statopia_math_node_1132324037_3204cfb6 : ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    {ι : Type*} (I : Finset ι) (a : ι → ℝ) (G : ι → Ωp → ℝ)
    (b1 r rstar : ℝ) (φ : ℝ → ℝ)
    (hb1 : 0 < b1) (hrstar : 0 < rstar) (hr : b1 ^ 2 * rstar ≤ r)
    (hφ : IsSubRootFrom φ rstar)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 4 * b1 ^ 2)
    (hG : ∀ i ∈ I, Measurable (fun ω => G i ω))
    (hdev : ∀ i ∈ I, ∀ ω, |a i - G i ω| ≤ 8 * b1 ^ 2)
    (hshell : ∀ k : ℕ,
      (∫ ω, finsetSupZero (I.filter (fun i => a i ≤ (4 : ℝ) ^ k * r))
          (fun i => |a i - G i ω|) ∂μ)
        ≤ 16 * b1 ^ 2 * φ ((4 : ℝ) ^ k * r / b1 ^ 2)),
    (let M : ℕ → Ωp → ℝ := fun k ω =>
        finsetSupZero (I.filter (fun i => a i ≤ (4 : ℝ) ^ k * r)) (fun i => |a i - G i ω|);
      let L : Ωp → ℝ := fun ω => finsetSupZero I (fun i => |(a i - G i ω) / (a i + r)|);
      r > 0 ∧ 0 ≤ φ (r / b1 ^ 2) ∧
      (∀ k : ℕ, Measurable (M k)) ∧
      (∀ k : ℕ, ∀ ω, 0 ≤ M k ω) ∧
      (∀ k : ℕ, ∀ ω, M k ω ≤ 8 * b1 ^ 2) ∧
      (∀ k : ℕ, Integrable (M k) μ) ∧
      Measurable L ∧
      (∀ k : ℕ, φ ((4 : ℝ) ^ k * r / b1 ^ 2) ≤ (2 : ℝ) ^ k * φ (r / b1 ^ 2)) ∧
      (∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) ≤ 4) ∧
      (∫ ω, L ω ∂μ) ≤ 80 * b1 ^ 2 * φ (r / b1 ^ 2) / r ∧
      ∃ K : ℕ, (4 : ℝ) ^ K * r ≥ 4 * b1 ^ 2 ∧
        (∀ i ∈ I, a i ≤ (4 : ℝ) ^ K * r) ∧
        (let Y : Ωp → ℝ := fun ω =>
            M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r);
          (∀ ω, L ω ≤ Y ω) ∧ (∀ ω, 0 ≤ Y ω) ∧ Integrable Y μ)) := by
  /- @proof-region region.target-node.session.ed88a186f31431ca begin -/
  intro Ωp _ μ _ ι I a G b1 r rstar φ hb1 hrstar hr hφ ha hG hdev hshell
  let M : ℕ → Ωp → ℝ := fun k ω =>
    finsetSupZero (I.filter (fun i => a i ≤ (4 : ℝ) ^ k * r)) (fun i => |a i - G i ω|)
  let L : Ωp → ℝ := fun ω => finsetSupZero I (fun i => |(a i - G i ω) / (a i + r)|)
  have hb1sq : (0 : ℝ) < b1 ^ 2 := by positivity
  have hrpos : 0 < r := by nlinarith [mul_pos hb1sq hrstar]
  have hrge : rstar ≤ r / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    nlinarith [hr]
  have hφr : 0 ≤ φ (r / b1 ^ 2) := by
    have h1 := hφ.1 (r / b1 ^ 2) hrge
    have hsq : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.2 (div_pos hrpos hb1sq)
    rw [show φ (r / b1 ^ 2)
        = φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) * Real.sqrt (r / b1 ^ 2) from
      (div_mul_cancel₀ _ hsq.ne').symm]
    exact mul_nonneg h1 hsq.le
  have hle_sup : ∀ (J : Finset ι) (F : ι → ℝ) (i : ι), i ∈ J → F i ≤ finsetSupZero J F := by
    intro J F i hi
    rw [finsetSupZero, dif_pos ⟨i, hi⟩]
    exact Finset.le_sup' F hi
  have hsup_nonneg : ∀ (J : Finset ι) (F : ι → ℝ), (∀ i ∈ J, 0 ≤ F i) → 0 ≤ finsetSupZero J F := by
    intro J F hF
    by_cases h : J.Nonempty
    · obtain ⟨i, hi⟩ := h
      exact le_trans (hF i hi) (hle_sup J F i hi)
    · rw [finsetSupZero, dif_neg h]
  have hsup_le : ∀ (J : Finset ι) (F : ι → ℝ) (C : ℝ), (∀ i ∈ J, F i ≤ C) → 0 ≤ C →
      finsetSupZero J F ≤ C := by
    intro J F C hF hC
    by_cases h : J.Nonempty
    · rw [finsetSupZero, dif_pos h]
      exact (Finset.sup'_le_iff h (fun i => F i)).2 hF
    · rw [finsetSupZero, dif_neg h]
      exact hC
  have hmeas_sup : ∀ (F : ι → Ωp → ℝ) (J : Finset ι), (∀ i ∈ J, ∀ ω, 0 ≤ F i ω) →
      (∀ i ∈ J, Measurable (fun ω => F i ω)) →
      Measurable (fun ω => finsetSupZero J (fun i => F i ω)) := by
    classical
    intro F J
    induction J using Finset.induction_on with
    | empty =>
      intro _ _
      simpa [finsetSupZero] using (measurable_const : Measurable fun _ : Ωp => (0 : ℝ))
    | insert x s hx ih =>
      intro hnn hmeas
      have hmax : ∀ ω, finsetSupZero (insert x s) (fun i => F i ω)
          = max (F x ω) (finsetSupZero s (fun i => F i ω)) := by
        intro ω
        by_cases hs : s.Nonempty
        · have hins : (insert x s).Nonempty := ⟨x, Finset.mem_insert_self x s⟩
          rw [finsetSupZero, dif_pos hins, finsetSupZero, dif_pos hs]
          refine le_antisymm ?_ ?_
          · exact (Finset.sup'_le_iff hins (fun i => F i ω)).2 (fun b hb => by
              rcases Finset.mem_insert.1 hb with rfl | hbs
              · exact le_max_left _ _
              · exact le_trans (Finset.le_sup' (fun i => F i ω) hbs) (le_max_right _ _))
          · refine max_le ?_ ?_
            · exact Finset.le_sup' (fun i => F i ω) (Finset.mem_insert_self x s)
            · exact (Finset.sup'_le_iff hs (fun i => F i ω)).2
                (fun b hb => Finset.le_sup' (fun i => F i ω) (Finset.mem_insert_of_mem hb))
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
          subst hs0
          have h1 : finsetSupZero (insert x ∅) (fun i => F i ω) = F x ω := by
            rw [finsetSupZero, dif_pos ⟨x, Finset.mem_insert_self x ∅⟩]
            refine le_antisymm ?_ (Finset.le_sup' (fun i => F i ω) (Finset.mem_insert_self x ∅))
            exact (Finset.sup'_le_iff ⟨x, Finset.mem_insert_self x ∅⟩ (fun i => F i ω)).2
              (fun b hb => by
                rcases Finset.mem_insert.1 hb with rfl | hb'
                · exact le_rfl
                · simp at hb')
          have h2 : finsetSupZero (∅ : Finset ι) (fun i => F i ω) = 0 := by
            rw [finsetSupZero, dif_neg Finset.not_nonempty_empty]
          rw [h1, h2, max_eq_left (hnn x (Finset.mem_insert_self x ∅) ω)]
      rw [show (fun ω => finsetSupZero (insert x s) (fun i => F i ω))
            = fun ω => max (F x ω) (finsetSupZero s (fun i => F i ω)) from funext hmax]
      exact (hmeas x (Finset.mem_insert_self x s)).max
        (ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
          (fun i hi => hmeas i (Finset.mem_insert_of_mem hi)))
  have hMmeas : ∀ k : ℕ, Measurable (M k) := by
    intro k
    exact hmeas_sup (fun i ω => |a i - G i ω|)
      (I.filter (fun i => a i ≤ (4 : ℝ) ^ k * r))
      (fun i _ ω => abs_nonneg _)
      (fun i hi => (measurable_const.sub (hG i (Finset.mem_filter.1 hi).1)).abs)
  have hMnonneg : ∀ (k : ℕ) (ω : Ωp), 0 ≤ M k ω := by
    intro k ω
    exact hsup_nonneg _ _ (fun i _ => abs_nonneg _)
  have hMle : ∀ (k : ℕ) (ω : Ωp), M k ω ≤ 8 * b1 ^ 2 := by
    intro k ω
    refine hsup_le _ _ _ (fun i hi => hdev i (Finset.mem_filter.1 hi).1 ω) ?_
    positivity
  have hMint : ∀ k : ℕ, Integrable (M k) μ := by
    intro k
    refine Integrable.of_bound (hMmeas k).aestronglyMeasurable (8 * b1 ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hMnonneg k ω)]
    exact hMle k ω
  have hLmeas : Measurable L := by
    refine hmeas_sup (fun i ω => |(a i - G i ω) / (a i + r)|) I
      (fun i _ ω => abs_nonneg _) ?_
    intro i hi
    exact ((measurable_const.sub (hG i hi)).div
      (measurable_const.add measurable_const)).abs
  have hdouble : ∀ k : ℕ, φ ((4 : ℝ) ^ k * r / b1 ^ 2) ≤ (2 : ℝ) ^ k * φ (r / b1 ^ 2) := by
    intro k
    set s : ℝ := r / b1 ^ 2 with hs
    have hs0 : 0 < s := by rw [hs]; exact div_pos hrpos hb1sq
    have hkey : (4 : ℝ) ^ k * r / b1 ^ 2 = ((2 : ℝ) ^ k) ^ 2 * s := by
      rw [hs, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
        rw [pow_two, ← mul_pow]; norm_num]
      ring
    have hmul : s ≤ (4 : ℝ) ^ k * r / b1 ^ 2 := by
      rw [hkey]
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hsq2 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsq2 hs0.le]
    have hmono := hφ.2 s ((4 : ℝ) ^ k * r / b1 ^ 2) (by rw [hs]; exact hrge) hmul
    have hsqs : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    have hsqk : 0 < Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) := by
      apply Real.sqrt_pos.2
      rw [hkey]
      exact mul_pos (by positivity) hs0
    have hsqrt4 : Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) = (2 : ℝ) ^ k * Real.sqrt s := by
      rw [hkey, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [show φ ((4 : ℝ) ^ k * r / b1 ^ 2)
        = φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2)
          * Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) from (div_mul_cancel₀ _ hsqk.ne').symm]
    calc φ ((4 : ℝ) ^ k * r / b1 ^ 2) / Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2)
          * Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2)
        ≤ φ s / Real.sqrt s * Real.sqrt ((4 : ℝ) ^ k * r / b1 ^ 2) :=
          mul_le_mul_of_nonneg_right hmono hsqk.le
      _ = φ s / Real.sqrt s * ((2 : ℝ) ^ k * Real.sqrt s) := by rw [hsqrt4]
      _ = (2 : ℝ) ^ k * φ s := by
          rw [mul_comm (φ s / Real.sqrt s) ((2 : ℝ) ^ k * Real.sqrt s), mul_assoc,
            mul_comm (Real.sqrt s) (φ s / Real.sqrt s), div_mul_cancel₀ _ hsqs.ne']
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (4 : ℝ) ^ K * r ≥ 4 * b1 ^ 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * b1 ^ 2 / r) (by norm_num : (1 : ℝ) < 4)
    exact ⟨n, le_of_lt ((div_lt_iff₀ hrpos).1 hn)⟩
  let Y : Ωp → ℝ := fun ω =>
    M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r)
  have hai : ∀ i ∈ I, a i ≤ (4 : ℝ) ^ K * r := by
    intro i hi
    linarith [(ha i hi).2, hK]
  have hterm_nonneg : ∀ (k : ℕ) (ω : Ωp), 0 ≤ M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) := by
    intro k ω
    exact div_nonneg (hMnonneg k ω) (by positivity)
  have hYnonneg : ∀ ω, 0 ≤ Y ω := by
    intro ω
    exact add_nonneg (div_nonneg (hMnonneg 0 ω) hrpos.le)
      (Finset.sum_nonneg (fun k _ => hterm_nonneg k ω))
  have hYint : Integrable Y μ := by
    refine Integrable.add ((hMint 0).div_const r) ?_
    exact integrable_finset_sum _ (fun k _ => (hMint k).div_const _)
  have hYdom : ∀ ω, L ω ≤ Y ω := by
    intro ω
    refine hsup_le I (fun i => |(a i - G i ω) / (a i + r)|) (Y ω) ?_ (hYnonneg ω)
    intro i hiI
    have hne : ∃ k : ℕ, a i ≤ (4 : ℝ) ^ k * r := ⟨K, hai i hiI⟩
    set j : ℕ := Nat.find hne with hjdef
    have hj : a i ≤ (4 : ℝ) ^ j * r := Nat.find_spec hne
    have hjmin : ∀ m < j, ¬ (a i ≤ (4 : ℝ) ^ m * r) := fun m hm => Nat.find_min hne hm
    have hjK : j ≤ K := by
      by_contra hcon
      exact hjmin K (by omega) (hai i hiI)
    have hden : 0 ≤ a i + r := by linarith [(ha i hiI).1]
    have habs : |(a i - G i ω) / (a i + r)| = |a i - G i ω| / (a i + r) := by
      rw [abs_div, abs_of_nonneg hden]
    have hYeq : Y ω = M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) := rfl
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hair : a i ≤ r := by
        rw [hj0] at hj
        simpa using hj
      have hiS : i ∈ I.filter (fun i => a i ≤ (4 : ℝ) ^ 0 * r) := by
        rw [Finset.mem_filter]
        exact ⟨hiI, by simpa using hair⟩
      have hMG : |a i - G i ω| ≤ M 0 ω :=
        hle_sup (I.filter (fun i => a i ≤ (4 : ℝ) ^ 0 * r)) (fun i => |a i - G i ω|) i hiS
      show |(a i - G i ω) / (a i + r)| ≤ Y ω
      rw [habs]
      calc |a i - G i ω| / (a i + r)
          ≤ |a i - G i ω| / r :=
            div_le_div_of_nonneg_left (abs_nonneg _) hrpos (by linarith [(ha i hiI).1])
        _ ≤ M 0 ω / r := div_le_div_of_nonneg_right hMG hrpos.le
        _ ≤ Y ω := by
            rw [hYeq]
            linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.Icc 1 K) => hterm_nonneg k ω)]
    · have hj1 : 1 ≤ j := hjpos
      have hnot : ¬ (a i ≤ (4 : ℝ) ^ (j - 1) * r) := hjmin (j - 1) (by omega)
      have hgt : (4 : ℝ) ^ (j - 1) * r < a i := lt_of_not_ge hnot
      have hden2 : 0 < ((4 : ℝ) ^ (j - 1) + 1) * r := mul_pos (by positivity) hrpos
      have hle_den : ((4 : ℝ) ^ (j - 1) + 1) * r ≤ a i + r := by nlinarith
      have hiSj : i ∈ I.filter (fun i => a i ≤ (4 : ℝ) ^ j * r) := by
        rw [Finset.mem_filter]
        exact ⟨hiI, hj⟩
      have hMG : |a i - G i ω| ≤ M j ω :=
        hle_sup (I.filter (fun i => a i ≤ (4 : ℝ) ^ j * r)) (fun i => |a i - G i ω|) i hiSj
      have hmem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hj1, hjK⟩
      calc |(a i - G i ω) / (a i + r)|
          = |a i - G i ω| / (a i + r) := habs
        _ ≤ |a i - G i ω| / (((4 : ℝ) ^ (j - 1) + 1) * r) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden2 hle_den
        _ ≤ M j ω / (((4 : ℝ) ^ (j - 1) + 1) * r) :=
            div_le_div_of_nonneg_right hMG hden2.le
        _ ≤ Y ω := by
            rw [hYeq]
            linarith [Finset.single_le_sum
              (f := fun k => M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r))
              (fun k (_ : k ∈ Finset.Icc 1 K) => hterm_nonneg k ω) hmem,
              div_nonneg (hMnonneg 0 ω) hrpos.le]
  have hseries : ∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) ≤ 4 := by
    intro K
    have hstep : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1))
        ≤ 4 - 4 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero =>
        have hzero : (∑ k ∈ Finset.Icc 1 0, (2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          rw [Finset.mem_Icc] at hk
          exfalso
          omega
        rw [hzero]
        norm_num
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (m + 1) ∉ Finset.Icc 1 m := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel]
        have hterm : (2 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ m + 1) ≤ 4 * (1 / 2 : ℝ) ^ (m + 1) := by
          set u : ℝ := (2 : ℝ) ^ m with hu
          have hu0 : 0 < u := by rw [hu]; positivity
          have hA : (2 : ℝ) ^ (m + 1) = 2 * u := by rw [hu, pow_succ, mul_comm]
          have hB : (4 : ℝ) ^ m = u ^ 2 := by
            rw [hu, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]
          have hC : 4 * (1 / 2 : ℝ) ^ (m + 1) = 2 / u := by
            have hinv : (1 / 2 : ℝ) ^ m = 1 / u := by
              rw [hu, div_pow, one_pow]
            rw [pow_succ, hinv]
            ring_nf
          rw [hA, hB, hC]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < u ^ 2 + 1)]
          have h2 : 2 * (u ^ 2 + 1) / u = 2 / u * (u ^ 2 + 1) := by ring_nf
          rw [← h2, le_div_iff₀ hu0]
          nlinarith
        have hp : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ m * (1 / 2) := pow_succ _ _
        nlinarith [ih, hterm, hp]
    have hfin := hstep K
    have hnn : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ K := by positivity
    linarith
  show r > 0 ∧ 0 ≤ φ (r / b1 ^ 2) ∧
    (∀ k : ℕ, Measurable (M k)) ∧
    (∀ k : ℕ, ∀ ω, 0 ≤ M k ω) ∧
    (∀ k : ℕ, ∀ ω, M k ω ≤ 8 * b1 ^ 2) ∧
    (∀ k : ℕ, Integrable (M k) μ) ∧
    Measurable L ∧
    (∀ k : ℕ, φ ((4 : ℝ) ^ k * r / b1 ^ 2) ≤ (2 : ℝ) ^ k * φ (r / b1 ^ 2)) ∧
    (∀ K : ℕ, (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) ≤ 4) ∧
    (∫ ω, L ω ∂μ) ≤ 80 * b1 ^ 2 * φ (r / b1 ^ 2) / r ∧
    ∃ K : ℕ, (4 : ℝ) ^ K * r ≥ 4 * b1 ^ 2 ∧
      (∀ i ∈ I, a i ≤ (4 : ℝ) ^ K * r) ∧
      (let Y : Ωp → ℝ := fun ω =>
          M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r);
        (∀ ω, L ω ≤ Y ω) ∧ (∀ ω, 0 ≤ Y ω) ∧ Integrable Y μ)
  refine ⟨hrpos, hφr, hMmeas, hMnonneg, hMle, hMint, hLmeas, ?_, ?_, ?_, ?_⟩
  · exact hdouble
  · exact hseries
  · have hLnonneg : ∀ ω, 0 ≤ L ω := fun ω =>
      hsup_nonneg I (fun i => |(a i - G i ω) / (a i + r)|) (fun i _ => abs_nonneg _)
    have hLint : Integrable L μ := by
      refine Integrable.of_bound hLmeas.aestronglyMeasurable (8 * b1 ^ 2 / r) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hLnonneg ω)]
      refine hsup_le I (fun i => |(a i - G i ω) / (a i + r)|) (8 * b1 ^ 2 / r) ?_
        (div_nonneg (by positivity) hrpos.le)
      intro i hiI
      show |(a i - G i ω) / (a i + r)| ≤ 8 * b1 ^ 2 / r
      have hden : 0 ≤ a i + r := by linarith [(ha i hiI).1]
      rw [abs_div, abs_of_nonneg hden]
      calc |a i - G i ω| / (a i + r)
          ≤ 8 * b1 ^ 2 / (a i + r) := div_le_div_of_nonneg_right (hdev i hiI ω) hden
        _ ≤ 8 * b1 ^ 2 / r :=
            div_le_div_of_nonneg_left (by positivity) hrpos (by linarith [(ha i hiI).1])
    have hmono_int : (∫ ω, L ω ∂μ) ≤ ∫ ω, Y ω ∂μ := integral_mono hLint hYint hYdom
    have hYint_eq : (∫ ω, Y ω ∂μ)
        = (∫ ω, M 0 ω ∂μ) / r
          + ∑ k ∈ Finset.Icc 1 K, (∫ ω, M k ω ∂μ) / (((4 : ℝ) ^ (k - 1) + 1) * r) := by
      have h1 : (∫ ω, Y ω ∂μ)
          = ∫ ω, M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) ∂μ := rfl
      have h2 : (∫ ω, M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) ∂μ)
          = (∫ ω, M 0 ω / r ∂μ)
            + ∫ ω, ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) ∂μ :=
        integral_add ((hMint 0).div_const r)
          (integrable_finset_sum _ (fun k _ => (hMint k).div_const _))
      have h3 : (∫ ω, M 0 ω / r ∂μ) = (∫ ω, M 0 ω ∂μ) / r :=
        integral_div r (fun ω => M 0 ω)
      have h4 : (∫ ω, ∑ k ∈ Finset.Icc 1 K, M k ω / (((4 : ℝ) ^ (k - 1) + 1) * r) ∂μ)
          = ∑ k ∈ Finset.Icc 1 K, (∫ ω, M k ω ∂μ) / (((4 : ℝ) ^ (k - 1) + 1) * r) := by
        rw [integral_finset_sum _ (fun k _ => (hMint k).div_const _)]
        exact Finset.sum_congr rfl (fun k _ => integral_div _ _)
      rw [h1, h2, h3, h4]
    have h0 : (∫ ω, M 0 ω ∂μ) / r ≤ 16 * b1 ^ 2 * φ (r / b1 ^ 2) / r := by
      have hs := hshell 0
      rw [show (4 : ℝ) ^ 0 * r / b1 ^ 2 = r / b1 ^ 2 by rw [pow_zero, one_mul]] at hs
      exact div_le_div_of_nonneg_right hs hrpos.le
    have hc : 0 ≤ 16 * b1 ^ 2 * φ (r / b1 ^ 2) / r :=
      div_nonneg (mul_nonneg (by positivity) hφr) hrpos.le
    have hsum : (∑ k ∈ Finset.Icc 1 K, (∫ ω, M k ω ∂μ) / (((4 : ℝ) ^ (k - 1) + 1) * r))
        ≤ 4 * (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r) := by
      have hstep : ∀ k ∈ Finset.Icc 1 K,
          (∫ ω, M k ω ∂μ) / (((4 : ℝ) ^ (k - 1) + 1) * r)
            ≤ (16 * b1 ^ 2 * ((2 : ℝ) ^ k * φ (r / b1 ^ 2)))
              / (((4 : ℝ) ^ (k - 1) + 1) * r) := by
        intro k hk
        have hden : 0 < ((4 : ℝ) ^ (k - 1) + 1) * r := mul_pos (by positivity) hrpos
        refine le_trans (div_le_div_of_nonneg_right (hshell k) hden.le) ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdouble k) (by positivity)) hden.le
      calc (∑ k ∈ Finset.Icc 1 K, (∫ ω, M k ω ∂μ) / (((4 : ℝ) ^ (k - 1) + 1) * r))
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (16 * b1 ^ 2 * ((2 : ℝ) ^ k * φ (r / b1 ^ 2)))
                / (((4 : ℝ) ^ (k - 1) + 1) * r) :=
            Finset.sum_le_sum hstep
        _ = ∑ k ∈ Finset.Icc 1 K,
              (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r) * ((2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [div_mul_div_comm]
            ring_nf
        _ = (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r)
              * ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k / ((4 : ℝ) ^ (k - 1) + 1)) := by
            rw [Finset.mul_sum]
        _ ≤ (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r) * 4 :=
            mul_le_mul_of_nonneg_left (hseries K) hc
        _ = 4 * (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r) := by ring
    have hgoal : (∫ ω, Y ω ∂μ) ≤ 80 * b1 ^ 2 * φ (r / b1 ^ 2) / r := by
      rw [hYint_eq]
      have h5 : 80 * b1 ^ 2 * φ (r / b1 ^ 2) / r
          = 16 * b1 ^ 2 * φ (r / b1 ^ 2) / r
            + 4 * (16 * b1 ^ 2 * φ (r / b1 ^ 2) / r) := by ring
      linarith [h0, hsum, h5]
    linarith [hmono_int, hgoal]
  · refine ⟨K, hK, hai, ?_⟩
    exact ⟨hYdom, hYnonneg, hYint⟩

  /- @proof-region region.target-node.session.ed88a186f31431ca end -/

end
end Statlib.Imported

