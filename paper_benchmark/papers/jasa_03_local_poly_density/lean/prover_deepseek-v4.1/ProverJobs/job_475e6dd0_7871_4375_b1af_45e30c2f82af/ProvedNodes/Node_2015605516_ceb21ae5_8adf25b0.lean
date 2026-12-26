import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem support_interval_mass_order_h_ceb21ae5 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n ≥ n₀ →
      ν.real (Set.Icc (x - h n) (x + h n)) ≤ C * h n := by
  /- @proof-region region.target-node.session.df7938aa4ced7a55 begin -/
  intro ν _ p hp x hx_support hF_cont h_support_smooth h hh_pos hh_zero
  obtain ⟨δ, hδ_pos, hOrd, hCD⟩ := h_support_smooth
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hε_lt : ε < δ := by
    dsimp [ε]
    linarith
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have hF_apply : ∀ y : ℝ, F y = ν.real (Set.Iic y) := by
    intro y
    rfl
  have h_noatom_real : ∀ t : ℝ, ν.real ({t} : Set ℝ) = 0 := by
    intro t
    have hle : ν.real ({t} : Set ℝ) ≤ 0 := by
      refine le_of_forall_pos_le_add ?_
      intro η hη
      rcases (Metric.continuousAt_iff.mp hF_cont.continuousAt) (η / 2) (by linarith) with
        ⟨r, hr_pos, hr⟩
      let δ : ℝ := r / 3
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        linarith
      have hdist1 : dist (t + δ) t < r := by
        rw [Real.dist_eq]
        have hδ_abs : |t + δ - t| = δ := by
          have hval : t + δ - t = δ := by ring
          rw [hval, abs_of_pos hδ_pos]
        rw [hδ_abs]
        dsimp [δ]
        linarith
      have hdist2 : dist (t - 2 * δ) t < r := by
        rw [Real.dist_eq]
        have hval : t - 2 * δ - t = -(2 * δ) := by ring
        rw [hval, abs_neg]
        have h2δ_pos : 0 < 2 * δ := by linarith
        rw [abs_of_pos h2δ_pos]
        dsimp [δ]
        linarith
      have h1 : |F (t + δ) - F t| < η / 2 := by
        simpa [Real.dist_eq] using hr hdist1
      have h2 : |F (t - 2 * δ) - F t| < η / 2 := by
        simpa [Real.dist_eq] using hr hdist2
      have hIoc_eq : Set.Iic (t + δ) \ Set.Iic (t - 2 * δ) =
          Set.Ioc (t - 2 * δ) (t + δ) := by
        ext y
        simp only [Set.mem_diff, Set.mem_Iic, Set.mem_Ioc, not_le]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
      have hdiff_eq : ν.real (Set.Ioc (t - 2 * δ) (t + δ)) =
          F (t + δ) - F (t - 2 * δ) := by
        rw [← hIoc_eq, measureReal_diff]
        · rw [hF_apply, hF_apply]
        · intro y hy
          exact le_trans (show y ≤ t - 2 * δ from hy) (by linarith)
        · exact measurableSet_Iic
      have hdiff_lt : F (t + δ) - F (t - 2 * δ) < η := by
        have h1' := abs_lt.mp h1
        have h2' := abs_lt.mp h2
        linarith [h1'.2, h2'.1]
      have hsub1 : ({t} : Set ℝ) ⊆ Set.Icc (t - δ) (t + δ) := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        constructor <;> linarith
      have hsub2 : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioc (t - 2 * δ) (t + δ) := by
        intro y hy
        constructor <;> linarith [hy.1, hy.2]
      calc
        ν.real ({t} : Set ℝ) ≤ ν.real (Set.Icc (t - δ) (t + δ)) :=
          measureReal_mono hsub1 (measure_ne_top ν _)
        _ ≤ ν.real (Set.Ioc (t - 2 * δ) (t + δ)) :=
          measureReal_mono hsub2 (measure_ne_top ν _)
        _ = F (t + δ) - F (t - 2 * δ) := hdiff_eq
        _ ≤ 0 + η := by linarith [hdiff_lt]
    exact le_antisymm (by simpa using hle) measureReal_nonneg
  let K : Set ℝ := S ∩ Set.Icc (x - ε) (x + ε)
  have h_lip : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ K, ∀ b ∈ K, |F b - F a| ≤ M * |b - a| := by
    have hK_subset_U : K ⊆ S ∩ Set.Ioo (x - δ) (x + δ) := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      have hI := hy.2
      constructor <;> linarith [hI.1, hI.2, hε_lt]
    have hK_closed : IsClosed K := by
      dsimp [K, S]
      exact MeasureTheory.Measure.isClosed_support.inter isClosed_Icc
    have hK_compact : IsCompact K :=
      isCompact_Icc.of_isClosed_subset hK_closed Set.inter_subset_right
    have hK_eq : K = (S ∩ Set.Ioo (x - δ) (x + δ)) ∩
        Set.Icc (x - ε) (x + ε) := by
      ext y
      constructor
      · intro hy
        refine ⟨⟨hy.1, ?_⟩, hy.2⟩
        have hI := hy.2
        constructor <;> linarith [hI.1, hI.2, hε_lt]
      · intro hy
        exact ⟨hy.1.1, hy.2⟩
    have hK_convex : Convex ℝ K := by
      rw [hK_eq]
      exact hOrd.convex.inter (convex_Icc (x - ε) (x + ε))
    have hnonzero : (↑p + 1 : WithTop ℕ∞) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    obtain ⟨L, hL⟩ := (hCD.mono hK_subset_U).exists_lipschitzOnWith
      hnonzero hK_convex hK_compact
    refine ⟨(L : ℝ), by positivity, ?_⟩
    intro a ha b hb
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hL) a ha b hb
    simpa [Real.dist_eq, abs_sub_comm] using hdist
  obtain ⟨M, hM_nonneg, hM_lip⟩ := h_lip
  have h_eventual : ∃ n₀ : ℕ, ∀ n ≥ n₀, h n < ε := by
    have hev : ∀ᶠ n in Filter.atTop, h n < ε :=
      hh_zero.eventually (isOpen_Iio.mem_nhds hε_pos)
    exact Filter.eventually_atTop.mp hev
  obtain ⟨n₀, hn₀⟩ := h_eventual
  refine ⟨2 * M, by linarith, n₀, ?_⟩
  intro n hn
  have hhn_lt : h n < ε := hn₀ n hn
  have h_mass : ν.real (Set.Icc (x - h n) (x + h n)) ≤ 2 * M * h n := by
    let a : ℝ := x - h n
    let b : ℝ := x + h n
    let T : Set ℝ := S ∩ Set.Icc a b
    have hT_nonempty : T.Nonempty := by
      refine ⟨x, ?_, ?_⟩
      · exact hx_support
      · dsimp [a, b]
        constructor <;> linarith [hh_pos n]
    have hT_subset_K : T ⊆ K := by
      intro t ht
      refine ⟨ht.1, ?_⟩
      have ht' := ht.2
      dsimp [a, b] at ht'
      constructor <;> linarith [ht'.1, ht'.2, hhn_lt]
    have hT_closed : IsClosed T := by
      dsimp [T, S]
      exact MeasureTheory.Measure.isClosed_support.inter isClosed_Icc
    have hT_compact : IsCompact T :=
      isCompact_Icc.of_isClosed_subset hT_closed Set.inter_subset_right
    let a₀ : ℝ := sInf T
    let b₀ : ℝ := sSup T
    have ha₀T : a₀ ∈ T := hT_compact.sInf_mem hT_nonempty
    have hb₀T : b₀ ∈ T := hT_compact.sSup_mem hT_nonempty
    have hT_bddBelow : BddBelow T := ⟨a, fun y hy => hy.2.1⟩
    have hT_bddAbove : BddAbove T := ⟨b, fun y hy => hy.2.2⟩
    have ha₀_le_b₀ : a₀ ≤ b₀ := csInf_le hT_bddBelow hb₀T
    have ha₀K : a₀ ∈ K := hT_subset_K ha₀T
    have hb₀K : b₀ ∈ K := hT_subset_K hb₀T
    have hT_eq_Icc : T = Set.Icc a₀ b₀ := by
      apply Set.Subset.antisymm
      · intro t ht
        exact ⟨csInf_le hT_bddBelow ht, le_csSup hT_bddAbove ht⟩
      · intro t ht
        have ha₀U : a₀ ∈ S ∩ Set.Ioo (x - δ) (x + δ) := by
          refine ⟨ha₀T.1, ?_⟩
          have hI := ha₀K.2
          constructor <;> linarith [hI.1, hI.2, hε_lt]
        have hb₀U : b₀ ∈ S ∩ Set.Ioo (x - δ) (x + δ) := by
          refine ⟨hb₀T.1, ?_⟩
          have hI := hb₀K.2
          constructor <;> linarith [hI.1, hI.2, hε_lt]
        have htu : t ∈ Set.uIcc a₀ b₀ := by
          rw [Set.mem_uIcc]
          exact Or.inl ht
        have htU := hOrd.uIcc_subset ha₀U hb₀U htu
        have hrange : t ∈ Set.Icc a b := by
          have ha_range := ha₀T.2
          have hb_range := hb₀T.2
          constructor <;> linarith [ht.1, ht.2, ha_range.1, hb_range.2]
        exact ⟨htU.1, hrange⟩
    have hSc_null : ν.real Sᶜ = 0 := by
      dsimp [S, MeasureTheory.Measure.real]
      rw [MeasureTheory.Measure.measure_compl_support]
      simp
    have h_measure_support : ν.real (Set.Icc a b) = ν.real T := by
      have hsub : T ⊆ Set.Icc a b := fun t ht => ht.2
      have hdiff_null : ν.real (Set.Icc a b \ T) = 0 := by
        refine measureReal_mono_null ?_ hSc_null (measure_ne_top ν _)
        intro y hy
        exact fun hyS => hy.2 ⟨hyS, hy.1⟩
      exact (measureReal_eq_measureReal_of_null_diff hsub hdiff_null
        (measure_ne_top ν _)).symm
    have hIoc_eq_Icc : ν.real (Set.Icc a₀ b₀) = ν.real (Set.Ioc a₀ b₀) := by
      have hsub : Set.Ioc a₀ b₀ ⊆ Set.Icc a₀ b₀ := by
        intro y hy
        exact ⟨le_of_lt hy.1, hy.2⟩
      have hdiff_null : ν.real (Set.Icc a₀ b₀ \ Set.Ioc a₀ b₀) = 0 := by
        refine measureReal_mono_null ?_ (h_noatom_real a₀) (measure_ne_top ν _)
        intro y hy
        rw [Set.mem_singleton_iff]
        have hyI := hy.1
        by_contra hne
        apply hy.2
        exact ⟨lt_of_le_of_ne hyI.1 (Ne.symm hne), hyI.2⟩
      exact (measureReal_eq_measureReal_of_null_diff hsub hdiff_null
        (measure_ne_top ν _)).symm
    have hIoc_F : ν.real (Set.Ioc a₀ b₀) = F b₀ - F a₀ := by
      have hIic_eq : Set.Iic b₀ \ Set.Iic a₀ = Set.Ioc a₀ b₀ := by
        ext y
        simp only [Set.mem_diff, Set.mem_Iic, Set.mem_Ioc, not_le]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
      rw [← hIic_eq, measureReal_diff]
      · rw [hF_apply, hF_apply]
      · intro y hy
        exact le_trans (show y ≤ a₀ from hy) ha₀_le_b₀
      · exact measurableSet_Iic
    have h_measure : ν.real (Set.Icc a b) = F b₀ - F a₀ := by
      calc
        ν.real (Set.Icc a b) = ν.real T := h_measure_support
        _ = ν.real (Set.Icc a₀ b₀) := by rw [hT_eq_Icc]
        _ = ν.real (Set.Ioc a₀ b₀) := hIoc_eq_Icc
        _ = F b₀ - F a₀ := hIoc_F
    have h_lip_step : |F b₀ - F a₀| ≤ M * |b₀ - a₀| :=
      hM_lip a₀ ha₀K b₀ hb₀K
    have h_width : |b₀ - a₀| ≤ 2 * h n := by
      have ha₀_range : a ≤ a₀ ∧ a₀ ≤ b := ha₀T.2
      have hb₀_range : a ≤ b₀ ∧ b₀ ≤ b := hb₀T.2
      have hdist : |b₀ - a₀| ≤ b - a := by
        rw [abs_le]
        constructor <;> linarith [ha₀_range.1, ha₀_range.2, hb₀_range.1, hb₀_range.2]
      have hba : b - a = 2 * h n := by
        dsimp [a, b]
        ring
      linarith
    calc
      ν.real (Set.Icc a b) = F b₀ - F a₀ := h_measure
      _ ≤ |F b₀ - F a₀| := le_abs_self _
      _ ≤ M * |b₀ - a₀| := h_lip_step
      _ ≤ M * (2 * h n) := by nlinarith [hM_nonneg, h_width]
      _ = 2 * M * h n := by ring
  exact h_mass
  /- @proof-region region.target-node.session.df7938aa4ced7a55 end -/

end Statlib.Imported

