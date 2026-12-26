import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3412654597_023f09fe_6184eef9
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_4240595018_c17d4ed6_11912512

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_inactive_score_band_dd663556 : ∀ (delta ell c : ℝ) (hDelta : 0 < delta) (hEll : 0 < ell) (hC : 0 < c),
    ∃ C : ℝ, 0 < C ∧
      ∀ (eps : ℝ), 0 < eps → eps < 1 →
      ∀ (n p : ℕ → ℕ),
      (∀ m : ℕ, 0 < n m) → (∀ m : ℕ, 0 < p m) →
      Tendsto n atTop atTop → Tendsto p atTop atTop →
      Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta) →
      ∀ (prior : Measure ℝ), LassoPrior eps prior →
      ∀ (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
      ∀ (s : ℝ≥0), 0 < s →
      ∀ (w v : ℝ), 0 < w → w < 1 → 0 < v →
        ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (E m)) ∧
          Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior s).real (E m))
            atTop (𝓝 (1 : ℝ)) ∧
          (∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
            let y := lassoResponse sample
            let b := (fitPath m).fit sample.1 y ell
            let r : LassoVec (n m) := fun i =>
              y i - ∑ j : Fin (p m), sample.1 i j * b j
            let g : LassoVec (p m) := fun j =>
              ∑ i : Fin (n m), sample.1 i j * r i
            c * Real.sqrt (p m : ℝ) ≤ Real.sqrt (∑ i : Fin (n m), (r i) ^ 2) →
              (Nat.card {j : Fin (p m) //
                b j = 0 ∧ (1 - w) * ell ≤ |g j| ∧ |g j| ≤ ell} : ℝ) / (p m : ℝ) ≤
                C * w + v) := by
  /- @proof-region region.target-node.session.e6a5a442286c6381 begin -/
  classical
  intro delta ell c hDelta hEll hC
  let K : ℝ := 2 * ell * Real.sqrt ((delta + 1) / (Real.pi * c ^ 2))
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨4 * K, by positivity, ?_⟩
  intro eps heps heps' n p hn hp hnlim hplim hratio prior hprior fitPath s hs w v hw hw' hv
  letI : IsProbabilityMeasure prior := hprior.1
  have hprob (m : ℕ) : IsProbabilityMeasure (lassoWorkingLaw (n m) (p m) prior s) := by
    unfold lassoWorkingLaw
    infer_instance
  have hdim : ∀ᶠ m in atTop, (n m : ℝ) / (p m : ℝ) < delta + 1 :=
    hratio.eventually (gt_mem_nhds (by linarith))
  by_cases hwide : 1 ≤ 4 * K * w + v
  · refine ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_, ?_⟩
    · have heq : (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior s).real Set.univ) =
          fun _ => (1 : ℝ) := by
        funext m
        simp [Measure.real]
      rw [heq]
      exact tendsto_const_nhds
    · intro m sample _
      dsimp only
      intro _
      apply le_trans _ hwide
      apply (div_le_iff₀ (by exact_mod_cast hp m)).2
      rw [one_mul]
      exact_mod_cast (show _ ≤ p m by
        simpa using Nat.card_le_card_of_injective
          (fun j : {j : Fin (p m) //
            (fitPath m).fit sample.1 (lassoResponse sample) ell j = 0 ∧
            (1 - w) * ell ≤ |∑ i, sample.1 i j *
              (lassoResponse sample i - ∑ a, sample.1 i a *
                (fitPath m).fit sample.1 (lassoResponse sample) ell a)| ∧
            |∑ i, sample.1 i j *
              (lassoResponse sample i - ∑ a, sample.1 i a *
                (fitPath m).fit sample.1 (lassoResponse sample) ell a)| ≤ ell} =>
            (j : Fin (p m))) Subtype.val_injective)
  · have hnorm {d : ℕ} (u : LassoVec d) :
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm u‖ = Real.sqrt (∑ i, (u i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hcap (k : ℕ) (M : ℝ) :
        ∀ᶠ m in atTop, (k : ℝ) * M ^ 2 ≤ (n m : ℝ) * (s : ℝ) ^ 2 := by
      have hs' : 0 < (s : ℝ) ^ 2 := by positivity
      let N := ⌈(k : ℝ) * M ^ 2 / (s : ℝ) ^ 2⌉₊
      filter_upwards [hnlim.eventually_ge_atTop N] with m hm
      apply (div_le_iff₀ hs').mp
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    have hres : ∀ (m : ℕ) (H : Finset (Fin (p m))),
        ∃ R : LassoDesign (n m) (p m) × LassoVec (n m) → LassoVec (n m),
          Measurable R ∧
          (∀ y X X', (∀ i j, j ∉ H → X i j = X' i j) → R (X, y) = R (X', y)) ∧
          (∀ X y b, (∀ a, lassoObjective X y ell b ≤ lassoObjective X y ell a) →
            (∀ j ∈ H, b j = 0) → R (X, y) = fun i => y i - ∑ j, X i j * b j) := by
      intro m H
      obtain ⟨R, hR, hInv, hAgree⟩ :=
        lasso_deleted_residual_measurable_023f09fe (n m) (p m) ell hEll H
      refine ⟨R, hR, ?_, ?_⟩
      · intro y X X' h
        exact hInv X X' y (fun j hj i => h i j hj)
      · intro X y b hmin hz
        funext i
        exact hAgree X y b hmin hz i
    choose R hRm hRi hRa using hres
    let mu (m : ℕ) := lassoWorkingLaw (n m) (p m) prior s
    let B (M : ℝ) (m : ℕ) (H : Finset (Fin (p m))) : Set (LassoSample (n m) (p m)) :=
      {sample | let u := R m H (sample.1, lassoResponse sample)
                c * Real.sqrt (p m : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin (n m)) ℝ).symm u‖ ∧
                  ∀ j ∈ H, let score := |∑ i, sample.1 i j * u i|;
                            |sample.2.1 j| ≤ M ∧ (1 - w) * ell ≤ score ∧ score ≤ ell}
    have hBbound (k : ℕ) (hk : 0 < k) (M : ℝ) (hM : 0 < M) :
        ∀ᶠ m in atTop, ∀ H : Finset (Fin (p m)), H.card = k →
          (mu m).real (B M m H) ≤ (K * w) ^ k := by
      filter_upwards [hcap k M, hdim] with m hm hd H hH
      have hH' : H.Nonempty := Finset.card_pos.mp (hH ▸ hk)
      have hg := gaussian_deleted_columns_score_band_c17d4ed6 (n m) (p m) (hn m) (hp m)
        prior hprior.1 s hs H hH' M c (delta + 1) ell w hM hC (by linarith) hEll hw hw'
        (by simpa only [hH] using hm) hd.le (R m H) (hRm m H) (hRi m H)
      have hle : (mu m).real (B M m H) ≤
          (2 * ell * w * Real.sqrt ((delta + 1) / (Real.pi * c ^ 2))) ^ H.card := hg.2
      rw [hH] at hle
      convert hle using 2 <;> dsimp [K] <;> ring
    have hBm (M : ℝ) (m : ℕ) (H : Finset (Fin (p m))) : MeasurableSet (B M m H) := by
      have hy : Measurable (lassoResponse : LassoSample (n m) (p m) → LassoVec (n m)) := by
        unfold lassoResponse
        fun_prop
      let u (sample : LassoSample (n m) (p m)) := R m H (sample.1, lassoResponse sample)
      have hu : Measurable u := (hRm m H).comp (measurable_fst.prodMk hy)
      have hr : Measurable (fun sample => Real.sqrt (∑ i, (u sample i) ^ 2)) := by fun_prop
      have hg (j : Fin (p m)) : Measurable (fun sample : LassoSample (n m) (p m) =>
          |∑ i, sample.1 i j * u sample i|) := by fun_prop
      have hb (j : Fin (p m)) : Measurable (fun sample : LassoSample (n m) (p m) =>
          |sample.2.1 j|) := by fun_prop
      simpa only [B, hnorm, Set.setOf_and, Set.setOf_forall] using
        (measurableSet_le measurable_const hr).inter (MeasurableSet.iInter fun j : Fin (p m) =>
          MeasurableSet.iInter fun _ : j ∈ H =>
            (measurableSet_le (hb j) measurable_const).inter
              ((measurableSet_le measurable_const (hg j)).inter
                (measurableSet_le (hg j) measurable_const)))
    have hcount (A : (m : ℕ) → Finset (Fin (p m)) → Set (LassoSample (n m) (p m)))
        (hAm : ∀ m H, MeasurableSet (A m H)) (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
        (hqa : 2 * q < a)
        (hAb : ∀ k : ℕ, 0 < k → ∀ᶠ m in atTop,
          ∀ H : Finset (Fin (p m)), H.card = k → (mu m).real (A m H) ≤ q ^ k) :
        ∃ G : (m : ℕ) → Set (LassoSample (n m) (p m)),
          (∀ m, MeasurableSet (G m)) ∧ Tendsto (fun m => (mu m).real (G m)) atTop (𝓝 1) ∧
          ∀ m sample, sample ∈ G m → ∀ J : Finset (Fin (p m)),
            (∀ H ⊆ J, sample ∈ A m H) → (J.card : ℝ) ≤ a * (p m : ℝ) := by
      letI (m : ℕ) : IsProbabilityMeasure (mu m) := hprob m
      let F (m k : ℕ) := (Finset.univ : Finset (Fin (p m))).powersetCard k
      let G (m : ℕ) : Set (LassoSample (n m) (p m)) :=
        (⋃ J : Finset (Fin (p m)), ⋃ _ : a * (p m : ℝ) < (J.card : ℝ),
          ⋂ H : Finset (Fin (p m)), ⋂ _ : H ⊆ J, A m H)ᶜ
      have hGm (m : ℕ) : MeasurableSet (G m) := by
        apply MeasurableSet.compl
        exact MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iInter fun H => MeasurableSet.iInter fun _ => hAm m H
      have hlow (d k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hd : x + (k : ℝ) ≤ d) :
          x ^ k ≤ (d.descFactorial k : ℝ) := by
        induction k with
        | zero => simp [Nat.descFactorial]
        | succ k ih =>
          rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
          have hk' : k ≤ d := by exact_mod_cast (show (k : ℝ) ≤ d by push_cast at hd; linarith)
          apply mul_le_mul
          · rw [Nat.cast_sub hk']
            push_cast at hd
            linarith
          · apply ih
            push_cast at hd
            linarith
          · positivity
          · positivity
      have hGbound (k : ℕ) (hk : 0 < k) :
          ∀ᶠ m in atTop, (mu m).real (G m)ᶜ ≤ (2 * q / a) ^ k := by
        let N := ⌈(k : ℝ) / (a / 2)⌉₊
        filter_upwards [hAb k hk, hplim.eventually_ge_atTop N] with m hm hmN
        have hp' : 0 < (p m : ℝ) := by exact_mod_cast hp m
        have hx : 0 < a * (p m : ℝ) / 2 := by positivity
        have hkx : (k : ℝ) ≤ a * (p m : ℝ) / 2 := by
          have hh : (k : ℝ) / (a / 2) ≤ (p m : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hmN)
          linarith [(div_le_iff₀ (show 0 < a / 2 by positivity)).mp hh]
        let W : ℝ := (a * (p m : ℝ) / 2) ^ k / (k.factorial : ℝ)
        have hfac : 0 < (k.factorial : ℝ) := by positivity
        have hW : 0 < W := by positivity
        let f (H : Finset (Fin (p m))) : LassoSample (n m) (p m) → ℝ := (A m H).indicator 1
        have hf (H : Finset (Fin (p m))) : Integrable (f H) (mu m) := by
          exact (integrable_const (1 : ℝ)).indicator (hAm m H)
        have hfi (H : Finset (Fin (p m))) : ∫ x, f H x ∂mu m = (mu m).real (A m H) :=
          integral_indicator_one (hAm m H)
        have hf0 (H : Finset (Fin (p m))) (x : LassoSample (n m) (p m)) : 0 ≤ f H x := by
          by_cases h : x ∈ A m H <;> simp [f, h]
        have hpoint (x : LassoSample (n m) (p m)) :
            W * ((G m)ᶜ.indicator (1 : LassoSample (n m) (p m) → ℝ)) x ≤
              ∑ H ∈ F m k, f H x := by
          by_cases hxG : x ∈ (G m)ᶜ
          · have hbad : x ∈ ⋃ J : Finset (Fin (p m)), ⋃ _ : a * (p m : ℝ) < (J.card : ℝ),
                ⋂ H : Finset (Fin (p m)), ⋂ _ : H ⊆ J, A m H := by simpa only [G, compl_compl] using hxG
            obtain ⟨J, hJ⟩ := Set.mem_iUnion.mp hbad
            obtain ⟨hj, hJ⟩ := Set.mem_iUnion.mp hJ
            have hsub : J.powersetCard k ⊆ F m k := by
              intro H hH
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hH).2⟩
            have hall : ∑ H ∈ J.powersetCard k, f H x = (J.card.choose k : ℝ) := by
              calc
                _ = ∑ _H ∈ J.powersetCard k, (1 : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro H hH
                  have hh : x ∈ A m H := Set.mem_iInter.mp (Set.mem_iInter.mp hJ H)
                    (Finset.mem_powersetCard.mp hH).1
                  simp [f, hh]
                _ = _ := by simp [Finset.card_powersetCard]
            rw [Set.indicator_of_mem hxG, Pi.one_apply, mul_one]
            calc
              W ≤ (J.card.choose k : ℝ) := by
                apply (div_le_iff₀ hfac).2
                have hd := hlow J.card k (a * (p m : ℝ) / 2) hx.le (by linarith)
                simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
                  mul_comm (k.factorial : ℝ)] using hd
              _ = ∑ H ∈ J.powersetCard k, f H x := hall.symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun H _ _ => hf0 H x)
          · rw [Set.indicator_of_notMem hxG, mul_zero]
            exact Finset.sum_nonneg fun H _ => hf0 H x
        have hint := integral_mono
          (((integrable_const (1 : ℝ)).indicator (hGm m).compl).const_mul W)
          (integrable_finset_sum (F m k) (fun H _ => hf H)) hpoint
        rw [integral_const_mul] at hint
        change W * (∫ x, (G m)ᶜ.indicator (1 : LassoSample (n m) (p m) → ℝ) x ∂mu m) ≤ _ at hint
        rw [integral_indicator_one (hGm m).compl,
          integral_finset_sum (F m k) (fun H _ => hf H)] at hint
        simp_rw [hfi] at hint
        have hsum : ∑ H ∈ F m k, (mu m).real (A m H) ≤ (p m).choose k * q ^ k := by
          calc
            _ ≤ ∑ _H ∈ F m k, q ^ k := Finset.sum_le_sum fun H hH =>
              hm H (Finset.mem_powersetCard.mp hH).2
            _ = _ := by simp [F, Finset.card_powersetCard]
        have hint' : (mu m).real (G m)ᶜ ≤ (∑ H ∈ F m k, (mu m).real (A m H)) / W :=
          (le_div_iff₀ hW).mpr (by rwa [mul_comm])
        calc
          (mu m).real (G m)ᶜ ≤ (∑ H ∈ F m k, (mu m).real (A m H)) / W := hint'
          _ ≤ ((p m).choose k * q ^ k) / W := div_le_div_of_nonneg_right hsum hW.le
          _ = ((p m).descFactorial k : ℝ) * q ^ k / (a * (p m : ℝ) / 2) ^ k := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
            dsimp [W]
            field_simp
          _ ≤ (2 * q / a) ^ k := by
            have htop : ((p m).descFactorial k : ℝ) ≤ (p m : ℝ) ^ k := by
              exact_mod_cast Nat.descFactorial_le_pow (p m) k
            calc
              _ ≤ (p m : ℝ) ^ k * q ^ k / (a * (p m : ℝ) / 2) ^ k := by gcongr
              _ = _ := by
                rw [← mul_pow, ← div_pow]
                congr 1
                field_simp
                <;> ring
      refine ⟨G, hGm, ?_, ?_⟩
      · have hr : Tendsto (fun k : ℕ => (2 * q / a) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one ha).2 hqa)
        apply tendsto_order.2
        constructor
        · intro t ht
          obtain ⟨k, hk, hkt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
            (hr.eventually (gt_mem_nhds (show 0 < 1 - t by linarith)))).exists
          filter_upwards [hGbound k hk] with m hm
          rw [measureReal_compl (hGm m)] at hm
          have hu : (mu m).real Set.univ = 1 := by simp [Measure.real]
          linarith
        · intro t ht
          filter_upwards [] with m
          have hh := measureReal_compl (hGm m) (μ := mu m)
          have hnon : 0 ≤ (mu m).real (G m)ᶜ := by unfold Measure.real; positivity
          have hu : (mu m).real Set.univ = 1 := by simp [Measure.real]
          linarith
      · intro m sample hsample J hJ
        by_contra! hb
        apply hsample
        exact Set.mem_iUnion.mpr ⟨J, Set.mem_iUnion.mpr ⟨hb,
          Set.mem_iInter.mpr fun H => Set.mem_iInter.mpr fun hH => hJ H hH⟩⟩
    letI (m : ℕ) : IsProbabilityMeasure (mu m) := hprob m
    let T (M : ℝ) : Set ℝ := {x | M < |x|}
    have hTm (M : ℝ) : MeasurableSet (T M) := by
      exact measurableSet_lt measurable_const (by fun_prop)
    have htail : ∃ M : ℝ, 0 < M ∧ prior.real (T M) < v / 2 := by
      have hanti : Antitone (fun j : ℕ => T (j : ℝ)) := by
        intro i j hij x hx
        change (j : ℝ) < |x| at hx
        change (i : ℝ) < |x|
        exact lt_of_le_of_lt (by exact_mod_cast hij) hx
      have hempty : (⋂ j : ℕ, T (j : ℝ)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨j, hj⟩ := exists_nat_gt |x|
        exact (not_lt_of_ge hj.le) (Set.mem_iInter.mp hx j)
      have ht := tendsto_measure_iInter_atTop
        (fun j : ℕ => (hTm (j : ℝ)).nullMeasurableSet (μ := prior)) hanti
        ⟨0, measure_ne_top prior _⟩
      rw [hempty, measure_empty] at ht
      have hb : 0 < ENNReal.ofReal (v / 2) := by positivity
      obtain ⟨j, hj, hjb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (ht.eventually (gt_mem_nhds hb))).exists
      refine ⟨(j : ℝ), by exact_mod_cast hj, ?_⟩
      have h := (ENNReal.toReal_lt_toReal (measure_ne_top prior _) ENNReal.ofReal_ne_top).2 hjb
      simpa [Measure.real, Function.comp_apply, ENNReal.toReal_ofReal (show 0 ≤ v / 2 by positivity)] using h
    obtain ⟨M, hM, htail⟩ := htail
    obtain ⟨G, hGm, hGl, hG⟩ := hcount (B M) (hBm M) (K * w) (4 * K * w)
      (by positivity) (by positivity) (by nlinarith [mul_pos hK hw]) (fun k hk => hBbound k hk M hM)
    let A (m : ℕ) (H : Finset (Fin (p m))) : Set (LassoSample (n m) (p m)) :=
      {sample | ∀ j ∈ H, sample.2.1 j ∈ T M}
    have hAm (m : ℕ) (H : Finset (Fin (p m))) : MeasurableSet (A m H) := by
      have hcoord (j : Fin (p m)) : Measurable (fun sample : LassoSample (n m) (p m) => sample.2.1 j) := by
        fun_prop
      simpa only [A, Set.setOf_forall] using
        (MeasurableSet.iInter fun j : Fin (p m) => MeasurableSet.iInter fun _ : j ∈ H =>
          (hTm M).preimage (hcoord j))
    have hApr (m : ℕ) (H : Finset (Fin (p m))) :
        (mu m).real (A m H) = (prior.real (T M)) ^ H.card := by
      let S (j : Fin (p m)) : Set ℝ := if j ∈ H then T M else Set.univ
      have hA : A m H = (Set.univ : Set (LassoDesign (n m) (p m))) ×ˢ
          ((Set.univ.pi S) ×ˢ (Set.univ : Set (LassoVec (n m)))) := by
        ext sample
        change (∀ j ∈ H, sample.2.1 j ∈ T M) ↔
          sample.1 ∈ Set.univ ∧ sample.2.1 ∈ Set.univ.pi S ∧ sample.2.2 ∈ Set.univ
        simp only [Set.mem_univ, true_and, and_true, Set.mem_pi]
        constructor
        · intro h j _
          by_cases hj : j ∈ H <;> simp [S, hj, h j]
        · intro h j hj
          simpa [S, hj] using h j (Set.mem_univ j)
      let μX : Measure (LassoDesign (n m) (p m)) :=
        Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
          gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
      let μb : Measure (LassoVec (p m)) := Measure.pi (fun _ : Fin (p m) => prior)
      let μz : Measure (LassoVec (n m)) := Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2))
      letI : IsProbabilityMeasure μX := by
        constructor
        change (Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
          gaussianReal 0 ((n m : ℝ≥0)⁻¹)))) Set.univ = 1
        simp
      letI : IsProbabilityMeasure μb := by dsimp [μb]; infer_instance
      letI : IsProbabilityMeasure μz := by dsimp [μz]; infer_instance
      have hprod : (∏ j : Fin (p m), prior (S j)) = (prior (T M)) ^ H.card := by
        calc
          _ = ∏ j ∈ H, prior (T M) := by
            rw [← Finset.filter_univ_mem H, Finset.prod_filter]
            apply Finset.prod_congr rfl
            intro j _
            by_cases hj : j ∈ H <;> simp [S, hj]
          _ = _ := Finset.prod_const _
      have hAmeasure : mu m (A m H) = (prior (T M)) ^ H.card := by
        rw [hA]
        change (μX.prod (μb.prod μz)) (Set.univ ×ˢ ((Set.univ.pi S) ×ˢ Set.univ)) = _
        rw [Measure.prod_prod (μ := μX) (ν := μb.prod μz),
          Measure.prod_prod (μ := μb) (ν := μz)]
        simp only [measure_univ, mul_one, one_mul]
        exact (Measure.pi_pi (fun _ : Fin (p m) => prior) S).trans hprod
      rw [measureReal_def, hAmeasure, ENNReal.toReal_pow]
      rfl
    obtain ⟨G', hG'm, hG'l, hG'⟩ := hcount A hAm (prior.real (T M)) v
      measureReal_nonneg hv (by linarith) (by
        intro k hk
        filter_upwards [] with m H hH
        rw [hApr, hH])
    refine ⟨fun m => G m ∩ G' m, fun m => (hGm m).inter (hG'm m), ?_, ?_⟩
    · apply tendsto_order.2
      constructor
      · intro t ht
        have h := hGl.add hG'l
        have hh : ∀ᶠ m in atTop, t + 1 < (mu m).real (G m) + (mu m).real (G' m) :=
          h.eventually (lt_mem_nhds (show t + 1 < (1 : ℝ) + 1 by linarith))
        filter_upwards [hh] with m hm
        have hu := measureReal_union_le (μ := mu m) (G m)ᶜ (G' m)ᶜ
        rw [← Set.compl_inter, measureReal_compl ((hGm m).inter (hG'm m)),
          measureReal_compl (hGm m), measureReal_compl (hG'm m)] at hu
        have hone : (mu m).real Set.univ = 1 := by simp [Measure.real]
        rw [hone] at hu
        change t < (mu m).real (G m ∩ G' m)
        linarith
      · intro t ht
        filter_upwards [] with m
        exact measureReal_le_one.trans_lt ht
    · intro m sample hsample
      let y := lassoResponse sample
      let b := (fitPath m).fit sample.1 y ell
      let r : LassoVec (n m) := fun i => y i - ∑ j, sample.1 i j * b j
      let g : LassoVec (p m) := fun j => ∑ i, sample.1 i j * r i
      let P (j : Fin (p m)) := b j = 0 ∧ (1 - w) * ell ≤ |g j| ∧ |g j| ≤ ell
      change c * Real.sqrt (p m : ℝ) ≤ Real.sqrt (∑ i, (r i) ^ 2) →
        (Nat.card {j // P j} : ℝ) / (p m : ℝ) ≤ 4 * K * w + v
      intro hr
      let J : Finset (Fin (p m)) := Finset.univ.filter P
      let J₁ := J.filter (fun j => |sample.2.1 j| ≤ M)
      let J₂ := J.filter (fun j => M < |sample.2.1 j|)
      have h₁ := hG m sample hsample.1 J₁ (by
        intro H hH
        have hh (j : Fin (p m)) (hj : j ∈ H) : P j ∧ |sample.2.1 j| ≤ M := by
          have hh' := Finset.mem_filter.mp (hH hj)
          exact ⟨(Finset.mem_filter.mp hh'.1).2, hh'.2⟩
        have heq : R m H (sample.1, y) = r :=
          hRa m H sample.1 y b ((fitPath m).minimizes sample.1 y ell hEll.le)
            (fun j hj => (hh j hj).1.1)
        change c * Real.sqrt (p m : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin (n m)) ℝ).symm
          (R m H (sample.1, y))‖ ∧ ∀ j ∈ H,
            let score := |∑ i, sample.1 i j * R m H (sample.1, y) i|;
            |sample.2.1 j| ≤ M ∧ (1 - w) * ell ≤ score ∧ score ≤ ell
        simp only [heq, hnorm]
        refine ⟨hr, fun j hj => ?_⟩
        exact ⟨(hh j hj).2, (hh j hj).1.2⟩)
      have h₂ := hG' m sample hsample.2 J₂ (by
        intro H hH j hj
        exact (Finset.mem_filter.mp (hH hj)).2)
      have hJ : J = J₁ ∪ J₂ := by
        ext j
        simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hj => (le_or_gt |sample.2.1 j| M).elim
          (fun h => Or.inl ⟨hj, h⟩) (fun h => Or.inr ⟨hj, h⟩),
          fun h => h.elim And.left And.left⟩
      have hcard : Nat.card {j // P j} = J.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsum : (J.card : ℝ) ≤ (J₁.card : ℝ) + (J₂.card : ℝ) := by
        rw [hJ]
        exact_mod_cast Finset.card_union_le J₁ J₂
      rw [hcard]
      apply (div_le_iff₀ (show 0 < (p m : ℝ) by exact_mod_cast hp m)).2
      rw [add_mul]
      exact hsum.trans (add_le_add h₁ h₂)
  /- @proof-region region.target-node.session.e6a5a442286c6381 end -/

end

end Statlib.Imported

