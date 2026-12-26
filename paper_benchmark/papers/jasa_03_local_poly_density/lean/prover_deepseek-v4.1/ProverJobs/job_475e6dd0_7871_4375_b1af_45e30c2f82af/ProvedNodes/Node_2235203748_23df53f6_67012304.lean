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
theorem coordinatewise_summand_l2_bound_23df53f6 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, ∀ j : Fin (p + 1),
      Integrable (fun ω : Ω =>
        ((X k ω - x) / h n) ^ (j : ℕ) *
          (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1),
              ((X k ω - x) / h n) ^ l *
                ((h n) ^ l *
                  iteratedDerivWithin l
                    (Statlib.StatFoundation.Convergence.populationCDF ν)
                    (MeasureTheory.Measure.support ν) x /
                  (Nat.factorial l : ℝ))) *
          K ((X k ω - x) / h n)) μ ∧
      ∫ ω : Ω, |((X k ω - x) / h n) ^ (j : ℕ) *
          (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1),
              ((X k ω - x) / h n) ^ l *
                ((h n) ^ l *
                  iteratedDerivWithin l
                    (Statlib.StatFoundation.Convergence.populationCDF ν)
                    (MeasureTheory.Measure.support ν) x /
                  (Nat.factorial l : ℝ))) *
          K ((X k ω - x) / h n)| ^ 2 ∂μ ≤
        C * (h n) ^ (2 * p + 3) := by
  /- @proof-region region.target-node.session.190e5f0f7a0eadc4 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_law hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  classical
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have hS_closed : IsClosed S := MeasureTheory.Measure.isClosed_support
  obtain ⟨δ, hδpos, hS_ord, hF_cd⟩ := h_support_smooth
  have hνS : ν S = 1 := by
    have hzero : ν Sᶜ = 0 := by
      exact MeasureTheory.ae_iff.mp (MeasureTheory.Measure.support_mem_ae (μ := ν))
    have hsum := measure_add_measure_compl hS_closed.measurableSet (μ := ν)
    rw [hzero, add_zero, measure_univ] at hsum
    exact hsum
  have hXS : ∀ k : ℕ, μ {ω : Ω | X k ω ∈ S} = 1 := by
    intro k
    have hmp := (hX_law k).measurePreserving (hX_meas k)
    have hpre := hmp.measure_preimage hS_closed.measurableSet.nullMeasurableSet
    simpa [hνS] using hpre
  have hF_apply_root : ∀ y : ℝ, F y = (ν (Set.Iic y)).toReal := by
    intro y
    rfl
  have hK_bound : ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |K u| ≤ M ∧ (u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0) := by
    have hsupp_subset : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [← hK_support]
      exact subset_closure
    have hzero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
      intro u hu
      by_contra hne
      exact hu (hsupp_subset (Function.mem_support.mpr hne))
    obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hK_cont
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro u
    refine ⟨?_, hzero u⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hBu : |K u| ≤ B := by simpa [Real.norm_eq_abs] using hB u hu
      exact hBu.trans (le_max_left _ _)
    · rw [hzero u hu, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
  have hTaylor : ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, 0 < A ∧ ∀ y ∈ S, |y - x| < r →
      |F y - ∑ l ∈ Finset.range (p + 1),
        (y - x) ^ l * (iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| ≤
      A * |y - x| ^ (p + 1) := by
    let t : Set ℝ := S ∩ Set.Icc (x - δ / 2) (x + δ / 2)
    have hhalf : 0 < δ / 2 := half_pos hδpos
    have hxt : x ∈ t := ⟨hx_support, by constructor <;> linarith⟩
    have ht_sub : t ⊆ S ∩ Set.Ioo (x - δ) (x + δ) := by
      intro z hz
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hF_t : ContDiffOn ℝ (p + 1) F t := hF_cd.mono ht_sub
    have hseg_t : ∀ {z w : ℝ}, z ∈ t → w ∈ t → z ≤ w → Set.Icc z w ⊆ t := by
      intro z w hz hw hzw a ha
      have hzu : z ∈ S ∩ Set.Ioo (x - δ) (x + δ) := ht_sub hz
      have hwu : w ∈ S ∩ Set.Ioo (x - δ) (x + δ) := ht_sub hw
      have hau := hS_ord.out hzu hwu ha
      refine ⟨hau.1, ?_⟩
      constructor <;> linarith [ha.1, ha.2, hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    by_cases hother : ∃ y0 : ℝ, y0 ∈ t ∧ y0 ≠ x
    · obtain ⟨y0, hy0t, hy0ne⟩ := hother
      have hUniq : UniqueDiffOn ℝ t := by
        intro z hz
        by_cases hzx : z = x
        · subst z
          rcases lt_or_gt_of_ne hy0ne with hlt | hlt
          · have hU := (uniqueDiffOn_Icc hlt) x ⟨le_of_lt hlt, le_rfl⟩
            exact hU.mono (hseg_t hy0t hxt (le_of_lt hlt))
          · have hU := (uniqueDiffOn_Icc hlt) x ⟨le_rfl, le_of_lt hlt⟩
            exact hU.mono (hseg_t hxt hy0t (le_of_lt hlt))
        · rcases lt_or_gt_of_ne hzx with hlt | hlt
          · have hU := (uniqueDiffOn_Icc hlt) z ⟨le_rfl, le_of_lt hlt⟩
            exact hU.mono (hseg_t hz hxt (le_of_lt hlt))
          · have hU := (uniqueDiffOn_Icc hlt) z ⟨le_of_lt hlt, le_rfl⟩
            exact hU.mono (hseg_t hxt hz (le_of_lt hlt))
      have hcompact_t : IsCompact t := by
        dsimp [t]
        exact (isCompact_Icc (a := x - δ / 2) (b := x + δ / 2)).inter_left hS_closed
      have hcont_DN : ContinuousOn (iteratedDerivWithin (p + 1) F t) t :=
        hF_t.continuousOn_iteratedDerivWithin le_rfl hUniq
      obtain ⟨C, hC⟩ := hcompact_t.exists_bound_of_continuousOn hcont_DN
      have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC x hxt)
      let A : ℝ := max C 1
      have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hC_le_A : C ≤ A := le_max_left _ _
      have hD_eq : ∀ l : ℕ, iteratedDerivWithin l F t x = iteratedDerivWithin l F S x := by
        have heq : S =ᶠ[nhds x] t := by
          filter_upwards [Ioo_mem_nhds (show x - δ / 2 < x by linarith)
            (show x < x + δ / 2 by linarith)] with z hz
          exact propext ⟨fun hzS => ⟨hzS, ⟨le_of_lt hz.1, le_of_lt hz.2⟩⟩, fun hzt => hzt.1⟩
        intro l
        have hfd := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := F) (s := S) (t := t) (x := x) heq l
        calc
          iteratedDerivWithin l F t x = (iteratedFDerivWithin ℝ l F t x) (fun _ => 1) := by
            rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
          _ = (iteratedFDerivWithin ℝ l F S x) (fun _ => 1) := by rw [hfd]
          _ = iteratedDerivWithin l F S x := by
            rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
      have hbound_t : ∀ z ∈ t,
          |F z - ∑ l ∈ Finset.range (p + 1),
            (z - x) ^ l * (iteratedDerivWithin l F t x / (Nat.factorial l : ℝ))| ≤
          A * |z - x| ^ (p + 1) := by
        let D : ℕ → ℝ → ℝ := fun m z => iteratedDerivWithin m F t z
        let R : ℕ → ℕ → ℝ → ℝ := fun m k z =>
          D m z - taylorWithinEval (D m) (k - 1) t x z
        have hD_diff : ∀ {m : ℕ}, m < p + 1 → DifferentiableOn ℝ (D m) t := by
          intro m hm
          simpa [D] using hF_t.differentiableOn_iteratedDerivWithin
            (show (m : WithTop ℕ∞) < (p + 1 : WithTop ℕ∞) by exact_mod_cast hm) hUniq
        have hD_cont : ∀ {m : ℕ}, m ≤ p + 1 → ContinuousOn (D m) t := by
          intro m hm
          simpa [D] using hF_t.continuousOn_iteratedDerivWithin
            (show (m : WithTop ℕ∞) ≤ (p + 1 : WithTop ℕ∞) by exact_mod_cast hm) hUniq
        have hR_self : ∀ (m k : ℕ), R m k x = 0 := by
          intro m k
          simp [R, taylorWithinEval_self]
        have hR_cont : ∀ {m k : ℕ}, m ≤ p + 1 → ContinuousOn (fun z => R m k z) t := by
          intro m k hm
          have hpoly : Continuous (fun z : ℝ => taylorWithinEval (D m) (k - 1) t x z) := by
            have hfun : (fun z : ℝ => taylorWithinEval (D m) (k - 1) t x z) =
                fun z => ∑ l ∈ Finset.range ((k - 1) + 1),
                  ((Nat.factorial l : ℝ)⁻¹ * (z - x) ^ l) • iteratedDerivWithin l (D m) t x := by
              funext z
              rw [taylor_within_apply]
            rw [hfun]
            continuity
          simpa [R] using (hD_cont hm).sub hpoly.continuousOn
        have hC_abs : ∀ z ∈ t, |D (p + 1) z| ≤ C := by
          intro z hz
          simpa [D, Real.norm_eq_abs] using hC z hz
        have hD_has : ∀ {m : ℕ} {c : ℝ}, m < p + 1 → c ∈ t → t ∈ nhds c →
            HasDerivAt (D m) (D (m + 1) c) c := by
          intro m c hm hc hmem
          have hDm_at : DifferentiableAt ℝ (D m) c :=
            (hD_diff hm c hc).differentiableAt hmem
          have hderiv_eq : deriv (D m) c = D (m + 1) c := by
            have hsucc : D (m + 1) c = derivWithin (D m) t c := by
              simpa [D] using (iteratedDerivWithin_succ (n := m) (f := F) (s := t) (x := c))
            have hdw : derivWithin (D m) t c = deriv (D m) c :=
              derivWithin_of_mem_nhds (f := D m) hmem
            exact (hsucc.trans hdw).symm
          simpa [hderiv_eq] using hDm_at.hasDerivAt
        have hR_has : ∀ {m k : ℕ} {c : ℝ}, 2 ≤ k → m < p + 1 → c ∈ t → t ∈ nhds c →
            HasDerivAt (fun z => R m k z) (R (m + 1) (k - 1) c) c := by
          intro m k c hk2 hm hc hmem
          have hDm_has := hD_has hm hc hmem
          have hshift : derivWithin (D m) t = D (m + 1) := by
            funext z
            simpa [D] using (iteratedDerivWithin_succ (n := m) (f := F) (s := t) (x := z)).symm
          have hpoly := hasDerivAt_taylorWithinEval_succ (s := t) (x₀ := x) (x := c) (D m) (k - 2)
          have hpoly' : HasDerivAt (fun z => taylorWithinEval (D m) (k - 1) t x z)
              (taylorWithinEval (D (m + 1)) (k - 2) t x c) c := by
            rw [show k - 2 + 1 = k - 1 by omega, hshift] at hpoly
            exact hpoly
          have hsub := hDm_has.sub hpoly'
          have hkeq : (k - 1) - 1 = k - 2 := by omega
          simpa [R, hkeq] using hsub
        have hR_has_one : ∀ {m : ℕ} {c : ℝ}, m < p + 1 → c ∈ t → t ∈ nhds c →
            HasDerivAt (fun z => R m 1 z) (D (m + 1) c) c := by
          intro m c hm hc hmem
          have hpoly0 : HasDerivAt (fun z : ℝ => taylorWithinEval (D m) (1 - 1) t x z) 0 c := by
            have hfun : (fun z : ℝ => taylorWithinEval (D m) (1 - 1) t x z) = fun _ => D m x := by
              funext z
              simpa using taylor_within_zero_eval (D m) t x z
            rw [hfun]
            exact hasDerivAt_const c (D m x)
          have hsub := (hD_has hm hc hmem).sub hpoly0
          have hfun : (fun z => R m 1 z) = D m - fun _ => D m x := by
            funext z
            simp [R, taylor_within_zero_eval]
          rw [hfun]
          simpa using hsub
        have hmem_of_between : ∀ {a b c : ℝ}, a < b → Set.Icc a b ⊆ t →
            c ∈ Set.Ioo a b → t ∈ nhds c := by
          intro a b c hab hsub hc
          exact Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2)
            (fun w hw => hsub ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
        have slope_bound : ∀ {f : ℝ → ℝ} {a b B : ℝ},
            a < b → ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) →
            (∀ c ∈ Set.Ioo a b, |deriv f c| ≤ B) →
            |f b - f a| ≤ B * |b - a| := by
          intro f a b B hab hcont hdiff hder
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab hcont hdiff
          have hbapos : 0 < b - a := sub_pos.mpr hab
          have hprod : deriv f c * (b - a) = f b - f a := by
            rw [hslope]
            field_simp [ne_of_gt hbapos]
          calc
            |f b - f a| = |deriv f c * (b - a)| := by rw [hprod]
            _ = |deriv f c| * |b - a| := by rw [abs_mul]
            _ = |deriv f c| * (b - a) := by rw [abs_of_pos hbapos]
            _ ≤ B * (b - a) := mul_le_mul_of_nonneg_right (hder c hc) (le_of_lt hbapos)
            _ = B * |b - a| := by rw [abs_of_pos hbapos]
        have hInd : ∀ k : ℕ, 1 ≤ k → k ≤ p + 1 → ∀ z ∈ t,
            |R (p + 1 - k) k z| ≤ C * |z - x| ^ k := by
          intro k
          induction k with
          | zero =>
            intro hk1
            omega
          | succ k ih =>
            intro hk1 hkle
            rcases Nat.eq_zero_or_pos k with hkzero | hkpos
            · subst k
              intro z hz
              by_cases hzx : z = x
              · subst z
                simp [hR_self]
              · have hm : p + 1 - 1 < p + 1 := by omega
                rcases lt_or_gt_of_ne hzx with hlt | hlt
                · have hIcc : Set.Icc z x ⊆ t := hseg_t hz hxt (le_of_lt hlt)
                  have hcont : ContinuousOn (fun w => R (p + 1 - 1) 1 w) (Set.Icc z x) :=
                    (hR_cont (m := p + 1 - 1) (k := 1) (by omega)).mono hIcc
                  have hdiff : DifferentiableOn ℝ (fun w => R (p + 1 - 1) 1 w) (Set.Ioo z x) := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    exact (hR_has_one (m := p + 1 - 1) hm hct hmem).differentiableAt.differentiableWithinAt
                  have hder : ∀ c ∈ Set.Ioo z x,
                      |deriv (fun w => R (p + 1 - 1) 1 w) c| ≤ C := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    have hd := (hR_has_one (m := p + 1 - 1) hm hct hmem).deriv
                    rw [hd, show p + 1 - 1 + 1 = p + 1 by omega]
                    exact hC_abs c hct
                  have hb := slope_bound hlt hcont hdiff hder
                  simpa [hR_self, abs_sub_comm] using hb
                · have hIcc : Set.Icc x z ⊆ t := hseg_t hxt hz (le_of_lt hlt)
                  have hcont : ContinuousOn (fun w => R (p + 1 - 1) 1 w) (Set.Icc x z) :=
                    (hR_cont (m := p + 1 - 1) (k := 1) (by omega)).mono hIcc
                  have hdiff : DifferentiableOn ℝ (fun w => R (p + 1 - 1) 1 w) (Set.Ioo x z) := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    exact (hR_has_one (m := p + 1 - 1) hm hct hmem).differentiableAt.differentiableWithinAt
                  have hder : ∀ c ∈ Set.Ioo x z,
                      |deriv (fun w => R (p + 1 - 1) 1 w) c| ≤ C := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    have hd := (hR_has_one (m := p + 1 - 1) hm hct hmem).deriv
                    rw [hd, show p + 1 - 1 + 1 = p + 1 by omega]
                    exact hC_abs c hct
                  have hb := slope_bound hlt hcont hdiff hder
                  simpa [hR_self] using hb
            · intro z hz
              have hk2 : 2 ≤ k + 1 := by omega
              have hm : p + 1 - (k + 1) < p + 1 := by omega
              by_cases hzx : z = x
              · subst z
                simp [hR_self]
              · rcases lt_or_gt_of_ne hzx with hlt | hlt
                · have hIcc : Set.Icc z x ⊆ t := hseg_t hz hxt (le_of_lt hlt)
                  have hcont : ContinuousOn (fun w => R (p + 1 - (k + 1)) (k + 1) w)
                      (Set.Icc z x) :=
                    (hR_cont (m := p + 1 - (k + 1)) (k := k + 1) (by omega)).mono hIcc
                  have hdiff : DifferentiableOn ℝ
                      (fun w => R (p + 1 - (k + 1)) (k + 1) w) (Set.Ioo z x) := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    exact (hR_has (m := p + 1 - (k + 1)) (k := k + 1) hk2 hm hct hmem).differentiableAt.differentiableWithinAt
                  have hder : ∀ c ∈ Set.Ioo z x,
                      |deriv (fun w => R (p + 1 - (k + 1)) (k + 1) w) c| ≤
                        C * |z - x| ^ k := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    have hd := (hR_has (m := p + 1 - (k + 1)) (k := k + 1) hk2 hm hct hmem).deriv
                    rw [hd, show p + 1 - (k + 1) + 1 = p + 1 - k by omega,
                      show k + 1 - 1 = k by omega]
                    have hIH := ih hkpos (by omega) c hct
                    have hle_cx : |c - x| ≤ |z - x| := by
                      rw [abs_sub_comm c x, abs_sub_comm z x,
                        abs_of_pos (by linarith [hc.2]), abs_of_pos (by linarith [hlt])]
                      linarith [hc.1]
                    have hpow := pow_le_pow_left₀ (abs_nonneg (c - x)) hle_cx k
                    exact hIH.trans (mul_le_mul_of_nonneg_left hpow hC_nonneg)
                  have hb := slope_bound hlt hcont hdiff hder
                  have hpow_succ : (C * |z - x| ^ k) * |x - z| =
                      C * |z - x| ^ (k + 1) := by
                    rw [abs_sub_comm x z, pow_succ]
                    ring
                  rw [hpow_succ] at hb
                  simpa [hR_self] using hb
                · have hIcc : Set.Icc x z ⊆ t := hseg_t hxt hz (le_of_lt hlt)
                  have hcont : ContinuousOn (fun w => R (p + 1 - (k + 1)) (k + 1) w)
                      (Set.Icc x z) :=
                    (hR_cont (m := p + 1 - (k + 1)) (k := k + 1) (by omega)).mono hIcc
                  have hdiff : DifferentiableOn ℝ
                      (fun w => R (p + 1 - (k + 1)) (k + 1) w) (Set.Ioo x z) := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    exact (hR_has (m := p + 1 - (k + 1)) (k := k + 1) hk2 hm hct hmem).differentiableAt.differentiableWithinAt
                  have hder : ∀ c ∈ Set.Ioo x z,
                      |deriv (fun w => R (p + 1 - (k + 1)) (k + 1) w) c| ≤
                        C * |z - x| ^ k := by
                    intro c hc
                    have hct : c ∈ t := hIcc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
                    have hmem : t ∈ nhds c := hmem_of_between hlt hIcc hc
                    have hd := (hR_has (m := p + 1 - (k + 1)) (k := k + 1) hk2 hm hct hmem).deriv
                    rw [hd, show p + 1 - (k + 1) + 1 = p + 1 - k by omega,
                      show k + 1 - 1 = k by omega]
                    have hIH := ih hkpos (by omega) c hct
                    have hle_cx : |c - x| ≤ |z - x| := by
                      rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith [hlt])]
                      linarith [hc.2]
                    have hpow := pow_le_pow_left₀ (abs_nonneg (c - x)) hle_cx k
                    exact hIH.trans (mul_le_mul_of_nonneg_left hpow hC_nonneg)
                  have hb := slope_bound hlt hcont hdiff hder
                  have hpow_succ : (C * |z - x| ^ k) * |z - x| =
                      C * |z - x| ^ (k + 1) := by
                    rw [pow_succ]
                    ring
                  rw [hpow_succ] at hb
                  simpa [hR_self] using hb
        intro z hz
        have hb := hInd (p + 1) (by omega) le_rfl z hz
        have hN : p + 1 - (p + 1) = 0 := by omega
        have hR0 : R 0 (p + 1) z = F z - ∑ l ∈ Finset.range (p + 1),
            (z - x) ^ l * (iteratedDerivWithin l F t x / (Nat.factorial l : ℝ)) := by
          simp only [R]
          have hD0 : D 0 = F := by
            funext w
            rfl
          rw [hD0, show p + 1 - 1 = p by omega, taylor_within_apply]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [smul_eq_mul, div_eq_mul_inv]
          ring
        rw [hN] at hb
        rw [hR0] at hb
        have hA_bound : C * |z - x| ^ (p + 1) ≤ A * |z - x| ^ (p + 1) :=
          mul_le_mul_of_nonneg_right hC_le_A (pow_nonneg (abs_nonneg _) _)
        exact hb.trans hA_bound
      refine ⟨δ / 2, hhalf, A, hApos, ?_⟩
      intro y hyS hyr
      have hyt : y ∈ t := by
        refine ⟨hyS, ?_⟩
        constructor <;> linarith [abs_lt.mp hyr]
      have hsum_eq : (∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * (iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))) =
          (∑ l ∈ Finset.range (p + 1),
            (y - x) ^ l * (iteratedDerivWithin l F t x / (Nat.factorial l : ℝ))) := by
        refine Finset.sum_congr rfl ?_
        intro l hl
        rw [hD_eq l]
      rw [hsum_eq]
      exact hbound_t y hyt
    · refine ⟨δ / 2, hhalf, 1, zero_lt_one, ?_⟩
      intro y hyS hyr
      have hyt : y ∈ t := by
        refine ⟨hyS, ?_⟩
        constructor <;> linarith [abs_lt.mp hyr]
      have hyx : y = x := by
        by_contra hne
        exact hother ⟨y, hyt, hne⟩
      subst y
      have hsum : (∑ l ∈ Finset.range (p + 1),
          (x - x) ^ l * (iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))) = F x := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro l hl hne
          have hlpos : 0 < l := Nat.pos_of_ne_zero hne
          simp [zero_pow hlpos.ne']
        · intro h0
          simp at h0
      rw [hsum]
      simp
  have hLocalMass : ∃ r0 : ℝ, 0 < r0 ∧ ∃ L : ℝ, 0 < L ∧ ∀ z : ℝ, |z - x| < r0 →
      |F z - F x| ≤ L * |z - x| := by
    have hF_apply : ∀ y : ℝ, F y = (ν (Set.Iic y)).toReal := by
      intro y
      rfl
    obtain ⟨rT, hrTpos, A, hApos, hTay⟩ := hTaylor
    let d : ℕ → ℝ := fun l => iteratedDerivWithin l F S x / (Nat.factorial l : ℝ)
    let G : ℝ := ∑ l ∈ Finset.range p, |d (l + 1)|
    let B : ℝ := G + A
    let L : ℝ := max B 1
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hS_lip : ∀ y ∈ S, |y - x| < min rT 1 → |F y - F x| ≤ L * |y - x| := by
      intro y hyS hyr
      have hyrT : |y - x| < rT := lt_of_lt_of_le hyr (min_le_left _ _)
      have hy1 : |y - x| < 1 := lt_of_lt_of_le hyr (min_le_right _ _)
      have hpow_le : ∀ n : ℕ, 1 ≤ n → |y - x| ^ n ≤ |y - x| := by
        intro n hn
        have ht0 : 0 ≤ |y - x| := abs_nonneg _
        have hpow1 : |y - x| ^ (n - 1) ≤ 1 := pow_le_one₀ ht0 (le_of_lt hy1)
        calc
          |y - x| ^ n = |y - x| ^ (n - 1) * |y - x| := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          _ ≤ 1 * |y - x| := mul_le_mul_of_nonneg_right hpow1 ht0
          _ = |y - x| := one_mul _
      have hsum0 : (∑ l ∈ Finset.range (p + 1), (y - x) ^ l * d l) =
          F x + ∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1) := by
        rw [Finset.sum_range_succ']
        simp [d]
        exact add_comm _ _
      have hdecomp : F y - F x =
          (F y - ∑ l ∈ Finset.range (p + 1), (y - x) ^ l * d l) +
            ∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1) := by
        rw [hsum0]
        ring
      have hrest_bound : |∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1)| ≤
          |y - x| * G := by
        calc
          |∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1)|
              ≤ ∑ l ∈ Finset.range p, |(y - x) ^ (l + 1) * d (l + 1)| := by
                exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l ∈ Finset.range p, |y - x| ^ (l + 1) * |d (l + 1)| := by
                simp [abs_mul, abs_pow]
          _ ≤ ∑ l ∈ Finset.range p, |y - x| * |d (l + 1)| := by
                refine Finset.sum_le_sum ?_
                intro l hl
                exact mul_le_mul_of_nonneg_right (hpow_le (l + 1) (Nat.succ_pos l)) (abs_nonneg _)
          _ = |y - x| * G := by
                rw [Finset.mul_sum]
      have hA_le : A * |y - x| ^ (p + 1) ≤ A * |y - x| :=
        mul_le_mul_of_nonneg_left (hpow_le (p + 1) (by omega)) (le_of_lt hApos)
      have ht := hTay y hyS hyrT
      calc
        |F y - F x| = |(F y - ∑ l ∈ Finset.range (p + 1), (y - x) ^ l * d l) +
            ∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1)| := by rw [hdecomp]
        _ ≤ |F y - ∑ l ∈ Finset.range (p + 1), (y - x) ^ l * d l| +
            |∑ l ∈ Finset.range p, (y - x) ^ (l + 1) * d (l + 1)| := abs_add_le _ _
        _ ≤ A * |y - x| ^ (p + 1) + |y - x| * G := add_le_add ht hrest_bound
        _ ≤ A * |y - x| + |y - x| * G := add_le_add hA_le le_rfl
        _ = B * |y - x| := by
              simp [B]
              ring
        _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hνSc : ν Sᶜ = 0 := by
      exact MeasureTheory.ae_iff.mp (MeasureTheory.Measure.support_mem_ae (μ := ν))
    have hFcontF : Continuous F := hF_cont
    have hNoAtom : ∀ y : ℝ, ν {y} = 0 := by
      intro y
      have hreal : (ν {y}).toReal = 0 := by
        apply le_antisymm _ ENNReal.toReal_nonneg
        refine le_of_forall_pos_le_add ?_
        intro ε hε
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
          (hFcontF.continuousAt (x := y)) ε hε
        let t : ℝ := y - δ / 2
        have ht_lt : t < y := by
          dsimp [t]
          linarith
        have hdist : dist t y < δ := by
          rw [Real.dist_eq, show t - y = -(δ / 2) by dsimp [t]; ring,
            abs_neg, abs_of_pos (half_pos hδpos)]
          linarith
        have hclose : |F t - F y| < ε := by
          have hh := hδ hdist
          rwa [Real.dist_eq] at hh
        have hIic_union : Set.Iic y = Set.Iic t ∪ Set.Ioc t y := by
          ext u
          constructor
          · intro hu
            by_cases hut : u ≤ t
            · exact Or.inl hut
            · exact Or.inr ⟨lt_of_not_ge hut, hu⟩
          · intro hu
            rcases hu with hu | hu
            · exact le_trans hu (le_of_lt ht_lt)
            · exact hu.2
        have hUnion : ν (Set.Iic y) = ν (Set.Iic t) + ν (Set.Ioc t y) := by
          rw [hIic_union]
          exact measure_union (by
            rw [Set.disjoint_left]
            intro u hu1 hu2
            exact not_lt_of_ge hu1 hu2.1) measurableSet_Ioc
        have hUnionR := congrArg ENNReal.toReal hUnion
        rw [ENNReal.toReal_add (measure_ne_top ν (Set.Iic t))
            (measure_ne_top ν (Set.Ioc t y)), ← hF_apply y, ← hF_apply t] at hUnionR
        have hIocR : (ν (Set.Ioc t y)).toReal = F y - F t := by
          linarith
        have hsingle_le : ν {y} ≤ ν (Set.Ioc t y) := by
          refine measure_mono ?_
          intro u hu
          have huy : u = y := by simpa using hu
          rw [huy]
          exact ⟨ht_lt, le_rfl⟩
        have hcalc : (ν {y}).toReal < ε := by
          calc
            (ν {y}).toReal ≤ (ν (Set.Ioc t y)).toReal :=
              ENNReal.toReal_mono (measure_ne_top ν (Set.Ioc t y)) hsingle_le
            _ = F y - F t := hIocR
            _ ≤ |F y - F t| := le_abs_self _
            _ = |F t - F y| := by rw [abs_sub_comm]
            _ < ε := hclose
        simpa using (le_of_lt hcalc)
      have hfin : ν {y} ≠ ⊤ := measure_ne_top ν {y}
      exact ((ENNReal.toReal_eq_zero_iff (ν {y})).mp hreal).resolve_right hfin
    refine ⟨min rT 1, lt_min hrTpos zero_lt_one, L, hLpos, ?_⟩
    intro z hzr
    by_cases hzS : z ∈ S
    · exact hS_lip z hzS hzr
    · by_cases hzx_eq : z = x
      · subst z
        exact hS_lip x hx_support hzr
      · rcases lt_or_gt_of_ne hzx_eq with hzlt | hzgt
        · have hcomp : IsCompact (S ∩ Set.Icc z x) :=
            (isCompact_Icc (a := z) (b := x)).inter_left hS_closed
          have hne : (S ∩ Set.Icc z x).Nonempty :=
            ⟨x, hx_support, le_of_lt hzlt, le_rfl⟩
          obtain ⟨a, haA, ha_max⟩ := hcomp.exists_isMaxOn hne
            (f := fun y : ℝ => -y) continuous_neg.continuousOn
          have haS : a ∈ S := haA.1
          have hza : z ≤ a := haA.2.1
          have hax : a ≤ x := haA.2.2
          have ha_ne_z : a ≠ z := by
            intro h
            apply hzS
            rw [← h]
            exact haS
          have hlt_za : z < a := lt_of_le_of_ne hza (Ne.symm ha_ne_z)
          have hdiff_sub : Set.Iic a \ Set.Iic z ⊆ Sᶜ ∪ {a} := by
            intro y hy
            by_cases hyS : y ∈ S
            · right
              have hzy : z ≤ y := le_of_lt (lt_of_not_ge hy.2)
              have hyA : y ∈ S ∩ Set.Icc z x :=
                ⟨hyS, hzy, le_trans hy.1 hax⟩
              have hay : a ≤ y := by
                have hneg := ha_max hyA
                simpa using hneg
              have hya : y = a := le_antisymm hy.1 hay
              simpa [hya]
            · exact Or.inl hyS
          have hnull_union : ν (Sᶜ ∪ {a}) = 0 := by
            apply le_antisymm _ (zero_le _)
            calc
              ν (Sᶜ ∪ {a}) ≤ ν Sᶜ + ν {a} := measure_union_le _ _
              _ = 0 := by rw [hνSc, hNoAtom a, add_zero]
          have hdiff_null : ν (Set.Iic a \ Set.Iic z) = 0 :=
            measure_mono_null hdiff_sub hnull_union
          have hmeasure_eq : ν (Set.Iic a) = ν (Set.Iic z) := by
            have h := measure_diff_null (μ := ν) (s := Set.Iic a)
              (t := Set.Iic a \ Set.Iic z) hdiff_null
            have hset : Set.Iic a \ (Set.Iic a \ Set.Iic z) = Set.Iic z := by
              ext y
              simp only [Set.mem_diff, Set.mem_Iic]
              constructor
              · intro hy
                by_contra hyz
                exact hy.2 ⟨hy.1, hyz⟩
              · intro hyz
                exact ⟨le_trans hyz (le_of_lt hlt_za),
                  fun h => h.2 hyz⟩
            rw [hset] at h
            exact h.symm
          have hFa_eq : F a = F z := by
            rw [hF_apply a, hF_apply z, hmeasure_eq]
          have har : |a - x| < min rT 1 := by
            have h1 : |a - x| = x - a := by
              rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ x - a by linarith [hax])]
            have h2 : |z - x| = x - z := by
              rw [abs_sub_comm, abs_of_pos (show 0 < x - z by linarith [hzlt])]
            rw [h2] at hzr
            rw [h1]
            exact lt_of_le_of_lt (show x - a ≤ x - z by linarith [hza]) hzr
          have hlip := hS_lip a haS har
          have habs_le : |a - x| ≤ |z - x| := by
            have h1 : |a - x| = x - a := by
              rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ x - a by linarith [hax])]
            have h2 : |z - x| = x - z := by
              rw [abs_sub_comm, abs_of_pos (show 0 < x - z by linarith [hzlt])]
            rw [h1, h2]
            linarith [hza]
          calc
            |F z - F x| = |F a - F x| := by rw [hFa_eq]
            _ ≤ L * |a - x| := hlip
            _ ≤ L * |z - x| := mul_le_mul_of_nonneg_left habs_le (le_of_lt hLpos)
        · have hcomp : IsCompact (S ∩ Set.Icc x z) :=
            (isCompact_Icc (a := x) (b := z)).inter_left hS_closed
          have hne : (S ∩ Set.Icc x z).Nonempty :=
            ⟨x, hx_support, le_rfl, le_of_lt hzgt⟩
          obtain ⟨a, haA, ha_max⟩ := hcomp.exists_isMaxOn hne
            (f := id) (continuous_id.continuousOn)
          have haS : a ∈ S := haA.1
          have hxa : x ≤ a := haA.2.1
          have haz : a ≤ z := haA.2.2
          have hdiff_sub : Set.Iic z \ Set.Iic a ⊆ Sᶜ := by
            intro y hy
            intro hyS
            have hay : a < y := lt_of_not_ge hy.2
            have hyA : y ∈ S ∩ Set.Icc x z :=
              ⟨hyS, le_trans hxa (le_of_lt hay), hy.1⟩
            have hya : y ≤ a := ha_max hyA
            exact not_lt_of_ge hya hay
          have hdiff_null : ν (Set.Iic z \ Set.Iic a) = 0 :=
            measure_mono_null hdiff_sub hνSc
          have hmeasure_eq : ν (Set.Iic z) = ν (Set.Iic a) := by
            have h := measure_diff_null (μ := ν) (s := Set.Iic z)
              (t := Set.Iic z \ Set.Iic a) hdiff_null
            have hset : Set.Iic z \ (Set.Iic z \ Set.Iic a) = Set.Iic a := by
              ext y
              simp only [Set.mem_diff, Set.mem_Iic]
              constructor
              · intro hy
                by_contra hya
                exact hy.2 ⟨hy.1, hya⟩
              · intro hya
                exact ⟨le_trans hya haz, fun h => h.2 hya⟩
            rw [hset] at h
            exact h.symm
          have hFa_eq : F z = F a := by
            rw [hF_apply z, hF_apply a, hmeasure_eq]
          have har : |a - x| < min rT 1 := by
            have h1 : |a - x| = a - x :=
              abs_of_nonneg (show 0 ≤ a - x by linarith [hxa])
            have h2 : |z - x| = z - x :=
              abs_of_pos (show 0 < z - x by linarith [hzgt])
            rw [h2] at hzr
            rw [h1]
            exact lt_of_le_of_lt (show a - x ≤ z - x by linarith [haz]) hzr
          have hlip := hS_lip a haS har
          have habs_le : |a - x| ≤ |z - x| := by
            have h1 : |a - x| = a - x :=
              abs_of_nonneg (show 0 ≤ a - x by linarith [hxa])
            have h2 : |z - x| = z - x :=
              abs_of_pos (show 0 < z - x by linarith [hzgt])
            rw [h1, h2]
            linarith [haz]
          calc
            |F z - F x| = |F a - F x| := by rw [hFa_eq]
            _ ≤ L * |a - x| := hlip
            _ ≤ L * |z - x| := mul_le_mul_of_nonneg_left habs_le (le_of_lt hLpos)
  obtain ⟨M, hMpos, hKM⟩ := hK_bound
  obtain ⟨rT, hrTpos, A, hApos, hTay⟩ := hTaylor
  obtain ⟨r0, hr0pos, L, hLpos, hLoc⟩ := hLocalMass
  let ρ : ℝ := min rT r0
  have hρpos : 0 < ρ := lt_min hrTpos hr0pos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_zero ρ hρpos
  let C : ℝ := 2 * L * (A * M) ^ 2
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hK_meas : Measurable K := by
    apply measurable_of_isOpen
    intro O hO
    let S1 : Set ℝ := Set.Icc (-1 : ℝ) 1
    have hcont_restrict : Continuous (S1.restrict K) :=
      continuousOn_iff_continuous_restrict.mp hK_cont
    have hpre_open : IsOpen (S1.restrict K ⁻¹' O) := hcont_restrict.isOpen_preimage O hO
    obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp hpre_open
    have hUmeas : MeasurableSet U := hUopen.measurableSet
    have hS1meas : MeasurableSet S1 := measurableSet_Icc
    by_cases h0 : (0 : ℝ) ∈ O
    · have heq : K ⁻¹' O = (S1 ∩ U) ∪ S1ᶜ := by
        ext u
        constructor
        · intro hu
          by_cases huS : u ∈ S1
          · left
            refine ⟨huS, ?_⟩
            have hsub : (⟨u, huS⟩ : ↥S1) ∈ Subtype.val ⁻¹' U := by
              rw [hUeq]
              exact hu
            exact hsub
          · exact Or.inr huS
        · intro hu
          rcases hu with hu | hu
          · rcases hu with ⟨huS, huU⟩
            have hsub : (⟨u, huS⟩ : ↥S1) ∈ S1.restrict K ⁻¹' O := by
              rw [← hUeq]
              exact huU
            exact hsub
          · have hz : K u = 0 := (hKM u).2 hu
            change K u ∈ O
            rwa [hz]
      rw [heq]
      exact (hS1meas.inter hUmeas).union hS1meas.compl
    · have heq : K ⁻¹' O = S1 ∩ U := by
        ext u
        constructor
        · intro hu
          have huS : u ∈ S1 := by
            by_contra hnot
            have hz : K u = 0 := (hKM u).2 hnot
            change K u ∈ O at hu
            rw [hz] at hu
            exact h0 hu
          refine ⟨huS, ?_⟩
          have hsub : (⟨u, huS⟩ : ↥S1) ∈ Subtype.val ⁻¹' U := by
            rw [hUeq]
            exact hu
          exact hsub
        · intro hu
          rcases hu with ⟨huS, huU⟩
          have hsub : (⟨u, huS⟩ : ↥S1) ∈ S1.restrict K ⁻¹' O := by
            rw [← hUeq]
            exact huU
          exact hsub
      rw [heq]
      exact hS1meas.inter hUmeas
  refine ⟨C, hCpos, N, ?_⟩
  intro n hn k j
  have hhn_abs : |h n| < ρ := by
    simpa [Real.dist_eq] using hN n hn
  have hhn_rho : h n < ρ := by
    simpa [abs_of_pos (hh_pos n)] using hhn_abs
  have hhn_rT : h n < rT := lt_of_lt_of_le hhn_rho (min_le_left _ _)
  have hhn_r0 : h n < r0 := lt_of_lt_of_le hhn_rho (min_le_right _ _)
  set u : Ω → ℝ := fun ω => (X k ω - x) / h n with hu_def
  set T : Ω → ℝ := fun ω =>
    (u ω) ^ (j : ℕ) *
      (F (X k ω) - ∑ l ∈ Finset.range (p + 1),
        (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))) *
      K (u ω) with hT_def
  change Integrable T μ ∧ ∫ ω : Ω, |T ω| ^ 2 ∂μ ≤ C * (h n) ^ (2 * p + 3)
  have hTransform_cont : Continuous (fun y : ℝ => (y - x) / h n) := by continuity
  have hu_meas : Measurable u := by
    simpa [u] using hTransform_cont.measurable.comp (hX_meas k)
  have hT_meas : Measurable T := by
    simp only [T]
    fun_prop
  have hA_set_eq : {ω : Ω | |X k ω - x| ≤ h n} =
      (X k) ⁻¹' (Set.Icc (x - h n) (x + h n)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hA_meas : MeasurableSet ({ω : Ω | |X k ω - x| ≤ h n} : Set Ω) := by
    rw [hA_set_eq]
    exact (hX_meas k) measurableSet_Icc
  have hBandBound : μ.real {ω : Ω | |X k ω - x| ≤ h n} ≤ 2 * L * h n := by
    apply le_of_forall_pos_le_add
    intro η hη
    let ε : ℝ := min (η / (4 * L)) ((r0 - h n) / 2)
    have h4Lpos : 0 < 4 * L := by linarith [hLpos]
    have hr0hpos : 0 < r0 - h n := by linarith [hhn_r0]
    have hεpos : 0 < ε := lt_min (by positivity) (by linarith)
    have hε_le1 : ε ≤ η / (4 * L) := min_le_left _ _
    have hε_le2 : ε ≤ (r0 - h n) / 2 := min_le_right _ _
    have hhε_lt : h n + ε < r0 := by linarith
    let a : ℝ := x - (h n + ε)
    let b : ℝ := x + (h n + ε)
    have hab : a ≤ b := by
      dsimp [a, b]
      linarith [hh_pos n, hεpos]
    have ha_abs : |a - x| = h n + ε := by
      dsimp [a]
      rw [show x - (h n + ε) - x = -(h n + ε) by ring, abs_neg,
        abs_of_pos (by linarith [hh_pos n, hεpos])]
    have hb_abs : |b - x| = h n + ε := by
      dsimp [b]
      rw [show x + (h n + ε) - x = h n + ε by ring,
        abs_of_pos (by linarith [hh_pos n, hεpos])]
    have hFa := hLoc a (by rw [ha_abs]; exact hhε_lt)
    have hFb := hLoc b (by rw [hb_abs]; exact hhε_lt)
    have hFa_abs : |F a - F x| ≤ L * (h n + ε) := by
      simpa [ha_abs] using hFa
    have hFb_abs : |F b - F x| ≤ L * (h n + ε) := by
      simpa [hb_abs] using hFb
    have hpre := ((hX_law k).measurePreserving (hX_meas k)).measure_preimage
      (s := Set.Icc (x - h n) (x + h n)) measurableSet_Icc.nullMeasurableSet
    have hmu_eq : μ {ω : Ω | |X k ω - x| ≤ h n} =
        ν (Set.Icc (x - h n) (x + h n)) := by
      rw [hA_set_eq]
      exact hpre
    have hsubset1 : Set.Icc (x - h n) (x + h n) ⊆ Set.Ioo a b := by
      intro y hy
      have hy1 : x - h n ≤ y := hy.1
      have hy2 : y ≤ x + h n := hy.2
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hsubset2 : Set.Ioo a b ⊆ Set.Ioc a b := by
      intro y hy
      exact ⟨hy.1, le_of_lt hy.2⟩
    have hIoc_real : (ν (Set.Ioc a b)).toReal = F b - F a := by
      have hunion_set : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
        ext y
        constructor
        · intro hy
          by_cases hya : y ≤ a
          · exact Or.inl hya
          · exact Or.inr ⟨lt_of_not_ge hya, hy⟩
        · intro hy
          rcases hy with hy | hy
          · change y ≤ a at hy
            exact le_trans hy hab
          · exact hy.2
      have hunion : ν (Set.Iic b) = ν (Set.Iic a) + ν (Set.Ioc a b) := by
        rw [hunion_set]
        exact measure_union (by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          exact not_lt_of_ge hy1 hy2.1) measurableSet_Ioc
      have hto := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_add (measure_ne_top ν (Set.Iic a))
          (measure_ne_top ν (Set.Ioc a b)), ← hF_apply_root b, ← hF_apply_root a] at hto
      linarith
    have hto1 : (ν (Set.Icc (x - h n) (x + h n))).toReal ≤
        (ν (Set.Ioo a b)).toReal := by
      exact ENNReal.toReal_mono (measure_ne_top ν (Set.Ioo a b))
        (measure_mono hsubset1)
    have hto2 : (ν (Set.Ioo a b)).toReal ≤ (ν (Set.Ioc a b)).toReal := by
      exact ENNReal.toReal_mono (measure_ne_top ν (Set.Ioc a b))
        (measure_mono hsubset2)
    have hdiff_bound : |F b - F a| ≤ 2 * L * (h n + ε) := by
      calc
        |F b - F a| = |(F b - F x) + (F x - F a)| := by ring_nf
        _ ≤ |F b - F x| + |F x - F a| := abs_add_le _ _
        _ = |F b - F x| + |F a - F x| := by rw [abs_sub_comm (F x) (F a)]
        _ ≤ L * (h n + ε) + L * (h n + ε) := add_le_add hFb_abs hFa_abs
        _ = 2 * L * (h n + ε) := by ring
    have h2Leps : 2 * L * ε ≤ η / 2 := by
      have h1 : 2 * L * ε ≤ 2 * L * (η / (4 * L)) :=
        mul_le_mul_of_nonneg_left hε_le1 (by linarith [hLpos])
      have h2 : 2 * L * (η / (4 * L)) = η / 2 := by
        field_simp [ne_of_gt hLpos]
        norm_num
      rwa [h2] at h1
    calc
      μ.real {ω : Ω | |X k ω - x| ≤ h n}
          = (μ {ω : Ω | |X k ω - x| ≤ h n}).toReal := by rw [measureReal_def]
      _ = (ν (Set.Icc (x - h n) (x + h n))).toReal := by rw [hmu_eq]
      _ ≤ (ν (Set.Ioo a b)).toReal := hto1
      _ ≤ (ν (Set.Ioc a b)).toReal := hto2
      _ = F b - F a := hIoc_real
      _ ≤ |F b - F a| := le_abs_self _
      _ ≤ 2 * L * (h n + ε) := hdiff_bound
      _ = 2 * L * h n + 2 * L * ε := by ring
      _ ≤ 2 * L * h n + η := by linarith
  have hX_ae : ∀ᵐ ω ∂μ, X k ω ∈ S := by
    rw [MeasureTheory.ae_iff]
    have hmeas : MeasurableSet {ω : Ω | X k ω ∈ S} :=
      (hX_meas k) hS_closed.measurableSet
    have hcompl := measure_compl hmeas (measure_ne_top μ {ω : Ω | X k ω ∈ S})
    simpa [hXS k] using hcompl
  have hT_zero_out : ∀ ω : Ω, h n < |X k ω - x| → T ω = 0 := by
    intro ω hgt
    have hu_not : ¬ |u ω| ≤ 1 := by
      intro hule
      have h1 : |(X k ω - x) / h n| ≤ 1 := by
        simpa [u] using hule
      rw [abs_div, abs_of_pos (hh_pos n)] at h1
      have h2 : |X k ω - x| ≤ h n := (div_le_one (hh_pos n)).mp h1
      linarith
    have hu_gt : 1 < |u ω| := lt_of_not_ge hu_not
    have hu_notIcc : u ω ∉ Set.Icc (-1 : ℝ) 1 := by
      intro hmem
      have : |u ω| ≤ 1 := abs_le.mpr hmem
      linarith
    have hkz : K (u ω) = 0 := (hKM (u ω)).2 hu_notIcc
    rw [hT_def]
    dsimp only
    rw [hkz, mul_zero]
  let B0 : ℝ := A * M * (h n) ^ (p + 1)
  have hB0_nonneg : 0 ≤ B0 := by
    dsimp [B0]
    exact mul_nonneg (mul_nonneg (le_of_lt hApos) (le_of_lt hMpos))
      (pow_nonneg (le_of_lt (hh_pos n)) _)
  have hpoint : ∀ᵐ ω ∂μ, |T ω| ≤ B0 := by
    filter_upwards [hX_ae] with ω hωS
    by_cases hband : |X k ω - x| ≤ h n
    · have hyr : |X k ω - x| < rT := lt_of_le_of_lt hband hhn_rT
      have hsum_cancel : (∑ l ∈ Finset.range (p + 1),
          (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))) =
          ∑ l ∈ Finset.range (p + 1),
            (X k ω - x) ^ l * (iteratedDerivWithin l F S x / (Nat.factorial l : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro l hl
        have hhn : h n ≠ 0 := ne_of_gt (hh_pos n)
        have huω : u ω = (X k ω - x) / h n := rfl
        rw [huω, div_pow]
        field_simp [pow_ne_zero l hhn]
      have hrem : |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
          (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| ≤
          A * |X k ω - x| ^ (p + 1) := by
        rw [hsum_cancel]
        exact hTay (X k ω) hωS hyr
      have hpow_rem : |X k ω - x| ^ (p + 1) ≤ (h n) ^ (p + 1) := by
        have hle : |X k ω - x| ≤ |h n| := by
          simpa [abs_of_pos (hh_pos n)] using hband
        simpa [abs_of_pos (hh_pos n)] using
          pow_le_pow_left₀ (abs_nonneg _) hle (p + 1)
      have hrem_le : |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
          (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| ≤
          A * (h n) ^ (p + 1) :=
        hrem.trans (mul_le_mul_of_nonneg_left hpow_rem (le_of_lt hApos))
      have hu_le1 : |u ω| ≤ 1 := by
        have huω : u ω = (X k ω - x) / h n := rfl
        rw [huω, abs_div, abs_of_pos (hh_pos n)]
        exact (div_le_one (hh_pos n)).mpr hband
      have hpuj : |u ω| ^ (j : ℕ) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) hu_le1
      have hK_le : |K (u ω)| ≤ M := (hKM (u ω)).1
      have hT_abs_eq : |T ω| =
          |u ω| ^ (j : ℕ) *
            |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
              (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| *
            |K (u ω)| := by
        rw [hT_def]
        dsimp only
        rw [abs_mul, abs_mul, abs_pow]
      have hstep : |u ω| ^ (j : ℕ) *
            |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
              (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| ≤
          1 * (A * (h n) ^ (p + 1)) :=
        mul_le_mul hpuj hrem_le (abs_nonneg _) zero_le_one
      have hprod : |u ω| ^ (j : ℕ) *
            |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
              (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| *
            |K (u ω)| ≤ (1 * (A * (h n) ^ (p + 1))) * M := by
        refine mul_le_mul hstep hK_le (abs_nonneg _) ?_
        exact mul_nonneg zero_le_one
          (mul_nonneg (le_of_lt hApos) (pow_nonneg (le_of_lt (hh_pos n)) _))
      calc
        |T ω| = |u ω| ^ (j : ℕ) *
              |F (X k ω) - ∑ l ∈ Finset.range (p + 1),
                (u ω) ^ l * ((h n) ^ l * iteratedDerivWithin l F S x / (Nat.factorial l : ℝ))| *
              |K (u ω)| := hT_abs_eq
        _ ≤ (1 * (A * (h n) ^ (p + 1))) * M := hprod
        _ = B0 := by
          dsimp [B0]
          ring
    · have hgt : h n < |X k ω - x| := lt_of_not_ge hband
      rw [hT_zero_out ω hgt, abs_zero]
      exact hB0_nonneg
  have hIntT : Integrable T μ := by
    refine Integrable.of_bound hT_meas.aestronglyMeasurable B0 ?_
    filter_upwards [hpoint] with ω hω
    simpa [Real.norm_eq_abs] using hω
  let Aev : Set Ω := {ω : Ω | |X k ω - x| ≤ h n}
  let g : Ω → ℝ := Aev.indicator (fun _ => B0 ^ 2)
  have hdom : ∀ᵐ ω ∂μ, |T ω| ^ 2 ≤ g ω := by
    filter_upwards [hpoint] with ω hω
    by_cases hmem : |X k ω - x| ≤ h n
    · have hsq : |T ω| ^ 2 ≤ B0 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hω 2
      simpa [g, Aev, Set.indicator, hmem] using hsq
    · have hzero : T ω = 0 := hT_zero_out ω (lt_of_not_ge hmem)
      simp [g, Aev, Set.indicator, hmem, hzero]
  have hT2_meas : Measurable (fun ω : Ω => |T ω| ^ 2) := by
    have hcont : Continuous (fun y : ℝ => |y| ^ 2) := by continuity
    exact hcont.measurable.comp hT_meas
  have hg_int : Integrable g μ := by
    have hconst : Integrable (fun _ : Ω => B0 ^ 2) μ := integrable_const _
    simpa [g, Aev] using hconst.indicator hA_meas
  have hdom_norm : ∀ᵐ ω ∂μ, ‖(|T ω| ^ 2 : ℝ)‖ ≤ g ω := by
    filter_upwards [hdom] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|T ω|))] using hω
  have hT2_int : Integrable (fun ω : Ω => |T ω| ^ 2) μ :=
    hg_int.mono' hT2_meas.aestronglyMeasurable hdom_norm
  have hInt_le : ∫ ω : Ω, |T ω| ^ 2 ∂μ ≤ ∫ ω : Ω, g ω ∂μ :=
    integral_mono_ae hT2_int hg_int hdom
  have hInt_g : ∫ ω : Ω, g ω ∂μ = B0 ^ 2 * μ.real Aev := by
    calc
      ∫ ω : Ω, g ω ∂μ = ∫ ω : Ω, Aev.indicator (fun _ : Ω => B0 ^ 2) ω ∂μ := by
        simp [g]
      _ = ∫ ω : Ω in Aev, B0 ^ 2 ∂μ := by
        rw [MeasureTheory.integral_indicator hA_meas]
      _ = μ.real Aev • B0 ^ 2 := setIntegral_const (B0 ^ 2)
      _ = B0 ^ 2 * μ.real Aev := by
        rw [smul_eq_mul]
        ring
  have hInt_g_le : ∫ ω : Ω, g ω ∂μ ≤ B0 ^ 2 * (2 * L * h n) := by
    rw [hInt_g]
    simpa [Aev] using mul_le_mul_of_nonneg_left hBandBound (sq_nonneg B0)
  have hpow_mul : ((h n) ^ (p + 1)) ^ 2 = (h n) ^ (2 * p + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hB0sq : B0 ^ 2 = (A * M) ^ 2 * (h n) ^ (2 * p + 2) := by
    dsimp [B0]
    rw [mul_pow, hpow_mul]
  have hsuccpow : (h n) ^ (2 * p + 2) * h n = (h n) ^ (2 * p + 3) := by
    rw [← pow_succ]
  have hfinal_eq : B0 ^ 2 * (2 * L * h n) = C * (h n) ^ (2 * p + 3) := by
    calc
      B0 ^ 2 * (2 * L * h n)
          = ((A * M) ^ 2 * (h n) ^ (2 * p + 2)) * (2 * L * h n) := by rw [hB0sq]
      _ = (2 * L * (A * M) ^ 2) * ((h n) ^ (2 * p + 2) * h n) := by ring
      _ = (2 * L * (A * M) ^ 2) * (h n) ^ (2 * p + 3) := by rw [hsuccpow]
      _ = C * (h n) ^ (2 * p + 3) := by rfl
  constructor
  · exact hIntT
  · calc
      ∫ ω : Ω, |T ω| ^ 2 ∂μ ≤ ∫ ω : Ω, g ω ∂μ := hInt_le
      _ ≤ B0 ^ 2 * (2 * L * h n) := hInt_g_le
      _ = C * (h n) ^ (2 * p + 3) := hfinal_eq
  /- @proof-region region.target-node.session.190e5f0f7a0eadc4 end -/

end Statlib.Imported

