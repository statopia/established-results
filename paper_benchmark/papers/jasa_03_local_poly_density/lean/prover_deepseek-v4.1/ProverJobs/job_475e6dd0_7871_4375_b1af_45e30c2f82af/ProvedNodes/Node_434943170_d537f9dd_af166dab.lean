import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3229132710_f66b8a4d_d0aa4abf
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3888385615_ac85c47b_55f2a856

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
theorem smoothing_bias_l2_variance_bound_d537f9dd : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    (K : ℝ → ℝ) (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    let gamma : ℕ → ℕ → ℝ := fun n ℓ =>
      (h n) ^ ℓ * iteratedDerivWithin ℓ F (MeasureTheory.Measure.support ν) x /
        (Nat.factorial ℓ : ℝ)
    let u : ℕ → ℕ → Ω → ℝ := fun n k ω =>
      (X k ω - x) / h n
    let T : ℕ → ℕ → Ω → Fin (p + 1) → ℝ := fun n k ω j =>
      (u n k ω) ^ (j : ℕ) *
        (F (X k ω) -
          Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
            (u n k ω) ^ ℓ * gamma n ℓ)) *
        K (u n k ω)
    let Z : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω =>
      Finset.univ.sum (fun k : Fin n => T n (k : ℕ) ω)
    let M : ℕ → Fin (p + 1) → ℝ := fun n => ∫ ω, Z n ω ∂μ
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ ω, ‖Z n ω - M n‖ ^ 2 ∂μ) ≤
        C * (n : ℝ) * (h n) ^ (2 * p + 3) := by
  /- @proof-region region.target-node.session.281f108f82e242f9 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_law
    hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  dsimp only
  obtain ⟨C₁, hC₁pos, N₁, hsingle⟩ :=
    single_summand_l2_deviation_bound_v2_ac85c47b μ ν X p hp x hx_support
      h_support_smooth K h hX_meas hX_law hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  set T : ℕ → ℕ → Ω → Fin (p + 1) → ℝ := fun n k ω j =>
    let u : ℝ := (X k ω - x) / h n
    u ^ (j : ℕ) *
      (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
        ∑ l ∈ Finset.range (p + 1),
          u ^ l *
            ((h n) ^ l *
              iteratedDerivWithin l
                (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) x /
              (Nat.factorial l : ℝ))) *
        K u with hTdef
  have hK_meas : Measurable K := by
    have hpiece_meas : Measurable
        ((Set.Icc (-1 : ℝ) 1).piecewise K (fun _ : ℝ => (0 : ℝ))) := by
      exact hK_cont.measurable_piecewise
        (s := Set.Icc (-1 : ℝ) 1) (f := K) (g := fun _ : ℝ => (0 : ℝ))
        continuousOn_const measurableSet_Icc
    have hpiece : (Set.Icc (-1 : ℝ) 1).piecewise K (fun _ : ℝ => (0 : ℝ)) = K := by
      funext y
      by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.piecewise, hy]
      · have hsupp : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
          rw [← hK_support]
          exact subset_closure
        have hKy : K y = 0 := by
          by_contra hne
          exact hy (hsupp (by simpa [Function.mem_support] using hne))
        simp [Set.piecewise, hy, hKy]
    rwa [hpiece] at hpiece_meas
  have hF_meas : Measurable (Statlib.StatFoundation.Convergence.populationCDF ν) :=
    hF_cont.measurable
  have hT_meas : ∀ (n k : ℕ) (j : Fin (p + 1)),
      Measurable (fun ω : Ω => T n k ω j) := by
    intro n k j
    rw [hTdef]
    measurability
  have hsuppK : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [← hK_support]
    exact subset_closure
  have hK_bound : ∃ BK : ℝ, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |K y| ≤ BK := by
    obtain ⟨BK, hBK⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
        (f := K) hK_cont
    exact ⟨BK, fun y hy => by simpa [Real.norm_eq_abs] using hBK y hy⟩
  refine ⟨(((p + 1 : ℕ) : ℝ) ^ 2) * C₁, ?_, N₁, ?_⟩
  · positivity
  intro n hn
  obtain ⟨BK, hBK⟩ := hK_bound
  have hBK_nonneg : 0 ≤ BK := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    exact (abs_nonneg (K 0)).trans (hBK 0 h0)
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let gamma : ℕ → ℕ → ℝ := fun m l =>
    (h m) ^ l * iteratedDerivWithin l F (MeasureTheory.Measure.support ν) x /
      (Nat.factorial l : ℝ)
  obtain ⟨BF, hBF⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (x - h n) (x + h n))).exists_bound_of_continuousOn
      (f := F) hF_cont.continuousOn
  have hBF_abs : ∀ y ∈ Set.Icc (x - h n) (x + h n), |F y| ≤ BF := by
    intro y hy
    simpa [Real.norm_eq_abs] using hBF y hy
  have hxmem0 : x ∈ Set.Icc (x - h n) (x + h n) := by
    constructor <;> linarith [hh_pos n]
  have hBF_nonneg : 0 ≤ BF := (abs_nonneg (F x)).trans (hBF_abs x hxmem0)
  let gsum : ℝ := ∑ l ∈ Finset.range (p + 1), |gamma n l|
  have hgsum_nonneg : 0 ≤ gsum := by
    exact Finset.sum_nonneg (fun l hl => abs_nonneg (gamma n l))
  let B : ℝ := (BF + gsum) * BK
  have hB_nonneg : 0 ≤ B := mul_nonneg (add_nonneg hBF_nonneg hgsum_nonneg) hBK_nonneg
  have hcoord_bound : ∀ (k : ℕ) (j : Fin (p + 1)) (ω : Ω), |T n k ω j| ≤ B := by
    intro k j ω
    by_cases hu : |(X k ω - x) / h n| ≤ 1
    · let u : ℝ := (X k ω - x) / h n
      let S : ℝ := ∑ l ∈ Finset.range (p + 1), u ^ l * gamma n l
      have hu_le : |u| ≤ 1 := by simpa [u] using hu
      have hdiv : |X k ω - x| / h n ≤ 1 := by
        simpa [u, abs_div, abs_of_pos (hh_pos n)] using hu_le
      have hXle : |X k ω - x| ≤ h n := by
        simpa using (div_le_iff₀ (hh_pos n)).mp hdiv
      have hX_abs := abs_le.mp hXle
      have hXmem : X k ω ∈ Set.Icc (x - h n) (x + h n) :=
        ⟨by linarith [hX_abs.1], by linarith [hX_abs.2]⟩
      have hFle : |F (X k ω)| ≤ BF := hBF_abs (X k ω) hXmem
      have hKle : |K u| ≤ BK := hBK u (abs_le.mp hu_le)
      have huj : |u ^ (j : ℕ)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) hu_le
      have hSbound : |S| ≤ gsum := by
        have h := Finset.abs_sum_le_sum_abs (fun l => u ^ l * gamma n l)
          (Finset.range (p + 1))
        refine h.trans ?_
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_one₀ (abs_nonneg u) hu_le) (abs_nonneg (gamma n l))).trans_eq
            (one_mul _)
      have hFminusS : |F (X k ω) - S| ≤ BF + gsum := by
        have htri : |F (X k ω) - S| ≤ |F (X k ω)| + |S| :=
          abs_sub (F (X k ω)) S
        linarith
      have hTform : T n k ω j = u ^ (j : ℕ) * (F (X k ω) - S) * K u := by
        rw [hTdef]
      rw [hTform]
      rw [abs_mul, abs_mul]
      have hfirst : |u ^ (j : ℕ)| * |F (X k ω) - S| ≤ BF + gsum := by
        have h := mul_le_mul huj hFminusS (abs_nonneg (F (X k ω) - S)) zero_le_one
        simpa using h
      exact mul_le_mul hfirst hKle (abs_nonneg (K u))
        (add_nonneg hBF_nonneg hgsum_nonneg)
    · have hu1 : 1 < |(X k ω - x) / h n| := lt_of_not_ge hu
      have hunot : (X k ω - x) / h n ∉ Set.Icc (-1 : ℝ) 1 := by
        intro hm
        have h := abs_le.mpr hm
        linarith
      have hKzero : K ((X k ω - x) / h n) = 0 := by
        by_contra hne
        exact hunot (hsuppK (by simpa [Function.mem_support] using hne))
      rw [hTdef]
      simp [hKzero, hB_nonneg]
  have hTint_coord : ∀ (k : ℕ) (j : Fin (p + 1)),
      Integrable (fun ω : Ω => T n k ω j) μ := by
    intro k j
    refine Integrable.of_bound (hT_meas n k j).aestronglyMeasurable B ?_
    exact Filter.Eventually.of_forall (fun ω => by
      simpa [Real.norm_eq_abs] using hcoord_bound k j ω)
  have hT_bound_vec : ∀ (k : ℕ) (ω : Ω),
      ‖T n k ω‖ ≤ ((p + 1 : ℕ) : ℝ) * B := by
    intro k ω
    have hsum : ‖T n k ω‖ ≤ ∑ j : Fin (p + 1), B := by
      refine (Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs
        (p + 1) (T n k ω)).trans ?_
      exact Finset.sum_le_sum (fun j _ => hcoord_bound k j ω)
    simpa [Fintype.card_fin] using hsum
  have hTint_vec : ∀ k : ℕ, Integrable (fun ω : Ω => T n k ω) μ := by
    intro k
    have hmeas_vec : Measurable (fun ω : Ω => T n k ω) :=
      measurable_pi_iff.mpr (fun j => hT_meas n k j)
    refine Integrable.of_bound hmeas_vec.aestronglyMeasurable
      (((p + 1 : ℕ) : ℝ) * B) ?_
    exact Filter.Eventually.of_forall (fun ω => hT_bound_vec k ω)
  let m : Fin n → Fin (p + 1) → ℝ := fun k => ∫ ω, T n (k : ℕ) ω ∂μ
  have hMsum : (∫ ω, ∑ k : Fin n, T n (k : ℕ) ω ∂μ) = ∑ k : Fin n, m k := by
    simpa [m] using
      (MeasureTheory.integral_finset_sum (s := Finset.univ)
        (f := fun k : Fin n => fun ω : Ω => T n (k : ℕ) ω)
        (fun k _ => hTint_vec (k : ℕ)))
  have hm_coord : ∀ (k : Fin n) (j : Fin (p + 1)),
      m k j = ∫ ω, T n (k : ℕ) ω j ∂μ := by
    intro k j
    let L : (Fin (p + 1) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun v => v j
        map_add' := by intro u v; rfl
        map_smul' := by intro c u; rfl
        cont := continuous_apply j }
    exact (ContinuousLinearMap.integral_comp_comm L (hTint_vec (k : ℕ))).symm
  have hcross : ∀ (j : Fin (p + 1)) (k r : Fin n), k ≠ r →
      ∫ ω, (T n (k : ℕ) ω j - m k j) * (T n (r : ℕ) ω j - m r j) ∂μ = 0 := by
    intro j k r hkr
    let Φ : ℝ → ℝ := fun y =>
      let u : ℝ := (y - x) / h n
      u ^ (j : ℕ) *
        (Statlib.StatFoundation.Convergence.populationCDF ν y -
          ∑ l ∈ Finset.range (p + 1), u ^ l * gamma n l) *
        K u
    have hΦm : Measurable Φ := by
      dsimp [Φ]
      measurability
    have hkrNat : (k : ℕ) ≠ (r : ℕ) := fun h => hkr (Fin.ext h)
    have hfun_k : (fun ω : Ω => T n (k : ℕ) ω j - m k j) =
        (fun y : ℝ => Φ y - m k j) ∘ X (k : ℕ) := by
      funext ω
      rw [hTdef]
      rfl
    have hfun_r : (fun ω : Ω => T n (r : ℕ) ω j - m r j) =
        (fun y : ℝ => Φ y - m r j) ∘ X (r : ℕ) := by
      funext ω
      rw [hTdef]
      rfl
    have hindep_c :
        (fun ω : Ω => T n (k : ℕ) ω j - m k j) ⟂ᵢ[μ]
          (fun ω : Ω => T n (r : ℕ) ω j - m r j) := by
      rw [hfun_k, hfun_r]
      exact (hX_indep.indepFun hkrNat).comp
        (hΦm.sub measurable_const) (hΦm.sub measurable_const)
    have hmul := hindep_c.integral_mul_eq_mul_integral
      ((hT_meas n (k : ℕ) j).sub measurable_const).aestronglyMeasurable
      ((hT_meas n (r : ℕ) j).sub measurable_const).aestronglyMeasurable
    have hint_center : ∀ s : Fin n,
        ∫ ω, (T n (s : ℕ) ω j - m s j) ∂μ = 0 := by
      intro s
      rw [MeasureTheory.integral_sub (hTint_coord (s : ℕ) j) (integrable_const (m s j))]
      rw [MeasureTheory.integral_const]
      simp [hm_coord s j]
    have hmul' :
        ∫ ω, (T n (k : ℕ) ω j - m k j) * (T n (r : ℕ) ω j - m r j) ∂μ =
          (∫ ω, (T n (k : ℕ) ω j - m k j) ∂μ) *
            ∫ ω, (T n (r : ℕ) ω j - m r j) ∂μ := by
      simpa using hmul
    rw [hmul']
    simp [hint_center k, hint_center r]
  let Y : Fin n → Ω → Fin (p + 1) → ℝ :=
    fun k ω j => T n (k : ℕ) ω j - m k j
  have hY_coord_bound : ∀ (k : Fin n) (ω : Ω) (j : Fin (p + 1)),
      |Y k ω j| ≤ B + |m k j| := by
    intro k ω j
    calc
      |Y k ω j| = |T n (k : ℕ) ω j - m k j| := rfl
      _ ≤ |T n (k : ℕ) ω j| + |m k j| := abs_sub _ _
      _ ≤ B + |m k j| := by linarith [hcoord_bound (k : ℕ) j ω]
  have hY_meas : ∀ (k : Fin n) (j : Fin (p + 1)),
      Measurable (fun ω : Ω => Y k ω j) := by
    intro k j
    exact (hT_meas n (k : ℕ) j).sub measurable_const
  have hYint : ∀ (k : Fin n) (j : Fin (p + 1)),
      Integrable (fun ω : Ω => Y k ω j) μ := by
    intro k j
    exact (hTint_coord (k : ℕ) j).sub (integrable_const (m k j))
  have hYprod_int : ∀ (k r : Fin n) (j : Fin (p + 1)),
      Integrable (fun ω : Ω => Y k ω j * Y r ω j) μ := by
    intro k r j
    have hmeas : Measurable (fun ω : Ω => Y k ω j * Y r ω j) :=
      (hY_meas k j).mul (hY_meas r j)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((B + |m k j|) * (B + |m r j|)) ?_
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hY_coord_bound k ω j) (hY_coord_bound r ω j)
        (abs_nonneg (Y r ω j)) (add_nonneg hB_nonneg (abs_nonneg (m k j))))
  have hcoord_integral : ∀ j : Fin (p + 1),
      ∫ ω, (∑ k : Fin n, Y k ω j) ^ 2 ∂μ =
        ∑ k : Fin n, ∫ ω, (Y k ω j) ^ 2 ∂μ := by
    intro j
    calc
      ∫ ω, (∑ k : Fin n, Y k ω j) ^ 2 ∂μ
          = ∫ ω, ∑ k : Fin n, ∑ r : Fin n, Y k ω j * Y r ω j ∂μ := by
            congr 1
            funext ω
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ k : Fin n,
            ∫ ω, ∑ r : Fin n, Y k ω j * Y r ω j ∂μ := by
            exact MeasureTheory.integral_finset_sum (s := Finset.univ)
              (f := fun k : Fin n => fun ω : Ω =>
                ∑ r : Fin n, Y k ω j * Y r ω j)
              (fun k _ => MeasureTheory.integrable_finset_sum Finset.univ
                (fun r _ => hYprod_int k r j))
      _ = ∑ k : Fin n,
            ∑ r : Fin n, ∫ ω, Y k ω j * Y r ω j ∂μ := by
            apply Finset.sum_congr rfl
            intro k hk
            exact MeasureTheory.integral_finset_sum (s := Finset.univ)
              (f := fun r : Fin n => fun ω : Ω => Y k ω j * Y r ω j)
              (fun r _ => hYprod_int k r j)
      _ = ∑ k : Fin n, ∫ ω, (Y k ω j) ^ 2 ∂μ := by
            apply Finset.sum_congr rfl
            intro k hk
            have hdiag :
                (∑ r : Fin n, ∫ ω, Y k ω j * Y r ω j ∂μ) =
                  ∫ ω, Y k ω j * Y k ω j ∂μ := by
              refine Finset.sum_eq_single k ?_ ?_
              · intro r hr hne
                exact hcross j k r hne.symm
              · intro h
                exact (h (Finset.mem_univ k)).elim
            rw [hdiag]
            congr 1
            funext ω
            rw [sq]
  have hsumY : ∀ ω : Ω,
      (∑ k : Fin n, T n (k : ℕ) ω) - (∑ k : Fin n, m k) =
        ∑ k : Fin n, Y k ω := by
    intro ω
    funext j
    simp [Y, Finset.sum_apply]
  have htarget_eq :
      (∫ ω, ‖(∑ k : Fin n, T n (k : ℕ) ω) -
          (∫ ω' : Ω, ∑ k : Fin n, T n (k : ℕ) ω' ∂μ)‖ ^ 2 ∂μ) =
        ∫ ω, ‖∑ k : Fin n, Y k ω‖ ^ 2 ∂μ := by
    rw [hMsum]
    simp_rw [hsumY]
  let Cpi : ℝ := ((p + 1 : ℕ) : ℝ)
  have hCpi_nonneg : 0 ≤ Cpi := by
    dsimp [Cpi]
    positivity
  have hv_norm_bound : ∀ v : Fin (p + 1) → ℝ,
      ‖v‖ ^ 2 ≤ Cpi * ∑ j : Fin (p + 1), |v j| ^ 2 := by
    intro v
    have hl1 : ‖v‖ ≤ ∑ j : Fin (p + 1), |v j| :=
      Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs (p + 1) v
    have hsq1 : ‖v‖ ^ 2 ≤ (∑ j : Fin (p + 1), |v j|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg v) hl1 2
    have hsq2 : (∑ j : Fin (p + 1), |v j|) ^ 2 ≤
        Cpi * ∑ j : Fin (p + 1), |v j| ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin (p + 1) => |v j|)
      simpa [Cpi, Fintype.card_fin] using h
    exact hsq1.trans hsq2
  have hpoint_pi : ∀ ω : Ω,
      ‖∑ k : Fin n, Y k ω‖ ^ 2 ≤
        Cpi * ∑ j : Fin (p + 1), (∑ k : Fin n, Y k ω j) ^ 2 := by
    intro ω
    simpa [Finset.sum_apply] using hv_norm_bound (∑ k : Fin n, Y k ω)
  have hSsq_int : ∀ j : Fin (p + 1),
      Integrable (fun ω : Ω => (∑ k : Fin n, Y k ω j) ^ 2) μ := by
    intro j
    have hEq : (fun ω : Ω => (∑ k : Fin n, Y k ω j) ^ 2) =
        fun ω : Ω => ∑ k : Fin n, ∑ r : Fin n, Y k ω j * Y r ω j := by
      funext ω
      rw [sq, Finset.sum_mul_sum]
    rw [hEq]
    exact MeasureTheory.integrable_finset_sum Finset.univ
      (fun k _ => MeasureTheory.integrable_finset_sum Finset.univ
        (fun r _ => hYprod_int k r j))
  let G : Ω → ℝ := fun ω =>
    Cpi * ∑ j : Fin (p + 1), (∑ k : Fin n, Y k ω j) ^ 2
  have hsum_sq_int : Integrable
      (fun ω : Ω => ∑ j : Fin (p + 1), (∑ k : Fin n, Y k ω j) ^ 2) μ :=
    MeasureTheory.integrable_finset_sum Finset.univ
      (fun j _ => hSsq_int j)
  have hGint : Integrable G μ := hsum_sq_int.const_mul Cpi
  have hint_le_G :
      (∫ ω, ‖∑ k : Fin n, Y k ω‖ ^ 2 ∂μ) ≤ ∫ ω, G ω ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun ω => sq_nonneg _)) hGint ?_
    exact Filter.Eventually.of_forall (fun ω => hpoint_pi ω)
  have hGint_eq :
      (∫ ω, G ω ∂μ) =
        Cpi * ∑ j : Fin (p + 1),
          ∫ ω, (∑ k : Fin n, Y k ω j) ^ 2 ∂μ := by
    dsimp [G]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_finset_sum Finset.univ
      (fun j _ => hSsq_int j)
  have hGint_eq2 :
      (∫ ω, G ω ∂μ) =
        Cpi * ∑ k : Fin n, ∑ j : Fin (p + 1),
          ∫ ω, (Y k ω j) ^ 2 ∂μ := by
    rw [hGint_eq]
    congr 1
    simp_rw [hcoord_integral]
    rw [Finset.sum_comm]
  have hY_vec_bound : ∀ (k : Fin n) (ω : Ω),
      ‖Y k ω‖ ≤ Cpi * B + ‖m k‖ := by
    intro k ω
    calc
      ‖Y k ω‖ = ‖T n (k : ℕ) ω - m k‖ := rfl
      _ ≤ ‖T n (k : ℕ) ω‖ + ‖m k‖ := norm_sub_le _ _
      _ ≤ Cpi * B + ‖m k‖ := by linarith [hT_bound_vec (k : ℕ) ω]
  have hY_norm_sq_int : ∀ k : Fin n,
      Integrable (fun ω : Ω => ‖Y k ω‖ ^ 2) μ := by
    intro k
    have hYk_meas : Measurable (fun ω : Ω => Y k ω) :=
      measurable_pi_iff.mpr (fun j => hY_meas k j)
    have hnorm_meas : Measurable (fun ω : Ω => ‖Y k ω‖) :=
      continuous_norm.measurable.comp hYk_meas
    have hsq_cont : Continuous (fun t : ℝ => t ^ 2) := continuous_pow 2
    have hmeas_sq : Measurable (fun ω : Ω => ‖Y k ω‖ ^ 2) :=
      hsq_cont.measurable.comp hnorm_meas
    have hCY_nonneg : 0 ≤ Cpi * B + ‖m k‖ :=
      add_nonneg (mul_nonneg hCpi_nonneg hB_nonneg) (norm_nonneg _)
    refine Integrable.of_bound hmeas_sq.aestronglyMeasurable
      ((Cpi * B + ‖m k‖) ^ 2) ?_
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg (Y k ω))
        (hY_vec_bound k ω) 2)
  have hcoord2_le_vec : ∀ (k : Fin n) (ω : Ω),
      ∑ j : Fin (p + 1), (Y k ω j) ^ 2 ≤ Cpi * ‖Y k ω‖ ^ 2 := by
    intro k ω
    calc
      ∑ j : Fin (p + 1), (Y k ω j) ^ 2 ≤
          ∑ j : Fin (p + 1), ‖Y k ω‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have h := norm_le_pi_norm (Y k ω) j
        have hpow := pow_le_pow_left₀ (norm_nonneg (Y k ω j)) h 2
        simpa [Real.norm_eq_abs, sq_abs] using hpow
      _ = Cpi * ‖Y k ω‖ ^ 2 := by
        simp [Cpi, Fintype.card_fin]
  have hcoord_sum_sq_int : ∀ k : Fin n,
      Integrable (fun ω : Ω => ∑ j : Fin (p + 1), (Y k ω j) ^ 2) μ := by
    intro k
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => ?_)
    simpa [sq] using hYprod_int k k j
  have hcoord_sum_int_le : ∀ k : Fin n,
      (∑ j : Fin (p + 1), ∫ ω, (Y k ω j) ^ 2 ∂μ) ≤
        Cpi * ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
    intro k
    have hL_int := hcoord_sum_sq_int k
    have hR_int : Integrable (fun ω : Ω => Cpi * ‖Y k ω‖ ^ 2) μ :=
      (hY_norm_sq_int k).const_mul Cpi
    have hint_sum :
        (∫ ω, ∑ j : Fin (p + 1), (Y k ω j) ^ 2 ∂μ) =
          ∑ j : Fin (p + 1), ∫ ω, (Y k ω j) ^ 2 ∂μ :=
      MeasureTheory.integral_finset_sum Finset.univ
        (fun j _ => by simpa [sq] using hYprod_int k k j)
    rw [← hint_sum]
    calc
      (∫ ω, ∑ j : Fin (p + 1), (Y k ω j) ^ 2 ∂μ) ≤
          ∫ ω, Cpi * ‖Y k ω‖ ^ 2 ∂μ := by
        refine MeasureTheory.integral_mono hL_int hR_int ?_
        intro ω
        exact hcoord2_le_vec k ω
      _ = Cpi * ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
        rw [MeasureTheory.integral_const_mul]
  have hS_le_coord_int :
      (∑ k : Fin n, ∑ j : Fin (p + 1), ∫ ω, (Y k ω j) ^ 2 ∂μ) ≤
        Cpi * ∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
    calc
      (∑ k : Fin n, ∑ j : Fin (p + 1), ∫ ω, (Y k ω j) ^ 2 ∂μ) ≤
          ∑ k : Fin n, Cpi * ∫ ω, ‖Y k ω‖ ^ 2 ∂μ :=
        Finset.sum_le_sum (fun k hk => hcoord_sum_int_le k)
      _ = Cpi * ∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum]
  have hsum_norm_le :
      (∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) ≤
        (n : ℝ) * (C₁ * (h n) ^ (2 * p + 3)) := by
    calc
      (∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) ≤
          ∑ k : Fin n, C₁ * (h n) ^ (2 * p + 3) :=
        Finset.sum_le_sum (fun k hk => hsingle n hn (k : ℕ))
      _ = (n : ℝ) * (C₁ * (h n) ^ (2 * p + 3)) := by
        simp [Fintype.card_fin]
  have hfinal :
      (∫ ω, ‖∑ k : Fin n, Y k ω‖ ^ 2 ∂μ) ≤
        (((p + 1 : ℕ) : ℝ) ^ 2 * C₁) * (n : ℝ) * (h n) ^ (2 * p + 3) := by
    calc
      (∫ ω, ‖∑ k : Fin n, Y k ω‖ ^ 2 ∂μ) ≤ ∫ ω, G ω ∂μ := hint_le_G
      _ = Cpi * ∑ k : Fin n, ∑ j : Fin (p + 1),
            ∫ ω, (Y k ω j) ^ 2 ∂μ := hGint_eq2
      _ ≤ Cpi * (Cpi * ∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hS_le_coord_int hCpi_nonneg
      _ = Cpi ^ 2 * ∑ k : Fin n, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
        ring
      _ ≤ Cpi ^ 2 * ((n : ℝ) * (C₁ * (h n) ^ (2 * p + 3))) :=
        mul_le_mul_of_nonneg_left hsum_norm_le (sq_nonneg Cpi)
      _ = (((p + 1 : ℕ) : ℝ) ^ 2 * C₁) * (n : ℝ) * (h n) ^ (2 * p + 3) := by
        dsimp [Cpi]
        ring
  rw [htarget_eq]
  exact hfinal
  /- @proof-region region.target-node.session.281f108f82e242f9 end -/

end Statlib.Imported

