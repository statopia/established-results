import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1805123318_d1602339_d3bcaa8a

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
theorem degenerate_empirical_response_probability_bound_2ddad5be : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ)
    (h : ℕ → ℝ)
    (φ : Fin (p + 1) → ℝ → ℝ)
    (K : ℝ → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (N : ℕ) (hN : 1 ≤ N)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ν μ)
    (hh_pos : ∀ n : ℕ, 1 ≤ n → 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hφ_meas : ∀ i : Fin (p + 1), Measurable (φ i))
    (hK_meas : Measurable K)
    (hG_int : ∀ n : ℕ, N ≤ n → ∀ (i : Fin (p + 1)) (z : ℝ),
      Integrable (fun y : ℝ =>
        φ i ((y - x) / h n) *
          ((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) ν)
    (h_local_mass : ∀ n : ℕ, N ≤ n →
      (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ A * h n)
    (hH_bound : ∀ n : ℕ, N ≤ n → ∀ z : ℝ,
      (∑ i : Fin (p + 1),
        |(∫ t, φ i ((t - x) / h n) *
          ((if z ≤ t then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν t) *
          K ((t - x) / h n) ∂ν)| ^ 2) ≤ C ^ 2 * (h n) ^ 2)
    (hq_bound : ∀ n : ℕ, N ≤ n → ∀ y z : ℝ,
      (∑ i : Fin (p + 1),
        |φ i ((y - x) / h n) *
            ((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) -
          (∫ t, φ i ((t - x) / h n) *
            ((if z ≤ t then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν t) *
            K ((t - x) / h n) ∂ν)| ^ 2) ≤
        C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2),
    let H : ℕ → Fin (p + 1) → ℝ → ℝ :=
      fun n i z => ∫ t, φ i ((t - x) / h n) *
        ((if z ≤ t then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν t) *
        K ((t - x) / h n) ∂ν
    let Cₙ : ℕ → Fin (p + 1) → Ω → ℝ :=
      fun n i ω => ∑ k : Fin n,
        φ i ((X (k : ℕ) ω - x) / h n) *
          (Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) -
            Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
          K ((X (k : ℕ) ω - x) / h n)
    let Pₙ : ℕ → Fin (p + 1) → Ω → ℝ :=
      fun n i ω => ∑ r : Fin n, H n i (X (r : ℕ) ω)
    let Uₙ : ℕ → Fin (p + 1) → Ω → ℝ :=
      fun n i ω => Cₙ n i ω - Pₙ n i ω
    ∃ C_U : ℝ, 0 ≤ C_U ∧ ∃ N_U : ℕ, N ≤ N_U ∧
      ∀ n : ℕ, N_U ≤ n →
        Integrable (fun ω : Ω => ∑ i : Fin (p + 1), |Uₙ n i ω| ^ 2) μ ∧
        (∫ ω, (∑ i : Fin (p + 1), |Uₙ n i ω| ^ 2) ∂μ) ≤ C_U * h n := by
  /- @proof-region region.target-node.session.d6712ad21c4bd595 begin -/
  intro Ω _ μ _ ν _ X p hp x h φ K A C hA hC N hN hX_meas hX_indep
    hX_law hh_pos hh_zero hφ_meas hK_meas hG_int h_local_mass hH_bound
    hq_bound H Cₙ Pₙ Uₙ
  have hh_event : ∀ᶠ n in Filter.atTop, h n < 1 :=
    hh_zero.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hh_event
  rcases hh_event with ⟨N0, hN0⟩
  let NU := max (max N N0) 2
  have hNU_N : N ≤ NU :=
    le_trans (le_max_left N N0) (le_max_left _ _)
  have hNU_N0 : N0 ≤ NU :=
    le_trans (le_max_right N N0) (le_max_left _ _)
  have hNU_two : 2 ≤ NU := le_max_right _ _
  have hh_le_one : ∀ n : ℕ, NU ≤ n → h n ≤ 1 := by
    intro n hn
    exact le_of_lt (hN0 n (le_trans hNU_N0 hn))
  have hemp : ∀ (n : ℕ) (ω : Ω) (t : ℝ),
      Statlib.StatFoundation.Convergence.empiricalCDF X n ω t =
        (∑ k : Fin n, if X (k : ℕ) ω ≤ t then (1 : ℝ) else 0) / (n : ℝ) := by
    intro n ω t
    simp [Statlib.StatFoundation.Convergence.empiricalCDF]
  have hF_meas : Measurable (Statlib.StatFoundation.Convergence.populationCDF ν) := by
    exact (Statlib.StatFoundation.Convergence.populationCDF_mono ν).measurable
  have hH_meas : ∀ (n : ℕ) (i : Fin (p + 1)), Measurable (H n i) := by
    intro n i
    dsimp only [H]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    dsimp only [Function.uncurry]
    have hI : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hind : Measurable
        (fun p : ℝ × ℝ => if p.1 ≤ p.2 then (1 : ℝ) else 0) := by
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ × ℝ => (1 : ℝ)).indicator hI
    have hφm : Measurable
        (fun p : ℝ × ℝ => φ i ((p.2 - x) / h n)) := by
      exact (hφ_meas i).comp
        ((measurable_snd.sub measurable_const).div_const (h n))
    have hKm : Measurable
        (fun p : ℝ × ℝ => K ((p.2 - x) / h n)) := by
      exact hK_meas.comp
        ((measurable_snd.sub measurable_const).div_const (h n))
    have hFm : Measurable
        (fun p : ℝ × ℝ => Statlib.StatFoundation.Convergence.populationCDF ν p.2) :=
      hF_meas.comp measurable_snd
    exact (hφm.mul (hind.sub hFm)).mul hKm
  have hemp8 : ∀ (n : ℕ) (ω : Ω) (t : ℝ),
      Statlib.StatFoundation.Convergence.empiricalCDF X n ω t =
        (∑ k : Fin n, if X (k : ℕ) ω ≤ t then (1 : ℝ) else 0) / (n : ℝ) := hemp
  let G0 : ℕ → Fin (p + 1) → ℝ → ℝ → ℝ :=
    fun n i y z =>
      φ i ((y - x) / h n) *
        ((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n)
  let q : ℕ → Fin (p + 1) → ℝ → ℝ → ℝ :=
    fun n i y z => G0 n i y z - H n i z
  let f : ℕ → Fin (p + 1) → ℝ → ℝ → ℝ :=
    fun n i y z => q n i y z + q n i z y
  let Dfun : ℕ → Fin (p + 1) → Ω → ℝ :=
    fun n i ω => (1 / (n : ℝ)) *
      ∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)
  let Sfun : ℕ → Fin (p + 1) → Ω → ℝ :=
    fun n i ω => (1 / (n : ℝ)) *
      (Finset.univ.filter
        (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
        (fun p => f n i (X (p.1 : ℕ) ω) (X (p.2 : ℕ) ω))
  have hq_bound' : ∀ n : ℕ, N ≤ n → ∀ y z : ℝ,
      (∑ i : Fin (p + 1), |q n i y z| ^ 2) ≤
        C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 := by
    intro n hn y z
    simpa only [q, G0] using hq_bound n hn y z
  have hG0_joint_meas : ∀ (n : ℕ) (i : Fin (p + 1)),
      Measurable (fun p : ℝ × ℝ => G0 n i p.1 p.2) := by
    intro n i
    have hI : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hind : Measurable
        (fun p : ℝ × ℝ => if p.2 ≤ p.1 then (1 : ℝ) else 0) := by
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ × ℝ => (1 : ℝ)).indicator hI
    have hφm : Measurable
        (fun p : ℝ × ℝ => φ i ((p.1 - x) / h n)) := by
      exact (hφ_meas i).comp
        ((measurable_fst.sub measurable_const).div_const (h n))
    have hKm : Measurable
        (fun p : ℝ × ℝ => K ((p.1 - x) / h n)) := by
      exact hK_meas.comp
        ((measurable_fst.sub measurable_const).div_const (h n))
    have hFm : Measurable
        (fun p : ℝ × ℝ => Statlib.StatFoundation.Convergence.populationCDF ν p.1) :=
      hF_meas.comp measurable_fst
    dsimp only [G0]
    exact (hφm.mul (hind.sub hFm)).mul hKm
  have hq_joint_meas : ∀ (n : ℕ) (i : Fin (p + 1)),
      Measurable (fun p : ℝ × ℝ => q n i p.1 p.2) := by
    intro n i
    exact (hG0_joint_meas n i).sub ((hH_meas n i).comp measurable_snd)
  have hf_joint_meas : ∀ (n : ℕ) (i : Fin (p + 1)),
      Measurable (fun p : ℝ × ℝ => f n i p.1 p.2) := by
    intro n i
    have hswap : Measurable (fun p : ℝ × ℝ => (p.2, p.1)) := by
      fun_prop
    exact (hq_joint_meas n i).add ((hq_joint_meas n i).comp hswap)
  have hH_abs : ∀ n : ℕ, N ≤ n → ∀ (i : Fin (p + 1)) (z : ℝ),
      |H n i z| ≤ C * h n := by
    intro n hn i z
    have hterm : |H n i z| ^ 2 ≤ ∑ j : Fin (p + 1), |H n j z| ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (|H n j z|)) (Finset.mem_univ i)
    have hle : |H n i z| ^ 2 ≤ (C * h n) ^ 2 := by
      refine le_trans hterm ?_
      have hb := hH_bound n hn z
      simpa only [H, mul_pow] using hb
    have hb_nonneg : 0 ≤ C * h n :=
      mul_nonneg hC (le_of_lt (hh_pos n (le_trans hN hn)))
    have habs := sq_le_sq.mp hle
    simpa only [abs_abs, abs_of_nonneg hb_nonneg] using habs
  have hq_abs_uni : ∀ n : ℕ, NU ≤ n → ∀ (i : Fin (p + 1)) (y z : ℝ),
      |q n i y z| ≤ 2 * C := by
    intro n hn i y z
    have hnN : N ≤ n := le_trans hNU_N hn
    have hterm : |q n i y z| ^ 2 ≤ ∑ j : Fin (p + 1), |q n j y z| ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (|q n j y z|)) (Finset.mem_univ i)
    let I : ℝ := if |y - x| ≤ h n then (1 : ℝ) else 0
    have hInonneg : 0 ≤ I := by dsimp only [I]; split_ifs <;> norm_num
    have hIle : I ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
    have hhpos : 0 < h n := hh_pos n (le_trans hN hnN)
    have hIh_nonneg : 0 ≤ I + h n := by linarith
    have hIh_le : I + h n ≤ 2 := by
      linarith [hh_le_one n hn, hIle]
    have hbase_sq : (I + h n) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      nlinarith [hIh_nonneg, hIh_le]
    have hmul : C ^ 2 * (I + h n) ^ 2 ≤ C ^ 2 * (2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hbase_sq (sq_nonneg C)
    have hbound := hq_bound' n hnN y z
    have hsum_le : (∑ j : Fin (p + 1), |q n j y z| ^ 2) ≤ (2 * C) ^ 2 := by
      have h1 : (∑ j : Fin (p + 1), |q n j y z| ^ 2) ≤
          C ^ 2 * (I + h n) ^ 2 := by
        simpa only [I] using hbound
      have h2 : C ^ 2 * (I + h n) ^ 2 ≤ (2 * C) ^ 2 := by
        nlinarith [hmul]
      exact le_trans h1 h2
    have hle : |q n i y z| ^ 2 ≤ (2 * C) ^ 2 := by
      exact le_trans hterm hsum_le
    have hb_nonneg : 0 ≤ 2 * C := by linarith
    have habs := sq_le_sq.mp hle
    simpa only [abs_abs, abs_of_nonneg hb_nonneg] using habs
  have hF_def : ∀ y : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν y =
        (ν (Set.Iic y)).toReal := by
    intro y
    simp [Statlib.StatFoundation.Convergence.populationCDF]
  have hG0_int_z_zero : ∀ (n : ℕ), N ≤ n →
      ∀ (i : Fin (p + 1)) (y : ℝ), (∫ z : ℝ, G0 n i y z ∂ν) = 0 := by
    intro n hn i y
    let a : ℝ := φ i ((y - x) / h n) * K ((y - x) / h n)
    have hI_meas : Measurable (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) := by
      have hset : MeasurableSet {z : ℝ | z ≤ y} := measurableSet_Iic
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hset
    have hI_int : Integrable (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) ν := by
      apply Integrable.of_bound hI_meas.aestronglyMeasurable 1
      filter_upwards with z
      split_ifs <;> simp
    have hconst_int : Integrable
        (fun _ : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν y) ν :=
      integrable_const _
    have hI_integral :
        (∫ z : ℝ, (if z ≤ y then (1 : ℝ) else 0) ∂ν) =
          Statlib.StatFoundation.Convergence.populationCDF ν y := by
      have h_eq : (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) =
          (Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ)) := by
        ext z
        simp [Set.indicator]
      rw [h_eq, MeasureTheory.integral_indicator_const _ measurableSet_Iic]
      simp [Measure.real_def, hF_def]
    have hconst_integral :
        (∫ _ : ℝ, Statlib.StatFoundation.Convergence.populationCDF ν y ∂ν) =
          Statlib.StatFoundation.Convergence.populationCDF ν y := by
      rw [MeasureTheory.integral_const]
      simp [Measure.real_def]
    calc
      (∫ z : ℝ, G0 n i y z ∂ν)
          = ∫ z : ℝ, a * ((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) ∂ν := by
            apply integral_congr_ae
            filter_upwards with z
            dsimp only [a, G0]
            ring
      _ = a * (∫ z : ℝ, ((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) ∂ν) := by
            rw [MeasureTheory.integral_const_mul]
      _ = a * ((∫ z : ℝ, (if z ≤ y then (1 : ℝ) else 0) ∂ν) -
              (∫ _ : ℝ, Statlib.StatFoundation.Convergence.populationCDF ν y ∂ν)) := by
            rw [MeasureTheory.integral_sub hI_int hconst_int]
      _ = 0 := by
            rw [hI_integral, hconst_integral, sub_self, mul_zero]
  have hq_abs_base : ∀ n : ℕ, N ≤ n → ∀ (i : Fin (p + 1)) (y z : ℝ),
      |q n i y z| ≤
        C * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) := by
    intro n hn i y z
    have hnN : N ≤ n := hn
    have hterm : |q n i y z| ^ 2 ≤ ∑ j : Fin (p + 1), |q n j y z| ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (|q n j y z|)) (Finset.mem_univ i)
    let I : ℝ := if |y - x| ≤ h n then (1 : ℝ) else 0
    have hInonneg : 0 ≤ I := by dsimp only [I]; split_ifs <;> norm_num
    have hhpos : 0 < h n := hh_pos n (le_trans hN hnN)
    have hbase_nonneg : 0 ≤ I + h n := by linarith
    have hbound := hq_bound' n hnN y z
    have hsum_le : (∑ j : Fin (p + 1), |q n j y z| ^ 2) ≤
        (C * (I + h n)) ^ 2 := by
      refine le_trans hbound ?_
      dsimp only [I]
      apply le_of_eq
      ring
    have hle : |q n i y z| ^ 2 ≤ (C * (I + h n)) ^ 2 :=
      le_trans hterm hsum_le
    have hb_nonneg : 0 ≤ C * (I + h n) := mul_nonneg hC hbase_nonneg
    have habs := sq_le_sq.mp hle
    have : |q n i y z| ≤ C * (I + h n) := by
      simpa only [abs_abs, abs_of_nonneg hb_nonneg] using habs
    simpa only [I] using this
  have hG0_abs_N : ∀ n : ℕ, N ≤ n → ∀ (i : Fin (p + 1)) (y z : ℝ),
      |G0 n i y z| ≤ C * (1 + 2 * h n) := by
    intro n hn i y z
    let I : ℝ := if |y - x| ≤ h n then (1 : ℝ) else 0
    have hIle : I ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
    have hq' := hq_abs_base n hn i y z
    have hq_le : |q n i y z| ≤ C * (1 + h n) := by
      refine le_trans hq' ?_
      have hIh_le : I + h n ≤ 1 + h n := by linarith
      exact mul_le_mul_of_nonneg_left (by simpa only [I] using hIh_le) hC
    have hGH : G0 n i y z = q n i y z + H n i z := by
      dsimp only [q]
      ring
    rw [hGH]
    have htri := abs_add_le (q n i y z) (H n i z)
    have hH' := hH_abs n hn i z
    have hcombine : |q n i y z| + |H n i z| ≤
        C * (1 + h n) + C * h n := add_le_add hq_le hH'
    refine le_trans htri (le_trans hcombine ?_)
    apply le_of_eq
    ring
  have hG0_prod_integrable : ∀ n : ℕ, N ≤ n → ∀ i : Fin (p + 1),
      Integrable (fun p : ℝ × ℝ => G0 n i p.1 p.2) (ν.prod ν) := by
    intro n hn i
    have hhpos : 0 < h n := hh_pos n (le_trans hN hn)
    have hM_nonneg : 0 ≤ C * (1 + 2 * h n) :=
      mul_nonneg hC (by linarith)
    apply Integrable.of_bound (hG0_joint_meas n i).aestronglyMeasurable
      (C * (1 + 2 * h n))
    filter_upwards with p
    simpa only [Real.norm_eq_abs] using hG0_abs_N n hn i p.1 p.2
  have hH_int_zero : ∀ (n : ℕ), N ≤ n → ∀ i : Fin (p + 1),
      (∫ z : ℝ, H n i z ∂ν) = 0 := by
    intro n hn i
    have hInt := hG0_prod_integrable n hn i
    calc
      (∫ z : ℝ, H n i z ∂ν)
          = ∫ z : ℝ, (∫ y : ℝ, G0 n i y z ∂ν) ∂ν := by
            rfl
      _ = ∫ p : ℝ × ℝ, G0 n i p.1 p.2 ∂(ν.prod ν) :=
            (MeasureTheory.integral_prod_symm
              (fun p : ℝ × ℝ => G0 n i p.1 p.2) hInt).symm
      _ = ∫ y : ℝ, (∫ z : ℝ, G0 n i y z ∂ν) ∂ν :=
            MeasureTheory.integral_prod
              (fun p : ℝ × ℝ => G0 n i p.1 p.2) hInt
      _ = 0 := by simp only [hG0_int_z_zero n hn i, integral_zero]
  have hq_mean_left : ∀ (n : ℕ), N ≤ n → ∀ (i : Fin (p + 1)) (x : ℝ),
      (∫ z : ℝ, q n i x z ∂ν) = 0 := by
    intro n hn i y
    have hGnz_int : Integrable (fun z : ℝ => G0 n i y z) ν := by
      have hmeas : Measurable (fun z : ℝ => G0 n i y z) := by
        have hpair : Measurable (fun z : ℝ => (y, z)) := by fun_prop
        exact (hG0_joint_meas n i).comp hpair
      have hhpos : 0 < h n := hh_pos n (le_trans hN hn)
      have hM_nonneg : 0 ≤ C * (1 + 2 * h n) :=
        mul_nonneg hC (by linarith)
      apply Integrable.of_bound hmeas.aestronglyMeasurable (C * (1 + 2 * h n))
      filter_upwards with z
      simpa only [Real.norm_eq_abs] using hG0_abs_N n hn i y z
    have hHn_int : Integrable (H n i) ν := by
      have hhpos : 0 < h n := hh_pos n (le_trans hN hn)
      have hM_nonneg : 0 ≤ C * h n :=
        mul_nonneg hC (le_of_lt hhpos)
      apply Integrable.of_bound (hH_meas n i).aestronglyMeasurable (C * h n)
      filter_upwards with z
      simpa only [Real.norm_eq_abs] using hH_abs n hn i z
    calc
      (∫ z : ℝ, q n i y z ∂ν)
          = (∫ z : ℝ, G0 n i y z ∂ν) - (∫ z : ℝ, H n i z ∂ν) := by
            rw [← MeasureTheory.integral_sub hGnz_int hHn_int]
      _ = 0 := by
            rw [hG0_int_z_zero n hn i y, hH_int_zero n hn i, sub_self]
  have hq_mean_right : ∀ (n : ℕ), N ≤ n → ∀ (i : Fin (p + 1)) (z : ℝ),
      (∫ y : ℝ, q n i y z ∂ν) = 0 := by
    intro n hn i z
    have hGy_int : Integrable (fun y : ℝ => G0 n i y z) ν := by
      simpa only [G0] using hG_int n hn i z
    have hconst_int : Integrable (fun _ : ℝ => H n i z) ν :=
      integrable_const _
    calc
      (∫ y : ℝ, q n i y z ∂ν)
          = (∫ y : ℝ, G0 n i y z ∂ν) - (∫ _ : ℝ, H n i z ∂ν) := by
            rw [← MeasureTheory.integral_sub hGy_int hconst_int]
      _ = 0 := by
            have hHdef : (∫ y : ℝ, G0 n i y z ∂ν) = H n i z := rfl
            have hconst : (∫ _ : ℝ, H n i z ∂ν) = H n i z := by
              rw [MeasureTheory.integral_const]
              simp [Measure.real_def]
            rw [hHdef, hconst, sub_self]
  have hq_sq_single : ∀ (n : ℕ), N ≤ n → ∀ (i : Fin (p + 1)) (y z : ℝ),
      |q n i y z| ^ 2 ≤
        C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 := by
    intro n hn i y z
    exact le_trans
      (Finset.single_le_sum (fun j _ => sq_nonneg (|q n j y z|)) (Finset.mem_univ i))
      (hq_bound' n hn y z)
  have hR_int_le : ∀ n : ℕ, NU ≤ n →
      (∫ y : ℝ,
        ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 ∂ν) ≤
        (4 * A + 1) * h n := by
    intro n hn
    have hnN : N ≤ n := le_trans hNU_N hn
    have hhpos : 0 < h n := hh_pos n (le_trans hN hnN)
    have hhle : h n ≤ 1 := hh_le_one n hn
    let I : ℝ → ℝ := fun y => if |y - x| ≤ h n then (1 : ℝ) else 0
    have hI_meas : Measurable I := by
      have hset : MeasurableSet {y : ℝ | |y - x| ≤ h n} :=
        measurableSet_le (measurable_id.sub measurable_const).abs measurable_const
      simpa only [I, Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hset
    have hR_meas : Measurable (fun y : ℝ => (I y + h n) ^ 2) :=
      (hI_meas.add measurable_const).pow_const 2
    have hR_bdd : ∀ y, ‖(I y + h n) ^ 2‖ ≤ 4 := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
      have hI1 : I y ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
      have hle : I y + h n ≤ 2 := by linarith
      have hnon : 0 ≤ I y + h n := by linarith
      nlinarith
    have hR_int : Integrable (fun y : ℝ => (I y + h n) ^ 2) ν :=
      Integrable.of_bound hR_meas.aestronglyMeasurable 4 (Filter.Eventually.of_forall hR_bdd)
    have hG_meas : Measurable (fun y : ℝ => 4 * I y + h n) :=
      (measurable_const.mul hI_meas).add measurable_const
    have hG_bdd : ∀ y, ‖4 * I y + h n‖ ≤ 5 := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · have hI1 : I y ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
        linarith
      · have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
        linarith
    have hG_int : Integrable (fun y : ℝ => 4 * I y + h n) ν :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 5 (Filter.Eventually.of_forall hG_bdd)
    have hpoint : ∀ y : ℝ, (I y + h n) ^ 2 ≤ 4 * I y + h n := by
      intro y
      dsimp only [I]
      split_ifs <;> nlinarith [hhpos, hhle]
    have hmono := MeasureTheory.integral_mono hR_int hG_int hpoint
    have hI_eq : I = (Set.Icc (x - h n) (x + h n)).indicator (fun _ : ℝ => (1 : ℝ)) := by
      ext y
      dsimp only [I, Set.indicator]
      by_cases hy : |y - x| ≤ h n
      · have hmem : y ∈ Set.Icc (x - h n) (x + h n) := by
          rw [Set.mem_Icc]
          constructor <;> linarith [abs_le.mp hy]
        simp only [hy, hmem, if_true]
      · have hmem : y ∉ Set.Icc (x - h n) (x + h n) := by
          intro hmem
          have : |y - x| ≤ h n := by
            rw [abs_le]
            constructor <;> linarith [Set.mem_Icc.mp hmem]
          exact hy this
        simp only [hy, hmem, if_false]
    have hI_int : Integrable I ν := by
      simpa only [hI_eq] using
        (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    have hconst_int : Integrable (fun _ : ℝ => h n) ν := integrable_const _
    have hI_integral : (∫ y : ℝ, I y ∂ν) = ν.real (Set.Icc (x - h n) (x + h n)) := by
      rw [hI_eq, MeasureTheory.integral_indicator_const _ measurableSet_Icc]
      simp
    have hG_integral :
        (∫ y : ℝ, 4 * I y + h n ∂ν) = 4 * ν.real (Set.Icc (x - h n) (x + h n)) + h n := by
      rw [MeasureTheory.integral_add (hI_int.const_mul 4) hconst_int]
      rw [MeasureTheory.integral_const_mul, hI_integral]
      rw [MeasureTheory.integral_const]
      simp [Measure.real_def]
    calc
      (∫ y : ℝ, ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 ∂ν)
          = ∫ y : ℝ, (I y + h n) ^ 2 ∂ν := by rfl
      _ ≤ ∫ y : ℝ, 4 * I y + h n ∂ν := hmono
      _ = 4 * ν.real (Set.Icc (x - h n) (x + h n)) + h n := hG_integral
      _ = 4 * (ν (Set.Icc (x - h n) (x + h n))).toReal + h n := by
            rw [Measure.real_def]
      _ ≤ 4 * (A * h n) + h n := by
            gcongr
            exact h_local_mass n hnN
      _ = (4 * A + 1) * h n := by ring
  have hdiag_k_bound : ∀ (n : ℕ), NU ≤ n →
      ∀ (i : Fin (p + 1)) (k : ℕ),
        (∫ ω : Ω, |q n i (X k ω) (X k ω)| ^ 2 ∂μ) ≤
          C ^ 2 * (4 * A + 1) * h n := by
    intro n hn i k
    have hnN : N ≤ n := le_trans hNU_N hn
    have hdiag_meas : Measurable (fun y : ℝ => |q n i y y| ^ 2) := by
      have hpairy : Measurable (fun y : ℝ => (y, y)) := by fun_prop
      exact ((hq_joint_meas n i).comp hpairy).abs.pow_const 2
    have hmap_eq : Measure.map (X k) μ = ν := (hX_law k).map_eq
    have hcomp_eq :
        (∫ ω : Ω, |q n i (X k ω) (X k ω)| ^ 2 ∂μ) =
          ∫ y : ℝ, |q n i y y| ^ 2 ∂ν := by
      rw [← hmap_eq]
      exact (MeasureTheory.integral_map (hX_meas k).aemeasurable
        hdiag_meas.aestronglyMeasurable).symm
    have hqdiag_bdd : ∀ y : ℝ, ‖|q n i y y| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro y
      have hq' := hq_abs_uni n hn i y y
      have hq2 : |q n i y y| ^ 2 ≤ (2 * C) ^ 2 := by nlinarith [abs_nonneg (q n i y y)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hqdiag_int : Integrable (fun y : ℝ => |q n i y y| ^ 2) ν :=
      Integrable.of_bound hdiag_meas.aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hqdiag_bdd)
    let I : ℝ → ℝ := fun y => if |y - x| ≤ h n then (1 : ℝ) else 0
    have hI_meas : Measurable I := by
      have hset : MeasurableSet {y : ℝ | |y - x| ≤ h n} :=
        measurableSet_le (measurable_id.sub measurable_const).abs measurable_const
      simpa only [I, Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hset
    have hR_meas : Measurable (fun y : ℝ => (I y + h n) ^ 2) :=
      (hI_meas.add measurable_const).pow_const 2
    have hR_bdd : ∀ y : ℝ, ‖(I y + h n) ^ 2‖ ≤ 4 := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
      have hI1 : I y ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
      have hle : I y + h n ≤ 2 := by linarith [hh_le_one n hn]
      have hnon : 0 ≤ I y + h n := by
        linarith [hI0, hh_pos n (le_trans hN hnN)]
      nlinarith [hnon, hle]
    have hR_int : Integrable (fun y : ℝ => (I y + h n) ^ 2) ν :=
      Integrable.of_bound hR_meas.aestronglyMeasurable 4 (Filter.Eventually.of_forall hR_bdd)
    have hCR_int : Integrable
        (fun y : ℝ => C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2) ν := by
      simpa only [I] using hR_int.const_mul (C ^ 2)
    have hpoint : ∀ y : ℝ, |q n i y y| ^ 2 ≤
        C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 := by
      intro y
      exact hq_sq_single n hnN i y y
    have hmono := MeasureTheory.integral_mono hqdiag_int hCR_int hpoint
    calc
      (∫ ω : Ω, |q n i (X k ω) (X k ω)| ^ 2 ∂μ)
          = ∫ y : ℝ, |q n i y y| ^ 2 ∂ν := hcomp_eq
      _ ≤ ∫ y : ℝ,
            C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 ∂ν := hmono
      _ = C ^ 2 *
            (∫ y : ℝ,
              ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 ∂ν) := by
            rw [MeasureTheory.integral_const_mul]
      _ ≤ C ^ 2 * ((4 * A + 1) * h n) := by
            gcongr
            exact hR_int_le n hn
      _ = C ^ 2 * (4 * A + 1) * h n := by ring
  have hC_expand : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin (p + 1)) (ω : Ω),
      Cₙ n i ω = (1 / (n : ℝ)) *
        ∑ k : Fin n, ∑ l : Fin n, G0 n i (X (k : ℕ) ω) (X (l : ℕ) ω) := by
    intro n hn1 i ω
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
    dsimp only [Cₙ]
    simp only [hemp, G0]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hsum :
        (∑ l : Fin n,
          φ i ((X (k : ℕ) ω - x) / h n) *
            ((if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
            K ((X (k : ℕ) ω - x) / h n)) =
          φ i ((X (k : ℕ) ω - x) / h n) *
            ((∑ l : Fin n,
              if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) -
              (n : ℝ) * Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
            K ((X (k : ℕ) ω - x) / h n) := by
      calc
        (∑ l : Fin n,
          φ i ((X (k : ℕ) ω - x) / h n) *
            ((if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
            K ((X (k : ℕ) ω - x) / h n))
            = ∑ l : Fin n,
                (φ i ((X (k : ℕ) ω - x) / h n) *
                    (if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) *
                    K ((X (k : ℕ) ω - x) / h n) -
                  φ i ((X (k : ℕ) ω - x) / h n) *
                    Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
                    K ((X (k : ℕ) ω - x) / h n)) := by
              apply Finset.sum_congr rfl
              intro l hl
              ring
        _ = (∑ l : Fin n,
                φ i ((X (k : ℕ) ω - x) / h n) *
                  (if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) *
                  K ((X (k : ℕ) ω - x) / h n)) -
              (∑ l : Fin n,
                φ i ((X (k : ℕ) ω - x) / h n) *
                  Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
                  K ((X (k : ℕ) ω - x) / h n)) := by
              rw [Finset.sum_sub_distrib]
        _ = φ i ((X (k : ℕ) ω - x) / h n) *
              (∑ l : Fin n,
                if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) *
              K ((X (k : ℕ) ω - x) / h n) -
            (n : ℝ) *
              (φ i ((X (k : ℕ) ω - x) / h n) *
                Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
                K ((X (k : ℕ) ω - x) / h n)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = φ i ((X (k : ℕ) ω - x) / h n) *
              ((∑ l : Fin n,
                if X (l : ℕ) ω ≤ X (k : ℕ) ω then (1 : ℝ) else 0) -
                (n : ℝ) * Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
              K ((X (k : ℕ) ω - x) / h n) := by
              ring
    rw [hsum]
    field_simp [hn0]
    try ring
  have hP_expand : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin (p + 1)) (ω : Ω),
      Pₙ n i ω = (1 / (n : ℝ)) *
        ∑ k : Fin n, ∑ l : Fin n, H n i (X (l : ℕ) ω) := by
    intro n hn1 i ω
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
    dsimp only [Pₙ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hU_eq : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin (p + 1)) (ω : Ω),
      Uₙ n i ω = (1 / (n : ℝ)) *
        ∑ k : Fin n, ∑ l : Fin n, q n i (X (k : ℕ) ω) (X (l : ℕ) ω) := by
    intro n hn1 i ω
    dsimp only [Uₙ]
    rw [hC_expand n hn1 i ω, hP_expand n hn1 i ω, ← mul_sub]
    congr 1
    simp only [q, Finset.sum_sub_distrib]
  have hU_split : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin (p + 1)) (ω : Ω),
      Uₙ n i ω = Dfun n i ω + Sfun n i ω := by
    intro n hn1 i ω
    rw [hU_eq n hn1 i ω]
    dsimp only [Dfun, Sfun, f]
    rw [← mul_add]
    congr 1
    let Q : Fin n × Fin n → ℝ :=
      fun p => q n i (X (p.1 : ℕ) ω) (X (p.2 : ℕ) ω)
    change (∑ k : Fin n, ∑ l : Fin n, Q (k, l)) =
      (∑ k : Fin n, Q (k, k)) +
        (Finset.univ.filter
          (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
          (fun p => Q p + Q (p.2, p.1))
    have hdiag :
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).sum Q =
          ∑ k : Fin n, Q (k, k) := by
      apply Finset.sum_bij (fun (p : Fin n × Fin n) _ => p.1)
      · intro p hp
        simp
      · intro p hp q hq hpq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        apply Prod.ext
        · exact hpq
        · exact hp.symm.trans (hpq.trans hq)
      · intro k hk
        exact ⟨(k, k), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa only [Q, hp]
    have hsplit1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n × Fin n))
      (fun p : Fin n × Fin n => p.1 = p.2) Q
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2))
      (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ)) Q
    have hslt :
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
          (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ)) =
        Finset.univ.filter
          (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact h.2
      · intro h
        refine ⟨?_, h⟩
        intro heq
        exact (Nat.lt_irrefl (p.1 : ℕ)) (heq ▸ h)
    have hsgt :
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
          (fun p : Fin n × Fin n => ¬ (p.1 : ℕ) < (p.2 : ℕ)) =
        Finset.univ.filter
          (fun p : Fin n × Fin n => (p.2 : ℕ) < (p.1 : ℕ)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hnot⟩
        omega
      · intro h
        constructor
        · omega
        · omega
    have hswap_sum :
        (Finset.univ.filter
          (fun p : Fin n × Fin n => (p.2 : ℕ) < (p.1 : ℕ))).sum Q =
        (Finset.univ.filter
          (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
          (fun p => Q (p.2, p.1)) := by
      apply Finset.sum_bij (fun (p : Fin n × Fin n) _ => (p.2, p.1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p hp q hq hpq
        cases p with
        | mk p1 p2 =>
          cases q with
          | mk q1 q2 =>
            simp only [Prod.mk.injEq] at hpq
            ext <;> simp [hpq.1, hpq.2]
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p hp
        rfl
    calc
      (∑ k : Fin n, ∑ l : Fin n, Q (k, l))
          = ∑ p : Fin n × Fin n, Q p := (Fintype.sum_prod_type Q).symm
      _ = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).sum Q +
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).sum Q :=
            hsplit1.symm
      _ = (∑ k : Fin n, Q (k, k)) +
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).sum Q := by
            rw [hdiag]
      _ = (∑ k : Fin n, Q (k, k)) +
            ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
                (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum Q +
            ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
                (fun p : Fin n × Fin n => ¬ (p.1 : ℕ) < (p.2 : ℕ))).sum Q := by
            rw [← hsplit2]
            ring
      _ = (∑ k : Fin n, Q (k, k)) +
            (Finset.univ.filter
              (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum Q +
            (Finset.univ.filter
              (fun p : Fin n × Fin n => (p.2 : ℕ) < (p.1 : ℕ))).sum Q := by
            rw [hslt, hsgt]
      _ = (∑ k : Fin n, Q (k, k)) +
            (Finset.univ.filter
              (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum Q +
            (Finset.univ.filter
              (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
              (fun p => Q (p.2, p.1)) := by
            rw [hswap_sum]
      _ = (∑ k : Fin n, Q (k, k)) +
            (Finset.univ.filter
              (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
              (fun p => Q p + Q (p.2, p.1)) := by
            rw [add_assoc, ← Finset.sum_add_distrib]
  have hD_bound : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      (∫ ω : Ω, |Dfun n i ω| ^ 2 ∂μ) ≤ C ^ 2 * (4 * A + 1) * h n := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hn1 : 1 ≤ n := le_trans hN hnN
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
    have hqcomp_meas : ∀ k : Fin n,
        Measurable (fun ω : Ω => q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) := by
      intro k
      have hpair : Measurable (fun ω : Ω => (X (k : ℕ) ω, X (k : ℕ) ω)) := by fun_prop
      exact (hq_joint_meas n i).comp hpair
    have hD_meas : Measurable (Dfun n i) := by
      dsimp only [Dfun]
      exact measurable_const.mul (Finset.measurable_sum _ (fun k _ => hqcomp_meas k))
    have hqcomp_int : ∀ k : Fin n,
        Integrable (fun ω : Ω => |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) μ := by
      intro k
      have hmeas2 : Measurable
          (fun ω : Ω => |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) :=
        ((hqcomp_meas k).abs).pow_const 2
      apply Integrable.of_bound hmeas2.aestronglyMeasurable (4 * C ^ 2)
      filter_upwards with ω
      have hq' := hq_abs_uni n hn i (X (k : ℕ) ω) (X (k : ℕ) ω)
      have hq2 : |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ≤ (2 * C) ^ 2 :=
        by nlinarith [abs_nonneg (q n i (X (k : ℕ) ω) (X (k : ℕ) ω))]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hsum_int : Integrable
        (fun ω : Ω => ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) μ :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun k _ => hqcomp_int k)
    have hpoint : ∀ ω : Ω, |Dfun n i ω| ^ 2 ≤
        (1 / (n : ℝ)) *
          ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 := by
      intro ω
      have hSsq :
          (∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) ^ 2 ≤
            (n : ℝ) *
              ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 := by
        have hs := sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun k : Fin n => q n i (X (k : ℕ) ω) (X (k : ℕ) ω))
        simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using hs
      dsimp only [Dfun]
      rw [sq_abs]
      calc
        ((1 / (n : ℝ)) *
            ∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) ^ 2
            = (1 / (n : ℝ)) ^ 2 *
                (∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) ^ 2 := by ring
        _ ≤ (1 / (n : ℝ)) ^ 2 *
              ((n : ℝ) *
                ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) :=
              mul_le_mul_of_nonneg_left hSsq (sq_nonneg _)
        _ = (1 / (n : ℝ)) *
              ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 := by
              field_simp [hn0]
    have hD2_bdd : ∀ ω : Ω, ‖|Dfun n i ω| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro ω
      have hsum_le : (∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) ≤
          (n : ℝ) * (4 * C ^ 2) := by
        calc
          (∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2)
              ≤ ∑ _k : Fin n, (4 * C ^ 2) := by
                apply Finset.sum_le_sum
                intro k hk
                have hq' := hq_abs_uni n hn i (X (k : ℕ) ω) (X (k : ℕ) ω)
                have hq2 : |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ≤ (2 * C) ^ 2 :=
                  by nlinarith [abs_nonneg (q n i (X (k : ℕ) ω) (X (k : ℕ) ω))]
                nlinarith
          _ = (n : ℝ) * (4 * C ^ 2) := by
                simp [Finset.card_univ, Fintype.card_fin]
      have hle := le_trans (hpoint ω)
        (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (n : ℝ)))
      have hone : (1 / (n : ℝ)) * ((n : ℝ) * (4 * C ^ 2)) = 4 * C ^ 2 := by
        field_simp [hn0]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle.trans_eq hone
    have hD2_int : Integrable (fun ω : Ω => |Dfun n i ω| ^ 2) μ :=
      Integrable.of_bound (hD_meas.abs.pow_const 2).aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hD2_bdd)
    have hRHS_int : Integrable
        (fun ω : Ω => (1 / (n : ℝ)) *
          ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2) μ :=
      hsum_int.const_mul _
    have hmono := MeasureTheory.integral_mono hD2_int hRHS_int hpoint
    have hsum_integral :
        (∫ ω : Ω, ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ∂μ) =
          ∑ k : Fin n, ∫ ω : Ω, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ∂μ :=
      MeasureTheory.integral_finset_sum Finset.univ (fun k _ => hqcomp_int k)
    calc
      (∫ ω : Ω, |Dfun n i ω| ^ 2 ∂μ)
          ≤ ∫ ω : Ω, (1 / (n : ℝ)) *
              ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ∂μ := hmono
      _ = (1 / (n : ℝ)) *
            (∑ k : Fin n, ∫ ω : Ω, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| ^ 2 ∂μ) := by
            rw [MeasureTheory.integral_const_mul, hsum_integral]
      _ ≤ (1 / (n : ℝ)) *
            (∑ _k : Fin n, C ^ 2 * (4 * A + 1) * h n) := by
            gcongr with k
            exact hdiag_k_bound n hn i (k : ℕ)
      _ = C ^ 2 * (4 * A + 1) * h n := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn0]
  have hq_prod_integral_le : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      (∫ p : ℝ × ℝ, |q n i p.1 p.2| ^ 2 ∂(ν.prod ν)) ≤
        C ^ 2 * (4 * A + 1) * h n := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hhpos : 0 < h n := hh_pos n (le_trans hN hnN)
    have hhle : h n ≤ 1 := hh_le_one n hn
    have hqsq_meas : Measurable (fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2) :=
      ((hq_joint_meas n i).abs).pow_const 2
    have hqsq_bdd : ∀ p : ℝ × ℝ, ‖|q n i p.1 p.2| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro p
      have hq' := hq_abs_uni n hn i p.1 p.2
      have hq2 : |q n i p.1 p.2| ^ 2 ≤ (2 * C) ^ 2 :=
        by nlinarith [abs_nonneg (q n i p.1 p.2)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hqsq_prod_int : Integrable
        (fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2) (ν.prod ν) :=
      Integrable.of_bound hqsq_meas.aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hqsq_bdd)
    rw [MeasureTheory.integral_prod
      (fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2) hqsq_prod_int]
    let I : ℝ → ℝ := fun y => if |y - x| ≤ h n then (1 : ℝ) else 0
    let R : ℝ → ℝ := fun y => (I y + h n) ^ 2
    let Ay : ℝ → ℝ := fun y => ∫ z : ℝ, |q n i y z| ^ 2 ∂ν
    let By : ℝ → ℝ := fun y => C ^ 2 * R y
    have hI_meas : Measurable I := by
      have hset : MeasurableSet {y : ℝ | |y - x| ≤ h n} :=
        measurableSet_le (measurable_id.sub measurable_const).abs measurable_const
      simpa only [I, Set.indicator_apply, Set.mem_setOf_eq] using
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hset
    have hR_meas : Measurable R := by
      dsimp only [R]
      exact (hI_meas.add measurable_const).pow_const 2
    have hinner_le : ∀ y : ℝ, Ay y ≤ By y := by
      intro y
      have hpairy : Measurable (fun z : ℝ => (y, z)) := by fun_prop
      have hqy_meas : Measurable (fun z : ℝ => q n i y z) :=
        (hq_joint_meas n i).comp hpairy
      have hqz_meas : Measurable (fun z : ℝ => |q n i y z| ^ 2) :=
        hqy_meas.abs.pow_const 2
      have hqz_bdd : ∀ z : ℝ, ‖|q n i y z| ^ 2‖ ≤ 4 * C ^ 2 := by
        intro z
        simpa only [Prod.fst, Prod.snd] using hqsq_bdd (y, z)
      have hqz_int : Integrable (fun z : ℝ => |q n i y z| ^ 2) ν :=
        Integrable.of_bound hqz_meas.aestronglyMeasurable (4 * C ^ 2)
          (Filter.Eventually.of_forall hqz_bdd)
      have hBconst_int : Integrable (fun _ : ℝ => By y) ν := integrable_const _
      have hpoint : ∀ z : ℝ, |q n i y z| ^ 2 ≤ By y := by
        intro z
        dsimp only [By, R, I]
        exact hq_sq_single n hnN i y z
      have hconst_eval : (∫ _ : ℝ, By y ∂ν) = By y := by
        rw [MeasureTheory.integral_const]
        simp [Measure.real_def]
      have hle0 := MeasureTheory.integral_mono hqz_int hBconst_int hpoint
      rwa [hconst_eval] at hle0
    have hA_strong : StronglyMeasurable Ay := by
      dsimp only [Ay]
      apply StronglyMeasurable.integral_prod_right
        (f := fun y z : ℝ => |q n i y z| ^ 2)
      exact hqsq_meas.stronglyMeasurable
    have hRle : ∀ y : ℝ, R y ≤ 4 := by
      intro y
      dsimp only [R]
      have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
      have hI1 : I y ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
      have hle : I y + h n ≤ 2 := by linarith
      have hnon : 0 ≤ I y + h n := by linarith
      nlinarith [hnon, hle]
    have hB_bdd : ∀ y : ℝ, ‖By y‖ ≤ 4 * C ^ 2 := by
      intro y
      have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
      have hRnonneg : 0 ≤ R y := by dsimp only [R]; exact sq_nonneg _
      have hBnonneg : 0 ≤ By y := mul_nonneg (sq_nonneg C) hRnonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hBnonneg]
      dsimp only [By]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hRle y) (sq_nonneg C)
    have hB_int : Integrable By ν :=
      Integrable.of_bound ((measurable_const.mul hR_meas).aestronglyMeasurable)
        (4 * C ^ 2) (Filter.Eventually.of_forall hB_bdd)
    have hA_bdd : ∀ y : ℝ, ‖Ay y‖ ≤ 4 * C ^ 2 := by
      intro y
      have hAnonneg : 0 ≤ Ay y := by
        dsimp only [Ay]
        exact integral_nonneg (fun z => sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hAnonneg]
      refine le_trans (hinner_le y) ?_
      have hI0 : 0 ≤ I y := by dsimp only [I]; split_ifs <;> norm_num
      have hRnonneg : 0 ≤ R y := by dsimp only [R]; exact sq_nonneg _
      dsimp only [By]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hRle y) (sq_nonneg C)
    have hA_int : Integrable Ay ν :=
      Integrable.of_bound hA_strong.aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hA_bdd)
    have houter := MeasureTheory.integral_mono hA_int hB_int hinner_le
    have hB_integral : (∫ y : ℝ, By y ∂ν) = C ^ 2 * (∫ y : ℝ, R y ∂ν) := by
      dsimp only [By]
      rw [MeasureTheory.integral_const_mul]
    have hR_integral_le :
        (∫ y : ℝ, R y ∂ν) ≤ (4 * A + 1) * h n := by
      dsimp only [R, I]
      exact hR_int_le n hn
    calc
      (∫ y : ℝ, (∫ z : ℝ, |q n i y z| ^ 2 ∂ν) ∂ν)
          = ∫ y : ℝ, Ay y ∂ν := rfl
      _ ≤ ∫ y : ℝ, By y ∂ν := houter
      _ = C ^ 2 * (∫ y : ℝ, R y ∂ν) := hB_integral
      _ ≤ C ^ 2 * ((4 * A + 1) * h n) := by
            gcongr
      _ = C ^ 2 * (4 * A + 1) * h n := by ring
  have hf_prod_integral_le : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      (∫ p : ℝ × ℝ, |f n i p.1 p.2| ^ 2 ∂(ν.prod ν)) ≤
        4 * (C ^ 2 * (4 * A + 1) * h n) := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hq2_meas : Measurable (fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2) :=
      ((hq_joint_meas n i).abs).pow_const 2
    have hq2_bdd : ∀ p : ℝ × ℝ, ‖|q n i p.1 p.2| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro p
      have hq' := hq_abs_uni n hn i p.1 p.2
      have hq2 : |q n i p.1 p.2| ^ 2 ≤ (2 * C) ^ 2 :=
        by nlinarith [abs_nonneg (q n i p.1 p.2)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hq2_int : Integrable (fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2) (ν.prod ν) :=
      Integrable.of_bound hq2_meas.aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hq2_bdd)
    have hswap : Measurable (fun p : ℝ × ℝ => (p.2, p.1)) := by fun_prop
    have hq2swap_meas : Measurable (fun p : ℝ × ℝ => |q n i p.2 p.1| ^ 2) :=
      ((hq_joint_meas n i).comp hswap).abs.pow_const 2
    have hq2swap_bdd : ∀ p : ℝ × ℝ, ‖|q n i p.2 p.1| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro p
      have hq' := hq_abs_uni n hn i p.2 p.1
      have hq2 : |q n i p.2 p.1| ^ 2 ≤ (2 * C) ^ 2 :=
        by nlinarith [abs_nonneg (q n i p.2 p.1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hq2swap_int : Integrable
        (fun p : ℝ × ℝ => |q n i p.2 p.1| ^ 2) (ν.prod ν) :=
      Integrable.of_bound hq2swap_meas.aestronglyMeasurable (4 * C ^ 2)
        (Filter.Eventually.of_forall hq2swap_bdd)
    have hf2_meas : Measurable (fun p : ℝ × ℝ => |f n i p.1 p.2| ^ 2) :=
      ((hf_joint_meas n i).abs).pow_const 2
    have hf2_bdd : ∀ p : ℝ × ℝ, ‖|f n i p.1 p.2| ^ 2‖ ≤ 16 * C ^ 2 := by
      intro p
      dsimp only [f]
      have hq1' := hq_abs_uni n hn i p.1 p.2
      have hq2' := hq_abs_uni n hn i p.2 p.1
      have htri := abs_add_le
        (q n i p.1 p.2) (q n i p.2 p.1)
      have hf_abs : |q n i p.1 p.2 + q n i p.2 p.1| ≤ 4 * C := by
        linarith
      have hsq : |q n i p.1 p.2 + q n i p.2 p.1| ^ 2 ≤ (4 * C) ^ 2 := by
        nlinarith [abs_nonneg (q n i p.1 p.2 + q n i p.2 p.1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hf2_int : Integrable (fun p : ℝ × ℝ => |f n i p.1 p.2| ^ 2) (ν.prod ν) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable (16 * C ^ 2)
        (Filter.Eventually.of_forall hf2_bdd)
    have hrhs_int : Integrable
        (fun p : ℝ × ℝ => 2 * |q n i p.1 p.2| ^ 2 + 2 * |q n i p.2 p.1| ^ 2)
        (ν.prod ν) :=
      (hq2_int.const_mul 2).add (hq2swap_int.const_mul 2)
    have hpoint : ∀ p : ℝ × ℝ, |f n i p.1 p.2| ^ 2 ≤
        2 * |q n i p.1 p.2| ^ 2 + 2 * |q n i p.2 p.1| ^ 2 := by
      intro p
      dsimp only [f]
      have htri := abs_add_le (q n i p.1 p.2) (q n i p.2 p.1)
      have ha := abs_nonneg (q n i p.1 p.2)
      have hb := abs_nonneg (q n i p.2 p.1)
      have hsum_nonneg := abs_nonneg (q n i p.1 p.2 + q n i p.2 p.1)
      have hsquare : |q n i p.1 p.2 + q n i p.2 p.1| ^ 2 ≤
          (|q n i p.1 p.2| + |q n i p.2 p.1|) ^ 2 := by
        nlinarith [htri, hsum_nonneg, ha, hb]
      have h2 : (|q n i p.1 p.2| + |q n i p.2 p.1|) ^ 2 ≤
          2 * |q n i p.1 p.2| ^ 2 + 2 * |q n i p.2 p.1| ^ 2 := by
        nlinarith [sq_nonneg (|q n i p.1 p.2| - |q n i p.2 p.1|)]
      exact le_trans hsquare h2
    have hmono := MeasureTheory.integral_mono hf2_int hrhs_int hpoint
    have hrhs_integral :
        (∫ p : ℝ × ℝ,
          2 * |q n i p.1 p.2| ^ 2 + 2 * |q n i p.2 p.1| ^ 2 ∂(ν.prod ν)) =
        2 * (∫ p : ℝ × ℝ, |q n i p.1 p.2| ^ 2 ∂(ν.prod ν)) +
          2 * (∫ p : ℝ × ℝ, |q n i p.2 p.1| ^ 2 ∂(ν.prod ν)) := by
      rw [MeasureTheory.integral_add (hq2_int.const_mul 2) (hq2swap_int.const_mul 2)]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hswap_integral :
        (∫ p : ℝ × ℝ, |q n i p.2 p.1| ^ 2 ∂(ν.prod ν)) =
          ∫ p : ℝ × ℝ, |q n i p.1 p.2| ^ 2 ∂(ν.prod ν) := by
      simpa only [Function.comp_def, Prod.swap_prod_mk] using
        (MeasureTheory.integral_prod_swap
          (μ := ν) (ν := ν)
          (f := fun p : ℝ × ℝ => |q n i p.1 p.2| ^ 2))
    calc
      (∫ p : ℝ × ℝ, |f n i p.1 p.2| ^ 2 ∂(ν.prod ν))
          ≤ ∫ p : ℝ × ℝ,
              2 * |q n i p.1 p.2| ^ 2 + 2 * |q n i p.2 p.1| ^ 2 ∂(ν.prod ν) := hmono
      _ = 2 * (∫ p : ℝ × ℝ, |q n i p.1 p.2| ^ 2 ∂(ν.prod ν)) +
            2 * (∫ p : ℝ × ℝ, |q n i p.2 p.1| ^ 2 ∂(ν.prod ν)) := hrhs_integral
      _ = 4 * (∫ p : ℝ × ℝ, |q n i p.1 p.2| ^ 2 ∂(ν.prod ν)) := by
            rw [hswap_integral]
            ring
      _ ≤ 4 * (C ^ 2 * (4 * A + 1) * h n) := by
            gcongr
            exact hq_prod_integral_le n hn i
  have hS_bound : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      Integrable (fun ω : Ω => |Sfun n i ω| ^ 2) μ ∧
        (∫ ω : Ω, |Sfun n i ω| ^ 2 ∂μ) ≤
          2 * (C ^ 2 * (4 * A + 1) * h n) := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hn2 : 2 ≤ n := le_trans hNU_two hn
    let Y : Fin n → Ω → ℝ := fun k => X (k : ℕ)
    have hY_meas : ∀ k : Fin n, Measurable (Y k) := fun k => hX_meas (k : ℕ)
    have hY_indep : iIndepFun Y μ :=
      ProbabilityTheory.iIndepFun.precomp
        (f := X) (g := fun k : Fin n => (k : ℕ)) Fin.val_injective hX_indep
    have hY_law : ∀ k : Fin n, HasLaw (Y k) ν μ := fun k => hX_law (k : ℕ)
    have hchild :=
      degenerate_symmetric_unordered_pair_moment_d1602339
        (μ := μ) (ν := ν) (n := n) (hn := hn2)
        (Y := Y) hY_meas hY_indep hY_law
        (q := fun p : ℝ × ℝ => q n i p.1 p.2)
        (hq_meas := hq_joint_meas n i)
        (hq_bounded := ⟨2 * C, fun y z => by
          simpa only [Prod.fst, Prod.snd] using hq_abs_uni n hn i y z⟩)
        (hq_mean_left := hq_mean_left n hnN i)
        (hq_mean_right := hq_mean_right n hnN i)
    have hSmem : MemLp (Sfun n i) 2 μ := by
      simpa only [Sfun, f, Y, one_div] using hchild.1
    have hSsq_int : Integrable (fun ω : Ω => |Sfun n i ω| ^ 2) μ := by
      simpa only [sq_abs] using hSmem.integrable_sq
    have hSchild :
        (∫ ω : Ω, |Sfun n i ω| ^ 2 ∂μ) ≤
          (1 / 2) *
            (∫ y : ℝ, (∫ z : ℝ, |f n i y z| ^ 2 ∂ν) ∂ν) := by
      simpa only [Sfun, f, Y, one_div] using hchild.2.2
    have hf2_int : Integrable
        (fun p : ℝ × ℝ => |f n i p.1 p.2| ^ 2) (ν.prod ν) := by
      have hf2_meas : Measurable (fun p : ℝ × ℝ => |f n i p.1 p.2| ^ 2) :=
        ((hf_joint_meas n i).abs).pow_const 2
      have hf2_bdd : ∀ p : ℝ × ℝ, ‖|f n i p.1 p.2| ^ 2‖ ≤ 16 * C ^ 2 := by
        intro p
        dsimp only [f]
        have hq1' := hq_abs_uni n hn i p.1 p.2
        have hq2' := hq_abs_uni n hn i p.2 p.1
        have htri := abs_add_le (q n i p.1 p.2) (q n i p.2 p.1)
        have hf_abs : |q n i p.1 p.2 + q n i p.2 p.1| ≤ 4 * C := by linarith
        have hsum_nonneg := abs_nonneg (q n i p.1 p.2 + q n i p.2 p.1)
        have hsq : |q n i p.1 p.2 + q n i p.2 p.1| ^ 2 ≤ (4 * C) ^ 2 := by
          nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith
      exact Integrable.of_bound hf2_meas.aestronglyMeasurable (16 * C ^ 2)
        (Filter.Eventually.of_forall hf2_bdd)
    have hdouble_eq :
        (∫ y : ℝ, (∫ z : ℝ, |f n i y z| ^ 2 ∂ν) ∂ν) =
          ∫ p : ℝ × ℝ, |f n i p.1 p.2| ^ 2 ∂(ν.prod ν) :=
      (MeasureTheory.integral_prod
        (fun p : ℝ × ℝ => |f n i p.1 p.2| ^ 2) hf2_int).symm
    have hdouble_le :
        (∫ y : ℝ, (∫ z : ℝ, |f n i y z| ^ 2 ∂ν) ∂ν) ≤
          4 * (C ^ 2 * (4 * A + 1) * h n) := by
      rw [hdouble_eq]
      exact hf_prod_integral_le n hn i
    refine ⟨hSsq_int, ?_⟩
    calc
      (∫ ω : Ω, |Sfun n i ω| ^ 2 ∂μ)
          ≤ (1 / 2) *
              (∫ y : ℝ, (∫ z : ℝ, |f n i y z| ^ 2 ∂ν) ∂ν) := hSchild
      _ ≤ (1 / 2) * (4 * (C ^ 2 * (4 * A + 1) * h n)) := by
            gcongr
      _ = 2 * (C ^ 2 * (4 * A + 1) * h n) := by ring
  have hD2_int_all : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      Integrable (fun ω : Ω => |Dfun n i ω| ^ 2) μ := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hn1 : 1 ≤ n := le_trans hN hnN
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
    have hqcomp_meas : ∀ k : Fin n,
        Measurable (fun ω : Ω => q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) := by
      intro k
      have hpair : Measurable (fun ω : Ω => (X (k : ℕ) ω, X (k : ℕ) ω)) := by fun_prop
      exact (hq_joint_meas n i).comp hpair
    have hD_meas : Measurable (Dfun n i) := by
      dsimp only [Dfun]
      exact measurable_const.mul (Finset.measurable_sum _ (fun k _ => hqcomp_meas k))
    have hD_abs : ∀ ω : Ω, |Dfun n i ω| ≤ 2 * C := by
      intro ω
      have hcoef : 0 ≤ 1 / (n : ℝ) := by positivity
      dsimp only [Dfun]
      calc
        |(1 / (n : ℝ)) *
            ∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)|
            = (1 / (n : ℝ)) *
                |∑ k : Fin n, q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| := by
              rw [abs_mul, abs_of_nonneg hcoef]
        _ ≤ (1 / (n : ℝ)) *
              ∑ k : Fin n, |q n i (X (k : ℕ) ω) (X (k : ℕ) ω)| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, (2 * C) := by
              gcongr with k
              exact hq_abs_uni n hn i (X (k : ℕ) ω) (X (k : ℕ) ω)
        _ = 2 * C := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              field_simp [hn0]
    have hD2_bdd : ∀ ω : Ω, ‖|Dfun n i ω| ^ 2‖ ≤ 4 * C ^ 2 := by
      intro ω
      have hD' := hD_abs ω
      have hsq : |Dfun n i ω| ^ 2 ≤ (2 * C) ^ 2 :=
        by nlinarith [abs_nonneg (Dfun n i ω)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    exact Integrable.of_bound (hD_meas.abs.pow_const 2).aestronglyMeasurable
      (4 * C ^ 2) (Filter.Eventually.of_forall hD2_bdd)
  have hS_meas_all : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      Measurable (Sfun n i) := by
    intro n hn i
    have hfcomp_meas : ∀ p : Fin n × Fin n,
        Measurable (fun ω : Ω => f n i (X (p.1 : ℕ) ω) (X (p.2 : ℕ) ω)) := by
      intro p
      have hpair : Measurable
          (fun ω : Ω => (X (p.1 : ℕ) ω, X (p.2 : ℕ) ω)) := by fun_prop
      exact (hf_joint_meas n i).comp hpair
    dsimp only [Sfun]
    exact measurable_const.mul
      (Finset.measurable_sum _ (fun p _ => hfcomp_meas p))
  have hU_meas_all : ∀ (n : ℕ), NU ≤ n → ∀ i : Fin (p + 1),
      Measurable (Uₙ n i) := by
    intro n hn i
    have hnN : N ≤ n := le_trans hNU_N hn
    have hn1 : 1 ≤ n := le_trans hN hnN
    have hD_meas : Measurable (Dfun n i) := by
      have hqcomp_meas : ∀ k : Fin n,
          Measurable (fun ω : Ω => q n i (X (k : ℕ) ω) (X (k : ℕ) ω)) := by
        intro k
        have hpair : Measurable (fun ω : Ω => (X (k : ℕ) ω, X (k : ℕ) ω)) := by fun_prop
        exact (hq_joint_meas n i).comp hpair
      dsimp only [Dfun]
      exact measurable_const.mul (Finset.measurable_sum _ (fun k _ => hqcomp_meas k))
    have heq : Uₙ n i = fun ω => Dfun n i ω + Sfun n i ω := by
      funext ω
      exact hU_split n hn1 i ω
    rw [heq]
    exact hD_meas.add (hS_meas_all n hn i)
  refine ⟨6 * ((p : ℝ) + 1) * (C ^ 2 * (4 * A + 1)), ?_, NU, hNU_N, ?_⟩
  · have h4A : 0 ≤ 4 * A + 1 := by nlinarith
    positivity
  intro n hn
  have hnN : N ≤ n := le_trans hNU_N hn
  have hn1 : 1 ≤ n := le_trans hN hnN
  have hUi : ∀ i : Fin (p + 1),
      Integrable (fun ω : Ω => |Uₙ n i ω| ^ 2) μ ∧
        (∫ ω : Ω, |Uₙ n i ω| ^ 2 ∂μ) ≤
          6 * (C ^ 2 * (4 * A + 1) * h n) := by
    intro i
    have hSbi := hS_bound n hn i
    have hD2int := hD2_int_all n hn i
    have hDle := hD_bound n hn i
    have hS2int := hSbi.1
    have hSle := hSbi.2
    have hRHS_int : Integrable
        (fun ω : Ω => 2 * |Dfun n i ω| ^ 2 + 2 * |Sfun n i ω| ^ 2) μ :=
      (hD2int.const_mul 2).add (hS2int.const_mul 2)
    have hpoint : ∀ ω : Ω, |Uₙ n i ω| ^ 2 ≤
        2 * |Dfun n i ω| ^ 2 + 2 * |Sfun n i ω| ^ 2 := by
      intro ω
      rw [hU_split n hn1 i ω]
      have htri := abs_add_le (Dfun n i ω) (Sfun n i ω)
      have ha := abs_nonneg (Dfun n i ω)
      have hb := abs_nonneg (Sfun n i ω)
      have hsum_nonneg := abs_nonneg (Dfun n i ω + Sfun n i ω)
      have hsq : |Dfun n i ω + Sfun n i ω| ^ 2 ≤
          (|Dfun n i ω| + |Sfun n i ω|) ^ 2 := by
        nlinarith [htri, hsum_nonneg, ha, hb]
      have h2 : (|Dfun n i ω| + |Sfun n i ω|) ^ 2 ≤
          2 * |Dfun n i ω| ^ 2 + 2 * |Sfun n i ω| ^ 2 := by
        nlinarith [sq_nonneg (|Dfun n i ω| - |Sfun n i ω|)]
      exact le_trans hsq h2
    have hU2meas :
        AEStronglyMeasurable (fun ω : Ω => |Uₙ n i ω| ^ 2) μ :=
      ((hU_meas_all n hn i).abs.pow_const 2).aestronglyMeasurable
    have hU2int : Integrable (fun ω : Ω => |Uₙ n i ω| ^ 2) μ := by
      apply Integrable.mono' hRHS_int hU2meas
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint ω
    have hmono := MeasureTheory.integral_mono hU2int hRHS_int hpoint
    have hRHS_eval :
        (∫ ω : Ω, 2 * |Dfun n i ω| ^ 2 + 2 * |Sfun n i ω| ^ 2 ∂μ) =
          2 * (∫ ω : Ω, |Dfun n i ω| ^ 2 ∂μ) +
            2 * (∫ ω : Ω, |Sfun n i ω| ^ 2 ∂μ) := by
      rw [MeasureTheory.integral_add (hD2int.const_mul 2) (hS2int.const_mul 2)]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    refine ⟨hU2int, ?_⟩
    calc
      (∫ ω : Ω, |Uₙ n i ω| ^ 2 ∂μ)
          ≤ ∫ ω : Ω,
              2 * |Dfun n i ω| ^ 2 + 2 * |Sfun n i ω| ^ 2 ∂μ := hmono
      _ = 2 * (∫ ω : Ω, |Dfun n i ω| ^ 2 ∂μ) +
            2 * (∫ ω : Ω, |Sfun n i ω| ^ 2 ∂μ) := hRHS_eval
      _ ≤ 2 * (C ^ 2 * (4 * A + 1) * h n) +
            2 * (2 * (C ^ 2 * (4 * A + 1) * h n)) := by
            nlinarith [hDle, hSle]
      _ = 6 * (C ^ 2 * (4 * A + 1) * h n) := by ring
  have hsum_int : Integrable
      (fun ω : Ω => ∑ i : Fin (p + 1), |Uₙ n i ω| ^ 2) μ :=
    MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => (hUi i).1)
  refine ⟨hsum_int, ?_⟩
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => (hUi i).1)]
  calc
    (∑ i : Fin (p + 1), ∫ ω : Ω, |Uₙ n i ω| ^ 2 ∂μ)
        ≤ ∑ _i : Fin (p + 1),
            6 * (C ^ 2 * (4 * A + 1) * h n) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (hUi i).2
    _ = ((p : ℝ) + 1) * (6 * (C ^ 2 * (4 * A + 1) * h n)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num
    _ = 6 * ((p : ℝ) + 1) * (C ^ 2 * (4 * A + 1)) * h n := by ring
  /- @proof-region region.target-node.session.d6712ad21c4bd595 end -/

end Statlib.Imported

