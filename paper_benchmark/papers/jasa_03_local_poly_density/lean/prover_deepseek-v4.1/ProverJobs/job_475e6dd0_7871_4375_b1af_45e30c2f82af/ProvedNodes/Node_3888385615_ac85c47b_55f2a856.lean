import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2235203748_23df53f6_67012304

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
theorem single_summand_l2_deviation_bound_v2_ac85c47b : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    let T : ℕ → ℕ → Ω → Fin (p + 1) → ℝ :=
      fun n k ω j =>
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
          K u
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      ∫ ω, ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2 ∂μ ≤
        C * (h n) ^ (2 * p + 3) := by
  /- @proof-region region.target-node.session.c89def5b072a0aa2 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_law
    hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  obtain ⟨C₀, hC₀, N₀, hC₀_bound⟩ :=
    coordinatewise_summand_l2_bound_23df53f6 μ ν X p hp x hx_support h_support_smooth
      K h hX_meas hX_law hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  let T : ℕ → ℕ → Ω → Fin (p + 1) → ℝ := fun n k ω j =>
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
      K u
  change ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
    ∫ ω, ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2 ∂μ ≤
      C * (h n) ^ (2 * p + 3)
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hu' : u ∉ Function.support K := by
      intro hmem
      apply hu
      rw [← hK_support]
      exact subset_closure hmem
    simpa [Function.mem_support] using hu'
  have hK_bdd : ∃ M : ℝ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, |K u| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hK_cont
    refine ⟨M, fun u hu => ?_⟩
    simpa [Real.norm_eq_abs] using hM u hu
  have hF_abs : ∀ y : ℝ,
      |Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
    intro y
    unfold Statlib.StatFoundation.Convergence.populationCDF
    rw [abs_le]
    constructor
    · linarith [ENNReal.toReal_nonneg (a := ν (Set.Iic y))]
    · have hle : ν (Set.Iic y) ≤ 1 := by
        simpa using measure_mono (μ := ν) (Set.subset_univ (Set.Iic y))
      have htop : (1 : ENNReal) ≠ ⊤ := by simp
      simpa using ENNReal.toReal_mono htop hle
  obtain ⟨MK, hMK⟩ := hK_bdd
  have hT_bdd : ∀ (n k : ℕ) (j : Fin (p + 1)), ∃ B : ℝ, 0 ≤ B ∧
      ∀ ω : Ω, |T n k ω j| ≤ B := by
    intro n k j
    let c : ℕ → ℝ := fun l =>
      (h n) ^ l *
        iteratedDerivWithin l
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) x /
        (Nat.factorial l : ℝ)
    let B : ℝ := (1 + ∑ l ∈ Finset.range (p + 1), |c l|) * |MK|
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (p + 1), |c l| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (by linarith) (abs_nonneg MK)
    refine ⟨B, hB_nonneg, ?_⟩
    intro ω
    set u : ℝ := (X k ω - x) / h n
    change |u ^ (j : ℕ) *
      (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
        ∑ l ∈ Finset.range (p + 1), u ^ l * c l) * K u| ≤ B
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      have hsum_bound :
          |∑ l ∈ Finset.range (p + 1), u ^ l * c l| ≤
            ∑ l ∈ Finset.range (p + 1), |c l| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul, abs_pow]
        have hpow : |u| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg u) hu_abs
        nlinarith [abs_nonneg (c l), hpow]
      have hbracket :
          |Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
              ∑ l ∈ Finset.range (p + 1), u ^ l * c l| ≤
            1 + ∑ l ∈ Finset.range (p + 1), |c l| := by
        have h := abs_sub
          (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω))
          (∑ l ∈ Finset.range (p + 1), u ^ l * c l)
        have hF := hF_abs (X k ω)
        linarith
      have huj : |u ^ (j : ℕ)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) hu_abs
      have hK_abs : |K u| ≤ |MK| := (hMK u hu).trans (le_abs_self MK)
      have h1 : |u ^ (j : ℕ)| * |Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1), u ^ l * c l| ≤
          1 * |Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1), u ^ l * c l| :=
        mul_le_mul_of_nonneg_right huj (abs_nonneg _)
      have h2 : (1 * |Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1), u ^ l * c l|) ≤
          1 * (1 + ∑ l ∈ Finset.range (p + 1), |c l|) := by
        nlinarith [abs_nonneg (Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
          ∑ l ∈ Finset.range (p + 1), u ^ l * c l), hbracket,
          abs_nonneg (MK), hsum_nonneg]
      have h3 : |u ^ (j : ℕ)| * |Statlib.StatFoundation.Convergence.populationCDF ν (X k ω) -
            ∑ l ∈ Finset.range (p + 1), u ^ l * c l| * |K u| ≤
          (1 * (1 + ∑ l ∈ Finset.range (p + 1), |c l|)) * |K u| := by
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
      have h4 : (1 * (1 + ∑ l ∈ Finset.range (p + 1), |c l|)) * |K u| ≤
          (1 * (1 + ∑ l ∈ Finset.range (p + 1), |c l|)) * |MK| := by
        apply mul_le_mul_of_nonneg_left hK_abs
        linarith
      rw [abs_mul, abs_mul]
      simpa [B, mul_assoc] using h3.trans h4
    · rw [hK_zero u hu]
      simp only [mul_zero, abs_zero]
      exact hB_nonneg
  have hT_sq_int : ∀ (n : ℕ), N₀ ≤ n → ∀ (k : ℕ) (j : Fin (p + 1)),
      Integrable (fun ω : Ω => |T n k ω j| ^ 2) μ := by
    intro n hn k j
    have hf_int : Integrable (fun ω : Ω => T n k ω j) μ :=
      (hC₀_bound n hn k j).1
    obtain ⟨B, _, hB⟩ := hT_bdd n k j
    have hmul : Integrable (fun ω : Ω => T n k ω j * T n k ω j) μ :=
      MeasureTheory.Integrable.bdd_mul (μ := μ)
        (f := fun ω : Ω => T n k ω j) (g := fun ω : Ω => T n k ω j) (c := B)
        hf_int hf_int.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun ω => by
          simpa [Real.norm_eq_abs] using hB ω))
    simpa [sq] using hmul
  have hcoord_center : ∀ (n : ℕ), N₀ ≤ n → ∀ (k : ℕ) (j : Fin (p + 1)),
      ∫ ω, |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2 ∂μ ≤
        ∫ ω, |T n k ω j| ^ 2 ∂μ := by
    intro n hn k j
    have hInt_vec : Integrable (fun ω' : Ω => T n k ω') μ :=
      MeasureTheory.integrable_pi_iff.mpr (fun i => (hC₀_bound n hn k i).1)
    have hproj : (∫ ω', T n k ω' ∂μ) j = ∫ ω', T n k ω' j ∂μ := by
      have h := ContinuousLinearMap.integral_comp_comm
        (μ := μ) (L := ContinuousLinearMap.proj (R := ℝ) j)
        (φ := fun ω' : Ω => T n k ω') hInt_vec
      simpa using h.symm
    rw [hproj]
    let f : Ω → ℝ := fun ω => T n k ω j
    let mj : ℝ := ∫ ω', f ω' ∂μ
    change ∫ ω, |f ω - mj| ^ 2 ∂μ ≤ ∫ ω, |f ω| ^ 2 ∂μ
    have hf : Integrable f μ := by
      simpa [f] using (hC₀_bound n hn k j).1
    have hf2_abs : Integrable (fun ω => |f ω| ^ 2) μ := by
      simpa [f] using hT_sq_int n hn k j
    have hf2 : Integrable (fun ω => f ω ^ 2) μ := by
      simpa [sq_abs] using hf2_abs
    have hlin : Integrable (fun ω => (2 * mj) * f ω) μ := hf.const_mul (2 * mj)
    have hconst : Integrable (fun _ : Ω => mj ^ 2) μ := integrable_const (mj ^ 2)
    have hfun : (fun ω => |f ω - mj| ^ 2) =
        fun ω => f ω ^ 2 - (2 * mj) * f ω + mj ^ 2 := by
      funext ω
      rw [sq_abs]
      ring
    rw [hfun]
    change ∫ ω, ((fun ω => f ω ^ 2) - (fun ω => (2 * mj) * f ω)) ω +
        (fun _ : Ω => mj ^ 2) ω ∂μ ≤ _
    rw [integral_add (hf2.sub hlin) hconst]
    change (∫ a, f a ^ 2 - (2 * mj) * f a ∂μ) +
      (∫ a, mj ^ 2 ∂μ) ≤ _
    rw [integral_sub hf2 hlin]
    simp [MeasureTheory.integral_const_mul, MeasureTheory.integral_const, f, mj]
    nlinarith [sq_nonneg mj]
  have hcenter_sq_int : ∀ (n : ℕ), N₀ ≤ n → ∀ (k : ℕ) (j : Fin (p + 1)),
      Integrable (fun ω : Ω =>
        |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2) μ := by
    intro n hn k j
    have hInt_vec : Integrable (fun ω' : Ω => T n k ω') μ :=
      MeasureTheory.integrable_pi_iff.mpr (fun i => (hC₀_bound n hn k i).1)
    have hproj : (∫ ω', T n k ω' ∂μ) j = ∫ ω', T n k ω' j ∂μ := by
      have h := ContinuousLinearMap.integral_comp_comm
        (μ := μ) (L := ContinuousLinearMap.proj (R := ℝ) j)
        (φ := fun ω' : Ω => T n k ω') hInt_vec
      simpa using h.symm
    rw [hproj]
    let f : Ω → ℝ := fun ω => T n k ω j
    let mj : ℝ := ∫ ω', f ω' ∂μ
    change Integrable (fun ω => |f ω - mj| ^ 2) μ
    have hf : Integrable f μ := by
      simpa [f] using (hC₀_bound n hn k j).1
    have hf2_abs : Integrable (fun ω => |f ω| ^ 2) μ := by
      simpa [f] using hT_sq_int n hn k j
    have hf2 : Integrable (fun ω => f ω ^ 2) μ := by
      simpa [sq_abs] using hf2_abs
    have hlin : Integrable (fun ω => (2 * mj) * f ω) μ := hf.const_mul (2 * mj)
    have hconst : Integrable (fun _ : Ω => mj ^ 2) μ := integrable_const (mj ^ 2)
    have hfun : (fun ω => |f ω - mj| ^ 2) =
        fun ω => f ω ^ 2 - (2 * mj) * f ω + mj ^ 2 := by
      funext ω
      rw [sq_abs]
      ring
    rw [hfun]
    exact (hf2.sub hlin).add hconst
  refine ⟨(((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) * C₀), ?_, N₀, ?_⟩
  · have hP : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos hP hP) hC₀
  · intro n hn k
    have hInt_coord : ∀ j : Fin (p + 1), Integrable (fun ω : Ω => T n k ω j) μ :=
      fun j => (hC₀_bound n hn k j).1
    have hInt_vec : Integrable (fun ω : Ω => T n k ω) μ :=
      MeasureTheory.integrable_pi_iff.mpr hInt_coord
    have hcoord_sq_int : ∀ j : Fin (p + 1),
        Integrable (fun ω : Ω =>
          |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2) μ :=
      fun j => hcenter_sq_int n hn k j
    have hsum_int : Integrable (fun ω : Ω =>
        ∑ j : Fin (p + 1),
          |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2) μ :=
      MeasureTheory.integrable_finset_sum (μ := μ) (s := Finset.univ)
        (f := fun (j : Fin (p + 1)) (ω : Ω) =>
          |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2)
        (fun j _ => hcoord_sq_int j)
    have hRHS_int : Integrable (fun ω : Ω =>
        ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
          |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2) μ :=
      hsum_int.const_mul ((p + 1 : ℕ) : ℝ)
    have hpoint : ∀ ω : Ω,
        ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2 ≤
          ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
            |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2 := by
      intro ω
      let v : Fin (p + 1) → ℝ := T n k ω - (∫ ω', T n k ω' ∂μ)
      have hnorm :=
        Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs (p + 1) v
      have hsum_nonneg : 0 ≤ ∑ i : Fin (p + 1), |v i| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hsquare := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin (p + 1) => |v i|)
      have h1 : ‖v‖ ^ 2 ≤ (∑ i : Fin (p + 1), |v i|) ^ 2 := by
        nlinarith [hnorm, norm_nonneg v, hsum_nonneg]
      have h2 : (∑ i : Fin (p + 1), |v i|) ^ 2 ≤
          ((Finset.univ : Finset (Fin (p + 1))).card : ℝ) *
            ∑ i : Fin (p + 1), |v i| ^ 2 := by
        simpa using hsquare
      have h3 : ((Finset.univ : Finset (Fin (p + 1))).card : ℝ) =
          ((p + 1 : ℕ) : ℝ) := by simp
      simpa [v, h3] using h1.trans h2
    have hAE : AEStronglyMeasurable (fun ω : Ω =>
        ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2) μ := by
      have hsub : AEStronglyMeasurable (fun ω : Ω =>
          T n k ω - (∫ ω', T n k ω' ∂μ)) μ :=
        hInt_vec.aestronglyMeasurable.sub
          (MeasureTheory.aestronglyMeasurable_const
            (μ := μ) (b := (∫ ω', T n k ω' ∂μ)))
      exact (hsub.norm).pow 2
    have hInt_norm : Integrable (fun ω : Ω =>
        ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2) μ :=
      MeasureTheory.Integrable.mono' hRHS_int hAE
        (Filter.Eventually.of_forall (fun ω => by
          have hs : 0 ≤ ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2 :=
            sq_nonneg (‖T n k ω - (∫ ω', T n k ω' ∂μ)‖)
          simpa [Real.norm_eq_abs, abs_of_nonneg hs] using hpoint ω))
    calc
      ∫ ω, ‖T n k ω - (∫ ω', T n k ω' ∂μ)‖ ^ 2 ∂μ
          ≤ ∫ ω, ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
              |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2 ∂μ :=
            MeasureTheory.integral_mono hInt_norm hRHS_int hpoint
      _ = ((p + 1 : ℕ) : ℝ) * ∫ ω, ∑ j : Fin (p + 1),
              |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2 ∂μ := by
            rw [MeasureTheory.integral_const_mul]
      _ = ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
              ∫ ω, |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2 ∂μ := by
            rw [MeasureTheory.integral_finset_sum (μ := μ) (s := Finset.univ)
              (f := fun (j : Fin (p + 1)) (ω : Ω) =>
                |T n k ω j - (∫ ω', T n k ω' ∂μ) j| ^ 2)
              (fun j _ => hcoord_sq_int j)]
      _ ≤ ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
              C₀ * (h n) ^ (2 * p + 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro j _
            exact (hcoord_center n hn k j).trans ((hC₀_bound n hn k j).2)
      _ = (((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) * C₀) *
              (h n) ^ (2 * p + 3) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
  /- @proof-region region.target-node.session.c89def5b072a0aa2 end -/

end Statlib.Imported

