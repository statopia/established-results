import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1721455645_74fd2dd7_261d0241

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
theorem gram_matrix_big_o_in_probability_7eee932c : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩
        Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ) (h : ℕ → ℝ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hX_support : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous
      (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop)
    (N : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ → ℝ)
    (hN_nonneg : ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, 0 ≤ N A)
    (hN_smul : ∀ (c : ℝ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
      N (c • A) = |c| * N A)
    (hN_add : ∀ A B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      N (A + B) ≤ N A + N B),
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧
      ∀ n : ℕ, n0 ≤ n →
        (μ {ω : Ω |
          M * (h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))) <
            N (Matrix.of (fun (a b : Fin (p + 1)) =>
              (((n : ℝ) * h n)⁻¹ *
                  (∑ i ∈ Finset.range n,
                    ((((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
                      K ((X i ω - x) / h n)))) -
                densityAt ν x *
                  (∫ u in scaledSupport ν x (h n),
                    (u ^ ((a : ℕ) + (b : ℕ))) * K u)))}).toReal < ε := by
  /- @proof-region region.target-node.session.800a204f62a3fa3a begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h
    hX_meas hX_indep hX_ident hX_law hX_support hF_cont hf_pos
    hK_nonneg hK_cont hK_support hh_pos hh_zero hh_bal
    N hN_nonneg hN_smul hN_add ε hε
  let r : ℕ → ℝ := fun n => h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))
  let E : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun n ω => Matrix.of (fun a b : Fin (p + 1) =>
      (((n : ℝ) * h n)⁻¹ *
        (∑ i ∈ Finset.range n,
          ((((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
            K ((X i ω - x) / h n)))) -
      densityAt ν x *
        (∫ u in scaledSupport ν x (h n),
          (u ^ ((a : ℕ) + (b : ℕ))) * K u))
  let ι := Fin (p + 1) × Fin (p + 1)
  have hentry : ∀ ij : ι,
      ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n →
          Integrable (fun ω : Ω =>
            ((((n : ℝ) * h n)⁻¹ *
                (∑ i ∈ Finset.range n,
                  ((((X i ω - x) / h n) ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) *
                    K ((X i ω - x) / h n)))) -
              densityAt ν x *
                (∫ u in scaledSupport ν x (h n),
                  (u ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) * K u)) ^ 2) μ ∧
          (∫ ω : Ω,
              ((((n : ℝ) * h n)⁻¹ *
                  (∑ i ∈ Finset.range n,
                    ((((X i ω - x) / h n) ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) *
                      K ((X i ω - x) / h n)))) -
                densityAt ν x *
                  (∫ u in scaledSupport ν x (h n),
                    (u ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) * K u)) ^ 2 ∂μ ≤
            C * (h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))) ^ 2) := by
    intro ij
    exact entry_second_moment_bound_74fd2dd7 μ ν X p hp x hx_support h_support_smooth
      K h hX_meas hX_indep hX_ident hX_law hX_support hF_cont hf_pos
      hK_nonneg hK_cont hK_support hh_pos hh_zero hh_bal
      (ij.1 : ℕ) (ij.2 : ℕ) (Nat.lt_succ_iff.mp ij.1.isLt)
      (Nat.lt_succ_iff.mp ij.2.isLt)
  choose C hCspec using hentry
  have hC0 : ∀ ij : ι, 0 ≤ C ij := fun ij => (hCspec ij).1
  choose n0 hn0spec using fun ij : ι => (hCspec ij).2
  have hn0pos : ∀ ij : ι, 1 ≤ n0 ij := fun ij => (hn0spec ij).1
  have hbound : ∀ (ij : ι) (n : ℕ), n0 ij ≤ n →
      Integrable (fun ω : Ω =>
        ((((n : ℝ) * h n)⁻¹ *
            (∑ i ∈ Finset.range n,
              ((((X i ω - x) / h n) ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) *
                K ((X i ω - x) / h n)))) -
          densityAt ν x *
            (∫ u in scaledSupport ν x (h n),
              (u ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) * K u)) ^ 2) μ ∧
      (∫ ω : Ω,
          ((((n : ℝ) * h n)⁻¹ *
              (∑ i ∈ Finset.range n,
                ((((X i ω - x) / h n) ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) *
                  K ((X i ω - x) / h n)))) -
            densityAt ν x *
              (∫ u in scaledSupport ν x (h n),
                (u ^ ((ij.1 : ℕ) + (ij.2 : ℕ))) * K u)) ^ 2 ∂μ ≤
        C ij * (h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))) ^ 2) :=
    fun ij n hn => (hn0spec ij).2 n hn
  let n_tot : ℕ := (∑ ij : ι, n0 ij) + 1
  have hn_tot_pos : 1 ≤ n_tot := Nat.succ_le_succ (Nat.zero_le _)
  have hle_n0 : ∀ ij : ι, n0 ij ≤ n_tot := by
    intro ij
    have h := Finset.single_le_sum (f := n0) (s := Finset.univ)
      (fun a _ => Nat.zero_le (n0 a)) (Finset.mem_univ ij)
    exact Nat.le_succ_of_le h
  let Csum : ℝ := ∑ ij : ι, C ij
  have hCsum_nonneg : 0 ≤ Csum :=
    Finset.sum_nonneg (fun ij _ => hC0 ij)
  let unit : ι → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun ij => fun a b => if a = ij.1 ∧ b = ij.2 then 1 else 0
  let B : ℝ := ∑ ij : ι, N (unit ij)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun ij _ => hN_nonneg (unit ij))
  have hN_zero_eq : N (0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = 0 := by
    have hz := hN_smul 0 (0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    simpa using hz
  have hsumN : ∀ (s : Finset ι)
      (f : ι → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
      N (∑ ij ∈ s, f ij) ≤ ∑ ij ∈ s, N (f ij) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro f
        simp [hN_zero_eq]
    | insert a s ha ih =>
        intro f
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        calc N (f a + ∑ ij ∈ s, f ij)
            ≤ N (f a) + N (∑ ij ∈ s, f ij) := hN_add _ _
          _ ≤ N (f a) + ∑ ij ∈ s, N (f ij) :=
              add_le_add le_rfl (ih f)
  have hrep : ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      A = ∑ ij : ι, A ij.1 ij.2 • unit ij := by
    intro A
    ext a b
    simp only [unit, Matrix.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro x _ hne
      have hcond : ¬(a = x.1 ∧ b = x.2) := by
        intro h
        exact hne (Prod.ext h.1.symm h.2.symm)
      simp [hcond]
    · intro h
      simp at h
  have hsingleB : ∀ ij : ι, N (unit ij) ≤ B := by
    intro ij
    exact Finset.single_le_sum (f := fun ij : ι => N (unit ij))
      (s := Finset.univ) (fun a _ => hN_nonneg (unit a)) (Finset.mem_univ ij)
  let q : ℝ := (Fintype.card ι : ℝ)
  let D : ℝ := max 1 (B ^ 2 * q)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_bound : ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      (N A) ^ 2 ≤ D * (∑ ij : ι, (A ij.1 ij.2) ^ 2) := by
    intro A
    let sumabs : ℝ := ∑ ij : ι, |A ij.1 ij.2|
    have hsumabs_nonneg : 0 ≤ sumabs :=
      Finset.sum_nonneg (fun ij _ => abs_nonneg _)
    have hNA1 : N A ≤ ∑ ij : ι, N (A ij.1 ij.2 • unit ij) := by
      have hEqN : N A = N (∑ ij : ι, A ij.1 ij.2 • unit ij) :=
        congrArg N (hrep A)
      rw [hEqN]
      exact hsumN Finset.univ (fun ij => A ij.1 ij.2 • unit ij)
    have hNA2 : ∑ ij : ι, N (A ij.1 ij.2 • unit ij)
        ≤ ∑ ij : ι, |A ij.1 ij.2| * B := by
      apply Finset.sum_le_sum
      intro ij _
      rw [hN_smul]
      exact mul_le_mul_of_nonneg_left (hsingleB ij) (abs_nonneg _)
    have hNA3 : N A ≤ B * sumabs := by
      calc N A ≤ ∑ ij : ι, N (A ij.1 ij.2 • unit ij) := hNA1
        _ ≤ ∑ ij : ι, |A ij.1 ij.2| * B := hNA2
        _ = sumabs * B := by rw [Finset.sum_mul]
        _ = B * sumabs := by ring
    have hsq1 : (N A) ^ 2 ≤ (B * sumabs) ^ 2 :=
      pow_le_pow_left₀ (hN_nonneg A) hNA3 2
    have hsq_abs : sumabs ^ 2
        ≤ q * ∑ ij : ι, (|A ij.1 ij.2|) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset ι))
        (f := fun ij : ι => |A ij.1 ij.2|)
      simpa [sumabs, q] using h
    have hsq_abs' : (∑ ij : ι, (|A ij.1 ij.2|) ^ 2)
        = ∑ ij : ι, (A ij.1 ij.2) ^ 2 := by
      apply Finset.sum_congr rfl
      intro ij _
      exact sq_abs (A ij.1 ij.2)
    have hS_nonneg : 0 ≤ ∑ ij : ι, (A ij.1 ij.2) ^ 2 :=
      Finset.sum_nonneg (fun ij _ => sq_nonneg _)
    calc (N A) ^ 2 ≤ (B * sumabs) ^ 2 := hsq1
      _ = B ^ 2 * sumabs ^ 2 := by ring
      _ ≤ B ^ 2 * (q * ∑ ij : ι, (|A ij.1 ij.2|) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_abs (sq_nonneg B)
      _ = B ^ 2 * (q * ∑ ij : ι, (A ij.1 ij.2) ^ 2) := by rw [hsq_abs']
      _ = (B ^ 2 * q) * (∑ ij : ι, (A ij.1 ij.2) ^ 2) := by ring
      _ ≤ D * (∑ ij : ι, (A ij.1 ij.2) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nonneg
  let M : ℝ := Real.sqrt (2 * Csum * D / ε) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hAconst_nonneg : 0 ≤ 2 * Csum * D / ε :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nonneg) (le_of_lt hD_pos))
      (le_of_lt hε)
  have hM_sq_ge : 2 * Csum * D / ε ≤ M ^ 2 := by
    dsimp [M]
    have hsq : (Real.sqrt (2 * Csum * D / ε)) ^ 2 = 2 * Csum * D / ε :=
      Real.sq_sqrt hAconst_nonneg
    nlinarith [Real.sqrt_nonneg (2 * Csum * D / ε), hsq]
  have h2CD_le : 2 * Csum * D ≤ ε * M ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hM_sq_ge (le_of_lt hε)
    have hεA : ε * (2 * Csum * D / ε) = 2 * Csum * D := by
      field_simp [ne_of_gt hε]
    rw [hεA] at hmul
    exact hmul
  have hCD_le : Csum * D ≤ (ε / 2) * M ^ 2 := by nlinarith
  have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hratio_le : Csum * D / M ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ hM_sq_pos]
    exact hCD_le
  refine ⟨M, hM_pos, n_tot, hn_tot_pos, ?_⟩
  intro n hn
  have hInt_entry : ∀ ij : ι, Integrable (fun ω => (E n ω ij.1 ij.2) ^ 2) μ := by
    intro ij
    have hb := hbound ij n (le_trans (hle_n0 ij) hn)
    dsimp only [E]
    exact hb.1
  have hEntry_bound : ∀ ij : ι,
      ∫ ω, (E n ω ij.1 ij.2) ^ 2 ∂μ ≤ C ij * (r n) ^ 2 := by
    intro ij
    have hb := hbound ij n (le_trans (hle_n0 ij) hn)
    dsimp only [E, r]
    exact hb.2
  let S : Ω → ℝ := fun ω => ∑ ij : ι, (E n ω ij.1 ij.2) ^ 2
  have hSInt : Integrable S μ := by
    dsimp [S]
    exact MeasureTheory.integrable_finset_sum Finset.univ
      (fun ij _ => hInt_entry ij)
  have hS_bound : ∫ ω, S ω ∂μ ≤ Csum * (r n) ^ 2 := by
    dsimp [S]
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun ij _ => hInt_entry ij)]
    calc ∑ ij : ι, ∫ ω, (E n ω ij.1 ij.2) ^ 2 ∂μ
        ≤ ∑ ij : ι, C ij * (r n) ^ 2 := by
          apply Finset.sum_le_sum
          intro ij _
          exact hEntry_bound ij
      _ = Csum * (r n) ^ 2 := by
          dsimp [Csum]
          rw [Finset.sum_mul]
  have hS_ae_nonneg : 0 ≤ᶠ[MeasureTheory.ae μ] S :=
    Filter.Eventually.of_forall
      (fun ω => Finset.sum_nonneg (fun ij _ => sq_nonneg (E n ω ij.1 ij.2)))
  have h1n : 1 ≤ n := le_trans hn_tot_pos hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one h1n
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnh_pos : 0 < (n : ℝ) * h n := mul_pos hnR_pos (hh_pos n)
  have hr_pos : 0 < r n := by
    dsimp [r]
    have hsqrt := Real.sqrt_nonneg ((1 : ℝ) / ((n : ℝ) * h n))
    linarith [hh_pos n, hsqrt]
  let theta : ℝ := (M ^ 2 / D) * (r n) ^ 2
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mul_pos (div_pos (sq_pos_of_pos hM_pos) hD_pos)
      (sq_pos_of_pos hr_pos)
  have hDtheta : D * theta = (M * r n) ^ 2 := by
    dsimp [theta]
    field_simp [ne_of_gt hD_pos]
  have hsubset : {ω : Ω | M * r n < N (E n ω)} ⊆ {ω : Ω | theta ≤ S ω} := by
    intro ω hω
    have hω' : M * r n < N (E n ω) := hω
    have hleft_nonneg : 0 ≤ M * r n :=
      mul_nonneg (le_of_lt hM_pos) (le_of_lt hr_pos)
    have hsq_lt : (M * r n) ^ 2 < (N (E n ω)) ^ 2 := by
      have hNnonneg : 0 ≤ N (E n ω) := hN_nonneg _
      have hsum_pos : 0 < N (E n ω) + M * r n := by linarith
      have hprod_pos : 0 < (N (E n ω) - M * r n) * (N (E n ω) + M * r n) :=
        mul_pos (sub_pos.mpr hω') hsum_pos
      nlinarith
    have hnorm := hnorm_bound (E n ω)
    have hlt : (M * r n) ^ 2 < D * S ω := lt_of_lt_of_le hsq_lt hnorm
    have hlt2 : D * theta < D * S ω := by
      simpa [hDtheta] using hlt
    have htheta_lt : theta < S ω :=
      (mul_lt_mul_iff_left₀ hD_pos).mp (by simpa [mul_comm] using hlt2)
    exact le_of_lt htheta_lt
  have hmeasure_subset :
      μ.real {ω : Ω | M * r n < N (E n ω)} ≤
        μ.real {ω : Ω | theta ≤ S ω} :=
    MeasureTheory.measureReal_mono hsubset
  have hmarkov : theta * μ.real {ω : Ω | theta ≤ S ω} ≤ ∫ ω, S ω ∂μ :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg hS_ae_nonneg hSInt theta
  have hμsup : μ.real {ω : Ω | theta ≤ S ω} ≤ (∫ ω, S ω ∂μ) / theta := by
    rw [le_div_iff₀ htheta_pos]
    rw [mul_comm]
    exact hmarkov
  have hInt_div_le : (∫ ω, S ω ∂μ) / theta ≤ (Csum * (r n) ^ 2) / theta :=
    div_le_div_of_nonneg_right hS_bound (le_of_lt htheta_pos)
  have hdiv_eq : (Csum * (r n) ^ 2) / theta = Csum * D / M ^ 2 := by
    dsimp [theta]
    field_simp [ne_of_gt hD_pos, ne_of_gt hM_sq_pos,
      pow_ne_zero 2 (ne_of_gt hr_pos)]
  have hfinal : μ.real {ω : Ω | M * r n < N (E n ω)} < ε := by
    calc μ.real {ω : Ω | M * r n < N (E n ω)}
        ≤ μ.real {ω : Ω | theta ≤ S ω} := hmeasure_subset
      _ ≤ (∫ ω, S ω ∂μ) / theta := hμsup
      _ ≤ (Csum * (r n) ^ 2) / theta := hInt_div_le
      _ = Csum * D / M ^ 2 := hdiv_eq
      _ ≤ ε / 2 := hratio_le
      _ < ε := by linarith
  exact hfinal
  /- @proof-region region.target-node.session.800a204f62a3fa3a end -/

end Statlib.Imported

