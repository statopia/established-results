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
theorem matrix_inverse_perturbation_big_o_95a9e482 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ)
    (A : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (C : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (E : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (r : ℕ → ℝ)
    (hE_meas : ∀ n : ℕ, AEMeasurable (E n) μ)
    (hr_nonneg : ∀ n : ℕ, 0 ≤ r n)
    (hr_zero : Filter.Tendsto r Filter.atTop (nhds (0 : ℝ)))
    (hE_bigO : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        μ.real {ω : Ω | M * r n < ‖E n ω‖} < ε)
    (hA_inv : ∃ K_A : ℝ, ∃ n_0 : ℕ, ∀ n : ℕ, n_0 ≤ n →
      Matrix.det (A n) ≠ 0 ∧ ‖(A n)⁻¹‖ ≤ K_A)
    (hC : ∀ n : ℕ, Matrix.det (A n) ≠ 0 → C n = (A n)⁻¹),
    (Filter.Tendsto
        (fun n : ℕ => μ.real {ω : Ω | Matrix.det (A n + E n ω) = 0})
        Filter.atTop (nhds (0 : ℝ))) ∧
      ∃ Δ : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
        (∀ n : ℕ, AEMeasurable (Δ n) μ) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            μ.real {ω : Ω | M * r n < ‖Δ n ω‖} < ε) ∧
        (∀ n : ℕ, ∀ ω : Ω, Matrix.det (A n + E n ω) ≠ 0 →
          (A n + E n ω)⁻¹ = C n + Δ n ω) ∧
        (∀ n : ℕ, ∀ ω : Ω, Matrix.det (A n + E n ω) = 0 → Δ n ω = 0) := by
  /- @proof-region region.target-node.session.363ee4d7174f43c2 begin -/
  intro Omega _ mu _ p A C E r hE_meas hr_nonneg hr_tendsto hE_bigO hA_inv hC
  have hmulnorm : ∀ X Y : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
    intro X Y
    exact norm_mul_le X Y
  obtain ⟨K0, n0, hA0⟩ := hA_inv
  let K : ℝ := max K0 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  have hA_bound : ∀ n : ℕ, n0 ≤ n →
      Matrix.det (A n) ≠ 0 ∧ ‖(A n)⁻¹‖ ≤ K := by
    intro n hn
    refine ⟨(hA0 n hn).1, ?_⟩
    exact le_trans (hA0 n hn).2 (le_max_left _ _)
  let δ : ℝ := 1 / (2 * (K + 1))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hKδ_le_half : K * δ ≤ 1 / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    calc
      K * δ ≤ (K + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = 1 / 2 := by
        dsimp [δ]
        field_simp [ne_of_gt hK1]
  have hdet_one_add : ∀ X : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      ‖X‖ < 1 → Matrix.det (1 + X) ≠ 0 := by
    intro X hX
    have hneg : ‖-X‖ < 1 := by simpa using hX
    have hu : IsUnit ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) - (-X)) :=
      isUnit_one_sub_of_norm_lt_one hneg
    have hu' : IsUnit ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) + X) := by
      simpa using hu
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (1 + X)).mp hu')
  let N1 : ℝ := ‖(1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)‖
  have hN1_nonneg : 0 ≤ N1 := norm_nonneg _
  have hinv_bound : ∀ X : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      ‖X‖ ≤ 1 / 2 → ‖(1 + X)⁻¹‖ ≤ 2 * N1 := by
    intro X hX
    have hXlt : ‖X‖ < 1 := lt_of_le_of_lt hX (by norm_num)
    have hdet : Matrix.det (1 + X) ≠ 0 := hdet_one_add X hXlt
    have hu : IsUnit (Matrix.det (1 + X)) := isUnit_iff_ne_zero.mpr hdet
    let G := (1 + X)⁻¹
    have hprod : (1 + X) * G = 1 := Matrix.mul_nonsing_inv (1 + X) hu
    have hsplit : G + X * G = 1 := by simpa [add_mul] using hprod
    have hGeq : G = 1 - X * G := by
      have htmp : (G + X * G) - X * G = 1 - X * G :=
        congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M - X * G) hsplit
      simpa [add_sub_cancel_right] using htmp
    have hnorm_eq : ‖G‖ = ‖(1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) - X * G‖ :=
      congrArg norm hGeq
    have hGle : ‖G‖ ≤ N1 + ‖X‖ * ‖G‖ := by
      calc
        ‖G‖ = ‖(1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) - X * G‖ := hnorm_eq
        _ ≤ N1 + ‖X * G‖ := norm_sub_le _ _
        _ ≤ N1 + ‖X‖ * ‖G‖ := by
          have := hmulnorm X G
          linarith
    have hmulineq : (1 - ‖X‖) * ‖G‖ ≤ N1 := by
      have htmp : ‖G‖ - ‖X‖ * ‖G‖ ≤ N1 := by linarith
      calc
        (1 - ‖X‖) * ‖G‖ = ‖G‖ - ‖X‖ * ‖G‖ := by ring
        _ ≤ N1 := htmp
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ‖X‖ := by linarith [norm_nonneg X]
    have hbound : (1 / 2 : ℝ) * ‖G‖ ≤ N1 :=
      le_trans (mul_le_mul_of_nonneg_right hhalf (norm_nonneg G)) hmulineq
    linarith
  have hsmall_data : ∀ (n : ℕ) (omega : Omega), n0 ≤ n → ‖E n omega‖ < δ →
      Matrix.det (A n + E n omega) ≠ 0 ∧
      (A n + E n omega)⁻¹ = (1 + (A n)⁻¹ * E n omega)⁻¹ * (A n)⁻¹ ∧
      ‖(1 + (A n)⁻¹ * E n omega)⁻¹‖ ≤ 2 * N1 ∧
      ‖(A n + E n omega)⁻¹ - (A n)⁻¹‖ ≤ 2 * N1 * K ^ 2 * ‖E n omega‖ := by
    intro n omega hn hElt
    let F : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := (A n)⁻¹ * E n omega
    have hA_det : Matrix.det (A n) ≠ 0 := (hA_bound n hn).1
    have hAinv_le : ‖(A n)⁻¹‖ ≤ K := (hA_bound n hn).2
    have hF_le_Kδ : ‖F‖ ≤ K * δ := by
      calc
        ‖F‖ ≤ ‖(A n)⁻¹‖ * ‖E n omega‖ := hmulnorm _ _
        _ ≤ K * ‖E n omega‖ :=
          mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _)
        _ ≤ K * δ := mul_le_mul_of_nonneg_left hElt.le hK_nonneg
    have hF_le_half : ‖F‖ ≤ 1 / 2 := le_trans hF_le_Kδ hKδ_le_half
    have hF_lt_one : ‖F‖ < 1 := lt_of_le_of_lt hF_le_half (by norm_num)
    have h1_det : Matrix.det (1 + F) ≠ 0 := hdet_one_add F hF_lt_one
    have hAunit : IsUnit (Matrix.det (A n)) := isUnit_iff_ne_zero.mpr hA_det
    have h1unit : IsUnit (Matrix.det (1 + F)) := isUnit_iff_ne_zero.mpr h1_det
    have hBeq : A n * (1 + F) = A n + E n omega := by
      dsimp [F]
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (A n) hAunit, Matrix.one_mul]
    have hB_det : Matrix.det (A n + E n omega) ≠ 0 := by
      rw [← hBeq, Matrix.det_mul]
      exact mul_ne_zero hA_det h1_det
    have hleft : ((1 + F)⁻¹ * (A n)⁻¹) * (A n * (1 + F)) = 1 := by
      calc
        ((1 + F)⁻¹ * (A n)⁻¹) * (A n * (1 + F))
            = (1 + F)⁻¹ * ((A n)⁻¹ * (A n * (1 + F))) :=
              Matrix.mul_assoc _ _ _
        _ = (1 + F)⁻¹ * (((A n)⁻¹ * A n) * (1 + F)) := by
          rw [← Matrix.mul_assoc ((A n)⁻¹) (A n) (1 + F)]
        _ = (1 + F)⁻¹ * (1 * (1 + F)) := by
          rw [Matrix.nonsing_inv_mul (A n) hAunit]
        _ = (1 + F)⁻¹ * (1 + F) := by rw [Matrix.one_mul]
        _ = 1 := Matrix.nonsing_inv_mul (1 + F) h1unit
    have hBinv_eq : (A n + E n omega)⁻¹ = (1 + F)⁻¹ * (A n)⁻¹ := by
      rw [← hBeq]
      exact Matrix.inv_eq_left_inv hleft
    have hG_bound : ‖(1 + F)⁻¹‖ ≤ 2 * N1 := hinv_bound F hF_le_half
    have hGsub_bound : ‖(1 + F)⁻¹ - 1‖ ≤ 2 * N1 * ‖F‖ := by
      have hprod : (1 + F) * (1 + F)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (1 + F) h1unit
      have hsplit : (1 + F)⁻¹ + F * (1 + F)⁻¹ = 1 := by
        simpa [add_mul] using hprod
      have hGeq : (1 + F)⁻¹ = 1 - F * (1 + F)⁻¹ := by
        have htmp : ((1 + F)⁻¹ + F * (1 + F)⁻¹) - F * (1 + F)⁻¹ =
            1 - F * (1 + F)⁻¹ :=
          congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
            M - F * (1 + F)⁻¹) hsplit
        simpa [add_sub_cancel_right] using htmp
      have hsubeq : (1 + F)⁻¹ - 1 = -(F * (1 + F)⁻¹) := by
        calc
          (1 + F)⁻¹ - 1 = (1 - F * (1 + F)⁻¹) - 1 :=
            congrArg (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M - 1) hGeq
          _ = -(F * (1 + F)⁻¹) := by abel
      calc
        ‖(1 + F)⁻¹ - 1‖ = ‖F * (1 + F)⁻¹‖ := by rw [hsubeq, norm_neg]
        _ ≤ ‖F‖ * ‖(1 + F)⁻¹‖ := hmulnorm _ _
        _ ≤ ‖F‖ * (2 * N1) :=
          mul_le_mul_of_nonneg_left hG_bound (norm_nonneg F)
        _ = 2 * N1 * ‖F‖ := by ring
    have hF_le_KE : ‖F‖ ≤ K * ‖E n omega‖ := by
      calc
        ‖F‖ ≤ ‖(A n)⁻¹‖ * ‖E n omega‖ := hmulnorm _ _
        _ ≤ K * ‖E n omega‖ :=
          mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _)
    have hdiff : (A n + E n omega)⁻¹ - (A n)⁻¹ =
        ((1 + F)⁻¹ - 1) * (A n)⁻¹ := by
      rw [hBinv_eq, Matrix.sub_mul]
      simp
    have hDelta_bound :
        ‖(A n + E n omega)⁻¹ - (A n)⁻¹‖ ≤ 2 * N1 * K ^ 2 * ‖E n omega‖ := by
      calc
        ‖(A n + E n omega)⁻¹ - (A n)⁻¹‖
            = ‖((1 + F)⁻¹ - 1) * (A n)⁻¹‖ := by rw [hdiff]
        _ ≤ ‖(1 + F)⁻¹ - 1‖ * ‖(A n)⁻¹‖ := hmulnorm _ _
        _ ≤ (2 * N1 * ‖F‖) * K := by
          exact mul_le_mul hGsub_bound hAinv_le (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) hN1_nonneg) (norm_nonneg F))
        _ = 2 * N1 * (‖F‖ * K) := by ring
        _ ≤ 2 * N1 * ((K * ‖E n omega‖) * K) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hF_le_KE hK_nonneg)
            (mul_nonneg (by norm_num) hN1_nonneg)
        _ = 2 * N1 * K ^ 2 * ‖E n omega‖ := by ring
    refine ⟨hB_det, ?_, ?_, ?_⟩
    · simpa [F] using hBinv_eq
    · simpa [F] using hG_bound
    · simpa [F] using hDelta_bound
  constructor
  · rw [Metric.tendsto_atTop]
    intro eps heps
    obtain ⟨M, hM, N, hN⟩ := hE_bigO eps heps
    have hMr_eventually : ∀ᶠ n in Filter.atTop, M * r n < δ := by
      have hden : 0 < M + 1 := by linarith
      have hc : 0 < δ / (M + 1) := div_pos hδ_pos hden
      have hr' : ∀ᶠ n in Filter.atTop, r n < δ / (M + 1) :=
        hr_tendsto.eventually (Iio_mem_nhds hc)
      filter_upwards [hr'] with n hn
      have hstrict : (M + 1) * r n < δ := by
        calc
          (M + 1) * r n < (M + 1) * (δ / (M + 1)) :=
            mul_lt_mul_of_pos_left hn hden
          _ = δ := by field_simp [ne_of_gt hden]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (hr_nonneg n))
        hstrict
    rw [Filter.eventually_atTop] at hMr_eventually
    obtain ⟨N1, hN1⟩ := hMr_eventually
    refine ⟨max N (max n0 N1), ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : n0 ≤ n :=
      le_trans (le_trans (le_max_left n0 N1) (le_max_right N _)) hn
    have hnN1 : N1 ≤ n :=
      le_trans (le_trans (le_max_right n0 N1) (le_max_right N _)) hn
    have hsub : {omega : Omega | Matrix.det (A n + E n omega) = 0} ⊆
        {omega : Omega | M * r n < ‖E n omega‖} := by
      intro omega hzero
      by_contra hnot
      have hnorm_le : ‖E n omega‖ ≤ M * r n := le_of_not_gt hnot
      have hE_lt : ‖E n omega‖ < δ := lt_of_le_of_lt hnorm_le (hN1 n hnN1)
      exact (hsmall_data n omega hn0 hE_lt).1 hzero
    have hmono := measureReal_mono hsub (measure_ne_top mu _)
    have hlt : mu.real {omega : Omega | M * r n < ‖E n omega‖} < eps := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact lt_of_le_of_lt hmono hlt
  · let Delta : ℕ → Omega → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n omega =>
        (A n + E n omega)⁻¹ -
          (Matrix.det (A n + E n omega) * (Matrix.det (A n + E n omega))⁻¹) • C n
    have hDelta_zero : ∀ (n : ℕ) (omega : Omega),
        Matrix.det (A n + E n omega) = 0 → Delta n omega = 0 := by
      intro n omega hdet
      have hinv : (A n + E n omega)⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet]
        simp
      dsimp [Delta]
      rw [hinv, hdet]
      simp
    have hDelta_inv : ∀ (n : ℕ) (omega : Omega),
        Matrix.det (A n + E n omega) ≠ 0 →
          (A n + E n omega)⁻¹ = C n + Delta n omega := by
      intro n omega hdet
      dsimp [Delta]
      have ht : Matrix.det (A n + E n omega) * (Matrix.det (A n + E n omega))⁻¹ = 1 :=
        mul_inv_cancel₀ hdet
      rw [ht]
      simp
    refine ⟨Delta, ?_, ?_, hDelta_inv, hDelta_zero⟩
    · intro n
      have hB : AEMeasurable (fun omega : Omega => A n + E n omega) mu :=
        aemeasurable_const.add (hE_meas n)
      have hcoord : ∀ i j : Fin (p + 1),
          Continuous (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M i j) := by
        intro i j
        exact (continuous_apply j).comp (continuous_apply i)
      have hterm : ∀ σ : Equiv.Perm (Fin (p + 1)),
          Continuous (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
            (↑↑(Equiv.Perm.sign σ) * ∏ i : Fin (p + 1), M (σ i) i)) := by
        intro σ
        refine continuous_const.mul ?_
        have hprod : Continuous
            (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
              ∏ i ∈ Finset.univ, M (σ i) i) :=
          continuous_finset_prod Finset.univ (fun i _ => hcoord (σ i) i)
        simpa using hprod
      have hsum_cont : ∀ s : Finset (Equiv.Perm (Fin (p + 1))),
          Continuous (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
            ∑ σ ∈ s, (↑↑(Equiv.Perm.sign σ) *
              ∏ i : Fin (p + 1), M (σ i) i)) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simpa using
            (continuous_const : Continuous
              (fun _M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => (0 : ℝ)))
        · intro a s ha ih
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
      have hdet_cont : Continuous
          (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => Matrix.det M) := by
        simpa only [Matrix.det_apply'] using hsum_cont Finset.univ
      have hupdate_cont : ∀ (j : Fin (p + 1)) (v : Fin (p + 1) → ℝ),
          Continuous (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
            M.updateRow j v) := by
        intro j v
        refine continuous_matrix ?_
        intro r s
        by_cases h : r = j
        · subst r
          simpa [Matrix.updateRow] using
            (continuous_const : Continuous
              (fun _M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => v s))
        · have hc : Continuous
              (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M r s) :=
            hcoord r s
          simpa [Matrix.updateRow, h] using hc
      have hadj_cont : Continuous
          (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M.adjugate) := by
        refine continuous_matrix ?_
        intro i j
        have hup := hdet_cont.comp (hupdate_cont j (Pi.single i (1 : ℝ)))
        simpa [Matrix.adjugate_apply] using hup
      have hdet : AEMeasurable
          (fun omega : Omega => Matrix.det (A n + E n omega)) mu :=
        hdet_cont.measurable.comp_aemeasurable hB
      have hcoef : AEMeasurable
          (fun omega : Omega =>
            Matrix.det (A n + E n omega) * (Matrix.det (A n + E n omega))⁻¹) mu :=
        hdet.mul hdet.inv
      have hadj_ae : AEMeasurable
          (fun omega : Omega => (A n + E n omega).adjugate) mu :=
        hadj_cont.measurable.comp_aemeasurable hB
      have hinv : AEMeasurable (fun omega : Omega => (A n + E n omega)⁻¹) mu := by
        have hinv_formula : AEMeasurable
            (fun omega : Omega =>
              (Matrix.det (A n + E n omega))⁻¹ • (A n + E n omega).adjugate) mu :=
          hdet.inv.smul hadj_ae
        simpa [Matrix.inv_def, Ring.inverse_eq_inv] using hinv_formula
      have hsmul : AEMeasurable
          (fun omega : Omega =>
            (Matrix.det (A n + E n omega) * (Matrix.det (A n + E n omega))⁻¹) • C n) mu :=
        hcoef.smul aemeasurable_const
      exact hinv.sub hsmul
    · intro eps heps
      obtain ⟨M, hM, N, hN⟩ := hE_bigO eps heps
      let Lc : ℝ := 2 * N1 * K ^ 2
      have hLc_nonneg : 0 ≤ Lc := by
        dsimp [Lc]
        exact mul_nonneg (mul_nonneg (by norm_num) hN1_nonneg) (sq_nonneg K)
      have hMr_eventually : ∀ᶠ n in Filter.atTop, M * r n < δ := by
        have hden : 0 < M + 1 := by linarith
        have hc : 0 < δ / (M + 1) := div_pos hδ_pos hden
        have hr' : ∀ᶠ n in Filter.atTop, r n < δ / (M + 1) :=
          hr_tendsto.eventually (Iio_mem_nhds hc)
        filter_upwards [hr'] with n hn
        have hstrict : (M + 1) * r n < δ := by
          calc
            (M + 1) * r n < (M + 1) * (δ / (M + 1)) :=
              mul_lt_mul_of_pos_left hn hden
            _ = δ := by field_simp [ne_of_gt hden]
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (hr_nonneg n))
          hstrict
      rw [Filter.eventually_atTop] at hMr_eventually
      obtain ⟨Nr, hNr⟩ := hMr_eventually
      refine ⟨Lc * M, mul_nonneg hLc_nonneg hM, max N (max n0 Nr), ?_⟩
      intro n hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn0 : n0 ≤ n :=
        le_trans (le_trans (le_max_left n0 Nr) (le_max_right N _)) hn
      have hnNr : Nr ≤ n :=
        le_trans (le_trans (le_max_right n0 Nr) (le_max_right N _)) hn
      have hMrn : M * r n < δ := hNr n hnNr
      have hsub : {omega : Omega | (Lc * M) * r n < ‖Delta n omega‖} ⊆
          {omega : Omega | M * r n < ‖E n omega‖} := by
        intro omega hbad
        by_contra hnot
        have hnorm_le : ‖E n omega‖ ≤ M * r n := le_of_not_gt hnot
        have hE_lt : ‖E n omega‖ < δ := lt_of_le_of_lt hnorm_le hMrn
        have hdata := hsmall_data n omega hn0 hE_lt
        have hAdet : Matrix.det (A n) ≠ 0 := (hA_bound n hn0).1
        have hCeq : C n = (A n)⁻¹ := hC n hAdet
        have hDelta_eq : Delta n omega = (A n + E n omega)⁻¹ - C n := by
          dsimp [Delta]
          have ht : Matrix.det (A n + E n omega) *
              (Matrix.det (A n + E n omega))⁻¹ = 1 :=
            mul_inv_cancel₀ hdata.1
          rw [ht]
          simp
        have hbound : ‖Delta n omega‖ ≤ Lc * ‖E n omega‖ := by
          calc
            ‖Delta n omega‖ = ‖(A n + E n omega)⁻¹ - C n‖ := by rw [hDelta_eq]
            _ = ‖(A n + E n omega)⁻¹ - (A n)⁻¹‖ := by rw [hCeq]
            _ ≤ Lc * ‖E n omega‖ := by simpa [Lc] using hdata.2.2.2
        have hle_bad : ‖Delta n omega‖ ≤ (Lc * M) * r n := by
          calc
            ‖Delta n omega‖ ≤ Lc * ‖E n omega‖ := hbound
            _ ≤ Lc * (M * r n) :=
              mul_le_mul_of_nonneg_left hnorm_le hLc_nonneg
            _ = (Lc * M) * r n := by ring
        exact (lt_irrefl _ (lt_of_lt_of_le hbad hle_bad))
      have hmono := measureReal_mono hsub (measure_ne_top mu _)
      exact lt_of_le_of_lt hmono (hN n hnN)
  /- @proof-region region.target-node.session.363ee4d7174f43c2 end -/

end Statlib.Imported

