import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_3e098f482c514ba7beb1
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_4fbe5d1e9fb54847b292
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_5caa7bb3a34242e4a2fb
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

theorem Theorem_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
        (∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta) →
        Measurable W → (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
        (∀ j : Fin p, Sigma j j = 1) →
        Measurable Z → IsGaussian (Measure.map Z Q) →
        (∫ ω, Z ω ∂Q) = 0 →
        (∀ j k : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω k) Q = Sigma j k) →
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let g : ℝ := ∫ ω, ‖Z ω‖ ∂Q
        let rho : ℝ := theorem1RectangleDistance P Q W Z
        rho ≤ C * min 1 (delta * g * L) ∧
        rho ≤ C * min 1 (delta * L ^ ((3 : ℝ) / 2))
:= by
  /- @proof-region region.root.8e620fff1396 begin -/
  have hdistance : ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
      (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      {p : ℕ} (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ),
      theorem1RectangleDistance P Q W Z ≤ 1 := by
    intro Ω ΩG _ _ P Q _ _ p W Z
    unfold theorem1RectangleDistance
    apply csSup_le
    · refine ⟨0, ⟨Set.univ, ?_, ?_⟩⟩
      · exact ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, by simp⟩
      · simp
    · rintro _ ⟨A, _, rfl⟩
      have hw : P.real (W ⁻¹' A) ≤ 1 := by
        have h := measure_mono (Set.subset_univ (W ⁻¹' A)) (μ := P)
        rw [measure_univ] at h
        simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h
      have hz : Q.real (Z ⁻¹' A) ≤ 1 := by
        have h := measure_mono (Set.subset_univ (Z ⁻¹' A)) (μ := Q)
        rw [measure_univ] at h
        simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h
      have hw0 : 0 ≤ P.real (W ⁻¹' A) := ENNReal.toReal_nonneg
      have hz0 : 0 ≤ Q.real (Z ⁻¹' A) := ENNReal.toReal_nonneg
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨Cchain, hCchain, hchain⟩ := expected_maximum_chaining_b1cca575.{u,v}
  obtain ⟨Csmooth, hCsmooth, hsmooth⟩ := logistic_endpoint_smoothing_d8b6c78b.{u,0}
  obtain ⟨A1, C1, hA1, hC1, hprop⟩ :=
    PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.paper_d580405c9d8446b2b739fbd63d9071e1.{u,v}
  obtain ⟨A3, C3, hA3, hC3, hg2⟩ := seeded_remainder_g2_transport_94651e26.{u,v}
  obtain ⟨A4, cStar, C4, hA4, hcStar, hC4, hh1⟩ :=
    PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.paper_3dfa0199a8784a6aaa3bfad56b66a530.{u,v}
  have hraw : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
        (∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta) →
        Measurable W → (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
        (∀ j : Fin p, Sigma j j = 1) → Measurable Z → IsGaussian (Measure.map Z Q) →
        (∫ ω, Z ω ∂Q) = 0 →
        (∀ j k : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω k) Q = Sigma j k) →
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let g : ℝ := ∫ ω, ‖Z ω‖ ∂Q
        let rho : ℝ := theorem1RectangleDistance P Q W Z
        rho ≤ K * (delta * g * L) ∧ rho ≤ K * (delta * L ^ ((3 : ℝ) / 2)) := by
    classical
    let A := max 1 (max A1 (max A3 A4))
    let c := min cStar (1 / 4 : ℝ)
    have hA : 1 ≤ A := le_max_left _ _
    have hAp : 0 < A := zero_lt_one.trans_le hA
    have hc : 0 < c := lt_min hcStar (by norm_num)
    have hc₁ : c ≤ cStar := min_le_left _ _
    have hc₂ : c ≤ 1 / 4 := min_le_right _ _
    have hA₁ : A1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hA₃ : A3 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hA₄ : A4 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hbase : ∃ b : ℝ, 0 < b ∧ ∀ {ΩG : Type v} [MeasurableSpace ΩG]
        (Q : Measure ΩG) [IsProbabilityMeasure Q] (p : ℕ) (Z : ΩG → Fin p → ℝ),
        0 < p → Measurable Z → IsGaussian (Measure.map Z Q) →
        (∫ ω, Z ω ∂Q) = 0 →
        (∀ j : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω j) Q = 1) →
        b ≤ ∫ ω, ‖Z ω‖ ∂Q := by
      let μ := gaussianReal 0 1
      let b := ∫ x : ℝ, ‖x‖ ∂μ
      have hμ : Integrable (id : ℝ → ℝ) μ := IsGaussian.integrable_id
      have hb : 0 < b := by
        refine lt_of_le_of_ne (integral_nonneg (fun x => norm_nonneg x)) ?_
        intro hb0
        have hzero := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => norm_nonneg x) hμ.norm).mp hb0.symm
        have hzero' : (id : ℝ → ℝ) =ᵐ[μ] 0 := by
          filter_upwards [hzero] with x hx
          exact norm_eq_zero.mp hx
        have hv := variance_congr hzero'
        have hv1 : Var[id; μ] = 1 := by simpa [μ] using (variance_id_gaussianReal (μ := 0) (v := 1))
        rw [hv1] at hv
        have hv0 : Var[(0 : ℝ → ℝ); μ] = 0 := by simp [variance]
        linarith
      refine ⟨b, hb, ?_⟩
      intro ΩG _ Q _ p Z hp hzm hzg hzc hdiag
      let j : Fin p := ⟨0, hp⟩
      let E : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      letI : IsGaussian (Measure.map Z Q) := hzg
      have hZi : Integrable Z Q :=
        (integrable_map_measure (by fun_prop : AEStronglyMeasurable (id : (Fin p → ℝ) → Fin p → ℝ) (Measure.map Z Q))
          hzm.aemeasurable).mp IsGaussian.integrable_id
      have hej : Measurable (fun ω => Z ω j) := E.measurable.comp hzm
      have hmean : (∫ x, E x ∂Measure.map Z Q) = 0 := by
        rw [integral_map hzm.aemeasurable E.continuous.aestronglyMeasurable,
          E.integral_comp_comm hZi, hzc, map_zero]
      have hvar : Var[(E : (Fin p → ℝ) → ℝ); Measure.map Z Q] = 1 := by
        rw [variance_map E.measurable.aemeasurable hzm.aemeasurable]
        exact (covariance_self hej.aemeasurable).symm.trans (hdiag j)
      have hjlaw : Measure.map (fun ω => Z ω j) Q = μ := by
        change Measure.map (E ∘ Z) Q = μ
        rw [← Measure.map_map E.measurable hzm, IsGaussian.map_eq_gaussianReal E, hmean, hvar]
        simp [μ]
      have hnormi : Integrable (fun ω => ‖Z ω j‖) Q := (E.integrable_comp hZi).norm
      calc
        b = ∫ ω, ‖Z ω j‖ ∂Q := by
          dsimp [b]
          rw [← hjlaw, integral_map hej.aemeasurable (by fun_prop)]
        _ ≤ ∫ ω, ‖Z ω‖ ∂Q := integral_mono hnormi hZi.norm (fun ω => norm_le_pi_norm (Z ω) j)
    obtain ⟨b, hb, hbase⟩ := hbase
    let D := 1 + Cchain * (1 + 1 / b) + 1 / b
    have hD : 1 ≤ D := by
      dsimp [D]
      have : 0 ≤ Cchain * (1 + 1 / b) := by positivity
      have : 0 ≤ 1 / b := by positivity
      linarith
    have hsmall : ∃ B : ℝ, 0 < B ∧
        ∀ {Ω : Type u} {ΩG : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩG]
          (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
          (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ),
          0 < n → 0 < p → 0 ≤ delta →
          (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
          (∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0) →
          (∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta) →
          Measurable W → (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
          (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
          (∀ j : Fin p, Sigma j j = 1) → Measurable Z → IsGaussian (Measure.map Z Q) →
          (∫ ω, Z ω ∂Q) = 0 →
          (∀ j k : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω k) Q = Sigma j k) →
          let L := Real.log (Real.exp 1 * (p : ℝ))
          let g := ∫ ω, ‖Z ω‖ ∂Q
          let kap := min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) g)
          A * delta * L ≤ c → theorem1RectangleDistance P Q W Z ≤ B * (delta * kap * L) := by
      let B := 10 * C1 + 4 * C3 + 2 * C4 * A + Csmooth * A
      have hB : 0 < B := by dsimp [B]; positivity
      refine ⟨B, hB, ?_⟩
      intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
      let L := Real.log (Real.exp 1 * (p : ℝ))
      let kap := min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) (∫ ω, ‖Z ω‖ ∂Q))
      let h := A * delta
      change h * L ≤ c → theorem1RectangleDistance P Q W Z ≤ B * (delta * kap * L)
      intro hreg
      have hdpos : 0 < delta := by
        by_contra! hbad
        have heach : ∀ i : Fin n, xi i =ᵐ[P] 0 := by
          intro i
          filter_upwards [hxb i] with ω hω
          exact norm_eq_zero.mp (le_antisymm (hω.trans hbad) (norm_nonneg _))
        have hwzero : W =ᵐ[P] 0 := by
          filter_upwards [hws, Filter.eventually_all.mpr heach] with ω hω hzero
          rw [hω]
          simp [hzero]
        let j : Fin p := ⟨0, hp⟩
        have hwj : (fun ω => W ω j) =ᵐ[P] 0 := hwzero.mono (fun ω hw => congrFun hw j)
        have hv := variance_congr hwj
        let E : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        have hmj : Measurable (fun ω => W ω j) := E.measurable.comp hwm
        rw [← covariance_self hmj.aemeasurable, ← hcov, hdiag] at hv
        simpa [variance] using hv
      have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp'
      have hL : 1 ≤ L := by
        dsimp [L]
        rw [Real.log_mul (Real.exp_ne_zero _) hp0.ne', Real.log_exp]
        linarith [Real.log_nonneg hp']
      have hL0 : 0 < L := zero_lt_one.trans_le hL
      have hh : 0 < h := mul_pos hAp hdpos
      have hdh : delta ≤ h := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hd
      let ep := L * h ^ 2
      have hep0 : 0 < ep := by dsimp [ep]; positivity
      have hep : ep < 1 / 4 := by
        have h₀ : h * L ≤ 1 / 4 := hreg.trans hc₂
        have h₁ : h ≤ h * L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hh.le
        dsimp [ep]
        nlinarith [mul_le_mul_of_nonneg_right h₀ hh.le]
      obtain ⟨r, Γ, X, hr, hrp, hrSigma, hΓinj, hΓ, hXm, hXi, hXc, hxX, hwX, hXX, hfaces, hztransport⟩ :=
        covariance_support_d36ec21d.{u,v,0} P Q n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
      have hrow (j : Fin p) : ∑ k : Fin r, Γ j k ^ 2 = 1 := by
        have hs := hdiag j
        rw [hΓ, Matrix.mul_apply] at hs
        simpa [pow_two] using hs
      have hΓrank : Γ.rank = r := by
        rw [Matrix.rank_eq_finrank_range_toLin Γ (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin r))]
        have hinj : Function.Injective (Matrix.toLin (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin p)) Γ) := by
          simpa using hΓinj
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hkap : 1 ≤ kap := by
        have hg0 : 0 ≤ ∫ ω, ‖Z ω‖ ∂Q := integral_nonneg (fun _ => norm_nonneg _)
        apply le_min
        · simpa using Real.sqrt_le_sqrt hL
        · linarith [hg0.trans (le_max_right (∫ ω, ‖W ω‖ ∂P) (∫ ω, ‖Z ω‖ ∂Q))]
      have hRM : PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.relativeMoments P xi Sigma delta (delta ^ 2) := by
        unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.relativeMoments
        refine ⟨hd, sq_nonneg _, ?_⟩
        intro j a
        simp only [PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.quadratic,
          Matrix.mulVec, dotProduct,
          PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.momentT,
          PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.momentQ,
          PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.momentQtilde]
        let E (k : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
        have hmeas (i : Fin n) (k : Fin p) : Measurable (fun ω => xi i ω k) :=
          (E k).measurable.comp (hxm i)
        have henv (i : Fin n) (k : Fin p) : ∀ᵐ ω ∂P, ‖xi i ω k‖ ≤ delta := by
          filter_upwards [hxb i] with ω hω
          exact (norm_le_pi_norm (xi i ω) k).trans hω
        have hlp (i : Fin n) (k : Fin p) : MemLp (fun ω => xi i ω k) 2 P :=
          MemLp.of_bound (hmeas i k).aestronglyMeasurable delta (henv i k)
        have hvLp (i : Fin n) : MemLp (xi i) 2 P :=
          MemLp.of_bound (hxm i).aestronglyMeasurable delta (hxb i)
        have hmu (i : Fin n) (k : Fin p) : (∫ ω, xi i ω k ∂P) = 0 := by
          change (∫ ω, E k (xi i ω) ∂P) = 0
          rw [(E k).integral_comp_comm ((hvLp i).integrable (by norm_num)), hxc i, map_zero]
        have hsum (k : Fin p) : (fun ω => W ω k) =ᵐ[P] (∑ i : Fin n, fun ω => xi i ω k) := by
          filter_upwards [hws] with ω hω
          simpa only [Finset.sum_apply] using congrFun hω k
        have hcongr {f f' g g' : Ω → ℝ} (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') :
            covariance f g P = covariance f' g' P := by
          unfold covariance
          rw [integral_congr_ae hf, integral_congr_ae hg]
          apply integral_congr_ae
          filter_upwards [hf, hg] with ω hfω hgω
          rw [hfω, hgω]
        have hsecond (k l : Fin p) : Sigma k l = ∑ i : Fin n, ∫ ω, xi i ω k * xi i ω l ∂P := by
          rw [hcov, hcongr (hsum k) (hsum l), covariance_sum_left (fun i => hlp i k)
            (memLp_finset_sum' Finset.univ (fun i _ => hlp i l))]
          apply Finset.sum_congr rfl
          intro i _
          rw [covariance_sum_right (fun v => hlp v l) (hlp i k), Finset.sum_eq_single i]
          · rw [covariance_eq_sub (hlp i k) (hlp i l), hmu i k, zero_mul, sub_zero]
            rfl
          · intro v _ hv
            exact ((hxi.indepFun hv.symm).comp (E k).measurable (E l).measurable).covariance_eq_zero
              (hlp i k) (hlp v l)
          · simp
        let z (i : Fin n) (ω : Ω) := dotProduct a (xi i ω)
        have hzl (i : Fin n) : MemLp (z i) 2 P :=
          memLp_finset_sum Finset.univ (fun k _ => (hlp i k).const_mul (a k))
        have hzi (i : Fin n) : Integrable (fun ω => z i ω ^ 2) P := by
          simpa only [pow_two] using (hzl i).integrable_mul (hzl i)
        have hexpand (w : Fin n → Ω → ℝ) (M : ℝ)
            (hwm' : ∀ i, AEStronglyMeasurable (w i) P)
            (hwb : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ M) :
            (∑ k, a k * ∑ l, (∑ i, ∫ ω, w i ω * xi i ω k * xi i ω l ∂P) * a l) =
            ∑ i, ∫ ω, w i ω * z i ω ^ 2 ∂P := by
          have hint (i : Fin n) (k l : Fin p) : Integrable (fun ω => w i ω * xi i ω k * xi i ω l) P := by
            simpa only [mul_assoc] using ((hlp i k).integrable_mul (hlp i l)).bdd_mul (hwm' i) (hwb i)
          have hi (i : Fin n) : (∫ ω, w i ω * z i ω ^ 2 ∂P) =
              ∑ k : Fin p, ∑ l : Fin p, (a k * a l) * (∫ ω, w i ω * xi i ω k * xi i ω l ∂P) := by
            have hpoint (ω : Ω) : w i ω * z i ω ^ 2 =
                ∑ k : Fin p, ∑ l : Fin p, (a k * a l) * (w i ω * xi i ω k * xi i ω l) := by
              simp only [z, dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              apply Finset.sum_congr rfl
              intro l _
              ring
            simp only [hpoint]
            rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => (hint i k l).const_mul (a k * a l)))]
            apply Finset.sum_congr rfl
            intro k _
            rw [integral_finset_sum _ (fun l _ => (hint i k l).const_mul (a k * a l))]
            simp only [integral_const_mul]
          simp only [hi, Finset.mul_sum, Finset.sum_mul]
          conv_rhs =>
            rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro l _
          ring
        have hvar : (∑ k, a k * ∑ l, Sigma k l * a l) = ∑ i, ∫ ω, z i ω ^ 2 ∂P := by
          simpa only [one_mul, hsecond] using hexpand (fun _ _ => 1) 1
            (fun _ => aestronglyMeasurable_const) (fun _ => Filter.Eventually.of_forall (by simp))
        rw [hvar]
        have hs (i : Fin n) : ∀ᵐ ω ∂P, ‖xi i ω j ^ 2‖ ≤ delta ^ 2 := by
          filter_upwards [henv i j] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [Real.norm_eq_abs, abs_le] at hω
          have haux : 0 ≤ delta + xi i ω j := by linarith [hω.1]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hω.2) haux]
        have hsInt (i : Fin n) : Integrable (fun ω => xi i ω j ^ 2) P := by
          simpa only [pow_two] using (hlp i j).integrable_mul (hlp i j)
        have hsMean (i : Fin n) : ‖∫ ω, xi i ω j ^ 2 ∂P‖ ≤ delta ^ 2 := by
          have hp0 : 0 ≤ ∫ ω, xi i ω j ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hp0]
          calc
            _ ≤ ∫ _ : Ω, delta ^ 2 ∂P := by
              apply integral_mono_ae (hsInt i) (integrable_const _)
              filter_upwards [hs i] with ω hω
              simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (xi i ω j))] using hω
            _ = _ := by simp
        have hu (w : Fin n → Ω → ℝ) (M : ℝ)
            (hwm' : ∀ i, AEStronglyMeasurable (w i) P)
            (hwb : ∀ i, ∀ᵐ ω ∂P, ‖w i ω‖ ≤ M) :
            |∑ i, ∫ ω, w i ω * z i ω ^ 2 ∂P| ≤ M * ∑ i, ∫ ω, z i ω ^ 2 ∂P := by
          calc
            _ ≤ ∑ i, |∫ ω, w i ω * z i ω ^ 2 ∂P| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, M * ∫ ω, z i ω ^ 2 ∂P := by
              apply Finset.sum_le_sum
              intro i _
              rw [← integral_const_mul]
              calc
                _ ≤ ∫ ω, ‖w i ω * z i ω ^ 2‖ ∂P := by
                  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => w i ω * z i ω ^ 2)
                _ ≤ _ := by
                  apply integral_mono_ae ((hzi i).bdd_mul (hwm' i) (hwb i)).norm ((hzi i).const_mul M)
                  filter_upwards [hwb i] with ω hω
                  rw [norm_mul, Real.norm_eq_abs (z i ω ^ 2), abs_of_nonneg (sq_nonneg _)]
                  exact mul_le_mul_of_nonneg_right hω (sq_nonneg _)
            _ = _ := (Finset.mul_sum _ _ _).symm
        refine ⟨?_, ?_, ?_⟩
        · rw [hexpand (fun i ω => xi i ω j) delta (fun i => (hmeas i j).aestronglyMeasurable) (fun i => henv i j)]
          exact hu _ _ (fun i => (hmeas i j).aestronglyMeasurable) (fun i => henv i j)
        · have hm (i : Fin n) : AEStronglyMeasurable (fun ω => xi i ω j ^ 2) P :=
            ((hmeas i j).pow_const 2).aestronglyMeasurable
          rw [hexpand _ _ hm hs]
          exact (le_abs_self _).trans (hu _ _ hm hs)
        · have hm (i : Fin n) : AEStronglyMeasurable (fun _ : Ω => ∫ ω, xi i ω j ^ 2 ∂P) P := aestronglyMeasurable_const
          have hb' (i : Fin n) : ∀ᵐ _ : Ω ∂P, ‖∫ ω, xi i ω j ^ 2 ∂P‖ ≤ delta ^ 2 :=
            Filter.Eventually.of_forall (fun _ => hsMean i)
          have ht := (le_abs_self _).trans (hu _ _ hm hb')
          rw [← hexpand _ _ hm hb'] at ht
          simpa only [mul_assoc, integral_const_mul] using ht
      let R := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
      letI : IsProbabilityMeasure R := by
        dsimp [R, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
        infer_instance
      have hRg : IsGaussian R := by
        apply isGaussian_of_map_eq_gaussianReal
        intro E
        let cE : Fin r → ℝ := fun k => E (Pi.basisFun ℝ (Fin r) k)
        have he : (E : (Fin r → ℝ) → ℝ) = fun x => ∑ k, cE k * x k := by
          funext x
          conv_lhs => rw [← (Pi.basisFun ℝ (Fin r)).sum_repr x]
          simp only [map_sum, Pi.basisFun_repr, map_smul]
          simp [cE, mul_comm]
        rw [he]
        exact ⟨_, _, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr cE⟩
      letI : IsGaussian R := hRg
      have hEval (k : Fin r) : MeasurePreserving (fun x : Fin r → ℝ => x k) R (gaussianReal 0 1) := by
        exact measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) k
      have hRint (k : Fin r) : integral R (fun x => x k) = 0 := by
        have heq := integral_map (hEval k).aemeasurable (f := fun x => x) (by fun_prop)
        rw [(hEval k).map_eq, integral_id_gaussianReal] at heq
        exact heq.symm
      have hRc : integral R id = 0 := by
        ext k
        let E : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
        change E (integral R id) = 0
        rw [← E.integral_comp_comm IsGaussian.integrable_id]
        exact hRint k
      have hRcv : ∀ j k : Fin r, covariance (fun x : Fin r → ℝ => x j) (fun x => x k) R =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
        intro j k
        by_cases h : j = k
        · subst k
          have he := variance_map (μ := R) (X := id) (hX := by fun_prop) (hY := (hEval j).aemeasurable)
          rw [(hEval j).map_eq, variance_id_gaussianReal] at he
          rw [covariance_self (hEval j).aemeasurable]
          simpa [Matrix.one_apply] using he.symm
        · have hind : iIndepFun (fun (k : Fin r) (x : Fin r → ℝ) => x k) R :=
            iIndepFun_pi (μ := fun _ : Fin r => gaussianReal 0 1) (X := fun _ => id) (fun _ => by fun_prop)
          have hLp (k : Fin r) : MemLp (fun x : Fin r → ℝ => x k) 2 R := by
            let E : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
            exact IsGaussian.memLp_dual R E 2 (by norm_num)
          rw [(hind.indepFun h).covariance_eq_zero (hLp j) (hLp k)]
          simp [Matrix.one_apply, h]
      have hΓm : Measurable Γ.mulVec := (Matrix.mulVecLin Γ).continuous_of_finiteDimensional.measurable
      have hΓG : Measure.map Γ.mulVec R = Measure.map Z Q :=
        hztransport R id measurable_id (by simpa only [Measure.map_id] using hRg) hRc hRcv
      apply closed_boxes_control_rectangle_distance_a5776517 P Q W Z hwm hzm _
        (mul_nonneg hB.le (mul_nonneg (mul_nonneg hd (zero_le_one.trans hkap)) hL0.le))
      intro lo hi
      let box : Set (Fin p → ℝ) := Set.pi Set.univ (fun j => Set.Icc (lo j) (hi j))
      let S : Ω → Fin r → ℝ := fun ω => ∑ i, X i ω
      let ap : Fin (p + p) → ℝ := Fin.addCases hi (fun j => -lo j)
      let a : Fin (2 * p) → ℝ := fun α => ap (Fin.cast (two_mul p) α)
      let face := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection Γ
      let region := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleShiftedRegion Γ a 0
      let fnorm := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceNorm Γ
      have hleft (j : Fin p) (x : Fin r → ℝ) : face (Fin.cast (two_mul p).symm (Fin.castAdd p j)) x = Γ.mulVec x j := by
        simp [face, PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection,
          Matrix.mulVec]
      have hright (j : Fin p) (x : Fin r → ℝ) : face (Fin.cast (two_mul p).symm (Fin.natAdd p j)) x = -Γ.mulVec x j := by
        have e : Fin.cast (by omega : 2 * p = p + p)
            (Fin.cast (two_mul p).symm (Fin.natAdd p j)) = Fin.natAdd p j := Fin.ext rfl
        unfold face PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection
        rw [e, Fin.addCases_right]
      have hregion : region = Γ.mulVec ⁻¹' box := by
        ext x
        change (∀ α, face α x ≤ a α + 0) ↔ ∀ j : Fin p, j ∈ Set.univ → lo j ≤ Γ.mulVec x j ∧ Γ.mulVec x j ≤ hi j
        simp only [add_zero, Set.mem_univ, true_implies]
        constructor
        · intro hx j
          have h₁ := hx (Fin.cast (two_mul p).symm (Fin.castAdd p j))
          have h₂ := hx (Fin.cast (two_mul p).symm (Fin.natAdd p j))
          rw [hleft] at h₁
          rw [hright] at h₂
          have h₁' : Γ.mulVec x j ≤ hi j := by simpa [a, ap] using h₁
          have h₂' : -Γ.mulVec x j ≤ -lo j := by simpa only [a, ap, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_right] using h₂
          exact ⟨by linarith, h₁'⟩
        · intro hx α
          generalize he : Fin.cast (two_mul p) α = β
          have he' : α = Fin.cast (two_mul p).symm β := by rw [← he]; simp
          subst α
          induction β using Fin.addCases with
          | left j => simpa [a, ap, hleft] using (hx j).2
          | right j => simpa only [a, ap, hright, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_right] using neg_le_neg (hx j).1
      have hbox : MeasurableSet box := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
      have hPbox : P.real (W ⁻¹' box) = P.real (S ⁻¹' region) := by
        rw [hregion]
        unfold Measure.real
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [hwX] with ω hω
        change (W ω ∈ box) = (Γ.mulVec (S ω) ∈ box)
        rw [hω]
      have hQbox : Q.real (Z ⁻¹' box) = R.real region := by
        have he := congrArg (fun μ : Measure (Fin p → ℝ) => μ box) hΓG
        change (Measure.map Γ.mulVec R) box = (Measure.map Z Q) box at he
        rw [Measure.map_apply hΓm hbox, Measure.map_apply hzm hbox, ← hregion] at he
        exact congrArg ENNReal.toReal he.symm
      have hfn (x : Fin r → ℝ) : fnorm x = ‖Γ.mulVec x‖ := by
        classical
        unfold fnorm PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceNorm
        rw [← hfaces.2.1 x]
      have hfaceBound (i : Fin n) : ∀ᵐ ω ∂P, fnorm (X i ω) ≤ delta := by
        filter_upwards [hxX i, hxb i] with ω he hb
        rw [hfn, ← he]
        exact hb
      have hSmean : (∫ ω, fnorm (S ω) ∂P) = ∫ ω, ‖W ω‖ ∂P := by
        apply integral_congr_ae
        filter_upwards [hwX] with ω he
        rw [hfn, he]
      have hGmean : integral R fnorm = ∫ ω, ‖Z ω‖ ∂Q := by
        have heq := congrArg (fun μ : Measure (Fin p → ℝ) => integral μ (fun x => ‖x‖)) hΓG
        change integral (Measure.map Γ.mulVec R) (fun x => ‖x‖) =
          integral (Measure.map Z Q) (fun x => ‖x‖) at heq
        rw [integral_map hΓm.aemeasurable (by fun_prop), integral_map hzm.aemeasurable (by fun_prop)] at heq
        simpa only [hfn] using heq
      let F : (Fin r → ℝ) → ℝ := fun x => (1 + ∑ α : Fin (2 * p), Real.exp ((face α x - a α) / h))⁻¹
      have hsm' : |P.real (S ⁻¹' region) - R.real region| ≤
          |(∫ ω, F (S ω) ∂P) - integral R F| + Csmooth * h * kap * L := by
        have hb := hsmooth P R n p r delta Γ X id hn hp hr hd hΓinj hrow hXm hXi hXc hXX
          measurable_id (by simpa only [Measure.map_id] using hRg) hRc hRcv hfaceBound h hh hdh a
        change |P.real (S ⁻¹' region) - R.real region| ≤ |(∫ ω, F (S ω) ∂P) - integral R F| +
          Csmooth * h * min (Real.sqrt L) (1 + max (∫ ω, fnorm (S ω) ∂P) (integral R fnorm)) * L at hb
        rw [hSmean, hGmean] at hb
        exact hb
      change |P.real (W ⁻¹' box) - Q.real (Z ⁻¹' box)| ≤ B * (delta * kap * L)
      rw [hPbox, hQbox]
      refine hsm'.trans ?_
      have hA1h : A1 * delta ≤ h := mul_le_mul_of_nonneg_right hA₁ hd
      have hA4h : A4 * delta ≤ h := mul_le_mul_of_nonneg_right hA₄ hd
      have hdata := hprop P Q n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
        delta (delta ^ 2) hRM r Γ hrSigma hΓrank hΓ h hA1h ap
      have hA3h : A3 * delta ≤ h := mul_le_mul_of_nonneg_right hA₃ hd
      have hreg4 : h * L ≤ cStar := hreg.trans hc₁
      have h1data := hh1 P Q n p r delta xi W Sigma Γ
        (fun ω => PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.toSupport Γ (Z ω))
        hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hrSigma hΓrank hΓ
      let xp : Fin n → Ω → _ := fun i ω =>
        PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.toSupport Γ (xi i ω)
      let gp : ΩG → _ := fun ω =>
        PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.toSupport Γ (Z ω)
      let FP := PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother Γ ap h
      let P0 := PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.slepianMean P Q xp gp FP
      let Pa := PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.dropoutMean P Q xp gp FP ep
      let R4 := PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.seededRemainder P Q xp gp FP ep
      let J : Matrix (Fin r) (Fin p) ℝ := (Γ.transpose * Γ)⁻¹ * Γ.transpose
      have hgram : IsUnit (Γ.transpose * Γ).det := by
        apply (Matrix.isUnit_iff_isUnit_det _).mp
        have hpdef := Matrix.PosDef.conjTranspose_mul_self Γ hΓinj
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpdef
        exact hpdef.isUnit
      have hJΓ : J * Γ = 1 := by
        rw [show J = (Γ.transpose * Γ)⁻¹ * Γ.transpose from rfl, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hgram]
      have hleftInv : Function.LeftInverse J.mulVec Γ.mulVec := by
        intro x
        rw [Matrix.mulVec_mulVec, hJΓ, Matrix.one_mulVec]
      have hJm : Measurable J.mulVec := (Matrix.mulVecLin J).continuous_of_finiteDimensional.measurable
      have hsupport (z : Fin p → ℝ) :
          (PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.toSupport Γ z).ofLp = J.mulVec z := by
        unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.toSupport
        dsimp [J]
        exact Matrix.mulVec_mulVec z _ _
      have hxpform (i : Fin n) (ω : Ω) : (xp i ω).ofLp = J.mulVec (xi i ω) := hsupport _
      have hgpform (ω : ΩG) : (gp ω).ofLp = J.mulVec (Z ω) := hsupport _
      have hxpAE (i : Fin n) : (fun ω => (xp i ω).ofLp) =ᵐ[P] X i := by
        filter_upwards [hxX i] with ω hω
        rw [hxpform, hω]
        exact hleftInv (X i ω)
      have hgplaw : Measure.map (fun ω => (gp ω).ofLp) Q = R := by
        have heq : (fun ω => (gp ω).ofLp) = J.mulVec ∘ Z := funext hgpform
        rw [heq, ← Measure.map_map hJm hzm, ← hΓG, Measure.map_map hJm hΓm]
        have hid : J.mulVec ∘ Γ.mulVec = id := funext hleftInv
        rw [hid, Measure.map_id]
      let E := MeasurableEquiv.toLp 2 (Fin r → ℝ)
      have hxpE (i : Fin n) : xp i =ᵐ[P] (fun ω => E (X i ω)) := by
        filter_upwards [hxpAE i] with ω hω
        exact congrArg (WithLp.toLp 2) hω
      have hxpM (i : Fin n) : Measurable (xp i) := by
        have he : xp i = E ∘ J.mulVec ∘ xi i := funext (fun ω => congrArg (WithLp.toLp 2) (hxpform i ω))
        rw [he]
        exact E.measurable.comp (hJm.comp (hxm i))
      have hgpM : Measurable gp := by
        have he : gp = E ∘ J.mulVec ∘ Z := funext (fun ω => congrArg (WithLp.toLp 2) (hgpform ω))
        rw [he]
        exact E.measurable.comp (hJm.comp hzm)
      have hxpI : iIndepFun xp P :=
        iIndepFun.congr (fun i => (hxpE i).symm) (hXi.comp (fun _ => E) (fun _ => E.measurable))
      let JL : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
        ({ toFun := fun z => WithLp.toLp 2 (J.mulVec z)
           map_add' := fun x y => congrArg (WithLp.toLp 2) ((Matrix.mulVecLin J).map_add x y)
           map_smul' := fun c x => congrArg (WithLp.toLp 2) ((Matrix.mulVecLin J).map_smul c x) } :
          (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).toContinuousLinearMap
      have hJL (i : Fin n) : xp i = JL ∘ xi i := funext (fun ω => congrArg (WithLp.toLp 2) (hxpform i ω))
      have hxpB (i : Fin n) : ∀ᵐ ω ∂P, ‖xp i ω‖ ≤ ‖JL‖ * delta := by
        filter_upwards [hxb i] with ω hb
        rw [hJL]
        exact (JL.le_opNorm (xi i ω)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      have hxpLp (i : Fin n) : MemLp (xp i) 2 P :=
        MemLp.of_bound (hxpM i).aestronglyMeasurable (‖JL‖ * delta) (hxpB i)
      have hxpC (i : Fin n) : integral P (xp i) = 0 := by
        have hi : Integrable (xi i) P := Integrable.of_bound (hxm i).aestronglyMeasurable delta (hxb i)
        rw [hJL]
        change (∫ ω, JL (xi i ω) ∂P) = 0
        rw [JL.integral_comp_comm hi, hxc i, map_zero]
      have hxpCov (j k : Fin r) : (∑ i, ∫ ω, xp i ω j * xp i ω k ∂P) = if j = k then 1 else 0 := by
        rw [← Matrix.one_apply, ← hXX j k]
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        filter_upwards [hxpAE i] with ω he
        exact congrArg (fun x : Fin r → ℝ => x j * x k) he
      have hxpEnvelope (i : Fin n) : ∀ᵐ ω ∂P, ‖Γ.mulVec (EuclideanSpace.equiv (Fin r) ℝ (xp i ω))‖ ≤ delta := by
        filter_upwards [hxpAE i, hfaceBound i] with ω he hb
        change ‖Γ.mulVec (xp i ω).ofLp‖ ≤ delta
        rw [he, ← hfn]
        exact hb
      have hrowNorm (j : Fin p) : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Γ j)‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        change √(∑ k : Fin r, ‖Γ j k‖ ^ 2) = 1
        simp only [Real.norm_eq_abs, sq_abs, hrow, Real.sqrt_one]
      have hR4 (t : ℝ) (ht : 0 < t) (ht' : t < 1) :=
        hg2 P Q n p r delta Γ xp gp hn hp hr hrp hd hrowNorm hΓinj hxpM hxpI hxpC hxpLp hxpCov
          hxpEnvelope hgpM hgplaw h hh hA3h hep ap t ht ht'
      let Gq : ΩG → Fin r → ℝ := fun ω => (gp ω).ofLp
      have hGqm : Measurable Gq := by
        have heq : Gq = J.mulVec ∘ Z := funext hgpform
        rw [heq]
        exact hJm.comp hzm
      have hGqg : IsGaussian (Measure.map Gq Q) := by rw [hgplaw]; exact hRg
      have hGqc : integral Q Gq = 0 := by
        have he := integral_map (μ := Q) hGqm.aemeasurable (f := id) (by fun_prop)
        rw [hgplaw] at he
        exact he.symm.trans hRc
      have hGqcv (j k : Fin r) : covariance (fun ω => Gq ω j) (fun ω => Gq ω k) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
        let Ej : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        let Ek : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
        have he := covariance_map (μ := Q) (Z := Gq) (X := fun x => x j) (Y := fun x => x k)
          Ej.continuous.aestronglyMeasurable Ek.continuous.aestronglyMeasurable hGqm.aemeasurable
        rw [hgplaw, hRcv] at he
        exact he.symm
      have hHQ : Measure.map (fun ω => Γ.mulVec (Gq ω)) Q = Measure.map Z Q := by
        change Measure.map (Γ.mulVec ∘ Gq) Q = _
        rw [← Measure.map_map hΓm hGqm, hgplaw, hΓG]
      have hGQmean : (∫ ω, ‖Γ.mulVec (Gq ω)‖ ∂Q) = ∫ ω, ‖Z ω‖ ∂Q := by
        have he := congrArg (fun K : Measure (Fin p → ℝ) => integral K (fun x => ‖x‖)) hHQ
        change integral (Measure.map (Γ.mulVec ∘ Gq) Q) (fun x => ‖x‖) =
          integral (Measure.map Z Q) (fun x => ‖x‖) at he
        rw [integral_map (hΓm.comp hGqm).aemeasurable (by fun_prop),
          integral_map hzm.aemeasurable (by fun_prop)] at he
        exact he
      have hOuterData := h1data hGqm hGqg hGqc hGqcv h hh hA4h hreg4
      let xh := fun i ω => PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SupportCoordinates Γ (xi i ω)
      have hxh (i : Fin n) (ω : Ω) : xh i ω = (xp i ω).ofLp := by
        unfold xh PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SupportCoordinates
        rw [hxpform]
      let Ph := fun (a' : Fin (p + p) → ℝ) (t : ℝ) =>
        PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededExpectation P Q xh Gq Γ a' h ep t
      have hPhPa (t : ℝ) : Ph ap t = Pa t := by
        unfold Ph Pa
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededExpectation
          PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.dropoutMean
        unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskAverage
        dsimp only
        have hsets : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
          ext I
          simp [Finset.mem_powerset]
        rw [hsets]
        apply Finset.sum_congr rfl
        intro I _
        have hwt : (∏ i : Fin n, if i ∈ I then (1 - t) / (1 + t)^2 else 1 - (1 - t) / (1 + t)^2) =
            PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskWeight t I := by
          rfl
        rw [hwt]
        congr 1
        apply integral_congr_ae
        filter_upwards with pair
        unfold FP PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
          PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.dropout
        simp only [hxh, Gq]
        congr 2
        apply Finset.sum_congr rfl
        intro α _
        congr 3
        have hvec : (fun k => ((1 + t) * ∑ i ∈ I, (xp i pair.1).ofLp k +
            Real.sqrt (t + ep) * (gp pair.2).ofLp k) / Real.sqrt (1 + ep)) =
            EuclideanSpace.equiv (Fin r) ℝ
              ((Real.sqrt (1 + ep))⁻¹ • PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.dropoutRaw xp gp ep t I pair) := by
          unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.dropoutRaw
          simp only [map_smul, map_add, map_sum, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
          funext k
          simp only [div_eq_inv_mul, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
          have he : (∑ i ∈ I, (xp i pair.1).ofLp k) = ∑ i : Fin n,
              (EuclideanSpace.equiv (Fin r) ℝ)
                (PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskedSummand xp I i pair.1) k := by
            rw [show I = Finset.univ.filter (fun i => i ∈ I) by ext i; simp, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi' : i ∈ I <;>
              simp [hi', PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskedSummand]
          rw [he]
          rfl
        rw [hvec]
        induction α using Fin.addCases with
        | left j =>
          simp [PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal,
            Matrix.mulVec, dotProduct]
        | right j =>
          rw [Fin.addCases_right]
          unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal
          rw [Fin.addCases_right]
          simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have hHlog (a' : Fin (p + p) → ℝ) : Continuous
          (PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ a' h) := by
        unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother
        apply Continuous.inv₀
        · apply continuous_const.add
          apply continuous_finset_sum
          intro α _
          have hproj : Continuous (fun x : Fin r → ℝ =>
              Fin.addCases (motive := fun _ : Fin (p + p) => ℝ) (fun j => Γ.mulVec x j) (fun j => -Γ.mulVec x j) α) := by
            induction α using Fin.addCases with
            | left j =>
              simp only [Fin.addCases_left]
              exact (continuous_apply j).comp (Matrix.mulVecLin Γ).continuous_of_finiteDimensional
            | right j =>
              rw [show (fun x : Fin r → ℝ => Fin.addCases (motive := fun _ : Fin (p + p) => ℝ) (fun l => Γ.mulVec x l)
                  (fun l => -Γ.mulVec x l) (Fin.natAdd p j)) = fun x => -Γ.mulVec x j by funext x; rw [Fin.addCases_right]]
              exact ((continuous_apply j).comp (Matrix.mulVecLin Γ).continuous_of_finiteDimensional).neg
          exact Real.continuous_exp.comp ((hproj.sub continuous_const).div_const _)
        · intro x
          have hnon : 0 ≤ ∑ α : Fin (p + p), Real.exp ((Fin.addCases (motive := fun _ : Fin (p + p) => ℝ) (fun j => Γ.mulVec x j)
              (fun j => -Γ.mulVec x j) α - a' α) / h) := Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)
          linarith
      have hHrange (a' : Fin (p + p) → ℝ) (x : Fin r → ℝ) :
          0 ≤ PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ a' h x ∧
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ a' h x ≤ 1 := by
        unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother
        constructor
        · positivity
        · apply inv_le_one_of_one_le₀
          exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _))
      have hPhCont (a' : Fin (p + p) → ℝ) : ContinuousOn (Ph a') (Set.Icc (0 : ℝ) 1) := by
        unfold Ph PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededExpectation
        apply continuousOn_finset_sum
        intro I _
        apply ContinuousOn.mul
        · have hc : ContinuousOn (fun t : ℝ => (1 - t) / (1 + t)^2) (Set.Icc (0 : ℝ) 1) :=
            (continuous_const.sub continuous_id).continuousOn.div
              ((continuous_const.add continuous_id).pow 2).continuousOn
              (fun t ht => pow_ne_zero _ (by linarith [ht.1]))
          apply continuousOn_finset_prod
          intro i _
          by_cases hi' : i ∈ I
          · simpa only [hi', if_true] using hc
          · simpa only [hi', if_false] using continuousOn_const.sub hc
        · apply Continuous.continuousOn
          apply continuous_of_dominated (bound := fun _ : Ω × ΩG => 1)
          · intro t
            apply (hHlog a').measurable.comp _ |>.aestronglyMeasurable
            unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
            have hxhM (i : Fin n) : Measurable (xh i) := by
              have he : xh i = J.mulVec ∘ xi i := funext (fun ω => (hxh i ω).trans (hxpform i ω))
              rw [he]
              exact hJm.comp (hxm i)
            fun_prop
          · intro t
            exact Filter.Eventually.of_forall (fun pair => by rw [Real.norm_eq_abs, abs_of_nonneg (hHrange a' _).1]; exact (hHrange a' _).2)
          · exact integrable_const _
          · exact Filter.Eventually.of_forall (fun pair => (hHlog a').comp (by
              unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
              fun_prop))
      have hseed := hdata.2 ep hep0.le
      have hcubic (t : ℝ) (ht : 0 < t) (ht' : t < 1) : |deriv Pa t - R4 t| ≤ C1 * delta * kap * L := by
        obtain ⟨hder, hb⟩ := hseed t ht ht'
        obtain ⟨hterm, _⟩ := hb rfl hep
        change HasDerivAt Pa (_ + R4 t) t at hder
        rw [hder.deriv, add_sub_cancel_right, abs_neg]
        refine hterm.trans ?_
        change C1 * delta * kap * L * t / (t + ep) ≤ C1 * delta * kap * L
        apply (div_le_iff₀ (by positivity : 0 < t + ep)).2
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hep0.le)
          (mul_nonneg (mul_nonneg (mul_nonneg hC1.le hd) (zero_le_one.trans hkap)) hL0.le)
      have hPaCont : ContinuousOn Pa (Set.Icc (0 : ℝ) 1) := by
        have he : Pa = Ph ap := funext (fun t => (hPhPa t).symm)
        rw [he]
        exact hPhCont ap
      have hPaDiff (t : ℝ) (ht : 0 < t) (ht' : t < 1) : DifferentiableAt ℝ Pa t :=
        (hseed t ht ht').1.differentiableAt
      have hincr (f : ℝ → ℝ) (l u M : ℝ) (hlu : l < u)
          (hf : ContinuousOn f (Set.Icc l u))
          (hdf : ∀ t ∈ Set.Ioo l u, DifferentiableAt ℝ f t)
          (hb : ∀ t ∈ Set.Ioo l u, |deriv f t| ≤ M) :
          |f u - f l| ≤ M * (u - l) := by
        obtain ⟨t, ht, hd'⟩ := exists_deriv_eq_slope f hlu hf (fun t ht => (hdf t ht).differentiableWithinAt)
        have he := hb t ht
        rw [hd', abs_div, abs_of_pos (sub_pos.mpr hlu)] at he
        exact (div_le_iff₀ (sub_pos.mpr hlu)).1 he
      let m := 2 * (p : ℝ)
      let tl := h ^ 2 * m ^ 6
      let tu := (m ^ 6)⁻¹
      have hm : 2 ≤ m := by dsimp [m]; linarith
      have hm0 : 0 < m := by linarith
      have htl : 0 < tl := by dsimp [tl]; positivity
      have htu : 0 < tu := by dsimp [tu]; positivity
      have htu2 : tu < 1 / 2 := by
        have haux : (2 : ℝ) ^ 6 ≤ m ^ 6 := by gcongr
        dsimp [tu]
        apply (inv_lt_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)).2
        norm_num
        linarith
      have hPaLast : |Pa 1 - Pa (1 / 2)| ≤ 3 * C1 * (delta * kap * L) := by
        have hinc := hincr Pa (1/2) 1 (3 * C1 * (delta * kap * L)) (by norm_num)
          (hPaCont.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
          (fun t ht => hPaDiff t (by linarith [ht.1]) ht.2)
          (by
            intro t ht
            have ht0 : 0 < t := by linarith [ht.1]
            obtain ⟨hder, hb⟩ := hseed t ht0 ht.2
            have hb4 := (hb rfl hep).2
            change |R4 t| ≤ C1 * delta ^ 2 * kap * L / (h * (t + ep)) at hb4
            have hb4' : |R4 t| ≤ 2 * C1 * (delta * kap * L) := hb4.trans (by
              apply (div_le_iff₀ (by positivity : 0 < h * (t + ep))).2
              have he : delta ≤ 2 * (h * (t + ep)) := by
                have hh' := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ t + ep by linarith [ht.1]) hh.le
                linarith
              have hb' := mul_le_mul_of_nonneg_right he
                (show 0 ≤ C1 * delta * kap * L by exact mul_nonneg (mul_nonneg (mul_nonneg hC1.le hd) (zero_le_one.trans hkap)) hL0.le)
              nlinarith only [hb'])
            have htri : |deriv Pa t| ≤ |deriv Pa t - R4 t| + |R4 t| := by
              simpa only [sub_add_cancel] using abs_add_le (deriv Pa t - R4 t) (R4 t)
            linarith [htri, hb4', hcubic t ht0 ht.2])
        refine hinc.trans ?_
        have hnn : 0 ≤ 3 * C1 * (delta * kap * L) := by positivity
        exact mul_le_of_le_one_right hnn (by norm_num)
      have hPhBound (a' : Fin (p + p) → ℝ) (t : ℝ) :
          |Ph a' t| ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            |∏ i : Fin n, if i ∈ I then (1 - t) / (1 + t)^2 else 1 - (1 - t) / (1 + t)^2| := by
        unfold Ph PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededExpectation
        dsimp only
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro I _
        rw [abs_mul]
        apply mul_le_of_le_one_right (abs_nonneg _)
        let f := fun pair : Ω × ΩG => PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ a' h
          (PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
            (fun i => xh i pair.1) (Gq pair.2) I ep t)
        change |integral (P.prod Q) f| ≤ 1
        have hf (x : Ω × ΩG) : ‖f x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hHrange a' _).1]
          exact (hHrange a' _).2
        have hfm : Measurable f := by
          apply (hHlog a').measurable.comp
          unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
          have hxm' (i : Fin n) : Measurable (xh i) := by
            have he : xh i = J.mulVec ∘ xi i := funext (fun ω => (hxh i ω).trans (hxpform i ω))
            rw [he]
            exact hJm.comp (hxm i)
          fun_prop
        have hfI := Integrable.of_bound (μ := P.prod Q) hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf)
        have he := norm_integral_le_integral_norm (μ := P.prod Q) f
        refine (by simpa only [Real.norm_eq_abs] using he : |integral (P.prod Q) f| ≤ _).trans ?_
        have hle := integral_mono hfI.norm (integrable_const (1 : ℝ)) hf
        simpa using hle
      have hOuter (l u' : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u') (hu : u' ≤ 1 / 2)
          (hrange : u' ≤ tl ∨ l ≥ tu) : |Pa u' - Pa l| ≤ C4 * h * kap * L := by
        have hb := hOuterData l u' hl hlu hu (by simpa [tl, tu, m, Nat.cast_add, two_mul] using hrange)
        change sSup (Set.range (fun a' => |Ph a' u' - Ph a' l|)) ≤ C4 * h *
          min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) (∫ ω, ‖Γ.mulVec (Gq ω)‖ ∂Q)) * L at hb
        rw [hGQmean] at hb
        rw [← hPhPa u', ← hPhPa l]
        refine le_trans (b := sSup (Set.range (fun a' => |Ph a' u' - Ph a' l|))) ?_ hb
        apply le_csSup
        swap
        · exact ⟨ap, rfl⟩
        refine ⟨(∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            |∏ i : Fin n, if i ∈ I then (1 - u') / (1 + u')^2 else 1 - (1 - u') / (1 + u')^2|) +
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            |∏ i : Fin n, if i ∈ I then (1 - l) / (1 + l)^2 else 1 - (1 - l) / (1 + l)^2|), ?_⟩
        rintro _ ⟨a', rfl⟩
        exact (abs_sub_le (Ph a' u') 0 (Ph a' l)).trans (by
          simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (hPhBound a' u') (hPhBound a' l))
      have hk0 : 0 ≤ kap := zero_le_one.trans hkap
      let c0 := C1 * delta * kap * L
      let cS := C3 * (m * (r : ℝ) * delta ^ 2)
      let cP := C3 * (m ^ 2 * Real.sqrt (r : ℝ) * delta ^ 2) / h
      have hcS : 0 ≤ cS := by dsimp [cS]; positivity
      have hcP : 0 ≤ cP := by dsimp [cP]; positivity
      have hmajor (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
          |deriv Pa t| ≤ c0 + cS / (Real.sqrt t)^3 + cP / Real.sqrt t := by
        have htri : |deriv Pa t| ≤ |deriv Pa t - R4 t| + |R4 t| := by
          simpa only [sub_add_cancel] using abs_add_le (deriv Pa t - R4 t) (R4 t)
        have hR := hR4 t ht ht'
        change |R4 t| ≤ C3 * (m * (r : ℝ) * delta ^ 2 / (t + ep)^((3 : ℝ)/2) +
          m^2 * Real.sqrt (r : ℝ) * delta^2 / (h * Real.sqrt (t + ep))) at hR
        have hpow : (t + ep)^((3 : ℝ)/2) = (Real.sqrt (t + ep))^3 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
        have hs := Real.sqrt_le_sqrt (show t ≤ t + ep by linarith)
        have s0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
        have sv : 0 < Real.sqrt (t + ep) := s0.trans_le hs
        have hS : cS / (Real.sqrt (t + ep))^3 ≤ cS / (Real.sqrt t)^3 := by
          apply div_le_div_of_nonneg_left hcS (by positivity)
          gcongr
        have hP : cP / Real.sqrt (t + ep) ≤ cP / Real.sqrt t := div_le_div_of_nonneg_left hcP s0 hs
        have hform : C3 * (m * (r : ℝ) * delta ^ 2 / (Real.sqrt (t + ep))^3 +
            m^2 * Real.sqrt (r : ℝ) * delta^2 / (h * Real.sqrt (t + ep))) =
            cS / (Real.sqrt (t + ep))^3 + cP / Real.sqrt (t + ep) := by
          dsimp [cS, cP]
          ring
        rw [hpow, hform] at hR
        have hcb : |deriv Pa t - R4 t| ≤ c0 := hcubic t ht ht'
        linarith
      let ant (t : ℝ) := c0 * t - 2 * cS * (Real.sqrt t)⁻¹ + 2 * cP * Real.sqrt t
      have hant (t : ℝ) (ht : 0 < t) : HasDerivAt ant
          (c0 + cS / (Real.sqrt t)^3 + cP / Real.sqrt t) t := by
        have hs := Real.hasDerivAt_sqrt ht.ne'
        have hs0 := (Real.sqrt_pos.mpr ht).ne'
        have ha := (((hasDerivAt_id t).const_mul c0).sub ((hs.inv hs0).const_mul (2*cS))).add
          (hs.const_mul (2*cP))
        convert ha using 1
        field_simp
        <;> ring
      have hGapIntegral (hgap : tl < tu) : |Pa tu - Pa tl| ≤ ant tu - ant tl := by
        have hct : ContinuousOn ant (Set.Icc tl tu) := by
          dsimp [ant]
          apply ContinuousOn.add
          · apply ContinuousOn.sub (by fun_prop)
            exact continuousOn_const.mul (Real.continuous_sqrt.continuousOn.inv₀
              (fun t ht => (Real.sqrt_pos.mpr (htl.trans_le ht.1)).ne'))
          · fun_prop
        have hcp := hPaCont.mono (show Set.Icc tl tu ⊆ Set.Icc (0 : ℝ) 1 from fun t ht =>
          ⟨htl.le.trans ht.1, ht.2.trans (htu2.le.trans (by norm_num))⟩)
        have horder (s : ℝ) (hs : s = 1 ∨ s = -1) : s * (Pa tu - Pa tl) ≤ ant tu - ant tl := by
          let f := fun t => ant t - s * Pa t
          have hfc : ContinuousOn f (Set.Icc tl tu) := hct.sub (continuousOn_const.mul hcp)
          have hfder (t : ℝ) (ht : t ∈ Set.Ioo tl tu) : HasDerivAt f
              (c0 + cS / (Real.sqrt t)^3 + cP / Real.sqrt t - s * deriv Pa t) t :=
            (hant t (htl.trans ht.1)).sub ((hPaDiff t (htl.trans ht.1) (ht.2.trans (htu2.trans (by norm_num)))).hasDerivAt.const_mul s)
          obtain ⟨x, hx, hxe⟩ := exists_deriv_eq_slope f hgap hfc (fun t ht => (hfder t ht).differentiableAt.differentiableWithinAt)
          rw [(hfder x hx).deriv] at hxe
          have hn : 0 ≤ c0 + cS / (Real.sqrt x)^3 + cP / Real.sqrt x - s * deriv Pa x := by
            have hm' := abs_le.mp (hmajor x (htl.trans hx.1) (hx.2.trans (htu2.trans (by norm_num))))
            rcases hs with hs | hs <;> rw [hs] <;> linarith
          rw [hxe] at hn
          have hnn := (le_div_iff₀ (sub_pos.mpr hgap)).mp hn
          dsimp [f] at hnn
          linarith
        have h₁ := horder 1 (Or.inl rfl)
        have h₂ := horder (-1) (Or.inr rfl)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hGap (hgap : tl < tu) : |Pa tu - Pa tl| ≤ (C1 + 4 * C3) * (delta * kap * L) := by
        have hsM : 0 < m ^ 3 := by positivity
        have hsL : Real.sqrt tl = h * m ^ 3 := by
          dsimp [tl]
          rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le, show m ^ 6 = (m ^ 3)^2 by ring,
            Real.sqrt_sq hsM.le]
        have hsU : Real.sqrt tu = (m ^ 3)⁻¹ := by
          dsimp [tu]
          rw [Real.sqrt_inv, show m ^ 6 = (m ^ 3)^2 by ring, Real.sqrt_sq hsM.le]
        have hrle : (r : ℝ) ≤ m := by
          have he : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrp
          dsimp [m]; linarith
        have hroot : Real.sqrt (r : ℝ) ≤ m := by
          have he : (r : ℝ) ≤ m ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ m by positivity) (show 0 ≤ m-1 by linarith)]
          simpa only [Real.sqrt_sq hm0.le] using Real.sqrt_le_sqrt he
        have hm2 : m ≤ m * m := by nlinarith [mul_nonneg hm0.le (show 0 ≤ m-1 by linarith)]
        have hc3d : 0 ≤ C3 * delta ^ 2 := by positivity
        have hbS : cS * (Real.sqrt tl)⁻¹ ≤ C3 * delta^2 / h := by
          rw [hsL]
          have he : m * (r : ℝ) ≤ m ^ 3 := calc
            _ ≤ m * m := mul_le_mul_of_nonneg_left hrle hm0.le
            _ ≤ m ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hm2 hm0.le]
          dsimp [cS]
          rw [← div_eq_mul_inv]
          apply (div_le_div_iff₀ (by positivity : 0 < h * m^3) hh).2
          have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ C3*delta^2*h by positivity)
          nlinarith only [hmul]
        have hbP : cP * Real.sqrt tu ≤ C3 * delta^2 / h := by
          rw [hsU]
          have he : m^2 * Real.sqrt (r : ℝ) ≤ m ^ 3 := by
            nlinarith only [mul_le_mul_of_nonneg_left hroot (sq_nonneg m)]
          dsimp [cP]
          rw [← div_eq_mul_inv, div_div]
          apply (div_le_div_iff₀ (by positivity : 0 < h * m^3) hh).2
          have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ C3*delta^2*h by positivity)
          nlinarith only [hmul]
        have hδ : C3 * delta^2 / h ≤ C3 * (delta * kap * L) := by
          apply (div_le_iff₀ hh).2
          have he : delta ≤ kap * L * h := by
            have he₁ : 1 ≤ kap * L := by
              simpa only [one_mul] using mul_le_mul hkap hL zero_le_one hk0
            exact hdh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁ hh.le)
          nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hC3.le hd)]
        have hlen : c0 * (tu - tl) ≤ c0 := mul_le_of_le_one_right (by dsimp [c0]; positivity) (by linarith)
        have hdS : 0 ≤ cS * (Real.sqrt tu)⁻¹ := by positivity
        have hdP : 0 ≤ cP * Real.sqrt tl := by positivity
        refine (hGapIntegral hgap).trans ?_
        dsimp only [ant]
        have hzS := hbS.trans hδ
        have hzP := hbP.trans hδ
        dsimp only [c0] at hlen
        linarith only [hlen, hzS, hzP, hdS, hdP]
      have hfirst : |Pa (1 / 2) - Pa 0| ≤ (C1 + 4*C3) * (delta * kap * L) + 2*C4*h*kap*L := by
        by_cases hgap : tl < tu
        · have hi := hOuter 0 tl (by norm_num) htl.le (hgap.le.trans htu2.le) (Or.inl le_rfl)
          have hf := hOuter tu (1/2) htu.le htu2.le le_rfl (Or.inr le_rfl)
          have hg := hGap hgap
          linarith only [abs_sub_le (Pa (1/2)) (Pa tu) (Pa 0), abs_sub_le (Pa tu) (Pa tl) (Pa 0), hi, hf, hg]
        · have hi := hOuter 0 tu (by norm_num) htu.le htu2.le (Or.inl (le_of_not_gt hgap))
          have hf := hOuter tu (1/2) htu.le htu2.le le_rfl (Or.inr le_rfl)
          have hnon : 0 ≤ (C1 + 4*C3) * (delta * kap * L) := by positivity
          linarith only [abs_sub_le (Pa (1/2)) (Pa tu) (Pa 0), hi, hf, hnon]
      let ve := ep / (1 + ep)
      have hve : 0 < ve := by dsimp [ve]; positivity
      have hve1 : ve < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have hveep : ve ≤ ep := div_le_self hep0.le (by linarith)
      have hP0form (t : ℝ) : P0 t = ∫ w : Ω × ΩG,
          FP (Real.sqrt (1 - t) • (∑ i, xp i w.1) + Real.sqrt t • gp w.2) ∂(P.prod Q) := by
        rfl
      have hFP (x : EuclideanSpace ℝ (Fin r)) : FP x =
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ ap h x.ofLp := by
        unfold FP PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.smoother
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother
        congr 2
        apply Finset.sum_congr rfl
        intro α _
        congr 3
        induction α using Fin.addCases with
        | left j =>
          simp [PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal,
            Matrix.mulVec, dotProduct]
        | right j =>
          dsimp only
          rw [Fin.addCases_right]
          unfold PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.signedNormal
          rw [Fin.addCases_right]
          simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
          rfl
      have hFPcont : Continuous FP := by
        have heq : FP = (PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ ap h) ∘
            EuclideanSpace.equiv (Fin r) ℝ := funext hFP
        rw [heq]
        exact (hHlog ap).comp (EuclideanSpace.equiv (Fin r) ℝ).continuous
      have hFPbound (x : EuclideanSpace ℝ (Fin r)) : ‖FP x‖ ≤ 1 := by
        rw [hFP, Real.norm_eq_abs, abs_of_nonneg (hHrange ap _).1]
        exact (hHrange ap _).2
      have hP0c : Continuous P0 := by
        rw [show P0 = (fun t => ∫ w : Ω × ΩG,
          FP (Real.sqrt (1 - t) • (∑ i, xp i w.1) + Real.sqrt t • gp w.2) ∂(P.prod Q)) from funext hP0form]
        apply continuous_of_dominated (bound := fun _ : Ω × ΩG => 1)
        · intro t
          apply (hFPcont.measurable.comp _).aestronglyMeasurable
          fun_prop
        · exact fun t => Filter.Eventually.of_forall (fun w => hFPbound _)
        · exact integrable_const _
        · exact Filter.Eventually.of_forall (fun w => hFPcont.comp (by fun_prop))
      have hInitial : |P0 ve - P0 0| ≤ 2 * C1 * (delta * kap * L) := by
        let M := 2 * C1 * delta * kap / h^2
        have hinc := hincr P0 0 ve M hve hP0c.continuousOn
          (fun t ht => (hdata.1 t ht.1 (ht.2.trans hve1)).1.differentiableAt)
          (by
            intro t ht
            obtain ⟨hd', hcu, hrem⟩ := hdata.1 t ht.1 (ht.2.trans hve1)
            rw [hd'.deriv]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul]
            have hcoef : |-(Real.sqrt (1 - t) / 4)| ≤ 1 := by
              rw [abs_neg, abs_of_nonneg (by positivity)]
              have hs : Real.sqrt (1 - t) ≤ 1 := by simpa using Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith [ht.1])
              linarith
            have hh4 : C1 * delta^2 * kap / h^3 ≤ C1 * delta * kap / h^2 := by
              have hb := mul_le_mul_of_nonneg_left hdh (show 0 ≤ C1 * delta * kap by positivity)
              apply (div_le_div_iff₀ (by positivity : 0 < h^3) (by positivity : 0 < h^2)).2
              nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg h)]
            have he := (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans hcu
            change _ ≤ C1 * delta * kap / h^2 at he
            change _ ≤ C1 * delta^2 * kap / h^3 at hrem
            have hhrem := hrem.trans hh4
            exact (add_le_add he hhrem).trans_eq (by dsimp [M]; ring))
        rw [sub_zero] at hinc
        refine hinc.trans ?_
        have he : M * ve ≤ M * ep := mul_le_mul_of_nonneg_left hveep (by dsimp [M]; positivity)
        refine he.trans_eq ?_
        dsimp [M, ep]
        field_simp
      have hFagree (x : EuclideanSpace ℝ (Fin r)) : FP x = F x.ofLp := by
        rw [hFP]
        unfold F
          PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother
        dsimp only
        congr 2
        apply Fintype.sum_equiv (Fin.castOrderIso (two_mul p).symm).toEquiv
        intro α
        have he : (Fin.castOrderIso (two_mul p).symm).toEquiv α = Fin.cast (two_mul p).symm α := rfl
        rw [he]
        have he' : Fin.cast (two_mul p) (Fin.cast (two_mul p).symm α) = α := by simp
        simp only [a, he']
        congr 3
      have hPstart : P0 0 = ∫ ω, F (S ω) ∂P := by
        rw [hP0form]
        simp only [sub_zero, Real.sqrt_one, one_smul, Real.sqrt_zero, zero_smul, add_zero]
        rw [integral_fun_fst (fun ω => FP (∑ i, xp i ω)), probReal_univ, one_smul]
        apply integral_congr_ae
        filter_upwards [Filter.eventually_all.mpr hxpAE] with ω he
        rw [hFagree]
        congr 1
        change (EuclideanSpace.equiv (Fin r) ℝ) (∑ i, xp i ω) = ∑ i, X i ω
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => he i)
      have hPhCollapse (t : ℝ) (I : Finset (Fin n))
          (hweight : ∀ J : Finset (Fin n), (∏ i : Fin n, if i ∈ J then (1-t)/(1+t)^2 else 1-(1-t)/(1+t)^2) = if J = I then 1 else 0) :
          Ph ap t = ∫ w : Ω × ΩG,
            PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ ap h
              (PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
                (fun i => xh i w.1) (Gq w.2) I ep t) ∂(P.prod Q) := by
        unfold Ph PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededExpectation
        dsimp only
        simp only [hweight, ite_mul, one_mul, zero_mul]
        simp [Finset.mem_powerset]
      have hPh0 := hPhCollapse 0 Finset.univ (by
        intro I
        by_cases he : I = Finset.univ
        · subst I; simp
        · rw [if_neg he]
          have hnsub : ¬ Finset.univ ⊆ I := fun hs => he (Finset.Subset.antisymm (Finset.subset_univ I) hs)
          change ¬ ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∈ I at hnsub
          push_neg at hnsub
          obtain ⟨i, _, hi'⟩ := hnsub
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi']))
      have hPh1 := hPhCollapse 1 ∅ (by
        intro I
        by_cases he : I = ∅
        · subst I; simp
        · rw [if_neg he]
          obtain ⟨i, hi'⟩ := Finset.nonempty_iff_ne_empty.mpr he
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi']))
      have hPaEnd : Pa 1 = integral R F := by
        rw [← hPhPa, hPh1]
        unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
        have hden : Real.sqrt (1 + ep) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        simp only [Finset.sum_empty, mul_zero, zero_add, mul_div_cancel_left₀ _ hden]
        let H := PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1LogisticSmoother Γ ap h
        change (∫ w : Ω × ΩG, H (Gq w.2) ∂(P.prod Q)) = integral R F
        rw [integral_fun_snd (fun ω => H (Gq ω)), probReal_univ, one_smul]
        have he : H = F := by
          funext x
          have he₁ := hFP (WithLp.toLp 2 x)
          have he₂ := hFagree (WithLp.toLp 2 x)
          exact he₁.symm.trans he₂
        have hi := integral_map (μ := Q) hGqm.aemeasurable (f := H) (hHlog ap).aestronglyMeasurable
        rw [hgplaw] at hi
        rw [← he]
        exact hi.symm
      have hjoin : P0 ve = Pa 0 := by
        rw [hP0form, ← hPhPa, hPh0]
        apply integral_congr_ae
        filter_upwards with w
        rw [hFP]
        congr 1
        have hden : 0 < 1 + ep := by positivity
        have h1ve : 1 - ve = (1 + ep)⁻¹ := by
          dsimp [ve]
          field_simp
          <;> ring
        have hvs : Real.sqrt ve = Real.sqrt ep / Real.sqrt (1 + ep) :=
          Real.sqrt_div hep0.le _
        rw [show (Real.sqrt (1 - ve) • (∑ i, xp i w.1) + Real.sqrt ve • gp w.2).ofLp =
            (EuclideanSpace.equiv (Fin r) ℝ) (Real.sqrt (1 - ve) • (∑ i, xp i w.1) + Real.sqrt ve • gp w.2) from rfl]
        rw [h1ve, Real.sqrt_inv, hvs, map_add, map_smul, map_smul, map_sum]
        unfold PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.h1SeededVector
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, zero_add, add_zero, one_mul, hxh, Gq]
        change (Real.sqrt (1 + ep))⁻¹ * (∑ i : Fin n, (xp i w.1).ofLp k) +
          (Real.sqrt ep / Real.sqrt (1 + ep)) * (gp w.2).ofLp k =
          ((∑ i : Fin n, (xp i w.1).ofLp k) + Real.sqrt ep * (gp w.2).ofLp k) / Real.sqrt (1 + ep)
        ring
      have hdis : |(∫ ω, F (S ω) ∂P) - integral R F| ≤
          6 * C1 * (delta * kap * L) + 4 * C3 * (delta * kap * L) + 2 * C4 * h * kap * L := by
        rw [← hPstart, ← hPaEnd, abs_sub_comm (P0 0)]
        have hI := hInitial
        rw [hjoin] at hI
        linarith only [hI, hfirst, hPaLast, abs_sub_le (Pa 1) (Pa (1/2)) (P0 0),
          abs_sub_le (Pa (1/2)) (Pa 0) (P0 0)]
      refine (add_le_add hdis (le_refl (Csmooth * h * kap * L))).trans ?_
      have hnum : 0 ≤ C1 * (delta * kap * L) := by positivity
      dsimp only [B, h]
      nlinarith only [hnum]
    obtain ⟨B, hB, hsmall⟩ := hsmall
    let K := B * D + B + A / (c * b) + A / c
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK, ?_⟩
    intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
    let L := Real.log (Real.exp 1 * (p : ℝ))
    let g := ∫ ω, ‖Z ω‖ ∂Q
    let kap := min (Real.sqrt L) (1 + max (∫ ω, ‖W ω‖ ∂P) g)
    change theorem1RectangleDistance P Q W Z ≤ K * (delta * g * L) ∧
      theorem1RectangleDistance P Q W Z ≤ K * (delta * L ^ ((3 : ℝ) / 2))
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp'
    have hL : 1 ≤ L := by
      dsimp [L]
      rw [Real.log_mul (Real.exp_ne_zero _) hp0.ne', Real.log_exp]
      linarith [Real.log_nonneg hp']
    have hL0 : 0 < L := zero_lt_one.trans_le hL
    have hgs : b ≤ g := hbase Q p Z hp hzm hzg hzc (fun j => (hzcv j j).trans (hdiag j))
    have hg : 0 < g := hb.trans_le hgs
    have hsqrt : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
    have hpow : L ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hKD : B * D ≤ K := by
      have : 0 ≤ A / (c * b) := by positivity
      have : 0 ≤ A / c := by positivity
      dsimp [K]; linarith
    have hKB : B ≤ K := (le_mul_of_one_le_right hB.le hD).trans hKD
    by_cases hreg : A * delta * L ≤ c
    · have hδL : delta * L ≤ 1 := by
        have hh : delta * L ≤ A * delta * L := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hd) hL0.le
        linarith
      have hcb := hchain P Q n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
      change (∫ ω, ‖W ω‖ ∂P) ≤ Cchain * (g + delta * L) at hcb
      have hgb : 1 ≤ g / b := (le_div_iff₀ hb).2 (by simpa using hgs)
      have hmax : max (∫ ω, ‖W ω‖ ∂P) g ≤ (1 + Cchain * (1 + 1 / b)) * g := by
        apply max_le
        · calc
            _ ≤ Cchain * (g + delta * L) := hcb
            _ ≤ Cchain * (g + g / b) := by gcongr; exact hδL.trans hgb
            _ = (Cchain * (1 + 1 / b)) * g := by ring
            _ ≤ (1 + Cchain * (1 + 1 / b)) * g := by
              exact mul_le_mul_of_nonneg_right (by linarith) hg.le
        · have : 0 ≤ Cchain * (1 + 1 / b) := by positivity
          exact le_mul_of_one_le_left hg.le (by linarith)
      have hkG : kap ≤ D * g := calc
        kap ≤ 1 + max (∫ ω, ‖W ω‖ ∂P) g := min_le_right _ _
        _ ≤ g / b + (1 + Cchain * (1 + 1 / b)) * g := add_le_add hgb hmax
        _ = D * g := by dsimp [D]; ring
      have hρ := hsmall P Q n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv hreg
      change theorem1RectangleDistance P Q W Z ≤ B * (delta * kap * L) at hρ
      constructor
      · refine hρ.trans ?_
        calc
          B * (delta * kap * L) ≤ B * (delta * (D * g) * L) := by gcongr
          _ = (B * D) * (delta * g * L) := by ring
          _ ≤ K * (delta * g * L) := by gcongr
      · refine hρ.trans ?_
        rw [hpow]
        have hkL : kap ≤ Real.sqrt L := min_le_left _ _
        calc
          B * (delta * kap * L) ≤ B * (delta * Real.sqrt L * L) := by gcongr
          _ = B * (delta * (L * Real.sqrt L)) := by ring
          _ ≤ K * (delta * (L * Real.sqrt L)) := by gcongr
    · have hbig : c < A * delta * L := lt_of_not_ge hreg
      have h1 : 1 ≤ A / (c * b) * (delta * g * L) := by
        have hh : c * b ≤ (A * delta * L) * g :=
          mul_le_mul hbig.le hgs hb.le (by positivity)
        field_simp [hc.ne', hb.ne']
        nlinarith only [hh]
      have h2 : 1 ≤ A / c * (delta * L ^ ((3 : ℝ) / 2)) := by
        rw [hpow]
        have hh := mul_le_mul hbig.le hsqrt zero_le_one (by positivity : 0 ≤ A * delta * L)
        field_simp [hc.ne']
        nlinarith only [hh]
      have ha1 : A / (c * b) ≤ K := by
        have : 0 ≤ A / c := by positivity
        dsimp [K]
        linarith [mul_nonneg hB.le (zero_le_one.trans hD)]
      have ha2 : A / c ≤ K := by
        have : 0 ≤ A / (c * b) := by positivity
        dsimp [K]
        linarith [mul_nonneg hB.le (zero_le_one.trans hD)]
      exact ⟨(hdistance P Q W Z).trans (h1.trans (by gcongr)),
        (hdistance P Q W Z).trans (h2.trans (by gcongr))⟩
  obtain ⟨K, hK, hbound⟩ := hraw
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
  dsimp only
  have hb := hbound P Q n p delta xi W Z Sigma hn hp hd hxm hxi hxc hxb hwm hws hcov hdiag hzm hzg hzc hzcv
  dsimp only at hb
  have hcommon (x : ℝ) (hx : theorem1RectangleDistance P Q W Z ≤ K * x) :
      theorem1RectangleDistance P Q W Z ≤ max 1 K * min 1 x := by
    rcases le_total (1 : ℝ) x with h | h
    · rw [min_eq_left h, mul_one]
      exact (hdistance P Q W Z).trans (le_max_left _ _)
    · rw [min_eq_right h]
      by_cases hx0 : 0 ≤ x
      · exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
      · have hK1 : K ≤ 1 ∨ 1 ≤ K := le_total _ _
        rcases hK1 with hK1 | hK1
        · have hpos : 0 ≤ theorem1RectangleDistance P Q W Z := by
            unfold theorem1RectangleDistance
            apply le_csSup
            · use 1
              rintro _ ⟨A, hA, rfl⟩
              have hm (R : Measure Ω) [IsProbabilityMeasure R] (B : Set Ω) : R.real B ≤ 1 := by
                have h' := measure_mono (Set.subset_univ B) (μ := R)
                rw [measure_univ] at h'
                simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h'
              have hw := hm P (W ⁻¹' A)
              have hz : Q.real (Z ⁻¹' A) ≤ 1 := by
                have h' := measure_mono (Set.subset_univ (Z ⁻¹' A)) (μ := Q)
                rw [measure_univ] at h'
                simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h'
              have hw0 : 0 ≤ P.real (W ⁻¹' A) := ENNReal.toReal_nonneg
              have hz0 : 0 ≤ Q.real (Z ⁻¹' A) := ENNReal.toReal_nonneg
              rw [abs_le]
              constructor <;> linarith
            · exact ⟨Set.univ, ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, by simp⟩, by simp⟩
          exact False.elim ((not_lt_of_ge (hpos.trans hx)) (mul_neg_of_pos_of_neg hK (lt_of_not_ge hx0)))
        · simpa [max_eq_right hK1] using hx
  exact ⟨hcommon _ hb.1, hcommon _ hb.2⟩
  /- @proof-region region.root.8e620fff1396 end -/

end Statlib.Imported

