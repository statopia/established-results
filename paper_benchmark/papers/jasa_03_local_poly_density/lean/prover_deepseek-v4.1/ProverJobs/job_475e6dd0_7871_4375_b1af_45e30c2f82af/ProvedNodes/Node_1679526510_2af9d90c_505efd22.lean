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
theorem gram_limit_convergence_and_posdef_2af9d90c : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ)
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (I : Set ℝ)
    (hI : I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (0 : ℝ) 1 ∨
      I = Set.Icc (-1 : ℝ) 0)
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hI_vol : Filter.Tendsto
      (fun n : ℕ => volume
        (((scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) \ I) ∪
          (I \ (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1))))
      Filter.atTop (nhds (0 : ENNReal))),
    (let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun i j =>
        densityAt ν x * ∫ u in I, polyBasis p u i * polyBasis p u j * K u;
      (∀ i j : Fin (p + 1),
          Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n) i j)
            Filter.atTop (nhds (A i j))) ∧
        Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n))
          Filter.atTop (nhds A) ∧
        A.PosDef) := by
  /- @proof-region region.target-node.session.61984b0d38a4a8c4 begin -/
  intro ν _ p hp x K h I hI hf_pos hK_nonneg hK_cont hK_support hI_vol
  classical
  let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun i j => densityAt ν x * ∫ u in I, polyBasis p u i * polyBasis p u j * K u
  change (∀ i j : Fin (p + 1),
      Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n) i j)
        Filter.atTop (nhds (A i j))) ∧
    Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n))
        Filter.atTop (nhds A) ∧
    Matrix.PosDef A
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hsub : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [← hK_support]
      exact subset_closure
    by_contra hne
    exact hu (hsub (by simpa [Function.mem_support] using hne))
  have hφ_cont : ∀ i j : Fin (p + 1),
      ContinuousOn (fun u : ℝ => polyBasis p u i * polyBasis p u j * K u)
        (Set.Icc (-1 : ℝ) 1) := by
    intro i j
    have hi : Continuous (fun u : ℝ => polyBasis p u i) := by
      simpa [polyBasis] using (continuous_id.pow (i : ℕ))
    have hj : Continuous (fun u : ℝ => polyBasis p u j) := by
      simpa [polyBasis] using (continuous_id.pow (j : ℕ))
    exact (hi.continuousOn.mul hj.continuousOn).mul hK_cont
  have hφ_bdd : ∀ i j : Fin (p + 1),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        ‖polyBasis p u i * polyBasis p u j * K u‖ ≤ B := by
    intro i j
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hφ_cont i j)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro u hu
    exact (hB u hu).trans (le_max_left _ _)
  have hI_subset : I ⊆ Set.Icc (-1 : ℝ) 1 := by
    rcases hI with rfl | rfl | rfl <;> intro u hu <;> simp at hu ⊢ <;>
      constructor <;> linarith
  have hI_meas : MeasurableSet I := by
    rcases hI with rfl | rfl | rfl <;> exact measurableSet_Icc
  have hsupp_meas : MeasurableSet (Measure.support ν) :=
    (Measure.isClosed_support (μ := ν)).measurableSet
  have hscaledSupport_meas : ∀ n : ℕ,
      MeasurableSet (scaledSupport ν x (h n)) := by
    intro n
    have hcont_aff : Continuous (fun u : ℝ => x + h n * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact hsupp_meas.preimage hcont_aff.measurable
  have h_entry : ∀ i j : Fin (p + 1),
      Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n) i j)
        Filter.atTop (nhds (A i j)) := by
    intro i j
    let φ : ℝ → ℝ := fun u => polyBasis p u i * polyBasis p u j * K u
    have hφ_int_Icc : IntegrableOn φ (Set.Icc (-1 : ℝ) 1) volume :=
      (hφ_cont i j).integrableOn_Icc
    have hφ_zero_out : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → φ u = 0 := by
      intro u hu
      simp [φ, hK_zero u hu]
    have hφ_int : Integrable φ volume := by
      have hind : (Set.Icc (-1 : ℝ) 1).indicator φ = φ := by
        funext u
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · simp [Set.indicator, hu]
        · simp [Set.indicator, hu, hφ_zero_out u hu]
      rw [← hind]
      exact (integrable_indicator_iff (s := Set.Icc (-1 : ℝ) 1) (f := φ)
        measurableSet_Icc).2 hφ_int_Icc
    obtain ⟨B, hB0, hB⟩ := hφ_bdd i j
    have hbound_n : ∀ n : ℕ,
        ‖(∫ u in scaledSupport ν x (h n), φ u) - (∫ u in I, φ u)‖ ≤
          B * (volume (symmDiff (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) I)).toReal := by
      intro n
      let U : Set ℝ := scaledSupport ν x (h n)
      let S : Set ℝ := U ∩ Set.Icc (-1 : ℝ) 1
      let D : Set ℝ := symmDiff S I
      have hU_meas : MeasurableSet U := hscaledSupport_meas n
      have hS_meas : MeasurableSet S := hU_meas.inter measurableSet_Icc
      have hD_meas : MeasurableSet D := hS_meas.symmDiff hI_meas
      have hU_ind_int : Integrable (U.indicator φ) volume :=
        hφ_int.indicator hU_meas
      have hS_ind_int : Integrable (S.indicator φ) volume :=
        hφ_int.indicator hS_meas
      have hI_ind_int : Integrable (I.indicator φ) volume :=
        hφ_int.indicator hI_meas
      have h_ind_eq : U.indicator φ = S.indicator φ := by
        funext u
        by_cases huIcc : u ∈ Set.Icc (-1 : ℝ) 1
        · have hmem : u ∈ U ↔ u ∈ S := by
            constructor
            · intro hu
              exact ⟨hu, huIcc⟩
            · intro hu
              exact hu.1
          by_cases huU : u ∈ U
          · have huS : u ∈ S := hmem.mp huU
            simp [Set.indicator, huU, huS]
          · have huS : u ∉ S := fun hs => huU (hmem.mpr hs)
            simp [Set.indicator, huU, huS]
        · simp [Set.indicator, hφ_zero_out u huIcc]
      have hU_S : ∫ u : ℝ, U.indicator φ u = ∫ u : ℝ, S.indicator φ u := by
        rw [h_ind_eq]
      have hU_to_S : ∫ u in U, φ u = ∫ u in S, φ u := by
        rw [← integral_indicator (μ := volume) (f := φ) hU_meas,
          ← integral_indicator (μ := volume) (f := φ) hS_meas]
        exact hU_S
      have hdiff : (∫ u in U, φ u) - (∫ u in I, φ u) =
          ∫ u : ℝ, (S.indicator φ u - I.indicator φ u) := by
        rw [hU_to_S, ← integral_indicator (μ := volume) (f := φ) hS_meas,
          ← integral_indicator (μ := volume) (f := φ) hI_meas,
          ← integral_sub hS_ind_int hI_ind_int]
      have hg_support : ∀ u : ℝ, u ∉ D →
          S.indicator φ u - I.indicator φ u = 0 := by
        intro u huD
        by_cases huS : u ∈ S <;> by_cases huI : u ∈ I
        · simp [Set.indicator, huS, huI]
        · exfalso
          exact huD (by simp [D, Set.mem_symmDiff, huS, huI])
        · exfalso
          exact huD (by simp [D, Set.mem_symmDiff, huS, huI])
        · simp [Set.indicator, huS, huI]
      have hD_sub : D ⊆ Set.Icc (-1 : ℝ) 1 := by
        intro u huD
        rcases Set.symmDiff_subset_union huD with huS | huI
        · exact huS.2
        · exact hI_subset huI
      have hD_lt : volume D < ⊤ :=
        (measure_mono hD_sub).trans_lt isCompact_Icc.measure_lt_top
      have hg_bound : ∀ u : ℝ, u ∈ D →
          ‖S.indicator φ u - I.indicator φ u‖ ≤ B := by
        intro u huD
        by_cases huIcc : u ∈ Set.Icc (-1 : ℝ) 1
        · have hφB : |φ u| ≤ B := by simpa [φ] using hB u huIcc
          by_cases huS : u ∈ S <;> by_cases huI : u ∈ I <;>
            simp [Set.indicator, huS, huI, hφB, hB0]
        · simp [Set.indicator, hφ_zero_out u huIcc, hB0]
      calc
        ‖(∫ u in U, φ u) - (∫ u in I, φ u)‖
            = ‖∫ u : ℝ, (S.indicator φ u - I.indicator φ u)‖ := by rw [hdiff]
        _ = ‖∫ u in D, (S.indicator φ u - I.indicator φ u)‖ := by
              rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_support]
        _ ≤ B * volume.real D :=
              norm_setIntegral_le_of_norm_le_const hD_lt hg_bound
        _ = B * (volume D).toReal := by rw [Measure.real_def]
    have hlim0 : Filter.Tendsto
        (fun n : ℕ => B * (volume (symmDiff (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) I)).toReal)
        Filter.atTop (nhds 0) := by
      have hvol_real : Filter.Tendsto
          (fun n : ℕ => (volume (symmDiff (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) I)).toReal)
          Filter.atTop (nhds 0) := by
        have hcomp := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hI_vol
        simpa [symmDiff] using hcomp
      simpa using hvol_real.const_mul B
    have hnorm_diff : Filter.Tendsto
        (fun n : ℕ =>
          ‖(∫ u in scaledSupport ν x (h n), φ u) - (∫ u in I, φ u)‖)
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun n => norm_nonneg _) hbound_n hlim0
    have hint_tendsto : Filter.Tendsto
        (fun n : ℕ => ∫ u in scaledSupport ν x (h n), φ u)
        Filter.atTop (nhds (∫ u in I, φ u)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_diff
    have hscaled_tendsto : Filter.Tendsto
        (fun n : ℕ => densityAt ν x * ∫ u in scaledSupport ν x (h n), φ u)
        Filter.atTop (nhds (densityAt ν x * ∫ u in I, φ u)) :=
      hint_tendsto.const_mul (densityAt ν x)
    simpa [A, asymptoticA, φ] using hscaled_tendsto
  have h_symm : Matrix.IsSymm A := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [A]
    congr 1
    have hfun : (fun u : ℝ => polyBasis p u j * polyBasis p u i * K u) =
        (fun u : ℝ => polyBasis p u i * polyBasis p u j * K u) := by
      funext u
      ring
    rw [hfun]
  refine ⟨h_entry, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact h_entry i j
  · have hHerm : A.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose] using h_symm
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro c hc
    let P : ℝ → ℝ := fun u => ∑ i : Fin (p + 1), c i * polyBasis p u i
    let Q : ℝ → ℝ := fun u => P u ^ 2 * K u
    have hφI_int : ∀ i j : Fin (p + 1),
        IntegrableOn
          (fun u : ℝ => polyBasis p u i * polyBasis p u j * K u) I volume := by
      intro i j
      exact ((hφ_cont i j).integrableOn_Icc).mono_set hI_subset
    have hpoint : ∀ u : ℝ,
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          c i * c j * (polyBasis p u i * polyBasis p u j * K u)) = Q u := by
      intro u
      dsimp only [Q, P]
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hterm_int : ∀ i j : Fin (p + 1),
        IntegrableOn
          (fun u : ℝ => c i * c j * (densityAt ν x *
            (polyBasis p u i * polyBasis p u j * K u))) I volume := by
      intro i j
      have h := (hφI_int i j).const_mul (c i * c j * densityAt ν x)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hterm_eq : ∀ i j : Fin (p + 1),
        c i * c j * (densityAt ν x *
            ∫ u in I, polyBasis p u i * polyBasis p u j * K u) =
          ∫ u in I, c i * c j * (densityAt ν x *
            (polyBasis p u i * polyBasis p u j * K u)) := by
      intro i j
      have hfun : (fun u : ℝ => c i * c j * (densityAt ν x *
            (polyBasis p u i * polyBasis p u j * K u))) =
          (fun u : ℝ => (c i * c j * densityAt ν x) *
            (polyBasis p u i * polyBasis p u j * K u)) := by
        funext u
        ring
      rw [hfun]
      rw [integral_const_mul]
      ring
    have hdot : star c ⬝ᵥ A.mulVec c =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          c i * c j * (densityAt ν x *
            ∫ u in I, polyBasis p u i * polyBasis p u j * K u) := by
      simp [dotProduct, Matrix.mulVec, A, Finset.mul_sum, Finset.sum_mul,
        mul_assoc, mul_left_comm, mul_comm]
    have hR (u : ℝ) :
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          c i * c j * (densityAt ν x *
            (polyBasis p u i * polyBasis p u j * K u))) =
          densityAt ν x * Q u := by
      have hfac :
          (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            c i * c j * (densityAt ν x *
              (polyBasis p u i * polyBasis p u j * K u))) =
          (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            c i * c j * (polyBasis p u i * polyBasis p u j * K u)) *
            densityAt ν x := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hfac, hpoint u, mul_comm]
    have hsum_integral :
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          c i * c j * (densityAt ν x *
            ∫ u in I, polyBasis p u i * polyBasis p u j * K u)) =
          ∫ u in I, densityAt ν x * Q u := by
      calc
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          c i * c j * (densityAt ν x *
            ∫ u in I, polyBasis p u i * polyBasis p u j * K u))
            = ∑ i : Fin (p + 1), ∫ u in I,
                ∑ j : Fin (p + 1), c i * c j * (densityAt ν x *
                  (polyBasis p u i * polyBasis p u j * K u)) := by
                apply Finset.sum_congr rfl
                intro i hi
                calc
                  (∑ j : Fin (p + 1), c i * c j * (densityAt ν x *
                      ∫ u in I, polyBasis p u i * polyBasis p u j * K u))
                      = ∑ j : Fin (p + 1), ∫ u in I,
                          c i * c j * (densityAt ν x *
                            (polyBasis p u i * polyBasis p u j * K u)) := by
                        apply Finset.sum_congr rfl
                        intro j hj
                        exact hterm_eq i j
                  _ = ∫ u in I, ∑ j : Fin (p + 1),
                          c i * c j * (densityAt ν x *
                            (polyBasis p u i * polyBasis p u j * K u)) :=
                        (integral_finset_sum Finset.univ
                          (fun j hj => hterm_int i j)).symm
        _ = ∫ u in I, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
                c i * c j * (densityAt ν x *
                  (polyBasis p u i * polyBasis p u j * K u)) :=
                (integral_finset_sum Finset.univ
                  (fun i hi => integrable_finset_sum Finset.univ
                    (fun j hj => hterm_int i j))).symm
        _ = ∫ u in I, densityAt ν x * Q u := by
                apply setIntegral_congr_fun hI_meas
                intro u hu
                exact hR u
    have hquad : star c ⬝ᵥ A.mulVec c =
        densityAt ν x * ∫ u in I, Q u := by
      rw [hdot, hsum_integral]
      rw [integral_const_mul]
    have hQpos : 0 < ∫ u in I, Q u := by
      have hP_cont : Continuous P := by
        simp only [P]
        exact continuous_finset_sum Finset.univ (fun i hi =>
          continuous_const.mul (by simpa [polyBasis] using continuous_id.pow (i : ℕ)))
      have hQ_cont_Icc : ContinuousOn Q (Set.Icc (-1 : ℝ) 1) :=
        (hP_cont.pow 2).continuousOn.mul hK_cont
      have hQ_cont_I : ContinuousOn Q I := hQ_cont_Icc.mono hI_subset
      have hQ_int_I : IntegrableOn Q I volume :=
        (hQ_cont_Icc.integrableOn_Icc).mono_set hI_subset
      have hQ_nonneg : ∀ u : ℝ, 0 ≤ Q u := fun u =>
        mul_nonneg (sq_nonneg (P u)) (hK_nonneg u)
      have hQ_nonneg_I : 0 ≤ ∫ u in I, Q u :=
        setIntegral_nonneg hI_meas (fun u hu => hQ_nonneg u)
      by_contra hnot
      have hzero : ∫ u in I, Q u = 0 :=
        le_antisymm (le_of_not_gt hnot) hQ_nonneg_I
      have haeQ : Q =ᶠ[ae (volume.restrict I)] 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall hQ_nonneg) hQ_int_I).mp hzero
      have hmu_zero : (volume.restrict I) {v : ℝ | Q v ≠ 0} = 0 := by
        simpa using (MeasureTheory.ae_iff.mp haeQ)
      have hP_zero_supp : ∀ u : ℝ, u ∈ Function.support K ∩ interior I → P u = 0 := by
        intro u hu
        have huK : u ∈ Function.support K := hu.1
        have hu_int : u ∈ interior I := hu.2
        by_contra hPne
        have hKne : K u ≠ 0 := Function.mem_support.mp huK
        have hKpos : 0 < K u := lt_of_le_of_ne (hK_nonneg u) (Ne.symm hKne)
        have hPsq_pos : 0 < P u ^ 2 := sq_pos_of_ne_zero hPne
        have hQpos_u : 0 < Q u := mul_pos hPsq_pos hKpos
        have hu_nhds : I ∈ nhds u := mem_interior_iff_mem_nhds.mp hu_int
        have hQcont_at : ContinuousAt Q u := hQ_cont_I.continuousAt hu_nhds
        have hQ_event : ∀ᶠ v in nhds u, 0 < Q v :=
          hQcont_at.eventually (isOpen_Ioi.mem_nhds hQpos_u)
        obtain ⟨δQ, hδQpos, hδQ⟩ := Metric.eventually_nhds_iff.mp hQ_event
        obtain ⟨δI, hδIpos, hδI⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
        let ε : ℝ := min δQ δI
        have hεpos : 0 < ε := lt_min hδQpos hδIpos
        have hBall_sub_I : Metric.ball u ε ⊆ I := by
          intro v hv
          have hvI : v ∈ interior I :=
            hδI (Metric.ball_subset_ball (min_le_right δQ δI) hv)
          exact interior_subset hvI
        have hBall_Qpos : ∀ v ∈ Metric.ball u ε, 0 < Q v := by
          intro v hv
          exact hδQ (Metric.ball_subset_ball (min_le_left δQ δI) hv)
        let B : Set ℝ := Metric.ball u ε
        have hB_open : IsOpen B := Metric.isOpen_ball
        have hB_nonempty : B.Nonempty := ⟨u, Metric.mem_ball_self hεpos⟩
        have hB_vol_pos : 0 < volume B := hB_open.measure_pos volume hB_nonempty
        have hB_meas : MeasurableSet B := hB_open.measurableSet
        have hB_restrict_pos : 0 < (volume.restrict I) B := by
          have hBI : B ∩ I = B := by
            ext v
            constructor
            · intro hv
              exact hv.1
            · intro hv
              exact ⟨hv, hBall_sub_I hv⟩
          rw [Measure.restrict_apply hB_meas, hBI]
          exact hB_vol_pos
        have hB_sub_neq : B ⊆ {v : ℝ | Q v ≠ 0} := by
          intro v hv
          exact ne_of_gt (hBall_Qpos v hv)
        have hB_le : (volume.restrict I) B ≤ (volume.restrict I) {v : ℝ | Q v ≠ 0} :=
          measure_mono hB_sub_neq
        rw [hmu_zero] at hB_le
        exact (not_lt_of_ge hB_le) hB_restrict_pos
      have hP_zero_inter : ∀ u : ℝ, u ∈ interior I → P u = 0 := by
        intro u hu_int
        by_contra hPne
        have hP_event : ∀ᶠ v in nhds u, P v ≠ 0 :=
          hP_cont.continuousAt.eventually (isOpen_ne.mem_nhds hPne)
        obtain ⟨δP, hδPpos, hδP⟩ := Metric.eventually_nhds_iff.mp hP_event
        obtain ⟨δI, hδIpos, hδI⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
        let ε : ℝ := min δP δI
        have hεpos : 0 < ε := lt_min hδPpos hδIpos
        have hu_closure : u ∈ closure (Function.support K) := by
          rw [hK_support]
          exact hI_subset (interior_subset hu_int)
        obtain ⟨v, hv_supp, hv_dist⟩ := Metric.mem_closure_iff.mp hu_closure ε hεpos
        have hv_ball : v ∈ Metric.ball u ε := by
          simpa [Metric.mem_ball, dist_comm] using hv_dist
        have hv_int : v ∈ interior I :=
          hδI (Metric.ball_subset_ball (min_le_right δP δI) hv_ball)
        have hv_ne : P v ≠ 0 :=
          hδP (Metric.ball_subset_ball (min_le_left δP δI) hv_ball)
        exact hv_ne (hP_zero_supp v ⟨hv_supp, hv_int⟩)
      let R : Polynomial ℝ :=
        ∑ i : Fin (p + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      have hR_eval : ∀ u : ℝ, R.eval u = P u := by
        intro u
        simp [R, P, polyBasis, Polynomial.eval_finset_sum]
      have hinter_inf : (interior I).Infinite := by
        rcases hI with rfl | rfl | rfl
        · rw [interior_Icc]
          exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)
        · rw [interior_Icc]
          exact Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)
        · rw [interior_Icc]
          exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 0)
      have hroots_inf : {u : ℝ | R.IsRoot u}.Infinite := by
        apply hinter_inf.mono
        intro u hu
        show R.eval u = 0
        rw [hR_eval u, hP_zero_inter u hu]
      have hR_zero : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R hroots_inf
      have hcoeff_zero : ∀ i : Fin (p + 1), c i = 0 := by
        intro i
        have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (i : ℕ)) hR_zero
        have hcoeff' :
            (∑ x : Fin (p + 1), if (i : ℕ) = (x : ℕ) then c x else 0) = 0 := by
          simpa [R, Polynomial.coeff_C_mul_X_pow] using hcoeff
        have hsum :
            (∑ x : Fin (p + 1), if (i : ℕ) = (x : ℕ) then c x else 0) = c i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x hx hne
            have hne_val : (i : ℕ) ≠ (x : ℕ) := by
              intro hval
              exact hne (Fin.ext hval.symm)
            simp [hne_val]
          · intro hi_empty
            simp at hi_empty
        rw [hsum] at hcoeff'
        exact hcoeff'
      apply hc
      funext i
      exact hcoeff_zero i
    rw [hquad]
    exact mul_pos hf_pos hQpos
  /- @proof-region region.target-node.session.61984b0d38a4a8c4 end -/

end Statlib.Imported

