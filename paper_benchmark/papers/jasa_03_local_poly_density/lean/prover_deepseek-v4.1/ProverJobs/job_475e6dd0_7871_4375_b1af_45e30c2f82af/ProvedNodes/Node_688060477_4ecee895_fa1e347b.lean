import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1358958808_eba17da5_2f98997e
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1949350102_7eee932c_cfa9c75f
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_483861424_95a9e482_135a5f00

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
theorem gram_matrix_concentration_inverse_4ecee895 : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hX_support : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop),
    let r : ℕ → ℝ := fun n => h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))
    let m : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n ω => Matrix.of (fun (a b : Fin (p + 1)) =>
        ∑ i ∈ Finset.range n,
          (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) * K ((X i ω - x) / h n))
    let A : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n => asymptoticA ν p K x (h n)
    let E : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun n ω => Matrix.of (fun (a b : Fin (p + 1)) =>
        ((n : ℝ) * h n)⁻¹ * (m n ω a b) - A n a b)
    (∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧
        ∀ n : ℕ, n0 ≤ n →
          μ.real {ω : Ω | C * r n < ‖E n ω‖} < ε) ∧
    Filter.Tendsto
      (fun n : ℕ => μ.real {ω : Ω | Matrix.det (m n ω) = 0})
      Filter.atTop (nhds (0 : ℝ)) ∧
    ∃ Δ : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      (∀ n : ℕ, AEMeasurable (Δ n) μ) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
          μ.real {ω : Ω | C * r n < ‖Δ n ω‖} < ε) ∧
      (∀ n : ℕ, ∀ ω : Ω, Matrix.det (m n ω) ≠ 0 →
        (m n ω)⁻¹ = ((n : ℝ) * h n)⁻¹ • ((A n)⁻¹ + Δ n ω)) := by
  /- @proof-region region.target-node.session.8f713d17aa02f8fb begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident
    hX_law hX_support hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero hh_bal
  dsimp only
  let Mmat : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun n ω => Matrix.of (fun a b : Fin (p + 1) =>
      ∑ i ∈ Finset.range n,
        (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
          K ((X i ω - x) / h n))
  let r : ℕ → ℝ := fun n : ℕ =>
    h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))
  let E : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun n ω => Matrix.of (fun a b : Fin (p + 1) =>
      ((n : ℝ) * h n)⁻¹ * Mmat n ω a b - asymptoticA ν p K x (h n) a b)
  change
    (∀ ε : ℝ, 0 < ε →
      ∃ C0 : ℝ, 0 < C0 ∧ ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n →
          μ.real {ω : Ω | C0 * r n < ‖E n ω‖} < ε) ∧
    Filter.Tendsto
      (fun n : ℕ => μ.real {ω : Ω | Matrix.det (Mmat n ω) = (0 : ℝ)})
      Filter.atTop (nhds (0 : ℝ)) ∧
    ∃ Delta : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      (∀ n : ℕ, AEMeasurable (Delta n) μ) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C1 : ℝ, 0 ≤ C1 ∧ ∃ N : ℕ,
          ∀ n : ℕ, N ≤ n →
            μ.real {ω : Ω | C1 * r n < ‖Delta n ω‖} < ε) ∧
      (∀ n : ℕ, ∀ ω : Ω, Matrix.det (Mmat n ω) ≠ (0 : ℝ) →
        (Mmat n ω)⁻¹ =
          (((n : ℝ) * h n)⁻¹) •
            ((asymptoticA ν p K x (h n))⁻¹ + Delta n ω))
  have hAinv :
      ∃ K_A : ℝ, ∃ n_0 : ℕ, ∀ n : ℕ, n_0 ≤ n →
        Matrix.det (asymptoticA ν p K x (h n)) ≠ 0 ∧
          ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ K_A := by
    have hF_smooth : ContDiffWithinAt ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x := by
      obtain ⟨δ, hδpos, _hOrd, hContDiff⟩ := h_support_smooth
      have hxIoo : x ∈ Set.Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
      have hxInter : x ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) :=
        ⟨hx_support, hxIoo⟩
      have hWithin : ContDiffWithinAt ℝ (p + 1)
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) x :=
        hContDiff.contDiffWithinAt hxInter
      have hnhds : Set.Ioo (x - δ) (x + δ) ∈ nhds x :=
        IsOpen.mem_nhds isOpen_Ioo hxIoo
      exact (contDiffWithinAt_inter hnhds).mp hWithin
    obtain ⟨I, _hIeq, _hImeas, _hVol, hblock, _hleft, _hright, _hnone⟩ :=
      support_design_matrix_limit_eba17da5 ν p hp x hx_support hF_cont hF_smooth
        hf_pos K hK_nonneg hK_cont hK_support h hh_pos hh_zero
    dsimp only at hblock
    obtain ⟨_hAtend, _hPos, hAinv⟩ := hblock
    exact hAinv
  have hE_bigO :
      ∀ ε : ℝ, 0 < ε →
        ∃ C0 : ℝ, 0 < C0 ∧ ∃ N : ℕ, 1 ≤ N ∧
          ∀ n : ℕ, N ≤ n →
            μ.real {ω : Ω | C0 * r n < ‖E n ω‖} < ε := by
    have hN_nonneg :
        ∀ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, 0 ≤ ‖A‖ := by
      intro A
      exact norm_nonneg A
    have hN_smul :
        ∀ (c : ℝ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
          ‖c • A‖ = |c| * ‖A‖ := by
      intro c A
      rw [norm_smul, Real.norm_eq_abs]
    have hN_add :
        ∀ A B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
          ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
      intro A B
      exact norm_add_le A B
    intro ε hε
    obtain ⟨C0, hC0pos, N, hNpos, hbound⟩ :=
      gram_matrix_big_o_in_probability_7eee932c μ ν X p hp x hx_support
        h_support_smooth K h hX_meas hX_indep hX_ident hX_law hX_support
        hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero hh_bal
        (fun A => ‖A‖) hN_nonneg hN_smul hN_add ε hε
    refine ⟨C0, hC0pos, N, hNpos, ?_⟩
    intro n hn
    have hmat : ∀ ω : Ω,
        Matrix.of (fun a b : Fin (p + 1) =>
          ((h n)⁻¹ * (n : ℝ)⁻¹) *
              (∑ i ∈ Finset.range n,
                (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
                  K ((X i ω - x) / h n)) -
            densityAt ν x *
              (∫ u in scaledSupport ν x (h n),
                (u ^ ((a : ℕ) + (b : ℕ))) * K u)) =
          E n ω := by
      intro ω
      ext a b
      simp [E, Mmat, Matrix.of_apply, asymptoticA, polyBasis, pow_add]
    have hset :
        {ω : Ω | C0 * (h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))) <
          ‖Matrix.of (fun a b : Fin (p + 1) =>
            (((n : ℝ) * h n)⁻¹ *
                (∑ i ∈ Finset.range n,
                  (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
                    K ((X i ω - x) / h n))) -
              densityAt ν x *
                (∫ u in scaledSupport ν x (h n),
                  (u ^ ((a : ℕ) + (b : ℕ))) * K u))‖} =
        {ω : Ω | C0 * r n < ‖E n ω‖} := by
      ext ω
      simp [Set.mem_setOf_eq, hmat ω, r, E]
    rw [← hset]
    simpa [MeasureTheory.Measure.real] using hbound n hn
  have hE_bigO_weak :
      ∀ ε : ℝ, 0 < ε →
        ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ N : ℕ,
          ∀ n : ℕ, N ≤ n →
            μ.real {ω : Ω | C0 * r n < ‖E n ω‖} < ε := by
    intro ε hε
    obtain ⟨C0, hC0pos, N, _hNpos, hbound⟩ := hE_bigO ε hε
    exact ⟨C0, le_of_lt hC0pos, N, hbound⟩
  have hE_meas : ∀ n : ℕ, AEMeasurable (E n) μ := by
    have hK_meas : Measurable K := by
      classical
      let s : Set ℝ := Set.Icc (-1 : ℝ) 1
      have hs_meas : MeasurableSet s := measurableSet_Icc
      have hK_sub : Function.support K ⊆ s := by
        intro u hu
        have hu' : u ∈ closure (Function.support K) := subset_closure hu
        rw [hK_support] at hu'
        simpa [s] using hu'
      let g : s → ℝ := s.restrict K
      have hg_cont : Continuous g := continuousOn_iff_continuous_restrict.mp hK_cont
      have hg_meas : Measurable g := hg_cont.measurable
      let v : ℝ → ℝ := fun u => if u ∈ s then u else (-1 : ℝ)
      have hv_meas : Measurable v := by
        have h := Measurable.ite (p := fun u : ℝ => u ∈ s) hs_meas
          (measurable_id : Measurable fun u : ℝ => u)
          (measurable_const : Measurable fun _ : ℝ => (-1 : ℝ))
        simpa [v] using h
      have hv_mem : ∀ u : ℝ, v u ∈ s := by
        intro u
        by_cases hu : u ∈ s
        · simpa [v, hu] using hu
        · have hneg : (-1 : ℝ) ∈ s := by simp [s]
          simpa [v, hu] using hneg
      let phi : ℝ → s := fun u => ⟨v u, hv_mem u⟩
      have hphi_meas : Measurable phi := by
        intro t ht
        simpa [phi] using hv_meas.subtype_mk ht
      have hG_meas : Measurable (fun u : ℝ => g (phi u)) := hg_meas.comp hphi_meas
      have hF_meas : Measurable (fun u : ℝ => if u ∈ s then g (phi u) else 0) :=
        Measurable.ite hs_meas hG_meas measurable_const
      have hEq : (fun u : ℝ => if u ∈ s then g (phi u) else 0) = K := by
        funext u
        by_cases hu : u ∈ s
        · simp [hu, phi, v, g]
        · have hKzero : K u = 0 := by
            by_contra hne
            exact hu (hK_sub hne)
          simp [hu, hKzero]
      rwa [← hEq]
    intro n
    refine aemeasurable_pi_lambda _ ?_
    intro i
    refine aemeasurable_pi_lambda _ ?_
    intro j
    have hEntry :
        Measurable (fun ω : Ω => E n ω i j) := by
      have hsum :
          Measurable (fun ω : Ω =>
            ∑ k ∈ Finset.range n,
              (((X k ω - x) / h n) ^ ((i : ℕ) + (j : ℕ))) *
                K (((X k ω - x) / h n))) := by
        refine Finset.measurable_sum (Finset.range n) ?_
        intro k _hk
        have hU : Measurable (fun ω : Ω => (X k ω - x) / h n) := by
          exact ((hX_meas k).sub measurable_const).div measurable_const
        have hPow :
            Measurable (fun ω : Ω =>
              ((X k ω - x) / h n) ^ ((i : ℕ) + (j : ℕ))) := by
          let m : ℕ := (i : ℕ) + (j : ℕ)
          have hm : Measurable (fun ω : Ω => ((X k ω - x) / h n) ^ m) := by
            induction m with
            | zero =>
                simpa using (measurable_const : Measurable fun _ : Ω => (1 : ℝ))
            | succ m ih =>
                simpa [pow_succ] using ih.mul hU
          simpa [m] using hm
        exact hPow.mul (hK_meas.comp hU)
      have hmul :
          Measurable (fun ω : Ω =>
            ((n : ℝ) * h n)⁻¹ *
              ∑ k ∈ Finset.range n,
                (((X k ω - x) / h n) ^ ((i : ℕ) + (j : ℕ))) *
                  K (((X k ω - x) / h n))) :=
        measurable_const.mul hsum
      have hsub := hmul.sub
        (measurable_const : Measurable fun _ : Ω => asymptoticA ν p K x (h n) i j)
      simpa [E, Mmat, Matrix.of] using hsub
    exact hEntry.aemeasurable
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := by
    intro n
    exact add_nonneg (le_of_lt (hh_pos n)) (Real.sqrt_nonneg _)
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds (0 : ℝ)) := by
    have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * h n)⁻¹)
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hh_bal
    have hSqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) * h n)⁻¹))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      Filter.Tendsto.sqrt hInv
    have hSqrt0 : Filter.Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) * h n)⁻¹))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hSqrt
    have hAdd := hh_zero.add hSqrt0
    simpa [r, one_div] using hAdd
  have hPert :=
    matrix_inverse_perturbation_big_o_95a9e482 μ p
      (fun n : ℕ => asymptoticA ν p K x (h n))
      (fun n : ℕ => (asymptoticA ν p K x (h n))⁻¹)
      E r hE_meas hr_nonneg hr_tendsto hE_bigO_weak hAinv
      (by intro n hn; rfl)
  obtain ⟨hSingB, Delta, hDelta_meas, hDelta_bigO, hDelta_invB, hDelta_zeroB⟩ := hPert
  have hAE_eq : ∀ (n : ℕ) (ω : Ω),
      asymptoticA ν p K x (h n) + E n ω =
        (((n : ℝ) * h n)⁻¹) • Mmat n ω := by
    intro n ω
    ext i j
    simp [E, Matrix.smul_apply]
  have hc_ne : ∀ {n : ℕ}, 1 ≤ n → (((n : ℝ) * h n)⁻¹) ≠ 0 := by
    intro n hn
    apply inv_ne_zero
    apply mul_ne_zero
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
      exact ne_of_gt hnpos
    · exact ne_of_gt (hh_pos n)
  have hdet_iff : ∀ (n : ℕ), 1 ≤ n → ∀ ω : Ω,
      Matrix.det (asymptoticA ν p K x (h n) + E n ω) = 0 ↔
        Matrix.det (Mmat n ω) = 0 := by
    intro n hn ω
    rw [hAE_eq n ω, Matrix.det_smul]
    have hpow : ((((n : ℝ) * h n)⁻¹) ^ Fintype.card (Fin (p + 1))) ≠ 0 :=
      pow_ne_zero _ (hc_ne hn)
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hpow
    · intro h
      simp [h]
  refine ⟨hE_bigO, ?_, ?_⟩
  · have hEq :
        (fun n : ℕ => μ.real
          {ω : Ω | Matrix.det (asymptoticA ν p K x (h n) + E n ω) = (0 : ℝ)}) =ᶠ[Filter.atTop]
        (fun n : ℕ => μ.real
          {ω : Ω | Matrix.det (Mmat n ω) = (0 : ℝ)}) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
      have hset :
          {ω : Ω | Matrix.det (asymptoticA ν p K x (h n) + E n ω) = (0 : ℝ)} =
          {ω : Ω | Matrix.det (Mmat n ω) = (0 : ℝ)} := by
        ext ω
        exact hdet_iff n hn ω
      rw [hset]
    exact Filter.Tendsto.congr' hEq hSingB
  · refine ⟨Delta, hDelta_meas, hDelta_bigO, ?_⟩
    intro n ω hdetM
    by_cases hn0 : n = 0
    · subst n
      exfalso
      apply hdetM
      have hM0 : Mmat 0 ω = 0 := by
        ext i j
        change (∑ k ∈ Finset.range 0,
          (((X k ω - x) / h 0) ^ ((i : ℕ) + (j : ℕ))) *
            K (((X k ω - x) / h 0))) = 0
        simp
      rw [hM0]
      exact Matrix.det_zero ⟨⟨0, Nat.succ_pos p⟩⟩
    · have hn1 : 1 ≤ n := by omega
      have hdetB : Matrix.det (asymptoticA ν p K x (h n) + E n ω) ≠ 0 := by
        intro hB0
        exact hdetM ((hdet_iff n hn1 ω).mp hB0)
      have hInvB := hDelta_invB n ω hdetB
      have hBmul :
          (asymptoticA ν p K x (h n) + E n ω) *
            (asymptoticA ν p K x (h n) + E n ω)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetB)
      have hMmul :
          Mmat n ω *
            ((((n : ℝ) * h n)⁻¹) •
              ((asymptoticA ν p K x (h n))⁻¹ + Delta n ω)) = 1 := by
        calc
          Mmat n ω *
              ((((n : ℝ) * h n)⁻¹) •
                ((asymptoticA ν p K x (h n))⁻¹ + Delta n ω))
              = Mmat n ω *
                  ((((n : ℝ) * h n)⁻¹) •
                    (asymptoticA ν p K x (h n) + E n ω)⁻¹) := by rw [hInvB]
          _ = ((((n : ℝ) * h n)⁻¹) • Mmat n ω) *
                  (asymptoticA ν p K x (h n) + E n ω)⁻¹ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = (asymptoticA ν p K x (h n) + E n ω) *
                  (asymptoticA ν p K x (h n) + E n ω)⁻¹ := by
                rw [← hAE_eq n ω]
          _ = 1 := hBmul
      exact Matrix.inv_eq_right_inv hMmul
  /- @proof-region region.target-node.session.8f713d17aa02f8fb end -/

end Statlib.Imported

