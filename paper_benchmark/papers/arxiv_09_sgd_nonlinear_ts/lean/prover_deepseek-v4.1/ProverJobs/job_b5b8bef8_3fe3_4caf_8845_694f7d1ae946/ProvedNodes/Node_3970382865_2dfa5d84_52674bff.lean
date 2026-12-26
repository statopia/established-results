import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1288227036_136008da_2eab86bd

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem unique_stationary_law_2dfa5d84 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (T : 𝒳 → Vec d → Vec d)
    (hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2))
    (Y : ℕ → Ω → 𝒳)
    (hY_indep : iIndepFun Y μΩ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μΩ)
    (hY_law : ∀ k, Measure.map (Y k) μΩ = ν)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_contract : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (h_anchor : ∃ barθ : Vec d,
      eLpNorm (fun ω : Ω => T (Y 0 ω) barθ - barθ) (ENNReal.ofReal p) μΩ < ⊤),
    ∃ π : Measure (Vec d),
      IsProbabilityMeasure π ∧
      Measure.map (fun q : Vec d × 𝒳 => T q.2 q.1) (π.prod ν) = π ∧
      (∀ π' : Measure (Vec d),
        IsProbabilityMeasure π' →
        Measure.map (fun q : Vec d × 𝒳 => T q.2 q.1) (π'.prod ν) = π' →
        π' = π) ∧
      pMoment π p < ⊤ ∧
      (∀ θ : Vec d,
        WeakConvergesToMeasure μΩ
          (fun k ω =>
            Nat.rec (motive := fun _ => Vec d) θ
              (fun j ih => T (Y j ω) ih) k)
          π) := by
  /- @proof-region region.target-node.session.3972a6904e41daac begin -/
  classical
  intro d hd 𝒳 _ Ω _ ν hν μΩ hμΩ T hT_meas Y hY_indep hY_meas hY_law
    p hp r hr0 hr1 h_contract h_anchor
  obtain ⟨barθ, hbarθ⟩ := h_anchor
  obtain ⟨Z, hZ_mem, hZ_tendsto⟩ :=
    backward_composition_limit_136008da hd ν μΩ T hT_meas Y hY_indep hY_meas hY_law
      p hp r hr0 hr1 h_contract barθ hbarθ
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hTθ_meas : ∀ θ : Vec d, Measurable (fun x : 𝒳 => T x θ) := by
    intro θ
    exact hT_meas.comp (measurable_id.prodMk measurable_const)
  have hne0p : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hPhi_cont : ∀ g : BoundedContinuousFunction (Vec d) ℝ,
      Continuous (fun θ : Vec d => ∫ x, g (T x θ) ∂ν) := by
    intro g
    rw [continuous_iff_seqContinuous]
    intro u x hu
    change Tendsto (fun n => ∫ a, g (T a (u n)) ∂ν) atTop
      (𝓝 (∫ a, g (T a x) ∂ν))
    have hsub : Tendsto (fun n => u n - x) atTop (𝓝 (x - x)) :=
      hu.sub tendsto_const_nhds
    have hnorm : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using hsub.norm
    have hdiff_real : Tendsto (fun n => r * ‖u n - x‖) atTop (𝓝 (0 : ℝ)) := by
      have hc : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
      simpa using hc.mul hnorm
    have hbound : Tendsto (fun n => ENNReal.ofReal (r * ‖u n - x‖)) atTop
        (𝓝 (0 : ENNReal)) := by
      simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hdiff_real
    have heLp : Tendsto
        (fun n => eLpNorm (fun a : 𝒳 => T a (u n) - T a x)
          (ENNReal.ofReal p) ν) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ => zero_le _) (fun n => h_contract (u n) x)
    have hXs_ae : ∀ n, AEStronglyMeasurable (fun a : 𝒳 => T a (u n)) ν :=
      fun n => (hTθ_meas (u n)).aestronglyMeasurable
    have hXlim_ae : AEStronglyMeasurable (fun a : 𝒳 => T a x) ν :=
      (hTθ_meas x).aestronglyMeasurable
    have hXs_aemeas : ∀ n, AEMeasurable (fun a : 𝒳 => T a (u n)) ν :=
      fun n => (hTθ_meas (u n)).aemeasurable
    have hTIM : TendstoInMeasure ν (fun n a => T a (u n)) atTop
        (fun a => T a x) :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm hne0p
        hXs_ae hXlim_ae heLp
    have hDist : TendstoInDistribution (fun n a => T a (u n)) atTop
        (fun a => T a x) ν :=
      MeasureTheory.TendstoInMeasure.tendstoInDistribution hTIM hXs_aemeas
    have hMapIntegrals :
        Tendsto (fun n => ∫ z, g z ∂Measure.map (fun a => T a (u n)) ν) atTop
          (𝓝 (∫ z, g z ∂Measure.map (fun a => T a x) ν)) :=
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        hDist.tendsto) g
    have hTargetFun : (fun n => ∫ a, g (T a (u n)) ∂ν)
        = (fun n => ∫ z, g z ∂Measure.map (fun a => T a (u n)) ν) := by
      funext n
      exact (MeasureTheory.integral_map (hXs_aemeas n)
        g.continuous.aestronglyMeasurable).symm
    have hLimFun : (∫ a, g (T a x) ∂ν)
        = ∫ z, g z ∂Measure.map (fun a => T a x) ν :=
      (MeasureTheory.integral_map (hTθ_meas x).aemeasurable
        g.continuous.aestronglyMeasurable).symm
    rw [hTargetFun, hLimFun]
    exact hMapIntegrals
  have hPhi_bound : ∀ (g : BoundedContinuousFunction (Vec d) ℝ) (θ : Vec d),
      ‖∫ x, g (T x θ) ∂ν‖ ≤ ‖g‖ := by
    intro g θ
    have h := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun x : 𝒳 => g (T x θ)) (C := ‖g‖)
      (Filter.Eventually.of_forall fun x =>
        BoundedContinuousFunction.norm_coe_le_norm g (T x θ))
    simpa using h
  have hstep_meas : Measurable (fun q : Vec d × 𝒳 => T q.2 q.1) :=
    hT_meas.comp (measurable_snd.prodMk measurable_fst)
  have hstep_integral : ∀ (μ : Measure (Vec d)), IsFiniteMeasure μ →
      ∀ g : BoundedContinuousFunction (Vec d) ℝ,
        ∫ y, g y ∂Measure.map (fun q : Vec d × 𝒳 => T q.2 q.1) (μ.prod ν)
          = ∫ θ, (∫ x, g (T x θ) ∂ν) ∂μ := by
    intro μ hμ g
    letI : IsFiniteMeasure μ := hμ
    have hcomp_meas : Measurable (fun q : Vec d × 𝒳 => g (T q.2 q.1)) :=
      g.continuous.measurable.comp hstep_meas
    have hint : Integrable (fun q : Vec d × 𝒳 => g (T q.2 q.1)) (μ.prod ν) :=
      MeasureTheory.Integrable.of_bound hcomp_meas.aestronglyMeasurable ‖g‖
        (Filter.Eventually.of_forall fun q =>
          BoundedContinuousFunction.norm_coe_le_norm g (T q.2 q.1))
    rw [MeasureTheory.integral_map hstep_meas.aemeasurable
      g.continuous.aestronglyMeasurable]
    rw [MeasureTheory.integral_prod (fun q : Vec d × 𝒳 => g (T q.2 q.1)) hint]
  let compG : Vec d → (n : ℕ) → (Fin n → 𝒳) → Vec d :=
    fun θ₀ n => Nat.rec (motive := fun n => (Fin n → 𝒳) → Vec d)
      (fun _ => θ₀)
      (fun m ih v => T (v (Fin.last m)) (ih (fun i => v i.castSucc))) n
  have hforward_compG : ∀ (θ₀ : Vec d) (a : ℕ → 𝒳) (n : ℕ),
      Nat.rec (motive := fun _ => Vec d) θ₀ (fun j ih => T (a j) ih) n
        = compG θ₀ n (fun i : Fin n => a i) := by
    intro θ₀ a n
    induction n with
    | zero => rfl
    | succ n ih =>
        simpa [compG] using congrArg (fun z : Vec d => T (a n) z) ih
  have hcompG_meas : ∀ (θ₀ : Vec d) n, Measurable (compG θ₀ n) := by
    intro θ₀ n
    induction n with
    | zero =>
        exact measurable_const
    | succ n ih =>
        change Measurable (fun v : Fin (n + 1) → 𝒳 =>
          T (v (Fin.last n)) (compG θ₀ n (fun i : Fin n => v i.castSucc)))
        have h1 : Measurable (fun v : Fin (n + 1) → 𝒳 => v (Fin.last n)) :=
          measurable_pi_apply (Fin.last n)
        have h2 : Measurable (fun v : Fin (n + 1) → 𝒳 =>
            fun i : Fin n => v i.castSucc) := by
          apply measurable_pi_iff.mpr
          intro i
          exact measurable_pi_apply i.castSucc
        have h3 : Measurable (fun v : Fin (n + 1) → 𝒳 =>
            compG θ₀ n (fun i : Fin n => v i.castSucc)) := ih.comp h2
        exact hT_meas.comp (h1.prodMk h3)
  have hweak : ∀ θ : Vec d,
      WeakConvergesToMeasure μΩ
        (fun k ω => Nat.rec (motive := fun _ => Vec d) θ
          (fun j ih => T (Y j ω) ih) k)
        (Measure.map Z μΩ) := by
    intro θ f
    let U : ℕ → Ω → Vec d := fun k ω =>
      Nat.rec (motive := fun _ => Vec d) θ (fun j ih => T (Y j ω) ih) k
    let B : ℕ → Ω → Vec d := fun k ω =>
      Nat.rec (motive := fun _ => Vec d) θ (fun j ih => T (Y (k - 1 - j) ω) ih) k
    change Tendsto (fun k => ∫ ω, f (U k ω) ∂μΩ) atTop
      (𝓝 (∫ y, f y ∂Measure.map Z μΩ))
    have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hrec_aemeas : ∀ (a : ℕ → Ω → 𝒳), (∀ j, AEMeasurable (a j) μΩ) →
        ∀ (k : ℕ) (θ₀ : Vec d),
          AEMeasurable
            (fun ω => Nat.rec (motive := fun _ => Vec d) θ₀
              (fun j ih => T (a j ω) ih) k) μΩ := by
      intro a ha k
      induction k with
      | zero =>
          intro θ₀
          exact aemeasurable_const
      | succ k ih =>
          intro θ₀
          exact hT_meas.comp_aemeasurable ((ha k).prodMk (ih θ₀))
    have hB_aemeas : ∀ k, AEMeasurable (B k) μΩ := by
      intro k
      exact hrec_aemeas (fun j => Y (k - 1 - j)) (fun j => hY_meas _) k θ
    have hB_tendsto_measure : TendstoInMeasure μΩ B atTop Z :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm hne0
        (fun k => (hB_aemeas k).aestronglyMeasurable)
        hZ_mem.aestronglyMeasurable
        (hZ_tendsto θ)
    have hB_dist : TendstoInDistribution B atTop Z μΩ :=
      MeasureTheory.TendstoInMeasure.tendstoInDistribution hB_tendsto_measure hB_aemeas
    have hZae : AEMeasurable Z μΩ := hZ_mem.aestronglyMeasurable.aemeasurable
    have hBlim_map :
        Tendsto (fun k => ∫ y, f y ∂Measure.map (B k) μΩ) atTop
          (𝓝 (∫ y, f y ∂Measure.map Z μΩ)) :=
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        hB_dist.tendsto) f
    have hBlim : Tendsto (fun k => ∫ ω, f (B k ω) ∂μΩ) atTop
        (𝓝 (∫ ω, f (Z ω) ∂μΩ)) := by
      have hfun : (fun k => ∫ ω, f (B k ω) ∂μΩ)
          = (fun k => ∫ y, f y ∂Measure.map (B k) μΩ) := by
        funext k
        exact (MeasureTheory.integral_map (hB_aemeas k)
          f.continuous.aestronglyMeasurable).symm
      have hlimZ : ∫ ω, f (Z ω) ∂μΩ = ∫ y, f y ∂Measure.map Z μΩ :=
        (MeasureTheory.integral_map hZae f.continuous.aestronglyMeasurable).symm
      rw [hfun, hlimZ]
      exact hBlim_map
    have hZint : ∫ y, f y ∂Measure.map Z μΩ = ∫ ω, f (Z ω) ∂μΩ :=
      MeasureTheory.integral_map hZae f.continuous.aestronglyMeasurable
    let comp : (n : ℕ) → (Fin n → 𝒳) → Vec d :=
      fun n => Nat.rec (motive := fun n => (Fin n → 𝒳) → Vec d)
        (fun _ => θ)
        (fun m ih v => T (v (Fin.last m)) (ih (fun i => v i.castSucc))) n
    have hforward_comp : ∀ (a : ℕ → 𝒳) (n : ℕ),
        Nat.rec (motive := fun _ => Vec d) θ (fun j ih => T (a j) ih) n
          = comp n (fun i : Fin n => a i) := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ih =>
          simpa [comp] using congrArg (fun z : Vec d => T (a n) z) ih
    have hcomp_meas : ∀ n, Measurable (comp n) := by
      intro n
      induction n with
      | zero =>
          exact measurable_const
      | succ n ih =>
          change Measurable (fun v : Fin (n + 1) → 𝒳 =>
            T (v (Fin.last n)) (comp n (fun i : Fin n => v i.castSucc)))
          have h1 : Measurable (fun v : Fin (n + 1) → 𝒳 => v (Fin.last n)) :=
            measurable_pi_apply (Fin.last n)
          have h2 : Measurable (fun v : Fin (n + 1) → 𝒳 =>
              fun i : Fin n => v i.castSucc) := by
            apply measurable_pi_iff.mpr
            intro i
            exact measurable_pi_apply i.castSucc
          have h3 : Measurable (fun v : Fin (n + 1) → 𝒳 =>
              comp n (fun i : Fin n => v i.castSucc)) := ih.comp h2
          exact hT_meas.comp (h1.prodMk h3)
    have hU_comp : ∀ (n : ℕ) (ω : Ω),
        U n ω = comp n (fun i : Fin n => Y i ω) := by
      intro n ω
      exact hforward_comp (fun j => Y j ω) n
    have hB_comp : ∀ (n : ℕ) (ω : Ω),
        B n ω = comp n (fun i : Fin n => Y (n - 1 - (i : ℕ)) ω) := by
      intro n ω
      exact hforward_comp (fun j => Y (n - 1 - j) ω) n
    have hU_aemeas : ∀ k, AEMeasurable (U k) μΩ := by
      intro k
      exact hrec_aemeas (fun j => Y j) (fun j => hY_meas j) k θ
    have hUB : ∀ n, ∫ ω, f (U n ω) ∂μΩ = ∫ ω, f (B n ω) ∂μΩ := by
      intro n
      let VF : Ω → (Fin n → 𝒳) := fun ω i => Y i ω
      let VR : Ω → (Fin n → 𝒳) := fun ω i => Y (n - 1 - (i : ℕ)) ω
      have hVF_ae : AEMeasurable VF μΩ :=
        aemeasurable_pi_iff.mpr fun i : Fin n => hY_meas (i : ℕ)
      have hVR_ae : AEMeasurable VR μΩ :=
        aemeasurable_pi_iff.mpr fun i : Fin n => hY_meas (n - 1 - (i : ℕ))
      have hfin : iIndepFun (fun i : Fin n => Y (i : ℕ)) μΩ :=
        hY_indep.precomp (fun i j hij => Fin.ext hij)
      have hrev_inj : Function.Injective (fun i : Fin n => n - 1 - (i : ℕ)) := by
        intro i j hij
        dsimp only at hij
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        have hi' : (i : ℕ) ≤ n - 1 := by omega
        have hj' : (j : ℕ) ≤ n - 1 := by omega
        omega
      have hrev_indep :
          iIndepFun (fun i : Fin n => Y (n - 1 - (i : ℕ))) μΩ :=
        hY_indep.precomp hrev_inj
      have hVF_map : Measure.map VF μΩ = Measure.pi (fun _ : Fin n => ν) := by
        have hiff := (iIndepFun_iff_map_fun_eq_pi_map
          (f := fun i : Fin n => Y (i : ℕ))
          (fun i => hY_meas (i : ℕ))).mp hfin
        simpa [VF, hY_law] using hiff
      have hVR_map : Measure.map VR μΩ = Measure.pi (fun _ : Fin n => ν) := by
        have hiff := (iIndepFun_iff_map_fun_eq_pi_map
          (f := fun i : Fin n => Y (n - 1 - (i : ℕ)))
          (fun i => hY_meas (n - 1 - (i : ℕ)))).mp hrev_indep
        simpa [VR, hY_law] using hiff
      have hVFVR : Measure.map VF μΩ = Measure.map VR μΩ :=
        hVF_map.trans hVR_map.symm
      have hVFcomp_map :
          Measure.map (fun ω => comp n (VF ω)) μΩ
            = Measure.map (comp n) (Measure.map VF μΩ) := by
        exact (AEMeasurable.map_map_of_aemeasurable
          (g := comp n) (f := VF) (μ := μΩ)
          (hcomp_meas n).aemeasurable hVF_ae).symm
      have hVRcomp_map :
          Measure.map (fun ω => comp n (VR ω)) μΩ
            = Measure.map (comp n) (Measure.map VR μΩ) := by
        exact (AEMeasurable.map_map_of_aemeasurable
          (g := comp n) (f := VR) (μ := μΩ)
          (hcomp_meas n).aemeasurable hVR_ae).symm
      have hcompLaw :
          Measure.map (fun ω => comp n (VF ω)) μΩ
            = Measure.map (fun ω => comp n (VR ω)) μΩ := by
        rw [hVFcomp_map, hVRcomp_map, hVFVR]
      have hUfun : U n = fun ω => comp n (VF ω) := by
        funext ω
        exact hU_comp n ω
      have hBfun : B n = fun ω => comp n (VR ω) := by
        funext ω
        exact hB_comp n ω
      calc
        ∫ ω, f (U n ω) ∂μΩ
            = ∫ y, f y ∂Measure.map (U n) μΩ :=
              (MeasureTheory.integral_map (hU_aemeas n)
                f.continuous.aestronglyMeasurable).symm
        _ = ∫ y, f y ∂Measure.map (fun ω => comp n (VF ω)) μΩ := by rw [hUfun]
        _ = ∫ y, f y ∂Measure.map (fun ω => comp n (VR ω)) μΩ := by rw [hcompLaw]
        _ = ∫ y, f y ∂Measure.map (B n) μΩ := by rw [← hBfun]
        _ = ∫ ω, f (B n ω) ∂μΩ :=
              MeasureTheory.integral_map (hB_aemeas n)
                f.continuous.aestronglyMeasurable
    rw [hZint]
    simpa only [hUB] using hBlim
  refine ⟨Measure.map Z μΩ, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    have hZae : AEMeasurable Z μΩ := hZ_mem.aestronglyMeasurable.aemeasurable
    rw [Measure.map_apply_of_aemeasurable hZae MeasurableSet.univ]
    simp
  · apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let θ₀ : Vec d := 0
    let U : ℕ → Ω → Vec d := fun k ω =>
      Nat.rec (motive := fun _ => Vec d) θ₀ (fun j ih => T (Y j ω) ih) k
    have hU_comp : ∀ (m : ℕ) (ω : Ω),
        U m ω = compG θ₀ m (fun i : Fin m => Y i ω) := by
      intro m ω
      exact hforward_compG θ₀ (fun j => Y j ω) m
    have hU_fun : ∀ m : ℕ, U m = fun ω => compG θ₀ m (fun i : Fin m => Y i ω) := by
      intro m
      funext ω
      exact hU_comp m ω
    have hvec_ae : ∀ m : ℕ,
        AEMeasurable (fun ω (i : Fin m) => Y i ω) μΩ := by
      intro m
      exact aemeasurable_pi_iff.mpr fun i : Fin m => hY_meas (i : ℕ)
    have hvec_law : ∀ m : ℕ,
        Measure.map (fun ω (i : Fin m) => Y i ω) μΩ
          = Measure.pi (fun _ : Fin m => ν) := by
      intro m
      have hfin : iIndepFun (fun i : Fin m => Y (i : ℕ)) μΩ :=
        hY_indep.precomp (fun i j hij => Fin.ext hij)
      have hiff := (iIndepFun_iff_map_fun_eq_pi_map
        (f := fun i : Fin m => Y (i : ℕ))
        (fun i => hY_meas (i : ℕ))).mp hfin
      simpa [hY_law] using hiff
    have hU_law : ∀ m : ℕ,
        Measure.map (U m) μΩ
          = Measure.map (compG θ₀ m) (Measure.pi (fun _ : Fin m => ν)) := by
      intro m
      rw [hU_fun m]
      have hmap := AEMeasurable.map_map_of_aemeasurable
        (g := compG θ₀ m)
        (f := fun ω (i : Fin m) => Y i ω)
        (μ := μΩ)
        (hcompG_meas θ₀ m).aemeasurable (hvec_ae m)
      have hmap' : Measure.map (fun ω => compG θ₀ m (fun i : Fin m => Y i ω)) μΩ
          = Measure.map (compG θ₀ m) (Measure.map (fun ω (i : Fin m) => Y i ω) μΩ) := by
        simpa only [Function.comp_apply] using hmap.symm
      rw [hmap', hvec_law m]
    have hU_ae : ∀ m : ℕ, AEMeasurable (U m) μΩ := by
      intro m
      rw [hU_fun m]
      exact (hcompG_meas θ₀ m).comp_aemeasurable (hvec_ae m)
    have hiterLag : ∀ n : ℕ,
        ∫ ω, f (U (n + 1) ω) ∂μΩ
          = ∫ θ, (∫ x, f (T x θ) ∂ν) ∂Measure.map (U n) μΩ := by
      intro n
      let piN : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => ν)
      let piN1 : Measure (Fin (n + 1) → 𝒳) := Measure.pi (fun _ : Fin (n + 1) => ν)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) (Fin.last n)
      have he_mp : MeasurePreserving e piN1 (ν.prod piN) := by
        simpa [e, piN, piN1] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
      have he_val : ∀ v : Fin (n + 1) → 𝒳,
          e v = (v (Fin.last n), fun i : Fin n => v i.castSucc) := by
        intro v
        ext
        · simp [e]
        · simp [e, Fin.init]
      have hcomp_succ : ∀ v : Fin (n + 1) → 𝒳,
          compG θ₀ (n + 1) v
            = T (v (Fin.last n)) (compG θ₀ n (fun i : Fin n => v i.castSucc)) := by
        intro v
        simp [compG]
      let h' : 𝒳 × (Fin n → 𝒳) → ℝ :=
        fun p => f (T p.1 (compG θ₀ n p.2))
      have harg_meas : Measurable (fun p : 𝒳 × (Fin n → 𝒳) =>
          (p.1, compG θ₀ n p.2)) :=
        measurable_fst.prodMk ((hcompG_meas θ₀ n).comp measurable_snd)
      have h'meas : Measurable h' :=
        f.continuous.measurable.comp (hT_meas.comp harg_meas)
      have h'int : Integrable h' (ν.prod piN) :=
        MeasureTheory.Integrable.of_bound h'meas.aestronglyMeasurable ‖f‖
          (Filter.Eventually.of_forall fun p =>
            BoundedContinuousFunction.norm_coe_le_norm f (T p.1 (compG θ₀ n p.2)))
      have hchange :
          ∫ v, f (compG θ₀ (n + 1) v) ∂piN1
            = ∫ p : 𝒳 × (Fin n → 𝒳), h' p ∂(ν.prod piN) := by
        have h := he_mp.integral_comp e.measurableEmbedding h'
        have hfun_eq :
            (fun v : Fin (n + 1) → 𝒳 => f (compG θ₀ (n + 1) v))
              = fun v => h' (e v) := by
          funext v
          rw [he_val v, hcomp_succ v]
        rw [hfun_eq]
        exact h
      have hright :
          ∫ w, (∫ x, f (T x (compG θ₀ n w)) ∂ν) ∂piN
            = ∫ θ, (∫ x, f (T x θ) ∂ν) ∂Measure.map (U n) μΩ := by
        rw [hU_law n]
        exact (MeasureTheory.integral_map (hcompG_meas θ₀ n).aemeasurable
          (hPhi_cont f).aestronglyMeasurable).symm
      calc
        ∫ ω, f (U (n + 1) ω) ∂μΩ
            = ∫ y, f y ∂Measure.map (U (n + 1)) μΩ :=
              (MeasureTheory.integral_map (hU_ae (n + 1))
                f.continuous.aestronglyMeasurable).symm
        _ = ∫ v, f (compG θ₀ (n + 1) v) ∂piN1 := by
              rw [hU_law (n + 1)]
              exact MeasureTheory.integral_map (hcompG_meas θ₀ (n + 1)).aemeasurable
                f.continuous.aestronglyMeasurable
        _ = ∫ p : 𝒳 × (Fin n → 𝒳), h' p ∂(ν.prod piN) := hchange
        _ = ∫ w, (∫ x, h' (x, w) ∂ν) ∂piN :=
              MeasureTheory.integral_prod_symm h' h'int
        _ = ∫ θ, (∫ x, f (T x θ) ∂ν) ∂Measure.map (U n) μΩ := hright
    let Φ : BoundedContinuousFunction (Vec d) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun θ : Vec d => ∫ x, f (T x θ) ∂ν) (hPhi_cont f) ‖f‖ (hPhi_bound f)
    have hflim : Tendsto (fun n => ∫ ω, f (U n ω) ∂μΩ) atTop
        (𝓝 (∫ y, f y ∂Measure.map Z μΩ)) := hweak θ₀ f
    have hΦlim : Tendsto (fun n => ∫ ω, Φ (U n ω) ∂μΩ) atTop
        (𝓝 (∫ θ, Φ θ ∂Measure.map Z μΩ)) := hweak θ₀ Φ
    have hshift : Tendsto (fun n => ∫ ω, f (U (n + 1) ω) ∂μΩ) atTop
        (𝓝 (∫ y, f y ∂Measure.map Z μΩ)) :=
      hflim.comp (tendsto_add_atTop_nat 1)
    have hseq : (fun n => ∫ ω, f (U (n + 1) ω) ∂μΩ)
        = fun n => ∫ ω, Φ (U n ω) ∂μΩ := by
      funext n
      rw [hiterLag n]
      exact MeasureTheory.integral_map (hU_ae n) Φ.continuous.aestronglyMeasurable
    have hshiftΦ : Tendsto (fun n => ∫ ω, f (U (n + 1) ω) ∂μΩ) atTop
        (𝓝 (∫ θ, Φ θ ∂Measure.map Z μΩ)) := by
      rw [hseq]
      exact hΦlim
    have hΦeq :
        ∫ θ, (∫ x, f (T x θ) ∂ν) ∂Measure.map Z μΩ
          = ∫ y, f y ∂Measure.map Z μΩ :=
      (tendsto_nhds_unique hshift hshiftΦ).symm
    rw [hstep_integral (Measure.map Z μΩ) inferInstance f]
    exact hΦeq
  · intro π' hπ'prob hπ'stat
    haveI : IsProbabilityMeasure π' := hπ'prob
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let Kop : BoundedContinuousFunction (Vec d) ℝ → BoundedContinuousFunction (Vec d) ℝ :=
      fun g => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun θ : Vec d => ∫ x, g (T x θ) ∂ν) (hPhi_cont g) ‖g‖ (hPhi_bound g)
    have hKcomp : ∀ (n : ℕ) (g : BoundedContinuousFunction (Vec d) ℝ) (θ : Vec d),
        (Kop^[n] g) θ
          = ∫ v : Fin n → 𝒳, g (compG θ n v)
              ∂Measure.pi (fun _ : Fin n => ν) := by
      intro n
      induction n with
      | zero =>
          intro g θ
          change g θ = ∫ v : Fin 0 → 𝒳, g (compG θ 0 v) ∂Measure.pi (fun _ : Fin 0 => ν)
          simp [compG]
      | succ n ih =>
          intro g θ
          let piN : Measure (Fin n → 𝒳) := Measure.pi (fun _ : Fin n => ν)
          let piN1 : Measure (Fin (n + 1) → 𝒳) :=
            Measure.pi (fun _ : Fin (n + 1) => ν)
          let e := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) => 𝒳) (Fin.last n)
          have he_mp : MeasurePreserving e piN1 (ν.prod piN) := by
            simpa [e, piN, piN1] using
              measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
          have he_val : ∀ v : Fin (n + 1) → 𝒳,
              e v = (v (Fin.last n), fun i : Fin n => v i.castSucc) := by
            intro v
            ext
            · simp [e]
            · simp [e, Fin.init]
          have hcomp_succ : ∀ v : Fin (n + 1) → 𝒳,
              compG θ (n + 1) v
                = T (v (Fin.last n)) (compG θ n (fun i : Fin n => v i.castSucc)) := by
            intro v
            simp [compG]
          let h' : 𝒳 × (Fin n → 𝒳) → ℝ :=
            fun p => g (T p.1 (compG θ n p.2))
          have harg_meas : Measurable (fun p : 𝒳 × (Fin n → 𝒳) =>
              (p.1, compG θ n p.2)) :=
            measurable_fst.prodMk ((hcompG_meas θ n).comp measurable_snd)
          have h'meas : Measurable h' :=
            g.continuous.measurable.comp (hT_meas.comp harg_meas)
          have h'int : Integrable h' (ν.prod piN) :=
            MeasureTheory.Integrable.of_bound h'meas.aestronglyMeasurable ‖g‖
              (Filter.Eventually.of_forall fun p =>
                BoundedContinuousFunction.norm_coe_le_norm g
                  (T p.1 (compG θ n p.2)))
          have hsplit :
              ∫ v : Fin (n + 1) → 𝒳, g (compG θ (n + 1) v) ∂piN1
                = ∫ w : Fin n → 𝒳, (Kop g) (compG θ n w) ∂piN := by
            have hch :
                ∫ v, g (compG θ (n + 1) v) ∂piN1
                  = ∫ p : 𝒳 × (Fin n → 𝒳), h' p ∂(ν.prod piN) := by
              have h := he_mp.integral_comp e.measurableEmbedding h'
              have hfun_eq :
                  (fun v : Fin (n + 1) → 𝒳 => g (compG θ (n + 1) v))
                    = fun v => h' (e v) := by
                funext v
                rw [he_val v, hcomp_succ v]
              rw [hfun_eq]
              exact h
            rw [hch]
            rw [MeasureTheory.integral_prod_symm h' h'int]
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun w => by
              simp [Kop, h']
          rw [Function.iterate_succ_apply, ih (Kop g) θ]
          exact hsplit.symm
    have hvec_ae : ∀ m : ℕ,
        AEMeasurable (fun ω (i : Fin m) => Y i ω) μΩ := by
      intro m
      exact aemeasurable_pi_iff.mpr fun i : Fin m => hY_meas (i : ℕ)
    have hvec_law : ∀ m : ℕ,
        Measure.map (fun ω (i : Fin m) => Y i ω) μΩ
          = Measure.pi (fun _ : Fin m => ν) := by
      intro m
      have hfin : iIndepFun (fun i : Fin m => Y (i : ℕ)) μΩ :=
        hY_indep.precomp (fun i j hij => Fin.ext hij)
      have hiff := (iIndepFun_iff_map_fun_eq_pi_map
        (f := fun i : Fin m => Y (i : ℕ))
        (fun i => hY_meas (i : ℕ))).mp hfin
      simpa [hY_law] using hiff
    have hK_forward : ∀ (n : ℕ) (g : BoundedContinuousFunction (Vec d) ℝ) (θ : Vec d),
        (Kop^[n] g) θ
          = ∫ ω, g (Nat.rec (motive := fun _ => Vec d) θ
              (fun j ih => T (Y j ω) ih) n) ∂μΩ := by
      intro n g θ
      rw [hKcomp n g θ]
      rw [← hvec_law n]
      have hfun_meas : Measurable (fun v : Fin n → 𝒳 => g (compG θ n v)) :=
        g.continuous.measurable.comp (hcompG_meas θ n)
      rw [MeasureTheory.integral_map (hvec_ae n)
        hfun_meas.aestronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        dsimp
        rw [← hforward_compG θ (fun j => Y j ω) n]
    have hstat_step : ∀ g : BoundedContinuousFunction (Vec d) ℝ,
        ∫ y, g y ∂π' = ∫ θ, (Kop g) θ ∂π' := by
      intro g
      conv_lhs => rw [← hπ'stat]
      rw [hstep_integral π' inferInstance g]
      simp [Kop]
    have hiter_stat : ∀ n : ℕ,
        ∫ y, f y ∂π' = ∫ y, (Kop^[n] f) y ∂π' := by
      intro n
      induction n with
      | zero =>
          simp
      | succ n ih =>
          rw [ih, Function.iterate_succ_apply']
          exact hstat_step (Kop^[n] f)
    have hpt : ∀ θ : Vec d,
        Tendsto (fun n => (Kop^[n] f) θ) atTop
          (𝓝 (∫ y, f y ∂Measure.map Z μΩ)) := by
      intro θ
      have h := hweak θ f
      simpa only [hK_forward] using h
    have hIter_bound : ∀ (n : ℕ) (θ : Vec d),
        ‖(Kop^[n] f) θ‖ ≤ ‖f‖ := by
      intro n θ
      rw [hK_forward n f θ]
      have h := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := μΩ)
        (f := fun ω => f (Nat.rec (motive := fun _ => Vec d) θ
          (fun j ih => T (Y j ω) ih) n)) (C := ‖f‖)
        (Filter.Eventually.of_forall fun ω =>
          BoundedContinuousFunction.norm_coe_le_norm f _)
      simpa using h
    let c : ℝ := ∫ y, f y ∂Measure.map Z μΩ
    have hDCT :
        Tendsto (fun n => ∫ θ, (Kop^[n] f) θ ∂π') atTop
          (𝓝 (∫ θ, c ∂π')) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := π')
        (F := fun n θ => (Kop^[n] f) θ)
        (f := fun _ : Vec d => c)
        (fun _ : Vec d => ‖f‖)
        (fun n => (Kop^[n] f).continuous.aestronglyMeasurable)
        (integrable_const ‖f‖)
        (fun n => Filter.Eventually.of_forall fun θ => hIter_bound n θ)
        (Filter.Eventually.of_forall fun θ => hpt θ)
    have hlimDCT :
        Tendsto (fun n => ∫ θ, (Kop^[n] f) θ ∂π') atTop (𝓝 c) := by
      simpa [c] using hDCT
    have hconstlim :
        Tendsto (fun n => ∫ y, (Kop^[n] f) y ∂π') atTop
          (𝓝 (∫ y, f y ∂π')) := by
      have hseq : (fun n => ∫ y, (Kop^[n] f) y ∂π')
          = fun _ : ℕ => ∫ y, f y ∂π' := by
        funext n
        exact (hiter_stat n).symm
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconstlim hlimDCT
  · unfold pMoment
    have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hnetop : ENNReal.ofReal p ≠ ⊤ := by simp
    have hZae : AEMeasurable Z μΩ := hZ_mem.aestronglyMeasurable.aemeasurable
    obtain ⟨Z', hZ'meas, hZ'ae⟩ := hZae
    rw [Measure.map_congr hZ'ae]
    rw [MeasureTheory.lintegral_map
      (f := fun y : Vec d => ENNReal.ofReal (‖y‖ ^ p)) (g := Z')
      (by measurability) hZ'meas]
    have hInt : ∫⁻ ω, ‖Z' ω‖ₑ ^ p ∂μΩ < ⊤ := by
      have h1 : eLpNorm Z (ENNReal.ofReal p) μΩ < ⊤ := hZ_mem.eLpNorm_lt_top
      have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hne0 hnetop).mp h1
      have h2' : ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μΩ < ⊤ := by
        simpa [ENNReal.toReal_ofReal hp0.le] using h2
      have hEq : (fun ω => ‖Z ω‖ₑ ^ p) =ᵐ[μΩ] (fun ω => ‖Z' ω‖ₑ ^ p) :=
        hZ'ae.mono fun ω h => congrArg (fun x : Vec d => ‖x‖ₑ ^ p) h
      rwa [MeasureTheory.lintegral_congr_ae hEq] at h2'
    convert hInt using 2
    ext ω
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (Z' ω)) hp0.le,
      ofReal_norm_eq_enorm]
  · exact hweak
  /- @proof-region region.target-node.session.3972a6904e41daac end -/

end Statlib.Imported

