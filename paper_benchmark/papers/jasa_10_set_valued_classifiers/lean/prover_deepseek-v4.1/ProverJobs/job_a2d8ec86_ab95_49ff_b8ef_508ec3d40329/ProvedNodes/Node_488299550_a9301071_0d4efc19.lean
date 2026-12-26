import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.ProvedNodes.Node_3110934389_3ff144bf_64096b9c
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Statlib.Imported
open MeasureTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

set_option autoImplicit false in
theorem classwise_empirical_cdf_control_a9301071 : ∀ {X : Type*} [MeasurableSpace X] {K : ℕ} (hK : 0 < K)
    (π : Fin K → ℝ) (hπ_pos : ∀ y : Fin K, 0 < π y)
    (hπ_sum : ∑ y : Fin K, π y = 1)
    (P_y : Fin K → Measure X) (hP_y : ∀ y : Fin K, IsProbabilityMeasure (P_y y))
    (p : Fin K → X → ℝ) (hp_meas : ∀ y : Fin K, Measurable (p y)),
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ (n : ℕ), N0 ≤ n →
      (labelSample n π P_y).real
        {ω : Fin n → X × Fin K |
          ∃ y : Fin K,
            let N_y : ℕ := ∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0;
            N_y = 0 ∨
              (0 < N_y ∧
                sSup {d : ℝ |
                  ∃ t : ℝ,
                    |(1 / (N_y : ℝ)) *
                        (∑ i : Fin n,
                          (if (ω i).2 = y then (1 : ℝ) else 0) *
                          (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
                      labelCDFY P_y p y t| = d} >
                  (2 / Real.sqrt (sInf (Set.range π))) *
                    Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))} ≤
      1 / (n : ℝ) := by
  /- @proof-region region.target-node.session.7dfde9c0a2909b84 begin -/
  intro X _ K hK π hπ_pos hπ_sum P_y hP_y p hp_meas
  haveI : ∀ y : Fin K, IsProbabilityMeasure (P_y y) := hP_y
  have hsumπ : (∑ y : Fin K, ENNReal.ofReal (π y)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => le_of_lt (hπ_pos y)), hπ_sum]
    simp
  have hQprob : IsProbabilityMeasure (labelJoint π P_y) := by
    constructor
    simp [labelJoint, hsumπ]
  haveI : IsProbabilityMeasure (labelJoint π P_y) := hQprob
  have hSprob : ∀ n : ℕ, IsProbabilityMeasure (labelSample n π P_y) := by
    intro n
    constructor
    simp [labelSample, Measure.pi_pi]
  let lam : ℝ := sInf (Set.range π)
  have hrange_nonempty : (Set.range π).Nonempty := ⟨π ⟨0, hK⟩, ⟨⟨0, hK⟩, rfl⟩⟩
  have hrange_closed : IsClosed (Set.range π) := (Set.finite_range π).isClosed
  have hlam_mem : lam ∈ Set.range π :=
    Set.Nonempty.csInf_mem hrange_nonempty (Set.finite_range π)
  rcases hlam_mem with ⟨y0, hy0⟩
  have hlam_pos : 0 < lam := by
    rw [show lam = π y0 from hy0.symm]
    exact hπ_pos y0
  have hlam_le : ∀ y : Fin K, lam ≤ π y := by
    intro y
    exact csInf_le (Set.finite_range π).bddBelow ⟨y, rfl⟩
  let eta : ℕ → ℝ := fun n => (2 / Real.sqrt lam) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have heta_pos : ∀ n : ℕ, 2 ≤ n → 0 < eta n := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn))
    have hsqrtlam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have h1 : 0 < 2 / Real.sqrt lam := div_pos (by norm_num) hsqrtlam
    have h2 : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hlogpos hnpos)
    exact mul_pos h1 h2
  have hLow : ∀ (n : ℕ) (hn : 0 < n) (y : Fin K),
      (labelSample n π P_y).real
        {ω : Fin n → X × Fin K |
          ∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0) <
            (n : ℝ) * π y / 2} ≤
        Real.exp (-(n : ℝ) * (π y) ^ 2 / 2) := by
    intro n hn y
    let μ := labelSample n π P_y
    haveI : IsProbabilityMeasure μ := hSprob n
    let g : X × Fin K → ℝ := fun q => if q.2 = y then (1 : ℝ) else 0
    have hg_meas : Measurable g := by
      have hset : MeasurableSet {q : X × Fin K | q.2 = y} := by
        change MeasurableSet ((Prod.snd : X × Fin K → Fin K) ⁻¹' {y})
        exact (measurable_snd : Measurable (Prod.snd : X × Fin K → Fin K))
          (measurableSet_singleton y)
      exact Measurable.ite hset
        (measurable_const : Measurable fun _ : X × Fin K => (1 : ℝ))
        (measurable_const : Measurable fun _ : X × Fin K => (0 : ℝ))
    have h_eval_map : ∀ i : Fin n,
        Measure.map (fun ω : Fin n → X × Fin K => ω i) μ = labelJoint π P_y := by
      intro i
      simp [μ, labelSample, Measure.pi_map_eval]
    let Y : Fin n → (Fin n → X × Fin K) → ℝ := fun i ω => g (ω i)
    have hY_indep : ProbabilityTheory.iIndepFun Y μ := by
      have h := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n => labelJoint π P_y)
        (Ω := fun _ : Fin n => X × Fin K)
        (X := fun _ : Fin n => g) (fun _ => hg_meas.aemeasurable)
      simpa [Y, μ, labelSample] using h
    have hY_ident : ∀ i : Fin n, ProbabilityTheory.IdentDistrib (Y i) (Y ⟨0, hn⟩) μ μ := by
      intro i
      have hY_map : ∀ j : Fin n,
          Measure.map (Y j) μ = Measure.map g (labelJoint π P_y) := by
        intro j
        calc
          Measure.map (Y j) μ =
              Measure.map (g ∘ fun ω : Fin n → X × Fin K => ω j) μ := rfl
          _ = Measure.map g (Measure.map (fun ω : Fin n → X × Fin K => ω j) μ) := by
            rw [Measure.map_map hg_meas (measurable_pi_apply j)]
          _ = Measure.map g (labelJoint π P_y) := by rw [h_eval_map j]
      let i0 : Fin n := ⟨0, hn⟩
      refine ⟨(hg_meas.comp (measurable_pi_apply i)).aemeasurable,
        (hg_meas.comp (measurable_pi_apply i0)).aemeasurable, ?_⟩
      change Measure.map (Y i) μ = Measure.map (Y i0) μ
      rw [hY_map i, hY_map i0]
    have hY_meas : ∀ i : Fin n, Measurable (Y i) := by
      intro i
      exact hg_meas.comp (measurable_pi_apply i)
    have hY_bern : ∀ i : Fin n, ∀ᵐ ω ∂μ, Y i ω = 0 ∨ Y i ω = 1 := by
      intro i
      filter_upwards with ω
      by_cases h : (ω i).2 = y <;> simp [Y, g, h]
    have hpi_le_one : π y ≤ 1 := by
      have hnonneg : ∀ z : Fin K, 0 ≤ π z := fun z => le_of_lt (hπ_pos z)
      have hle := Finset.single_le_sum (fun z _ => hnonneg z) (Finset.mem_univ y)
      simpa [hπ_sum] using hle
    have hY_mean : ∀ i : Fin n, ∫ ω, Y i ω ∂μ = π y := by
      intro i
      let s : Set (Fin n → X × Fin K) := {ω | (ω i).2 = y}
      have hs : MeasurableSet s := by
        change MeasurableSet ((fun ω : Fin n → X × Fin K => (ω i).2) ⁻¹' {y})
        exact ((measurable_snd : Measurable (Prod.snd : X × Fin K → Fin K)).comp
          (measurable_pi_apply i)) (measurableSet_singleton y)
      have hYi : Y i = s.indicator (fun _ : Fin n → X × Fin K => (1 : ℝ)) := by
        funext ω
        by_cases h : (ω i).2 = y <;> simp [Y, g, s, Set.indicator, h]
      have hint : ∫ ω, Y i ω ∂μ = μ.real s := by
        rw [hYi, MeasureTheory.integral_indicator_const (μ := μ) (e := (1 : ℝ)) hs]
        simp
      have hpre : s = (fun ω : Fin n → X × Fin K => ω i) ⁻¹'
          {q : X × Fin K | q.2 = y} := rfl
      have ht : MeasurableSet {q : X × Fin K | q.2 = y} := by
        change MeasurableSet ((Prod.snd : X × Fin K → Fin K) ⁻¹' {y})
        exact (measurable_snd : Measurable (Prod.snd : X × Fin K → Fin K))
          (measurableSet_singleton y)
      have hμs : μ s = (labelJoint π P_y) {q : X × Fin K | q.2 = y} := by
        rw [hpre, ← Measure.map_apply (measurable_pi_apply i) ht, h_eval_map i]
      have hprod_eval : ∀ z : Fin K,
          ((P_y z).prod (Measure.dirac z)) {q : X × Fin K | q.2 = y} =
            if z = y then (1 : ENNReal) else 0 := by
        intro z
        have hsetprod : {q : X × Fin K | q.2 = y} = Set.univ ×ˢ ({y} : Set (Fin K)) := by
          ext q
          simp
        rw [hsetprod, Measure.prod_prod, measure_univ]
        by_cases h : z = y <;> simp [h]
      have hQ : (labelJoint π P_y) {q : X × Fin K | q.2 = y} = ENNReal.ofReal (π y) := by
        simp [labelJoint, hprod_eval]
      have hreal : μ.real s = π y := by
        rw [MeasureTheory.measureReal_def, hμs, hQ]
        exact ENNReal.toReal_ofReal (le_of_lt (hπ_pos y))
      rw [hint, hreal]
    have hH := statopia_math_node_3110934389_3ff144bf μ n hn (π y) (hπ_pos y) hpi_le_one
      Y hY_indep hY_ident hY_meas hY_bern hY_mean
    simpa [Y, g] using hH
  have hDKW : ∀ (m : ℕ) (hm : 1 ≤ m) (y : Fin K) (δ : ℝ) (hδ : 0 < δ),
      (Measure.pi (fun _ : Fin m => (P_y y).prod (Measure.dirac y))).real
        {ω : Fin m → X × Fin K |
          δ < sSup {d : ℝ | ∃ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ j : Fin m, if p y (ω j).1 ≤ t then (1 : ℝ) else 0) -
              labelCDFY P_y p y t| = d}} ≤
        2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
    intro m hm y δ hδ
    let ν : Measure (X × Fin K) := (P_y y).prod (Measure.dirac y)
    haveI : IsProbabilityMeasure ν := by infer_instance
    let μD : Measure (Fin m → X × Fin K) := Measure.pi (fun _ : Fin m => ν)
    haveI : IsProbabilityMeasure μD := by
      constructor
      simp [μD, Measure.pi_pi]
    let g : X × Fin K → ℝ := fun q => p y q.1
    have hg_meas : Measurable g := (hp_meas y).comp measurable_fst
    let U : Fin m → (Fin m → X × Fin K) → ℝ := fun j ω => g (ω j)
    have hU_meas : ∀ j : Fin m, Measurable (U j) := by
      intro j
      exact hg_meas.comp (measurable_pi_apply j)
    have hU_indep : ProbabilityTheory.iIndepFun U μD := by
      have h := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin m => ν)
        (Ω := fun _ : Fin m => X × Fin K)
        (X := fun _ : Fin m => g) (fun _ => hg_meas.aemeasurable)
      simpa [U, μD] using h
    have h_eval_map : ∀ j : Fin m,
        Measure.map (fun ω : Fin m → X × Fin K => ω j) μD = ν := by
      intro j
      simp [μD, Measure.pi_map_eval]
    have hU_map : ∀ j : Fin m, Measure.map (U j) μD = Measure.map g ν := by
      intro j
      calc
        Measure.map (U j) μD =
            Measure.map (g ∘ fun ω : Fin m → X × Fin K => ω j) μD := rfl
        _ = Measure.map g (Measure.map (fun ω : Fin m → X × Fin K => ω j) μD) := by
          rw [Measure.map_map hg_meas (measurable_pi_apply j)]
        _ = Measure.map g ν := by rw [h_eval_map j]
    let j0 : Fin m := ⟨0, hm⟩
    have hU_ident : ∀ j : Fin m, ProbabilityTheory.IdentDistrib (U j) (U j0) μD μD := by
      intro j
      refine ⟨(hU_meas j).aemeasurable, (hU_meas j0).aemeasurable, ?_⟩
      change Measure.map (U j) μD = Measure.map (U j0) μD
      rw [hU_map j, hU_map j0]
    have hfst_map : Measure.map Prod.fst ν = P_y y := by
      simp [ν, Measure.map_fst_prod]
    have hg_map : Measure.map g ν = Measure.map (p y) (P_y y) := by
      calc
        Measure.map g ν = Measure.map (p y ∘ Prod.fst) ν := rfl
        _ = Measure.map (p y) (Measure.map Prod.fst ν) := by
          rw [Measure.map_map (hp_meas y) measurable_fst]
        _ = Measure.map (p y) (P_y y) := by rw [hfst_map]
    have hCDF : ∀ t : ℝ,
        (Measure.pi (fun _ : Fin m => (P_y y).prod (Measure.dirac y))).real
            {ω' : Fin m → X × Fin K | U j0 ω' ≤ t} = labelCDFY P_y p y t := by
      intro t
      let B : Set ℝ := {r : ℝ | r ≤ t}
      have hB : MeasurableSet B := measurableSet_Iic
      have hpre0 : {ω' : Fin m → X × Fin K | U j0 ω' ≤ t} = U j0 ⁻¹' B := rfl
      have hpre1 : {x : X | p y x ≤ t} = p y ⁻¹' B := rfl
      have hmeas_eq : μD {ω' | U j0 ω' ≤ t} = (P_y y) {x | p y x ≤ t} := by
        rw [hpre0, ← Measure.map_apply (hU_meas j0) hB, hU_map j0, hg_map,
          Measure.map_apply (hp_meas y) hB, hpre1]
      change μD.real {ω' | U j0 ω' ≤ t} = (P_y y).real {x | p y x ≤ t}
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hmeas_eq]
    have hH := ext_dvoretzky_kiefer_wolfowitz_inequality_6515c10a
      μD m hm U hU_meas hU_indep hU_ident δ hδ
    simpa [μD, ν, U, g, j0, hCDF] using hH
  let Pat : (n : ℕ) → Fin K → Finset (Fin n) → Set (Fin n → X × Fin K) :=
    fun n y S => {ω | ∀ i : Fin n, ((ω i).2 = y) ↔ i ∈ S}
  let ErrFinset : (n : ℕ) → Fin K → (S : Finset (Fin n)) → Set (Fin n → X × Fin K) :=
    fun n y S => {ω | eta n < sSup {d : ℝ | ∃ t : ℝ,
      |(1 / (S.card : ℝ)) *
          (∑ i ∈ S, if p y (ω i).1 ≤ t then (1 : ℝ) else 0) -
        labelCDFY P_y p y t| = d}}
  have hPatternBound : ∀ (n : ℕ), 2 ≤ n → ∀ (y : Fin K) (S : Finset (Fin n)),
      1 ≤ S.card →
      (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S) ≤
        (π y) ^ S.card * (1 - π y) ^ (n - S.card) *
          (2 * Real.exp (-2 * (S.card : ℝ) * eta n ^ 2)) := by
    intro n hn2 y S hSpos
    let m : ℕ := S.card
    have hm1 : 1 ≤ m := hSpos
    let ν : Measure (X × Fin K) := (P_y y).prod (Measure.dirac y)
    haveI : IsProbabilityMeasure ν := by infer_instance
    let νFin : Measure (Fin m → X × Fin K) := Measure.pi (fun _ : Fin m => ν)
    haveI : IsProbabilityMeasure νFin := by
      constructor
      simp [νFin]
    let νS : Measure (S → X × Fin K) := Measure.pi (fun _ : S => ν)
    haveI : IsProbabilityMeasure νS := by
      constructor
      simp [νS]
    let ES : Set (S → X × Fin K) := {x | eta n < sSup {d : ℝ | ∃ t : ℝ,
      |(1 / (m : ℝ)) *
          (∑ i : S, if p y (x i).1 ≤ t then (1 : ℝ) else 0) -
        labelCDFY P_y p y t| = d}}
    let e : Fin m ≃ S := (Finset.equivFin S).symm
    let T : (Fin m → X × Fin K) ≃ᵐ (S → X × Fin K) :=
      MeasurableEquiv.piCongrLeft (fun _ : S => X × Fin K) e
    have hTmap : Measure.map T νFin = νS := by
      exact Measure.pi_map_piCongrLeft e (fun _ : S => ν)
    let Efin : Set (Fin m → X × Fin K) := T ⁻¹' ES
    have hEfin_eq : Efin = {x : Fin m → X × Fin K | eta n < sSup {d : ℝ | ∃ t : ℝ,
        |(1 / (m : ℝ)) *
            (∑ j : Fin m, if p y (x j).1 ≤ t then (1 : ℝ) else 0) -
          labelCDFY P_y p y t| = d}} := by
      ext x
      simp only [Efin, ES, Set.mem_preimage, Set.mem_setOf_eq]
      have hTx : ∀ i : S, (T x) i = x (e.symm i) := by
        intro i
        simpa using MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : S => X × Fin K) e x (e.symm i)
      have hsum_all : ∀ t : ℝ,
          (∑ i : S, if p y ((T x) i).1 ≤ t then (1 : ℝ) else 0) =
          ∑ j : Fin m, if p y ((x j).1) ≤ t then (1 : ℝ) else 0 := by
        intro t
        simp_rw [hTx]
        exact Equiv.sum_comp e.symm (fun j : Fin m =>
          if p y ((x j).1) ≤ t then (1 : ℝ) else 0)
      have hsets : {d : ℝ | ∃ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ i : S, if p y ((T x) i).1 ≤ t then (1 : ℝ) else 0) -
              labelCDFY P_y p y t| = d} =
          {d : ℝ | ∃ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ j : Fin m, if p y ((x j).1) ≤ t then (1 : ℝ) else 0) -
              labelCDFY P_y p y t| = d} := by
        ext d
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [← hsum_all t]
          exact ht
        · rintro ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hsum_all t]
          exact ht
      rw [hsets]
    have hνFinE_real : νFin.real Efin ≤
        2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2) := by
      rw [hEfin_eq]
      exact hDKW m hm1 y (eta n) (heta_pos n hn2)
    have hνS_ES : νS ES ≤ ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) := by
      let M : Set (Fin m → X × Fin K) := toMeasurable νFin Efin
      have hMmeas : MeasurableSet M := measurableSet_toMeasurable νFin Efin
      have hEsubM : Efin ⊆ M := subset_toMeasurable νFin Efin
      have hνFinM : νFin M ≤ ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) := by
        rw [show νFin M = νFin Efin from measure_toMeasurable Efin]
        exact Statlib.StatFoundation.BasicAnalysis.measure_le_ofReal_of_measureReal_le
          νFin Efin hνFinE_real
      let M' : Set (S → X × Fin K) :=
        (T.symm : (S → X × Fin K) → (Fin m → X × Fin K)) ⁻¹' M
      have hM'meas : MeasurableSet M' := hMmeas.preimage T.symm.measurable
      have hESsubM' : ES ⊆ M' := by
        intro a ha
        change T.symm a ∈ M
        apply hEsubM
        change T (T.symm a) ∈ ES
        simpa using ha
      have hνSM' : νS M' = νFin M := by
        have hpre : T ⁻¹' M' = M := by
          ext x
          simp [M', T.symm_apply_apply]
        rw [← hTmap, Measure.map_apply T.measurable hM'meas, hpre]
      exact le_trans (measure_mono hESsubM') (le_trans (le_of_eq hνSM') hνFinM)
    let Q : Measure (X × Fin K) := labelJoint π P_y
    let c : ENNReal := ENNReal.ofReal (π y)
    let Qy : Measure (X × Fin K) := c • ν
    haveI : IsFiniteMeasure Qy := by
      constructor
      change (c • ν) Set.univ < ⊤
      simp [Measure.smul_apply, c]
    haveI : SigmaFinite Qy := by infer_instance
    let F : Set (X × Fin K) := {q | q.2 = y}
    have hFmeas : MeasurableSet F := by
      change MeasurableSet ((Prod.snd : X × Fin K → Fin K) ⁻¹' {y})
      exact (measurable_snd : Measurable (Prod.snd : X × Fin K → Fin K))
        (measurableSet_singleton y)
    let QS : Measure (S → X × Fin K) := Measure.pi (fun _ : S => Q)
    let QyS : Measure (S → X × Fin K) := Measure.pi (fun _ : S => Qy)
    have hQy_restrict_coord : Qy = Q.restrict F := by
      ext s hs
      rw [Measure.restrict_apply hs]
      have hmk : ∀ z : Fin K, Measurable (fun x : X => (x, z)) :=
        fun z => measurable_prodMk_right
      have hνz : ∀ z : Fin K,
          ((P_y z).prod (Measure.dirac z)) (s ∩ F) =
            if z = y then ((P_y z).prod (Measure.dirac z)) s else 0 := by
        intro z
        by_cases hzy : z = y
        · subst z
          simp only [if_true]
          rw [Measure.prod_dirac]
          rw [Measure.map_apply (hmk y) (hs.inter hFmeas), Measure.map_apply (hmk y) hs]
          congr 1
          ext x
          simp [F]
        · simp only [hzy, if_false]
          rw [Measure.prod_dirac, Measure.map_apply (hmk z) (hs.inter hFmeas)]
          have hempty : (fun x : X => (x, z)) ⁻¹' (s ∩ F) = ∅ := by
            ext x
            simp [F, hzy]
          rw [hempty]
          simp
      have hQinter : Q (s ∩ F) = c * ν s := by
        simp [Q, labelJoint]
        simp_rw [hνz]
        rw [Finset.sum_eq_single y]
        · simp [c, ν]
        · intro z _ hzy
          simp [hzy]
        · intro hy
          simp at hy
      have hQys : Qy s = c * ν s := by
        simp [Qy, Measure.smul_apply, smul_eq_mul]
      exact hQys.trans hQinter.symm
    let AllY : Set (S → X × Fin K) := Set.univ.pi (fun _ : S => F)
    have hAllYmeas : MeasurableSet AllY :=
      MeasurableSet.univ_pi (fun _ : S => hFmeas)
    have hQyS_restrict : QyS = QS.restrict AllY := by
      change Measure.pi (fun _ : S => Qy) = (Measure.pi (fun _ : S => Q)).restrict AllY
      refine Measure.pi_eq ?_
      intro s hs
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
      have hInter : Set.univ.pi s ∩ AllY = Set.univ.pi (fun i : S => s i ∩ F) := by
        ext x
        simp only [AllY, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_setOf_eq, F]
        constructor
        · intro h i
          exact ⟨h.1 i, h.2 i⟩
        · intro h
          exact ⟨fun i => (h i).1, fun i => (h i).2⟩
      rw [hInter, Measure.pi_pi]
      apply Finset.prod_congr rfl
      intro i _
      rw [hQy_restrict_coord, Measure.restrict_apply (hs i)]
    have hQyS_eq : QyS = c ^ m • νS := by
      change Measure.pi (fun _ : S => c • ν) = c ^ m • Measure.pi (fun _ : S => ν)
      refine Measure.pi_eq ?_
      intro s hs
      simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
      rw [Finset.prod_mul_distrib]
      have hprodconst : (∏ _i : S, c) = c ^ m := by
        rw [Finset.prod_const]
        congr 1
        simp [m, Fintype.card_coe]
      rw [hprodconst]
    have hQyS_ES : QyS ES ≤ c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) := by
      rw [hQyS_eq]
      have h := mul_le_mul_left' hνS_ES (c ^ m)
      simpa [Measure.smul_apply] using h
    let AS : Set (S → X × Fin K) := AllY ∩ ES
    have hQS_AS_le : QS AS ≤ QyS ES := by
      let N : Set (S → X × Fin K) := toMeasurable QyS ES
      have hNmeas : MeasurableSet N := measurableSet_toMeasurable QyS ES
      have hESsubN : ES ⊆ N := subset_toMeasurable QyS ES
      have hN0meas : MeasurableSet (N ∩ AllY) := hNmeas.inter hAllYmeas
      have hASsub : AS ⊆ N ∩ AllY := by
        intro x hx
        exact ⟨hESsubN hx.2, hx.1⟩
      have hQS_N0 : QS (N ∩ AllY) = QyS (N ∩ AllY) := by
        have hMinter : (N ∩ AllY) ∩ AllY = N ∩ AllY := by
          ext x
          simp
        calc
          QS (N ∩ AllY) = (QS.restrict AllY) (N ∩ AllY) := by
            rw [Measure.restrict_apply hN0meas, hMinter]
          _ = QyS (N ∩ AllY) := by rw [← hQyS_restrict]
      calc
        QS AS ≤ QS (N ∩ AllY) := measure_mono hASsub
        _ = QyS (N ∩ AllY) := hQS_N0
        _ ≤ QyS N := measure_mono Set.inter_subset_left
        _ = QyS ES := measure_toMeasurable ES
    have hpi_nonneg : 0 ≤ π y := le_of_lt (hπ_pos y)
    have hpi_le_one : π y ≤ 1 := by
      have hnonneg : ∀ z : Fin K, 0 ≤ π z := fun z => le_of_lt (hπ_pos z)
      have hle := Finset.single_le_sum (fun z _ => hnonneg z) (Finset.mem_univ y)
      simpa [hπ_sum] using hle
    have hQF : Q F = c := by
      have hrest : (Q.restrict F) Set.univ = Q F := by
        rw [Measure.restrict_apply MeasurableSet.univ]
        simp
      calc
        Q F = (Q.restrict F) Set.univ := by rw [hrest]
        _ = Qy Set.univ := by rw [hQy_restrict_coord]
        _ = c := by simp [Qy, Measure.smul_apply, c]
    have hQFc : Q Fᶜ = ENNReal.ofReal (1 - π y) := by
      rw [measure_compl hFmeas (measure_ne_top Q F), measure_univ, hQF]
      change (1 : ENNReal) - ENNReal.ofReal (π y) = ENNReal.ofReal (1 - π y)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpi_nonneg]
    let C : Type := {i : Fin n // ¬ i ∈ S}
    let QC : Measure (C → X × Fin K) := Measure.pi (fun _ : C => Q)
    let B : Set (C → X × Fin K) := Set.univ.pi (fun _ : C => Fᶜ)
    have hBmeas : MeasurableSet B := MeasurableSet.univ_pi (fun _ : C => hFmeas.compl)
    have hCcard : Fintype.card C = n - m := by
      change Fintype.card {i : Fin n // ¬ i ∈ S} = n - S.card
      rw [Fintype.card_subtype_compl]
      simp [m]
    have hQCB : QC B = (ENNReal.ofReal (1 - π y)) ^ (n - m) := by
      change (Measure.pi (fun _ : C => Q)) (Set.univ.pi (fun _ : C => Fᶜ)) = _
      rw [Measure.pi_pi]
      have hprod : (∏ _i : C, Q Fᶜ) = (Q Fᶜ) ^ Fintype.card C := by simp
      rw [hprod, hQFc, hCcard]
    let ιS := Subtype (fun i : Fin n => i ∈ S)
    let QSg : Measure (ιS → X × Fin K) :=
      @Measure.pi ιS (fun _ : ιS => X × Fin K) (Subtype.fintype (fun i : Fin n => i ∈ S))
        (fun _ => inferInstance) (fun _ : ιS => Q)
    have hQSg_eq : QSg = QS := by
      dsimp [QSg, QS]
      congr 1
      exact Subsingleton.elim _ _
    let Eeq : (Fin n → X × Fin K) ≃ᵐ
        ((ιS → X × Fin K) × (C → X × Fin K)) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X × Fin K) (fun i : Fin n => i ∈ S)
    have hPres : MeasurePreserving Eeq (labelSample n π P_y) (QSg.prod QC) := by
      simpa [labelSample, QSg, QC, Q, Eeq, C, ιS] using
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => Q) (fun i : Fin n => i ∈ S))
    let M : Set (S → X × Fin K) := toMeasurable QS AS
    have hMmeas : MeasurableSet M := measurableSet_toMeasurable QS AS
    have hPsub : Pat n y S ∩ ErrFinset n y S ⊆ Eeq ⁻¹' (M ×ˢ B) := by
      intro ω hω
      rcases hω with ⟨hPat, hErr⟩
      simp only [Pat, Set.mem_setOf_eq] at hPat
      simp only [ErrFinset, Set.mem_setOf_eq] at hErr
      have hproj : ∀ i : S, (Eeq ω).1 i = ω i.val := by
        intro i
        rfl
      have hprojC : ∀ j : C, (Eeq ω).2 j = ω j.val := by
        intro j
        rfl
      have hsum_coe : ∀ (f : Fin n → ℝ), (∑ i : S, f i) = ∑ i ∈ S, f i := by
        intro f
        have huniv : (Finset.univ : Finset S) = S.attach := by
          ext x
          simp
        rw [huniv]
        exact Finset.sum_attach S f
      have hsum_all : ∀ t : ℝ,
          (∑ i : S, if p y (((Eeq ω).1 i).1) ≤ t then (1 : ℝ) else 0) =
            ∑ i ∈ S, if p y ((ω i).1) ≤ t then (1 : ℝ) else 0 := by
        intro t
        have h := hsum_coe (fun i : Fin n => if p y ((ω i).1) ≤ t then (1 : ℝ) else 0)
        simpa [hproj] using h
      have hfirstES : (Eeq ω).1 ∈ ES := by
        simp only [ES]
        rw [Set.mem_setOf_eq]
        change eta n < sSup {d : ℝ | ∃ t : ℝ,
          |(1 / (m : ℝ)) *
              (∑ i : S, if p y (((Eeq ω).1 i).1) ≤ t then (1 : ℝ) else 0) -
            labelCDFY P_y p y t| = d}
        have hsets : {d : ℝ | ∃ t : ℝ,
              |(1 / (m : ℝ)) *
                  (∑ i ∈ S, if p y ((ω i).1) ≤ t then (1 : ℝ) else 0) -
                labelCDFY P_y p y t| = d} =
            {d : ℝ | ∃ t : ℝ,
              |(1 / (m : ℝ)) *
                  (∑ i : S, if p y (((Eeq ω).1 i).1) ≤ t then (1 : ℝ) else 0) -
                labelCDFY P_y p y t| = d} := by
          ext d
          constructor
          · rintro ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [hsum_all t]
            exact ht
          · rintro ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [← hsum_all t]
            exact ht
        rw [← hsets]
        simpa [m] using hErr
      have hfirstAll : (Eeq ω).1 ∈ AllY := by
        intro i _
        rw [hproj i]
        exact (hPat i.val).mpr i.2
      have hfirstM : (Eeq ω).1 ∈ M := by
        apply subset_toMeasurable QS AS
        exact ⟨hfirstAll, hfirstES⟩
      have hsecondB : (Eeq ω).2 ∈ B := by
        intro j _
        rw [hprojC j]
        intro hEq
        exact j.2 ((hPat j.val).mp hEq)
      exact ⟨hfirstM, hsecondB⟩
    have hMprodMeas : MeasurableSet (M ×ˢ B) := hMmeas.prod hBmeas
    have hQM_le : QSg M ≤ c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) := by
      rw [hQSg_eq, show QS M = QS AS from measure_toMeasurable AS]
      exact le_trans hQS_AS_le hQyS_ES
    have hENN : (labelSample n π P_y) (Pat n y S ∩ ErrFinset n y S) ≤
        c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) *
          (ENNReal.ofReal (1 - π y)) ^ (n - m) := by
      have h₁ : (labelSample n π P_y) (Pat n y S ∩ ErrFinset n y S) ≤ QSg M * QC B := by
        calc
          (labelSample n π P_y) (Pat n y S ∩ ErrFinset n y S)
              ≤ (labelSample n π P_y) (Eeq ⁻¹' (M ×ˢ B)) := measure_mono hPsub
          _ = (QSg.prod QC) (M ×ˢ B) := by
            rw [← hPres.map_eq, Measure.map_apply Eeq.measurable hMprodMeas]
          _ = QSg M * QC B := by rw [Measure.prod_prod]
      have h₂ : QSg M * QC B ≤
          (c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2))) *
            (ENNReal.ofReal (1 - π y)) ^ (n - m) := by
        rw [hQCB]
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (mul_le_mul_left' hQM_le ((ENNReal.ofReal (1 - π y)) ^ (n - m)))
      exact le_trans h₁ h₂
    have hDnonneg : 0 ≤ 2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2) := by positivity
    have hfin : (c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) *
        (ENNReal.ofReal (1 - π y)) ^ (n - m)) ≠ ⊤ := by
      simp [c, ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff]
    calc
      (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S)
          = ((labelSample n π P_y) (Pat n y S ∩ ErrFinset n y S)).toReal := rfl
      _ ≤ (c ^ m * ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) *
            (ENNReal.ofReal (1 - π y)) ^ (n - m)).toReal := ENNReal.toReal_mono hfin hENN
      _ = (π y) ^ m * (1 - π y) ^ (n - m) *
            (2 * Real.exp (-2 * (m : ℝ) * (eta n) ^ 2)) := by
          simp [c, m, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hpi_nonneg,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hpi_le_one),
            ENNReal.toReal_ofReal (Real.exp_pos _).le,
            ENNReal.toReal_ofReal hDnonneg]
          ring_nf
  let R : ℝ := max 2 (max (4 * (K : ℝ)) (32 * (K : ℝ) / lam ^ 4))
  obtain ⟨N0, hN0R⟩ := exists_nat_ge R
  have hN0_ge2 : 2 ≤ N0 := by
    have hR : (2 : ℝ) ≤ (N0 : ℝ) := le_trans (le_max_left _ _) hN0R
    exact_mod_cast hR
  have hN0_4K : 4 * (K : ℝ) ≤ (N0 : ℝ) := by
    have hR : 4 * (K : ℝ) ≤ (N0 : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0R
    exact hR
  have hN0_lam : 32 * (K : ℝ) / lam ^ 4 ≤ (N0 : ℝ) := by
    have hR : 32 * (K : ℝ) / lam ^ 4 ≤ (N0 : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0R
    exact hR
  have hKposR : 0 < (K : ℝ) := by exact_mod_cast hK
  have hlam2pos : 0 < lam ^ 2 := pow_pos hlam_pos 2
  have hlam4pos : 0 < lam ^ 4 := pow_pos hlam_pos 4
  have huniform : ∀ (n : ℕ), N0 ≤ n →
      Real.exp (-(n : ℝ) * lam ^ 2 / 2) ≤ 1 / (2 * (K : ℝ) * (n : ℝ)) ∧
      2 / (n : ℝ) ^ 4 ≤ 1 / (2 * (K : ℝ) * (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans hN0_ge2 hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hn4K : 4 * (K : ℝ) ≤ (n : ℝ) := le_trans hN0_4K (by exact_mod_cast hn)
    have hnlamR : 32 * (K : ℝ) / lam ^ 4 ≤ (n : ℝ) := le_trans hN0_lam (by exact_mod_cast hn)
    have hnlam : 32 * (K : ℝ) ≤ (n : ℝ) * lam ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hnlamR (le_of_lt hlam4pos)
      have heq : (32 * (K : ℝ) / lam ^ 4) * lam ^ 4 = 32 * (K : ℝ) := by
        field_simp [ne_of_gt hlam4pos]
      rw [heq] at hmul
      exact hmul
    constructor
    · let y : ℝ := (n : ℝ) * lam ^ 2 / 4
      have hy0 : 0 ≤ y := by positivity
      have hy_exp : 1 + y ≤ Real.exp y := by
        simpa [add_comm] using Real.add_one_le_exp y
      have hy2 : 2 * (K : ℝ) * (n : ℝ) ≤ y ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hnlam (by positivity : 0 ≤ (n : ℝ) / 16)
        have hleft : (32 * (K : ℝ)) * ((n : ℝ) / 16) = 2 * (K : ℝ) * (n : ℝ) := by ring
        have hright : ((n : ℝ) * lam ^ 4) * ((n : ℝ) / 16) = y ^ 2 := by
          dsimp [y]
          ring
        rwa [hleft, hright] at hmul
      have hsquare : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
      have hexp_sq : Real.exp ((n : ℝ) * lam ^ 2 / 2) = (Real.exp y) ^ 2 := by
        have hdouble : (n : ℝ) * lam ^ 2 / 2 = y + y := by dsimp [y]; ring
        rw [hdouble, Real.exp_add]
        ring
      have hexp_lower : 2 * (K : ℝ) * (n : ℝ) ≤ Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
        rw [hexp_sq]
        have hsqexp : (1 + y) ^ 2 ≤ (Real.exp y) ^ 2 := by
          nlinarith [hy_exp, Real.exp_pos y]
        exact le_trans hy2 (le_trans hsquare hsqexp)
      have hposR : 0 < 2 * (K : ℝ) * (n : ℝ) := by positivity
      have h := one_div_le_one_div_of_le hposR hexp_lower
      have hneg : -(n : ℝ) * lam ^ 2 / 2 = -((n : ℝ) * lam ^ 2 / 2) := by ring
      rw [hneg, Real.exp_neg]
      simpa [one_div] using h
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn2)
      have hn2_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : 4 * (K : ℝ) ≤ (n : ℝ) ^ 3 := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [hnpos, hn2_sq]
        exact le_trans hn4K this
      have hn4K_mul : 4 * (K : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        have hm := mul_le_mul_of_nonneg_right hn3 (le_of_lt hnpos)
        calc 4 * (K : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 * (n : ℝ) := hm
          _ = (n : ℝ) ^ 4 := by ring
      have hpos4 : 0 < (n : ℝ) ^ 4 := by positivity
      have hposR : 0 < 2 * (K : ℝ) * (n : ℝ) := by positivity
      field_simp [ne_of_gt hnpos, ne_of_gt hKposR]
      nlinarith [hn4K_mul]
  refine ⟨N0, hN0_ge2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans hN0_ge2 hn
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
  haveI : IsProbabilityMeasure (labelSample n π P_y) := hSprob n
  let Low : Fin K → Set (Fin n → X × Fin K) := fun y =>
    {ω | ∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0) <
      (n : ℝ) * π y / 2}
  let Bad : Fin K → Set (Fin n → X × Fin K) := fun y =>
    {ω | let N_y : ℕ := ∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0;
      N_y = 0 ∨
        (0 < N_y ∧
          sSup {d : ℝ | ∃ t : ℝ,
            |(1 / (N_y : ℝ)) *
              (∑ i : Fin n,
                (if (ω i).2 = y then (1 : ℝ) else 0) *
                (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
            labelCDFY P_y p y t| = d} > eta n)}
  let EmpHigh : Fin K → Set (Fin n → X × Fin K) := fun y =>
    ⋃ S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
      (fun S : Finset (Fin n) =>
        1 ≤ S.card ∧ (n : ℝ) * π y / 2 ≤ (S.card : ℝ))),
      (Pat n y S ∩ ErrFinset n y S)
  have hBad_sub : ∀ y : Fin K, Bad y ⊆ Low y ∪ EmpHigh y := by
    intro y ω hω
    dsimp [Bad] at hω
    rcases hω with hzero | ⟨hpos, herr⟩
    · left
      dsimp [Low]
      have hcount_cast :
          (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0)) =
            ((∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        calc
          (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0))
              = ∑ i : Fin n, ((if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro i _
                split_ifs <;> norm_num
          _ = ((∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
                rw [Nat.cast_sum]
      have hsumzero :
          (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0)) = 0 := by
        rw [hcount_cast, hzero]
        norm_num
      rw [hsumzero]
      exact div_pos (mul_pos hnpos (hπ_pos y)) (by norm_num)
    · by_cases hlow :
          (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0)) <
            (n : ℝ) * π y / 2
      · left
        exact hlow
      · right
        let S : Finset (Fin n) :=
          Finset.univ.filter (fun i : Fin n => (ω i).2 = y)
        have hcount_cast :
            (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0)) =
              ((∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          calc
            (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0))
                = ∑ i : Fin n, ((if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  split_ifs <;> norm_num
            _ = ((∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ) := by
                  rw [Nat.cast_sum]
        have hcard : S.card =
            (∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0) := by
          dsimp [S]
          rw [Finset.card_filter]
        have hPat : ω ∈ Pat n y S := by
          intro i
          simp [S]
        have hhigh : (n : ℝ) * π y / 2 ≤ (S.card : ℝ) := by
          have ht := le_of_not_gt hlow
          rw [hcount_cast] at ht
          rw [← hcard] at ht
          exact ht
        have hSpos : 1 ≤ S.card := by
          rw [hcard]
          exact Nat.succ_le_of_lt hpos
        have hsum_eq : ∀ t : ℝ,
            (∑ i ∈ S, if p y (ω i).1 ≤ t then (1 : ℝ) else 0) =
              ∑ i : Fin n,
                (if (ω i).2 = y then (1 : ℝ) else 0) *
                (if p y (ω i).1 ≤ t then (1 : ℝ) else 0) := by
          intro t
          dsimp [S]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hy : (ω i).2 = y <;> simp [hy]
        have hsets : {d : ℝ | ∃ t : ℝ,
              |(1 / (S.card : ℝ)) *
                (∑ i ∈ S, if p y (ω i).1 ≤ t then (1 : ℝ) else 0) -
                labelCDFY P_y p y t| = d} =
            {d : ℝ | ∃ t : ℝ,
              |(1 / ((∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0 : ℕ) : ℝ)) *
                (∑ i : Fin n,
                  (if (ω i).2 = y then (1 : ℝ) else 0) *
                  (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
                labelCDFY P_y p y t| = d} := by
          ext d
          constructor
          · rintro ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [hcard, hsum_eq t] at ht
            exact ht
          · rintro ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [← hcard, ← hsum_eq t] at ht
            exact ht
        have hErrS : ω ∈ ErrFinset n y S := by
          dsimp [ErrFinset]
          rw [hsets]
          exact herr
        have hS_mem : S ∈ ((Finset.univ : Finset (Fin n)).powerset.filter
            (fun S : Finset (Fin n) =>
              1 ≤ S.card ∧ (n : ℝ) * π y / 2 ≤ (S.card : ℝ))) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hSpos, hhigh⟩
        dsimp [EmpHigh]
        simp only [Set.mem_iUnion]
        exact ⟨S, hS_mem, hPat, hErrS⟩
  have hClassBound : ∀ y : Fin K,
      (labelSample n π P_y).real (Bad y) ≤ 1 / ((K : ℝ) * (n : ℝ)) := by
    intro y
    have hnNat : 0 < n := lt_of_lt_of_le (by norm_num) hn2
    have hpi_nonneg : 0 ≤ π y := le_of_lt (hπ_pos y)
    have hpi_le_one : π y ≤ 1 := by
      have hnonneg : ∀ z : Fin K, 0 ≤ π z := fun z => le_of_lt (hπ_pos z)
      have hle := Finset.single_le_sum (fun z _ => hnonneg z) (Finset.mem_univ y)
      simpa [hπ_sum] using hle
    have hLowBound : (labelSample n π P_y).real (Low y) ≤
        1 / (2 * (K : ℝ) * (n : ℝ)) := by
      dsimp [Low]
      have h1 := hLow n hnNat y
      have hpi_sq : lam ^ 2 ≤ (π y) ^ 2 := by
        nlinarith [hlam_le y, hlam_pos, hπ_pos y]
      have hmul_sq : (n : ℝ) * lam ^ 2 ≤ (n : ℝ) * (π y) ^ 2 :=
        mul_le_mul_of_nonneg_left hpi_sq (le_of_lt hnpos)
      have hexp_mono : Real.exp (-(n : ℝ) * (π y) ^ 2 / 2) ≤
          Real.exp (-(n : ℝ) * lam ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hmul_sq]
      exact le_trans h1 (le_trans hexp_mono (huniform n hn).1)
    have hEmpBound : (labelSample n π P_y).real (EmpHigh y) ≤
        1 / (2 * (K : ℝ) * (n : ℝ)) := by
      let T : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin n)).powerset.filter
          (fun S : Finset (Fin n) =>
            1 ≤ S.card ∧ (n : ℝ) * π y / 2 ≤ (S.card : ℝ))
      have hlogpos : 0 < Real.log (n : ℝ) := by
        exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hA2 : (2 / Real.sqrt lam) ^ 2 = 4 / lam := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hlam_pos)]
        norm_num
      have hratio_nonneg :
          0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
        div_nonneg (le_of_lt hlogpos) (le_of_lt hnpos)
      have hB2 :
          (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 =
            Real.log (n : ℝ) / (n : ℝ) :=
        Real.sq_sqrt hratio_nonneg
      have heta_sq : (eta n) ^ 2 =
          (4 / lam) * (Real.log (n : ℝ) / (n : ℝ)) := by
        dsimp [eta]
        rw [mul_pow, hA2, hB2]
      have hExpCard : ∀ S ∈ T,
          2 * Real.exp (-2 * (S.card : ℝ) * (eta n) ^ 2) ≤
            2 / (n : ℝ) ^ 4 := by
        intro S hS
        have hSprop := (Finset.mem_filter.mp hS).2
        have hcard_high : (n : ℝ) * π y / 2 ≤ (S.card : ℝ) := hSprop.2
        have hmlam : (n : ℝ) * lam ≤ 2 * (S.card : ℝ) := by
          have h1 : (n : ℝ) * lam ≤ (n : ℝ) * π y :=
            mul_le_mul_of_nonneg_left (hlam_le y) (le_of_lt hnpos)
          have h2 : (n : ℝ) * π y ≤ 2 * (S.card : ℝ) := by nlinarith
          exact le_trans h1 h2
        have hmain : 4 * Real.log (n : ℝ) ≤
            2 * (S.card : ℝ) * ((4 / lam) * (Real.log (n : ℝ) / (n : ℝ))) := by
          have hmulL := mul_le_mul_of_nonneg_right hmlam
            (by positivity : 0 ≤ 4 * Real.log (n : ℝ))
          field_simp [ne_of_gt hlam_pos, ne_of_gt hnpos]
          nlinarith [hmulL]
        have hneg_arg : -2 * (S.card : ℝ) * (eta n) ^ 2 ≤
            -(4 * Real.log (n : ℝ)) := by
          rw [heta_sq]
          nlinarith [hmain]
        have hexp_le := Real.exp_le_exp.mpr hneg_arg
        have hexp4 : Real.exp (4 * Real.log (n : ℝ)) = (n : ℝ) ^ 4 := by
          have hrew : 4 * Real.log (n : ℝ) =
              (4 : ℕ) * Real.log (n : ℝ) := by norm_num
          rw [hrew, Real.exp_nat_mul, Real.exp_log hnpos]
        have hinv : Real.exp (-(4 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 4 := by
          rw [Real.exp_neg, hexp4, one_div]
        calc
          2 * Real.exp (-2 * (S.card : ℝ) * (eta n) ^ 2)
              ≤ 2 * Real.exp (-(4 * Real.log (n : ℝ))) := by
                exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          _ = 2 * (1 / (n : ℝ) ^ 4) := by rw [hinv]
          _ = 2 / (n : ℝ) ^ 4 := by ring
      have hTerm : ∀ S ∈ T,
          (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S) ≤
            (π y) ^ S.card * (1 - π y) ^ (n - S.card) * (2 / (n : ℝ) ^ 4) := by
        intro S hS
        have hSprop := (Finset.mem_filter.mp hS).2
        have hpb := hPatternBound n hn2 y S hSprop.1
        have hw : 0 ≤ (π y) ^ S.card * (1 - π y) ^ (n - S.card) := by
          exact mul_nonneg (pow_nonneg hpi_nonneg _)
            (pow_nonneg (sub_nonneg.mpr hpi_le_one) _)
        have hmul := mul_le_mul_of_nonneg_left (hExpCard S hS) hw
        exact le_trans hpb hmul
      have hT_subset : T ⊆ (Finset.univ : Finset (Fin n)).powerset := by
        intro S hS
        exact (Finset.mem_filter.mp hS).1
      have hsumWeight :
          ∑ S ∈ T, (π y) ^ S.card * (1 - π y) ^ (n - S.card) ≤ 1 := by
        have hnonneg_term : ∀ S : Finset (Fin n),
            0 ≤ (π y) ^ S.card * (1 - π y) ^ (n - S.card) := by
          intro S
          exact mul_nonneg (pow_nonneg hpi_nonneg _)
            (pow_nonneg (sub_nonneg.mpr hpi_le_one) _)
        have hsubset_sum :
            ∑ S ∈ T, (π y) ^ S.card * (1 - π y) ^ (n - S.card) ≤
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
                (π y) ^ S.card * (1 - π y) ^ (n - S.card) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hT_subset
          intro S _ _
          exact hnonneg_term S
        have hsum_all :
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              (π y) ^ S.card * (1 - π y) ^ (n - S.card) = 1 := by
          have h1 :
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
                  (π y) ^ S.card * (1 - π y) ^ (n - S.card) =
                ∑ m ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
                  ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
                    (fun k : ℕ => (π y) ^ k * (1 - π y) ^ (n - k)) S.card := by
            exact Finset.sum_powerset (Finset.univ : Finset (Fin n))
              (fun S : Finset (Fin n) => (π y) ^ S.card * (1 - π y) ^ (n - S.card))
          have h2 :
              ∑ m ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
                  ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
                    (fun k : ℕ => (π y) ^ k * (1 - π y) ^ (n - k)) S.card =
                ∑ m ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
                  ((Finset.univ : Finset (Fin n)).card.choose m) •
                    ((π y) ^ m * (1 - π y) ^ (n - m)) := by
            apply Finset.sum_congr rfl
            intro m _
            exact Finset.sum_powersetCard m (Finset.univ : Finset (Fin n))
              (fun k : ℕ => (π y) ^ k * (1 - π y) ^ (n - k))
          have h3 :
              ∑ m ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
                  ((Finset.univ : Finset (Fin n)).card.choose m) •
                    ((π y) ^ m * (1 - π y) ^ (n - m)) =
                ∑ m ∈ Finset.range (n + 1),
                  (π y) ^ m * (1 - π y) ^ (n - m) * (n.choose m : ℝ) := by
            simp only [Finset.card_univ, Fintype.card_fin]
            apply Finset.sum_congr rfl
            intro m _
            simp [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
          have h4 :
              ∑ m ∈ Finset.range (n + 1),
                  (π y) ^ m * (1 - π y) ^ (n - m) * (n.choose m : ℝ) =
                (π y + (1 - π y)) ^ n := by
            rw [add_pow]
          calc
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
                (π y) ^ S.card * (1 - π y) ^ (n - S.card)
                = _ := h1
            _ = _ := h2
            _ = _ := h3
            _ = _ := h4
            _ = 1 := by
              have hab : π y + (1 - π y) = 1 := by ring
              rw [hab, one_pow]
        exact le_trans hsubset_sum (le_of_eq hsum_all)
      have hNonneg : 0 ≤ 2 / (n : ℝ) ^ 4 := by positivity
      have hsum_terms :
          ∑ S ∈ T, (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S) ≤
            ∑ S ∈ T,
              (π y) ^ S.card * (1 - π y) ^ (n - S.card) * (2 / (n : ℝ) ^ 4) := by
        exact Finset.sum_le_sum hTerm
      have hsum_factor :
          ∑ S ∈ T,
              (π y) ^ S.card * (1 - π y) ^ (n - S.card) * (2 / (n : ℝ) ^ 4) =
            (∑ S ∈ T,
              (π y) ^ S.card * (1 - π y) ^ (n - S.card)) *
              (2 / (n : ℝ) ^ 4) := by
        rw [Finset.sum_mul]
      have hsum_le :
          ∑ S ∈ T, (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S) ≤
            1 / (2 * (K : ℝ) * (n : ℝ)) := by
        calc
          ∑ S ∈ T, (labelSample n π P_y).real (Pat n y S ∩ ErrFinset n y S)
              ≤ (∑ S ∈ T,
                  (π y) ^ S.card * (1 - π y) ^ (n - S.card)) *
                    (2 / (n : ℝ) ^ 4) := by
                exact le_trans hsum_terms (le_of_eq hsum_factor)
          _ ≤ 1 * (2 / (n : ℝ) ^ 4) := by
                exact mul_le_mul_of_nonneg_right hsumWeight hNonneg
          _ = 2 / (n : ℝ) ^ 4 := by ring
          _ ≤ 1 / (2 * (K : ℝ) * (n : ℝ)) := (huniform n hn).2
      have hUnion := measureReal_biUnion_finset_le
        (μ := labelSample n π P_y) T
        (fun S => Pat n y S ∩ ErrFinset n y S)
      dsimp [EmpHigh]
      exact le_trans hUnion hsum_le
    have hBadLe := measureReal_mono (μ := labelSample n π P_y)
      (s₁ := Bad y) (s₂ := Low y ∪ EmpHigh y) (hBad_sub y) (by simp)
    have hUnionLe := measureReal_union_le (μ := labelSample n π P_y)
      (Low y) (EmpHigh y)
    have hTwo : 1 / (2 * (K : ℝ) * (n : ℝ)) + 1 / (2 * (K : ℝ) * (n : ℝ)) =
        1 / ((K : ℝ) * (n : ℝ)) := by
      field_simp [ne_of_gt hKposR, ne_of_gt hnpos]
      ring
    exact le_trans hBadLe (le_trans hUnionLe (le_trans (add_le_add hLowBound hEmpBound)
      (le_of_eq hTwo)))
  change (labelSample n π P_y).real {ω : Fin n → X × Fin K | ∃ y : Fin K, ω ∈ Bad y} ≤
    1 / (n : ℝ)
  have hUnionAll :
      (labelSample n π P_y).real
        (⋃ y ∈ (Finset.univ : Finset (Fin K)), Bad y) ≤ 1 / (n : ℝ) := by
    have hbi := measureReal_biUnion_finset_le
      (μ := labelSample n π P_y) (Finset.univ : Finset (Fin K)) Bad
    have hsumBad :
        ∑ y ∈ (Finset.univ : Finset (Fin K)),
          (labelSample n π P_y).real (Bad y) ≤ 1 / (n : ℝ) := by
      calc
        ∑ y ∈ (Finset.univ : Finset (Fin K)),
            (labelSample n π P_y).real (Bad y)
            ≤ ∑ _y ∈ (Finset.univ : Finset (Fin K)),
                1 / ((K : ℝ) * (n : ℝ)) := by
              exact Finset.sum_le_sum (fun y _ => hClassBound y)
        _ = (K : ℝ) * (1 / ((K : ℝ) * (n : ℝ))) := by
              rw [Finset.sum_const]
              simp
        _ = 1 / (n : ℝ) := by
              field_simp [ne_of_gt hKposR, ne_of_gt hnpos]
    exact le_trans hbi hsumBad
  have hset : {ω : Fin n → X × Fin K | ∃ y : Fin K, ω ∈ Bad y} =
      ⋃ y ∈ (Finset.univ : Finset (Fin K)), Bad y := by
    ext ω
    simp [Set.mem_iUnion]
  simpa [hset] using hUnionAll
  /- @proof-region region.target-node.session.7dfde9c0a2909b84 end -/

end Statlib.Imported

