import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_1067186430_943a6730_82650e0e
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_1923386076_fc9c6c32_edbf2d39
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_2102866463_784cef9d_4b82e3e9
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_3571354098_719d3f56_b25c71d5
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_3829798967_5d35ec7d_a5823576

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem scalar_two_half_trimmed_mean_tail_07573e4c : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N)
    (Y : Fin 2 → Fin N → Ω → ℝ)
    (Yhat : Fin 2 → Fin N → Ω → ℝ)
    (hY_meas : ∀ (r : Fin 2) (i : Fin N), Measurable (Y r i))
    (hYhat_meas : ∀ (r : Fin 2) (i : Fin N), Measurable (Yhat r i))
    (hY_indep : iIndepFun (fun ij : Fin 2 × Fin N => Y ij.1 ij.2) μ)
    (hY_ident : ∀ (r₁ r₂ : Fin 2) (i₁ i₂ : Fin N),
      μ.map (Y r₁ i₁) = μ.map (Y r₂ i₂))
    (hY_int : ∀ (r : Fin 2) (i : Fin N), Integrable (Y r i) μ)
    (hY_mean : ∀ (r : Fin 2) (i : Fin N), (∫ ω, Y r i ω ∂μ) = 0)
    (hY_sq_int : ∀ (r : Fin 2) (i : Fin N),
      Integrable (fun ω => (Y r i ω) ^ 2) μ)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hY_second : ∀ (r : Fin 2) (i : Fin N),
      (∫ ω, (Y r i ω) ^ 2 ∂μ) ≤ V0)
    (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq_def : q = t ^ 2 / V0)
    (hq_pos : 0 < q) (hq_le : q ≤ (1 : ℝ) / 36)
    (eta : ℝ) (heta_nonneg : 0 ≤ eta)
    (heta_le : eta ≤ q / (10 : ℝ) ^ 8)
    (A0 : ℝ) (hA0_pos : 0 < A0) (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (tau : ℝ) (htau_def : tau = 8 * eta + 96 * A0 * q)
    (h_exp_lower : Real.log 4 < 8 * A0 * (N : ℝ) * q)
    (h_idx_pos1 : 0 < Nat.ceil (tau * (N : ℝ)))
    (h_idx_pos2 : 0 < Nat.floor ((1 - tau) * (N : ℝ)))
    (h_idx_le :
      Nat.ceil (tau * (N : ℝ)) ≤ Nat.floor ((1 - tau) * (N : ℝ)))
    (h_corrupt : ∀ᵐ ω ∂μ,
      (Finset.univ.filter (fun ij : Fin 2 × Fin N =>
        Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
        ≤ Nat.floor (2 * (N : ℝ) * eta)),
    μ.real {ω : Ω |
      (let firstVals : List ℝ :=
          List.ofFn (fun i : Fin N => Yhat 0 i ω)
       let sorted : List ℝ :=
          firstVals.mergeSort (fun x y => decide (x ≤ y))
       let alpha : ℝ := nthOrderStat sorted (Nat.ceil (tau * (N : ℝ)))
       let beta : ℝ :=
          nthOrderStat sorted (Nat.floor ((1 - tau) * (N : ℝ)))
       let secondVals : List ℝ :=
          List.ofFn (fun i : Fin N => Yhat 1 i ω)
       ((1 : ℝ) / (N : ℝ)) *
          ((secondVals.map (fun x => truncateAB alpha beta x)).sum))
      ≤ -t}
      ≤ 4 * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
  /- @proof-region region.target-node.session.a1e7b8dc22d89740 begin -/
  intro Ω _ μ _ N hN Y Yhat hY_meas hYhat_meas hY_indep hY_ident
    hY_int hY_mean hY_sq_int V0 hV0 hY_second t ht q hq_def hq_pos hq_le
    eta heta_nonneg heta_le A0 hA0_pos hA0_le tau htau_def h_exp_lower
    h_idx_pos1 h_idx_pos2 h_idx_le h_corrupt
  let p : ℝ := (3 / 2) * tau
  let ell : ℝ := 2 * Real.sqrt (V0 / tau)
  rw [ProbabilityTheory.iIndepFun_iff] at hY_indep
  have hRow_indep : ∀ r : Fin 2,
      ProbabilityTheory.iIndepFun (fun i : Fin N => Y r i) μ := by
    intro r
    rw [ProbabilityTheory.iIndepFun_iff]
    intro s g hg
    let emb : Fin N → Fin 2 × Fin N := fun i => (r, i)
    let g' : Fin 2 × Fin N → Set Ω := fun ij =>
      if ij.1 = r then g ij.2 else Set.univ
    have hg' : ∀ ij ∈ s.image emb,
        @MeasurableSet Ω
          (MeasurableSpace.comap (Y ij.1 ij.2) Real.measurableSpace) (g' ij) := by
      intro ij hij_
      rcases Finset.mem_image.mp hij_ with ⟨i, hi, rfl⟩
      simpa [g', emb] using hg i hi
    have hint : (⋂ ij ∈ s.image emb, g' ij) = (⋂ i ∈ s, g i) := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        exact (by simpa [g', emb] using h (emb i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · intro h ij hij
        rcases Finset.mem_image.mp hij with ⟨i, hi, rfl⟩
        simpa [g', emb] using h i hi
    have hprod : (∏ ij ∈ s.image emb, μ (g' ij)) = ∏ i ∈ s, μ (g i) := by
      rw [Finset.prod_image]
      · simp [g', emb]
      · intro a _ b _ hab
        exact (Prod.mk.inj hab).2
    calc
      μ (⋂ i ∈ s, g i) = μ (⋂ ij ∈ s.image emb, g' ij) := by rw [hint]
      _ = ∏ ij ∈ s.image emb, μ (g' ij) := hY_indep (s.image emb) hg'
      _ = ∏ i ∈ s, μ (g i) := hprod
  have hZ_indep := hRow_indep 0
  have hZ2_indep := hRow_indep 1
  have hRow_ident : ∀ (r : Fin 2) (i j : Fin N),
      ProbabilityTheory.IdentDistrib (Y r i) (Y r j) μ μ := by
    intro r i j
    exact ⟨(hY_meas r i).aemeasurable, (hY_meas r j).aemeasurable,
      hY_ident r r i j⟩
  have hZ_ident : ∀ i j : Fin N,
      ProbabilityTheory.IdentDistrib (Y 0 i) (Y 0 j) μ μ := hRow_ident 0
  have hZ2_ident : ∀ i j : Fin N,
      ProbabilityTheory.IdentDistrib (Y 1 i) (Y 1 j) μ μ := hRow_ident 1
  have hFirst := first_half_trim_event_tail_784cef9d μ N hN
    (fun i : Fin N => Y 0 i)
    (fun i => hY_meas 0 i)
    hZ_indep hZ_ident
    (fun i => ⟨hY_int 0 i, hY_mean 0 i⟩)
    V0 hV0
    (fun i => ⟨hY_sq_int 0 i, hY_second 0 i⟩)
    q eta A0 hq_pos hq_le heta_nonneg heta_le hA0_pos hA0_le h_exp_lower
  dsimp only at hFirst
  obtain ⟨v, hv_ge, hv_gt, hv_low, hE1_meas, hE2_meas, hE_tail⟩ := hFirst
  let E1 : Set Ω := {ω : Ω |
    ((Finset.univ.filter (fun i : Fin N => v ≤ Y 0 i ω)).card : ℝ) ≥
      (tau + 2 * eta) * (N : ℝ) + 1}
  let E2 : Set Ω := {ω : Ω |
    ((Finset.univ.filter (fun i : Fin N => Y 0 i ω < -ell)).card : ℝ) ≤
      (Nat.ceil (tau * (N : ℝ)) : ℝ) - 1 - 2 * (N : ℝ) * eta}
  let k1 : ℕ := Nat.ceil (tau * (N : ℝ))
  let k2 : ℕ := Nat.floor ((1 - tau) * (N : ℝ))
  let alphaFn : Ω → ℝ := fun ω =>
    let firstVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
    let sorted : List ℝ := firstVals.mergeSort (fun x y => decide (x ≤ y))
    nthOrderStat sorted k1
  let betaFn : Ω → ℝ := fun ω =>
    let firstVals : List ℝ := List.ofFn (fun i : Fin N => Yhat 0 i ω)
    let sorted : List ℝ := firstVals.mergeSort (fun x y => decide (x ≤ y))
    nthOrderStat sorted k2
  let T : Ω → ℝ := fun ω =>
    ((1 : ℝ) / (N : ℝ)) *
      (((List.ofFn (fun i : Fin N => Yhat 1 i ω)).map
        (fun x => truncateAB (alphaFn ω) (betaFn ω) x)).sum)
  have hk1_one : 1 ≤ k1 := by
    dsimp only [k1]
    omega
  have htau_nonneg : 0 ≤ tau := by
    rw [htau_def]
    positivity
  have hk2N : k2 ≤ N := by
    apply Nat.floor_le_of_le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hGood_point : ∀ ω : Ω, ω ∈ E1 ∩ E2 →
      ((Finset.univ.filter (fun ij : Fin 2 × Fin N =>
        Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
        ≤ Nat.floor (2 * (N : ℝ) * eta)) →
      -ell ≤ alphaFn ω ∧ alphaFn ω ≤ betaFn ω ∧ v ≤ betaFn ω := by
    intro ω hE hCorr
    dsimp only [E1, E2] at hE
    let emb : Fin N → Fin 2 × Fin N := fun i => ((0 : Fin 2), i)
    have hsub :
        (Finset.univ.filter (fun i : Fin N => Yhat 0 i ω ≠ Y 0 i ω)).card ≤
        (Finset.univ.filter (fun ij : Fin 2 × Fin N =>
          Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card := by
      apply Finset.card_le_card_of_injOn emb
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        simpa [emb] using hi
      · intro a _ b _ h
        exact (Prod.mk.inj h).2
    have hneq1 :
        ((Finset.univ.filter (fun i : Fin N => Yhat 0 i ω ≠ Y 0 i ω)).card : ℝ) ≤
          2 * (N : ℝ) * eta := by
      have hcardR :
          ((Finset.univ.filter (fun i : Fin N =>
            Yhat 0 i ω ≠ Y 0 i ω)).card : ℝ) ≤
            (Nat.floor (2 * (N : ℝ) * eta) : ℝ) := by
        exact_mod_cast le_trans hsub hCorr
      have hfloor : (Nat.floor (2 * (N : ℝ) * eta) : ℝ) ≤ 2 * (N : ℝ) * eta := by
        apply Nat.floor_le
        positivity
      linarith
    have hlt :
        ((Finset.univ.filter (fun i : Fin N => Y 0 i ω < -ell)).card : ℝ) ≤
          (k1 : ℝ) - 1 - 2 * (N : ℝ) * eta := by
      simpa only [k1] using hE.2
    have hord := observed_order_stats_from_clean_trim_events_5d35ec7d
      N hN (fun i => Y 0 i ω) (fun i => Yhat 0 i ω)
      tau v ell eta heta_nonneg k1 k2 rfl rfl hk1_one h_idx_le hk2N
      hE.1 hlt hneq1
    simpa only [alphaFn, betaFn] using hord
  let Good : Set Ω := {ω : Ω |
    -ell ≤ alphaFn ω ∧ alphaFn ω ≤ betaFn ω ∧ v ≤ betaFn ω ∧
      (Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card ≤
        Nat.floor (2 * (N : ℝ) * eta)}
  have hGood_of_event : ∀ ω : Ω, ω ∈ E1 ∩ E2 →
      ((Finset.univ.filter (fun ij : Fin 2 × Fin N =>
        Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
        ≤ Nat.floor (2 * (N : ℝ) * eta)) →
      ω ∈ Good := by
    intro ω hE hCorr
    have hfirst := hGood_point ω hE hCorr
    have hcorr2 :
        (Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card ≤
        (Finset.univ.filter (fun ij : Fin 2 × Fin N =>
          Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card := by
      let emb : Fin N → Fin 2 × Fin N := fun i => ((1 : Fin 2), i)
      apply Finset.card_le_card_of_injOn emb
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        simpa [emb, ne_comm] using hi
      · intro a _ b _ h
        exact (Prod.mk.inj h).2
    have hcorr2' :
        (Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card ≤
        Nat.floor (2 * (N : ℝ) * eta) := le_trans hcorr2 hCorr
    exact ⟨hfirst.1, hfirst.2.1, hfirst.2.2, hcorr2'⟩
  have hSecond :
      μ.real (Good ∩ {ω : Ω | T ω ≤ -t}) ≤
        Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    let j0 : Fin N := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩
    have hMemAll : ∀ i : Fin N, MemLp (Y 1 i) 2 μ := by
      intro i
      exact (MeasureTheory.memLp_two_iff_integrable_sq
        (hY_meas 1 i).aestronglyMeasurable).mpr (hY_sq_int 1 i)
    have hv_low' : -ell ≤ v := by
      simpa only [ell, htau_def] using hv_low
    have hSetGe : μ {ω : Ω | v ≤ Y 1 j0 ω} = μ {ω : Ω | v ≤ Y 0 j0 ω} := by
      have hmap := hY_ident 0 1 j0 j0
      change μ ((Y 1 j0) ⁻¹' Set.Ici v) = μ ((Y 0 j0) ⁻¹' Set.Ici v)
      rw [← MeasureTheory.Measure.map_apply (hY_meas 1 j0) measurableSet_Ici]
      rw [← hmap]
      rw [MeasureTheory.Measure.map_apply (hY_meas 0 j0) measurableSet_Ici]
    have hSetGt : μ {ω : Ω | v < Y 1 j0 ω} = μ {ω : Ω | v < Y 0 j0 ω} := by
      have hmap := hY_ident 0 1 j0 j0
      change μ ((Y 1 j0) ⁻¹' Set.Ioi v) = μ ((Y 0 j0) ⁻¹' Set.Ioi v)
      rw [← MeasureTheory.Measure.map_apply (hY_meas 1 j0) measurableSet_Ioi]
      rw [← hmap]
      rw [MeasureTheory.Measure.map_apply (hY_meas 0 j0) measurableSet_Ioi]
    have hv_ge2 : p ≤ μ.real {ω : Ω | v ≤ Y 1 j0 ω} := by
      have hge0 : p ≤ μ.real {ω : Ω | v ≤ Y 0 j0 ω} := by
        simpa only [j0, p, htau_def] using hv_ge
      have hreal : μ.real {ω : Ω | v ≤ Y 1 j0 ω} =
          μ.real {ω : Ω | v ≤ Y 0 j0 ω} := by
        simp only [MeasureTheory.Measure.real, hSetGe]
      linarith
    have hv_gt2 : μ.real {ω : Ω | v < Y 1 j0 ω} ≤ p := by
      have hgt0 : μ.real {ω : Ω | v < Y 0 j0 ω} ≤ p := by
        simpa only [j0, p, htau_def] using hv_gt
      have hreal : μ.real {ω : Ω | v < Y 1 j0 ω} =
          μ.real {ω : Ω | v < Y 0 j0 ω} := by
        simp only [MeasureTheory.Measure.real, hSetGt]
      linarith
    have hScalar := truncated_variable_moments_and_bound_943a6730
      μ (Y 1 j0) (hY_meas 1 j0) (hMemAll j0)
      V0 hV0 (hY_mean 1 j0) (hY_second 1 j0)
      t ht q hq_def hq_pos hq_le eta heta_nonneg heta_le A0 hA0_pos hA0_le
      tau htau_def p rfl ell rfl v hv_low' hv_ge2 hv_gt2
    dsimp only at hScalar
    let Xsec : Fin N → Ω → ℝ := fun i ω => truncateAB (-ell) v (Y 1 i ω)
    let mX : ℝ := ∫ ω, truncateAB (-ell) v (Y 1 j0 ω) ∂μ
    let D : ℝ := ∫ ω, max (Y 1 j0 ω - v) 0 ∂μ
    let b : ℝ := D / t
    let delta1 : ℝ := 6 * eta / Real.sqrt (tau * q)
    let s0 : ℝ := 1 - b - delta1
    have hClean := clean_truncated_sum_bernstein_tail_fc9c6c32
      μ N hN (fun i : Fin N => Y 1 i)
      (fun i => hY_meas 1 i) hMemAll hZ2_indep hZ2_ident
      V0 hV0 (fun i => hY_mean 1 i) (fun i => hY_second 1 i)
      t ht q hq_def hq_pos hq_le eta heta_nonneg heta_le A0 hA0_pos hA0_le
      tau htau_def p rfl ell rfl v hv_low' hv_ge2 hv_gt2
    dsimp only at hClean
    have hSecondTail :
        μ.real (Good ∩ {ω : Ω | T ω ≤ -t}) ≤
          μ.real {ω : Ω |
            (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) - mX ≤ -(t * s0)} := by
      rcases hScalar with ⟨hmX, hDlow, hDb, hVar, hAe, hDeltaS0⟩
      have htau_pos : 0 < tau := by
        rw [htau_def]
        positivity
      have hp_pos : 0 < p := by
        dsimp only [p]
        linarith
      have hvplus_le : max v 0 ≤ Real.sqrt (V0 / p) := by
        rcases le_total 0 v with hv0 | hv0
        · rw [max_eq_left hv0]
          have hnonneg_ae : 0 ≤ᶠ[ae μ] fun ω => (Y 1 j0 ω) ^ 2 :=
            Eventually.of_forall (fun ω => sq_nonneg _)
          have hMark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
            hnonneg_ae (hY_sq_int 1 j0) (v ^ 2)
          have hsub : {ω : Ω | v ≤ Y 1 j0 ω} ⊆
              {ω : Ω | v ^ 2 ≤ (Y 1 j0 ω) ^ 2} := by
            intro ω hω
            have hvω : v ≤ Y 1 j0 ω := hω
            have hY0 : 0 ≤ Y 1 j0 ω := le_trans hv0 hvω
            have h1 : 0 ≤ Y 1 j0 ω - v := sub_nonneg.mpr hvω
            have h2 : 0 ≤ Y 1 j0 ω + v := by linarith
            have hprod := mul_nonneg h1 h2
            have hdiff : 0 ≤ (Y 1 j0 ω) ^ 2 - v ^ 2 := by
              rw [show (Y 1 j0 ω) ^ 2 - v ^ 2 =
                (Y 1 j0 ω - v) * (Y 1 j0 ω + v) by ring]
              exact hprod
            exact sub_nonneg.mp hdiff
          have hMono := MeasureTheory.measureReal_mono hsub
            (MeasureTheory.measure_ne_top μ _)
          have hLe1 : v ^ 2 * μ.real {ω : Ω | v ≤ Y 1 j0 ω} ≤
              v ^ 2 * μ.real {ω : Ω | v ^ 2 ≤ (Y 1 j0 ω) ^ 2} :=
            mul_le_mul_of_nonneg_left hMono (sq_nonneg v)
          have hLe2 : p * v ^ 2 ≤ v ^ 2 * μ.real {ω : Ω | v ≤ Y 1 j0 ω} := by
            rw [mul_comm p]
            exact mul_le_mul_of_nonneg_left hv_ge2 (sq_nonneg v)
          have hMarkInt : v ^ 2 * μ.real {ω : Ω | v ^ 2 ≤ (Y 1 j0 ω) ^ 2}
              ≤ V0 := le_trans hMark (hY_second 1 j0)
          have hpvsq : p * v ^ 2 ≤ V0 := le_trans (le_trans hLe2 hLe1) hMarkInt
          have hvsq : v ^ 2 ≤ V0 / p := by
            rw [le_div_iff₀ hp_pos]
            linarith
          exact Real.le_sqrt_of_sq_le hvsq
        · rw [max_eq_right hv0]
          exact Real.sqrt_nonneg _
      have hp_ge_tau : tau ≤ p := by
        dsimp only [p]
        linarith
      have hdiv_le : V0 / p ≤ V0 / tau :=
        div_le_div_of_nonneg_left hV0.le htau_pos hp_ge_tau
      have hell_half : ell / 2 = Real.sqrt (V0 / tau) := by
        dsimp only [ell]
        ring
      have hvplus_ell : max v 0 + ell ≤ (3 / 2 : ℝ) * ell := by
        have hsqrt : Real.sqrt (V0 / p) ≤ Real.sqrt (V0 / tau) := Real.sqrt_le_sqrt hdiv_le
        have hmax : max v 0 ≤ ell / 2 := by
          refine le_trans hvplus_le ?_
          simpa only [hell_half] using hsqrt
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have ht_sq : t ^ 2 = V0 * q := by
        calc
          t ^ 2 = V0 * (t ^ 2 / V0) := by field_simp [hV0.ne']
          _ = V0 * q := by rw [hq_def]
      have hell_sqrt : ell * Real.sqrt (tau * q) = 2 * t := by
        have hsqrt_mul : Real.sqrt (V0 / tau) * Real.sqrt (tau * q) = t := by
          rw [← Real.sqrt_mul (div_nonneg hV0.le htau_pos.le) (tau * q)]
          have hfrac : (V0 / tau) * (tau * q) = V0 * q := by
            field_simp [htau_pos.ne']
          rw [hfrac, ← ht_sq, Real.sqrt_sq ht.le]
        calc
          ell * Real.sqrt (tau * q)
              = 2 * (Real.sqrt (V0 / tau) * Real.sqrt (tau * q)) := by
                  dsimp only [ell]
                  ring
          _ = 2 * t := by rw [hsqrt_mul]
      have hsqrt_tauq_pos : 0 < Real.sqrt (tau * q) :=
        Real.sqrt_pos.mpr (mul_pos htau_pos hq_pos)
      have hdelta_eq : t * delta1 = 3 * eta * ell := by
        have hsne : Real.sqrt (tau * q) ≠ 0 := ne_of_gt hsqrt_tauq_pos
        calc
          t * delta1 = t * (6 * eta / Real.sqrt (tau * q)) := rfl
          _ = (3 * eta * (2 * t)) / Real.sqrt (tau * q) := by ring
          _ = (3 * eta * (ell * Real.sqrt (tau * q))) /
                Real.sqrt (tau * q) := by rw [hell_sqrt]
          _ = 3 * eta * ell := by field_simp [hsne]
      have hLoss : ∀ ω : Ω,
          ((Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card : ℝ) ≤
            2 * (N : ℝ) * eta →
          ((Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card : ℝ) /
              (N : ℝ) * (max v 0 + ell) ≤ t * delta1 := by
        intro ω hk
        have hkdiv : ((Finset.univ.filter (fun i : Fin N =>
            Y 1 i ω ≠ Yhat 1 i ω)).card : ℝ) / (N : ℝ) ≤ 2 * eta := by
          rw [div_le_iff₀ hNpos]
          linarith
        have hsum_nonneg : 0 ≤ max v 0 + ell := by
          have hell_pos : 0 ≤ ell := by
            dsimp only [ell]
            positivity
          positivity
        have hstep1 : ((Finset.univ.filter (fun i : Fin N =>
            Y 1 i ω ≠ Yhat 1 i ω)).card : ℝ) / (N : ℝ) * (max v 0 + ell) ≤
            (2 * eta) * (max v 0 + ell) :=
          mul_le_mul_of_nonneg_right hkdiv hsum_nonneg
        have hstep2 : (2 * eta) * (max v 0 + ell) ≤ 3 * eta * ell := by
          have := mul_le_mul_of_nonneg_left hvplus_ell (by linarith : 0 ≤ 2 * eta)
          nlinarith
        rw [hdelta_eq]
        exact le_trans hstep1 hstep2
      have hinc : Good ∩ {ω : Ω | T ω ≤ -t} ⊆
          {ω : Ω |
            (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) - mX ≤ -(t * s0)} := by
        intro ω hω
        rcases hω with ⟨hG, hTail⟩
        rcases hG with ⟨hαlow, hαβ, hvβ, hkfloor⟩
        let kR : ℝ := (Finset.univ.filter (fun i : Fin N => Y 1 i ω ≠ Yhat 1 i ω)).card
        have hkR : kR ≤ 2 * (N : ℝ) * eta := by
          dsimp only [kR]
          have hcardR : ((Finset.univ.filter (fun i : Fin N =>
              Y 1 i ω ≠ Yhat 1 i ω)).card : ℝ) ≤
              (Nat.floor (2 * (N : ℝ) * eta) : ℝ) := by exact_mod_cast hkfloor
          have hfloor : (Nat.floor (2 * (N : ℝ) * eta) : ℝ) ≤ 2 * (N : ℝ) * eta := by
            apply Nat.floor_le
            positivity
          linarith
        have hcmp := second_half_trimmed_sum_comparison_719d3f56
          N hN (fun i : Fin N => Y 1 i ω) (fun i : Fin N => Yhat 1 i ω)
          (alphaFn ω) (betaFn ω) v ell eta heta_nonneg hv_low' hαlow hαβ hvβ hkR
        have hTeq : T ω = (1 / (N : ℝ)) *
            (∑ i : Fin N, truncateAB (alphaFn ω) (betaFn ω) (Yhat 1 i ω)) := by
          dsimp only [T]
          rw [List.map_ofFn (fun i : Fin N => Yhat 1 i ω)
            (fun x => truncateAB (alphaFn ω) (betaFn ω) x), List.sum_ofFn]
          rfl
        have hXsum : (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) =
            (1 / (N : ℝ)) * (∑ i : Fin N, truncateAB (-ell) v (Y 1 i ω)) := by
          rfl
        have hloss := hLoss ω hkR
        have hTlow : (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) - t * delta1 ≤ T ω := by
          rw [hTeq]
          linarith
        have hTail' : T ω ≤ -t := by simpa using hTail
        have hXminus : (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) ≤ -t + t * delta1 := by
          linarith
        have hmXge : -D ≤ mX := by linarith [hmX, hDlow.1]
        have hts0 : -(t * s0) = -t + t * delta1 + D := by
          dsimp only [s0, b]
          field_simp [ht.ne']
          ring
        have : (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) - mX ≤ -(t * s0) := by
          linarith
        exact this
      exact MeasureTheory.measureReal_mono hinc
    have hClean' : μ.real {ω : Ω |
        (1 / (N : ℝ)) * (∑ i : Fin N, Xsec i ω) - mX ≤ -(t * s0)} ≤
        Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
      simpa only [Xsec, mX, D, b, delta1, s0, j0] using hClean
    exact le_trans hSecondTail hClean'
  let Bad : Set Ω := {ω : Ω |
    ¬ ((Finset.univ.filter (fun ij : Fin 2 × Fin N =>
      Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
      ≤ Nat.floor (2 * (N : ℝ) * eta))}
  have hBadZ : μ Bad = 0 := MeasureTheory.ae_iff.mp h_corrupt
  have hBadReal : μ.real Bad = 0 := by
    simp [MeasureTheory.Measure.real, hBadZ]
  have hSsub : {ω : Ω | T ω ≤ -t} ⊆
      ((E1 ∩ E2)ᶜ ∪ (Good ∩ {ω : Ω | T ω ≤ -t})) ∪ Bad := by
    intro ω hω
    by_cases hE : ω ∈ E1 ∩ E2
    · by_cases hC : ((Finset.univ.filter (fun ij : Fin 2 × Fin N =>
          Yhat ij.1 ij.2 ω ≠ Y ij.1 ij.2 ω)).card
          ≤ Nat.floor (2 * (N : ℝ) * eta))
      · have hG : ω ∈ Good := hGood_of_event ω hE hC
        exact Or.inl (Or.inr ⟨hG, hω⟩)
      · exact Or.inr hC
    · exact Or.inl (Or.inl hE)
  have hMono : μ.real {ω : Ω | T ω ≤ -t} ≤
      μ.real (((E1 ∩ E2)ᶜ ∪ (Good ∩ {ω : Ω | T ω ≤ -t})) ∪ Bad) :=
    MeasureTheory.measureReal_mono hSsub
  have hUnion1 :
      μ.real (((E1 ∩ E2)ᶜ ∪ (Good ∩ {ω : Ω | T ω ≤ -t})) ∪ Bad) ≤
        μ.real ((E1 ∩ E2)ᶜ ∪ (Good ∩ {ω : Ω | T ω ≤ -t})) + μ.real Bad :=
    MeasureTheory.measureReal_union_le _ _
  have hUnion2 :
      μ.real ((E1 ∩ E2)ᶜ ∪ (Good ∩ {ω : Ω | T ω ≤ -t})) ≤
        μ.real (E1 ∩ E2)ᶜ + μ.real (Good ∩ {ω : Ω | T ω ≤ -t}) :=
    MeasureTheory.measureReal_union_le _ _
  have hExpPos : 0 < Real.exp (-(8 * A0 * (N : ℝ) * q)) := Real.exp_pos _
  have hE_tail' : μ.real (E1 ∩ E2)ᶜ ≤
      (5 / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    simpa only [E1, E2, htau_def, ell] using hE_tail
  have hFinal :
      μ.real {ω : Ω | T ω ≤ -t} ≤
        4 * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    linarith [hMono, hUnion1, hUnion2, hE_tail', hSecond, hBadReal, hExpPos]
  simpa only [T, alphaFn, betaFn, k1, k2] using hFinal
  /- @proof-region region.target-node.session.a1e7b8dc22d89740 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

