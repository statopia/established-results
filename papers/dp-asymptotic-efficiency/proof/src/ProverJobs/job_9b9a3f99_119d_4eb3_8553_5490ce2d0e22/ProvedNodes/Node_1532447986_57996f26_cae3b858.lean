import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1367646876_01390ce1_b98a87b9
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_3559279557_8b795020_95b289fd
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5f68bcf437a34eefb02c
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_4257b59a71e44a21b491
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_c5c27479009a41bd88b2
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5b9be9ff3e294584a0ce

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22





open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem transition_fixed_lower_57996f26 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ≥0∞) (hlamPos : 0 < lam) (hlamFinite : lam < ⊤)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 < R),
    let P0 : Measure X := (P theta0 : Measure X)
    let scale : ℕ → ℝ := sigma epsilon delta
    let q : Vec p → ℝ := qZero P0 score
    (⨅ part : PositivePartition P0, partitionBenchmark part score J W kappa lam.toReal R) ≤
      Filter.liminf (fun n : ℕ =>
        ENNReal.ofReal ((scale n ^ 2)⁻¹) *
          Efficiency41.minimaxRisk P psi W n (epsilon n) (delta n)
            (neighborhood theta0 q (scale n) R)) atTop := by
  /- @proof-region region.target-node.session.b3e5ba5828d949cc begin -/
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2
    hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa lam hlamPos
    hlamFinite hgamma htau hkappaLimit hlambdaLimit R hR
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let H : Set (Vec p) := {h | qZero P0 score h ≤ R}
  obtain ⟨_, _, _, hcenter, _, hnorm, hcompact⟩ :=
    first_order_dqm_01390ce1 Theta hopen theta0 hzero P mu density hdensity score hscore
      hscoreL2 hdqm hFisher
  have hHcompact : IsCompact H := hcompact R hR.le
  have hHne : H.Nonempty := by
    refine ⟨0, ?_⟩
    change qZero P0 score 0 ≤ R
    simpa [qZero, scoreEval] using hR.le
  obtain ⟨parts, _, happrox, _, _, _, _⟩ :=
    PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.paper_156c0183d48647038cb71783d616c931
      Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  obtain ⟨C, hC, hfreeze⟩ :=
    PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.paper_b8373908d6d64bf085b2d496ff7601b0
      theta0 (P theta0) score hscore hscoreL2 hFisher lam hlamPos hlamFinite
  obtain ⟨hcatderiv, htv⟩ := hfreeze Theta hopen hzero P rfl mu density hdensity hdqm
    epsilon delta hprivacy kappa hkappa hgamma htau hkappaLimit hlambdaLimit
  let partFreeze (part : PositivePartition P0) :
      PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.PositivePartition P0 :=
    ⟨part.size, part.label, part.measurable_label, part.positive⟩
  let partApprox (j : ℕ) : PositivePartition P0 :=
    ⟨(parts j).size, (parts j).label, (parts j).measurable_label, (parts j).positive⟩
  let Q (part : PositivePartition P0) (θ : Vec p) : ProbabilityMeasure (Fin part.size) :=
    (P θ).map part.measurable_label.aemeasurable
  have hQcells (part : PositivePartition P0) (θ : Vec p) (i : Fin part.size) :
      (Q part θ : Measure (Fin part.size)) {i} =
        (P θ : Measure X) (part.label ⁻¹' {i}) := by
    change Measure.map part.label (P θ : Measure X) {i} = _
    exact Measure.map_apply part.measurable_label (MeasurableSet.singleton i)
  let s := sigma epsilon delta
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht : Tendsto (fun n : ℕ => (tau epsilon delta n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htau
    have hu : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simpa [inv_pow] using hn.add (ht.pow 2)
    simpa [s, sigma] using Real.continuous_sqrt.continuousAt.tendsto.comp hu
  have hspos {n : ℕ} (hn : 0 < n) : 0 < s n := by
    apply Real.sqrt_pos_of_pos
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by exact_mod_cast hn)) (by positivity)
  obtain ⟨c, _, hc, _, hnorm⟩ := hnorm
  let b : ℝ := R / c
  have hb : 0 < b := div_pos hR hc
  have hHbound : ∀ h ∈ H, ‖h‖ ≤ b := by
    intro h hh
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using (hnorm h).1.trans hh)
  have hderiv := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hJ.hasFDerivAt (hopen.mem_nhds hzero))
  obtain ⟨a, ha, herr⟩ := Metric.eventually_nhds_iff.mp (hderiv.bound zero_lt_one)
  have hsnear : ∀ᶠ n in atTop, s n < a / b := hs0.eventually_lt_const (div_pos ha hb)
  let K : ℝ := ∑ i : Fin m, ∑ j : Fin m, |W i j|
  let r : ℝ := Real.sqrt K * ((1 + ‖J‖) * b)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hquad (v : Vec m) :
      (∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j)) ≤ K * ‖v‖ ^ 2 := by
    simp only [K, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hj : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    calc
      v i * (W i j * v j) ≤ |v i * (W i j * v j)| := le_abs_self _
      _ = |v i| * |v j| * |W i j| := by simp only [abs_mul]; ring
      _ ≤ ‖v‖ ^ 2 * |W i j| := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |W i j| * ‖v‖ ^ 2 := mul_comm _ _
  let A (n : ℕ) : Set (Vec p) := neighborhood theta0 (qZero P0 score) (s n) R
  have hrad : ∀ᶠ n in atTop, ∀ θ ∈ A n,
      let v := psi θ - psi theta0
      (∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j)) ≤ (s n * r) ^ 2 := by
    filter_upwards [hsnear, eventually_gt_atTop (0 : ℕ)] with n hnear hn
    rintro θ ⟨h, hh, rfl⟩
    let t : Vec p := s n • h
    have ht : ‖t‖ ≤ s n * b := by
      rw [show t = s n • h from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (hspos hn)]
      exact mul_le_mul_of_nonneg_left (hHbound h hh) (hspos hn).le
    have hta : dist t 0 < a := by
      rw [dist_zero_right]
      exact ht.trans_lt ((lt_div_iff₀ hb).1 hnear)
    have he := herr hta
    let v : Vec m := psi (theta0 + t) - psi theta0
    have hv : ‖v‖ ≤ s n * ((1 + ‖J‖) * b) := calc
      ‖v‖ = ‖(v - J t) + J t‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - J t‖ + ‖J t‖ := norm_add_le _ _
      _ ≤ 1 * ‖t‖ + ‖J‖ * ‖t‖ := add_le_add he (J.le_opNorm t)
      _ = (1 + ‖J‖) * ‖t‖ := by ring
      _ ≤ (1 + ‖J‖) * (s n * b) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
    change (∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j)) ≤ _
    calc
      _ ≤ K * ‖v‖ ^ 2 := hquad v
      _ ≤ K * (s n * ((1 + ‖J‖) * b)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) hK
      _ = (s n * r) ^ 2 := by
        dsimp [r]
        simp only [mul_pow, Real.sq_sqrt hK]
        ring
  let D (n : ℕ) := ENNReal.ofReal ((s n ^ 2)⁻¹) *
    Efficiency41.minimaxRisk P psi W n (epsilon n) (delta n) (A n)
  let Dcat (part : PositivePartition P0) (n : ℕ) := ENNReal.ofReal ((s n ^ 2)⁻¹) *
    Efficiency41.minimaxRisk (Q part) psi W n (epsilon n) (delta n) (A n)
  have htransfer (part : PositivePartition P0) (d : ℝ) (hd : 0 ≤ d)
      (hbound : ∀ᶠ n in atTop, ∀ θ ∈ A n,
        PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.totalVariation
          (Measure.pi (fun _ : Fin n => (P θ : Measure X)))
          (Measure.pi (fun _ : Fin n =>
            PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
              (partFreeze part) (P θ : Measure X))) ≤ d) :
      ∀ᶠ n in atTop, Dcat part n ≤ D n + ENNReal.ofReal (4 * r ^ 2 * d) := by
    filter_upwards [hrad, hbound, eventually_gt_atTop (0 : ℕ)] with n hrad' hbound' hn
    exact finite_sample_partition_transfer_8b795020 n P theta0 (A n) psi W hW
      (epsilon n) (delta n) (hprivacy n hn).1 (hprivacy n hn).2
      (s n) r d (hspos hn) hr hd part hrad' hbound'
  have hcategorical (part : PositivePartition P0) :
      partitionBenchmark part score J W kappa lam.toReal R ≤ liminf (Dcat part) atTop := by
    let B := PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.categoricalDerivative
      (partFreeze part) score
    have hpi (i : Fin part.size) :
        (PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.cellVector
          (Q part theta0)) i = cellProb part i := by
      change ((Q part theta0 : Measure (Fin part.size)) {i}).toReal = _
      rw [hQcells]
      rfl
    have hB (h : Vec p) (i : Fin part.size) : B h i = cellShift part score h i := by
      unfold B PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.categoricalDerivative
      change ((Matrix.toEuclideanLin _) h).ofLp i = _
      rw [Matrix.toEuclideanLin_apply]
      change (∑ j : Fin p, (∫ x in part.label ⁻¹' {i}, score x j ∂P0) * h j) =
        ∫ x in part.label ⁻¹' {i}, ∑ j : Fin p, h j * score x j ∂P0
      rw [integral_finset_sum]
      · simp only [integral_const_mul, mul_comm]
      · intro j _
        have hj : Integrable (fun x => score x j) P0 :=
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin p => ℝ) j).integrable_comp
            (hscoreL2.integrable (by norm_num))
        exact (hj.restrict).const_mul (h j)
    have hBderiv : HasFDerivWithinAt (fun θ =>
        PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.cellVector
          (Q part θ)) B Theta theta0 := by
      have hF := (hcatderiv (partFreeze part)).2.2.2
      convert hF using 1
      unfold PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.categoricalProb
      funext θ
      apply (EuclideanSpace.equiv (Fin part.size) ℝ).injective
      funext i
      change ((Q part θ : Measure (Fin part.size)) {i}).toReal =
        (PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
          (partFreeze part) (P θ : Measure X)).real (part.label ⁻¹' {i})
      rw [hQcells, measureReal_def]
      congr 1
      unfold PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
      let S (j : Fin part.size) := part.label ⁻¹' {j}
      have hS (j : Fin part.size) : MeasurableSet (S j) :=
        part.measurable_label (MeasurableSet.singleton j)
      change (P θ : Measure X) (S i) =
        (∑ j : Fin part.size, (P θ : Measure X) (S j) • ProbabilityTheory.cond P0 (S j)) (S i)
      rw [Measure.finset_sum_apply, Finset.sum_eq_single i]
      · rw [Measure.smul_apply, ProbabilityTheory.cond_apply (hS i), Set.inter_self]
        have hp := ENNReal.toReal_pos_iff.mp (part.positive i)
        rw [show (P0 (S i))⁻¹ * P0 (S i) = 1 from
          ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne, smul_eq_mul, mul_one]
      · intro j _ hji
        have hempty : S j ∩ S i = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, S, Set.mem_preimage, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
          rintro ⟨hxj, hxi⟩
          exact hji (hxj.symm.trans hxi)
        rw [Measure.smul_apply, ProbabilityTheory.cond_apply (hS j), hempty]
        simp
      · simp
    have hcl := PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.paper_32062f97ac0b476fa42a9d5b7bfcc463
      Theta hopen theta0 hzero (Q part) (fun i => (hpi i).symm ▸ part.positive i) B hBderiv
      psi J hJ H hHne hHcompact W hW epsilon delta hprivacy kappa hkappa lam hlamFinite
      hgamma htau hkappaLimit hlambdaLimit
    convert hcl using 1
    · unfold partitionBenchmark PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.categoricalBenchmark
      have hg (h : Vec p) : gaussianCount part score lam.toReal h =
          PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.gaussianCount
            (PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.cellVector
              (Q part theta0)) B lam.toReal h := by
        unfold gaussianCount PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound.gaussianCount
        dsimp only
        have hnn (j : Fin part.size) : (cellProb part j).toNNReal =
            ⟨cellProb part j, (part.positive j).le⟩ := Real.toNNReal_of_nonneg _
        simp only [hpi, hnn]
        congr 2
        funext u i
        rw [hB h i]
      simp only [hg]
      rfl
  let TV (part : PositivePartition P0) (n : ℕ) (θ : Vec p) : ℝ :=
    PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.totalVariation
      (Measure.pi (fun _ : Fin n => (P θ : Measure X)))
      (Measure.pi (fun _ : Fin n =>
        PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
          (partFreeze part) (P θ : Measure X)))
  let err (part : PositivePartition P0) := C R * (eLpNorm
    (fun x => score x - PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenScore
      (partFreeze part) score x) 2 P0).toReal
  have herr0 (part : PositivePartition P0) : 0 ≤ err part := mul_nonneg (hC R hR.le) ENNReal.toReal_nonneg
  let V (part : PositivePartition P0) (n : ℕ) := ⨆ h : H, TV part n (theta0 + s n • h.val)
  have hV (part : PositivePartition P0) : limsup (V part) atTop ≤ err part :=
    htv R hR.le (partFreeze part)
  have hTVle (part : PositivePartition P0) (n : ℕ) (θ : Vec p) : TV part n θ ≤ 1 := by
    let ν := PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
      (partFreeze part) (P θ : Measure X)
    haveI : IsProbabilityMeasure ν := by
      rw [isProbabilityMeasure_iff]
      let S (j : Fin part.size) := part.label ⁻¹' {j}
      have hS (j : Fin part.size) : MeasurableSet (S j) :=
        part.measurable_label (MeasurableSet.singleton j)
      have hdisj : Pairwise (Function.onFun Disjoint S) := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro x hi hj
        exact hij ((show part.label x = i from hi).symm.trans (show part.label x = j from hj))
      have hunion : (⋃ j, S j) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨part.label x, rfl⟩
      change (∑ j : Fin part.size, (P θ : Measure X) (S j) • ProbabilityTheory.cond P0 (S j)) Set.univ = 1
      rw [Measure.finset_sum_apply]
      simp only [Measure.smul_apply, ProbabilityTheory.cond_apply (hS _), Set.inter_univ, smul_eq_mul]
      have hcell (j : Fin part.size) : (P0 (S j))⁻¹ * P0 (S j) = 1 := by
        have hp := ENNReal.toReal_pos_iff.mp (part.positive j)
        exact ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne
      simp only [hcell, mul_one]
      have he := measure_iUnion (μ := (P θ : Measure X)) hdisj hS
      rw [hunion, IsProbabilityMeasure.measure_univ, tsum_fintype] at he
      exact he.symm
    let μn := Measure.pi (fun _ : Fin n => (P θ : Measure X))
    let νn := Measure.pi (fun _ : Fin n => ν)
    have hprob (μ : Measure (Fin n → X)) [IsProbabilityMeasure μ]
        (E : Set (Fin n → X)) : μ.real E ≤ 1 := by
      have hh := measureReal_mono (μ := μ) (Set.subset_univ E) (measure_ne_top μ Set.univ)
      simpa [measureReal_def, IsProbabilityMeasure.measure_univ] using hh
    unfold TV PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.totalVariation
    apply ciSup_le
    intro E
    change |μn.real E.val - νn.real E.val| ≤ 1
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μn) (s := E.val), hprob νn E.val],
      by linarith [measureReal_nonneg (μ := νn) (s := E.val), hprob μn E.val]⟩
  haveI : Nonempty H := ⟨⟨0, by simpa [H, qZero, scoreEval] using hR.le⟩⟩
  have hVle (part : PositivePartition P0) (n : ℕ) : V part n ≤ 1 :=
    ciSup_le fun h => hTVle part n (theta0 + s n • h.val)
  have hsmall (part : PositivePartition P0) (d : ℝ) (hd : err part < d) :
      ∀ᶠ n in atTop, ∀ θ ∈ A n, TV part n θ ≤ d := by
    have ht := eventually_lt_of_limsup_lt ((hV part).trans_lt hd)
      (isBoundedUnder_of ⟨1, hVle part⟩)
    filter_upwards [ht] with n hn
    rintro θ ⟨h, hh, rfl⟩
    exact (le_ciSup ⟨1, by rintro x ⟨h', rfl⟩; exact hTVle part n _⟩ (⟨h, hh⟩ : H)).trans hn.le
  have hadd (e : ℝ≥0∞) : liminf (fun n => D n + e) atTop = liminf D atTop + e := by
    simp only [liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
    congr 1
    funext k
    rw [add_comm, ENNReal.add_iInf]
    congr 1
    funext n
    rw [ENNReal.add_iInf]
    simp only [add_comm e]
  have hminimum (part : PositivePartition P0) (d : ℝ) (hd : err part < d) :
      (⨅ part : PositivePartition P0, partitionBenchmark part score J W kappa lam.toReal R) ≤
        liminf D atTop + ENNReal.ofReal (4 * r ^ 2 * d) := by
    have hf := htransfer part d ((herr0 part).trans hd.le) (hsmall part d hd)
    calc
      _ ≤ partitionBenchmark part score J W kappa lam.toReal R := iInf_le _ part
      _ ≤ liminf (Dcat part) atTop := hcategorical part
      _ ≤ liminf (fun n => D n + ENNReal.ofReal (4 * r ^ 2 * d)) atTop := liminf_le_liminf hf
      _ = _ := hadd _
  have hscoreEq (j : ℕ) :
      PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenScore
        (partFreeze (partApprox j)) score =ᶠ[ae P0]
      PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionScore
        (parts j) score := by
    unfold PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionScore
    let l := (partApprox j).label
    let S (i : Fin (partApprox j).size) := l ⁻¹' {i}
    let u (i : Fin (partApprox j).size) : Vec p := (P0.real (S i))⁻¹ • ∫ x in S i, score x ∂P0
    let g := u ∘ l
    have hl : Measurable l := (partApprox j).measurable_label
    have hm : MeasurableSpace.comap l inferInstance ≤ (inferInstance : MeasurableSpace X) := hl.comap_le
    have hg' : Measurable[MeasurableSpace.comap l inferInstance] g := by
      intro E hE
      exact MeasurableSpace.measurableSet_comap.mpr ⟨u ⁻¹' E, Measurable.of_discrete hE, rfl⟩
    have hg : Measurable g := (show Measurable u from Measurable.of_discrete).comp hl
    have hgint : Integrable g P0 := by
      apply Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable (∑ i, ‖u i‖)
      exact Eventually.of_forall fun x => Finset.single_le_sum (fun i _ => norm_nonneg (u i)) (Finset.mem_univ (l x))
    change g =ᶠ[ae P0] P0[score|MeasurableSpace.comap l inferInstance]
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (hscoreL2.integrable (by norm_num))
    · exact fun E hE hfin => hgint.restrict
    · intro E hE _
      obtain ⟨F, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      let T (i : Fin (partApprox j).size) := S i ∩ l ⁻¹' F
      have hT (i : Fin (partApprox j).size) : MeasurableSet (T i) :=
        (hl (MeasurableSet.singleton i)).inter (hl MeasurableSet.of_discrete)
      have hdisj : Pairwise (Function.onFun Disjoint T) := by
        intro i k hik
        apply Set.disjoint_left.mpr
        intro x hi hk
        exact hik ((show l x = i from hi.1).symm.trans (show l x = k from hk.1))
      have hcover : (⋃ i, T i) = l ⁻¹' F := by
        ext x
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ => hi.2, fun hx => ⟨l x, rfl, hx⟩⟩
      rw [← hcover, integral_iUnion_fintype hT hdisj (fun _ => hgint.restrict),
        integral_iUnion_fintype hT hdisj (fun _ => (hscoreL2.integrable (by norm_num)).restrict)]
      apply Finset.sum_congr rfl
      intro i _
      have hEq : Set.EqOn g (fun _ => u i) (T i) := by
        intro x hx
        change u (l x) = u i
        rw [show l x = i from hx.1]
      rw [setIntegral_congr_fun (hT i) hEq, setIntegral_const]
      by_cases hi : i ∈ F
      · have hti : T i = S i := by
          ext x
          refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
          change l x ∈ F
          rwa [show l x = i from hx]
        rw [hti]
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ((partApprox j).positive i)), one_smul]
      · have hti : T i = ∅ := by
          ext x
          exact ⟨fun hx => (hi ((show l x = i from hx.1) ▸ hx.2)).elim, fun hx => hx.elim⟩
        rw [hti]
        simp
    · exact hg'.stronglyMeasurable.aestronglyMeasurable
  have herror : Tendsto (fun j => err (partApprox j)) atTop (𝓝 0) := by
    have hnorm' (j : ℕ) : eLpNorm (fun x => score x -
        PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenScore
          (partFreeze (partApprox j)) score x) 2 P0 = eLpNorm (fun x =>
        PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionScore
          (parts j) score x - score x) 2 P0 := by
      rw [← eLpNorm_neg]
      apply eLpNorm_congr_ae
      filter_upwards [hscoreEq j] with x hx
      simp [hx, neg_sub]
    have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp happrox
    have hconst : Tendsto (fun _ : ℕ => C R) atTop (𝓝 (C R)) := tendsto_const_nhds
    simpa [err, hnorm', Function.comp_def] using hconst.mul ht
  let d (j : ℕ) := err (partApprox j) + (j + 1 : ℝ)⁻¹
  have hd : Tendsto d atTop (𝓝 0) := by
    have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      filter_upwards [(tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) a] with j hj
      exact hj.trans (by simp)
    simpa [d] using herror.add (tendsto_inv_atTop_zero.comp hnat)
  have hlim : Tendsto (fun j => liminf D atTop + ENNReal.ofReal (4 * r ^ 2 * d j))
      atTop (𝓝 (liminf D atTop)) := by
    have hconst : Tendsto (fun _ : ℕ => 4 * r ^ 2) atTop (𝓝 (4 * r ^ 2)) := tendsto_const_nhds
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hconst.mul hd)
    have hbase : Tendsto (fun _ : ℕ => liminf D atTop) atTop (𝓝 (liminf D atTop)) :=
      tendsto_const_nhds
    simpa [Function.comp_def] using hbase.add ht
  change (⨅ part : PositivePartition P0, partitionBenchmark part score J W kappa lam.toReal R) ≤ liminf D atTop
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro j
  exact hminimum (partApprox j) (d j) (lt_add_of_pos_right _ (by positivity))
  /- @proof-region region.target-node.session.b3e5ba5828d949cc end -/

end Statlib.Imported

