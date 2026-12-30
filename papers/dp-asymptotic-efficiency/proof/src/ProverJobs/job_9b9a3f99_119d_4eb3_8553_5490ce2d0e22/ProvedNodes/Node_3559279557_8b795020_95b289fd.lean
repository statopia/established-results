import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_2576609939_4288332a_5f6a1a51
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5f68bcf437a34eefb02c
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_4257b59a71e44a21b491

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
theorem finite_sample_partition_transfer_8b795020 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ} (n : ℕ)
    (P : Vec p → ProbabilityMeasure X) (theta0 : Vec p) (A : Set (Vec p))
    (psi : Vec p → Vec m) (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℝ) (hepsilon : 0 ≤ epsilon) (hdelta : delta ∈ Set.Ico (0 : ℝ) 1)
    (s r d : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (part : Efficiency41.PositivePartition (P theta0 : Measure X))
    (hRadius : ∀ theta : Vec p, theta ∈ A →
      let v : Vec m := psi theta - psi theta0
      (∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j)) ≤ (s * r) ^ 2)
    (hTV :
      let partF : PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.PositivePartition
          (P theta0 : Measure X) :=
        ⟨part.size, part.label, part.measurable_label, part.positive⟩
      ∀ theta : Vec p, theta ∈ A →
        PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.totalVariation
          (Measure.pi (fun _ : Fin n => (P theta : Measure X)))
          (Measure.pi (fun _ : Fin n =>
            PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
              partF (P theta : Measure X))) ≤ d),
    let Q : Vec p → ProbabilityMeasure (Fin part.size) :=
      fun theta : Vec p => (P theta).map part.measurable_label.aemeasurable
    let a_s : ℝ≥0∞ := ENNReal.ofReal ((s ^ 2)⁻¹)
    a_s * Efficiency41.minimaxRisk Q psi W n epsilon delta A ≤
      a_s * Efficiency41.minimaxRisk P psi W n epsilon delta A + ENNReal.ofReal (4 * r ^ 2 * d) := by
  /- @proof-region region.target-node.session.4fb32de5be34fd9a begin -/
  intro X _ _ p m n P theta0 A psi W hW epsilon delta hepsilon hdelta s r d hs hr hd part hRadius hTV
  let Q : Vec p → ProbabilityMeasure (Fin part.size) :=
    fun theta => (P theta).map part.measurable_label.aemeasurable
  let a : ℝ≥0∞ := ENNReal.ofReal ((s ^ 2)⁻¹)
  let B : ℝ := 4 * (s * r) ^ 2
  let E : ℝ≥0∞ := ENNReal.ofReal (B * d)
  change a * minimaxRisk Q psi W n epsilon delta A ≤
    a * minimaxRisk P psi W n epsilon delta A + ENNReal.ofReal (4 * r ^ 2 * d)
  have hscale : a * E = ENNReal.ofReal (4 * r ^ 2 * d) := by
    dsimp [a, E, B]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)]
    congr 1
    field_simp [ne_of_gt hs]
    <;> ring
  suffices hTransfer : minimaxRisk Q psi W n epsilon delta A ≤
      minimaxRisk P psi W n epsilon delta A + E by
    calc
      _ ≤ a * (minimaxRisk P psi W n epsilon delta A + E) := mul_le_mul_left' hTransfer a
      _ = _ := by rw [mul_add, hscale]
  unfold Efficiency41.minimaxRisk
  rw [ENNReal.iInf_add]
  refine le_iInf fun M => ?_
  suffices hRule : ∃ N : {N : Kernel (Fin n → Fin part.size) (Vec m) // Private epsilon delta N},
      ∀ theta : {theta : Vec p // theta ∈ A},
        risk Q psi W N.val theta.val ≤ risk P psi W M.val theta.val + E by
    obtain ⟨N, hN⟩ := hRule
    refine (iInf_le _ N).trans (iSup_le fun theta => (hN theta).trans ?_)
    exact add_le_add_left (le_iSup (fun theta : {theta : Vec p // theta ∈ A} =>
      risk P psi W M.val theta.val) theta) E
  obtain ⟨T, hT, hclip⟩ := quadratic_loss_measurable_clipping_4288332a
    W hW (psi theta0) (s * r) (mul_nonneg hs.le hr)
  letI : IsMarkovKernel M.val := M.property.1
  let K := M.val.map T
  have hK : Efficiency41.Private epsilon delta K := by
    refine ⟨Kernel.IsMarkovKernel.map M.val hT, ?_⟩
    intro x y U hxy hU
    change (M.val.map T) x U ≤ _ * (M.val.map T) y U + _
    rw [Kernel.map_apply' _ hT x hU, Kernel.map_apply' _ hT y hU]
    exact M.property.2 x y (T ⁻¹' U) hxy (hT hU)
  let partR : PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.PositivePartition
      (P theta0 : Measure X) := ⟨part.size, part.label, part.measurable_label, part.positive⟩
  let partF : PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.PositivePartition
      (P theta0 : Measure X) := ⟨part.size, part.label, part.measurable_label, part.positive⟩
  have hReconstruct := PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.paper_dc9d6285b4f9460abe55e5ced7d0b4b4
    (P theta0) partR epsilon delta hepsilon hdelta K hK
  let N := K.comp (PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.reconstructionKernel partR n)
  have hfrozen (mu : Measure X) :
      PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.frozenPartitionLaw partR mu =
        PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw partF mu := by
    unfold PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.frozenPartitionLaw
    rw [Measure.sum_fintype]
    rfl
  refine ⟨⟨N, hReconstruct.1⟩, ?_⟩
  intro theta
  let mu : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => (P theta.val : Measure X))
  let nu : Measure (Fin n → X) := Measure.pi (fun _ : Fin n =>
    PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
      partF (P theta.val : Measure X))
  let eta : Measure (Fin n → Fin part.size) := Measure.pi (fun _ : Fin n => (Q theta.val : Measure (Fin part.size)))
  have hOut : eta.bind N = nu.bind K := by
    have h := hReconstruct.2 (P theta.val)
    rw [hfrozen] at h
    have hQ : (Q theta.val : Measure (Fin part.size)) = Measure.map partR.label (P theta.val : Measure X) :=
      ProbabilityMeasure.toMeasure_map _ _
    simpa only [eta, nu, hQ, N] using h
  let L := fun z : Vec m => Efficiency41.loss W z (psi theta.val)
  have hL : Measurable L := by
    unfold L Efficiency41.loss
    fun_prop
  let f : (Fin n → X) → ℝ≥0∞ := fun x => ∫⁻ z, L z ∂(K x)
  have hRisk : risk Q psi W N theta.val = ∫⁻ x, f x ∂nu := by
    unfold risk
    change (∫⁻ x, ∫⁻ z, L z ∂(N x) ∂eta) = _
    rw [← Measure.lintegral_bind N.measurable.aemeasurable hL.aemeasurable, hOut,
      Measure.lintegral_bind K.measurable.aemeasurable hL.aemeasurable]
  have hInner (x : Fin n → X) : f x = ∫⁻ z, L (T z) ∂(M.val x) := by
    dsimp only [f, K]
    rw [Kernel.map_apply _ hT, lintegral_map hL hT]
  have hB : ∀ x, f x ≤ ENNReal.ofReal B := by
    intro x
    rw [hInner]
    calc
      _ ≤ ∫⁻ _ : Vec m, ENNReal.ofReal B ∂(M.val x) :=
        lintegral_mono fun z => (hclip (psi theta.val) (hRadius theta.val theta.property) z).2
      _ = _ := by rw [lintegral_const]; simp
  have hOrig : (∫⁻ x, f x ∂mu) ≤ risk P psi W M.val theta.val := by
    apply lintegral_mono
    intro x
    rw [hInner]
    exact lintegral_mono fun z => (hclip (psi theta.val) (hRadius theta.val theta.property) z).1
  rw [hRisk]
  suffices hTVRisk : (∫⁻ x, f x ∂nu) ≤ (∫⁻ x, f x ∂mu) + E by
    exact hTVRisk.trans (add_le_add_left hOrig E)
  have hfm : Measurable f := (Measure.measurable_lintegral hL).comp K.measurable
  let g : (Fin n → X) → ℝ := fun x => (f x).toReal
  have hgm : Measurable g := hfm.ennreal_toReal
  have hg0 (x : Fin n → X) : 0 ≤ g x := by dsimp [g]; positivity
  have hgB (x : Fin n → X) : g x ≤ B := by
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have h := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by simp) (hB x)) (by simp)).2 (hB x)
    simpa [g, hB0] using h
  have hfg (x : Fin n → X) : ENNReal.ofReal (g x) = f x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (hB x))
  have hnu : IsProbabilityMeasure nu := by
    let C : Fin part.size → Set X := fun j => part.label ⁻¹' {j}
    have hC (j : Fin part.size) : MeasurableSet (C j) :=
      (MeasurableSet.singleton j).preimage part.measurable_label
    have hdisj : Pairwise (Function.onFun Disjoint C) := by
      intro i j hij
      change Disjoint (C i) (C j)
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hi : part.label x = i := by simpa [C] using hxi
      have hj : part.label x = j := by simpa [C] using hxj
      exact hij (hi.symm.trans hj)
    have hunion : (⋃ j, C j) = Set.univ := by
      ext x
      simp [C]
    have hcond (j : Fin part.size) : IsProbabilityMeasure (cond (P theta0 : Measure X) (C j)) := by
      apply cond_isProbabilityMeasure
      intro hj
      have hp := part.positive j
      change 0 < (P theta0 : Measure X).real (C j) at hp
      simp [measureReal_def, hj] at hp
    have hsingle : IsProbabilityMeasure
        (PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.frozenLaw
          partF (P theta.val : Measure X)) := by
      constructor
      change (∑ j : Fin part.size, (P theta.val : Measure X) (C j) • cond (P theta0 : Measure X) (C j)) Set.univ = 1
      rw [Measure.finset_sum_apply]
      simp only [Measure.smul_apply]
      have hc (j : Fin part.size) : cond (P theta0 : Measure X) (C j) Set.univ = 1 :=
        @IsProbabilityMeasure.measure_univ _ _ _ (hcond j)
      simp only [hc, smul_eq_mul, mul_one]
      have hu := measure_iUnion (μ := (P theta.val : Measure X)) hdisj hC
      rw [hunion, tsum_fintype, IsProbabilityMeasure.measure_univ] at hu
      exact hu.symm
    letI := hsingle
    dsimp only [nu]
    infer_instance
  letI : IsProbabilityMeasure nu := hnu
  have hEvent (U : Set (Fin n → X)) (hU : MeasurableSet U) : nu U ≤ mu U + ENNReal.ofReal d := by
    have hTV' := hTV theta.val theta.property
    change PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison.totalVariation mu nu ≤ d at hTV'
    have hbounded : BddAbove (Set.range (fun S : {S : Set (Fin n → X) // MeasurableSet S} =>
        |mu.real S.val - nu.real S.val|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨S, rfl⟩
      have h1 : mu.real S.val ≤ 1 := measureReal_le_one
      have h2 : nu.real S.val ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ mu.real S.val := measureReal_nonneg
      have h4 : 0 ≤ nu.real S.val := measureReal_nonneg
      rw [abs_le]
      constructor <;> linarith
    have hbound : |mu.real U - nu.real U| ≤ d :=
      (le_ciSup hbounded ⟨U, hU⟩).trans hTV'
    have hle : nu.real U ≤ mu.real U + d := by
      linarith [neg_le_abs (mu.real U - nu.real U)]
    have h1 : ENNReal.ofReal (mu.real U) = mu U := ENNReal.ofReal_toReal (measure_lt_top _ _).ne
    have h2 : ENNReal.ofReal (nu.real U) = nu U := ENNReal.ofReal_toReal (measure_lt_top _ _).ne
    have h := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_add measureReal_nonneg hd, h1, h2] at h
    exact h
  have hLayer (lam : Measure (Fin n → X)) :
      (∫⁻ x, f x ∂lam) = ∫⁻ t in Set.Ioc 0 B, lam {x | t < g x} := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂lam := lintegral_congr fun x => (hfg x).symm
      _ = ∫⁻ t in Set.Ioi 0, lam {x | t < g x} :=
        lintegral_eq_lintegral_meas_lt lam (Eventually.of_forall hg0) hgm.aemeasurable
      _ = _ := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ Set.Ioc 0 B
        · have ht' : t ∈ Set.Ioi (0 : ℝ) := ht.1
          simp [ht, ht']
        · by_cases ht' : t ∈ Set.Ioi (0 : ℝ)
          · have hBt : B ≤ t := le_of_lt (lt_of_not_ge fun h => ht ⟨ht', h⟩)
            have hempty : {x | t < g x} = ∅ := by
              ext x
              simp [not_lt_of_ge ((hgB x).trans hBt)]
            simp [ht, ht', hempty]
          · simp [ht, ht']
  rw [hLayer nu, hLayer mu]
  have hmono : Antitone (fun t : ℝ => mu {x | t < g x}) := by
    intro u v huv
    exact measure_mono fun x hx => lt_of_le_of_lt huv hx
  calc
    _ ≤ ∫⁻ t in Set.Ioc 0 B, mu {x | t < g x} + ENNReal.ofReal d :=
      lintegral_mono fun t => hEvent _ (measurableSet_lt measurable_const hgm)
    _ = _ := by
      rw [lintegral_add_left hmono.measurable, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Ioc, sub_zero]
      congr 1
      rw [mul_comm, ← ENNReal.ofReal_mul (by dsimp [B]; positivity : 0 ≤ B)]
  /- @proof-region region.target-node.session.4fb32de5be34fd9a end -/

end Statlib.Imported

