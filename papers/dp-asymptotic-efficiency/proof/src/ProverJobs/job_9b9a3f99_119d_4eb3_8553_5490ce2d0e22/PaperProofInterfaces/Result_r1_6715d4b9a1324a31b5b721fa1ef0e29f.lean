import Lean
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Vocabulary
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.ProvedNodes
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Base
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Metrizable.Uniformity

namespace PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk

lemma paper_6e478283300c415086ecbcc48828fabe
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hL1 : L1Regularity mu (P theta0 : Measure X) density Theta theta0 score)
    (S : Vec p → TangentSpace (P theta0 : Measure X))
    (hS : ∀ h : Vec p, ((S h).val : X → ℝ) =ᵐ[(P theta0 : Measure X)] scoreEval score h)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 0))
    (Kbar : Kernel (TangentSpace (P theta0 : Measure X)) (CompactOutput m))
    [IsMarkovKernel Kbar]
    (nu : ℕ → Vec p → ProbabilityMeasure (Vec m)) (w : ℕ → Vec p → Vec m)
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hweak : ∀ h : Vec p,
      Tendsto (fun j : ℕ => compactifyLaw (nu j h)) atTop (𝓝 (outputLaw Kbar (S h))))
    (hcenter : ∀ h : Vec p, Tendsto (fun j : ℕ => w j h) atTop (𝓝 (J h)))
    (hrisk : ∀ h : Vec p,
      limsup (fun j : ℕ => ∫⁻ z : Vec m, loss W z (w j h) ∂(nu j h : Measure (Vec m)))
        atTop ≤ L) :
    ∀ h : Vec p,
      Kbar (S h) ({OnePoint.infty} : Set (CompactOutput m)) = 0 ∧
      (∫⁻ z : Vec m, loss W z (J h) ∂(finitePart (Kbar (S h)))) ≤ L
:= by
  /- @proof-region region.root.eabf9d98cafb begin -/
  intro h
  let ell : CompactOutput m → ℝ≥0∞ := fun x =>
    match x with
    | OnePoint.some z => loss W z (J h)
    | OnePoint.infty => ⊤
  have hlsc : LowerSemicontinuous ell := compactified_quadratic_loss_lsc_fcd9c0c6 W hW (J h)
  have hrecenter := recenter_quadratic_risk_66ac71f5 W hW (fun j => nu j h)
    (fun j => w j h) (J h) (hcenter h) L hL (hrisk h)
  have hemb : MeasurableEmbedding (OnePoint.some : Vec m → CompactOutput m) := by
    exact OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hpush (j : ℕ) :
      (∫⁻ x, ell x ∂(compactifyLaw (nu j h) : Measure (CompactOutput m))) =
        ∫⁻ z, loss W z (J h) ∂(nu j h : Measure (Vec m)) := by
    rw [compactifyLaw, ProbabilityMeasure.toMeasure_map, hemb.lintegral_map]
  have hbound : (∫⁻ x, ell x ∂Kbar (S h)) ≤ L := by
    letI : TopologicalSpace.MetrizableSpace (CompactOutput m) :=
      (onePointEquivSphereOfFinrankEq (V := Vec m) (ι := Fin (m + 1))
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).isEmbedding.metrizableSpace
    letI : MetricSpace (CompactOutput m) := TopologicalSpace.metrizableSpaceMetric _
    let f : CompactOutput m → EReal := fun x => (ell x : EReal)
    have hf : LowerSemicontinuous f := by
      intro x
      change LowerSemicontinuousAt f x
      rw [lowerSemicontinuousAt_iff]
      intro y hy
      by_cases hy0 : 0 ≤ y
      · have he : (y.toENNReal : EReal) = y := EReal.coe_toENNReal hy0
        have hy' : y.toENNReal < ell x := by
          apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
          rw [he]
          exact hy
        filter_upwards [(lowerSemicontinuousAt_iff.mp (hlsc x)) _ hy'] with z hz
        change y < (ell z : EReal)
        rw [← he]
        exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hz
      · exact Eventually.of_forall (fun z => (lt_of_not_ge hy0).trans_le (EReal.coe_ennreal_nonneg _))
    have hnonneg (x : CompactOutput m) : ((0 : ℝ) : EReal) ≤ f x := by
      simpa only [EReal.coe_zero] using EReal.coe_ennreal_nonneg (ell x)
    have hp := statopia_math_node_2934606964_721de76e _ _ (hweak h) f hf 0 hnonneg
    dsimp only at hp
    simp only [f, EReal.coe_zero, sub_zero, EReal.toENNReal_coe, zero_add, hpush] at hp
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    apply hp.trans
    apply liminf_le_of_le
    · use (0 : EReal)
      change ∀ᶠ j : ℕ in atTop, (0 : EReal) ≤
        ((∫⁻ z, loss W z (J h) ∂(nu j h : Measure (Vec m))) : EReal)
      exact Eventually.of_forall (fun j => EReal.coe_ennreal_nonneg _)
    · intro b hb
      by_contra hbl
      have hltE : (L : EReal) < b := lt_of_not_ge hbl
      have hbe : (b.toENNReal : EReal) = b :=
        EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg L).trans hltE.le)
      have hlt : L < b.toENNReal := by
        apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
        rwa [hbe]
      have ht := eventually_lt_of_limsup_lt (hrecenter.trans_lt hlt)
      have hfalse : ∀ᶠ _ : ℕ in atTop, False := by
        filter_upwards [hb, ht] with j hj hj'
        exact (not_lt_of_ge hj) (by
          have hk := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hj'
          rwa [hbe] at hk)
      obtain ⟨_, hf'⟩ := hfalse.exists
      exact hf'
  constructor
  · let s : Set (CompactOutput m) := {OnePoint.infty}
    have hs : (∫⁻ x in s, ell x ∂Kbar (S h)) = ⊤ * Kbar (S h) s := by
      rw [← setLIntegral_const s (⊤ : ℝ≥0∞)]
      apply setLIntegral_congr_fun (measurableSet_singleton _)
      intro x hx
      have hx' : x = OnePoint.infty := by simpa [s] using hx
      subst x
      rfl
    have hb : ⊤ * Kbar (S h) s ≤ L := by
      rw [← hs]
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (f := ell) (μ := Kbar (S h)) (Set.subset_univ s)).trans
          (show (∫⁻ x in Set.univ, ell x ∂Kbar (S h)) ≤ L by simpa using hbound)
    by_contra hn
    have : ⊤ * Kbar (S h) s = ⊤ := by simp [s, hn]
    exact (not_le_of_gt hL) (this ▸ hb)
  · change (∫⁻ z, ell (OnePoint.some z) ∂finitePart (Kbar (S h))) ≤ L
    rw [← hemb.lintegral_map, finitePart, hemb.map_comap]
    calc
      (∫⁻ x in Set.range (OnePoint.some : Vec m → CompactOutput m), ell x ∂Kbar (S h))
          ≤ ∫⁻ x in Set.univ, ell x ∂Kbar (S h) := lintegral_mono_set (Set.subset_univ _)
      _ ≤ L := by simpa using hbound
  /- @proof-region region.root.eabf9d98cafb end -/

end Statlib.Imported

