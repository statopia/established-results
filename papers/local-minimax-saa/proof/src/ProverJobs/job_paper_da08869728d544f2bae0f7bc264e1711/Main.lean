import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.ProvedNodes
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base


namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

theorem paper_da08869728d544f2bae0f7bc264e1711
    (d : ℕ) (Omega : Set (Vec d)) (hOmegaCompact : IsCompact Omega)
    (hOmegaConvex : Convex ℝ Omega) (hZero : (0 : Vec d) ∈ Omega)
    (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) (mu : Vec d)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (Theta : Set (Vec d × Mat d)) (hThetaNonempty : Theta.Nonempty)
    (hThetaCompact : IsCompact Theta)
    (hThetaSubset : Theta ⊆ Set.prod {t : Vec d | ‖t‖ ≤ M} (covClass d lower upper))
    (W : Set (Vec d)) (hWNonempty : W.Nonempty) (hWCompact : IsCompact W)
    (hWConvex : Convex ℝ W) (hWSubset : W ⊆ Omega) :
    (compactMinimaxRegret Omega W n mu Theta =
      ⨆ prior : ProbabilityMeasure Theta, ⨅ a : Policy W n,
        priorRisk Omega n mu prior a.val) ∧
    ((∀ prior : ProbabilityMeasure Theta, ∃ a : Policy Omega n,
        (∀ x : Fin n → Vec d, a.val x ∈ W) ∧
        priorRisk Omega n mu prior a.val =
          ⨅ b : Policy Omega n, priorRisk Omega n mu prior b.val) →
      compactMinimaxRegret Omega W n mu Theta =
        compactMinimaxRegret Omega Omega n mu Theta)
:= by
  /- @proof-region region.root.9b2fcd38d283 begin -/
  have hOne : ∀ (S : Set (Vec d)), S.Nonempty → IsCompact S → Convex ℝ S → S ⊆ Omega →
      compactMinimaxRegret Omega S n mu Theta =
        ⨆ prior : ProbabilityMeasure Theta, ⨅ a : Policy S n, priorRisk Omega n mu prior a.val := by
    intro S hS hSc hSv hSO
    letI : Nonempty Theta := hThetaNonempty.to_subtype
    letI : Nonempty S := hS.to_subtype
    letI : CompactSpace Theta := isCompact_iff_compactSpace.mp hThetaCompact
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hSc
    let X := Fin n → Vec d
    let P (theta : Theta) : Measure X := sampleLaw n (localMean n mu theta.val.1) theta.val.2
    let L (p : Theta × S) : ℝ := regret Omega (localMean n mu p.1.val.1) p.2.val
    let C : ℝ := 2 * (⨆ v : Omega, ‖(v : Vec d)‖) * (‖mu‖ + M / Real.sqrt (n : ℝ))
    have reg := local_support_regret_regular_4d3a7e57 d Omega ⟨0, hZero⟩ hOmegaCompact n hn M hM mu
    have hL : ∀ p : Theta × S, 0 ≤ L p ∧ L p ≤ C := by
      intro p
      exact reg.2 p.1.val.1 (hThetaSubset p.1.property).1 p.2.val (hSO p.2.property)
    have hLc : Continuous L := by
      let g (p : Theta × S) : Vec d × Vec d := (p.1.val.1, p.2.val)
      have hg : Continuous g := by dsimp [g]; fun_prop
      change Continuous ((fun p : Vec d × Vec d => regret Omega (localMean n mu p.1) p.2) ∘ g)
      exact Continuous.comp reg.1 hg
    obtain ⟨e, he⟩ := local_gaussian_sample_density_flatten_e0b60d07 d n
    let Y := Vec (n * d)
    have hP (theta : Theta) : IsProbabilityMeasure (P theta) :=
      (he lower upper hLower hBounds _ _ (hThetaSubset theta.property).2).1
    let Q (theta : Theta) : ProbabilityMeasure Y :=
      ⟨Measure.map e (P theta), by
        letI := hP theta
        exact Measure.isProbabilityMeasure_map e.measurable.aemeasurable⟩
    have hDensity (theta : Theta) : ∃ f : Y → ENNReal, Measurable f ∧
        (∀ y, 0 < f y) ∧ (Q theta : Measure Y) = volume.withDensity f :=
      (he lower upper hLower hBounds _ _ (hThetaSubset theta.property).2).2
    let D := Set.prod {t : Vec d | ‖t‖ ≤ M} (covClass d lower upper)
    let TV (ref : Theta) (p : Vec d × Mat d) : ENNReal :=
      ⨆ B : {s : Set X // MeasurableSet s}, ENNReal.ofReal
        |(sampleLaw n (localMean n mu p.1) p.2).real B.val - (P ref).real B.val|
    have hTV0 (seq : ℕ → Theta) (theta : Theta)
        (hs : Filter.Tendsto seq Filter.atTop (nhds theta)) :
        Filter.Tendsto (fun j => TV theta (seq j).val) Filter.atTop (nhds 0) := by
      have hv : Filter.Tendsto (fun j => (seq j).val) Filter.atTop (nhdsWithin theta.val D) := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨continuous_subtype_val.continuousAt.tendsto.comp hs,
          Filter.Eventually.of_forall fun j => hThetaSubset (seq j).property⟩
      have ht : Filter.Tendsto (TV theta) (nhdsWithin theta.val D) (nhds 0) :=
        local_gaussian_experiment_tv_cf0398d7 d n hn M hM mu lower upper hLower hBounds
          theta.val (hThetaSubset theta.property)
      exact ht.comp hv
    have hTVQ (seq : ℕ → Theta) (theta : Theta)
        (hs : Filter.Tendsto seq Filter.atTop (nhds theta)) :
        Filter.Tendsto (fun j => ⨆ B : {s : Set Y // MeasurableSet s},
          |(Q (seq j) : Measure Y).real B.val - (Q theta : Measure Y).real B.val|)
          Filter.atTop (nhds (0 : ℝ)) := by
      have hu : Filter.Tendsto (fun j => (TV theta (seq j).val).toReal)
          Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hTV0 seq theta hs)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      · intro j
        let B : {s : Set Y // MeasurableSet s} := ⟨∅, MeasurableSet.empty⟩
        have hb : BddAbove (Set.range (fun B : {s : Set Y // MeasurableSet s} =>
            |(Q (seq j) : Measure Y).real B.val - (Q theta : Measure Y).real B.val|)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨s, rfl⟩
          have h₁ := measureReal_le_one (μ := (Q (seq j) : Measure Y)) (s := s.val)
          have h₂ := measureReal_le_one (μ := (Q theta : Measure Y)) (s := s.val)
          have h₃ : 0 ≤ (Q (seq j) : Measure Y).real s.val := by unfold Measure.real; positivity
          have h₄ : 0 ≤ (Q theta : Measure Y).real s.val := by unfold Measure.real; positivity
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans (abs_nonneg _) (le_ciSup hb B)
      · intro j
        letI := hP (seq j)
        letI := hP theta
        have hfin : TV theta (seq j).val ≠ ⊤ := by
          apply ne_of_lt
          refine lt_of_le_of_lt (show TV theta (seq j).val ≤ 1 from ?_) (by simp)
          apply iSup_le
          intro B
          apply ENNReal.ofReal_le_one.mpr
          have h₁ := measureReal_le_one (μ := P (seq j)) (s := B.val)
          have h₂ := measureReal_le_one (μ := P theta) (s := B.val)
          have h₃ : 0 ≤ (P (seq j)).real B.val := by unfold Measure.real; positivity
          have h₄ : 0 ≤ (P theta).real B.val := by unfold Measure.real; positivity
          change |(P (seq j)).real B.val - (P theta).real B.val| ≤ 1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        letI : Nonempty {s : Set Y // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
        apply ciSup_le
        intro B
        let B' : {s : Set X // MeasurableSet s} := ⟨e ⁻¹' B.val, e.measurable B.property⟩
        have hq (p : Theta) : (Q p : Measure Y).real B.val = (P p).real B'.val := by
          change (Measure.map e (P p) B.val).toReal = (P p B'.val).toReal
          rw [Measure.map_apply e.measurable B.property]
        rw [hq, hq, ← ENNReal.toReal_ofReal (abs_nonneg ((P (seq j)).real B'.val - (P theta).real B'.val))]
        exact ENNReal.toReal_mono hfin (le_iSup (fun B : {s : Set X // MeasurableSet s} =>
          ENNReal.ofReal |(P (seq j)).real B.val - (P theta).real B.val|) B')
    let K := {k : ProbabilityTheory.Kernel Y S // ProbabilityTheory.IsMarkovKernel k}
    let rules : Set K := Set.univ
    let R (k : rules) (theta : Theta) : ℝ :=
      ∫ y, (∫ w, L (theta, w) ∂(k.val.val y)) ∂(Q theta : Measure Y)
    let k0 : ProbabilityTheory.Kernel Y S :=
      ProbabilityTheory.Kernel.deterministic (fun _ => Classical.choice (inferInstance : Nonempty S)) measurable_const
    have hk0 : ProbabilityTheory.IsMarkovKernel k0 :=
      ProbabilityTheory.Kernel.isMarkovKernel_deterministic _
    letI : Nonempty rules := ⟨⟨⟨k0, hk0⟩, Set.mem_univ _⟩⟩
    have hMix (left right : K) (_ : left ∈ rules) (_ : right ∈ rules)
        (t : ENNReal) (ht : t ≤ 1) : ∃ mix : K, mix ∈ rules ∧ ∀ y : Y,
        mix.val y = t • left.val y + (1 - t) • right.val y := by
      let k : ProbabilityTheory.Kernel Y S :=
        ⟨fun y => t • left.val y + (1 - t) • right.val y, by
          apply Measure.measurable_of_measurable_coe
          intro B hB
          simp only [Measure.add_apply, Measure.smul_apply]
          change Measurable (fun y => t * (left.val y) B + (1 - t) * (right.val y) B)
          exact ((left.val.measurable_coe hB).const_mul t).add
            ((right.val.measurable_coe hB).const_mul (1 - t))⟩
      have hk : ProbabilityTheory.IsMarkovKernel k := by
        constructor
        intro y
        constructor
        letI := left.property
        letI := right.property
        change (t • left.val y + (1 - t) • right.val y) Set.univ = 1
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          IsProbabilityMeasure.measure_univ, IsProbabilityMeasure.measure_univ]
        change t * 1 + (1 - t) * 1 = 1
        simpa only [mul_one] using add_tsub_cancel_of_le ht
      exact ⟨⟨k, hk⟩, Set.mem_univ _, fun _ => rfl⟩
    have hRandom : (⨅ k : rules, ⨆ theta : Theta, R k theta) =
        ⨆ prior : ProbabilityMeasure Theta, ⨅ k : rules,
          ∫ theta, R k theta ∂(prior : Measure Theta) := by
      exact ext_statistical_minimax_theorem_liese_and_miescke_6515c10a (n * d) Theta S
        Q hDensity hTVQ L (fun p => (hL p).1) ⟨C, fun p => (hL p).2⟩ hLc rules
        rfl ⟨⟨k0, hk0⟩, Set.mem_univ _⟩ hMix (by
          let T : TopologicalSpace K := TopologicalSpace.induced
            (fun (k : K) (p : Theta × ContinuousMap S ℝ) =>
              ∫ y, (∫ w, p.2 w ∂(k.val y)) ∂(Q p.1 : Measure Y)) inferInstance
          exact @isClosed_univ K T)
    let F (a : Policy S n) (theta : Theta) : ℝ :=
      expectedRegret Omega n (localMean n mu theta.val.1) theta.val.2 a.val
    have hAffine (theta : Theta) : ∃ (a : ℝ) (b : Vec d),
        ∀ w : S, L (theta, w) = a + inner ℝ b w.val := by
      let m := localMean n mu theta.val.1
      refine ⟨support Omega m, -m, fun w => ?_⟩
      change support Omega m - inner ℝ w.val m = support Omega m + inner ℝ (-m) w.val
      rw [inner_neg_left, real_inner_comm w.val m, sub_eq_add_neg]
    have hFromKernel (k : rules) : ∃ a : Policy S n, R k = F a := by
      letI := k.val.property
      have hQ (theta : Theta) : IsProbabilityMeasure (Q theta : Measure Y) := inferInstance
      obtain ⟨b, hb, _, _, hbr⟩ := statopia_math_node_1727427706_b32ecf99 d S hS hSc hSv
        (fun theta => (Q theta : Measure Y)) hQ (fun theta w => L (theta, w)) hAffine k.val.val
      let a : Policy S n := ⟨fun x => (b (e x)).val,
        measurable_subtype_coe.comp (hb.comp e.measurable), fun x => (b (e x)).property⟩
      refine ⟨a, ?_⟩
      funext theta
      calc
        R k theta = ∫ y, L (theta, b y) ∂(Q theta : Measure Y) := (hbr theta).symm
        _ = F a theta := e.measurableEmbedding.integral_map (fun y => L (theta, b y))
    have hFromPolicy (a : Policy S n) : ∃ k : rules, R k = F a := by
      let b (y : Y) : S := ⟨a.val (e.symm y), a.property.2 (e.symm y)⟩
      have hb : Measurable b := (a.property.1.comp e.symm.measurable).subtype_mk
      let k : rules := ⟨⟨ProbabilityTheory.Kernel.deterministic b hb,
        ProbabilityTheory.Kernel.isMarkovKernel_deterministic hb⟩, Set.mem_univ _⟩
      refine ⟨k, ?_⟩
      funext theta
      have hdirac (y : Y) : (∫ w, L (theta, w) ∂(k.val.val y)) = L (theta, b y) := by
        change (∫ w, L (theta, w) ∂(ProbabilityTheory.Kernel.deterministic b hb y)) = _
        rw [ProbabilityTheory.Kernel.deterministic_apply, integral_dirac]
      calc
        R k theta = ∫ y, L (theta, b y) ∂(Q theta : Measure Y) := by
          unfold R
          simp only [hdirac]
        _ = ∫ x, L (theta, b (e x)) ∂(P theta) :=
          e.measurableEmbedding.integral_map (fun y => L (theta, b y))
        _ = F a theta := by simp only [b, MeasurableEquiv.symm_apply_apply]; rfl
    have hInf (G : (Theta → ℝ) → ℝ) : (⨅ k : rules, G (R k)) = ⨅ a : Policy S n, G (F a) := by
      change sInf (Set.range (fun k : rules => G (R k))) = sInf (Set.range (fun a : Policy S n => G (F a)))
      congr 1
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨a, ha⟩ := hFromKernel k
        exact ⟨a, congrArg G ha.symm⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨k, hk⟩ := hFromPolicy a
        exact ⟨k, congrArg G hk⟩
    calc
      compactMinimaxRegret Omega S n mu Theta = ⨅ k : rules, ⨆ theta : Theta, R k theta :=
        (hInf (fun f => ⨆ theta : Theta, f theta)).symm
      _ = ⨆ prior : ProbabilityMeasure Theta, ⨅ k : rules,
            ∫ theta, R k theta ∂(prior : Measure Theta) := hRandom
      _ = ⨆ prior : ProbabilityMeasure Theta, ⨅ a : Policy S n, priorRisk Omega n mu prior a.val := by
        congr 1
        funext prior
        exact hInf (fun f => ∫ theta, f theta ∂(prior : Measure Theta))
  have hO : Omega.Nonempty := ⟨0, hZero⟩
  have hReg := local_support_regret_regular_4d3a7e57 d Omega hO hOmegaCompact n hn M hM mu
  refine ⟨hOne W hWNonempty hWCompact hWConvex hWSubset, fun hBayes => ?_⟩
  rw [hOne W hWNonempty hWCompact hWConvex hWSubset,
    hOne Omega hO hOmegaCompact hOmegaConvex (fun _ hx => hx)]
  congr 1
  funext prior
  have hLowerRisk : ∀ a : Policy Omega n, 0 ≤ priorRisk Omega n mu prior a.val := by
    intro a
    apply integral_nonneg
    intro theta
    apply integral_nonneg
    intro x
    exact (hReg.2 theta.val.1 (hThetaSubset theta.property).1 (a.val x) (a.property.2 x)).1
  have hBddO : BddBelow (Set.range (fun a : Policy Omega n => priorRisk Omega n mu prior a.val)) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact hLowerRisk a⟩
  have hBddW : BddBelow (Set.range (fun a : Policy W n => priorRisk Omega n mu prior a.val)) :=
    ⟨0, by
      rintro _ ⟨a, rfl⟩
      exact hLowerRisk ⟨a.val, a.property.1, fun x => hWSubset (a.property.2 x)⟩⟩
  obtain ⟨a, haW, ha⟩ := hBayes prior
  let aW : Policy W n := ⟨a.val, a.property.1, haW⟩
  letI : Nonempty (Policy W n) := ⟨aW⟩
  apply le_antisymm
  · calc
      _ ≤ priorRisk Omega n mu prior aW.val := ciInf_le hBddW aW
      _ = _ := ha
  · apply le_ciInf
    intro b
    exact ciInf_le hBddO (⟨b.val, b.property.1, fun x => hWSubset (b.property.2 x)⟩ : Policy Omega n)
  /- @proof-region region.root.9b2fcd38d283 end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
