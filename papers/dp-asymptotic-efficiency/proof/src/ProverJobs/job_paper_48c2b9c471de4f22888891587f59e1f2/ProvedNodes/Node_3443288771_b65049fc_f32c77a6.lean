import Lean
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Vocabulary
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Base

namespace PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction
open PrivacyTangentExtraction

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction

set_option autoImplicit false in
theorem extend_dense_profile_kernel_b65049fc : ∀ {X : Type*} [MeasurableSpace X] {m : ℕ}
    (P0 : ProbabilityMeasure X)
    (D : Set (TangentSpace (P0 : Measure X))) (hDense : Dense D)
    (kappa : ℝ) (hKappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (L : D → ProbabilityMeasure (CompactOutput m))
    (hProfile : ∀ (f g : D) (A : Set (CompactOutput m)), MeasurableSet A →
      (L f : Measure (CompactOutput m)) A ≤
        ENNReal.ofReal (Real.exp (kappa * tangentDist f.val g.val)) *
          (L g : Measure (CompactOutput m)) A +
        ENNReal.ofReal (profileDelta kappa (tangentDist f.val g.val))),
    ∃ K : Kernel (TangentSpace (P0 : Measure X)) (CompactOutput m),
      IsMarkovKernel K ∧
        (∀ f : D, K f.val = (L f : Measure (CompactOutput m))) ∧
        compactProfile kappa K := by
  /- @proof-region region.target-node.session.6041b8cf6dab28f3 begin -/
  intro X _ m P0 D hDense kappa hKappa L hProfile
  let E := TangentSpace (P0 : Measure X)
  let Z := CompactOutput m
  letI : BorelSpace E := ⟨rfl⟩
  have hd (x y : E) : tangentDist x y = (1 / 2 : ℝ) * dist x y := by
    change (1 / 2 : ℝ) * ‖x.val - y.val‖ = (1 / 2 : ℝ) * dist x.val y.val
    rw [dist_eq_norm]
  let a (r : ℝ) := Real.exp (kappa * ((1 / 2 : ℝ) * r))
  let b (r : ℝ) := max (profileDelta kappa ((1 / 2 : ℝ) * r)) 0
  have ha : Continuous a := by
    unfold a
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
  have hb : Continuous b := by
    have he : Continuous (fun s : ℝ => Real.exp (kappa * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hi := intervalIntegral.continuous_primitive
      (μ := (volume : Measure ℝ)) he.intervalIntegrable (0 : ℝ)
    unfold b profileDelta
    exact (continuous_const.mul (hi.comp (continuous_const.mul continuous_id))).max continuous_const
  let w (r : ℝ) := a r - 1 + b r
  have hw : Continuous w := (ha.sub continuous_const).add hb
  have hw0 : w 0 = 0 := by simp [w, a, b, profileDelta]
  let p (A : Set Z) (f : D) := ((L f : Measure Z) A).toReal
  have hp0 (A : Set Z) (f : D) : 0 ≤ p A f := by dsimp [p]; positivity
  have hp1 (A : Set Z) (f : D) : p A f ≤ 1 := by
    letI : IsProbabilityMeasure (L f : Measure Z) := (L f).2
    have h := (ENNReal.toReal_le_toReal (measure_ne_top (L f : Measure Z) A)
      (by simp : (1 : ℝ≥0∞) ≠ ⊤)).2 (prob_le_one (μ := (L f : Measure Z)) (s := A))
    simpa [p] using h
  have hp (A : Set Z) (hA : MeasurableSet A) (f g : D) :
      p A f ≤ a (dist (f : E) g) * p A g + b (dist (f : E) g) := by
    letI : IsProbabilityMeasure (L f : Measure Z) := (L f).2
    letI : IsProbabilityMeasure (L g : Measure Z) := (L g).2
    have h := hProfile f g A hA
    rw [hd] at h
    have h' : (L f : Measure Z) A ≤ ENNReal.ofReal (a (dist (f : E) g)) *
        (L g : Measure Z) A + ENNReal.ofReal (b (dist (f : E) g)) := by
      simpa [a, b, ENNReal.ofReal_max] using h
    have hm : ENNReal.ofReal (a (dist (f : E) g)) * (L g : Measure Z) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (L g : Measure Z) A)
    have ht := (ENNReal.toReal_le_toReal (measure_ne_top (L f : Measure Z) A)
      (ENNReal.add_ne_top.2 ⟨hm, ENNReal.ofReal_ne_top⟩)).2 h'
    rw [ENNReal.toReal_add hm ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by dsimp [a]; positivity),
      ENNReal.toReal_ofReal (le_max_right _ _)] at ht
    exact ht
  have hwnear (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ r : ℝ, |r| < δ → w r < ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have hh := h (x := r) (by simpa [Real.dist_eq] using hr)
    rw [Real.dist_eq, hw0, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hpw (A : Set Z) (hA : MeasurableSet A) (f g : D) :
      p A f - p A g ≤ w (dist (f : E) g) := by
    have hn : 0 ≤ a (dist (f : E) g) - 1 := by
      apply sub_nonneg.mpr
      apply Real.one_le_exp
      have hk := hKappa.1
      positivity
    have hh := mul_le_mul_of_nonneg_left (hp1 A g) hn
    dsimp [w]
    linarith [hp A hA f g]
  let q (A : Set Z) : E → ℝ := hDense.extend (p A)
  have hu (A : Set Z) (hA : MeasurableSet A) : UniformContinuous (p A) := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hwnear ε hε
    refine ⟨δ, hδ, fun f g hfg => ?_⟩
    change dist (f : E) g < δ at hfg
    have hh := h (dist (f : E) g) (by simpa [abs_of_nonneg dist_nonneg] using hfg)
    rw [Real.dist_eq, abs_lt]
    have h1 := hpw A hA f g
    have h2 := hpw A hA g f
    rw [dist_comm (g : E) f] at h2
    constructor <;> linarith
  have hq (A : Set Z) (hA : MeasurableSet A) : Continuous (q A) :=
    (hDense.uniformContinuous_extend (hu A hA)).continuous
  have hqeq (A : Set Z) (hA : MeasurableSet A) (f : D) : q A f = p A f :=
    hDense.extend_eq (hu A hA).continuous f
  have hclosed {T : Type u_1} [TopologicalSpace T] {S C : Set T}
      (hS : Dense S) (hC : IsClosed C) (hSC : S ⊆ C) (x : T) : x ∈ C := by
    apply hC.closure_subset_iff.mpr hSC
    rw [hS.closure_eq]
    exact Set.mem_univ x
  have hqw (A : Set Z) (hA : MeasurableSet A) (x y : E) :
      q A x - q A y ≤ w (dist x y) := by
    have hc : IsClosed {z : E × E | q A z.1 - q A z.2 ≤ w (dist z.1 z.2)} :=
      isClosed_le (((hq A hA).comp continuous_fst).sub ((hq A hA).comp continuous_snd))
        (hw.comp continuous_dist)
    refine hclosed (hDense.prod hDense) hc ?_ (x, y)
    rintro ⟨u, v⟩ ⟨huD, hvD⟩
    change q A u - q A v ≤ w (dist u v)
    rw [hqeq A hA ⟨u, huD⟩, hqeq A hA ⟨v, hvD⟩]
    exact hpw A hA ⟨u, huD⟩ ⟨v, hvD⟩
  let v (A : Set Z) (x : E) := ENNReal.ofReal (q A x)
  have hvc (A : Set Z) (hA : MeasurableSet A) : Continuous (v A) :=
    ENNReal.continuous_ofReal.comp (hq A hA)
  have hve (A : Set Z) (hA : MeasurableSet A) (f : D) : v A f = (L f : Measure Z) A := by
    letI : IsProbabilityMeasure (L f : Measure Z) := (L f).2
    change ENNReal.ofReal (q A f) = _
    rw [hqeq A hA f]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hvempty (x : E) : v ∅ x = 0 := by
    refine hclosed hDense (isClosed_eq (hvc ∅ MeasurableSet.empty) continuous_const) ?_ x
    intro y hy
    change v ∅ y = 0
    rw [hve ∅ MeasurableSet.empty ⟨y, hy⟩]
    simp
  have hvuniv (x : E) : v Set.univ x = 1 := by
    refine hclosed hDense (isClosed_eq (hvc _ MeasurableSet.univ) continuous_const) ?_ x
    intro y hy
    change v Set.univ y = 1
    let f : D := ⟨y, hy⟩
    letI : IsProbabilityMeasure (L f : Measure Z) := (L f).2
    rw [hve _ MeasurableSet.univ f]
    simp
  have hvfin (F : ℕ → Set Z) (hF : ∀ i, MeasurableSet (F i))
      (hdis : Pairwise (Function.onFun Disjoint F)) (s : Finset ℕ) (x : E) :
      v (⋃ i ∈ s, F i) x = ∑ i ∈ s, v (F i) x := by
    have hc : Continuous (fun y : E => ∑ i ∈ s, v (F i) y) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : E => (0 : ℝ≥0∞)))
      | insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (hvc (F i) (hF i)).add ih
    have hm : MeasurableSet (⋃ i ∈ s, F i) :=
      MeasurableSet.biUnion s.finite_toSet.countable (fun i _ => hF i)
    refine hclosed hDense (isClosed_eq (hvc _ hm) hc) ?_ x
    intro y hy
    let f : D := ⟨y, hy⟩
    change v (⋃ i ∈ s, F i) (f : E) = ∑ i ∈ s, v (F i) (f : E)
    simp only [hve _ hm, hve _ (hF _)]
    exact measure_biUnion_finset (fun i _ j _ hij => hdis hij) (fun i _ => hF i)
  have hvunion (x : E) (F : ℕ → Set Z) (hF : ∀ i, MeasurableSet (F i))
      (hdis : Pairwise (Function.onFun Disjoint F)) :
      v (⋃ i, F i) x = ∑' i, v (F i) x := by
    let U := ⋃ i, F i
    let B (n : ℕ) := ⋃ i ∈ Finset.range n, F i
    have hU : MeasurableSet U := MeasurableSet.iUnion hF
    have hB (n : ℕ) : MeasurableSet (B n) :=
      MeasurableSet.biUnion (Finset.range n).finite_toSet.countable (fun i _ => hF i)
    have hlim : Tendsto (fun n => q (B n) x) atTop (𝓝 (q U x)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨δ, hδ, hwδ⟩ := hwnear (ε / 3) (by linarith)
      obtain ⟨y, hy, hxy⟩ := hDense.exists_dist_lt x hδ
      let f : D := ⟨y, hy⟩
      have hclose (A : Set Z) (hA : MeasurableSet A) :
          dist (q A x) (p A f) < ε / 3 := by
        rw [← hqeq A hA f, Real.dist_eq, abs_lt]
        change -(ε / 3) < q A x - q A y ∧ q A x - q A y < ε / 3
        have h := hwδ (dist x y) (by simpa [abs_of_nonneg dist_nonneg] using hxy)
        have h1 := hqw A hA x y
        have h2 := hqw A hA y x
        rw [dist_comm y x] at h2
        constructor <;> linarith
      letI : IsProbabilityMeasure (L f : Measure Z) := (L f).2
      have hmeas : Tendsto (fun n => (L f : Measure Z) (B n)) atTop
          (𝓝 ((L f : Measure Z) U)) := by
        have h := (ENNReal.summable (f := fun i => (L f : Measure Z) (F i))).hasSum.tendsto_sum_nat
        rw [← measure_iUnion (μ := (L f : Measure Z)) hdis hF] at h
        convert h using 1
        funext n
        exact measure_biUnion_finset (fun i _ j _ hij => hdis hij) (fun i _ => hF i)
      have hdenseLim : Tendsto (fun n => p (B n) f) atTop (𝓝 (p U f)) :=
        (ENNReal.tendsto_toReal (measure_ne_top (L f : Measure Z) U)).comp hmeas
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdenseLim (ε / 3) (by linarith)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hclose (B n) (hB n)
      have h2 := hN n hn
      have h3 := hclose U hU
      rw [dist_comm] at h3
      exact (dist_triangle _ (p (B n) f) _).trans_lt (by
        linarith [dist_triangle (p (B n) f) (p U f) (q U x)])
    have h₁ : Tendsto (fun n => ∑ i ∈ Finset.range n, v (F i) x) atTop (𝓝 (v U x)) := by
      have h : Tendsto (fun n => v (B n) x) atTop (𝓝 (v U x)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
      simpa only [B, hvfin F hF hdis] using h
    exact tendsto_nhds_unique h₁ ENNReal.summable.hasSum.tendsto_sum_nat
  let M (x : E) : Measure Z := Measure.ofMeasurable (fun A _ => v A x)
    (hvempty x) (by
      intro F hF hdis
      exact hvunion x F hF hdis)
  have hM (x : E) (A : Set Z) (hA : MeasurableSet A) : M x A = v A x :=
    Measure.ofMeasurable_apply A hA
  let K : Kernel E Z := ⟨M, Measure.measurable_of_measurable_coe M (fun A hA => by
    simpa only [hM _ A hA] using (hvc A hA).measurable)⟩
  refine ⟨K, ⟨fun x => ⟨?_⟩⟩, ?_, ?_⟩
  · change M x Set.univ = 1
    rw [hM x _ MeasurableSet.univ, hvuniv x]
  · intro f
    apply Measure.ext
    intro A hA
    change M f A = (L f : Measure Z) A
    rw [hM _ _ hA, hve _ hA f]
  · intro x y A hA
    change M x A ≤ _ * M y A + _
    rw [hM x A hA, hM y A hA, hd]
    have hpos (z : E) : 0 ≤ q A z := by
      refine hclosed hDense (isClosed_le continuous_const (hq A hA)) ?_ z
      intro t ht
      change 0 ≤ q A t
      rw [hqeq A hA ⟨t, ht⟩]
      exact hp0 A ⟨t, ht⟩
    have hprof : q A x ≤ a (dist x y) * q A y + b (dist x y) := by
      have hc : IsClosed {z : E × E | q A z.1 ≤ a (dist z.1 z.2) * q A z.2 + b (dist z.1 z.2)} :=
        isClosed_le ((hq A hA).comp continuous_fst)
          (((ha.comp continuous_dist).mul ((hq A hA).comp continuous_snd)).add (hb.comp continuous_dist))
      refine hclosed (hDense.prod hDense) hc ?_ (x, y)
      rintro ⟨u, t⟩ ⟨huD, htD⟩
      change q A u ≤ a (dist u t) * q A t + b (dist u t)
      rw [hqeq A hA ⟨u, huD⟩, hqeq A hA ⟨t, htD⟩]
      exact hp A hA ⟨u, huD⟩ ⟨t, htD⟩
    have hae : 0 ≤ a (dist x y) := by dsimp [a]; positivity
    have hbe : 0 ≤ b (dist x y) := le_max_right _ _
    have h := ENNReal.ofReal_le_ofReal hprof
    rw [ENNReal.ofReal_add (mul_nonneg hae (hpos y)) hbe, ENNReal.ofReal_mul hae] at h
    simpa [v, a, b, ENNReal.ofReal_max] using h
  /- @proof-region region.target-node.session.6041b8cf6dab28f3 end -/

end Statlib.Imported

