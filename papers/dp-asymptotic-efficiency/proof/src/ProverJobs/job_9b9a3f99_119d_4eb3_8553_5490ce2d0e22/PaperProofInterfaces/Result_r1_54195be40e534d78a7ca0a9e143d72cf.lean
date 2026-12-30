import Lean
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Vocabulary
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.ProvedNodes
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Base

namespace PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits

lemma paper_c7efbe3dec514f4fb91f1f32e5b98ff7
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hL1 : L1Regularity mu (P theta0 : Measure X) density Theta theta0 score)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 0))
    (D : Set (TangentSpace (P theta0 : Measure X)))
    (hDcount : D.Countable) (hDdense : Dense D)
    (hDzero : tangentZero (P theta0 : Measure X) ∈ D)
    (hDbdd : ∀ f : TangentSpace (P theta0 : Measure X), f ∈ D →
      MemLp (f.val : X → ℝ) ∞ (P theta0 : Measure X))
    (M : (n : ℕ) → Kernel (Fin n → X) (Vec m))
    (hM : ∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n))
    (subseq : ℕ → ℕ) (hsubseq : StrictMono subseq)
    (hsubseqPos : ∀ j : ℕ, 0 < subseq j)
    (Kbar : Kernel (TangentSpace (P theta0 : Measure X)) (CompactOutput m))
    (hKbar : compactProfilePrivate kappa Kbar)
    (hDenseLimits : ∀ f : TangentSpace (P theta0 : Measure X), f ∈ D →
      WeaklyConverges (fun j : ℕ => releaseLaw (M (subseq j))
        (perturbationLaw (P theta0 : Measure X) (tau epsilon delta (subseq j)) f)) (Kbar f)) :
    ∀ h : Vec p,
      let fh : Lp ℝ 1 (P theta0 : Measure X) :=
        (memLp_one_iff_integrable.mpr (hL1.1 h)).toLp (scoreEval score h)
      ∃ hmean : (∫ x : X, fh x ∂(P theta0 : Measure X)) = 0,
        WeaklyConverges (fun j : ℕ => releaseLaw (M (subseq j))
          (P (theta0 + (tau epsilon delta (subseq j))⁻¹ • h) : Measure X))
          (Kbar ⟨fh, hmean⟩)
:= by
  /- @proof-region region.root.a8d24b0bd53e begin -/
  intro h
  dsimp only
  obtain ⟨hmean, hdist⟩ := tangent_record_distance_da18e6c7 Theta hopen theta0 hzero
    P mu density hdensity score hscore hL1 (tau epsilon delta) htau h
  refine ⟨hmean, ?_⟩
  let F : TangentSpace (P theta0 : Measure X) :=
    ⟨(memLp_one_iff_integrable.mpr (hL1.1 h)).toLp (scoreEval score h), hmean⟩
  let U (n : ℕ) : ProbabilityMeasure X := P (theta0 + (tau epsilon delta n)⁻¹ • h)
  let L (j : ℕ) : Measure (CompactOutput m) := releaseLaw (M (subseq j)) (U (subseq j))
  change WeaklyConverges L (Kbar F)
  have hg : ∀ᶠ n : ℕ in atTop, 0 < gamma (epsilon n) (delta n) := by
    filter_upwards [htau.eventually_gt_atTop 0] with n hn
    change 0 < (n : ℝ) * gamma (epsilon n) (delta n) at hn
    by_contra! hnon
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hnon)) hn
  letI : BorelSpace (CompactOutput m) := ⟨rfl⟩
  let e : CompactOutput m ≃ₜ ↥(Metric.sphere (0 : Vec (m + 1)) 1) :=
    onePointEquivSphereOfFinrankEq (by simp [finrank_euclideanSpace])
  letI : TopologicalSpace.MetrizableSpace (CompactOutput m) := e.isEmbedding.metrizableSpace
  letI : IsMarkovKernel Kbar := hKbar.1
  have hprob (n : ℕ) (hn : 0 < n) (Q : Measure X) [IsProbabilityMeasure Q] :
      IsProbabilityMeasure (releaseLaw (M n) Q) := by
    letI : IsMarkovKernel (M n) := (hM n hn).1
    unfold releaseLaw
    refine Measure.isProbabilityMeasure_map ?_
    exact OnePoint.continuous_coe.measurable.aemeasurable
  have hLp (j : ℕ) : IsProbabilityMeasure (L j) := hprob _ (hsubseqPos j) _
  have hsym (f g : TangentSpace (P theta0 : Measure X)) : tangentDist f g = tangentDist g f := by
    unfold tangentDist
    congr 1
    exact norm_sub_rev _ _
  have hdense : ∃ a : ℕ → TangentSpace (P theta0 : Measure X),
      (∀ k, a k ∈ D) ∧ Tendsto a atTop (𝓝 F) :=
    mem_closure_iff_seq_limit.mp (hDdense F)
  have hsubprof (r : ℕ → ℕ) (hr : StrictMono r) (W : Measure (CompactOutput m))
      [IsProbabilityMeasure W] (hW : WeaklyConverges (L ∘ r) W)
      (f : TangentSpace (P theta0 : Measure X)) (hf : f ∈ D) :
      ∀ A : Set (CompactOutput m), MeasurableSet A →
        W A ≤ ENNReal.ofReal (Real.exp (kappa * tangentDist F f)) * Kbar f A +
          ENNReal.ofReal (profileDelta kappa (tangentDist F f)) ∧
        Kbar f A ≤ ENNReal.ofReal (Real.exp (kappa * tangentDist F f)) * W A +
          ENNReal.ofReal (profileDelta kappa (tangentDist F f)) := by
    let i := subseq ∘ r
    have hi : StrictMono i := hsubseq.comp hr
    have hip (j : ℕ) : 0 < i j := hsubseqPos (r j)
    obtain ⟨hp, hlim⟩ := hdist f (hDbdd f hf)
    let V (j : ℕ) : ProbabilityMeasure X :=
      ⟨perturbationLaw (P theta0 : Measure X) (tau epsilon delta (i j)) f, hp (i j)⟩
    have hnon : 0 ≤ tangentDist F f := by unfold tangentDist; positivity
    have hu : Tendsto (fun j => tau epsilon delta (i j) *
        PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
          (U (i j)) (V j)) atTop (𝓝 (tangentDist F f)) := by
      have htveq (j : ℕ) :
          PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
            (U (i j)) (V j) = ⨆ A : {A : Set X // MeasurableSet A},
              |(U (i j) : Measure X).real A.val - (V j : Measure X).real A.val| := by
        unfold PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist iSup
        congr 1
        ext z
        constructor
        · rintro ⟨A, hA, rfl⟩
          exact ⟨⟨A, hA⟩, rfl⟩
        · rintro ⟨A, rfl⟩
          exact ⟨A.val, A.property, rfl⟩
      simp only [htveq]
      exact hlim.comp hi.tendsto_atTop
    obtain ⟨c, b, hc, hb, hcl, hbl, hpairs⟩ := finite_release_profile_28d92a98
      epsilon delta hprivacy M hM i hi hip (U ∘ i) V (hi.tendsto_atTop.eventually hg)
      kappa hkappa (hkappaLimit.comp hi.tendsto_atTop) (tangentDist F f) hnon hu
    let R (j : ℕ) : Measure (CompactOutput m) := releaseLaw (M (i j)) (V j)
    have hRp (j : ℕ) : IsProbabilityMeasure (R j) := hprob _ (hip j) (V j)
    have hR : WeaklyConverges R (Kbar f) := fun g =>
      (hDenseLimits f hf g).comp hr.tendsto_atTop
    have hLR : ∀ᶠ j : ℕ in atTop, ∀ A : Set (CompactOutput m), MeasurableSet A →
        (L ∘ r) j A ≤ ENNReal.ofReal (c j) * R j A + ENNReal.ofReal (b j) := by
      filter_upwards [hpairs] with j hj A hA using (hj A hA).1
    have hRL : ∀ᶠ j : ℕ in atTop, ∀ A : Set (CompactOutput m), MeasurableSet A →
        R j A ≤ ENNReal.ofReal (c j) * (L ∘ r) j A + ENNReal.ofReal (b j) := by
      filter_upwards [hpairs] with j hj A hA using (hj A hA).2
    intro A hA
    exact ⟨weak_profile_closure_5906cffb (L ∘ r) R W (Kbar f)
        (fun j => hLp (r j)) hRp hW hR c b _ _ hc hb hcl hbl hLR A hA,
      weak_profile_closure_5906cffb R (L ∘ r) (Kbar f) W
        hRp (fun j => hLp (r j)) hR hW c b _ _ hc hb hcl hbl hRL A hA⟩
  have hidentify (r : ℕ → ℕ) (hr : StrictMono r) (W : Measure (CompactOutput m))
      [IsProbabilityMeasure W] (hW : WeaklyConverges (L ∘ r) W) : W = Kbar F := by
    obtain ⟨a, ha, halim⟩ := hdense
    let d (k : ℕ) := tangentDist F (a k)
    let c (k : ℕ) := ENNReal.ofReal (Real.exp (kappa * d k))
    let b (k : ℕ) := ENNReal.ofReal (profileDelta kappa (d k))
    have hdl : Tendsto d atTop (𝓝 0) := by
      have hv := (continuous_subtype_val.tendsto F).comp halim
      have ht := (tendsto_const_nhds (x := F.val)).sub hv
      simpa [d, tangentDist, Function.comp_def] using ht.norm.const_mul (1 / 2 : ℝ)
    have hcl : Tendsto c atTop (𝓝 1) := by
      simpa [c, Function.comp_def] using
        ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto (kappa * 0)).comp (hdl.const_mul kappa))
    have hbcont : Continuous (profileDelta kappa) := by
      have he : Continuous (fun s : ℝ => Real.exp (kappa * s)) := by fun_prop
      exact continuous_const.mul (intervalIntegral.continuous_primitive he.intervalIntegrable 0)
    have hbl : Tendsto b atTop (𝓝 0) := by
      simpa [b, profileDelta] using ENNReal.tendsto_ofReal ((hbcont.tendsto 0).comp hdl)
    have hclose (x y : ℝ≥0∞) (hy : y ≠ ⊤)
        (hxy : ∀ k, x ≤ c k * (c k * y + b k) + b k) : x ≤ y := by
      have h1 : Tendsto (fun k => c k * y + b k) atTop (𝓝 y) := by
        simpa using (ENNReal.Tendsto.mul_const hcl (Or.inr hy)).add hbl
      have h2 : Tendsto (fun k => c k * (c k * y + b k) + b k) atTop (𝓝 y) := by
        simpa using (ENNReal.Tendsto.mul hcl (Or.inr hy) h1 (Or.inr (by simp))).add hbl
      exact ge_of_tendsto' h2 hxy
    apply Measure.ext
    intro A hA
    have hx (k : ℕ) := hsubprof r hr W hW (a k) (ha k) A hA
    have hy (k : ℕ) : Kbar (a k) A ≤ c k * Kbar F A + b k := by
      simpa [c, b, d, hsym (a k) F] using hKbar.2 (a k) F A hA
    have hz (k : ℕ) : Kbar F A ≤ c k * Kbar (a k) A + b k :=
      hKbar.2 F (a k) A hA
    apply le_antisymm
    · apply hclose _ _ (measure_lt_top (Kbar F) A).ne
      intro k
      exact (hx k).1.trans (add_le_add (mul_le_mul_right (hy k) (c k)) le_rfl)
    · apply hclose _ _ (measure_lt_top W A).ne
      intro k
      exact (hz k).trans (add_le_add (mul_le_mul_right (hx k).2 (c k)) le_rfl)
  letI : CompactSpace (ProbabilityMeasure (CompactOutput m)) := instCompactSpaceProbabilityMeasure
  let LP (j : ℕ) : ProbabilityMeasure (CompactOutput m) := ⟨L j, hLp j⟩
  intro g
  apply tendsto_def.mpr
  intro s hs
  by_contra hbad
  obtain ⟨q, hql, hq⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨v, hv, hvq⟩ := strictMono_subseq_of_tendsto_atTop hql
  obtain ⟨W, _, w, hw, hW⟩ := (isCompact_univ (X := ProbabilityMeasure (CompactOutput m))).tendsto_subseq
    (x := LP ∘ (q ∘ v)) (fun _ => Set.mem_univ _)
  let r := (q ∘ v) ∘ w
  have hr : StrictMono r := hvq.comp hw
  have hweak : WeaklyConverges (L ∘ r) (W : Measure (CompactOutput m)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW
  have heq := hidentify r hr (W : Measure (CompactOutput m)) hweak
  have hev := ((hweak g).eventually_mem (heq ▸ hs))
  exact (hev.and (Eventually.of_forall (fun j => hq (v (w j))))).exists.elim
    (fun _ hj => hj.2 hj.1)
  /- @proof-region region.root.a8d24b0bd53e end -/

end
end Statlib.Imported

