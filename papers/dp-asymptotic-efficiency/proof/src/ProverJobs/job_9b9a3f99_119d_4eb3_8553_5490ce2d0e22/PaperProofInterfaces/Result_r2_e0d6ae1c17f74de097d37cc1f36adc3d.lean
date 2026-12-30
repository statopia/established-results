import Lean
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.ExternalNodes.Node_6149309b33304cacbc7e
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Vocabulary
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.ProvedNodes
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Base

namespace PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2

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

theorem paper_48c2b9c471de4f22888891587f59e1f2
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
    (D : Set (TangentSpace (P theta0 : Measure X))) (hcount : D.Countable)
    (hdense : Dense D) (hzeroD : tangentZero (P theta0 : Measure X) ∈ D)
    (hbounded : ∀ f : TangentSpace (P theta0 : Measure X), f ∈ D → essentiallyBounded f)
    (Paux : ℕ → D → ProbabilityMeasure X)
    (hPaux : IsPerturbationFamily (P theta0) (tau epsilon delta) D Paux)
    (M : (n : ℕ) → Kernel (Fin n → X) (Vec m))
    (hMarkov : ∀ n : ℕ, IsMarkovKernel (M n))
    (hDP : ∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n)) :
    ∀ s : ℕ → ℕ, StrictMono s → (∀ j : ℕ, 0 < s j) →
      ∃ (r : ℕ → ℕ) (K : Kernel (TangentSpace (P theta0 : Measure X)) (CompactOutput m))
        (hK : IsMarkovKernel K),
        StrictMono r ∧ (∀ j : ℕ, 0 < s (r j)) ∧
        (∀ f : D,
          Tendsto (fun j : ℕ => @compactReleaseLaw X _ (s (r j)) m
            (M (s (r j))) (hMarkov (s (r j))) (Paux (s (r j)) f)) atTop
            (𝓝 (⟨K f.val, @IsMarkovKernel.isProbabilityMeasure _ _ _ _ K hK f.val⟩ :
              ProbabilityMeasure (CompactOutput m)))) ∧
        compactProfile kappa K
:= by
  /- @proof-region region.root.2da6b150f932 begin -/
  intro s hs hpos
  let Q (n : ℕ) (f : D) : ProbabilityMeasure (CompactOutput m) :=
    @compactReleaseLaw X _ n m (M n) (hMarkov n) (Paux n f)
  obtain ⟨r, L, hr, hL⟩ := simultaneous_weak_subsequence_5c7e4a9e
    D ⟨_, hzeroD⟩ hcount (fun j f => Q (s j) f)
  let q : ℕ → ℕ := s ∘ r
  have hq : Tendsto q atTop atTop := (hs.comp hr).tendsto_atTop
  have hqpos (j : ℕ) : 0 < q j := hpos (r j)
  have hQlim (f : D) : Tendsto (fun j => Q (q j) f) atTop (𝓝 (L f)) := hL f
  let k := kappaSeq epsilon delta
  have hk : ∀ᶠ n : ℕ in atTop, k n ∈ Set.Icc (0 : ℝ) 1 := by
    have ht : ∀ᶠ n : ℕ in atTop, 0 < tau epsilon delta n :=
      htau.eventually (eventually_gt_atTop (0 : ℝ))
    filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n htn hn
    have hγ : 0 < gamma (epsilon n) (delta n) := by
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      unfold tau at htn
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn'.le h)) htn
    have hε : 0 ≤ Real.exp (epsilon n) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (hprivacy n hn).1)
    have hδ : 0 ≤ delta n := (hprivacy n hn).2.1
    change 0 ≤ (Real.exp (epsilon n) - 1) / gamma (epsilon n) (delta n) ∧
      (Real.exp (epsilon n) - 1) / gamma (epsilon n) (delta n) ≤ 1
    refine ⟨div_nonneg hε hγ.le, (div_le_iff₀ hγ).2 ?_⟩
    simp only [one_mul, gamma]
    linarith
  have hProfile (f g : D) (A : Set (CompactOutput m)) (hA : MeasurableSet A) :
      (L f : Measure (CompactOutput m)) A ≤
        ENNReal.ofReal (Real.exp (kappa * tangentDist f.val g.val)) *
          (L g : Measure (CompactOutput m)) A +
        ENNReal.ofReal (profileDelta kappa (tangentDist f.val g.val)) := by
    let d := tangentDist f.val g.val
    have hd : 0 ≤ d := by unfold d tangentDist; positivity
    let C (n : ℕ) : ℝ := (1 + k n * d / (n : ℝ)) ^ n
    let B (n : ℕ) : ℝ := (1 - k n) * (∫ x in (0 : ℝ)..d,
      (1 + k n * x / (n : ℝ)) ^ (n - 1))
    let c := Real.exp (kappa * d)
    let b := profileDelta kappa d
    have hlim : Tendsto (fun n => (C n, B n)) atTop (𝓝 (c, b)) := by
      refine (profile_coefficient_limits_dc6ff9cf k kappa hkappaLimit hkappa hk d hd
        (C 0, B 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp only [if_neg hn.ne', C, B]
    have hcompare := perturbation_finite_profile_27f8bffe (P theta0) epsilon delta
      D Paux hPaux hprivacy M hDP f g
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (hk.and hcompare))
    let t (j : ℕ) := j + N
    have ht : Tendsto t atTop atTop := by
      apply StrictMono.tendsto_atTop
      intro i j hij
      change i + N < j + N
      omega
    have htN (j : ℕ) : N ≤ t j := by
      dsimp [t]
      omega
    have hC (j : ℕ) : 1 ≤ C (q (t j)) := by
      have hx := (hN (t j) (htN j)).1.1
      exact one_le_pow₀ (by
        have hh : 0 ≤ k (q (t j)) * d / (q (t j) : ℝ) := by positivity
        linarith)
    have hB (j : ℕ) : 0 ≤ B (q (t j)) := by
      have hx := (hN (t j) (htN j)).1
      change 0 ≤ (1 - k (q (t j))) * _
      refine mul_nonneg (sub_nonneg.mpr hx.2) (intervalIntegral.integral_nonneg hd ?_)
      intro x hx'
      have hx0 : 0 ≤ x := hx'.1
      have hk0 : 0 ≤ k (q (t j)) := hx.1
      positivity
    have hc : 1 ≤ c := Real.one_le_exp (mul_nonneg hkappa.1 hd)
    have hb : 0 ≤ b := by
      unfold b profileDelta
      exact mul_nonneg (sub_nonneg.mpr hkappa.2)
        (intervalIntegral.integral_nonneg hd (fun x _ => by positivity))
    have himp (j : ℕ) (S : Set (CompactOutput m)) (hS : MeasurableSet S) :
        (Q (q (t j)) f : Measure (CompactOutput m)).real S ≤
          C (q (t j)) * (Q (q (t j)) g : Measure (CompactOutput m)).real S +
            B (q (t j)) :=
      (hN (t j) (htN j)).2 (hqpos (t j)) S hS
    letI : PolishSpace (CompactOutput m) := by
      have hdim : Module.finrank ℝ (Vec m) + 1 = Fintype.card (Fin (m + 1)) := by
        simp only [Vec, finrank_euclideanSpace, Fintype.card_fin]
      letI : PolishSpace ↑(Metric.sphere (0 : Vec (m + 1)) 1) :=
        Metric.isClosed_sphere.polishSpace
      exact (onePointEquivSphereOfFinrankEq (ι := Fin (m + 1)) hdim).isClosedEmbedding.polishSpace
    have hreal := _root_.PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported.paper_aa287005286d4281ab8cc578f24831df
      (fun j => Q (q (t j)) f) (fun j => Q (q (t j)) g) (L f) (L g)
      (fun j => C (q (t j))) (fun j => B (q (t j))) c b
      ((hQlim f).comp ht) ((hQlim g).comp ht) hC hB hc hb
      (hlim.fst_nhds.comp (hq.comp ht)) (hlim.snd_nhds.comp (hq.comp ht)) himp A hA
    have hc0 : 0 ≤ c := by linarith
    have hh := ENNReal.ofReal_le_ofReal hreal
    simp only [Measure.real] at hh
    rw [ENNReal.ofReal_add (mul_nonneg hc0 ENNReal.toReal_nonneg) hb,
      ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal (measure_ne_top (L f : Measure _) A),
      ENNReal.ofReal_toReal (measure_ne_top (L g : Measure _) A)] at hh
    exact hh
  obtain ⟨K, hK, hKagree, hKprof⟩ :=
    extend_dense_profile_kernel_b65049fc (P theta0) D hdense kappa hkappa L hProfile
  refine ⟨r, K, hK, hr, hqpos, ?_, hKprof⟩
  intro f
  have heq : (⟨K f.val, @IsMarkovKernel.isProbabilityMeasure _ _ _ _ K hK f.val⟩ :
      ProbabilityMeasure (CompactOutput m)) = L f :=
    ProbabilityMeasure.toMeasure_injective (hKagree f)
  rw [heq]
  exact hQlim f
  /- @proof-region region.root.2da6b150f932 end -/

end Statlib.Imported

-- Paper root revision 311dfb67-f09d-40d7-9e47-3c3a787f4881

