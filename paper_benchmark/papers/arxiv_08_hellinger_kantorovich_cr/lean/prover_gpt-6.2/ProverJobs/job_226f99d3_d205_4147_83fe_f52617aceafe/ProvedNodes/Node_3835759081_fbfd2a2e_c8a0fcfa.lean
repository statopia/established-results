import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_measurable_measure_family_of_smooth_tests_fbfd2a2e : ∀ (m : ℕ) (mu : Set.Icc (0 : ℝ) 1 → Measure (HKSpace m))
    (hprob : ∀ t : Set.Icc (0 : ℝ) 1, mu t Set.univ = 1)
    (htest : ∀ f : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      Continuous (fun t : Set.Icc (0 : ℝ) 1 => ∫ x, f x ∂(mu t))),
    ∀ B : Set (HKSpace m), MeasurableSet B →
      Measurable (fun t : Set.Icc (0 : ℝ) 1 => mu t B) := by
  /- @proof-region region.target-node.session.be3669bca037c032 begin -/
  classical
  intro m mu hprob htest
  have hfinite (t : Set.Icc (0 : ℝ) 1) : IsFiniteMeasure (mu t) :=
    ⟨by rw [hprob]; norm_num⟩
  have hopen : ∀ O : Set (HKSpace m), IsOpen O → Measurable (fun t => mu t O) := by
    intro O hO
    have hbump (x : O) : ∃ b : ContDiffBump (x : HKSpace m), Metric.ball (x : HKSpace m) b.rOut ⊆ O := by
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO (x : HKSpace m) x.property
      exact ⟨⟨r / 2, r, by linarith, by linarith⟩, hrO⟩
    choose b hb using hbump
    have hcut (K : Set (HKSpace m)) (hK : IsCompact K) (hKO : K ⊆ O) :
        ∃ f : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∉ O, f x = 0) ∧ (∀ x ∈ K, f x = 1) := by
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover
        (fun x : O => Metric.ball (x : HKSpace m) (b x).rIn)
        (fun _ => Metric.isOpen_ball) (by
          intro x hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hKO hx⟩, by simpa using (b ⟨x, hKO hx⟩).rIn_pos⟩)
      let f : HKSpace m → ℝ := fun y => 1 - ∏ x ∈ s, (1 - b x y)
      have hbzero (x : O) (y : HKSpace m) (hy : y ∉ Metric.ball (x : HKSpace m) (b x).rOut) :
          b x y = 0 := by
        rw [← (b x).support_eq] at hy
        simpa using hy
      have hzero (y : HKSpace m) (hy : ∀ x ∈ s, b x y = 0) : f y = 0 := by
        have hp : ∏ x ∈ s, (1 - b x y) = 1 := Finset.prod_eq_one (by
          intro x hx
          simp [hy x hx])
        simp [f, hp]
      refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
      · exact contDiff_const.sub (contDiff_prod (fun x _ => contDiff_const.sub (b x).contDiff))
      · let C : Set (HKSpace m) := ⋃ x : (↑s : Set O), closure (Function.support (b x.val))
        have hC : IsCompact C := isCompact_iUnion (fun x => (b x.val).hasCompactSupport)
        change IsCompact (closure (Function.support f))
        refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
        intro y hy
        by_contra hyC
        apply hy
        refine hzero y (fun x hx => hbzero x y ?_)
        intro hyx
        apply hyC
        refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, subset_closure ?_⟩
        rwa [(b x).support_eq]
      · intro y
        have hn (x : O) : 0 ≤ 1 - b x y := sub_nonneg.mpr (b x).le_one
        have hl (x : O) : 1 - b x y ≤ 1 := by linarith [(b x).nonneg (x := y)]
        exact ⟨sub_nonneg.mpr (Finset.prod_le_one (fun x _ => hn x) (fun x _ => hl x)),
          by linarith [Finset.prod_nonneg (s := s) (fun x _ => hn x)]⟩
      · intro y hy
        exact hzero y (fun x _ => hbzero x y (fun h => hy (hb x h)))
      · intro y hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hy)
        obtain ⟨hxs, hxy⟩ := Set.mem_iUnion.mp hx
        have h1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy)
        have hp : ∏ z ∈ s, (1 - b z y) = 0 := Finset.prod_eq_zero hxs (by simp [h1])
        simp [f, hp]
    exact LowerSemicontinuous.measurable (f := fun t => mu t O) <| by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      refine isOpen_iff_mem_nhds.mpr ?_
      intro t ht
      change a < mu t O at ht
      have hcompact : ∃ K : Set (HKSpace m), K ⊆ O ∧ IsCompact K ∧ a < mu t K := by
        by_contra! h
        apply (not_le_of_gt ht)
        rw [(innerRegularWRT_isCompact_isOpen (mu t)).measure_eq_iSup hO]
        exact iSup_le (fun K => iSup_le (fun hKO => iSup_le (fun hK => h K hKO hK)))
      obtain ⟨K, hKO, hK, haK⟩ := hcompact
      obtain ⟨f, hfs, hfc, hf01, hfO, hfK⟩ := hcut K hK hKO
      let F : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ := fun u => ENNReal.ofReal (∫ x, f x ∂(mu u))
      have hF : Continuous F := ENNReal.continuous_ofReal.comp (htest f hfs hfc)
      have hF_eq (u : Set.Icc (0 : ℝ) 1) : F u = ∫⁻ x, ENNReal.ofReal (f x) ∂(mu u) :=
        ofReal_integral_eq_lintegral_ofReal (hfs.continuous.integrable_of_hasCompactSupport hfc)
          (Filter.Eventually.of_forall fun x => (hf01 x).1)
      have hInd (u : Set.Icc (0 : ℝ) 1) (A : Set (HKSpace m)) (hA : MeasurableSet A) :
          (∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(mu u)) = mu u A := by
        rw [lintegral_indicator hA, lintegral_const, one_mul, Measure.restrict_apply_univ]
      have hFK : mu t K ≤ F t := by
        rw [hF_eq, ← hInd t K hK.isClosed.measurableSet]
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K <;> simp [hx, hfK]
      have hFO (u : Set.Icc (0 : ℝ) 1) : F u ≤ mu u O := by
        rw [hF_eq, ← hInd u O hO.measurableSet]
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ O
        · simpa [hx] using ENNReal.ofReal_le_ofReal (hf01 x).2
        · simp [hx, hfO x hx]
      exact Filter.mem_of_superset ((hF.isOpen_preimage (Set.Ioi a) isOpen_Ioi).mem_nhds
        (show a < F t from haK.trans_le hFK)) (fun u hu =>
          (show a < F u from hu).trans_le (hFO u))
  apply MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable (fun t => mu t B))
    (s := {O : Set (HKSpace m) | IsOpen O})
  · exact BorelSpace.measurable_eq
  · exact isPiSystem_isOpen
  · simpa using (measurable_const (a := (0 : ℝ≥0∞)))
  · exact hopen
  · intro B hB hmeas
    have hEq : (fun t => mu t Bᶜ) = (fun t => 1 - mu t B) := by
      funext t
      rw [measure_compl hB (measure_ne_top (mu t) B), hprob]
    rw [hEq]
    fun_prop
  · intro f hdisj hf hm
    have hEq : (fun t => mu t (⋃ i, f i)) = (fun t => ∑' i, mu t (f i)) := by
      funext t
      exact measure_iUnion hdisj hf
    rw [hEq]
    fun_prop
  /- @proof-region region.target-node.session.be3669bca037c032 end -/

end

end Statlib.Imported

