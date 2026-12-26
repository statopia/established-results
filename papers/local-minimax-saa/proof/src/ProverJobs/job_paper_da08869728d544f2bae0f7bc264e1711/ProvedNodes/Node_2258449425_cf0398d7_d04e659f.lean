import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.ProvedNodes.Node_3492213747_55eb8a39_6cd75c26
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.ExternalNodes.Node_103826e30030eda123b2



namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem local_gaussian_experiment_tv_cf0398d7 : ∀ (d n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) (mu : Vec d)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper),
    let D : Set (Vec d × Mat d) :=
      Set.prod {t : Vec d | ‖t‖ ≤ M} (covClass d lower upper)
    let P (theta : Vec d × Mat d) : Measure (Fin n → Vec d) :=
      sampleLaw n (localMean n mu theta.1) theta.2
    ∀ (ref : Vec d × Mat d), ref ∈ D →
      Filter.Tendsto
        (fun theta : Vec d × Mat d =>
          ⨆ B : {s : Set (Fin n → Vec d) // MeasurableSet s},
            ENNReal.ofReal |(P theta).real B.val - (P ref).real B.val|)
        (nhdsWithin ref D) (nhds (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.569a4b9b50da80df begin -/
  classical
  intro d n hn M hM mu lower upper hLower hBounds D P ref href
  let X := Fin n → Vec d
  let V : Measure X := Measure.pi (fun _ : Fin n => (volume : Measure (Vec d)))
  let p : (Vec d × Mat d) → X → ENNReal := fun theta x => ENNReal.ofReal
    (∏ i : Fin n,
      Real.exp (-(quadratic (theta.2⁻¹) (x i - localMean n mu theta.1)) / 2) /
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (Matrix.det theta.2)))
  have hlaw (theta : Vec d × Mat d) (h : theta ∈ D) :
      IsProbabilityMeasure (P theta) ∧ P theta = V.withDensity (p theta) := by
    have hh := local_gaussian_sample_density_55eb8a39 d n hn
      (localMean n mu theta.1) lower upper hLower hBounds theta.2 h.2
    exact ⟨hh.1, hh.2.1⟩
  have hmass (theta : Vec d × Mat d) (h : theta ∈ D) :
      (∫⁻ x, p theta x ∂V) = 1 := by
    letI : IsProbabilityMeasure (P theta) := (hlaw theta h).1
    have he := MeasureTheory.withDensity_apply (μ := V) (p theta) MeasurableSet.univ
    have hu : P theta Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [← (hlaw theta h).2] at he
    rw [hu] at he
    simpa using he.symm
  have hcoord (j : Fin d) : Continuous (fun y : Vec d => y.ofLp j) :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hquad : Continuous (fun z : Mat d × Vec d => quadratic z.1 z.2) := by
    unfold quadratic
    have hc (i j : Fin d) : Continuous (fun z : Mat d × Vec d => z.2.ofLp i * z.1 i j * z.2.ofLp j) := by
      exact (((hcoord i).comp continuous_snd).mul
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
        ((hcoord j).comp continuous_snd)
    fun_prop
  have hp_meas (theta : Vec d × Mat d) : Measurable (p theta) := by
    apply Continuous.measurable
    apply ENNReal.continuous_ofReal.comp
    apply continuous_finset_prod _
    intro i hi
    have hy : Continuous (fun x : X => x i - localMean n mu theta.1) :=
      (continuous_apply i).sub continuous_const
    have hpair : Continuous (fun x : X => (theta.2⁻¹, x i - localMean n mu theta.1)) := by fun_prop
    have hq := hquad.comp hpair
    exact (Real.continuous_exp.comp (hq.neg.div_const 2)).div_const _
  have hpd : ref.2.PosDef := by
    have hr : ref.2 ∈ covClass d lower upper := href.2
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · change ref.2.conjTranspose = ref.2
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hr.1
    · intro u hu
      let y : Vec d := WithLp.toLp 2 u
      have hy : y ≠ 0 := by
        intro he
        apply hu
        have hh := congrArg (fun v : Vec d => v.ofLp) he
        simpa [y] using hh
      have hl : 0 < lower * ‖y‖ ^ (2 : ℕ) := by positivity
      have h := hl.trans_le (hr.2 y).1
      simpa [quadratic, y, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
  have hdet := hpd.det_pos
  have hinv : ContinuousAt (fun A : Mat d => A⁻¹) ref.2 := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    fun_prop (disch := exact hdet.ne')
  have hp_lim (x : X) : Filter.Tendsto (fun theta => p theta x)
      (nhdsWithin ref D) (nhds (p ref x)) := by
    let den : Mat d → ℝ := fun A => (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (Matrix.det A)
    have hd : Continuous den := by unfold den; fun_prop
    have hd0 : den ref.2 ≠ 0 := by unfold den; positivity
    let g : (Mat d × Vec d) → ℝ := fun z => ∏ i : Fin n,
      Real.exp (-(quadratic z.1 (x i - localMean n mu z.2)) / 2)
    have hg : Continuous g := by
      apply continuous_finset_prod _
      intro i hi
      have hpair : Continuous (fun z : Mat d × Vec d => (z.1, x i - localMean n mu z.2)) := by
        unfold localMean
        fun_prop
      exact Real.continuous_exp.comp ((hquad.comp hpair).neg.div_const 2)
    have hi : ContinuousAt (fun theta : Vec d × Mat d => (theta.2⁻¹, theta.1)) ref :=
      (hinv.comp continuous_snd.continuousAt).prodMk continuous_fst.continuousAt
    have hq : ContinuousAt (fun theta : Vec d × Mat d => den theta.2 ^ n) ref := by fun_prop
    have hdN : den ref.2 ^ n ≠ 0 := pow_ne_zero _ hd0
    have ht := ENNReal.continuous_ofReal.continuousAt.comp ((hg.continuousAt.comp hi).div hq hdN)
    have he : (fun theta : Vec d × Mat d => p theta x) =
        fun theta => ENNReal.ofReal (g (theta.2⁻¹, theta.1) / den theta.2 ^ n) := by
      funext theta
      simp [p, g, den, Finset.prod_div_distrib]
    have hv := congrFun he ref
    rw [he, hv]
    exact ht.continuousWithinAt
  let q : (Vec d × Mat d) → X → ENNReal := fun theta x => min (p theta x) (p ref x)
  let overlap : (Vec d × Mat d) → ENNReal := fun theta => ∫⁻ x, q theta x ∂V
  have hqm (theta : Vec d × Mat d) : Measurable (q theta) :=
    (hp_meas theta).min (hp_meas ref)
  have hol (theta : Vec d × Mat d) : overlap theta ≤ 1 := by
    rw [← hmass ref href]
    exact lintegral_mono (fun x => min_le_right _ _)
  have holfin (theta : Vec d × Mat d) : overlap theta ≠ ⊤ := by
    exact ne_of_lt ((hol theta).trans_lt (by simp))
  have hol_lim : Filter.Tendsto overlap (nhdsWithin ref D) (nhds 1) := by
    apply Filter.tendsto_of_seq_tendsto
    intro u hu
    have hh := tendsto_lintegral_of_dominated_convergence (μ := V)
      (F := fun k => q (u k)) (f := p ref) (p ref)
      (fun k => hqm (u k)) (fun k => Filter.Eventually.of_forall (fun x => min_le_right _ _))
      (by rw [hmass ref href]; simp)
      (Filter.Eventually.of_forall (fun x => by
        simpa [q] using ((hp_lim x).comp hu).min
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => p ref x) _ (nhds (p ref x)))))
    simpa only [hmass ref href] using hh
  let err : (Vec d × Mat d) → ENNReal := fun theta => ENNReal.ofReal (1 - (overlap theta).toReal)
  have herr : Filter.Tendsto err (nhdsWithin ref D) (nhds 0) := by
    have hh := (ENNReal.tendsto_toReal (a := 1) (by simp)).comp hol_lim
    have hh' := (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    simpa [err, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh'
  have hbound (theta : Vec d × Mat d) (h : theta ∈ D) :
      (⨆ B : {s : Set X // MeasurableSet s},
        ENNReal.ofReal |(P theta).real B.val - (P ref).real B.val|) ≤ err theta := by
    apply iSup_le
    intro B
    let t : ENNReal := ∫⁻ x in B.val, q theta x ∂V
    have ht : t ≤ overlap theta := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    have htfin : t ≠ ⊤ := ne_of_lt (lt_of_le_of_lt ht (lt_top_iff_ne_top.mpr (holfin theta)))
    have hlocal (eta : Vec d × Mat d) (he : eta ∈ D) (hq : q theta ≤ p eta) :
        0 ≤ (P eta).real B.val - t.toReal ∧
        (P eta).real B.val - t.toReal ≤ 1 - (overlap theta).toReal := by
      let a : ENNReal := ∫⁻ x in B.val, p eta x - q theta x ∂V
      have ha : a ≤ 1 - overlap theta := by
        calc
          a ≤ ∫⁻ x, p eta x - q theta x ∂V :=
            lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
          _ = 1 - overlap theta := by
            rw [lintegral_sub (hqm theta) (holfin theta) (Filter.Eventually.of_forall hq), hmass eta he]
      have hf : (1 : ENNReal) - overlap theta ≠ ⊤ := ENNReal.sub_ne_top (by simp)
      have haf : a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt ha (lt_top_iff_ne_top.mpr hf))
      have hsum : P eta B.val = t + a := by
        rw [(hlaw eta he).2, withDensity_apply _ B.property]
        change (∫⁻ x in B.val, p eta x ∂V) =
          (∫⁻ x in B.val, q theta x ∂V) + (∫⁻ x in B.val, p eta x - q theta x ∂V)
        rw [← lintegral_add_left (hqm theta)]
        congr 1
        funext x
        exact (add_comm _ _).trans (tsub_add_cancel_of_le (hq x)) |>.symm
      have hs : ((1 : ENNReal) - overlap theta).toReal = 1 - (overlap theta).toReal := by
        have heq := congrArg ENNReal.toReal (tsub_add_cancel_of_le (hol theta))
        rw [ENNReal.toReal_add hf (holfin theta)] at heq
        simpa using (eq_sub_of_add_eq heq)
      have hab := (ENNReal.toReal_le_toReal haf hf).mpr ha
      rw [hs] at hab
      unfold Measure.real
      rw [hsum, ENNReal.toReal_add htfin haf]
      constructor
      · linarith [show 0 ≤ a.toReal by positivity]
      · linarith
    have h1 := hlocal theta h (fun x => min_le_left _ _)
    have h2 := hlocal ref href (fun x => min_le_right _ _)
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [self_mem_nhdsWithin (a := ref) (s := D)] with theta h
    exact hbound theta h
  /- @proof-region region.target-node.session.569a4b9b50da80df end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
