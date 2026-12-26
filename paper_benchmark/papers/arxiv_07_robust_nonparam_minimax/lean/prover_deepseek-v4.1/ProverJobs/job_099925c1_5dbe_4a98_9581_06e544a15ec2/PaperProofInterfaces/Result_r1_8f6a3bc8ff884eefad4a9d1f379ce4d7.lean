import Lean
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.ExternalNodes.Node_7ef47e1dd27a582baac1
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Vocabulary
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.ProvedNodes
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Base

namespace PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib
noncomputable section

theorem paper_430c515445314a6ea54aa2d5f4ff575a :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℝ), 0 < L →
      ∀ (sigma : ℝ), 0 < sigma →
      ∀ (c : ℝ), (3 : ℝ) ≤ c / 2 - 1 →
      ∀ (p : ℕ) (chi : Set (Fin p → ℝ)), MeasurableSet chi →
      ∀ (μ : Measure (Covariate p chi)), IsProbabilityMeasure μ →
      ∀ (F : Set (Func p chi)),
        (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ) →
        IsStarShaped F →
        BernsteinMoment μ L F →
      ∀ (d : ℝ), IsFiniteL2Diameter μ F d →
      ∀ (n : ℕ), 1 ≤ n → Even n →
      ∀ (eps : ℝ), 0 ≤ eps → eps < (1 : ℝ) / 2 →
      ∀ (rho : ℝ), 0 < rho → rho < 1 →
        Real.exp (-((n : ℝ) / 2)) / 4 ≤ rho →
        trimmingZeta n eps rho < (1 : ℝ) / 4 →
      ∀ (fstar : Func p chi), fstar ∈ F →
      ∀ (PxiX : Measure (ℝ × Covariate p chi)),
        IsAdmissibleNoiseLaw μ sigma PxiX →
      ∀ (f : Func p chi), f ∈ F →
      ∀ (g : Func p chi), g ∈ F →
      ∀ (delta : ℝ), 0 < delta →
        l2Dist μ g fstar ≤ delta →
        (c / 2 - 1) * delta ≤ l2Dist μ f g →
      ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
        IsStrongAdversary eps fstar PxiX Q →
        (1 - rho) ≤ Q.real {q : ObsSample p chi n × ObsSample p chi n |
          |trimmedMeanZeta μ n (trimmingZeta n eps rho) q.2 f g
             - expectedNormalizedLossDiff μ fstar f g PxiX|
          ≤ K * Real.sqrt (L + sigma ^ 2) *
              (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))}
:= by
  /- @proof-region region.root.b8c47938d498 begin -/
  refine ⟨100, by norm_num, ?_⟩
  intro L hL sigma hsigma c hc p chi hchi μ hμ F hF hStar hBern d hd n hn heven eps heps0 hepslt rho hrho0 hrho1 hrhoexp hzeta fstar hfstar PxiX hnoise f hf g hg delta hdelta hgdelta hfgdelta Q hQ
  have hfm : Measurable f := (hF f hf).1
  have hgm : Measurable g := (hF g hg).1
  have hvd := normalized_loss_diff_variance_86cc5508 L hL sigma hsigma c hc p chi μ hμ F hF hBern fstar hfstar PxiX hnoise f hf g hg delta hdelta hgdelta hfgdelta
  dsimp only at hvd
  obtain ⟨hr, hWmem, hWint, hmW_eq, hVle, hsdle⟩ := hvd
  let ν0 : Measure (Covariate p chi × ℝ) := cleanObservationLaw fstar PxiX
  let W : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
  let mW : ℝ := ∫ obs, W obs ∂ν0
  let νW : Measure ℝ := ν0.map W
  let ν : Measure ℝ := νW.map (fun x : ℝ => x - mW)
  let A : ObsSample p chi n → (Fin n → ℝ) := fun s i => W (s i)
  let Phi : ObsSample p chi n × ObsSample p chi n → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun q => (A q.1, A q.2)
  let R : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := Q.map Phi
  let shift : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => u i - mW
  let Rshift : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
    R.map (fun xy => (shift xy.1, shift xy.2))
  have hpush := scalar_strong_contamination_pushforward_cf462804 p chi n eps μ hμ f g hfm hgm hr fstar PxiX Q hQ
  dsimp only [W, A, Phi, R] at hpush
  obtain ⟨hRprob, hRmarg, hRadv⟩ := hpush
  have hPprob : IsProbabilityMeasure PxiX := hnoise.1
  have hfstarm : Measurable fstar := (hF fstar hfstar).1
  have hclean_meas : Measurable
      (fun z : ℝ × Covariate p chi => (z.2, fstar z.2 + z.1)) :=
    measurable_snd.prod ((hfstarm.comp measurable_snd).add measurable_fst)
  have hν0prob : IsProbabilityMeasure ν0 := by
    constructor
    dsimp only [ν0, cleanObservationLaw]
    rw [Measure.map_apply hclean_meas MeasurableSet.univ]
    simp [hPprob.measure_univ]
  have hobs2 : Measurable (fun obs : Covariate p chi × ℝ => obs.2) := measurable_snd
  have hfobs : Measurable (fun obs : Covariate p chi × ℝ => f obs.1) := hfm.comp measurable_fst
  have hgobs : Measurable (fun obs : Covariate p chi × ℝ => g obs.1) := hgm.comp measurable_fst
  have hnum_meas : Measurable (fun obs : Covariate p chi × ℝ =>
      (obs.2 - f obs.1) ^ 2 - (obs.2 - g obs.1) ^ 2) := by
    have h1 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - f obs.1) :=
      hobs2.sub hfobs
    have h2 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - g obs.1) :=
      hobs2.sub hgobs
    simpa only [pow_two] using (h1.mul h1).sub (h2.mul h2)
  have hWmeas : Measurable W := by
    dsimp only [W, normalizedLossDiff]
    exact hnum_meas.div measurable_const
  have hWintν0 : Integrable W ν0 := by
    simpa [ν0, W, cleanObservationLaw] using hWint
  have hsubint : Integrable (fun obs : Covariate p chi × ℝ => W obs - mW) ν0 :=
    hWintν0.sub (integrable_const mW)
  have hmean_shiftW : ∫ obs : Covariate p chi × ℝ, (W obs - mW) ∂ν0 = 0 := by
    rw [integral_sub hWintν0 (integrable_const mW)]
    simp [mW]
  have hνWprob : IsProbabilityMeasure νW := by
    constructor
    dsimp only [νW]
    rw [Measure.map_apply hWmeas MeasurableSet.univ]
    simp [hν0prob.measure_univ]
  have hscalar_shift_meas : Measurable (fun x : ℝ => x - mW) :=
    measurable_id.sub measurable_const
  have hνmean : ∫ x : ℝ, x ∂ν = 0 := by
    dsimp only [ν, νW]
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [integral_map hWmeas.aemeasurable (by fun_prop)]
    exact hmean_shiftW
  have hνsq_val : ∫ x : ℝ, x ^ 2 ∂ν = ∫ obs : Covariate p chi × ℝ, (W obs - mW) ^ 2 ∂ν0 := by
    dsimp only [ν, νW]
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [integral_map hWmeas.aemeasurable (by fun_prop)]
  have hVnonneg : 0 ≤ ∫ obs : Covariate p chi × ℝ, (W obs - mW) ^ 2 ∂ν0 :=
    integral_nonneg (fun obs => sq_nonneg (W obs - mW))
  let sigmaX : ℝ := Real.sqrt (∫ obs : Covariate p chi × ℝ, (W obs - mW) ^ 2 ∂ν0)
  have hsigma_nonneg : 0 ≤ sigmaX := Real.sqrt_nonneg _
  have hνvar : ∫ x : ℝ, (x - 0) ^ 2 ∂ν = sigmaX ^ 2 := by
    have hzero : (fun x : ℝ => (x - 0) ^ 2) = fun x : ℝ => x ^ 2 := by
      funext x
      norm_num
    rw [hzero, hνsq_val]
    exact (Real.sq_sqrt hVnonneg).symm
  have hνint_abs : Integrable (fun x : ℝ => |x|) ν := by
    have hmapint1 : Integrable (fun x : ℝ => |x - mW|) νW := by
      dsimp only [νW]
      exact (integrable_map_measure (by fun_prop) hWmeas.aemeasurable).2 hsubint.abs
    dsimp only [ν]
    exact (integrable_map_measure (by fun_prop) hscalar_shift_meas.aemeasurable).2 hmapint1
  have hνint : Integrable (fun x : ℝ => |x - 0|) ν := by
    simpa using hνint_abs
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [Measure.map_apply hscalar_shift_meas MeasurableSet.univ]
    simp [hνWprob.measure_univ]
  have hshift_meas : Measurable (fun u : Fin n → ℝ => fun i : Fin n => u i - mW) := by
    fun_prop
  have hdual_shift_meas : Measurable
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        ((fun u : Fin n → ℝ => fun i => u i - mW) xy.1,
         (fun u : Fin n → ℝ => fun i => u i - mW) xy.2)) := by
    exact hshift_meas.comp measurable_fst |>.prod (hshift_meas.comp measurable_snd)
  have hRshift_prob : IsProbabilityMeasure Rshift := by
    constructor
    dsimp only [Rshift]
    rw [Measure.map_apply hdual_shift_meas MeasurableSet.univ]
    simp [hRprob.measure_univ]
  have hRshift_marg : Rshift.map Prod.fst = Measure.pi (fun _ : Fin n => ν) := by
    dsimp only [Rshift]
    rw [Measure.map_map (by fun_prop) hdual_shift_meas]
    have hcomp : Prod.fst ∘
        (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (shift xy.1, shift xy.2)) = shift ∘ Prod.fst := rfl
    rw [hcomp]
    rw [← Measure.map_map hshift_meas measurable_fst]
    rw [hRmarg]
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => νW)
      (f := fun _ : Fin n => (fun x : ℝ => x - mW))
      (fun _ => hscalar_shift_meas.aemeasurable)
    simpa [ν] using hpi
  let kadv : ℕ := Nat.floor (eps * (n : ℝ))
  let Sad : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {xy | (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤ kadv}
  have hRadvS : R Sad = 1 := by
    simpa only [Sad, kadv] using hRadv
  let cntR : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun xy => ∑ i : Fin n, if xy.1 i = xy.2 i then (0 : ℝ) else 1
  have hEqSet : ∀ i : Fin n,
      MeasurableSet {xy : (Fin n → ℝ) × (Fin n → ℝ) | xy.1 i = xy.2 i} := by
    intro i
    have hcont1 : Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => xy.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hcont2 : Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => xy.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact (isClosed_eq hcont1 hcont2).measurableSet
  have hterm : ∀ i : Fin n, Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      if xy.1 i = xy.2 i then (0 : ℝ) else 1) := by
    intro i
    exact Measurable.ite (hEqSet i) measurable_const measurable_const
  have hcnt_meas : Measurable cntR := by
    dsimp only [cntR]
    simpa using Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => hterm i)
  have hcnt_eq : ∀ xy : (Fin n → ℝ) × (Fin n → ℝ),
      cntR xy = ((Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card : ℝ) := by
    intro xy
    dsimp only [cntR]
    rw [show (∑ i : Fin n, if xy.1 i = xy.2 i then (0 : ℝ) else 1) =
          ∑ i : Fin n, (if xy.1 i ≠ xy.2 i then (1 : ℝ) else 0) by
      exact Finset.sum_congr rfl (fun i _ => by
        by_cases h : xy.1 i = xy.2 i <;> simp [h])]
    rw [← Finset.sum_filter]
    simp
  have hSad_meas : MeasurableSet Sad := by
    have hpre : MeasurableSet (cntR ⁻¹' Set.Iic ((kadv : ℕ) : ℝ)) :=
      measurableSet_Iic.preimage hcnt_meas
    convert hpre using 1
    ext xy
    simp only [Set.mem_preimage, Set.mem_Iic, Sad, Set.mem_setOf_eq]
    rw [hcnt_eq xy]
    exact (Nat.cast_le (α := ℝ)).symm
  have hTpre : (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (shift xy.1, shift xy.2)) ⁻¹' Sad = Sad := by
    ext xy
    simp only [Set.mem_preimage, Sad, Set.mem_setOf_eq]
    have hfilter :
        Finset.univ.filter (fun i : Fin n => shift xy.1 i ≠ shift xy.2 i) =
        Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i) := by
      apply Finset.ext
      intro i
      simp [shift]
    rw [hfilter]
  have hRshiftS : Rshift Sad = 1 := by
    dsimp only [Rshift]
    rw [Measure.map_apply hdual_shift_meas hSad_meas, hTpre]
    exact hRadvS
  have hRshift_adv : ∀ᵐ xy ∂ Rshift,
      (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤ Nat.floor (eps * (n : ℝ)) := by
    have hpred : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
        (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤ kadv) := by
      apply measurable_to_prop
      have hset :
          (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤ kadv) ⁻¹' {True} = Sad := by
        ext xy
        simp [Sad]
      rw [hset]
      exact hSad_meas
    exact (MeasureTheory.ae_iff_prob_eq_one hpred).2 hRshiftS
  have hzeta_ext : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < (1 : ℝ) / 4 := by
    simpa [trimmingZeta] using hzeta
  have hext := ExternalRevision_1b8b6ccfb72d9a8d8086cf5f3ca1ece0e651bf223f160d8833cf3496342a4c10.citation n hn heven ν hνprob 0 hνmean sigmaX hsigma_nonneg hνvar hνint eps heps0 hepslt rho hrho0 hrho1 hrhoexp hzeta_ext Rshift hRshift_prob hRshift_marg hRshift_adv
  have hExtProb := hext.2
  dsimp only at hExtProb
  obtain ⟨r_even, hr_even⟩ := heven
  have hnRpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hm_cast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    have hn_eq_two : n = 2 * r_even := by omega
    rw [hn_eq_two]
    norm_num
  have hmpos : 0 < n / 2 := by omega
  have hnm : n - n / 2 = n / 2 := by omega
  have hratio_gt_one : (1 : ℝ) < 4 / rho := by
    exact (one_lt_div hrho0).2 (by linarith)
  have hlogpos : 0 < Real.log (4 / rho) := Real.log_pos hratio_gt_one
  let zeta : ℝ := trimmingZeta n eps rho
  have hζ_lt_quarter : zeta < (1 : ℝ) / 4 := by
    simpa [zeta] using hzeta
  have hζ_lt_one : zeta < 1 := by linarith
  have hζ_nonneg : 0 ≤ zeta := by
    dsimp only [zeta, trimmingZeta]
    have h8 : 0 ≤ 8 * eps := mul_nonneg (by norm_num) heps0
    have h24 : 0 ≤ 24 * Real.log (4 / rho) := mul_nonneg (by norm_num) (le_of_lt hlogpos)
    have hdiv : 0 ≤ 24 * Real.log (4 / rho) / (n : ℝ) := div_nonneg h24 (le_of_lt hnRpos)
    exact add_nonneg h8 hdiv
  have hkA_le : Nat.ceil (zeta * (n : ℝ) / 2) ≤ n / 2 := by
    rw [Nat.ceil_le, hm_cast]
    have hhalfpos : 0 < (n : ℝ) / 2 := by positivity
    have hmul : zeta * ((n : ℝ) / 2) ≤ 1 * ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hζ_lt_one) (le_of_lt hhalfpos)
    nlinarith
  have hkB_le : Nat.floor ((1 - zeta) * (n : ℝ) / 2) ≤ n / 2 := by
    have hxle : (1 - zeta) * (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      rw [hm_cast]
      have hhalfpos : 0 < (n : ℝ) / 2 := by positivity
      have h1z : 1 - zeta ≤ 1 := by linarith
      calc
        (1 - zeta) * (n : ℝ) / 2 = (1 - zeta) * ((n : ℝ) / 2) := by ring
        _ ≤ 1 * ((n : ℝ) / 2) := mul_le_mul_of_nonneg_right h1z (le_of_lt hhalfpos)
        _ = (n : ℝ) / 2 := by ring
    have hfl := Nat.floor_mono hxle
    simpa using hfl
  have htrunc_sub : ∀ (a b x c : ℝ),
      truncateAB (a - c) (b - c) (x - c) = truncateAB a b x - c := by
    intro a b x c
    unfold truncateAB
    by_cases h1 : x ≤ a
    · have h1' : x - c ≤ a - c := by linarith
      simp [h1, h1']
    · have h1' : ¬ x - c ≤ a - c := by intro h; apply h1; linarith
      by_cases h2 : x ≤ b
      · have h2' : x - c ≤ b - c := by linarith
        simp [h1, h1', h2, h2']
      · have h2' : ¬ x - c ≤ b - c := by intro h; apply h2; linarith
        simp [h1, h1', h2, h2']
  have hsum_sub : ∀ (l : List ℝ) (d : ℝ),
      (l.map (fun x : ℝ => x - d)).sum = l.sum - (l.length : ℝ) * d := by
    intro l d
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]; ring
  have hnth_map : ∀ (s : List ℝ) (c : ℝ) (k : ℕ),
      s.length = n / 2 → k ≤ n / 2 →
      nthOrderStat (s.map (fun x : ℝ => x - c)) k = nthOrderStat s k - c := by
    intro s c k hs hk
    dsimp only [nthOrderStat]
    have hi : k - 1 < s.length := by omega
    have himap : k - 1 < (s.map (fun x : ℝ => x - c)).length := by simpa using hi
    rw [List.getD_eq_getElem _ 0 himap]
    rw [List.getElem_map]
    rw [List.getD_eq_getElem _ 0 hi]
  let tmList : List ℝ → ℝ := fun vals =>
    let m : ℕ := n / 2
    let first : List ℝ := vals.take m
    let second : List ℝ := (vals.drop m).take m
    let sorted : List ℝ := first.mergeSort (fun x y => decide (x ≤ y))
    let alpha : ℝ := nthOrderStat sorted (Nat.ceil (zeta * (n : ℝ) / 2))
    let beta : ℝ := nthOrderStat sorted (Nat.floor ((1 - zeta) * (n : ℝ) / 2))
    (2 / (n : ℝ)) * ((second.map (fun x => truncateAB alpha beta x)).sum)
  have htm_list_sub : ∀ (l : List ℝ), l.length = n → ∀ c : ℝ,
      tmList (l.map (fun x : ℝ => x - c)) = tmList l - c := by
    intro l hl c
    let l1 := l.map (fun x : ℝ => x - c)
    let m : ℕ := n / 2
    let le : ℝ → ℝ → Bool := fun x y => decide (x ≤ y)
    let first0 := l.take m
    let first1 := l1.take m
    let sorted0 := first0.mergeSort le
    let sorted1 := first1.mergeSort le
    let kA := Nat.ceil (zeta * (n : ℝ) / 2)
    let kB := Nat.floor ((1 - zeta) * (n : ℝ) / 2)
    let alpha0 := nthOrderStat sorted0 kA
    let beta0 := nthOrderStat sorted0 kB
    let alpha1 := nthOrderStat sorted1 kA
    let beta1 := nthOrderStat sorted1 kB
    let sec0 := (l.drop m).take m
    let sec1 := (l1.drop m).take m
    have hfirst1 : first1 = first0.map (fun x : ℝ => x - c) := by
      dsimp only [first1, first0, l1, m]
      rw [List.map_take]
    have hsorted1 : sorted1 = sorted0.map (fun x : ℝ => x - c) := by
      dsimp only [sorted1, sorted0]
      rw [hfirst1]
      exact (List.map_mergeSort (l := first0) (r := le) (s := le)
        (f := fun x : ℝ => x - c) (by
          intro a ha b hb
          by_cases h : a ≤ b
          · have h' : a - c ≤ b - c := by linarith
            simp [le, h, h']
          · have h' : ¬ a - c ≤ b - c := by intro hh; apply h; linarith
            simp [le, h, h'])).symm
    have hfirst0_len : first0.length = m := by
      dsimp only [first0, m]
      rw [List.length_take, hl]
      exact Nat.min_eq_left (by omega)
    have hsorted0_len : sorted0.length = m := by
      dsimp only [sorted0]
      exact (List.mergeSort_perm first0 le).length_eq.trans hfirst0_len
    have halpha : alpha1 = alpha0 - c := by
      dsimp only [alpha1, alpha0]
      rw [hsorted1]
      exact hnth_map sorted0 c kA (by simpa [m] using hsorted0_len)
        (by simpa [kA, m] using hkA_le)
    have hbeta : beta1 = beta0 - c := by
      dsimp only [beta1, beta0]
      rw [hsorted1]
      exact hnth_map sorted0 c kB (by simpa [m] using hsorted0_len)
        (by simpa [kB, m] using hkB_le)
    have hsec1 : sec1 = sec0.map (fun x : ℝ => x - c) := by
      dsimp only [sec1, sec0, l1]
      rw [← List.map_drop, List.map_take]
    have hsec0_len : sec0.length = m := by
      dsimp only [sec0, m]
      rw [List.length_take, List.length_drop, hl]
      have hnm' : n - n / 2 = n / 2 := by omega
      rw [hnm']
      exact Nat.min_self _
    have hclip :
        sec1.map (fun x => truncateAB alpha1 beta1 x) =
          (sec0.map (fun x => truncateAB alpha0 beta0 x)).map (fun x => x - c) := by
      calc
        sec1.map (fun x => truncateAB alpha1 beta1 x)
          = (sec0.map (fun x : ℝ => x - c)).map
              (fun x => truncateAB (alpha0 - c) (beta0 - c) x) := by
                rw [hsec1, halpha, hbeta]
        _ = sec0.map (fun x =>
              truncateAB (alpha0 - c) (beta0 - c) (x - c)) := by
                simp only [List.map_map, Function.comp_def]
        _ = sec0.map (fun x => truncateAB alpha0 beta0 x - c) := by
              apply List.map_congr_left
              intro x hx
              exact htrunc_sub alpha0 beta0 x c
        _ = (sec0.map (fun x => truncateAB alpha0 beta0 x)).map (fun x => x - c) := by
              simp only [List.map_map, Function.comp_def]
    have hsum1 :
        (sec1.map (fun x => truncateAB alpha1 beta1 x)).sum =
          (sec0.map (fun x => truncateAB alpha0 beta0 x)).sum - (m : ℝ) * c := by
      rw [hclip, hsum_sub, List.length_map, hsec0_len]
    change (2 / (n : ℝ)) *
        (sec1.map (fun x => truncateAB alpha1 beta1 x)).sum =
      (2 / (n : ℝ)) *
        (sec0.map (fun x => truncateAB alpha0 beta0 x)).sum - c
    rw [hsum1, mul_sub]
    have hnRN : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
    have hmR : (m : ℝ) = (n : ℝ) / 2 := hm_cast
    have hcoef : (2 / (n : ℝ)) * (m : ℝ) = 1 := by
      rw [hmR]
      field_simp [hnRN]
    have hprod : (2 / (n : ℝ)) * ((m : ℝ) * c) = c := by
      rw [← mul_assoc, hcoef, one_mul]
    rw [hprod]
  let tmVec : (Fin n → ℝ) → ℝ := fun u => tmList (List.ofFn u)
  let Eext : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {q | |tmVec q.2| ≤ 10 * Real.sqrt zeta * sigmaX}
  have hExtProbE : 1 - 4 * Real.exp (-(zeta * (n : ℝ) / 24)) ≤ Rshift.real Eext := by
    simpa [Eext, tmVec, tmList, zeta, trimmingZeta] using hExtProb
  have hmW_expected : mW = expectedNormalizedLossDiff μ fstar f g PxiX := by
    simpa [mW, ν0, W] using hmW_eq
  have hσle : sigmaX ≤ 2 * Real.sqrt (L + sigma ^ 2) := by
    simpa [sigmaX, W, mW, ν0] using hsdle
  have hlogterm_nonneg : 0 ≤ Real.log (4 / rho) / (n : ℝ) :=
    div_nonneg (le_of_lt hlogpos) (le_of_lt hnRpos)
  have hsqrt_zeta_le :
      Real.sqrt zeta ≤ 5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ))) := by
    let A := Real.sqrt eps
    let B := Real.sqrt (Real.log (4 / rho) / (n : ℝ))
    have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
    have hAB_nonneg : 0 ≤ A + B := add_nonneg hA_nonneg hB_nonneg
    have hA_sq : A ^ 2 = eps := Real.sq_sqrt heps0
    have hB_sq : B ^ 2 = Real.log (4 / rho) / (n : ℝ) := Real.sq_sqrt hlogterm_nonneg
    have hcross : 0 ≤ A * B := mul_nonneg hA_nonneg hB_nonneg
    have hzeta_le_B : zeta ≤ (5 * (A + B)) ^ 2 := by
      have hzeq : zeta = 8 * eps + 24 * (Real.log (4 / rho) / (n : ℝ)) := by
        dsimp only [zeta, trimmingZeta]
        ring
      have hmul : (5 * (A + B)) ^ 2 = 25 * (A ^ 2 + B ^ 2 + 2 * A * B) := by ring
      rw [hzeq, hmul, hA_sq, hB_sq]
      nlinarith [hcross, heps0, hlogterm_nonneg]
    have hsqrt_le := Real.sqrt_le_sqrt hzeta_le_B
    have hBsum_nonneg : 0 ≤ 5 * (A + B) := mul_nonneg (by norm_num) hAB_nonneg
    have hsqrt_abs : Real.sqrt ((5 * (A + B)) ^ 2) = 5 * (A + B) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hBsum_nonneg]
    rw [hsqrt_abs] at hsqrt_le
    exact hsqrt_le
  have hExpBound : 4 * Real.exp (-(zeta * (n : ℝ) / 24)) ≤ rho := by
    have harg : zeta * (n : ℝ) / 24 =
        eps * (n : ℝ) / 3 + Real.log (4 / rho) := by
      dsimp only [zeta, trimmingZeta]
      field_simp [ne_of_gt hnRpos]
      ring
    have hposdiv : 0 < 4 / rho := div_pos (by norm_num) hrho0
    have hexp : Real.exp (-(zeta * (n : ℝ) / 24)) =
        (rho / 4) * Real.exp (-(eps * (n : ℝ) / 3)) := by
      have hneg : -(zeta * (n : ℝ) / 24) =
          (-(eps * (n : ℝ) / 3)) + (-(Real.log (4 / rho))) := by
        rw [harg]
        ring
      rw [hneg, Real.exp_add]
      have hinv : (4 / rho)⁻¹ = rho / 4 := by field_simp
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log hposdiv, hinv]
      ring
    have hx_nonneg : 0 ≤ eps * (n : ℝ) / 3 := by positivity
    have hexp_le_one : Real.exp (-(eps * (n : ℝ) / 3)) ≤ 1 := by
      have hle := Real.exp_le_exp.mpr (show -(eps * (n : ℝ) / 3) ≤ (0 : ℝ) by linarith)
      simpa using hle
    have hle_rho : rho * Real.exp (-(eps * (n : ℝ) / 3)) ≤ rho := by
      simpa using mul_le_mul_of_nonneg_left hexp_le_one (le_of_lt hrho0)
    rw [hexp]
    nlinarith
  have hRshiftBound : 1 - rho ≤ Rshift.real Eext := by linarith
  have hbase_tm : ∀ (data : ObsSample p chi n),
      trimmedMeanZeta μ n zeta data f g =
        tmList (List.ofFn (fun i : Fin n => W (data i))) := by
    intro data
    rfl
  have htm_shift_apply : ∀ (data : ObsSample p chi n),
      tmVec (fun i : Fin n => W (data i) - mW) =
        trimmedMeanZeta μ n zeta data f g - mW := by
    intro data
    have hofn : List.ofFn (fun i : Fin n => W (data i) - mW) =
        (List.ofFn (fun i : Fin n => W (data i))).map (fun x : ℝ => x - mW) := by
      rw [List.map_ofFn]
      rfl
    have hlen : (List.ofFn (fun i : Fin n => W (data i))).length = n := by simp
    dsimp only [tmVec]
    rw [hofn]
    rw [htm_list_sub _ hlen mW]
    rw [← hbase_tm data]
  have hbound_chain : ∀ y : ℝ,
      |y| ≤ 10 * Real.sqrt zeta * sigmaX →
        |y| ≤ 100 * Real.sqrt (L + sigma ^ 2) *
          (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ))) := by
    intro y hy
    have hSpos : 0 ≤ Real.sqrt (L + sigma ^ 2) := Real.sqrt_nonneg _
    have hAB_nonneg : 0 ≤ Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrtζ_nonneg : 0 ≤ Real.sqrt zeta := Real.sqrt_nonneg _
    have hstep1 :
        10 * Real.sqrt zeta * sigmaX ≤
          10 * (5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))) * sigmaX := by
      have h := mul_le_mul_of_nonneg_left hsqrt_zeta_le (by norm_num : (0 : ℝ) ≤ 10)
      have h' := mul_le_mul_of_nonneg_right h hsigma_nonneg
      simpa [mul_assoc] using h'
    have h5nonneg : 0 ≤ 5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ))) :=
      mul_nonneg (by norm_num) hAB_nonneg
    have hstep2 :
        10 * (5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))) * sigmaX ≤
          10 * (5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))) *
            (2 * Real.sqrt (L + sigma ^ 2)) := by
      have h := mul_le_mul_of_nonneg_left hσle h5nonneg
      nlinarith [h, h5nonneg]
    have hfinal :
        10 * (5 * (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))) *
            (2 * Real.sqrt (L + sigma ^ 2)) =
          100 * Real.sqrt (L + sigma ^ 2) *
            (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ))) := by ring
    linarith
  let mN : ℕ := n / 2
  have hn_two : n = 2 * r_even := by omega
  let embedF : Fin (n / 2) → Fin n := fun i =>
    ⟨i.val, by have hi := i.isLt; omega⟩
  let embedS : Fin (n / 2) → Fin n := fun i =>
    ⟨n / 2 + i.val, by have hi := i.isLt; omega⟩
  have hlen_take : ∀ u : Fin n → ℝ, ((List.ofFn u).take mN).length = mN := by
    intro u
    rw [List.length_take, List.length_ofFn]
    exact Nat.min_eq_left (by dsimp only [mN]; omega)
  have hlen_second : ∀ u : Fin n → ℝ,
      (((List.ofFn u).drop mN).take mN).length = mN := by
    intro u
    rw [List.length_take, List.length_drop, List.length_ofFn]
    have hnmN : n - mN = mN := by dsimp only [mN]; omega
    rw [hnmN]
    exact Nat.min_self _
  have hfilter_sum : ∀ (l : List ℝ) (p : ℝ → Bool),
      ((l.filter p).length : ℝ) =
        ∑ i : Fin l.length, (if p (l[i]) then (1 : ℝ) else 0) := by
    intro l p
    induction l with
    | nil => simp
    | cons a t ih =>
      change ((List.filter p (a :: t)).length : ℝ) =
        ∑ i : Fin (t.length + 1), (if p (a :: t)[i] then (1 : ℝ) else 0)
      rw [Fin.sum_univ_succ]
      have hsum_succ :
          (∑ i : Fin t.length, (if p (a :: t)[i.succ] then (1 : ℝ) else 0)) =
            ∑ i : Fin t.length, (if p (t[i]) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp
      by_cases hp : p a = true
      · rw [hsum_succ]
        have hfil : List.filter p (a :: t) = a :: List.filter p t := by
          rw [List.filter_cons, hp]
          simp
        rw [hfil, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        change (∑ i : Fin t.length,
            (if p (t[i]) = true then (1 : ℝ) else 0)) + 1 =
          (if p a = true then (1 : ℝ) else 0) +
            ∑ i : Fin t.length, (if p (t[i]) = true then (1 : ℝ) else 0)
        simp [hp]
        ring
      · have hp' : p a = false := by
          cases h : p a <;> simp_all
        rw [hsum_succ]
        have hfil : List.filter p (a :: t) = List.filter p t := by
          rw [List.filter_cons, hp']
          simp
        rw [hfil, ih]
        change (∑ i : Fin t.length,
            (if p (t[i]) = true then (1 : ℝ) else 0)) =
          (if p a = true then (1 : ℝ) else 0) +
            ∑ i : Fin t.length, (if p (t[i]) = true then (1 : ℝ) else 0)
        simp [hp']
  have hsum_map_fin : ∀ (l : List ℝ) (g : ℝ → ℝ),
      (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih =>
      change List.sum (List.map g (a :: t)) =
        ∑ i : Fin (t.length + 1), g ((a :: t)[i])
      rw [Fin.sum_univ_succ]
      have hsum_succ2 :
          (∑ i : Fin t.length, g ((a :: t)[i.succ])) =
            ∑ i : Fin t.length, g (t[i]) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp
      rw [hsum_succ2, ← ih, List.map_cons, List.sum_cons]
      simp
  have hfilter_u : ∀ (u : Fin n → ℝ) (t : ℝ),
      ((((List.ofFn u).take mN).filter (fun x => decide (x ≤ t))).length : ℝ) =
        ∑ i : Fin (n / 2),
          (if decide (u (embedF i) ≤ t) then (1 : ℝ) else 0) := by
    intro u t
    let Llen := ((List.ofFn u).take mN).length
    let fterm : Fin Llen → ℝ := fun i =>
      if decide (((List.ofFn u).take mN)[i] ≤ t) then (1 : ℝ) else 0
    let gterm : Fin (n / 2) → ℝ := fun i =>
      if decide (u (embedF i) ≤ t) then (1 : ℝ) else 0
    have hLeq : Llen = n / 2 := by
      dsimp only [Llen]
      simpa [mN] using hlen_take u
    have hsum_cast : (∑ i : Fin Llen, fterm i) = ∑ i : Fin (n / 2), gterm i := by
      refine Fintype.sum_equiv (finCongr hLeq) fterm gterm ?_
      intro x
      simp [fterm, gterm, embedF, List.getElem_take, List.getElem_ofFn]
    calc
      ((((List.ofFn u).take mN).filter (fun x => decide (x ≤ t))).length : ℝ)
        = ∑ i : Fin Llen, fterm i :=
          hfilter_sum ((List.ofFn u).take mN) (fun x : ℝ => decide (x ≤ t))
      _ = ∑ i : Fin (n / 2), gterm i := hsum_cast
  have hcount_sorted_getD : ∀ (s : List ℝ) (r : ℕ) (t : ℝ),
      s.length = mN → List.Pairwise (· ≤ ·) s → 1 ≤ r → r ≤ mN →
      (s.getD (r - 1) 0 ≤ t ↔ r ≤ (s.filter (fun x => decide (x ≤ t))).length) := by
    intro s r t hs hsort hr1 hrm
    let p : ℝ → Bool := fun x => decide (x ≤ t)
    have hpair := (List.pairwise_iff_getElem).1 hsort
    have hi : r - 1 < s.length := by omega
    rw [List.getD_eq_getElem _ 0 hi]
    constructor
    · intro hval
      have hfilter_prefix : (s.take r).filter p = s.take r := by
        apply List.filter_eq_self.mpr
        intro a ha
        rw [List.mem_iff_getElem] at ha
        obtain ⟨j, hj, hja⟩ := ha
        have hjlt : j < r := by
          have hj' : j < (s.take r).length := hj
          simpa [List.length_take, hs, Nat.min_eq_left (by omega)] using hj'
        have hja' : s[j] = a := by
          simpa using hja
        have hle : s[j] ≤ s[r - 1] := by
          by_cases hjeq : j = r - 1
          · subst hjeq
            rfl
          · have hj' : j < r - 1 := by omega
            exact hpair j (r - 1) (by omega) hi hj'
        have hle_t : s[j] ≤ t := le_trans hle hval
        exact decide_eq_true (by simpa [hja'] using hle_t)
      have hsplit : (s.take r).filter p ++ (s.drop r).filter p = s.filter p := by
        rw [← List.filter_append, List.take_append_drop]
      have hlen_split : (s.filter p).length =
          ((s.take r).filter p).length + ((s.drop r).filter p).length := by
        rw [← hsplit, List.length_append]
      have hprefix_len : ((s.take r).filter p).length = r := by
        rw [hfilter_prefix, List.length_take, hs]
        exact Nat.min_eq_left (by omega)
      rw [hlen_split, hprefix_len]
      omega
    · intro hcnt
      by_contra hnot
      have hgt : t < s[r - 1] := lt_of_not_ge hnot
      have hdrop_nil : (s.drop (r - 1)).filter p = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        rw [List.mem_filter] at ha
        obtain ⟨haDrop, hpTrue⟩ := ha
        rw [List.mem_iff_getElem] at haDrop
        obtain ⟨j, hj, hja⟩ := haDrop
        let idx := j + (r - 1)
        have hindex_lt : idx < s.length := by
          have hj' : j < (s.drop (r - 1)).length := hj
          simp only [List.length_drop, hs] at hj'
          dsimp only [idx]
          omega
        have hja' : s[idx] = a := by
          simpa [idx, Nat.add_comm, List.getElem_drop] using hja
        have hle : s[r - 1] ≤ s[idx] := by
          by_cases hlt : r - 1 < idx
          · exact hpair (r - 1) idx hi hindex_lt hlt
          · have heq : r - 1 = idx := by omega
            simp [heq]
        have hale : a ≤ t := of_decide_eq_true hpTrue
        linarith
      have hsplit2 : (s.take (r - 1)).filter p ++ (s.drop (r - 1)).filter p = s.filter p := by
        rw [← List.filter_append, List.take_append_drop]
      have hlen2 : (s.filter p).length =
          ((s.take (r - 1)).filter p).length + ((s.drop (r - 1)).filter p).length := by
        rw [← hsplit2, List.length_append]
      have hle_take : ((s.take (r - 1)).filter p).length ≤ r - 1 := by
        have hle := List.length_filter_le p (s.take (r - 1))
        rw [List.length_take, hs] at hle
        have hmin : min (r - 1) mN = r - 1 := Nat.min_eq_left (by omega)
        simpa [hmin] using hle
      rw [hlen2, hdrop_nil] at hcnt
      simp only [List.length_nil, Nat.add_zero] at hcnt
      omega
  have hEext_meas : MeasurableSet Eext := by
    let firstU : (Fin n → ℝ) → List ℝ := fun u => (List.ofFn u).take mN
    let sortedU : (Fin n → ℝ) → List ℝ := fun u =>
      (firstU u).mergeSort (fun x y : ℝ => decide (x ≤ y))
    let secondU : (Fin n → ℝ) → List ℝ := fun u =>
      ((List.ofFn u).drop mN).take mN
    let kA : ℕ := Nat.ceil (zeta * (n : ℝ) / 2)
    let kB : ℕ := Nat.floor ((1 - zeta) * (n : ℝ) / 2)
    let alphaU : (Fin n → ℝ) → ℝ := fun u => nthOrderStat (sortedU u) kA
    let betaU : (Fin n → ℝ) → ℝ := fun u => nthOrderStat (sortedU u) kB
    have hlog4_gt_one : (1 : ℝ) < Real.log 4 := by
      have hexp4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).2 hexp4
    have hlog_gt_one : (1 : ℝ) < Real.log (4 / rho) := by
      have h4lt : (4 : ℝ) < 4 / rho := by
        rw [lt_div_iff₀ hrho0]
        nlinarith
      exact lt_trans hlog4_gt_one (Real.log_lt_log (by norm_num : (0 : ℝ) < 4) h4lt)
    have hζ_pos : 0 < zeta := by
      dsimp only [zeta, trimmingZeta]
      have h8 : 0 ≤ 8 * eps := mul_nonneg (by norm_num) heps0
      have hdiv : 0 < 24 * Real.log (4 / rho) / (n : ℝ) :=
        div_pos (mul_pos (by norm_num) (lt_trans zero_lt_one hlog_gt_one)) hnRpos
      linarith
    have hterm_le : 24 * Real.log (4 / rho) / (n : ℝ) ≤ zeta := by
      dsimp only [zeta, trimmingZeta]
      have h8 : 0 ≤ 8 * eps := mul_nonneg (by norm_num) heps0
      linarith
    have hlarge_real : (96 : ℝ) < (n : ℝ) := by
      have hlt := lt_of_le_of_lt hterm_le hζ_lt_quarter
      rw [div_lt_iff₀ hnRpos] at hlt
      nlinarith
    have hlarge_nat : 96 < n := by exact_mod_cast hlarge_real
    have hn_half_ge : 48 ≤ n / 2 := by omega
    have hkA_pos : 1 ≤ kA := by
      have hpos : 0 < kA := by
        dsimp only [kA]
        exact Nat.ceil_pos.mpr (by positivity)
      omega
    have hkB_pos : 1 ≤ kB := by
      have hpos : 0 < kB := by
        dsimp only [kB]
        apply Nat.floor_pos.mpr
        have hn_half_real : (48 : ℝ) ≤ (n : ℝ) / 2 := by
          have hcast : ((48 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn_half_ge
          simpa [hm_cast] using hcast
        nlinarith [hζ_lt_quarter, hn_half_real]
      omega
    have hsorted_pairwise : ∀ u : Fin n → ℝ, List.Pairwise (· ≤ ·) (sortedU u) := by
      intro u
      have hp := List.pairwise_mergeSort (le := fun x y : ℝ => decide (x ≤ y))
        (by
          intro a b c hab hbc
          simp only [decide_eq_true_eq] at hab hbc ⊢
          exact le_trans hab hbc)
        (by
          intro a b
          by_cases h : a ≤ b
          · simp [h]
          · have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
            simp [h, h'])
        (firstU u)
      simpa only [decide_eq_true_eq] using hp
    have halpha_meas : Measurable alphaU := by
      apply measurable_of_Iic
      intro t
      let Ct : (Fin n → ℝ) → ℝ := fun u =>
        ∑ i : Fin (n / 2),
          (if decide (u (embedF i) ≤ t) then (1 : ℝ) else 0)
      have hCt_meas : Measurable Ct := by
        dsimp only [Ct]
        apply Finset.measurable_sum
        intro i hi
        have hcoord : Measurable fun u : Fin n → ℝ => u (embedF i) :=
          measurable_pi_apply (embedF i)
        have hsetP : MeasurableSet {u : Fin n → ℝ | u (embedF i) ≤ t} :=
          measurableSet_le hcoord measurable_const
        have hset : MeasurableSet {u : Fin n → ℝ | decide (u (embedF i) ≤ t) = true} := by
          have heq : {u : Fin n → ℝ | decide (u (embedF i) ≤ t) = true} =
              {u : Fin n → ℝ | u (embedF i) ≤ t} := by
            ext u
            simp [decide_eq_true_eq]
          rwa [heq]
        exact Measurable.ite hset measurable_const measurable_const
      have hpre : alphaU ⁻¹' Set.Iic t = {u : Fin n → ℝ | (kA : ℝ) ≤ Ct u} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
        dsimp only [alphaU]
        change (sortedU u).getD (kA - 1) 0 ≤ t ↔ (kA : ℝ) ≤ Ct u
        have hlen : (sortedU u).length = mN := by
          dsimp only [sortedU, firstU]
          rw [List.length_mergeSort]
          exact hlen_take u
        have hcrit := hcount_sorted_getD (sortedU u) kA t hlen (hsorted_pairwise u) hkA_pos
          (by simpa [kA] using hkA_le)
        rw [hcrit]
        have hperm := (List.Perm.filter (fun x : ℝ => decide (x ≤ t))
          (List.mergeSort_perm (firstU u) (fun x y : ℝ => decide (x ≤ y)))).length_eq
        rw [hperm]
        have hf := hfilter_u u t
        dsimp only [Ct]
        rw [← hf]
        exact Nat.cast_le.symm
      rw [hpre]
      exact measurableSet_Ici.preimage hCt_meas
    have hbeta_meas : Measurable betaU := by
      apply measurable_of_Iic
      intro t
      let Ct : (Fin n → ℝ) → ℝ := fun u =>
        ∑ i : Fin (n / 2),
          (if decide (u (embedF i) ≤ t) then (1 : ℝ) else 0)
      have hCt_meas : Measurable Ct := by
        dsimp only [Ct]
        apply Finset.measurable_sum
        intro i hi
        have hcoord : Measurable fun u : Fin n → ℝ => u (embedF i) :=
          measurable_pi_apply (embedF i)
        have hsetP : MeasurableSet {u : Fin n → ℝ | u (embedF i) ≤ t} :=
          measurableSet_le hcoord measurable_const
        have hset : MeasurableSet {u : Fin n → ℝ | decide (u (embedF i) ≤ t) = true} := by
          have heq : {u : Fin n → ℝ | decide (u (embedF i) ≤ t) = true} =
              {u : Fin n → ℝ | u (embedF i) ≤ t} := by
            ext u
            simp [decide_eq_true_eq]
          rwa [heq]
        exact Measurable.ite hset measurable_const measurable_const
      have hpre : betaU ⁻¹' Set.Iic t = {u : Fin n → ℝ | (kB : ℝ) ≤ Ct u} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
        dsimp only [betaU]
        change (sortedU u).getD (kB - 1) 0 ≤ t ↔ (kB : ℝ) ≤ Ct u
        have hlen : (sortedU u).length = mN := by
          dsimp only [sortedU, firstU]
          rw [List.length_mergeSort]
          exact hlen_take u
        have hcrit := hcount_sorted_getD (sortedU u) kB t hlen (hsorted_pairwise u) hkB_pos
          (by simpa [kB] using hkB_le)
        rw [hcrit]
        have hperm := (List.Perm.filter (fun x : ℝ => decide (x ≤ t))
          (List.mergeSort_perm (firstU u) (fun x y : ℝ => decide (x ≤ y)))).length_eq
        rw [hperm]
        have hf := hfilter_u u t
        dsimp only [Ct]
        rw [← hf]
        exact Nat.cast_le.symm
      rw [hpre]
      exact measurableSet_Ici.preimage hCt_meas
    let S : (Fin n → ℝ) → ℝ := fun u =>
      ∑ i : Fin (n / 2),
        truncateAB (alphaU u) (betaU u) (u (embedS i))
    have hS_meas : Measurable S := by
      dsimp only [S]
      apply Finset.measurable_sum
      intro i hi
      have hcoord : Measurable fun u : Fin n → ℝ => u (embedS i) :=
        measurable_pi_apply (embedS i)
      have hc1 : MeasurableSet {u : Fin n → ℝ | u (embedS i) ≤ alphaU u} :=
        measurableSet_le hcoord halpha_meas
      have hc2 : MeasurableSet {u : Fin n → ℝ | u (embedS i) ≤ betaU u} :=
        measurableSet_le hcoord hbeta_meas
      have hinner : Measurable fun u : Fin n → ℝ =>
          if u (embedS i) ≤ betaU u then u (embedS i) else betaU u :=
        Measurable.ite hc2 hcoord hbeta_meas
      have houter : Measurable fun u : Fin n → ℝ =>
          if u (embedS i) ≤ alphaU u then alphaU u
          else if u (embedS i) ≤ betaU u then u (embedS i) else betaU u :=
        Measurable.ite hc1 halpha_meas hinner
      simpa only [truncateAB] using houter
    have hsecond_elem : ∀ (u : Fin n → ℝ) (j : Fin (secondU u).length),
        (secondU u)[j] = u (embedS (finCongr (hlen_second u) j)) := by
      intro u j
      change (secondU u)[j.val] = u (embedS (finCongr (hlen_second u) j))
      simp only [secondU, mN, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      apply congrArg u
      apply Fin.ext
      simp [embedS, mN, finCongr]
    have htmVec_eq : tmVec = fun u : Fin n → ℝ => (2 / (n : ℝ)) * S u := by
      funext u
      have hsum1 := hsum_map_fin (secondU u)
        (fun x : ℝ => truncateAB (alphaU u) (betaU u) x)
      have hsum_cast :
          (∑ j : Fin (secondU u).length,
              truncateAB (alphaU u) (betaU u) ((secondU u)[j])) =
            ∑ i : Fin (n / 2),
              truncateAB (alphaU u) (betaU u) (u (embedS i)) := by
        refine Fintype.sum_equiv (finCongr (hlen_second u))
          (fun j : Fin (secondU u).length =>
            truncateAB (alphaU u) (betaU u) ((secondU u)[j]))
          (fun i : Fin (n / 2) =>
            truncateAB (alphaU u) (betaU u) (u (embedS i))) ?_
        intro j
        dsimp only
        rw [hsecond_elem u j]
      calc
        tmVec u = (2 / (n : ℝ)) *
            ((secondU u).map (fun x : ℝ => truncateAB (alphaU u) (betaU u) x)).sum := by
          rfl
        _ = (2 / (n : ℝ)) *
            ∑ j : Fin (secondU u).length,
              truncateAB (alphaU u) (betaU u) ((secondU u)[j]) := by
          rw [hsum1]
        _ = (2 / (n : ℝ)) *
            ∑ i : Fin (n / 2),
              truncateAB (alphaU u) (betaU u) (u (embedS i)) := by
          rw [hsum_cast]
        _ = (2 / (n : ℝ)) * S u := rfl
    have htmVec_meas : Measurable tmVec := by
      rw [htmVec_eq]
      exact hS_meas.const_mul _
    have hEext_pre :
        Eext = (fun q : (Fin n → ℝ) × (Fin n → ℝ) => |tmVec q.2|) ⁻¹'
          Set.Iic (10 * Real.sqrt zeta * sigmaX) := by
      ext q
      simp only [Eext, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic]
    rw [hEext_pre]
    exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp (htmVec_meas.comp measurable_snd))
  let Tshift : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun xy => (shift xy.1, shift xy.2)
  have hTshift_meas : Measurable Tshift := hdual_shift_meas
  have hA_meas : Measurable A := by
    rw [measurable_pi_iff]
    intro i
    exact hWmeas.comp (measurable_pi_apply i)
  have hPhi_meas : Measurable Phi := by
    dsimp only [Phi]
    exact (hA_meas.comp measurable_fst).prod (hA_meas.comp measurable_snd)
  have hpre_root :
      Phi ⁻¹' (Tshift ⁻¹' Eext) ⊆
        {q : ObsSample p chi n × ObsSample p chi n |
          |trimmedMeanZeta μ n zeta q.2 f g -
              expectedNormalizedLossDiff μ fstar f g PxiX| ≤
            100 * Real.sqrt (L + sigma ^ 2) *
              (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))} := by
    intro q hq
    simp only [Set.mem_preimage, Eext, Set.mem_setOf_eq, Tshift, Phi, A] at hq
    have hq' : |tmVec (fun i : Fin n => W (q.2 i) - mW)| ≤
        10 * Real.sqrt zeta * sigmaX := by
      simpa [shift] using hq
    rw [htm_shift_apply q.2, hmW_expected] at hq'
    exact hbound_chain _ hq'
  have hRshift_real_eq_R : Rshift.real Eext = R.real (Tshift ⁻¹' Eext) := by
    dsimp only [Rshift, Tshift]
    exact MeasureTheory.map_measureReal_apply hdual_shift_meas hEext_meas
  have hR_real_eq_Q : R.real (Tshift ⁻¹' Eext) = Q.real (Phi ⁻¹' (Tshift ⁻¹' Eext)) := by
    dsimp only [R]
    exact MeasureTheory.map_measureReal_apply hPhi_meas (hEext_meas.preimage hTshift_meas)
  have hQprob : IsProbabilityMeasure Q := hQ.1
  have hQmono : Q.real (Phi ⁻¹' (Tshift ⁻¹' Eext)) ≤
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
          |trimmedMeanZeta μ n zeta q.2 f g -
              expectedNormalizedLossDiff μ fstar f g PxiX| ≤
            100 * Real.sqrt (L + sigma ^ 2) *
              (Real.sqrt eps + Real.sqrt (Real.log (4 / rho) / (n : ℝ)))} :=
    MeasureTheory.measureReal_mono hpre_root
  rw [show trimmingZeta n eps rho = zeta from rfl]
  exact le_trans hRshiftBound (by rw [hRshift_real_eq_R, hR_real_eq_Q]; exact hQmono)
  /- @proof-region region.root.b8c47938d498 end -/

end

end Statlib.Imported

