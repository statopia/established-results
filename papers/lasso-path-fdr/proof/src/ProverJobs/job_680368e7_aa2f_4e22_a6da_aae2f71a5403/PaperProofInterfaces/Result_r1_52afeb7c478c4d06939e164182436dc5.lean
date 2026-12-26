import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_fa03a6901b2f47ecbb69
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_fac17f5d37a5490b8de1
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem Theorem_2_1 (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) :
    let powerDomain := lassoBoundaryDomain delta eps
    let qStar := lassoQStar delta eps
    
    (∀ prior : Measure ℝ, LassoPrior eps prior →
      LassoUniformBound fitPath prior 0 powerDomain qStar) ∧
    
    (∀ prior : Measure ℝ, LassoPrior eps prior →
      ∀ sigma : ℝ≥0, 0 < sigma → LassoUniformBound fitPath prior sigma powerDomain qStar) ∧
    
    (∀ prior : Measure ℝ, LassoPrior eps prior →
      ∀ (sigma : ℝ≥0) (c1 c2 : ℝ), 0 < c1 → 0 < c2 →
      ∀ chooseLam : (∀ m : ℕ, LassoVec (n m) → LassoDesign (n m) (p m) → ℝ),
      (∀ m : ℕ, Measurable (fun data : LassoVec (n m) × LassoDesign (n m) (p m) =>
        chooseLam m data.1 data.2)) →
      (∀ (m : ℕ) (y : LassoVec (n m)) (X : LassoDesign (n m) (p m)),
        c1 ≤ chooseLam m y X) →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) |
          lassoGoodAt (fitPath m) powerDomain qStar c2 sample
            (chooseLam m (lassoResponse sample) sample.1)}) atTop (𝓝 (1 : ℝ))) ∧
    
    (∀ q : ℝ → ℝ, ContinuousOn q powerDomain →
      (∀ u : ℝ, u ∈ powerDomain → qStar u ≤ q u) →
      (∃ u : ℝ, u ∈ powerDomain ∧ qStar u < q u) →
      ∀ sigma : ℝ≥0, 0 < sigma →
        ∃ prior : Measure ℝ, LassoPrior eps prior ∧
          ¬ LassoUniformBound fitPath prior 0 powerDomain q ∧
          ¬ LassoUniformBound fitPath prior sigma powerDomain q)
:= by
  /- @proof-region region.root.8fe259c33066 begin -/
  classical
  dsimp only
  have lawProbability (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
      (s : ℝ≥0) (m : ℕ) : IsProbabilityMeasure (lassoWorkingLaw (n m) (p m) prior s) := by
    letI : IsProbabilityMeasure prior := hPrior.1
    unfold lassoWorkingLaw
    infer_instance
  have liftEvent (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0)
      (E F : ∀ m, Set (LassoSample (n m) (p m)))
      (hEF : ∀ m, E m ⊆ F m)
      (hE : Tendsto (fun m => (lassoWorkingLaw (n m) (p m) prior s).real (E m))
        atTop (𝓝 1)) :
      Tendsto (fun m => (lassoWorkingLaw (n m) (p m) prior s).real (F m))
        atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hE tendsto_const_nhds
    · intro m
      letI := lawProbability prior hPrior s m
      exact measureReal_mono (hEF m)
    · intro m
      letI := lawProbability prior hPrior s m
      calc
        _ ≤ (lassoWorkingLaw (n m) (p m) prior s).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
  let D := lassoBoundaryDomain delta eps
  let Q := lassoQStar delta eps
  let U := lassoUStar delta eps
  obtain ⟨hU, hQ, hQ0, hEnd⟩ := closed_boundary_branch_4daf038b delta eps hDelta hEpsPos hEpsLt
  have hU' : 0 < U := hU
  have hQ' : ContinuousOn Q D := hQ
  have model (s : ℝ≥0) := model_kkt_tail_de121c70 delta hDelta s
  let Quad := ℝ × ℝ × ℝ × ℝ
  let ratios : Quad → ℝ × ℝ := fun x =>
    (x.2.1 / max x.2.2.1 x.2.2.2, x.1 / max (x.1 + x.2.1) x.2.2.2)
  let stats (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) : Quad :=
    let sel := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
    let sig := lassoSupport sample.2.1
    ((sel \ sig).card / (p m : ℝ), (sel ∩ sig).card / (p m : ℝ),
      sig.card / (p m : ℝ), 1 / (p m : ℝ))
  let target (f d : ℝ) : Quad := (f, d, eps, 0)
  have ratioTarget (f d : ℝ) (hh : 0 < f + d) :
      ratios (target f d) = (d / eps, f / (f + d)) := by
    simp [ratios, target, max_eq_left hEpsPos.le, max_eq_left hh.le]
  have ratioContinuous (f d : ℝ) (hh : 0 < f + d) : ContinuousAt ratios (target f d) := by
    have c1 : Continuous (fun x : Quad => x.1) := continuous_fst
    have c2 : Continuous (fun x : Quad => x.2.1) := continuous_fst.comp continuous_snd
    have c3 : Continuous (fun x : Quad => x.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have c4 : Continuous (fun x : Quad => x.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
    apply ContinuousAt.prodMk
    · apply c2.continuousAt.div (c3.max c4).continuousAt
      simpa [target, max_eq_left hEpsPos.le] using hEpsPos.ne'
    · apply c1.continuousAt.div ((c1.add c2).max c4).continuousAt
      simpa [target, max_eq_left hh.le] using hh.ne'
  have ratioStats (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) :
      ratios (stats m sample lam) =
        (lassoTPP sample.2.1 ((fitPath m).fit sample.1 (lassoResponse sample) lam),
         lassoFDP sample.2.1 ((fitPath m).fit sample.1 (lassoResponse sample) lam)) := by
    let S := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
    let K := lassoSupport sample.2.1
    have hpm : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hcard : ((S \ K).card : ℝ) + ((S ∩ K).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter S K
    change (((S ∩ K).card : ℝ) / (p m : ℝ) / max ((K.card : ℝ) / (p m : ℝ)) (1 / (p m : ℝ)),
      ((S \ K).card : ℝ) / (p m : ℝ) /
        max (((S \ K).card : ℝ) / (p m : ℝ) + ((S ∩ K).card : ℝ) / (p m : ℝ)) (1 / (p m : ℝ))) =
      (((S ∩ K).card : ℝ) / (↑(max K.card 1) : ℝ), ((S \ K).card : ℝ) / (↑(max S.card 1) : ℝ))
    rw [← add_div, hcard, max_div_div_right hpm.le, max_div_div_right hpm.le,
      div_div_div_cancel_right₀ hpm.ne', div_div_div_cancel_right₀ hpm.ne']
    simp only [Nat.cast_max, Nat.cast_one]
  have invDim : Tendsto (fun m => (1 : ℝ) / (p m : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have uniform (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0) :
      LassoUniformBound fitPath prior s (lassoBoundaryDomain delta eps) (lassoQStar delta eps) := by
    intro l eta hl heta
    have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, hU'.le⟩
    obtain ⟨r, hr, hQr⟩ := Metric.continuousWithinAt_iff.mp (hQ' 0 h0D) eta heta
    let u0 := min U r / 2
    have hu0 : 0 < u0 := by dsimp [u0]; positivity
    have huU : u0 < U := by dsimp [u0]; linarith [min_le_left U r]
    have hur : u0 < r := by dsimp [u0]; linarith [min_le_right U r]
    let c := u0 * (eps / 2)
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨cutoff, hModel⟩ := model s
    obtain ⟨hSignal, hTail⟩ := hModel eps hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath
    let L := cutoff (∫ b : ℝ, b ^ 2 ∂prior) c l
    obtain ⟨hlL, E, hEmeas, hEprob, hE, _⟩ := hTail c l hc hl
    let I := Set.Icc l L
    let μ (m : ℕ) := lassoWorkingLaw (n m) (p m) prior s
    let trunc := delta < 1 ∧ lassoEpsStar delta < eps
    have tailGood (m : ℕ) (x : LassoSample (n m) (p m)) (lam : ℝ)
        (hx : x ∈ E m) (hL : L < lam)
        (hK : eps / 2 ≤ (stats m x lam).2.2.1) : lassoGoodAt (fitPath m) D Q eta x lam := by
      let b := (fitPath m).fit x.1 (lassoResponse x) lam
      let S := lassoSupport b
      let K := lassoSupport x.2.1
      have hpm : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
      have hSel : (S.card : ℝ) / (p m : ℝ) ≤ c := hE m x hx lam hL
      have hT : (stats m x lam).2.1 ≤ c := by
        change ((S ∩ K).card : ℝ) / (p m : ℝ) ≤ c
        apply le_trans _ hSel
        apply (div_le_div_iff_of_pos_right hpm).mpr
        exact_mod_cast Finset.card_mono Finset.inter_subset_left
      have hDen : eps / 2 ≤ max (stats m x lam).2.2.1 (stats m x lam).2.2.2 :=
        hK.trans (le_max_left _ _)
      have hpwr : lassoTPP x.2.1 b ≤ u0 := by
        have hpwr' : (ratios (stats m x lam)).1 ≤ u0 := by
          apply (div_le_iff₀ (lt_of_lt_of_le (by positivity : 0 < eps / 2) hDen)).mpr
          exact hT.trans (mul_le_mul_of_nonneg_left hDen hu0.le)
        simpa only [ratioStats] using hpwr'
      have hpp : 0 ≤ lassoTPP x.2.1 b := by unfold lassoTPP; positivity
      have hMem : lassoTPP x.2.1 b ∈ D := ⟨hpp, hpwr.trans huU.le⟩
      have hdist : dist (lassoTPP x.2.1 b) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hpp]
        exact hpwr.trans_lt hur
      have hval := hQr hMem hdist
      have hQzero : Q 0 = 0 := hQ0
      rw [Real.dist_eq, hQzero, sub_zero] at hval
      have hF : 0 ≤ lassoFDP x.2.1 b := by unfold lassoFDP; positivity
      change lassoTPP x.2.1 b ∈ D ∧ Q (lassoTPP x.2.1 b) - eta ≤ lassoFDP x.2.1 b
      exact ⟨hMem, (sub_nonpos.mpr ((le_abs_self _).trans hval.le)).trans hF⟩
    let joint := prior.prod (gaussianReal 0 1)
    let sel (a t : ℝ) := joint.real {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|}
    let fd (a : ℝ) := 2 * (1 - eps) * lassoPhi (-a)
    let td (a t : ℝ) := joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ a * t < |bw.1 + t * bw.2|}
    let calibrated (s' : ℝ≥0) (lam a t : ℝ) :=
      0 < a ∧ 0 < t ∧ t ^ 2 = (s' : ℝ) ^ 2 +
        (∫ bw : ℝ × ℝ, (Statlib.HighDim.MatrixAnalysis.soft (bw.1 + t * bw.2) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        lam = a * t * (1 - sel a t / delta)
    have positiveRates (s' : ℝ≥0) (hs' : 0 < s') (lam a t : ℝ) (hlam : 0 < lam)
        (hCal : calibrated s' lam a t) (hRisk : lassoRisk 0 a < delta) :
        0 < fd a + td a t ∧ td a t / eps ∈ D ∧ (trunc → td a t / eps < U) ∧
          Q (td a t / eps) ≤ fd a / (fd a + td a t) := by
      have hExt := PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.paper_42a0781ef6a04abc9d08225ad78278d5
        delta eps hDelta hEpsPos hEpsLt s' hs'
      have hPr : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.LassoPrior eps prior := by
        exact hPrior
      have hSt : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.LassoState delta s' prior lam t a :=
        (open PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported in by
        obtain ⟨ha, ht, hvar, hlamEq⟩ := hCal
        unfold LassoState
        refine ⟨ht, max_lt ?_ ha, ?_, ?_⟩
        · unfold lassoAlphaZero
          have hG := lasso_normal_tail_calculus_9f500c0b
          have hEq0 (x : ℝ) : lassoRisk 0 x = 2 * lassoH x := by
            unfold lassoRisk lassoH
            ring_nf
            rfl
          have hEq (x : ℝ) (hx : lassoH x = delta / 2) : lassoRisk 0 x = delta := by
            rw [hEq0, hx]
            ring
          let P (x : ℝ) := 2 * lassoPhi (-x)
          let B (x : ℝ) := 2 * lassoPhiDensity x
          let A (x : ℝ) := 1 + x ^ 2
          let R₀ (x : ℝ) := A x * P x - x * B x
          have hR (x : ℝ) : R₀ x = lassoRisk 0 x := by dsimp [R₀, A, P, B, lassoRisk]; ring
          have hDer (x : ℝ) : HasDerivAt R₀ (2 * (x * P x - B x)) x := by
            have hA : HasDerivAt A (2 * x) x := by
              simpa [A] using ((hasDerivAt_id x).fun_pow 2).const_add (1 : ℝ)
            have hP : HasDerivAt P (-B x) x := (hG.2.1 x).2.2.1
            have hB : HasDerivAt B (-x * B x) x := (hG.2.1 x).2.2.2
            convert (hA.mul hP).sub ((hasDerivAt_id x).mul hB) using 1
            dsimp only [A, id]
            ring
          have hAnt : StrictAntiOn R₀ (Set.Ici 0) := by
            apply strictAntiOn_of_deriv_neg (convex_Ici _)
              (continuous_iff_continuousAt.mpr (fun x => (hDer x).continuousAt)).continuousOn
            intro x hx
            rw [interior_Ici, Set.mem_Ioi] at hx
            rw [(hDer x).deriv]
            exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (hG.2.2.1 x hx))
          let A0 : Set ℝ := {x | lassoH x = delta / 2}
          have hBound (x : ℝ) (hx : x ∈ A0) : x ≤ a := by
            by_contra! hax
            have hh := hAnt ha.le (ha.le.trans hax.le) hax
            rw [hR, hR, hEq x hx] at hh
            linarith
          have hBound' (x : ℝ) (hx : x ∈ A0) : x < a := by
            refine lt_of_le_of_ne (hBound x hx) ?_
            intro heq
            subst x
            linarith [hEq a hx]
          by_cases hne : A0.Nonempty
          · have hbdd : BddAbove A0 := ⟨a, hBound⟩
            have hclosed : IsClosed A0 := by
              have hcR : Continuous R₀ := continuous_iff_continuousAt.mpr fun x => (hDer x).continuousAt
              have hset : A0 = {x | R₀ x = delta} := by
                ext x
                change lassoH x = delta / 2 ↔ R₀ x = delta
                rw [hR, hEq0]
                constructor <;> intro h <;> linarith
              rw [hset]
              exact isClosed_eq hcR continuous_const
            exact hBound' _ (hclosed.csSup_mem hne hbdd)
          · have he : A0 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            change sSup A0 < a
            simpa only [he, Real.sSup_empty] using ha
        · simpa only [lassoStateLaw, lassoSoftThreshold, joint, Statlib.HighDim.MatrixAnalysis.soft,
            div_eq_mul_inv, one_mul, mul_comm delta⁻¹] using hvar
        · simpa only [lassoStateLaw, lassoSelectionEvent, sel, joint, div_eq_mul_inv, one_mul,
            mul_comm delta⁻¹] using hlamEq)
      have hTPP : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.lassoTPPInfinity eps prior t a = td a t / eps :=
        (open PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported in by
        simp only [lassoTPPInfinity, lassoTDInfinity, lassoStateLaw, lassoSelectionEvent,
          td, joint, Set.inter_comm]
        rfl)
      have hFDP : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.lassoFDPInfinity eps prior t a = fd a / (fd a + td a t) :=
        (open PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported in by
        simp only [lassoFDPInfinity, lassoFDInfinity, lassoTDInfinity, lassoStateLaw,
          lassoSelectionEvent, td, joint, Set.inter_comm, fd]
        rfl)
      have hUpper : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.lassoUStar delta eps = U := by
        rfl
      have hBoundary (u : ℝ) : PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.lassoQStar delta eps u = Q u := by
        rfl
      have hExt' (u : ℝ) (hu : 0 < u) (huU : u < U) (hle : u ≤ td a t / eps) :
          Q u ≤ fd a / (fd a + td a t) := by
        rw [← hBoundary, ← hFDP]
        exact ((hExt u hu (hUpper.symm ▸ huU)).1 prior hPr lam hlam t a hSt (hTPP.symm ▸ hle)).le
      obtain ⟨ha, ht, _, hLam⟩ := hCal
      let ν := gaussianReal 0 1
      let Z : Set ℝ := {0}
      let N : Set ℝ := {b | b ≠ 0}
      let W : Set ℝ := {w | a < |w|}
      let A : Set (ℝ × ℝ) := {bw | a * t < |bw.1 + t * bw.2|}
      let B : Set (ℝ × ℝ) := {bw | bw.1 ≠ 0 ∧ a * t < |bw.1 + t * bw.2|}
      letI : IsProbabilityMeasure prior := hPrior.1
      letI : IsProbabilityMeasure joint := by dsimp [joint]; infer_instance
      have hN : prior N = ENNReal.ofReal eps := hPrior.2.2
      have hZm : MeasurableSet Z := measurableSet_singleton _
      have hZ : prior.real Z = 1 - eps := by
        have h := measureReal_add_measureReal_compl (μ := prior) hZm
        change prior.real Z + prior.real N = prior.real Set.univ at h
        rw [probReal_univ, measureReal_def prior N, hN, ENNReal.toReal_ofReal hEpsPos.le] at h
        linarith
      have hW : ν.real W = 2 * lassoPhi (-a) := by
        have hSym : ν (Set.Ioi a) = ν (Set.Iio (-a)) := by
          have hm : Measure.map (fun x : ℝ => -x) ν = ν := by
            simpa only [ν, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
          calc
            ν (Set.Ioi a) = (Measure.map (fun x : ℝ => -x) ν) (Set.Ioi a) := by rw [hm]
            _ = ν (Set.Iio (-a)) := by
              rw [Measure.map_apply measurable_neg isOpen_Ioi.measurableSet]
              congr 1
              apply Set.ext
              intro w
              change a < -w ↔ w < -a
              constructor <;> intro h <;> linarith
        have hI : ν.real (Set.Iio (-a)) = lassoPhi (-a) := by
          unfold lassoPhi
          rw [cdf_eq_real]
          change ν.real (Set.Iio (-a)) = ν.real (Set.Iic (-a))
          rw [← Set.Iio_union_right]
          have hdis : Disjoint (Set.Iio (-a)) ({-a} : Set ℝ) := Set.disjoint_left.mpr (by
            intro w hw he
            change w < -a at hw
            change w = -a at he
            linarith)
          rw [measureReal_union hdis (measurableSet_singleton _)]
          letI : NoAtoms ν := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
          have hsing : ν.real ({-a} : Set ℝ) = 0 := by simp [measureReal_def]
          rw [hsing, add_zero]
        have hUnion : W = Set.Ioi a ∪ Set.Iio (-a) := by
          ext w
          change a < |w| ↔ a < w ∨ w < -a
          rw [lt_abs]
          constructor <;> rintro (h | h)
          · exact Or.inl h
          · right; linarith
          · exact Or.inl h
          · right; linarith
        rw [hUnion, measureReal_union (Set.disjoint_left.mpr (by
          intro w hright hleft
          change a < w at hright
          change w < -a at hleft
          linarith)) isOpen_Iio.measurableSet]
        rw [show ν.real (Set.Ioi a) = ν.real (Set.Iio (-a)) from congrArg ENNReal.toReal hSym, hI]
        ring
      have hBm : MeasurableSet B := by
        exact (hZm.compl.preimage measurable_fst).inter
          (measurableSet_lt measurable_const
            (measurable_fst.add (measurable_const.mul measurable_snd)).abs)
      have hUnion : A = Z ×ˢ W ∪ B := by
        ext bw
        change a * t < |bw.1 + t * bw.2| ↔
          (bw.1 = 0 ∧ a < |bw.2|) ∨ (bw.1 ≠ 0 ∧ a * t < |bw.1 + t * bw.2|)
        by_cases hb : bw.1 = 0
        · rw [hb, zero_add, abs_mul, abs_of_pos ht, mul_comm a t, mul_lt_mul_iff_right₀ ht]
          simp
        · simp [hb]
      have hTotal : sel a t = fd a + td a t := by
        change joint.real A = fd a + joint.real B
        rw [hUnion, measureReal_union (Set.disjoint_left.mpr (by
          intro _ hz hb
          exact hb.1 hz.1)) hBm]
        congr 1
        change (prior.prod ν).real (Z ×ˢ W) = fd a
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def, hZ, hW]
        dsimp [fd]
        ring
      have hFpos : 0 < fd a := by
        have hP : 0 < 2 * lassoPhi (-a) := (lasso_normal_tail_calculus_9f500c0b.2.1 a).1
        dsimp [fd]
        nlinarith only [mul_pos (sub_pos.mpr hEpsLt) hP]
      have hDnon : 0 ≤ td a t := measureReal_nonneg
      have hTot : 0 < fd a + td a t := add_pos_of_pos_of_nonneg hFpos hDnon
      have hTotδ : fd a + td a t < delta := by
        change lam = a * t * (1 - sel a t / delta) at hLam
        rw [hTotal] at hLam
        have hpos : 0 < 1 - (fd a + td a t) / delta :=
          pos_of_mul_pos_right (hLam ▸ hlam) (mul_pos ha ht).le
        exact (div_lt_one hDelta).mp (sub_pos.mp hpos)
      let u := td a t / eps
      have hu0 : 0 ≤ u := div_nonneg hDnon hEpsPos.le
      have hDle : td a t ≤ eps := by
        change joint.real B ≤ eps
        calc
          _ ≤ joint.real (N ×ˢ (Set.univ : Set ℝ)) := measureReal_mono (fun _ hb => ⟨hb.1, trivial⟩)
          _ = eps := by
            change (prior.prod ν).real (N ×ˢ (Set.univ : Set ℝ)) = eps
            rw [measureReal_def, Measure.prod_prod, hN, measure_univ, mul_one, ENNReal.toReal_ofReal hEpsPos.le]
      have hAtEnd (hle : U ≤ u) : Q U ≤ fd a / (fd a + td a t) := by
        let S : Set ℝ := Subtype.val '' {x : D | Q x ≤ fd a / (fd a + td a t)}
        have hS : IsClosed S := by
          apply (show IsClosed D from isClosed_Icc).isClosedMap_subtype_val
          exact isClosed_le (continuousOn_iff_continuous_restrict.mp hQ') continuous_const
        have hsub : Set.Ioo 0 U ⊆ S := by
          intro x hx
          exact ⟨⟨x, Set.Ioo_subset_Icc_self hx⟩, hExt' x hx.1 hx.2 (hx.2.le.trans hle), rfl⟩
        have hsub' := hS.closure_subset_iff.mpr hsub
        rw [closure_Ioo (ne_of_lt hU')] at hsub'
        obtain ⟨v, hv, hvU⟩ := hsub' (show U ∈ Set.Icc 0 U from ⟨hU'.le, le_rfl⟩)
        change Q (v : ℝ) ≤ fd a / (fd a + td a t) at hv
        simpa only [hvU] using hv
      have hStrict (htr : trunc) : u < U := by
        by_contra! hge
        obtain ⟨f', hf', hsum, hrat⟩ := hEnd htr
        change f' + eps * U = delta at hsum
        change Q U = f' / (f' + eps * U) at hrat
        have hcmp := hAtEnd hge
        rw [hrat] at hcmp
        have hx := (div_le_div_iff₀ (hsum ▸ hDelta) hTot).mp hcmp
        have hDU : eps * U ≤ td a t := by
          have hz := (le_div_iff₀ hEpsPos).mp hge
          simpa only [mul_comm U eps] using hz
        have hm := mul_le_mul_of_nonneg_left hDU hDelta.le
        have hm' := mul_lt_mul_of_pos_left hTotδ (mul_pos hEpsPos hU')
        have hcalc : f' * (fd a + td a t) - fd a * (f' + eps * U) =
            delta * td a t - (eps * U) * (fd a + td a t) := by rw [← hsum]; ring
        linarith only [hx, hm, hm', hcalc]
      have huU : u ≤ U := by
        by_cases htr : trunc
        · exact (hStrict htr).le
        · have hUn : U = 1 := by dsimp [U, lassoUStar]; exact if_neg htr
          rw [hUn]
          exact (div_le_one hEpsPos).mpr hDle
      refine ⟨hTot, ⟨hu0, huU⟩, hStrict, ?_⟩
      change Q u ≤ _
      rcases hu0.eq_or_lt with hz | hz
      · rw [← hz, show Q 0 = 0 from hQ0]
        positivity
      · rcases huU.eq_or_lt with hEq | hLt
        · rw [hEq]
          exact hAtEnd hEq.ge
        · exact hExt' u hz hLt le_rfl
    have hCompact : ∃ (f d : ℝ → ℝ), ContinuousOn f I ∧ ContinuousOn d I ∧
        (∀ lam ∈ I, 0 < f lam + d lam ∧ d lam / eps ∈ D ∧
          (trunc → d lam / eps < U) ∧ Q (d lam / eps) ≤ f lam / (f lam + d lam)) ∧
        (∀ e : ℝ, 0 < e → ∃ G : ∀ m, Set (LassoSample (n m) (p m)),
          (∀ m, MeasurableSet (G m)) ∧ Tendsto (fun m => (μ m).real (G m)) atTop (𝓝 1) ∧
          ∀ m x, x ∈ G m → ∀ lam ∈ I,
            |(stats m x lam).1 - f lam| ≤ e ∧ |(stats m x lam).2.1 - d lam| ≤ e) := by
      by_cases hs : s = 0
      · subst s
        obtain ⟨f, d, hf, hd, hG, hlim⟩ := noiseless_compact_transfer_8a737b3d
          delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath l L hl hlL
        refine ⟨f, d, hf, hd, ?_, hG⟩
        intro lam hlam
        obtain ⟨⟨sk, st, a, t, hsk, _, hCal, _, _, _, hfLim, hdLim⟩, hh, hhδ⟩ := hlim lam hlam
        have hcomp k := positiveRates (sk k) (hsk k) lam (st k).1 (st k).2
          (hl.trans_le hlam.1) (hCal k).1 (hCal k).2
        have huLim := hdLim.div_const eps
        have hu : d lam / eps ∈ D := (show IsClosed D from isClosed_Icc).mem_of_tendsto huLim
          (Eventually.of_forall fun k => (hcomp k).2.1)
        have hqLim := (hQ' _ hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨huLim, Eventually.of_forall fun k => (hcomp k).2.1⟩)
        have hrLim := hfLim.div (hfLim.add hdLim) hh.ne'
        have hcmp := le_of_tendsto_of_tendsto hqLim hrLim
          (Eventually.of_forall fun k => (hcomp k).2.2.2)
        refine ⟨hh, hu, ?_, hcmp⟩
        intro ht
        by_contra! hge
        have heq : d lam / eps = U := le_antisymm hu.2 hge
        have hdEq : d lam = eps * U := by
          have := (div_eq_iff hEpsPos.ne').mp heq
          linarith
        obtain ⟨f', hf', hsum, hratio⟩ := hEnd ht
        change Q U = f' / (f' + eps * U) at hratio
        rw [heq, hratio] at hcmp
        have hcross := (div_le_div_iff₀ (hsum ▸ hDelta) hh).mp hcmp
        have hfac : 0 < eps * U := mul_pos hEpsPos hU'
        have hff : f' ≤ f lam := by
          apply (mul_le_mul_iff_of_pos_right hfac).mp
          rw [hdEq] at hcross
          linarith only [hcross, show f' * (f lam + eps * U) - f lam * (f' + eps * U) =
            f' * (eps * U) - f lam * (eps * U) by ring]
        linarith
      · have hs' : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
        obtain ⟨st, hCal, hf, hd, hG⟩ := noisy_compact_path_6b2d767b
          delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs' fitPath l L hl hlL
        refine ⟨fun lam => fd (st lam).1, fun lam => td (st lam).1 (st lam).2, hf, hd, ?_, hG⟩
        intro lam hlam
        obtain ⟨hh, hu, hlt, hcmp⟩ := positiveRates s hs' lam (st lam).1 (st lam).2
          (hl.trans_le hlam.1) (hCal lam hlam).1 (hCal lam hlam).2.1
        exact ⟨hh, hu, hlt, hcmp⟩
    obtain ⟨f, d, hf, hd, hCompare, hG⟩ := hCompact
    have hI : IsCompact I := isCompact_Icc
    have hD : IsCompact D := isCompact_Icc
    obtain ⟨rq, hrq, hqclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hD.uniformContinuousOn_of_continuous hQ') (eta / 2) (by positivity)
    have hMargin : ∃ a : ℝ, 0 < a ∧ ∀ lam ∈ I, trunc → d lam / eps + a ≤ U := by
      by_cases ht : trunc
      · obtain ⟨z, hz, hmax⟩ := hI.exists_isMaxOn ⟨l, le_rfl, hlL.le⟩ (hd.div_const eps)
        refine ⟨U - d z / eps, sub_pos.mpr ((hCompare z hz).2.2.1 ht), ?_⟩
        intro lam hlam _
        have hle : d lam / eps ≤ d z / eps := hmax hlam
        linarith
      · exact ⟨1, by norm_num, fun _ _ h => (ht h).elim⟩
    obtain ⟨a, ha, haU⟩ := hMargin
    let R := min a (min rq (eta / 2))
    have hR : 0 < R := by dsimp [R]; positivity
    let K : Set Quad := (fun lam => target (f lam) (d lam)) '' I
    have hKcomp : IsCompact K := by
      apply hI.image_of_continuousOn
      exact hf.prodMk (hd.prodMk (continuousOn_const.prodMk continuousOn_const))
    have hKcont : ∀ x ∈ K, ContinuousAt ratios x := by
      rintro _ ⟨lam, hlam, rfl⟩
      exact ratioContinuous _ _ (hCompare lam hlam).1
    have hUni : ∃ e > 0, ∀ lam ∈ I, ∀ x : Quad,
        dist x (target (f lam) (d lam)) < e →
        dist (ratios x) (d lam / eps, f lam / (f lam + d lam)) < R := by
      have hEnt : {p : (ℝ × ℝ) × (ℝ × ℝ) | dist p.1 p.2 < R} ∈ uniformity (ℝ × ℝ) :=
        Metric.mem_uniformity_dist.mpr ⟨R, hR, fun _ _ h => h⟩
      obtain ⟨e, he, hclose⟩ := Metric.mem_uniformity_dist.mp
        (hKcomp.uniformContinuousAt_of_continuousAt ratios hKcont hEnt)
      refine ⟨e, he, fun lam hlam x hx => ?_⟩
      rw [← ratioTarget _ _ (hCompare lam hlam).1, dist_comm]
      exact hclose (by rwa [dist_comm]) ⟨lam, hlam, rfl⟩
    obtain ⟨e, he, hUni⟩ := hUni
    let tol := min (eps / 2) (e / 2)
    have htol : 0 < tol := by dsimp [tol]; positivity
    have htole : tol < e := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨G, hGmeas, hGprob, hGgood⟩ := hG tol htol
    let C (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      {x | tol < |(stats m x l).2.2.1 - eps|}
    have hC := hSignal tol htol
    let F (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      {x | ∀ lam, l ≤ lam → lassoGoodAt (fitPath m) D Q eta x lam}
    have hgood : ∀ᶠ m in atTop, ∀ x, x ∈ E m → x ∈ G m → x ∉ C m → x ∈ F m := by
      filter_upwards [invDim.eventually (Iio_mem_nhds he)] with m hm
      intro x hxE hxG hxC lam hlam
      have hk : |(stats m x lam).2.2.1 - eps| ≤ tol := le_of_not_gt hxC
      by_cases hL : L < lam
      · apply tailGood m x lam hxE hL
        linarith [(neg_abs_le ((stats m x lam).2.2.1 - eps)), show tol ≤ eps / 2 from min_le_left _ _]
      · have hlamI : lam ∈ I := ⟨hlam, le_of_not_gt hL⟩
        obtain ⟨hfc, hdc⟩ := hGgood m x hxG lam hlamI
        have hdist : dist (stats m x lam) (target (f lam) (d lam)) < e := by
          change dist (stats m x lam : ℝ × ℝ × ℝ × ℝ) (f lam, d lam, eps, 0) < e
          rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, sup_lt_iff, sup_lt_iff, sup_lt_iff]
          simp only [Real.dist_eq, sub_zero]
          have hi : |(stats m x lam).2.2.2| < e := by
            change |(1 : ℝ) / (p m : ℝ)| < e
            rwa [abs_of_nonneg (by positivity)]
          exact ⟨hfc.trans_lt htole, hdc.trans_lt htole, hk.trans_lt htole, hi⟩
        have hclose := hUni lam hlamI _ hdist
        rw [ratioStats, Prod.dist_eq, sup_lt_iff] at hclose
        let b := (fitPath m).fit x.1 (lassoResponse x) lam
        let w := lassoTPP x.2.1 b
        let v := lassoFDP x.2.1 b
        change dist w (d lam / eps) < R ∧ dist v (f lam / (f lam + d lam)) < R at hclose
        have hw0 : 0 ≤ w := by dsimp [w, lassoTPP]; positivity
        have hwU : w ≤ U := by
          by_cases ht : trunc
          · rw [Real.dist_eq] at hclose
            have hwa := (le_abs_self (w - d lam / eps)).trans_lt (hclose.1.trans_le (min_le_left _ _))
            linarith [haU lam hlamI ht]
          · have hUn : U = 1 := by dsimp [U, lassoUStar]; exact if_neg ht
            rw [hUn]
            unfold w lassoTPP
            apply (div_le_iff₀ (by positivity)).mpr
            rw [one_mul]
            exact_mod_cast (Finset.card_mono Finset.inter_subset_right).trans (le_max_left _ 1)
        have hwD : w ∈ D := ⟨hw0, hwU⟩
        have hQR := hqclose w hwD _ (hCompare lam hlamI).2.1
          (hclose.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.dist_eq] at hQR hclose
        change w ∈ D ∧ Q w - eta ≤ v
        refine ⟨hwD, ?_⟩
        have hv := (neg_abs_le (v - f lam / (f lam + d lam)))
        have hv' := hclose.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hVerr : |v - f lam / (f lam + d lam)| < eta / 2 := hv'
        have hQerr : |Q w - Q (d lam / eps)| < eta / 2 := hQR
        linarith only [hVerr, hQerr, hv, (hCompare lam hlamI).2.2.2,
          le_abs_self (Q w - Q (d lam / eps))]
    have complMass (B : ∀ m, Set (LassoSample (n m) (p m))) (hB : ∀ m, MeasurableSet (B m))
        (hBprob : Tendsto (fun m => (μ m).real (B m)) atTop (𝓝 1)) :
        Tendsto (fun m => (μ m).real (B m)ᶜ) atTop (𝓝 0) := by
      have hc' : Tendsto (fun m => 1 - (μ m).real (B m)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hBprob
      apply hc'.congr'
      apply Eventually.of_forall
      intro m
      letI := lawProbability prior hPrior s m
      have hh := measureReal_add_measureReal_compl (μ := μ m) (hB m)
      rw [probReal_univ] at hh
      linarith
    have hBad := (complMass E hEmeas hEprob).add ((complMass G hGmeas hGprob).add hC)
    have hLower : Tendsto (fun m => 1 - ((μ m).real (E m)ᶜ + ((μ m).real (G m)ᶜ + (μ m).real (C m))))
        atTop (𝓝 1) := by
      simpa only [add_zero, sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hBad
    change Tendsto (fun m => (μ m).real (F m)) atTop (𝓝 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
    · filter_upwards [hgood] with m hgoodm
      letI := lawProbability prior hPrior s m
      have hsub : Set.univ ⊆ F m ∪ ((E m)ᶜ ∪ ((G m)ᶜ ∪ C m)) := by
        intro x _
        by_cases hE' : x ∈ E m
        · by_cases hG' : x ∈ G m
          · by_cases hC' : x ∈ C m
            · exact Or.inr (Or.inr (Or.inr hC'))
            · exact Or.inl (hgoodm x hE' hG' hC')
          · exact Or.inr (Or.inr (Or.inl hG'))
        · exact Or.inr (Or.inl hE')
      have h1 : 1 ≤ (μ m).real (F m ∪ ((E m)ᶜ ∪ ((G m)ᶜ ∪ C m))) := by
        rw [← probReal_univ (μ := μ m)]
        exact measureReal_mono hsub
      have h2 : (μ m).real ((E m)ᶜ ∪ ((G m)ᶜ ∪ C m)) ≤
          (μ m).real (E m)ᶜ + ((μ m).real (G m)ᶜ + (μ m).real (C m)) :=
        (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      linarith [measureReal_union_le (μ := μ m) (F m) ((E m)ᶜ ∪ ((G m)ᶜ ∪ C m))]
    · apply Eventually.of_forall
      intro m
      letI := lawProbability prior hPrior s m
      simpa only [probReal_univ] using measureReal_mono (μ := μ m) (Set.subset_univ (F m))
  refine ⟨fun prior hPrior => uniform prior hPrior 0,
    fun prior hPrior s _ => uniform prior hPrior s, ?_, ?_⟩
  · intro prior hPrior s c1 c2 hc1 hc2 chooseLam _ hChoose
    apply liftEvent prior hPrior s _ _ _ (uniform prior hPrior s c1 c2 hc1 hc2)
    intro m sample hSample
    exact hSample _ (hChoose m (lassoResponse sample) sample.1)
  · intro q hq _ hgap s hs
    change ContinuousOn q D at hq
    change ∃ u ∈ D, Q u < q u at hgap
    let I := Set.Ioo (0 : ℝ) U
    have hID : I ⊆ D := Set.Ioo_subset_Icc_self
    have hInterior : ∃ u ∈ I, Q u < q u := by
      by_contra! h
      let S : Set ℝ := Subtype.val '' {u : D | q u ≤ Q u}
      have hS : IsClosed S := by
        apply (show IsClosed D from isClosed_Icc).isClosedMap_subtype_val
        exact isClosed_le (continuousOn_iff_continuous_restrict.mp hq)
          (continuousOn_iff_continuous_restrict.mp hQ')
      have hIS : I ⊆ S := by
        intro u hu
        exact ⟨⟨u, hID hu⟩, h u hu, rfl⟩
      have hDS : D ⊆ S := by
        have hh := hS.closure_subset_iff.mpr hIS
        rw [show closure I = D from closure_Ioo (ne_of_lt hU')] at hh
        exact hh
      obtain ⟨u, hu, hlt⟩ := hgap
      obtain ⟨v, hv, rfl⟩ := hDS hu
      exact (not_lt_of_ge hv) hlt
    obtain ⟨u, hu, hlt⟩ := hInterior
    let g := (q u - Q u) / 2
    have hg : 0 < g := by dsimp [g]; linarith
    let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' I
    let O := S ∩ {z : ℝ × ℝ | z.2 + g < q z.1}
    have hO : IsOpen O := by
      have hOpenS : IsOpen S := isOpen_Ioo.preimage continuous_fst
      have hc : ContinuousOn (q ∘ Prod.fst) S :=
        hq.comp continuousOn_fst (fun _ hz => hID hz)
      have hc' : ContinuousOn (fun z : ℝ × ℝ => q z.1 - (z.2 + g)) S :=
        hc.sub (continuousOn_snd.add continuousOn_const)
      convert hc'.isOpen_inter_preimage hOpenS (isOpen_Ioi (a := (0 : ℝ))) using 1
      ext z
      change (z ∈ S ∧ z.2 + g < q z.1) ↔ (z ∈ S ∧ 0 < q z.1 - (z.2 + g))
      exact and_congr_right (fun _ => sub_pos.symm)
    have hPair : (u, Q u) ∈ O := by
      change u ∈ I ∧ Q u + g < q u
      refine ⟨hu, ?_⟩
      dsimp [g]
      linarith
    obtain ⟨prior, M, rho, l0, l1, f0, d0, f1, d1, hPrior, _, _, _, _, h0, h1⟩ :=
      joint_same_prior_approach_007010f9 delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos
        hn hp hRatio fitPath s hs u hu.1 hu.2 O hO hPair
    have refute (s' : ℝ≥0) (l f d : ℝ) (hl : 0 < l) (hh : 0 < f + d)
        (hfd : (d / eps, f / (f + d)) ∈ O)
        (hf : ∀ t : ℝ, 0 < t → Tendsto (fun m =>
          (lassoWorkingLaw (n m) (p m) prior s').real {sample | t < |(stats m sample l).1 - f|}) atTop (𝓝 0))
        (hd : ∀ t : ℝ, 0 < t → Tendsto (fun m =>
          (lassoWorkingLaw (n m) (p m) prior s').real {sample | t < |(stats m sample l).2.1 - d|}) atTop (𝓝 0)) :
        ¬ LassoUniformBound fitPath prior s' D q := by
      have hNear : ∃ t > 0, ∀ x, dist x (target f d) < t → ratios x ∈ O := by
        obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO _ hfd
        obtain ⟨t, ht, htr⟩ := Metric.continuousAt_iff.mp (ratioContinuous f d hh) r hr
        refine ⟨t, ht, fun x hx => hrO (Metric.mem_ball.mpr ?_)⟩
        rw [← ratioTarget f d hh]
        exact htr hx
      obtain ⟨t, ht, hNear⟩ := hNear
      obtain ⟨_, hModel⟩ := model s'
      have hk := (hModel eps hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath).1
        (t / 2) (by positivity)
      let μ (m : ℕ) := lassoWorkingLaw (n m) (p m) prior s'
      let A (m : ℕ) : Set (LassoSample (n m) (p m)) := {x | t / 2 < |(stats m x l).1 - f|}
      let B (m : ℕ) : Set (LassoSample (n m) (p m)) := {x | t / 2 < |(stats m x l).2.1 - d|}
      let C (m : ℕ) : Set (LassoSample (n m) (p m)) := {x | t / 2 < |(stats m x l).2.2.1 - eps|}
      have hSum : Tendsto (fun m => (μ m).real (A m) + ((μ m).real (B m) + (μ m).real (C m)))
          atTop (𝓝 0) := by
        simpa only [add_zero] using (hf (t / 2) (by positivity)).add
          ((hd (t / 2) (by positivity)).add hk)
      let F (m : ℕ) : Set (LassoSample (n m) (p m)) := {x | ∀ lam, l ≤ lam → lassoGoodAt (fitPath m) D q g x lam}
      have hIncl : ∀ᶠ m in atTop, F m ⊆ A m ∪ (B m ∪ C m) := by
        filter_upwards [invDim.eventually (Iio_mem_nhds ht)] with m hm
        intro x hx
        by_contra hx'
        have ha : |(stats m x l).1 - f| ≤ t / 2 := le_of_not_gt (fun h => hx' (Or.inl h))
        have hb : |(stats m x l).2.1 - d| ≤ t / 2 := le_of_not_gt (fun h => hx' (Or.inr (Or.inl h)))
        have hc : |(stats m x l).2.2.1 - eps| ≤ t / 2 := le_of_not_gt (fun h => hx' (Or.inr (Or.inr h)))
        have hdist : dist (stats m x l) (target f d) < t := by
          change dist (stats m x l : ℝ × ℝ × ℝ × ℝ) (f, d, eps, 0) < t
          rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, sup_lt_iff, sup_lt_iff, sup_lt_iff]
          simp only [Real.dist_eq, sub_zero]
          have hi : |(stats m x l).2.2.2| < t := by
            change |(1 : ℝ) / (p m : ℝ)| < t
            rwa [abs_of_nonneg (by positivity)]
          exact ⟨by linarith, by linarith, by linarith, hi⟩
        have hxO := hNear _ hdist
        rw [ratioStats] at hxO
        have hless := hxO.2
        have hgood := hx l le_rfl
        dsimp [lassoGoodAt] at hgood
        exact (not_lt_of_ge (sub_le_iff_le_add.mp hgood.2)) (by simpa [add_comm] using hless)
      have hzero : Tendsto (fun m => (μ m).real (F m)) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
        · exact Eventually.of_forall (fun _ => measureReal_nonneg)
        · filter_upwards [hIncl] with m hm
          letI := lawProbability prior hPrior s' m
          calc
            _ ≤ (μ m).real (A m ∪ (B m ∪ C m)) := measureReal_mono hm
            _ ≤ (μ m).real (A m) + ((μ m).real (B m) + (μ m).real (C m)) :=
              (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      intro hb
      exact zero_ne_one (tendsto_nhds_unique hzero (hb l g hl hg))
    obtain ⟨hl0, hf0, hd0, hh0, _, _, hfd0⟩ := h0
    obtain ⟨hl1, hf1, hd1, hh1, _, _, hfd1⟩ := h1
    exact ⟨prior, hPrior, refute 0 l0 f0 d0 hl0 hh0 hfd0 hf0 hd0,
      refute s l1 f1 d1 hl1 hh1 hfd1 hf1 hd1⟩
  /- @proof-region region.root.8fe259c33066 end -/

end

end Statlib.Imported

