import Lean
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Vocabulary
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.ProvedNodes
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Base

namespace PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_f6989976e9764dd89cc226ddc5c3c69c
    (m : ℕ) (hm : 2 ≤ m)
    (K : ℕ) (hK : 1 ≤ K)
    (C : Finset (Finset (Edge m))) (hC : ∀ s ∈ C, s.card = K)
    (ν : ↥C → ℝ) (hν_nonneg : ∀ s : ↥C, 0 ≤ ν s) (hν_sum : ∑ s : ↥C, ν s = 1)
    (δ μ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ : 0 < μ) :
    (Real.sqrt (2 * Real.log (2 * (numEdges m : ℝ) / δ)) +
          Real.sqrt (2 * Real.log (2 / δ)) ≤ μ →
        risk (nullMeasure m) (mixtureMeasure m μ C ν) (outlierTest m δ) ≤ δ) ∧
      (Real.sqrt ((8 * (numEdges m : ℝ) / (K : ℝ) ^ 2) * Real.log (2 / δ)) ≤ μ →
        risk (nullMeasure m) (mixtureMeasure m μ C ν) (averageTest m K μ) ≤ δ) ∧
      (Real.sqrt ((2 / (K : ℝ)) * Real.log (C.card : ℝ)) +
          2 * Real.sqrt ((2 / (K : ℝ)) * Real.log (2 / δ)) ≤ μ →
        risk (nullMeasure m) (mixtureMeasure m μ C ν) (scanTest m K C μ) ≤ δ)
:= by
  /- @proof-region region.root.ba95a32b77d9 begin -/
  classical
  have hEdgeNonempty : Nonempty (Edge m) := by
    refine ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩⟩
    show (0 : ℕ) < 1
    omega
  have hnpos : 0 < numEdges m := by
    rw [numEdges]
    exact Fintype.card_pos_iff.mpr hEdgeNonempty
  have hC_nonempty : C.Nonempty := by
    by_contra hCne
    rw [Finset.not_nonempty_iff_eq_empty] at hCne
    haveI : IsEmpty ↥C := by
      refine ⟨fun s => ?_⟩
      have hs : (s : Finset (Edge m)) ∈ C := s.2
      have hEq := congrArg
        (fun A : Finset (Finset (Edge m)) => (s : Finset (Edge m)) ∈ A) hCne
      have hFalse : (s : Finset (Edge m)) ∈ (∅ : Finset (Finset (Edge m))) :=
        hEq.mp hs
      simpa using hFalse
    have hzero : (∑ s : ↥C, ν s) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      exact isEmptyElim s
    linarith
  haveI : Nonempty (Edge m) := hEdgeNonempty
  haveI : Nonempty ↥C := by
    rcases hC_nonempty with ⟨s, hs⟩
    exact ⟨⟨s, hs⟩⟩
  have hCcardpos : 0 < C.card := Finset.card_pos.mpr hC_nonempty
  have hlogδ : 0 < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlogNδ : 0 < Real.log (2 * (numEdges m : ℝ) / δ) := by
    apply Real.log_pos
    have hn1 : (1 : ℝ) ≤ (numEdges m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hnpos
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have hprob_cond : ∀ s : Finset (Edge m),
      IsProbabilityMeasure (conditionalMeasure m μ s) := by
    intro s
    rw [conditionalMeasure]
    infer_instance
  have hrisk :
      ∀ Δ : (Edge m → ℝ) → ℝ,
        risk (nullMeasure m) (mixtureMeasure m μ C ν) Δ =
          (nullMeasure m).real {y | Δ y = 1} +
            ∑ s : ↥C,
              ν s * (conditionalMeasure m μ (s : Finset (Edge m))).real {y | Δ y = 0} := by
    intro Δ
    rw [risk]
    congr 1
    simp only [Measure.real_def, mixtureMeasure, Measure.finset_sum_apply, Measure.smul_apply]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro s hs
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hν_nonneg s)]
    · intro s hs
      haveI := hprob_cond (s : Finset (Edge m))
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hrisk_le :
      ∀ Δ : (Edge m → ℝ) → ℝ,
        (nullMeasure m).real {y | Δ y = 1} ≤ δ / 2 →
          (∀ s : ↥C,
              (conditionalMeasure m μ (s : Finset (Edge m))).real {y | Δ y = 0} ≤ δ / 2) →
            risk (nullMeasure m) (mixtureMeasure m μ C ν) Δ ≤ δ := by
    intro Δ hQ hP
    rw [hrisk Δ]
    have hsum :
        (∑ s : ↥C,
            ν s * (conditionalMeasure m μ (s : Finset (Edge m))).real {y | Δ y = 0}) ≤
          ∑ s : ↥C, ν s * (δ / 2) := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (hP s) (hν_nonneg s)
    have hsumconst : (∑ s : ↥C, ν s * (δ / 2)) = δ / 2 := by
      rw [← Finset.sum_mul, hν_sum, one_mul]
    linarith
  have hexp_logδ : Real.exp (-(Real.log (2 / δ))) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0]
  let E : Finset (Edge m) := Finset.univ
  have hE_nonempty : E.Nonempty :=
    ⟨Classical.choice hEdgeNonempty, by simp [E]⟩
  have hEcard : E.card = numEdges m := by simp [E, numEdges]
  have hprob_null : IsProbabilityMeasure (nullMeasure m) := by
    rw [nullMeasure]
    infer_instance
  refine ⟨?_, ?_, ?_⟩
  · intro hμout
    let t : ℝ := t_out m δ
    let b : ℝ := Real.sqrt (2 * Real.log (2 / δ))
    have ht_nonneg : 0 ≤ t := by
      dsimp [t, t_out]
      exact Real.sqrt_nonneg _
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have hsig : t + b ≤ μ := by simpa [t, b, t_out] using hμout
    have ht_le_mu : t ≤ μ := by linarith
    have hb_le_mu_sub : b ≤ μ - t := by linarith
    have hargNpos : 0 < 2 * Real.log (2 * (numEdges m : ℝ) / δ) :=
      mul_pos (by norm_num) hlogNδ
    have ht_sq : t ^ 2 = 2 * Real.log (2 * (numEdges m : ℝ) / δ) := by
      dsimp [t, t_out]
      exact Real.sq_sqrt hargNpos.le
    have hnR : 0 < (numEdges m : ℝ) := by exact_mod_cast hnpos
    have hTsup : ∀ y : Edge m → ℝ,
        t < T_out m y ↔ ∃ e : Edge m, t < y e := by
      intro y
      constructor
      · intro hlt
        by_contra hnone
        push_neg at hnone
        have hle : T_out m y ≤ t := ciSup_le (fun e => hnone e)
        linarith
      · rintro ⟨e, he⟩
        have hle : y e ≤ T_out m y := Finite.le_ciSup (fun j : Edge m => y j) e
        linarith
    have hcoord (e : Edge m) :
        (nullMeasure m).real {y : Edge m → ℝ | t < y e} ≤
          δ / (2 * (numEdges m : ℝ)) := by
      have heval : Measurable (fun y : Edge m → ℝ => y e) := by fun_prop
      have hmap : Measure.map (fun y : Edge m → ℝ => y e) (nullMeasure m) =
          gaussianReal 0 (1 : NNReal) := by
        have h := Measure.pi_map_eval
          (μ := fun _ : Edge m => gaussianReal 0 (1 : NNReal)) e
        simpa [nullMeasure] using h
      have hsub : {y : Edge m → ℝ | t < y e} ⊆ {y : Edge m → ℝ | t ≤ y e} := by
        intro y hy
        change t < y e at hy
        exact le_of_lt hy
      have h1 : (nullMeasure m).real {y : Edge m → ℝ | t < y e} ≤
          (nullMeasure m).real {y : Edge m → ℝ | t ≤ y e} := measureReal_mono hsub
      have hQcoord : (nullMeasure m).real {y : Edge m → ℝ | t ≤ y e} =
          (gaussianReal 0 (1 : NNReal)).real {x : ℝ | t ≤ x} := by
        have hm := congrArg (fun ν : Measure ℝ => ν.real {x : ℝ | t ≤ x}) hmap
        dsimp only at hm
        simp only [Measure.real_def] at hm
        rw [Measure.map_apply (f := fun y : Edge m → ℝ => y e)
          (μ := nullMeasure m) (s := {x : ℝ | t ≤ x}) heval measurableSet_Ici] at hm
        simp only [Measure.real_def]
        exact hm
      have htail := (gaussian_tail_two_sided_bb49a8e2
        0 (1 : NNReal) (by norm_num) t).1 ht_nonneg
      have htailReal :
          (gaussianReal 0 (1 : NNReal)).real {x : ℝ | t ≤ x} ≤
            Real.exp (-(((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) := by
        rw [Measure.real_def]
        calc
          ((gaussianReal 0 (1 : NNReal)) {x : ℝ | t ≤ x}).toReal ≤
              (ENNReal.ofReal
                (Real.exp (-(((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
          _ = Real.exp (-(((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) :=
            ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hargpos : 0 < 2 * (numEdges m : ℝ) / δ :=
        div_pos (mul_pos (by norm_num) hnR) hδ0
      have hexpN :
          Real.exp (-(Real.log (2 * (numEdges m : ℝ) / δ))) =
            δ / (2 * (numEdges m : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hargpos]
        field_simp [hδ0.ne', hnR.ne']
      have hexpQ :
          Real.exp (-(((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) =
            δ / (2 * (numEdges m : ℝ)) := by
        have harg : ((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)) =
            Real.log (2 * (numEdges m : ℝ) / δ) := by
          simp only [sub_zero, NNReal.coe_one, mul_one]
          rw [ht_sq]
          ring
        rw [harg]
        exact hexpN
      calc
        (nullMeasure m).real {y : Edge m → ℝ | t < y e} ≤
            (nullMeasure m).real {y : Edge m → ℝ | t ≤ y e} := h1
        _ = (gaussianReal 0 (1 : NNReal)).real {x : ℝ | t ≤ x} := hQcoord
        _ ≤ Real.exp (-(((t - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) := htailReal
        _ = δ / (2 * (numEdges m : ℝ)) := hexpQ
    have hQerr : (nullMeasure m).real {y | outlierTest m δ y = 1} ≤ δ / 2 := by
      have hset : {y : Edge m → ℝ | outlierTest m δ y = 1} =
          {y : Edge m → ℝ | t < T_out m y} := by
        ext y
        simp [outlierTest, t]
      rw [hset]
      have hEq : {y : Edge m → ℝ | t < T_out m y} =
          ⋃ e : Edge m, {y : Edge m → ℝ | t < y e} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        exact hTsup y
      rw [hEq]
      calc
        (nullMeasure m).real (⋃ e : Edge m, {y : Edge m → ℝ | t < y e}) ≤
            ∑ e : Edge m, (nullMeasure m).real {y : Edge m → ℝ | t < y e} :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _e : Edge m, (δ / (2 * (numEdges m : ℝ))) := by
          apply Finset.sum_le_sum
          intro e he
          exact hcoord e
        _ = (numEdges m : ℝ) * (δ / (2 * (numEdges m : ℝ))) := by
          simp [numEdges, nsmul_eq_mul]
        _ = δ / 2 := by
          field_simp [hnR.ne']
    have hPerr : ∀ s : ↥C,
        (conditionalMeasure m μ (s : Finset (Edge m))).real
            {y | outlierTest m δ y = 0} ≤ δ / 2 := by
      intro s
      let sF : Finset (Edge m) := (s : Finset (Edge m))
      have hsK : sF.card = K := hC sF s.2
      let aE : ENNReal := (gaussianReal μ (1 : NNReal)) {x : ℝ | x ≤ t}
      let aR : ℝ := aE.toReal
      have hsfloor : sF ⊆ (Finset.univ : Finset (Edge m)) := by simp
      have hcylENN :
          (conditionalMeasure m μ sF) {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} =
            aE ^ K := by
        have hcylSet : {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} =
            Set.univ.pi (fun e : Edge m =>
              if e ∈ sF then {x : ℝ | x ≤ t} else Set.univ) := by
          ext y
          simp
        rw [hcylSet, conditionalMeasure, Measure.pi_pi]
        have hfactor : ∀ e : Edge m,
            (if e ∈ sF then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal))
                (if e ∈ sF then {x : ℝ | x ≤ t} else Set.univ) =
              (if e ∈ sF then aE else 1) := by
          intro e
          by_cases he : e ∈ sF <;> simp [he, aE]
        simp_rw [hfactor]
        have hprodsub := Finset.prod_subset (s₁ := sF)
          (s₂ := (Finset.univ : Finset (Edge m)))
          (f := fun e => if e ∈ sF then aE else 1) hsfloor
          (by
            intro x hx hxnot
            simp [hxnot])
        rw [← hprodsub]
        have hprod_s :
            (∏ x ∈ sF, (if x ∈ sF then aE else 1)) = ∏ _x ∈ sF, aE := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [hx]
        rw [hprod_s, Finset.prod_const, hsK]
      have hcylReal :
          (conditionalMeasure m μ sF).real {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} =
            aR ^ K := by
        rw [Measure.real_def, hcylENN]
        dsimp [aR]
        rw [ENNReal.toReal_pow]
      have haE_le_one : aE ≤ 1 := by
        calc
          aE = (gaussianReal μ (1 : NNReal)) {x : ℝ | x ≤ t} := rfl
          _ ≤ (gaussianReal μ (1 : NNReal)) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have ha0 : 0 ≤ aR := ENNReal.toReal_nonneg
      have ha1 : aR ≤ 1 := by
        dsimp [aR]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top haE_le_one
      have hpow_le : aR ^ K ≤ aR := by
        have hpow1 : aR ^ (K - 1) ≤ 1 := pow_le_one₀ ha0 ha1
        have hKeq : K = (K - 1) + 1 := by omega
        rw [hKeq, pow_succ]
        simpa using mul_le_mul_of_nonneg_right hpow1 ha0
      have htail := (gaussian_tail_two_sided_bb49a8e2
        μ (1 : NNReal) (by norm_num) t).2 ht_le_mu
      have htailReal :
          aR ≤ Real.exp (-(((μ - t) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) := by
        dsimp [aR, aE]
        calc
          ((gaussianReal μ (1 : NNReal)) {x : ℝ | x ≤ t}).toReal ≤
              (ENNReal.ofReal
                (Real.exp (-(((μ - t) ^ 2) / (2 * ((1 : NNReal) : ℝ)))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
          _ = Real.exp (-(((μ - t) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) :=
            ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hb_sq : b ^ 2 = 2 * Real.log (2 / δ) := by
        dsimp [b]
        exact Real.sq_sqrt (mul_nonneg (by norm_num) hlogδ.le)
      have hdiff_nonneg : 0 ≤ μ - t := le_trans hb_nonneg hb_le_mu_sub
      have hsqdiff : b ^ 2 ≤ (μ - t) ^ 2 :=
        pow_le_pow_left₀ hb_nonneg hb_le_mu_sub 2
      have hExpCoord :
          Real.exp (-(((μ - t) ^ 2) / (2 * ((1 : NNReal) : ℝ)))) ≤ δ / 2 := by
        have harg : ((μ - t) ^ 2) / (2 * ((1 : NNReal) : ℝ)) = (μ - t) ^ 2 / 2 := by
          norm_num
        have hdiff_exp : Real.log (2 / δ) ≤ (μ - t) ^ 2 / 2 := by
          nlinarith [hsqdiff, hb_sq]
        rw [harg]
        calc
          Real.exp (-((μ - t) ^ 2 / 2)) ≤ Real.exp (-(Real.log (2 / δ))) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = δ / 2 := hexp_logδ
      have haBound : aR ≤ δ / 2 := le_trans htailReal hExpCoord
      have hset0 : {y : Edge m → ℝ | outlierTest m δ y = 0} =
          {y : Edge m → ℝ | T_out m y ≤ t} := by
        ext y
        simp [outlierTest, t]
      rw [hset0]
      have hsubsetCyl : {y : Edge m → ℝ | T_out m y ≤ t} ⊆
          {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} := by
        intro y hy e he
        have hle : y e ≤ T_out m y := Finite.le_ciSup (fun j : Edge m => y j) e
        exact le_trans hle hy
      have hmono : (conditionalMeasure m μ sF).real {y : Edge m → ℝ | T_out m y ≤ t} ≤
          (conditionalMeasure m μ sF).real {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} :=
        measureReal_mono hsubsetCyl
      calc
        (conditionalMeasure m μ sF).real {y : Edge m → ℝ | T_out m y ≤ t} ≤
            (conditionalMeasure m μ sF).real {y : Edge m → ℝ | ∀ e ∈ sF, y e ≤ t} := hmono
        _ = aR ^ K := hcylReal
        _ ≤ aR := hpow_le
        _ ≤ δ / 2 := haBound
    exact hrisk_le (outlierTest m δ) hQerr hPerr
  · intro hμavg
    let t : ℝ := μ * (K : ℝ) / 2
    have hKposR : 0 < (K : ℝ) := by
      exact_mod_cast (show 0 < K by omega)
    have htpos : 0 < t := by
      have hmul : 0 < μ * (K : ℝ) := mul_pos hμ hKposR
      dsimp [t]
      linarith
    have hTmeas : Measurable (T_avg m) := by
      unfold T_avg
      fun_prop
    have hQmap : Measure.map (T_avg m) (nullMeasure m) =
        gaussianReal 0 (E.card : NNReal) := by
      have h0 := finite_sum_conditional_gaussian_law_10bfd904 m μ
        (∅ : Finset (Edge m)) E hE_nonempty
      have hnull : conditionalMeasure m μ (∅ : Finset (Edge m)) = nullMeasure m := by
        simp [conditionalMeasure, nullMeasure]
      rw [hnull] at h0
      simpa [T_avg, E] using h0
    have hPmap : ∀ s : ↥C,
        Measure.map (T_avg m) (conditionalMeasure m μ (s : Finset (Edge m))) =
          gaussianReal (μ * (K : ℝ)) (E.card : NNReal) := by
      intro s
      have h0 := finite_sum_conditional_gaussian_law_10bfd904 m μ
        (s : Finset (Edge m)) E hE_nonempty
      have hsK : (s : Finset (Edge m)).card = K :=
        hC (s : Finset (Edge m)) s.2
      simpa [T_avg, E, hsK] using h0
    have hv : (0 : NNReal) < (E.card : NNReal) := by
      exact_mod_cast (Finset.card_pos.mpr hE_nonempty)
    have hnR : 0 < (numEdges m : ℝ) := by exact_mod_cast hnpos
    have hEcardR : (E.card : ℝ) = (numEdges m : ℝ) := by exact_mod_cast hEcard
    let A : ℝ := (8 * (numEdges m : ℝ) / (K : ℝ) ^ 2) * Real.log (2 / δ)
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) hlogδ.le
    have hμavgA : Real.sqrt A ≤ μ := by simpa [A] using hμavg
    have hsig_sq : A ≤ μ ^ 2 := by
      have hsq := Real.sq_sqrt hA_nonneg
      nlinarith [hμavgA, sq_nonneg (Real.sqrt A - μ), hsq, Real.sqrt_nonneg A, hμ.le]
    have hK2pos : 0 < (K : ℝ) ^ 2 := sq_pos_of_pos hKposR
    have hfactor : 0 < (K : ℝ) ^ 2 / (8 * (numEdges m : ℝ)) :=
      div_pos hK2pos (mul_pos (by norm_num) hnR)
    have hexp_ge :
        Real.log (2 / δ) ≤ μ ^ 2 * (K : ℝ) ^ 2 / (8 * (numEdges m : ℝ)) := by
      have hmult := mul_le_mul_of_nonneg_right hsig_sq hfactor.le
      calc
        Real.log (2 / δ) = A * ((K : ℝ) ^ 2 / (8 * (numEdges m : ℝ))) := by
          dsimp [A]
          field_simp [hK2pos.ne', hnR.ne']
        _ ≤ μ ^ 2 * ((K : ℝ) ^ 2 / (8 * (numEdges m : ℝ))) := hmult
        _ = μ ^ 2 * (K : ℝ) ^ 2 / (8 * (numEdges m : ℝ)) := by ring
    have htexp :
        ((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)) =
          μ ^ 2 * (K : ℝ) ^ 2 / (8 * (numEdges m : ℝ)) := by
      simp only [sub_zero, NNReal.coe_natCast]
      rw [hEcardR]
      dsimp [t]
      field_simp [hnR.ne']
      ring
    have hExp :
        Real.exp (-(((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)))) ≤ δ / 2 := by
      rw [htexp]
      calc
        Real.exp (-(μ ^ 2 * (K : ℝ) ^ 2 / (8 * (numEdges m : ℝ)))) ≤
            Real.exp (-(Real.log (2 / δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := hexp_logδ
    have hQerr : (nullMeasure m).real {y | averageTest m K μ y = 1} ≤ δ / 2 := by
      have hset : {y : Edge m → ℝ | averageTest m K μ y = 1} =
          {y : Edge m → ℝ | t < T_avg m y} := by
        ext y
        simp [averageTest, t_avg, t]
      rw [hset]
      have hsub : {y : Edge m → ℝ | t < T_avg m y} ⊆
          {y : Edge m → ℝ | t ≤ T_avg m y} := by
        intro y hy
        change t < T_avg m y at hy
        exact le_of_lt hy
      have h1 : (nullMeasure m).real {y | t < T_avg m y} ≤
          (nullMeasure m).real {y | t ≤ T_avg m y} := measureReal_mono hsub
      have hmapQ : (nullMeasure m).real {y | t ≤ T_avg m y} =
          (gaussianReal 0 (E.card : NNReal)).real {x : ℝ | t ≤ x} := by
        have h := congrArg (fun ν : Measure ℝ => ν.real {x : ℝ | t ≤ x}) hQmap
        dsimp only at h
        simp only [Measure.real_def] at h
        rw [Measure.map_apply (f := T_avg m) (μ := nullMeasure m)
          (s := {x : ℝ | t ≤ x}) hTmeas measurableSet_Ici] at h
        simp only [Measure.real_def]
        exact h
      have htail := (gaussian_tail_two_sided_bb49a8e2 0 (E.card : NNReal) hv t).1 htpos.le
      have htailReal :
          (gaussianReal 0 (E.card : NNReal)).real {x : ℝ | t ≤ x} ≤
            Real.exp (-(((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)))) := by
        rw [Measure.real_def]
        calc
          ((gaussianReal 0 (E.card : NNReal)) {x : ℝ | t ≤ x}).toReal ≤
              (ENNReal.ofReal
                (Real.exp (-(((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
          _ = Real.exp (-(((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)))) :=
            ENNReal.toReal_ofReal (Real.exp_pos _).le
      calc
        (nullMeasure m).real {y | t < T_avg m y} ≤
            (nullMeasure m).real {y | t ≤ T_avg m y} := h1
        _ = (gaussianReal 0 (E.card : NNReal)).real {x : ℝ | t ≤ x} := hmapQ
        _ ≤ Real.exp (-(((t - 0) ^ 2) / (2 * ((E.card : NNReal) : ℝ)))) := htailReal
        _ ≤ δ / 2 := hExp
    have hPerr : ∀ s : ↥C,
        (conditionalMeasure m μ (s : Finset (Edge m))).real
            {y | averageTest m K μ y = 0} ≤ δ / 2 := by
      intro s
      have hset : {y : Edge m → ℝ | averageTest m K μ y = 0} =
          {y : Edge m → ℝ | T_avg m y ≤ t} := by
        ext y
        simp [averageTest, t_avg, t]
      rw [hset]
      have hmapP :
          (conditionalMeasure m μ (s : Finset (Edge m))).real {y | T_avg m y ≤ t} =
            (gaussianReal (μ * (K : ℝ)) (E.card : NNReal)).real {x : ℝ | x ≤ t} := by
        have h := congrArg (fun ν : Measure ℝ => ν.real {x : ℝ | x ≤ t}) (hPmap s)
        dsimp only at h
        simp only [Measure.real_def] at h
        rw [Measure.map_apply (f := T_avg m) (μ := conditionalMeasure m μ (s : Finset (Edge m)))
          (s := {x : ℝ | x ≤ t}) hTmeas measurableSet_Iic] at h
        simp only [Measure.real_def]
        exact h
      have ht_le_mean : t ≤ μ * (K : ℝ) := by
        have hmul : 0 < μ * (K : ℝ) := mul_pos hμ hKposR
        dsimp [t]
        linarith
      have htail := (gaussian_tail_two_sided_bb49a8e2
        (μ * (K : ℝ)) (E.card : NNReal) hv t).2 ht_le_mean
      have htailReal :
          (gaussianReal (μ * (K : ℝ)) (E.card : NNReal)).real {x : ℝ | x ≤ t} ≤
            Real.exp (-(((μ * (K : ℝ) - t) ^ 2) /
              (2 * ((E.card : NNReal) : ℝ)))) := by
        rw [Measure.real_def]
        calc
          ((gaussianReal (μ * (K : ℝ)) (E.card : NNReal)) {x : ℝ | x ≤ t}).toReal ≤
              (ENNReal.ofReal
                (Real.exp (-(((μ * (K : ℝ) - t) ^ 2) /
                  (2 * ((E.card : NNReal) : ℝ)))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
          _ = Real.exp (-(((μ * (K : ℝ) - t) ^ 2) /
              (2 * ((E.card : NNReal) : ℝ)))) :=
            ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hExpLower :
          Real.exp (-(((μ * (K : ℝ) - t) ^ 2) /
            (2 * ((E.card : NNReal) : ℝ)))) ≤ δ / 2 := by
        have hdiff : μ * (K : ℝ) - t = t := by
          dsimp [t]
          ring
        rw [hdiff]
        simpa using hExp
      calc
        (conditionalMeasure m μ (s : Finset (Edge m))).real {y | T_avg m y ≤ t} =
            (gaussianReal (μ * (K : ℝ)) (E.card : NNReal)).real {x : ℝ | x ≤ t} := hmapP
        _ ≤ Real.exp (-(((μ * (K : ℝ) - t) ^ 2) /
              (2 * ((E.card : NNReal) : ℝ)))) := htailReal
        _ ≤ δ / 2 := hExpLower
    exact hrisk_le (averageTest m K μ) hQerr hPerr
  · intro hμscan
    let KR : ℝ := (K : ℝ)
    have hKposR : 0 < KR := by
      dsimp [KR]
      exact_mod_cast (show 0 < K by omega)
    have hCcRpos : 0 < (C.card : ℝ) := by exact_mod_cast hCcardpos
    have hCcR1 : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (show 1 ≤ C.card by omega)
    have hlogC_nonneg : 0 ≤ Real.log (C.card : ℝ) := Real.log_nonneg hCcR1
    let a0 : ℝ := Real.sqrt ((2 / KR) * Real.log (C.card : ℝ))
    let b0 : ℝ := Real.sqrt ((2 / KR) * Real.log (2 / δ))
    have ha0_nonneg : 0 ≤ a0 := Real.sqrt_nonneg _
    have hb0_nonneg : 0 ≤ b0 := Real.sqrt_nonneg _
    have hμscan0 : a0 + 2 * b0 ≤ μ := by simpa [a0, b0, KR] using hμscan
    let a : ℝ := KR * a0
    let b : ℝ := KR * b0
    have ha_nonneg : 0 ≤ a := mul_nonneg hKposR.le ha0_nonneg
    have hb_nonneg : 0 ≤ b := mul_nonneg hKposR.le hb0_nonneg
    have ha0_arg_nonneg : 0 ≤ (2 / KR) * Real.log (C.card : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) hKposR.le) hlogC_nonneg
    have hb0_arg_nonneg : 0 ≤ (2 / KR) * Real.log (2 / δ) :=
      mul_nonneg (div_nonneg (by norm_num) hKposR.le) hlogδ.le
    have ha_sq : a ^ 2 = 2 * KR * Real.log (C.card : ℝ) := by
      dsimp [a, a0]
      rw [mul_pow, Real.sq_sqrt ha0_arg_nonneg]
      field_simp [hKposR.ne']
    have hb_sq : b ^ 2 = 2 * KR * Real.log (2 / δ) := by
      dsimp [b, b0]
      rw [mul_pow, Real.sq_sqrt hb0_arg_nonneg]
      field_simp [hKposR.ne']
    have hsqrtC : Real.sqrt (2 * KR * Real.log (C.card : ℝ)) = a := by
      rw [← ha_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg ha_nonneg]
    let t : ℝ := t_scan m K C μ
    have ht_def : t = (μ * KR + a) / 2 := by
      dsimp [t, t_scan, KR]
      rw [hsqrtC]
    have hμK : a + 2 * b ≤ μ * KR := by
      have hmult := mul_le_mul_of_nonneg_left hμscan0 hKposR.le
      have hleft : KR * (a0 + 2 * b0) = a + 2 * b := by
        dsimp [a, b]
        ring
      have hright : KR * μ = μ * KR := by ring
      linarith
    have ht_ge_ab : a + b ≤ t := by rw [ht_def]; linarith
    have ht_le_muK : t ≤ μ * KR := by rw [ht_def]; linarith
    have ht_nonneg : 0 ≤ t := le_trans (add_nonneg ha_nonneg hb_nonneg) ht_ge_ab
    have hmuK_sub_b : b ≤ μ * KR - t := by rw [ht_def]; linarith
    have hvK : (0 : NNReal) < (K : NNReal) := by
      exact_mod_cast (show 0 < K by omega)
    have ht_sq_ge :
        2 * KR * Real.log (2 * (C.card : ℝ) / δ) ≤ t ^ 2 := by
      have h1 : (a + b) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (add_nonneg ha_nonneg hb_nonneg) ht_ge_ab 2
      have h2 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
        nlinarith [mul_nonneg ha_nonneg hb_nonneg]
      have h3 : a ^ 2 + b ^ 2 =
          2 * KR * (Real.log (C.card : ℝ) + Real.log (2 / δ)) := by
        rw [ha_sq, hb_sq]
        ring
      have h2δpos : 0 < 2 / δ := div_pos (by norm_num) hδ0
      have hlogmul : Real.log (C.card : ℝ) + Real.log (2 / δ) =
          Real.log (2 * (C.card : ℝ) / δ) := by
        rw [← Real.log_mul hCcRpos.ne' h2δpos.ne']
        congr 1
        field_simp [hδ0.ne']
      rw [h3, hlogmul] at h2
      linarith
    have hExpTypeOne :
        Real.exp (-(t ^ 2 / (2 * KR))) ≤ δ / (2 * (C.card : ℝ)) := by
      have hlog_le : Real.log (2 * (C.card : ℝ) / δ) ≤ t ^ 2 / (2 * KR) := by
        have hden : 0 < 2 * KR := mul_pos (by norm_num) hKposR
        rw [le_div_iff₀ hden]
        nlinarith [ht_sq_ge]
      have hinvpos : 0 < 2 * (C.card : ℝ) / δ :=
        div_pos (mul_pos (by norm_num) hCcRpos) hδ0
      have hinv : Real.exp (-(Real.log (2 * (C.card : ℝ) / δ))) =
          δ / (2 * (C.card : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hinvpos]
        field_simp [hδ0.ne', hCcRpos.ne']
      calc
        Real.exp (-(t ^ 2 / (2 * KR))) ≤
            Real.exp (-(Real.log (2 * (C.card : ℝ) / δ))) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = δ / (2 * (C.card : ℝ)) := hinv
    have hTssup : ∀ y : Edge m → ℝ,
        t < T_scan m C y ↔
          ∃ r : ↥C, t < ∑ e ∈ (r : Finset (Edge m)), y e := by
      intro y
      constructor
      · intro hlt
        by_contra hnone
        push_neg at hnone
        have hle : T_scan m C y ≤ t := ciSup_le (fun r : ↥C => hnone r)
        linarith
      · rintro ⟨r, hr⟩
        have hle : (∑ e ∈ (r : Finset (Edge m)), y e) ≤ T_scan m C y :=
          Finite.le_ciSup (fun q : ↥C => ∑ e ∈ (q : Finset (Edge m)), y e) r
        linarith
    have hQerr : (nullMeasure m).real {y | scanTest m K C μ y = 1} ≤ δ / 2 := by
      have hset : {y : Edge m → ℝ | scanTest m K C μ y = 1} =
          {y : Edge m → ℝ | t < T_scan m C y} := by
        ext y
        simp [scanTest, t]
      rw [hset]
      have hEq : {y : Edge m → ℝ | t < T_scan m C y} =
          ⋃ r : ↥C,
            {y : Edge m → ℝ | t < ∑ e ∈ (r : Finset (Edge m)), y e} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        exact hTssup y
      rw [hEq]
      have hcoord (r : ↥C) :
          (nullMeasure m).real
              {y : Edge m → ℝ | t < ∑ e ∈ (r : Finset (Edge m)), y e} ≤
            δ / (2 * (C.card : ℝ)) := by
        let rF : Finset (Edge m) := (r : Finset (Edge m))
        have hrK : rF.card = K := hC rF r.2
        have hrpos : 0 < rF.card := by rw [hrK]; omega
        have hr_nonempty : rF.Nonempty := Finset.card_pos.mp hrpos
        have hsumMeas : Measurable (fun y : Edge m → ℝ => ∑ e ∈ rF, y e) := by
          fun_prop
        have hmap : Measure.map (fun y : Edge m → ℝ => ∑ e ∈ rF, y e)
            (nullMeasure m) = gaussianReal 0 (K : NNReal) := by
          have h0 := finite_sum_conditional_gaussian_law_10bfd904 m μ
            (∅ : Finset (Edge m)) rF hr_nonempty
          have hnull : conditionalMeasure m μ (∅ : Finset (Edge m)) = nullMeasure m := by
            simp [conditionalMeasure, nullMeasure]
          rw [hnull] at h0
          simpa [hrK] using h0
        have hsub : {y : Edge m → ℝ | t < ∑ e ∈ rF, y e} ⊆
            {y : Edge m → ℝ | t ≤ ∑ e ∈ rF, y e} := by
          intro y hy
          change t < ∑ e ∈ rF, y e at hy
          exact le_of_lt hy
        have h1 : (nullMeasure m).real {y : Edge m → ℝ | t < ∑ e ∈ rF, y e} ≤
            (nullMeasure m).real {y : Edge m → ℝ | t ≤ ∑ e ∈ rF, y e} :=
          measureReal_mono hsub
        have hmapReal :
            (nullMeasure m).real {y : Edge m → ℝ | t ≤ ∑ e ∈ rF, y e} =
              (gaussianReal 0 (K : NNReal)).real {x : ℝ | t ≤ x} := by
          have hm := congrArg (fun ν : Measure ℝ => ν.real {x : ℝ | t ≤ x}) hmap
          dsimp only at hm
          simp only [Measure.real_def] at hm
          rw [Measure.map_apply
            (f := fun y : Edge m → ℝ => ∑ e ∈ rF, y e)
            (μ := nullMeasure m) (s := {x : ℝ | t ≤ x}) hsumMeas measurableSet_Ici] at hm
          simp only [Measure.real_def]
          exact hm
        have htail := (gaussian_tail_two_sided_bb49a8e2
          0 (K : NNReal) hvK t).1 ht_nonneg
        have htailReal :
            (gaussianReal 0 (K : NNReal)).real {x : ℝ | t ≤ x} ≤
              Real.exp (-(((t - 0) ^ 2) / (2 * ((K : NNReal) : ℝ)))) := by
          rw [Measure.real_def]
          calc
            ((gaussianReal 0 (K : NNReal)) {x : ℝ | t ≤ x}).toReal ≤
                (ENNReal.ofReal
                  (Real.exp (-(((t - 0) ^ 2) / (2 * ((K : NNReal) : ℝ)))))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
            _ = Real.exp (-(((t - 0) ^ 2) / (2 * ((K : NNReal) : ℝ)))) :=
              ENNReal.toReal_ofReal (Real.exp_pos _).le
        have hExpReal :
            Real.exp (-(((t - 0) ^ 2) / (2 * ((K : NNReal) : ℝ)))) =
              Real.exp (-(t ^ 2 / (2 * KR))) := by
          congr 1
          simp only [sub_zero]
          dsimp [KR]
          norm_num
        calc
          (nullMeasure m).real {y : Edge m → ℝ | t < ∑ e ∈ rF, y e} ≤
              (nullMeasure m).real {y : Edge m → ℝ | t ≤ ∑ e ∈ rF, y e} := h1
          _ = (gaussianReal 0 (K : NNReal)).real {x : ℝ | t ≤ x} := hmapReal
          _ ≤ Real.exp (-(((t - 0) ^ 2) / (2 * ((K : NNReal) : ℝ)))) := htailReal
          _ = Real.exp (-(t ^ 2 / (2 * KR))) := hExpReal
          _ ≤ δ / (2 * (C.card : ℝ)) := hExpTypeOne
      calc
        (nullMeasure m).real
            (⋃ r : ↥C, {y : Edge m → ℝ | t < ∑ e ∈ (r : Finset (Edge m)), y e}) ≤
            ∑ r : ↥C,
              (nullMeasure m).real
                {y : Edge m → ℝ | t < ∑ e ∈ (r : Finset (Edge m)), y e} :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _r : ↥C, (δ / (2 * (C.card : ℝ))) := by
          apply Finset.sum_le_sum
          intro r hr
          exact hcoord r
        _ = (C.card : ℝ) * (δ / (2 * (C.card : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          exact_mod_cast (Fintype.card_coe C)
        _ = δ / 2 := by
          field_simp [hCcRpos.ne']
    have hPerr : ∀ s : ↥C,
        (conditionalMeasure m μ (s : Finset (Edge m))).real
            {y | scanTest m K C μ y = 0} ≤ δ / 2 := by
      intro s
      let sF : Finset (Edge m) := (s : Finset (Edge m))
      have hsK : sF.card = K := hC sF s.2
      have hspos : 0 < sF.card := by rw [hsK]; omega
      have hs_nonempty : sF.Nonempty := Finset.card_pos.mp hspos
      have hsumMeas : Measurable (fun y : Edge m → ℝ => ∑ e ∈ sF, y e) := by
        fun_prop
      have hmap : Measure.map (fun y : Edge m → ℝ => ∑ e ∈ sF, y e)
          (conditionalMeasure m μ sF) = gaussianReal (μ * KR) (K : NNReal) := by
        have h0 := finite_sum_conditional_gaussian_law_10bfd904 m μ sF sF hs_nonempty
        have hinter : (sF ∩ sF).card = K := by simpa using hsK
        have hmean : μ * ((sF ∩ sF).card : ℝ) = μ * KR := by
          dsimp [KR]
          rw [hinter]
        have hvar : (sF.card : NNReal) = (K : NNReal) := by exact_mod_cast hsK
        rw [hmean, hvar] at h0
        exact h0
      have hset0 : {y : Edge m → ℝ | scanTest m K C μ y = 0} =
          {y : Edge m → ℝ | T_scan m C y ≤ t} := by
        ext y
        simp [scanTest, t]
      rw [hset0]
      have hsubset : {y : Edge m → ℝ | T_scan m C y ≤ t} ⊆
          {y : Edge m → ℝ | ∑ e ∈ sF, y e ≤ t} := by
        intro y hy
        have hle : (∑ e ∈ sF, y e) ≤ T_scan m C y :=
          Finite.le_ciSup (fun q : ↥C => ∑ e ∈ (q : Finset (Edge m)), y e) s
        exact le_trans hle hy
      have hmono :
          (conditionalMeasure m μ sF).real {y : Edge m → ℝ | T_scan m C y ≤ t} ≤
            (conditionalMeasure m μ sF).real
              {y : Edge m → ℝ | ∑ e ∈ sF, y e ≤ t} :=
        measureReal_mono hsubset
      have hmapReal :
          (conditionalMeasure m μ sF).real {y : Edge m → ℝ | ∑ e ∈ sF, y e ≤ t} =
            (gaussianReal (μ * KR) (K : NNReal)).real {x : ℝ | x ≤ t} := by
        have hm := congrArg (fun ν : Measure ℝ => ν.real {x : ℝ | x ≤ t}) hmap
        dsimp only at hm
        simp only [Measure.real_def] at hm
        rw [Measure.map_apply
          (f := fun y : Edge m → ℝ => ∑ e ∈ sF, y e)
          (μ := conditionalMeasure m μ sF) (s := {x : ℝ | x ≤ t})
          hsumMeas measurableSet_Iic] at hm
        simp only [Measure.real_def]
        exact hm
      have htail := (gaussian_tail_two_sided_bb49a8e2
        (μ * KR) (K : NNReal) hvK t).2 ht_le_muK
      have htailReal :
          (gaussianReal (μ * KR) (K : NNReal)).real {x : ℝ | x ≤ t} ≤
            Real.exp (-(((μ * KR - t) ^ 2) / (2 * ((K : NNReal) : ℝ)))) := by
        rw [Measure.real_def]
        calc
          ((gaussianReal (μ * KR) (K : NNReal)) {x : ℝ | x ≤ t}).toReal ≤
              (ENNReal.ofReal
                (Real.exp (-(((μ * KR - t) ^ 2) /
                  (2 * ((K : NNReal) : ℝ)))))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
          _ = Real.exp (-(((μ * KR - t) ^ 2) /
              (2 * ((K : NNReal) : ℝ)))) :=
            ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hExpReal :
          Real.exp (-(((μ * KR - t) ^ 2) / (2 * ((K : NNReal) : ℝ)))) ≤ δ / 2 := by
        have hdiff_nonneg : 0 ≤ μ * KR - t := le_trans hb_nonneg hmuK_sub_b
        have hsqdiff : b ^ 2 ≤ (μ * KR - t) ^ 2 :=
          pow_le_pow_left₀ hb_nonneg hmuK_sub_b 2
        have hexp_ge : Real.log (2 / δ) ≤ (μ * KR - t) ^ 2 / (2 * KR) := by
          calc
            Real.log (2 / δ) = b ^ 2 / (2 * KR) := by
              rw [hb_sq]
              field_simp [hKposR.ne']
            _ ≤ (μ * KR - t) ^ 2 / (2 * KR) :=
              div_le_div_of_nonneg_right hsqdiff (mul_nonneg (by norm_num) hKposR.le)
        have hKcast : ((K : NNReal) : ℝ) = KR := by simp [KR]
        have harg :
            ((μ * KR - t) ^ 2) / (2 * ((K : NNReal) : ℝ)) =
              (μ * KR - t) ^ 2 / (2 * KR) := by rw [hKcast]
        rw [harg]
        calc
          Real.exp (-((μ * KR - t) ^ 2 / (2 * KR))) ≤
              Real.exp (-(Real.log (2 / δ))) := Real.exp_le_exp.mpr (by linarith)
          _ = δ / 2 := hexp_logδ
      calc
        (conditionalMeasure m μ sF).real {y : Edge m → ℝ | T_scan m C y ≤ t} ≤
            (conditionalMeasure m μ sF).real
              {y : Edge m → ℝ | ∑ e ∈ sF, y e ≤ t} := hmono
        _ = (gaussianReal (μ * KR) (K : NNReal)).real {x : ℝ | x ≤ t} := hmapReal
        _ ≤ Real.exp (-(((μ * KR - t) ^ 2) / (2 * ((K : NNReal) : ℝ)))) := htailReal
        _ ≤ δ / 2 := hExpReal
    exact hrisk_le (scanTest m K C μ) hQerr hPerr
  /- @proof-region region.root.ba95a32b77d9 end -/

end Statlib.Imported

