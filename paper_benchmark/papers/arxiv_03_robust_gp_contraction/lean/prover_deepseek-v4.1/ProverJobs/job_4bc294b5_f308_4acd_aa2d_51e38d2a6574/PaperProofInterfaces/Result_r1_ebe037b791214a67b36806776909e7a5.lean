import Lean
import ProverJobs.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Vocabulary
import ProverJobs.job_paper_40346c31fe1d4f39ad2e6f20307469ed.ProvedNodes
import ProverJobs.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Base

namespace PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

theorem paper_40346c31fe1d4f39ad2e6f20307469ed
    {d : ℕ} (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (lam : ℝ) (hlam_pos : 0 < lam)
    (n m : ℕ) (hn : 1 ≤ n)
    (eps : ℕ → ℝ)
    (hprior :
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) ≤
        prior (supCloseSet F f0 (eps n))) :
    1 - Real.exp (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) ≤
      (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n).real
        {data : SampleSpace d n |
          ENNReal.ofReal
              (Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
                (1 + lam * (1 + lam) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2))
            ≤ posteriorMinimum F prior f0 sigma lam data m (supCloseSet F f0 (eps n))}
:= by
  /- @proof-region region.root.05d97f363835 begin -/
  classical
  let S : Set ↥F := supCloseSet F f0 (eps n)
  let Q : Measure (SampleSpace d n) :=
    cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
  let A : Set (SampleSpace d n) := {data : SampleSpace d n |
    ENNReal.ofReal
        (Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
          (1 + lam * (1 + lam) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2)) ≤
      posteriorMinimum F prior f0 sigma lam data m S}
  let c : ℝ := lam * (1 + lam) / (2 * sigma ^ 2)
  let gamma : ℝ :=
    2 * (m : ℝ) * Real.log (n : ℝ) +
      (1 + lam * (1 + lam) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2
  have hgamma : gamma = 2 * (m : ℝ) * Real.log (n : ℝ) + (1 + 2 * c) * (n : ℝ) * (eps n) ^ 2 := by
    have hs2 : sigma ^ 2 ≠ 0 := by positivity
    simp only [gamma, c]
    field_simp [hs2]
  have hc_pos : 0 < c := by
    unfold c
    have h1 : 0 < 1 + lam := by linarith
    positivity
  have hSmeas : MeasurableSet S := by
    let r : ℝ := max (eps n) 0
    have hr : 0 ≤ r := le_max_right _ _
    have heps_ofReal : ENNReal.ofReal (eps n) = ENNReal.ofReal r := by
      by_cases h : 0 ≤ eps n
      · simp [r, max_eq_right h]
      · have hle : eps n ≤ 0 := le_of_not_ge h
        rw [show r = 0 by simp [r, max_eq_right hle], ENNReal.ofReal_zero]
        exact (ENNReal.ofReal_eq_zero).mpr hle
    have hsup_iff : ∀ f : ↥F,
        supNorm (fun x => (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) ≤
            ENNReal.ofReal (eps n) ↔
          ∀ x, |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ r := by
      intro f
      unfold supNorm
      rw [heps_ofReal]
      constructor
      · intro h x
        exact (ENNReal.ofReal_le_ofReal_iff hr).mp
          (le_trans (le_iSup (fun x : Fin d → ℝ =>
            ENNReal.ofReal |(f : (Fin d → ℝ) → ℝ) x -
              (f0 : (Fin d → ℝ) → ℝ) x|) x) h)
      · intro h
        exact iSup_le fun x =>
          (ENNReal.ofReal_le_ofReal_iff hr).mpr (h x)
    have hrat_ext : ∀ f : ↥F,
        (∀ q : Fin d → ℚ,
          |(f : (Fin d → ℝ) → ℝ) (fun i => (q i : ℝ)) -
            (f0 : (Fin d → ℝ) → ℝ) (fun i => (q i : ℝ))| ≤ r) →
        ∀ x, |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ r := by
      intro f hfrat x
      let g : (Fin d → ℝ) → ℝ := fun z =>
        (f : (Fin d → ℝ) → ℝ) z - (f0 : (Fin d → ℝ) → ℝ) z
      have hgcont : Continuous g := (hF f f.2).1.sub (hF f0 f0.2).1
      have hclosed : IsClosed {z : Fin d → ℝ | |g z| ≤ r} :=
        isClosed_le hgcont.abs continuous_const
      let D : Set (Fin d → ℝ) :=
        Set.univ.pi (fun _ : Fin d => Set.range (Rat.cast : ℚ → ℝ))
      have hDdense : Dense D := by
        dsimp [D]
        exact dense_pi Set.univ (fun _ _ => Rat.denseRange_cast)
      have hsub : D ⊆ {z : Fin d → ℝ | |g z| ≤ r} := by
        intro z hz
        have hzi : ∀ i, ∃ q : ℚ, (q : ℝ) = z i :=
          fun i => hz i (Set.mem_univ i)
        choose qs hqs using hzi
        have hz_eq : z = (fun i => (qs i : ℝ)) := funext fun i => (hqs i).symm
        rw [hz_eq]
        exact hfrat qs
      have hclosure : closure D ⊆ closure {z : Fin d → ℝ | |g z| ≤ r} := closure_mono hsub
      have hxcl : x ∈ closure {z : Fin d → ℝ | |g z| ≤ r} := by
        have hxD : x ∈ closure D := by
          rw [hDdense.closure_eq]
          exact Set.mem_univ x
        exact hclosure hxD
      simpa [hclosed.closure_eq] using hxcl
    have hS_eq : S = ⋂ q : Fin d → ℚ,
        {f : ↥F |
          |(f : (Fin d → ℝ) → ℝ) (fun i => (q i : ℝ)) -
            (f0 : (Fin d → ℝ) → ℝ) (fun i => (q i : ℝ))| ≤ r} := by
      ext f
      simp only [S, supCloseSet, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro hf q
        exact (hsup_iff f).mp hf (fun i => (q i : ℝ))
      · intro h
        exact (hsup_iff f).mpr (hrat_ext f h)
    rw [hS_eq]
    exact MeasurableSet.iInter fun q => by
      have hmeas_eval : Measurable (fun f : ↥F =>
          (f : (Fin d → ℝ) → ℝ) (fun i => (q i : ℝ))) :=
        (measurable_pi_apply (fun i => (q i : ℝ))).comp measurable_subtype_coe
      exact measurableSet_le (hmeas_eval.sub measurable_const).abs measurable_const
  haveI hObs : IsProbabilityMeasure
      (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
    unfold observationLaw
    constructor
    have hf0meas : Measurable (f0 : (Fin d → ℝ) → ℝ) :=
      (hF f0 f0.2).1.measurable
    have hmap : Measurable (fun p : (Fin d → ℝ) × ℝ =>
        (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2)) := by
      measurability
    rw [Measure.map_apply hmap MeasurableSet.univ]
    simp
  haveI hQ_prob : IsProbabilityMeasure Q := by
    dsimp [Q, cleanSampleLaw]
    infer_instance
  have hf0_bound : ∀ x, |(f0 : (Fin d → ℝ) → ℝ) x| ≤ F0 := by
    intro x
    have hx : ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) x| ≤ ENNReal.ofReal F0 := by
      unfold supNorm at hF0
      exact le_trans (le_iSup (fun z : Fin d → ℝ =>
        ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) z|) x) hF0
    exact (ENNReal.ofReal_le_ofReal_iff hF0_pos.le).mp hx
  by_cases heps : eps n = 0
  · have hSsing : S = {f0} := by
      ext f
      simp only [S, supCloseSet, Set.mem_singleton_iff]
      constructor
      · intro hf
        apply Subtype.ext
        funext x
        have hsup0 :
            supNorm (fun z => (f : (Fin d → ℝ) → ℝ) z -
              (f0 : (Fin d → ℝ) → ℝ) z) ≤ 0 := by
          simpa [heps] using hf
        have hxle : ENNReal.ofReal
            |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ 0 := by
          unfold supNorm at hsup0
          exact le_trans (le_iSup (fun z : Fin d → ℝ => ENNReal.ofReal
            |(f : (Fin d → ℝ) → ℝ) z - (f0 : (Fin d → ℝ) → ℝ) z|) x) hsup0
        have habsle :
            |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ 0 :=
          (ENNReal.ofReal_eq_zero).mp (le_antisymm hxle (zero_le _))
        exact sub_eq_zero.mp
          (abs_eq_zero.mp (le_antisymm habsle (abs_nonneg _)))
      · intro hf
        rw [hf, heps]
        simp [supNorm]
    have hp_one : prior S = 1 := by
      have hge : (1 : ENNReal) ≤ prior S := by
        have hexp : Real.exp (-(n : ℝ) * (eps n) ^ 2) = 1 := by simp [heps]
        rw [hexp, ENNReal.ofReal_one] at hprior
        exact hprior
      exact le_antisymm prob_le_one hge
    have hprior_f0 : prior {f0} = 1 := by
      simpa [hSsing] using hp_one
    have hI_one : ∀ (data : SampleSpace d n) (J : Finset (Fin n)),
        posteriorIntegral F prior f0 sigma lam data J S = 1 := by
      intro data J
      unfold posteriorIntegral
      have hfun : S.indicator
          (fun f : ↥F => ENNReal.ofReal
            (Real.exp (cleanLoss sigma lam data J (f0 : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data J (f : (Fin d → ℝ) → ℝ)))) =
          ({f0} : Set ↥F).indicator (fun _ => (1 : ENNReal)) := by
        funext f
        by_cases hf : f = f0
        · subst hf
          simp [Set.indicator, hSsing]
        · have hnot : f ∉ S := by simpa [hSsing] using hf
          simp [Set.indicator, hnot, hf]
      rw [hfun]
      have hsing_meas : MeasurableSet ({f0} : Set ↥F) := by
        simpa [hSsing] using hSmeas
      rw [lintegral_indicator_const hsing_meas, hprior_f0, mul_one]
    have hA_univ : A = Set.univ := by
      ext data
      simp only [A, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hmin : posteriorMinimum F prior f0 sigma lam data m S = 1 := by
        unfold posteriorMinimum
        haveI : Nonempty {J : Finset (Fin n) // J.card ≤ m} :=
          ⟨⟨∅, by simp⟩⟩
        simp [hI_one data]
      rw [hmin]
      have hgamma_nonneg : 0 ≤ gamma := by
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        simp only [gamma, heps]
        positivity
      have hexp_le : Real.exp (-gamma) ≤ 1 := by
        rw [show (1 : ℝ) = Real.exp 0 by simp]
        exact Real.exp_le_exp.mpr (by linarith)
      have htarget_exp : Real.exp
          (-2 * (m : ℝ) * Real.log (n : ℝ) -
            (1 + lam * (1 + lam) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2) =
          Real.exp (-gamma) := by
        congr 1
        simp only [gamma]
        ring
      rw [htarget_exp, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mpr hexp_le
    have hrealA : Q.real A = 1 := by
      rw [hA_univ]
      rw [MeasureTheory.Measure.real_def]
      simp
    have hlhs : 1 - Real.exp
        (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) = 0 := by
      simp [heps]
    change 1 - Real.exp
        (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) ≤ Q.real A
    rw [hlhs, hrealA]
    norm_num
  · have hp_pos : 0 < prior S := by
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hprior
    have hp_ne_top : prior S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hp_toReal_pos : 0 < (prior S).toReal :=
      ENNReal.toReal_pos (ne_of_gt hp_pos) hp_ne_top
    have hpR_le_one : (prior S).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
        (prob_le_one (μ := prior) (s := S))
      simpa using h
    have hpR_ge_q : Real.exp (-(n : ℝ) * (eps n) ^ 2) ≤ (prior S).toReal := by
      have h := ENNReal.toReal_mono hp_ne_top hprior
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
      exact h
    let aR : ℝ := Real.exp (-gamma)
    have haR_pos : 0 < aR := Real.exp_pos _
    have htarget_exp : Real.exp
        (-2 * (m : ℝ) * Real.log (n : ℝ) -
          (1 + lam * (1 + lam) / sigma ^ 2) * (n : ℝ) * (eps n) ^ 2) =
        aR := by
      dsimp [aR]
      congr 1
      simp only [gamma]
      ring
    have hEventBound : ∀ (K : Finset (Fin n)),
        Q.real {data : SampleSpace d n |
          posteriorIntegral F prior f0 sigma lam data K S ≤ ENNReal.ofReal aR} ≤
          Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) - c * (n : ℝ) * (eps n) ^ 2) := by
      intro K
      let ν : Measure ↥F := prior.restrict S
      let Z : SampleSpace d n → ℝ := fun data =>
        (∫ f : ↥F, Real.exp
          (cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) -
            cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ)) ∂ν) /
          (prior S).toReal
      have hZres := restricted_prior_gaussian_expectation_7f8bcb02
        P_X sigma hsigma F hF f0 F0 hF0_pos hF0 prior lam hlam_pos n hn
        (eps n) hprior K
      dsimp only at hZres
      rcases hZres with ⟨hZmeas, hZnonneg, hZint, hZint_le, hZle_n⟩
      have hS_point_bound : ∀ f ∈ S, ∀ x : Fin d → ℝ,
          |(f : (Fin d → ℝ) → ℝ) x| ≤ F0 + |eps n| := by
        intro f hfS x
        have hsup_le : ENNReal.ofReal
            |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤
            ENNReal.ofReal |eps n| := by
          have hx : ENNReal.ofReal
              |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤
              supNorm (fun z => (f : (Fin d → ℝ) → ℝ) z -
                (f0 : (Fin d → ℝ) → ℝ) z) := by
            unfold supNorm
            exact le_iSup (fun z : Fin d → ℝ => ENNReal.ofReal
              |(f : (Fin d → ℝ) → ℝ) z - (f0 : (Fin d → ℝ) → ℝ) z|) x
          have heps_le : ENNReal.ofReal (eps n) ≤ ENNReal.ofReal |eps n| :=
            ENNReal.ofReal_le_ofReal (le_abs_self _)
          exact le_trans (le_trans hx hfS) heps_le
        have hdiff : |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤
            |eps n| :=
          (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hsup_le
        calc
          |(f : (Fin d → ℝ) → ℝ) x| =
              |((f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) +
                (f0 : (Fin d → ℝ) → ℝ) x| := by congr 1; ring
          _ ≤ |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| +
                |(f0 : (Fin d → ℝ) → ℝ) x| := abs_add_le _ _
          _ ≤ |eps n| + F0 := add_le_add hdiff (hf0_bound x)
          _ = F0 + |eps n| := by ring
      have hf0S : f0 ∈ S := by
        simp [S, supCloseSet, supNorm]
      have hcoeff_pos : 0 < lam / (2 * sigma ^ 2) := by positivity
      have hInt : ∀ data : SampleSpace d n,
          Integrable (fun f : ↥F => Real.exp
            (cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ))) ν ∧
          Integrable (fun f : ↥F => Real.exp
            (cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ))) ν := by
        intro data
        let Ysum : ℝ := ∑ i : Fin n, |(data i).2|
        let B : ℝ := F0 + |eps n| + Ysum
        have hYsum_nonneg : 0 ≤ Ysum :=
          Finset.sum_nonneg fun i _ => abs_nonneg (data i).2
        have hY_le : ∀ i : Fin n, |(data i).2| ≤ Ysum := by
          intro i
          exact Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun j => |(data j).2|) (fun j _ => abs_nonneg _)
            (Finset.mem_univ i)
        have hB_nonneg : 0 ≤ B := by
          dsimp [B]
          positivity
        have hterm_le : ∀ f ∈ S, ∀ i : Fin n,
            |(f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2| ≤ B := by
          intro f hfS i
          calc
            |(f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2|
                ≤ |(f : (Fin d → ℝ) → ℝ) (data i).1| + |(data i).2| :=
                  abs_sub _ _
            _ ≤ (F0 + |eps n|) + Ysum :=
                add_le_add (hS_point_bound f hfS (data i).1) (hY_le i)
            _ = B := rfl
        let M : ℝ := (lam / (2 * sigma ^ 2)) * ((K.card : ℝ) * B ^ 2)
        have hM_nonneg : 0 ≤ M := by
          dsimp [M]
          positivity
        have hclean_bounds : ∀ f ∈ S,
            0 ≤ cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) ∧
            cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) ≤ M := by
          intro f hfS
          constructor
          · unfold cleanLoss
            exact mul_nonneg hcoeff_pos.le
              (Finset.sum_nonneg fun i _ => sq_nonneg _)
          · unfold cleanLoss
            have hsum_le :
                ∑ i ∈ K, ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2 ≤
                  (K.card : ℝ) * B ^ 2 := by
              calc
                ∑ i ∈ K, ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2
                    ≤ ∑ _i ∈ K, B ^ 2 := by
                      apply Finset.sum_le_sum
                      intro i _
                      have hsq : ((f : (Fin d → ℝ) → ℝ) (data i).1 -
                          (data i).2) ^ 2 =
                          |(f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2| ^ 2 := by
                        rw [sq_abs]
                      rw [hsq]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hterm_le f hfS i) 2
                _ = (K.card : ℝ) * B ^ 2 := by
                      rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_left hsum_le hcoeff_pos.le
        have hDelta_bound : ∀ f ∈ S,
            |cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ)| ≤ M := by
          intro f hfS
          obtain ⟨hf0, hfM⟩ := hclean_bounds f hfS
          obtain ⟨hg0, hgM⟩ := hclean_bounds f0 hf0S
          rw [abs_le]
          constructor <;> linarith
        have hmeas_clean : Measurable (fun f : ↥F =>
            cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ)) := by
          unfold cleanLoss
          apply Measurable.const_mul
          apply Finset.measurable_sum
          intro i _hi
          have heval : Measurable (fun f : ↥F =>
              (f : (Fin d → ℝ) → ℝ) (data i).1) :=
            (measurable_pi_apply (data i).1).comp measurable_subtype_coe
          have hsub : Measurable (fun f : ↥F =>
              (f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) :=
            heval.sub measurable_const
          simpa [pow_two] using hsub.mul hsub
        have hmeas_u : Measurable (fun f : ↥F => Real.exp
            (cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ))) :=
          Real.continuous_exp.measurable.comp
            (hmeas_clean.sub measurable_const)
        have hmeas_v : Measurable (fun f : ↥F => Real.exp
            (cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ) -
              cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ))) :=
          Real.continuous_exp.measurable.comp
            (measurable_const.sub hmeas_clean)
        constructor
        · apply Integrable.of_bound hmeas_u.aestronglyMeasurable (Real.exp M)
          filter_upwards [MeasureTheory.ae_restrict_mem hSmeas] with f hfS
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (abs_le.mp (hDelta_bound f hfS)).2
        · apply Integrable.of_bound hmeas_v.aestronglyMeasurable (Real.exp M)
          filter_upwards [MeasureTheory.ae_restrict_mem hSmeas] with f hfS
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          have h := (abs_le.mp (hDelta_bound f hfS)).1
          linarith
      let tZ : ℝ := (prior S).toReal / aR
      have htZ_pos : 0 < tZ := div_pos hp_toReal_pos haR_pos
      let Bset : Set (SampleSpace d n) :=
        {data | ENNReal.ofReal tZ ≤ ENNReal.ofReal (Z data)}
      have hE_subset_B : {data : SampleSpace d n |
          posteriorIntegral F prior f0 sigma lam data K S ≤ ENNReal.ofReal aR} ⊆
          Bset := by
        intro data hdata
        dsimp [Bset]
        let u : ↥F → ℝ := fun f => Real.exp
          (cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ) -
            cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ))
        let v : ↥F → ℝ := fun f => Real.exp
          (cleanLoss sigma lam data K (f0 : (Fin d → ℝ) → ℝ) -
            cleanLoss sigma lam data K (f : (Fin d → ℝ) → ℝ))
        have hI_eq : posteriorIntegral F prior f0 sigma lam data K S =
            ENNReal.ofReal (∫ f : ↥F, v f ∂ν) := by
          unfold posteriorIntegral
          rw [lintegral_indicator hSmeas]
          change (∫⁻ f : ↥F, ENNReal.ofReal (v f) ∂ν) =
            ENNReal.ofReal (∫ f : ↥F, v f ∂ν)
          exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (hInt data).2
            (Filter.Eventually.of_forall fun f => (Real.exp_pos _).le)).symm
        have hB_le : (∫ f : ↥F, v f ∂ν) ≤ aR := by
          change posteriorIntegral F prior f0 sigma lam data K S ≤
            ENNReal.ofReal aR at hdata
          rw [hI_eq] at hdata
          exact (ENNReal.ofReal_le_ofReal_iff haR_pos.le).mp hdata
        let t : ℝ := aR / (prior S).toReal
        have ht_pos : 0 < t := div_pos haR_pos hp_toReal_pos
        have hAM : ∀ f : ↥F,
            (1 : ℝ) ≤ (t / 2) * u f + (1 / (2 * t)) * v f := by
          intro f
          have hu_pos : 0 < u f := Real.exp_pos _
          have hv_eq : v f = (u f)⁻¹ := by
            dsimp [u, v]
            rw [← Real.exp_neg]
            congr 1
            ring
          have ha_pos : 0 < t * u f := mul_pos ht_pos hu_pos
          have hbase : (2 : ℝ) ≤ (t * u f) + (t * u f)⁻¹ := by
            have hsq : (0 : ℝ) ≤ (t * u f - 1) ^ 2 := sq_nonneg _
            have hmul : (2 : ℝ) * (t * u f) ≤ (t * u f) ^ 2 + 1 := by nlinarith
            rw [show (t * u f) + (t * u f)⁻¹ =
                ((t * u f) ^ 2 + 1) / (t * u f) by
                field_simp [ha_pos.ne']]
            rw [le_div_iff₀ ha_pos]
            exact hmul
          have hinv : (t * u f)⁻¹ = v f / t := by
            rw [hv_eq]
            field_simp [ht_pos.ne', hu_pos.ne']
          rw [hinv] at hbase
          have hbase2 : (1 : ℝ) ≤ (t * u f) / 2 + (v f / t) / 2 := by
            linarith
          have heq : (t * u f) / 2 + (v f / t) / 2 =
              (t / 2) * u f + (1 / (2 * t)) * v f := by
            field_simp [ht_pos.ne']
          rwa [← heq]
        have hconst_int : Integrable (fun _ : ↥F => (1 : ℝ)) ν := integrable_const 1
        have hcomb_int : Integrable (fun f : ↥F =>
            (t / 2) * u f + (1 / (2 * t)) * v f) ν :=
          (((hInt data).1.const_mul (t / 2)).add
            ((hInt data).2.const_mul (1 / (2 * t))))
        have hint_le : ∫ f : ↥F, (1 : ℝ) ∂ν ≤
            ∫ f : ↥F, ((t / 2) * u f + (1 / (2 * t)) * v f) ∂ν :=
          MeasureTheory.integral_mono_ae hconst_int hcomb_int
            (Filter.Eventually.of_forall hAM)
        have hleft : ∫ f : ↥F, (1 : ℝ) ∂ν = (prior S).toReal := by
          simp [ν, Measure.real_def, Measure.restrict_apply]
        have hright : ∫ f : ↥F,
            ((t / 2) * u f + (1 / (2 * t)) * v f) ∂ν =
            (t / 2) * (∫ f : ↥F, u f ∂ν) +
              (1 / (2 * t)) * (∫ f : ↥F, v f ∂ν) := by
          rw [MeasureTheory.integral_add
            ((hInt data).1.const_mul (t / 2))
            ((hInt data).2.const_mul (1 / (2 * t)))]
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        have hp_le : (prior S).toReal ≤
            (t / 2) * (∫ f : ↥F, u f ∂ν) +
              (1 / (2 * t)) * (∫ f : ↥F, v f ∂ν) := by
          have htmp := hint_le
          rw [hleft, hright] at htmp
          exact htmp
        have hsec_nonneg : 0 ≤ 1 / (2 * t) := by positivity
        have hsec_le : (1 / (2 * t)) * (∫ f : ↥F, v f ∂ν) ≤
            (1 / (2 * t)) * aR :=
          mul_le_mul_of_nonneg_left hB_le hsec_nonneg
        have hca : (1 / (2 * t)) * aR = (prior S).toReal / 2 := by
          dsimp [t]
          field_simp [haR_pos.ne', hp_toReal_pos.ne']
        have hp_le_half : (prior S).toReal / 2 ≤
            (t / 2) * (∫ f : ↥F, u f ∂ν) := by
          linarith [hp_le, hsec_le, hca]
        have hp_le_tA : (prior S).toReal ≤ t * (∫ f : ↥F, u f ∂ν) := by
          nlinarith [hp_le_half]
        have hA_ge_div : (prior S).toReal / t ≤ ∫ f : ↥F, u f ∂ν := by
          rw [div_le_iff₀ ht_pos]
          simpa [mul_comm] using hp_le_tA
        have hp_div_t : (prior S).toReal ^ 2 / aR =
            (prior S).toReal / t := by
          dsimp [t]
          field_simp [haR_pos.ne', hp_toReal_pos.ne']
        have hA_ge : (prior S).toReal ^ 2 / aR ≤ ∫ f : ↥F, u f ∂ν := by
          rw [hp_div_t]
          exact hA_ge_div
        have hZ_ge : (prior S).toReal / aR ≤ Z data := by
          dsimp [Z, u]
          rw [le_div_iff₀ hp_toReal_pos]
          have hpcalc : ((prior S).toReal / aR) * (prior S).toReal =
              (prior S).toReal ^ 2 / aR := by
            field_simp [haR_pos.ne']
          rw [hpcalc]
          exact hA_ge
        exact ENNReal.ofReal_le_ofReal hZ_ge
      have hZmeas' : Measurable Z := by
        simpa [Z, ν] using hZmeas
      have hZintQ : Integrable Z Q := by
        simpa [Z, ν, Q] using hZint
      have hZnonneg' : ∀ data, 0 ≤ Z data := by
        simpa [Z, ν] using hZnonneg
      have hZ_ofReal_meas : Measurable (fun data => ENNReal.ofReal (Z data)) :=
        hZmeas'.ennreal_ofReal
      have hmarkov_enn := MeasureTheory.mul_meas_ge_le_lintegral
        (μ := Q) (f := fun data => ENNReal.ofReal (Z data))
        hZ_ofReal_meas (ENNReal.ofReal tZ)
      have hintZ_nonneg : 0 ≤ ∫ data : SampleSpace d n, Z data ∂Q :=
        integral_nonneg hZnonneg'
      have hlintegral_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := Q) (f := Z) hZintQ
        (Filter.Eventually.of_forall hZnonneg')
      rw [← hlintegral_eq] at hmarkov_enn
      have hmarkov_real : tZ * Q.real Bset ≤ ∫ data : SampleSpace d n, Z data ∂Q := by
        have h := ENNReal.toReal_mono (by simp) hmarkov_enn
        rw [ENNReal.toReal_mul] at h
        rw [ENNReal.toReal_ofReal htZ_pos.le] at h
        rw [ENNReal.toReal_ofReal hintZ_nonneg] at h
        simpa [Measure.real_def, Bset] using h
      have hintZ_le : ∫ data : SampleSpace d n, Z data ∂Q ≤
          Real.exp (c * (n : ℝ) * (eps n) ^ 2) := by
        have h := le_trans hZint_le hZle_n
        simpa [Z, ν, Q, c] using h
      have hmarkov_bound : tZ * Q.real Bset ≤
          Real.exp (c * (n : ℝ) * (eps n) ^ 2) :=
        le_trans hmarkov_real hintZ_le
      have hB_real_bound : Q.real Bset ≤
          Real.exp (c * (n : ℝ) * (eps n) ^ 2) / tZ := by
        rw [le_div_iff₀ htZ_pos]
        simpa [mul_comm] using hmarkov_bound
      have hE_bound_temp : Q.real {data : SampleSpace d n |
          posteriorIntegral F prior f0 sigma lam data K S ≤ ENNReal.ofReal aR} ≤
          Real.exp (c * (n : ℝ) * (eps n) ^ 2) / tZ :=
        le_trans (measureReal_mono hE_subset_B) hB_real_bound
      let num : ℝ := Real.exp (c * (n : ℝ) * (eps n) ^ 2) * aR
      have hnum_nonneg : 0 ≤ num := by
        dsimp [num]
        positivity
      have hdiv1 : Real.exp (c * (n : ℝ) * (eps n) ^ 2) / tZ =
          num / (prior S).toReal := by
        dsimp [tZ, num]
        field_simp [haR_pos.ne', hp_toReal_pos.ne']
      have hq_pos : 0 < Real.exp (-(n : ℝ) * (eps n) ^ 2) := Real.exp_pos _
      have hinv_le : ((prior S).toReal)⁻¹ ≤
          (Real.exp (-(n : ℝ) * (eps n) ^ 2))⁻¹ := by
        have h := one_div_le_one_div_of_le hq_pos hpR_ge_q
        simpa [one_div] using h
      have hdiv2 : num / (prior S).toReal ≤
          num / Real.exp (-(n : ℝ) * (eps n) ^ 2) := by
        calc
          num / (prior S).toReal = num * ((prior S).toReal)⁻¹ := by
            rw [div_eq_mul_inv]
          _ ≤ num * (Real.exp (-(n : ℝ) * (eps n) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le hnum_nonneg
          _ = num / Real.exp (-(n : ℝ) * (eps n) ^ 2) := by
            rw [div_eq_mul_inv]
      have hdiv3 : num / Real.exp (-(n : ℝ) * (eps n) ^ 2) =
          Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
            c * (n : ℝ) * (eps n) ^ 2) := by
        dsimp [num, aR]
        rw [← Real.exp_add, ← Real.exp_sub]
        congr 1
        dsimp [gamma]
        ring
      have hratio_bound : Real.exp (c * (n : ℝ) * (eps n) ^ 2) / tZ ≤
          Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
            c * (n : ℝ) * (eps n) ^ 2) := by
        calc
          Real.exp (c * (n : ℝ) * (eps n) ^ 2) / tZ
              = num / (prior S).toReal := hdiv1
          _ ≤ num / Real.exp (-(n : ℝ) * (eps n) ^ 2) := hdiv2
          _ = Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
              c * (n : ℝ) * (eps n) ^ 2) := hdiv3
      exact le_trans hE_bound_temp hratio_bound
    let ι := {J : Finset (Fin n) // J.card ≤ m}
    haveI : Fintype ι := inferInstance
    haveI : DecidableEq ι := inferInstance
    let E : ι → Set (SampleSpace d n) := fun J =>
      {data : SampleSpace d n |
        posteriorIntegral F prior f0 sigma lam data (Finset.univ \ J.1) S ≤
          ENNReal.ofReal aR}
    have hAc_subset :
        {data : SampleSpace d n |
          posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR} ⊆
          ⋃ J : ι, E J := by
      intro data hdata
      by_contra hnot
      have hall : ∀ J : ι,
          ENNReal.ofReal aR ≤
            posteriorIntegral F prior f0 sigma lam data (Finset.univ \ J.1) S := by
        intro J
        have hj : data ∉ E J := by
          intro hmem
          exact hnot (Set.mem_iUnion.mpr ⟨J, hmem⟩)
        exact le_of_lt (lt_of_not_ge hj)
      have hle : ENNReal.ofReal aR ≤
          posteriorMinimum F prior f0 sigma lam data m S := by
        unfold posteriorMinimum
        exact le_iInf hall
      exact (not_lt_of_ge hle) hdata
    have hAc_measure :
        Q.real {data : SampleSpace d n |
          posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR} ≤
          ∑ J : ι, Q.real (E J) := by
      calc
        Q.real {data : SampleSpace d n |
            posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR}
            ≤ Q.real (⋃ J : ι, E J) := measureReal_mono hAc_subset
        _ = Q.real (⋃ J ∈ (Finset.univ : Finset ι), E J) := by simp
        _ ≤ ∑ J ∈ (Finset.univ : Finset ι), Q.real (E J) :=
          measureReal_biUnion_finset_le _ _
        _ = ∑ J : ι, Q.real (E J) := by simp
    have hsum_bound : ∑ J : ι, Q.real (E J) ≤
        ∑ _J : ι, Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
          c * (n : ℝ) * (eps n) ^ 2) := by
      apply Finset.sum_le_sum
      intro J _
      exact hEventBound (Finset.univ \ J.1)
    have hcard_n2 (hn2 : 2 ≤ n) :
        (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ (2 * m) := by
      have hcardN : Fintype.card ι ≤ n ^ (2 * m) := by
        have hι : Fintype.card ι =
            ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun J => J.card ≤ m)).card := by
          simpa [ι] using
            (Fintype.card_subtype (fun J : Finset (Fin n) => J.card ≤ m))
        rw [hι]
        let U : Finset (Finset (Fin n)) :=
          (Finset.range (m + 1)).biUnion fun k =>
            Finset.powersetCard k (Finset.univ : Finset (Fin n))
        calc
          ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun J => J.card ≤ m)).card ≤ U.card := by
            apply Finset.card_le_card
            intro J hJ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
            dsimp [U]
            rw [Finset.mem_biUnion]
            refine ⟨J.card, ?_, ?_⟩
            · rw [Finset.mem_range]
              omega
            · rw [Finset.mem_powersetCard]
              exact ⟨Finset.subset_univ _, rfl⟩
          _ ≤ ∑ k ∈ Finset.range (m + 1),
                (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
              Finset.card_biUnion_le
          _ = ∑ k ∈ Finset.range (m + 1), n.choose k := by
              apply Finset.sum_congr rfl
              intro k _hk
              rw [Finset.card_powersetCard]
              simp
          _ ≤ ∑ k ∈ Finset.range (m + 1), n ^ k := by
              exact Finset.sum_le_sum fun k _hk => Nat.choose_le_pow n k
          _ ≤ n ^ (2 * m) := by
              by_cases hm0 : m = 0
              · subst m
                simp
              · by_cases hm1 : m = 1
                · subst m
                  change ∑ k ∈ Finset.range 2, n ^ k ≤ n ^ 2
                  rw [show ∑ k ∈ Finset.range 2, n ^ k = 1 + n by
                    simp [Finset.sum_range_succ]]
                  rw [pow_two]
                  nlinarith [hn2]
                · have hm2 : 2 ≤ m := by omega
                  have hsum_le :
                      ∑ k ∈ Finset.range (m + 1), n ^ k ≤ (m + 1) * n ^ m := by
                    calc
                      ∑ k ∈ Finset.range (m + 1), n ^ k
                          ≤ ∑ _k ∈ Finset.range (m + 1), n ^ m := by
                            apply Finset.sum_le_sum
                            intro k hk
                            rw [Finset.mem_range] at hk
                            exact Nat.pow_le_pow_right (by omega) (by omega)
                      _ = (m + 1) * n ^ m := by
                            simp [Finset.sum_const, Finset.card_range]
                  have hm_le : m + 1 ≤ n ^ m := by
                    have h1 : m + 1 ≤ 2 ^ m :=
                      Nat.succ_le_of_lt Nat.lt_two_pow_self
                    have h2 : 2 ^ m ≤ n ^ m := by gcongr
                    exact le_trans h1 h2
                  calc
                    ∑ k ∈ Finset.range (m + 1), n ^ k ≤ (m + 1) * n ^ m := hsum_le
                    _ ≤ n ^ m * n ^ m := Nat.mul_le_mul_right (n ^ m) hm_le
                    _ = n ^ (2 * m) := by
                      rw [← Nat.pow_add]
                      congr 1
                      omega
      exact_mod_cast hcardN
    have hAc_bound :
        Q.real {data : SampleSpace d n |
          posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR} ≤
          Real.exp (-c * (n : ℝ) * (eps n) ^ 2) := by
      by_cases hn1 : n = 1
      · subst n
        have heps_ne : eps 1 ≠ 0 := by simpa using heps
        have heps_sq_pos : 0 < (eps 1) ^ 2 := sq_pos_of_ne_zero heps_ne
        have hgamma_gt : (eps 1) ^ 2 < gamma := by
          rw [hgamma]
          simp only [Nat.cast_one, mul_one, Real.log_one, mul_zero, zero_add]
          have hprod_pos : 0 < c * (eps 1) ^ 2 := mul_pos hc_pos heps_sq_pos
          nlinarith [heps_sq_pos, hprod_pos]
        have haR_lt : aR < Real.exp (-(eps 1) ^ 2) := by
          dsimp [aR]
          exact Real.exp_lt_exp.mpr (by linarith)
        have hthreshold_lt :
            ENNReal.ofReal aR < ENNReal.ofReal (Real.exp (-(eps 1) ^ 2)) := by
          exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr haR_lt
        have hp_gt_a : ENNReal.ofReal aR < prior S := by
          refine lt_of_lt_of_le hthreshold_lt ?_
          simpa using hprior
        have hI_emptyK : ∀ (data : SampleSpace d 1),
            posteriorIntegral F prior f0 sigma lam data (∅ : Finset (Fin 1)) S =
              prior S := by
          intro data
          unfold posteriorIntegral
          have hfun : (fun f : ↥F => ENNReal.ofReal
              (Real.exp (cleanLoss sigma lam data ∅ (f0 : (Fin d → ℝ) → ℝ) -
                cleanLoss sigma lam data ∅ (f : (Fin d → ℝ) → ℝ)))) =
              (fun _ : ↥F => (1 : ENNReal)) := by
            funext f
            simp [cleanLoss]
          rw [hfun, lintegral_indicator_const hSmeas]
          simp
        let J0 : ι := ⟨∅, by simp⟩
        have hsub_J0 : {data : SampleSpace d 1 |
            posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR} ⊆
            E J0 := by
          intro data hdata
          change posteriorIntegral F prior f0 sigma lam data
            (Finset.univ \ (∅ : Finset (Fin 1))) S ≤ ENNReal.ofReal aR
          by_contra hbad
          have hall : ∀ J : ι,
              ENNReal.ofReal aR ≤
                posteriorIntegral F prior f0 sigma lam data
                  (Finset.univ \ J.1) S := by
            intro J
            by_cases hJempty : J.1 = ∅
            · rw [hJempty]
              exact le_of_lt (lt_of_not_ge hbad)
            · have hJuniv : J.1 = Finset.univ := by
                apply Finset.eq_univ_of_forall
                intro y
                fin_cases y
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hJempty
                fin_cases x
                exact hx
              rw [hJuniv]
              simpa [hI_emptyK data] using le_of_lt hp_gt_a
          have hle : ENNReal.ofReal aR ≤
              posteriorMinimum F prior f0 sigma lam data m S := by
            unfold posteriorMinimum
            exact le_iInf hall
          exact (not_lt_of_ge hle) hdata
        calc
          Q.real {data : SampleSpace d 1 |
              posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR}
              ≤ Q.real (E J0) := measureReal_mono hsub_J0
          _ ≤ Real.exp (-c * (1 : ℕ) * (eps 1) ^ 2) := by
              have h := hEventBound (Finset.univ \ (∅ : Finset (Fin 1)))
              simpa [E, J0] using h
      · have hn2 : 2 ≤ n := by omega
        let b : ℝ := Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ) -
          c * (n : ℝ) * (eps n) ^ 2)
        have hsum :
            Q.real {data : SampleSpace d n |
              posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR} ≤
              (Fintype.card ι : ℝ) * b := by
          calc
            Q.real {data : SampleSpace d n |
                posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR}
                ≤ ∑ J : ι, Q.real (E J) := hAc_measure
            _ ≤ ∑ _J : ι, b := hsum_bound
            _ = (Fintype.card ι : ℝ) * b := by simp [b, Finset.sum_const, nsmul_eq_mul]
        have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        have hpow_exp : (n : ℝ) ^ (2 * m) =
            Real.exp ((2 * m : ℕ) * Real.log (n : ℝ)) := by
          have hpos : 0 < (n : ℝ) ^ (2 * m) := pow_pos hn_pos _
          rw [← Real.exp_log hpos, Real.log_pow]
        have hprod : (n : ℝ) ^ (2 * m) * b =
            Real.exp (-c * (n : ℝ) * (eps n) ^ 2) := by
          rw [hpow_exp]
          dsimp [b]
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc
          Q.real {data : SampleSpace d n |
              posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR}
              ≤ (Fintype.card ι : ℝ) * b := hsum
          _ ≤ (n : ℝ) ^ (2 * m) * b := by
            exact mul_le_mul_of_nonneg_right (hcard_n2 hn2) (Real.exp_pos _).le
          _ = Real.exp (-c * (n : ℝ) * (eps n) ^ 2) := hprod
    let Ac : Set (SampleSpace d n) := {data : SampleSpace d n |
      posteriorMinimum F prior f0 sigma lam data m S < ENNReal.ofReal aR}
    let Ag : Set (SampleSpace d n) := {data : SampleSpace d n |
      ENNReal.ofReal aR ≤ posteriorMinimum F prior f0 sigma lam data m S}
    have hsubadd : Q Set.univ ≤ Q Ag + Q Ac := by
      have h := measure_union_le (μ := Q) Ag Ac
      have hunion : Ag ∪ Ac = Set.univ := by
        ext data
        simp [Ag, Ac, le_or_gt]
      simpa [hunion] using h
    have hAg_fin : Q Ag ≠ ⊤ := by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans (measure_mono (Set.subset_univ _)) prob_le_one)
    have hAc_fin : Q Ac ≠ ⊤ := by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans (measure_mono (Set.subset_univ _)) prob_le_one)
    have hsum_fin : Q Ag + Q Ac ≠ ⊤ := by
      simp [hAg_fin, hAc_fin]
    have hreal_subadd : (1 : ℝ) ≤ Q.real Ag + Q.real Ac := by
      have h := ENNReal.toReal_mono hsum_fin hsubadd
      have huniv : (Q Set.univ).toReal = 1 := by
        haveI : IsProbabilityMeasure Q := hQ_prob
        simp [Measure.real_def]
      rw [huniv, ENNReal.toReal_add hAg_fin hAc_fin] at h
      simpa [Measure.real_def] using h
    have hAc_real_bound : Q.real Ac ≤ Real.exp (-c * (n : ℝ) * (eps n) ^ 2) :=
      hAc_bound
    have hAg_lower : 1 - Real.exp (-c * (n : ℝ) * (eps n) ^ 2) ≤ Q.real Ag := by
      linarith
    have hA_eq_Ag : A = Ag := by
      ext data
      simp only [A, Ag, Set.mem_setOf_eq, htarget_exp]
    change 1 - Real.exp
        (-(lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * (eps n) ^ 2) ≤ Q.real A
    have hc_eq : c = lam * (1 + lam) / (2 * sigma ^ 2) := rfl
    rw [hc_eq.symm]
    rw [hA_eq_Ag]
    exact hAg_lower
  /- @proof-region region.root.05d97f363835 end -/

end

end Statlib.Imported

