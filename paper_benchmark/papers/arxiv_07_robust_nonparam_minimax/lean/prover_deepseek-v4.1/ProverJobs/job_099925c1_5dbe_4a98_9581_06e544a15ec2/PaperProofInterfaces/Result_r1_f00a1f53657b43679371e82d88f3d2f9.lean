import Lean
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.ExternalNodes.Node_b58fa57046be41edb0b2
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.Vocabulary
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.ProvedNodes
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.Base

namespace PaperProofTasks.job_paper_32324b2e00644b5f89465cc668130070

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

theorem paper_32324b2e00644b5f89465cc668130070
    (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ (1 : ℝ) / 192)
    (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : (3 : ℝ) ≤ c / 2 - 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (_hchi : MeasurableSet chi)
        (μ : Measure (Covariate p chi)) (_hμ : IsProbabilityMeasure μ)
        (F : Set (Func p chi)),
          (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ) →
          IsStarShaped F →
          BernsteinMoment μ L F →
        ∀ (d : ℝ), IsFiniteL2Diameter μ F d →
        ∀ (n : ℕ), 1 ≤ n → Even n →
        ∀ (eps : ℝ), 0 ≤ eps → eps ≤ (1 : ℝ) / 64 →
        ∀ (delta : ℝ), 0 < delta →
          K * eps ≤ delta ^ 2 →
          0 < pairRho L sigma a n delta →
          pairRho L sigma a n delta < 1 →
          Real.exp (-(n : ℝ) / 2) / 4 ≤ pairRho L sigma a n delta →
          pairZeta L sigma a eps n delta < (1 : ℝ) / 4 →
        ∀ (fstar : Func p chi), fstar ∈ F →
        ∀ (M : ℕ), 1 ≤ M →
        ∀ (S : Finset (Func p chi)), S.card = M →
          (↑S : Set (Func p chi)) ⊆ F →
          (∃ f ∈ S, l2Dist μ f fstar ≤ delta) →
          ∀ (rank : Func p chi → ℝ),
            (∀ f ∈ S, ∀ g ∈ S, rank f = rank g → f = g) →
          ∀ (sel : ObsSample p chi n → Func p chi),
            (∀ data : ObsSample p chi n, sel data ∈ S) →
            (∀ data : ObsSample p chi n, ∀ f ∈ S,
              discrepancy μ L sigma a c eps delta data (sel data) S ≤
                discrepancy μ L sigma a c eps delta data f S) →
            (∀ data : ObsSample p chi n, ∀ f ∈ S,
              discrepancy μ L sigma a c eps delta data f S =
                  discrepancy μ L sigma a c eps delta data (sel data) S →
                rank (sel data) ≤ rank f) →
            (∀ f ∈ S,
              MeasurableSet {data : ObsSample p chi n | sel data = f}) →
          ∀ (PxiX : Measure (ℝ × Covariate p chi)),
            IsAdmissibleNoiseLaw μ sigma PxiX →
          ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
            IsStrongAdversary eps fstar PxiX Q →
            Q.real {q : ObsSample p chi n × ObsSample p chi n |
                (c / 2 - 1 + 1) * delta ≤ l2Dist μ (sel q.2) fstar} ≤
              4 * (M : ℝ) * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))
:= by
  /- @proof-region region.root.b471448eb54d begin -/
  classical
  rcases PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.paper_5e7b2c73c01c47b79bc40fb11b93d4e2
      L hL sigma hsigma with ⟨K0, hK0pos, hK0⟩
  refine ⟨K0⁻¹, inv_pos.mpr hK0pos, ?_⟩
  intro p chi _hchi μ _hμ F hFmeas hstar hbern d hdiam
  intro n hn_pos hn_even eps heps_nonneg heps_le
  intro delta hdelta_pos hKeps hrho_pos hrho_lt1 hrho_low hzeta_lt
  have heps_le_K0 : eps ≤ K0 * delta ^ 2 := by
    have hmul : K0 * (K0⁻¹ * eps) = eps := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK0pos), one_mul]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hKeps hK0pos.le
  intro fstar hfstarF
  intro M hMpos S hScard hSF hnear rank hrank sel hselmem hselmin hselrank hselmeas
  intro PxiX hPxi Q hQ
  rcases hnear with ⟨f0, hf0S, hf0_dist⟩
  have hf0F : f0 ∈ F := hSF hf0S
  let T : Finset (Func p chi) :=
    S.filter (fun g => (c / 2 - 1) * delta ≤ l2Dist μ g f0)
  have hCpos : 0 < c / 2 - 1 := lt_of_lt_of_le (by norm_num) hc
  have hCdelta_pos : 0 < (c / 2 - 1) * delta := mul_pos hCpos hdelta_pos
  have hTcard_le : T.card ≤ M := by
    rw [← hScard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h_ext_fixed : ∀ g ∈ S, (c / 2 - 1) * delta ≤ l2Dist μ g f0 →
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
        trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} ≤
        pairRho L sigma a n delta := by
    intro g hgS hgfar
    have hgF : g ∈ F := hSF hgS
    have hmain_ext := hK0 a ha_pos ha_le c hc p chi _hchi μ _hμ F hFmeas hstar hbern
      d hdiam n hn_pos hn_even eps heps_nonneg heps_le fstar hfstarF PxiX hPxi Q hQ
      g hgF f0 hf0F delta hdelta_pos hf0_dist hgfar heps_le_K0 hrho_lt1 hrho_low
    have hnotone : ¬ (1 : ℝ) ≤ pairRho L sigma a n delta := not_le.mpr hrho_lt1
    have hzext :
        PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimZeta
          eps (pairRho L sigma a n delta) n < (1 : ℝ) / 4 := by
      simpa [pairZeta, hnotone] using hzeta_lt
    have hres := hmain_ext hzext
    have hpz : pairZeta L sigma a eps n delta =
        PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimZeta
          eps (pairRho L sigma a n delta) n := by
      unfold pairZeta
      dsimp only
      rw [if_neg hnotone]
      unfold PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimZeta
      ring_nf
    have htrim_eq : ∀ data : ObsSample p chi n,
        PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimmedMean
          μ eps (pairRho L sigma a n delta) n data g f0 =
        trimmedMean μ L sigma a eps n delta data g f0 := by
      intro data
      unfold trimmedMean
      rw [hpz]
      unfold PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimmedMean
      rfl
    have hset :
        {q : ObsSample p chi n × ObsSample p chi n |
          PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimmedMean
            μ eps (4 * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) n q.2 g f0 ≤ 0} =
        {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} := by
      ext q
      simp only [Set.mem_setOf_eq]
      have hte : PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported.trimmedMean
            μ eps (4 * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) n q.2 g f0 =
          trimmedMean μ L sigma a eps n delta q.2 g f0 := by
        simpa [pairRho] using htrim_eq q.2
      rw [hte]
    rw [hset] at hres
    simpa [pairRho] using hres
  let E : Set (ObsSample p chi n × ObsSample p chi n) :=
    ⋃ g ∈ T, {q : ObsSample p chi n × ObsSample p chi n |
      trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}
  have hUnion : Q.real E ≤
      4 * (M : ℝ) * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) := by
    have hQprob : IsProbabilityMeasure Q := hQ.1
    have hQle1 : ∀ s : Set (ObsSample p chi n × ObsSample p chi n), Q s ≤ 1 := by
      intro s
      rw [← measure_univ (μ := Q)]
      exact measure_mono (Set.subset_univ s)
    have hev_ne_top : ∀ g ∈ T,
        Q {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} ≠ ⊤ := by
      intro g hg
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hQle1 _)
    have hsum_ne_top :
        (∑ g ∈ T, Q {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}) ≠ ⊤ := by
      exact ENNReal.sum_ne_top.mpr hev_ne_top
    have hle_enn :
        Q E ≤ ∑ g ∈ T, Q {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} := by
      exact MeasureTheory.measure_biUnion_finset_le T (fun g =>
        {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0})
    have htoReal_le : Q.real E ≤
        (∑ g ∈ T, Q {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}).toReal :=
      ENNReal.toReal_mono hsum_ne_top hle_enn
    have htoReal_sum :
        (∑ g ∈ T, Q {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}).toReal =
        ∑ g ∈ T, Q.real {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} := by
      exact ENNReal.toReal_sum hev_ne_top
    have hsum_bound :
        (∑ g ∈ T, Q.real {q : ObsSample p chi n × ObsSample p chi n |
          trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}) ≤
        ∑ g ∈ T, pairRho L sigma a n delta := by
      apply Finset.sum_le_sum
      intro g hg
      have hgS : g ∈ S := (Finset.mem_filter.mp hg).1
      have hgfar : (c / 2 - 1) * delta ≤ l2Dist μ g f0 := (Finset.mem_filter.mp hg).2
      exact h_ext_fixed g hgS hgfar
    have hsum_const :
        (∑ g ∈ T, pairRho L sigma a n delta) = (T.card : ℝ) * pairRho L sigma a n delta := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_mul : (T.card : ℝ) * pairRho L sigma a n delta ≤
        (M : ℝ) * pairRho L sigma a n delta := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard_le) hrho_pos.le
    calc Q.real E
        ≤ (∑ g ∈ T, Q {q : ObsSample p chi n × ObsSample p chi n |
            trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0}).toReal := htoReal_le
      _ = ∑ g ∈ T, Q.real {q : ObsSample p chi n × ObsSample p chi n |
            trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0} := htoReal_sum
      _ ≤ ∑ g ∈ T, pairRho L sigma a n delta := hsum_bound
      _ = (T.card : ℝ) * pairRho L sigma a n delta := hsum_const
      _ ≤ (M : ℝ) * pairRho L sigma a n delta := hcard_mul
      _ = 4 * (M : ℝ) * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) := by
        unfold pairRho
        ring
  have hl2_nonneg : ∀ f g : Func p chi, 0 ≤ l2Dist μ f g := by
    intro f g
    unfold l2Dist
    exact Real.sqrt_nonneg _
  have hl2_symm : ∀ f g : Func p chi, l2Dist μ f g = l2Dist μ g f := by
    intro f g
    unfold l2Dist
    have hfun : (fun x : Covariate p chi => ENNReal.ofReal ((f x - g x) ^ 2)) =
        (fun x : Covariate p chi => ENNReal.ofReal ((g x - f x) ^ 2)) := by
      funext x
      rw [show (f x - g x) ^ 2 = (g x - f x) ^ 2 by ring]
    rw [hfun]
  have hnotone : ¬ (1 : ℝ) ≤ pairRho L sigma a n delta := not_le.mpr hrho_lt1
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h4rho_gt_one : (1 : ℝ) < 4 / pairRho L sigma a n delta := by
    rw [one_lt_div hrho_pos]
    linarith
  have hlog_pos : 0 < Real.log (4 / pairRho L sigma a n delta) :=
    Real.log_pos h4rho_gt_one
  have hzeta_formula : pairZeta L sigma a eps n delta =
      8 * eps + 24 * Real.log (4 / pairRho L sigma a n delta) / (n : ℝ) := by
    unfold pairZeta
    dsimp only
    rw [if_neg hnotone]
  have hzeta_pos : 0 < pairZeta L sigma a eps n delta := by
    rw [hzeta_formula]
    have h8eps : 0 ≤ 8 * eps := mul_nonneg (by norm_num) heps_nonneg
    have hterm : 0 < 24 * Real.log (4 / pairRho L sigma a n delta) / (n : ℝ) := by
      apply div_pos
      · exact mul_pos (by norm_num) hlog_pos
      · exact hn_real_pos
    linarith
  have hdisc_nonneg : ∀ (data : ObsSample p chi n) (f : Func p chi),
      0 ≤ discrepancy μ L sigma a c eps delta data f S := by
    intro data f
    unfold discrepancy
    dsimp only
    split_ifs with hA
    · apply Real.sSup_nonneg
      rintro r ⟨g, _hg, rfl⟩
      exact hl2_nonneg f g
    · exact le_rfl
  have hdisc_sel_zero_of_not_mem :
      ∀ q : ObsSample p chi n × ObsSample p chi n, q ∉ E →
        discrepancy μ L sigma a c eps delta q.2 (sel q.2) S = 0 := by
    intro q hqnot
    have hdom_T : ∀ g ∈ T,
        0 < trimmedMean μ L sigma a eps n delta q.2 g f0 := by
      intro g hg
      by_contra hnot
      have hle : trimmedMean μ L sigma a eps n delta q.2 g f0 ≤ 0 := le_of_not_gt hnot
      have hmemE : q ∈ E := by
        dsimp only [E]
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
        exact ⟨g, hg, hle⟩
      exact hqnot hmemE
    have hnotrev_T : ∀ g ∈ T,
        ¬ pairwiseDominates μ L sigma a eps delta q.2 f0 g := by
      intro g hg hp
      have hgfar : (c / 2 - 1) * delta ≤ l2Dist μ g f0 :=
        (Finset.mem_filter.mp hg).2
      have hdistpos : 0 < l2Dist μ g f0 := lt_of_lt_of_le hCdelta_pos hgfar
      have hmut :=
        trimmed_mean_mutual_exclusion_bbf8e170 p chi μ g f0 L sigma a eps delta n
          hn_pos hn_even q.2 hzeta_pos hzeta_lt hdistpos
      exact hmut ⟨hdom_T g hg, hp.2⟩
    have hempty :
        admissibleCompetitors μ L sigma a c eps delta q.2 f0 S = ∅ := by
      ext h
      simp
      intro hh
      simp only [admissibleCompetitors, Finset.mem_filter] at hh
      rcases hh with ⟨hhS, hpair, hdistC⟩
      by_cases hhT : h ∈ T
      · exact (hnotrev_T h hhT) hpair
      · have hnotfar : ¬ (c / 2 - 1) * delta ≤ l2Dist μ h f0 := by
          intro hfar
          exact hhT (Finset.mem_filter.mpr ⟨hhS, hfar⟩)
        have hlt : l2Dist μ h f0 < (c / 2 - 1) * delta := lt_of_not_ge hnotfar
        have hge : (c / 2 - 1) * delta ≤ l2Dist μ h f0 := by
          rw [hl2_symm f0 h] at hdistC
          exact hdistC
        linarith
    have hdisc_f0 : discrepancy μ L sigma a c eps delta q.2 f0 S = 0 := by
      simp [discrepancy, hempty]
    have hsel_le :
        discrepancy μ L sigma a c eps delta q.2 (sel q.2) S ≤
          discrepancy μ L sigma a c eps delta q.2 f0 S :=
      hselmin q.2 f0 hf0S
    have hsel_nonneg := hdisc_nonneg q.2 (sel q.2)
    have hselzero : discrepancy μ L sigma a c eps delta q.2 (sel q.2) S = 0 := by
      linarith
    exact hselzero
  have hl2_eq_eLpNorm : ∀ f g : Func p chi, MemLp f 2 μ → MemLp g 2 μ →
      l2Dist μ f g = (eLpNorm (fun x : Covariate p chi => f x - g x) 2 μ).toReal := by
    intro f g _hf _hg
    have hlin :
        (∫⁻ x : Covariate p chi, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂μ) =
        ∫⁻ x : Covariate p chi, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [Real.rpow_two, sq_abs]
    unfold l2Dist
    rw [eLpNorm_eq_lintegral_rpow_enorm
      (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
    rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
    rw [hlin]
    rw [← ENNReal.toReal_rpow]
    rw [← Real.sqrt_eq_rpow]
  have hl2_triangle : ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F,
      l2Dist μ f h ≤ l2Dist μ f g + l2Dist μ g h := by
    intro f hfF g hgF h hhF
    have hmemf : MemLp f 2 μ := (hFmeas f hfF).2
    have hmemg : MemLp g 2 μ := (hFmeas g hgF).2
    have hmemh : MemLp h 2 μ := (hFmeas h hhF).2
    let f1 : Covariate p chi → ℝ := fun x => f x - g x
    let f2 : Covariate p chi → ℝ := fun x => g x - h x
    have hae1 : AEStronglyMeasurable f1 μ :=
      (hmemf.aestronglyMeasurable).sub (hmemg.aestronglyMeasurable)
    have hae2 : AEStronglyMeasurable f2 μ :=
      (hmemg.aestronglyMeasurable).sub (hmemh.aestronglyMeasurable)
    have h1_ne : eLpNorm f1 2 μ ≠ ⊤ := by
      have hle := eLpNorm_sub_le hmemf.aestronglyMeasurable
        hmemg.aestronglyMeasurable (by norm_num : (1 : ENNReal) ≤ 2)
      have hsum_ne : eLpNorm f 2 μ + eLpNorm g 2 μ ≠ ⊤ := by
        exact ENNReal.add_ne_top.mpr ⟨hmemf.eLpNorm_ne_top, hmemg.eLpNorm_ne_top⟩
      exact ne_top_of_le_ne_top hsum_ne hle
    have h2_ne : eLpNorm f2 2 μ ≠ ⊤ := by
      have hle := eLpNorm_sub_le hmemg.aestronglyMeasurable
        hmemh.aestronglyMeasurable (by norm_num : (1 : ENNReal) ≤ 2)
      have hsum_ne : eLpNorm g 2 μ + eLpNorm h 2 μ ≠ ⊤ := by
        exact ENNReal.add_ne_top.mpr ⟨hmemg.eLpNorm_ne_top, hmemh.eLpNorm_ne_top⟩
      exact ne_top_of_le_ne_top hsum_ne hle
    have hadd_le := eLpNorm_add_le hae1 hae2 (by norm_num : (1 : ENNReal) ≤ 2)
    have hfun_add : f1 + f2 = (fun x : Covariate p chi => f x - h x) := by
      funext x
      show (f1 x + f2 x) = f x - h x
      dsimp only [f1, f2]
      ring
    rw [hfun_add] at hadd_le
    have hsum_ne : eLpNorm f1 2 μ + eLpNorm f2 2 μ ≠ ⊤ := by
      exact ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩
    have hreal := ENNReal.toReal_mono hsum_ne hadd_le
    rw [ENNReal.toReal_add h1_ne h2_ne] at hreal
    rw [hl2_eq_eLpNorm f h hmemf hmemh,
      hl2_eq_eLpNorm f g hmemf hmemg,
      hl2_eq_eLpNorm g h hmemg hmemh]
    exact hreal
  have hbad_subset :
      {q : ObsSample p chi n × ObsSample p chi n |
        (c / 2 - 1 + 1) * delta ≤ l2Dist μ (sel q.2) fstar} ⊆ E := by
    intro q hbad
    change (c / 2 - 1 + 1) * delta ≤ l2Dist μ (sel q.2) fstar at hbad
    by_contra hqnot
    have hselF : sel q.2 ∈ F := hSF (hselmem q.2)
    have htri := hl2_triangle (sel q.2) hselF f0 hf0F fstar hfstarF
    have hbad' : (c / 2 - 1) * delta + delta ≤
        l2Dist μ (sel q.2) fstar := by
      have heq : (c / 2 - 1 + 1) * delta = (c / 2 - 1) * delta + delta := by ring
      linarith
    have hfar_sel : (c / 2 - 1) * delta ≤ l2Dist μ (sel q.2) f0 := by
      linarith
    have hselT : sel q.2 ∈ T := by
      exact Finset.mem_filter.mpr ⟨hselmem q.2, hfar_sel⟩
    have hdom_sel : 0 < trimmedMean μ L sigma a eps n delta q.2 (sel q.2) f0 := by
      by_contra hnot
      have hle : trimmedMean μ L sigma a eps n delta q.2 (sel q.2) f0 ≤ 0 :=
        le_of_not_gt hnot
      have hmemE : q ∈ E := by
        dsimp only [E]
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
        exact ⟨sel q.2, hselT, hle⟩
      exact hqnot hmemE
    have hpair_sel : pairwiseDominates μ L sigma a eps delta q.2 (sel q.2) f0 := by
      refine ⟨lt_of_lt_of_le hCdelta_pos hfar_sel, hdom_sel⟩
    let A : Finset (Func p chi) :=
      admissibleCompetitors μ L sigma a c eps delta q.2 (sel q.2) S
    have hf0_A : f0 ∈ A := by
      simp only [A, admissibleCompetitors, Finset.mem_filter]
      exact ⟨hf0S, hpair_sel, hfar_sel⟩
    have hAne : A.Nonempty := ⟨f0, hf0_A⟩
    have hbdd : BddAbove ((fun g : Func p chi => l2Dist μ (sel q.2) g) '' (A : Set (Func p chi))) := by
      have hb_fin : BddAbove
          (↑(A.image (fun g : Func p chi => l2Dist μ (sel q.2) g)) : Set ℝ) :=
        Finset.bddAbove _
      simpa [Finset.coe_image] using hb_fin
    have hmem_img : l2Dist μ (sel q.2) f0 ∈
        (fun g : Func p chi => l2Dist μ (sel q.2) g) '' (A : Set (Func p chi)) := by
      exact ⟨f0, by simpa using hf0_A, rfl⟩
    have hle_sup : l2Dist μ (sel q.2) f0 ≤
        sSup ((fun g : Func p chi => l2Dist μ (sel q.2) g) '' (A : Set (Func p chi))) :=
      le_csSup hbdd hmem_img
    have hdisc_eq :
        discrepancy μ L sigma a c eps delta q.2 (sel q.2) S =
          sSup ((fun g : Func p chi => l2Dist μ (sel q.2) g) '' (A : Set (Func p chi))) := by
      unfold discrepancy
      dsimp only
      rw [dif_pos hAne]
    have hdisc_pos : 0 < discrepancy μ L sigma a c eps delta q.2 (sel q.2) S := by
      rw [hdisc_eq]
      exact lt_of_lt_of_le hCdelta_pos (le_trans hfar_sel hle_sup)
    have hdisc_zero := hdisc_sel_zero_of_not_mem q hqnot
    linarith
  have hQE_ne_top : Q E ≠ ⊤ := by
    have hQprob : IsProbabilityMeasure Q := hQ.1
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← measure_univ (μ := Q)]
    exact measure_mono (Set.subset_univ E)
  calc Q.real {q : ObsSample p chi n × ObsSample p chi n |
        (c / 2 - 1 + 1) * delta ≤ l2Dist μ (sel q.2) fstar}
      ≤ Q.real E := MeasureTheory.measureReal_mono hbad_subset hQE_ne_top
    _ ≤ 4 * (M : ℝ) * Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) := hUnion
  /- @proof-region region.root.b471448eb54d end -/

end

