import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1422229596_0d94180f_fec77d99
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3420828146_2cdef432_4927278c
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_701280754_e26d8da7_bd15513f

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_measure_density_identity_2c125a3b : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1) (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀))),
    ∃ δ_A : ℝ, 0 < δ_A ∧
      ∀ (φ : ℝ → ℝ), Measurable φ →
        (∃ M : ℝ, ∀ y : ℝ, |φ y| ≤ M) →
        (∀ y : ℝ, y ∉ Set.Ioo (x - δ_A) (x + δ_A) → φ y = 0) →
        ∫ y, φ y ∂ν = ∫ y, φ y * densityAt ν y ∂volume := by
  /- @proof-region region.target-node.session.6e016b7e1c107f02 begin -/
  intro ν _ p hp x hx_support hF_cont hf_pos h_support_smooth
  rcases h_support_smooth with ⟨δ₀, hδ₀pos, hOrd, hContDiff⟩
  obtain ⟨ε, hεpos, hAtoms, hIntAll⟩ :=
    local_interval_mass_all_support_positions_0d94180f
      ν p hp x hx_support hF_cont δ₀ hδ₀pos hOrd hContDiff
  obtain ⟨δ, hδpos, hδle, hreg, hcont, hIntInt⟩ :=
    local_cdf_derivative_interval_mass_2cdef432
      ν p hp x hx_support hF_cont δ₀ hδ₀pos hOrd hContDiff
  obtain ⟨ρ, hρpos, hzeroS, hmeasρ, haenonneg, hlinteg, hintegrable⟩ :=
    density_at_local_measurability_integrability_e26d8da7
      ν p hp x hx_support hF_cont ⟨δ₀, hδ₀pos, hOrd, hContDiff⟩
  let m : ℝ := min δ (min ε ρ)
  have hmpos : 0 < m := lt_min hδpos (lt_min hεpos hρpos)
  let δA : ℝ := m / 2
  have hδApos : 0 < δA := half_pos hmpos
  have hδA_lt_m : δA < m := half_lt_self hmpos
  have hδA_lt_δ : δA < δ :=
    lt_of_lt_of_le hδA_lt_m (min_le_left δ (min ε ρ))
  have hδA_lt_ε : δA < ε :=
    lt_of_lt_of_le hδA_lt_m
      (le_trans (min_le_right δ (min ε ρ)) (min_le_left ε ρ))
  have hδA_lt_ρ : δA < ρ :=
    lt_of_lt_of_le hδA_lt_m
      (le_trans (min_le_right δ (min ε ρ)) (min_le_right ε ρ))
  refine ⟨δA, hδApos, ?_⟩
  intro φ hφ_meas hb hφ_zero
  rcases hb with ⟨M, hM⟩
  let L : ℝ := x - δA
  let R : ℝ := x + δA
  let J : Set ℝ := Set.Ioo L R
  let g : ℝ → ENNReal :=
    Set.indicator J (fun y => ENNReal.ofReal (densityAt ν y))
  have hmeasure : ν.restrict J = volume.withDensity g := by
    refine MeasureTheory.Measure.ext_of_Ioc (ν.restrict J) (volume.withDensity g) ?_
    intro a b hab
    set a' : ℝ := max a L
    set b' : ℝ := min b R
    by_cases hlt : a' < b'
    · have h_inter : Set.Ioc a b ∩ J = Set.Ioc a' b' ∩ J := by
        ext y
        constructor
        · rintro ⟨⟨hay, hyb⟩, hyJ⟩
          rcases hyJ with ⟨hLy, hyR⟩
          refine ⟨⟨?_, ?_⟩, ⟨hLy, hyR⟩⟩
          · exact max_lt hay hLy
          · exact le_min hyb (le_of_lt hyR)
        · rintro ⟨⟨hay', hyb'⟩, hyJ⟩
          refine ⟨⟨?_, ?_⟩, hyJ⟩
          · exact lt_of_le_of_lt (le_max_left a L) hay'
          · exact le_trans hyb' (min_le_left b R)
      have ha'L : L ≤ a' := le_max_right a L
      have hb'R : b' ≤ R := min_le_right b R
      have h_rem_sub : (Set.Ioc a' b') \ J ⊆ {R} := by
        intro y hy
        rcases hy with ⟨⟨ha'y, hyb'⟩, hynotJ⟩
        have hyL : L < y := lt_of_le_of_lt ha'L ha'y
        have hyRle : y ≤ R := le_trans hyb' hb'R
        by_contra hyne
        have hyRlt : y < R := lt_of_le_of_ne hyRle hyne
        exact hynotJ ⟨hyL, hyRlt⟩
      have hdiff0 : ν ((Set.Ioc a' b') \ J) = 0 := by
        apply le_antisymm ?_ (zero_le _)
        calc
          ν ((Set.Ioc a' b') \ J) ≤ ν ({R} : Set ℝ) := measure_mono h_rem_sub
          _ = 0 := hAtoms R
      have h_left : (ν.restrict J) (Set.Ioc a b) = ν (Set.Ioc a' b') := by
        rw [Measure.restrict_apply' (s := J) (t := Set.Ioc a b) measurableSet_Ioo, h_inter]
        apply le_antisymm
        · exact measure_mono Set.inter_subset_left
        · have hcover : Set.Ioc a' b' ⊆
              (Set.Ioc a' b' ∩ J) ∪ ((Set.Ioc a' b') \ J) := by
            intro y hy
            by_cases hyJ : y ∈ J
            · exact Set.mem_union_left _ ⟨hy, hyJ⟩
            · exact Set.mem_union_right _ ⟨hy, hyJ⟩
          calc
            ν (Set.Ioc a' b') ≤
                ν ((Set.Ioc a' b' ∩ J) ∪ ((Set.Ioc a' b') \ J)) :=
              measure_mono hcover
            _ ≤ ν (Set.Ioc a' b' ∩ J) + ν ((Set.Ioc a' b') \ J) :=
              measure_union_le _ _
            _ = ν (Set.Ioc a' b' ∩ J) := by
              rw [hdiff0]
              simp
      have h_compare : (volume.withDensity g) (Set.Ioc a' b') = ν (Set.Ioc a' b') := by
        let I : Set ℝ := Set.Ioc a' b'
        have hI_meas : MeasurableSet I := measurableSet_Ioc
        have hI_sub_big : I ⊆ Set.Ioo (x - ρ) (x + ρ) := by
          intro y hy
          rcases hy with ⟨ha'y, hyb'⟩
          have hyL : L < y := lt_of_le_of_lt ha'L ha'y
          have hyRle : y ≤ R := le_trans hyb' hb'R
          constructor <;> linarith [hyL, hyRle, hδA_lt_ρ]
        have hbig_meas : MeasurableSet (Set.Ioo (x - ρ) (x + ρ)) :=
          measurableSet_Ioo
        have ha'ε : x - ε ≤ a' := by
          have hx : x - ε < L := by
            dsimp [L]
            linarith [hδA_lt_ε]
          exact le_of_lt (lt_of_lt_of_le hx ha'L)
        have hb'ε : b' ≤ x + ε := by
          have hx : R < x + ε := by
            dsimp [R]
            linarith [hδA_lt_ε]
          exact le_trans hb'R (le_of_lt hx)
        have hreal0 := hIntAll a' b' ha'ε hlt hb'ε
        have hindS :
            Set.indicator (MeasureTheory.Measure.support ν) (densityAt ν) =
              densityAt ν := by
          funext y
          by_cases hy : y ∈ MeasureTheory.Measure.support ν
          · simp [Set.indicator_of_mem, hy]
          · simp [Set.indicator_of_notMem, hy, hzeroS y hy]
        rw [hindS] at hreal0
        rw [intervalIntegral.integral_of_le (le_of_lt hlt)] at hreal0
        change (ν I).toReal = ∫ y in I, densityAt ν y ∂volume at hreal0
        have hμ2 : (volume.withDensity g) I =
            ∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume := by
          rw [MeasureTheory.withDensity_apply _ hI_meas]
          dsimp [g]
          rw [MeasureTheory.setLIntegral_indicator (s := J) (t := I)
            measurableSet_Ioo]
          have hae_notR : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ R := by
            rw [MeasureTheory.ae_iff]
            simpa using (Real.volume_singleton (a := R))
          have hset_ae :
              (fun y : ℝ => y ∈ J ∩ I) =ᶠ[ae (volume : Measure ℝ)]
                (fun y : ℝ => y ∈ I) := by
            filter_upwards [hae_notR] with y hyR
            apply propext
            constructor
            · intro hy
              exact hy.2
            · intro hyI
              refine ⟨?_, hyI⟩
              rcases hyI with ⟨ha'y, hyb'⟩
              have hyL : L < y := lt_of_le_of_lt ha'L ha'y
              have hyRle : y ≤ R := le_trans hyb' hb'R
              have hyRlt : y < R := lt_of_le_of_ne hyRle hyR
              exact ⟨hyL, hyRlt⟩
          exact MeasureTheory.setLIntegral_congr hset_ae
        have hnon_I : ∀ᵐ y ∂(volume.restrict I), 0 ≤ densityAt ν y := by
          rw [MeasureTheory.ae_restrict_iff' hI_meas]
          filter_upwards [haenonneg] with y hnon hyI
          exact hnon (hI_sub_big hyI)
        have hAE_I : AEStronglyMeasurable (densityAt ν) (volume.restrict I) := by
          have hAE_big : AEStronglyMeasurable (densityAt ν)
              (volume.restrict (Set.Ioo (x - ρ) (x + ρ))) :=
            hintegrable.aestronglyMeasurable
          have h := hAE_big.restrict (s := I)
          simpa [MeasureTheory.Measure.restrict_restrict hI_meas,
            Set.inter_eq_left.mpr hI_sub_big] using h
        have hlint_le :
            ∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume ≤
              ∫⁻ y in Set.Ioo (x - ρ) (x + ρ),
                ENNReal.ofReal (densityAt ν y) ∂volume := by
          let H : ℝ → ENNReal := fun y => ENNReal.ofReal (densityAt ν y)
          calc
            ∫⁻ y in I, H y ∂volume = ∫⁻ y, I.indicator H y ∂volume := by
              rw [MeasureTheory.lintegral_indicator hI_meas]
            _ ≤ ∫⁻ y, (Set.Ioo (x - ρ) (x + ρ)).indicator H y ∂volume := by
              apply lintegral_mono
              intro y
              by_cases hy : y ∈ I
              · have hybig := hI_sub_big hy
                simp [Set.indicator_of_mem, hy, hybig]
              · simp [Set.indicator_of_notMem, hy]
            _ = ∫⁻ y in Set.Ioo (x - ρ) (x + ρ), H y ∂volume := by
              rw [MeasureTheory.lintegral_indicator hbig_meas]
        have hlint_I_fin :
            ∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume < ⊤ :=
          lt_of_le_of_lt hlint_le hlinteg
        have hint_eq : ∫ y in I, densityAt ν y ∂volume =
            (∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnon_I hAE_I
        have hofreal :
            ENNReal.ofReal (∫ y in I, densityAt ν y ∂volume) =
              ∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume := by
          rw [hint_eq, ENNReal.ofReal_toReal (ne_of_lt hlint_I_fin)]
        calc
          (volume.withDensity g) I =
              ∫⁻ y in I, ENNReal.ofReal (densityAt ν y) ∂volume := hμ2
          _ = ENNReal.ofReal (∫ y in I, densityAt ν y ∂volume) := hofreal.symm
          _ = ENNReal.ofReal ((ν I).toReal) := by rw [hreal0]
          _ = ν I := ENNReal.ofReal_toReal (measure_ne_top ν I)
      have h_right : (volume.withDensity g) (Set.Ioc a b) =
          (volume.withDensity g) (Set.Ioc a' b') := by
        rw [MeasureTheory.withDensity_apply _ measurableSet_Ioc,
          MeasureTheory.withDensity_apply _ measurableSet_Ioc]
        dsimp [g]
        rw [MeasureTheory.setLIntegral_indicator (s := J) (t := Set.Ioc a b)
              measurableSet_Ioo,
          MeasureTheory.setLIntegral_indicator (s := J) (t := Set.Ioc a' b')
              measurableSet_Ioo]
        rw [Set.inter_comm J (Set.Ioc a b), Set.inter_comm J (Set.Ioc a' b'), h_inter]
      rw [h_left, h_right, h_compare]
    · have hdisj : Set.Ioc a b ∩ J = ∅ := by
        ext y
        constructor
        · rintro ⟨⟨hay, hyb⟩, hyJ⟩
          rcases hyJ with ⟨hLy, hyR⟩
          have ha'y : a' < y := max_lt hay hLy
          have hyb' : y ≤ b' := le_min hyb (le_of_lt hyR)
          exact False.elim (hlt (lt_of_lt_of_le ha'y hyb'))
        · intro hy
          cases hy
      have hμ2zero : (volume.withDensity g) (Set.Ioc a b) = 0 := by
        rw [MeasureTheory.withDensity_apply _ measurableSet_Ioc]
        dsimp [g]
        rw [MeasureTheory.setLIntegral_indicator (s := J) (t := Set.Ioc a b)
          measurableSet_Ioo]
        have h_inter_empty : J ∩ Set.Ioc a b = ∅ := by
          rw [Set.inter_comm, hdisj]
        rw [h_inter_empty]
        simp
      rw [Measure.restrict_apply' (s := J) (t := Set.Ioc a b) measurableSet_Ioo,
        hdisj, hμ2zero]
      simp
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  have hJ_sub_big : J ⊆ Set.Ioo (x - ρ) (x + ρ) := by
    intro y hy
    change x - δA < y ∧ y < x + δA at hy
    constructor <;> linarith
  have hg_meas : Measurable g := by
    have h := hmeasρ.indicator hJ_meas
    convert h using 1
    funext y
    by_cases hyJ : y ∈ J
    · have hybig := hJ_sub_big hyJ
      simp [g, Set.indicator_of_mem, hyJ, hybig]
    · simp [g, Set.indicator_of_notMem, hyJ]
  have hg_lt : ∀ᵐ y ∂(volume : Measure ℝ), g y < ⊤ := by
    filter_upwards with y
    by_cases hy : y ∈ J <;> simp [g, Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hφ_ind : φ = Set.indicator J φ := by
    funext y
    by_cases hy : y ∈ J
    · simp [Set.indicator_of_mem, hy]
    · have hy' : y ∉ Set.Ioo (x - δA) (x + δA) := by simpa [J, L, R] using hy
      simp [Set.indicator_of_notMem, hy, hφ_zero y hy']
  have hmain : ∫ y, φ y ∂ν = ∫ y, φ y * densityAt ν y ∂volume := by
    calc
      ∫ y, φ y ∂ν = ∫ y, J.indicator φ y ∂ν := by
        exact congrArg (fun h : ℝ → ℝ => ∫ y, h y ∂ν) hφ_ind
      _ = ∫ y in J, φ y ∂ν := by
        exact MeasureTheory.integral_indicator hJ_meas
      _ = ∫ y, φ y ∂(volume.withDensity g) := by
        rw [← hmeasure]
      _ = ∫ y, (g y).toReal • φ y ∂volume := by
        exact integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt φ
      _ = ∫ y, φ y * densityAt ν y ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [haenonneg] with y hnon
        by_cases hy : y ∈ J
        · have hybig := hJ_sub_big hy
          have hd0 : 0 ≤ densityAt ν y := hnon hybig
          have hgy : g y = ENNReal.ofReal (densityAt ν y) := by
            simp [g, Set.indicator_of_mem, hy]
          rw [smul_eq_mul, hgy, ENNReal.toReal_ofReal hd0, mul_comm]
        · have hy' : y ∉ Set.Ioo (x - δA) (x + δA) := by simpa [J, L, R] using hy
          have hφy : φ y = 0 := hφ_zero y hy'
          have hgy : g y = 0 := by simp [g, Set.indicator_of_notMem, hy]
          simp [hgy, hφy]
  exact hmain
  /- @proof-region region.target-node.session.6e016b7e1c107f02 end -/

end Statlib.Imported

