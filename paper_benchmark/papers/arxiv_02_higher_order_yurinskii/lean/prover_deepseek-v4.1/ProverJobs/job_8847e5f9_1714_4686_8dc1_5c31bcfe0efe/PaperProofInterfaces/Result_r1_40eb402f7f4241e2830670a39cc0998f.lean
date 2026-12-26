import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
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
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

theorem paper_795f9eff809141f5add1d76d4aafeac7
    (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η σ : ℝ) (hη : 0 < η) (hσ : 0 < σ) :
    ContDiff ℝ ⊤ (smoothF A p η σ) ∧
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      multiPartialDeriv α (smoothF A p η σ) x =
        (σ ^ multiOrder α)⁻¹ *
          ∫ z, smoothG A p η (x + σ • z) * multiHermite α z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      |multiPartialDeriv α (smoothF A p η σ) x| ≤
        (σ ^ multiOrder α)⁻¹ * Real.sqrt (multiFact α)) ∧
    (∀ x : Fin d → ℝ,
      (1 - gaussianTail d p η σ) * indicatorOne A x ≤ smoothF A p η σ x ∧
      smoothF A p η σ x ≤
        gaussianTail d p η σ +
          (1 - gaussianTail d p η σ) * indicatorOne (strictEnlarge A p (3 * η)) x)
:= by
  /- @proof-region region.root.53c453e16d88 begin -/
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (gaussian_smoothing_derivative_identity_982b15d1 d hd A hA p hp η σ hη hσ).1
  · intro α x
    exact ((gaussian_smoothing_derivative_identity_982b15d1 d hd A hA p hp η σ hη hσ).2 α x).2
  · intro α x
    let μ : Measure (Fin d → ℝ) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
    haveI : IsProbabilityMeasure μ := by
      simpa [μ] using
        (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d)
    have hbase :=
      gaussian_smoothing_derivative_identity_982b15d1 d hd A hA p hp η σ hη hσ
    have hInt :
        Integrable
          (fun z : Fin d → ℝ =>
            smoothG A p η (x + σ • z) * multiHermite α z) μ :=
      (hbase.2 α x).1
    have hId := (hbase.2 α x).2
    have hsq := product_hermite_square_moment_9f5ba7e2 d hd α
    have hMem : MemLp (multiHermite α) (2 : ℝ≥0∞) μ := hsq.1
    have hsqInt :
        ∫ z, (multiHermite α z) ^ 2 ∂μ = multiFact α := hsq.2
    have hHmem :
        MemLp (fun z : Fin d → ℝ => |multiHermite α z|) (2 : ℝ≥0∞) μ := by
      simpa [Real.norm_eq_abs] using hMem.norm
    have hOneMem :
        MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using (memLp_const (μ := μ) (1 : ℝ))
    have hHolder :=
      MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
        (f := fun _ : Fin d → ℝ => (1 : ℝ))
        (g := fun z : Fin d → ℝ => |multiHermite α z|)
        Real.HolderConjugate.two_two
        (ae_of_all μ fun _ => by norm_num)
        (ae_of_all μ fun z => abs_nonneg _)
        hOneMem
        (by simpa using hHmem)
    have hSqrt :
        ∫ z, |multiHermite α z| ∂μ ≤ Real.sqrt (multiFact α) := by
      have hsquare :
          (∫ z, |multiHermite α z| ^ (2 : ℝ) ∂μ) = multiFact α := by
        rw [← hsqInt]
        congr 1
        ext z
        rw [Real.rpow_two, sq_abs]
      have hμuniv : μ.real Set.univ = 1 := by simp
      simpa [hsqInt, hμuniv, Real.sqrt_eq_rpow] using hHolder
    have hHInt : Integrable (fun z : Fin d → ℝ => |multiHermite α z|) μ :=
      hHmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞))
    have hgAbsLeOne :
        ∀ y : Fin d → ℝ, |smoothG A p η y| ≤ 1 := by
      intro y
      have hg0 : 0 ≤ smoothG A p η y := by
        unfold smoothG
        split_ifs
        · exact le_refl 0
        · exact le_max_right _ _
      have hg1 : smoothG A p η y ≤ 1 := by
        unfold smoothG
        split_ifs with htop
        · norm_num
        · refine max_le ?_ (by norm_num)
          have hnonneg :
              0 ≤ (setLpDist p (strictEnlarge A p η) y).toReal / η :=
            div_nonneg ENNReal.toReal_nonneg hη.le
          linarith
      rw [abs_of_nonneg hg0]
      exact hg1
    have hPoint :
        ∀ z : Fin d → ℝ,
          |smoothG A p η (x + σ • z) * multiHermite α z| ≤
            |multiHermite α z| := by
      intro z
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hgAbsLeOne _)
    have hMono :
        ∫ z, |smoothG A p η (x + σ • z) * multiHermite α z| ∂μ ≤
          ∫ z, |multiHermite α z| ∂μ :=
      integral_mono hInt.abs hHInt hPoint
    have hAbsInt :
        |∫ z, smoothG A p η (x + σ • z) * multiHermite α z ∂μ| ≤
          ∫ z, |smoothG A p η (x + σ • z) * multiHermite α z| ∂μ :=
      abs_integral_le_integral_abs
    have hIbound :
        |∫ z, smoothG A p η (x + σ • z) * multiHermite α z ∂μ| ≤
          Real.sqrt (multiFact α) :=
      le_trans hAbsInt (le_trans hMono hSqrt)
    have hpow : 0 < σ ^ multiOrder α := pow_pos hσ _
    calc
      |multiPartialDeriv α (smoothF A p η σ) x|
          = |(σ ^ multiOrder α)⁻¹ *
              ∫ z, smoothG A p η (x + σ • z) * multiHermite α z ∂μ| := by
            rw [hId]
      _ = (σ ^ multiOrder α)⁻¹ *
            |∫ z, smoothG A p η (x + σ • z) * multiHermite α z ∂μ| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpow.le)]
      _ ≤ (σ ^ multiOrder α)⁻¹ * Real.sqrt (multiFact α) :=
            mul_le_mul_of_nonneg_left hIbound (inv_nonneg.mpr hpow.le)
  · intro x
    let μ : Measure (Fin d → ℝ) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
    haveI : IsProbabilityMeasure μ := by
      simpa [μ] using
        (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d)
    let E : Set (Fin d → ℝ) := {z | η / σ < lpNorm p z}
    let B : Set (Fin d → ℝ) := strictEnlarge A p (3 * η)
    have hlp :=
      lp_norm_and_smoothing_kernel_properties_da481fd4
        d hd p hp (0 : Fin d → ℝ) (0 : Fin d → ℝ) (0 : ℝ) le_rfl A η hη
    rcases hlp with
      ⟨hcont, hnonneg, hzero, -, -, -, hgbounds, hg_one, hg_pos⟩
    have hEmeas : MeasurableSet E := by
      have hpre :=
        hcont.measurable
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (η / σ)))
      change MeasurableSet ((fun z : Fin d → ℝ => lpNorm p z) ⁻¹' Set.Ioi (η / σ))
      exact hpre
    have hsymm : ∀ u : Fin d → ℝ, lpNorm p (-u) = lpNorm p u := by
      intro u
      exact (lp_norm_and_smoothing_kernel_properties_da481fd4
        d hd p hp u (0 : Fin d → ℝ) (0 : ℝ) le_rfl A η hη).2.2.2.1
    have htri :
        ∀ u v : Fin d → ℝ,
          lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
      intro u v
      exact (lp_norm_and_smoothing_kernel_properties_da481fd4
        d hd p hp u v (0 : ℝ) le_rfl A η hη).2.2.2.2.1
    have hhomog :
        ∀ (c : ℝ) (hc : 0 ≤ c) (u : Fin d → ℝ),
          lpNorm p (c • u) = c * lpNorm p u := by
      intro c hc u
      exact (lp_norm_and_smoothing_kernel_properties_da481fd4
        d hd p hp u (0 : Fin d → ℝ) c hc A η hη).2.2.2.2.2.1
    have hbase :=
      gaussian_smoothing_derivative_identity_982b15d1 d hd A hA p hp η σ hη hσ
    have hHermiteZero :
        ∀ z : Fin d → ℝ, multiHermite (fun _ : Fin d => 0) z = 1 := by
      intro z
      simp [multiHermite, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval]
    have hGInt : Integrable (fun z : Fin d → ℝ => smoothG A p η (x + σ • z)) μ := by
      have h := (hbase.2 (fun _ : Fin d => 0) x).1
      simpa [hHermiteZero] using h
    have hnorm_smul_le :
        ∀ z : Fin d → ℝ, z ∉ E → lpNorm p (σ • z) ≤ η := by
      intro z hz
      have hle : lpNorm p z ≤ η / σ := le_of_not_gt hz
      rw [hhomog σ hσ.le z]
      calc
        σ * lpNorm p z ≤ σ * (η / σ) :=
          mul_le_mul_of_nonneg_left hle hσ.le
        _ = η := by field_simp [hσ.ne']
    have hConstInt : Integrable (fun _ : Fin d → ℝ => (1 : ℝ)) μ :=
      integrable_const (1 : ℝ)
    have hIndEInt : Integrable (indicatorOne E) μ := by
      unfold indicatorOne
      exact hConstInt.indicator hEmeas
    have hIndEcompInt : Integrable (indicatorOne Eᶜ) μ := by
      unfold indicatorOne
      exact hConstInt.indicator hEmeas.compl
    have hμuniv : μ.real Set.univ = 1 := by simp
    have hcompl : μ.real Eᶜ = 1 - μ.real E := by
      rw [measureReal_compl hEmeas, hμuniv]
    have htail : gaussianTail d p η σ = μ.real E := rfl
    have hIntIndE :
        ∫ z, indicatorOne E z ∂μ = μ.real E := by
      simpa [indicatorOne] using
        (integral_indicator_one (μ := μ) hEmeas)
    have hIntIndEcomp :
        ∫ z, indicatorOne Eᶜ z ∂μ = μ.real Eᶜ := by
      simpa [indicatorOne] using
        (integral_indicator_one (μ := μ) hEmeas.compl)
    constructor
    · by_cases hxA : x ∈ A
      · have hPoint :
            ∀ z : Fin d → ℝ,
              indicatorOne Eᶜ z ≤ smoothG A p η (x + σ • z) := by
          intro z
          by_cases hz : z ∈ E
          · have hz' : z ∉ Eᶜ := fun hcomp => hcomp hz
            rw [show indicatorOne Eᶜ z = 0 by simp [indicatorOne, hz']]
            exact (hgbounds (x + σ • z)).1
          · have hz' : z ∈ Eᶜ := hz
            have hnorm := hnorm_smul_le z hz
            have hsub : (x + σ • z) - x = σ • z := by abel
            have hg1 : smoothG A p η (x + σ • z) = 1 :=
              hg_one (x + σ • z) x hxA (by simpa [hsub] using hnorm)
            rw [show indicatorOne Eᶜ z = 1 by simp [indicatorOne, hz'], hg1]
        have hIntegralLe :
            ∫ z, indicatorOne Eᶜ z ∂μ ≤
              ∫ z, smoothG A p η (x + σ • z) ∂μ :=
          integral_mono hIndEcompInt hGInt hPoint
        have hxAind : indicatorOne A x = 1 := by simp [indicatorOne, hxA]
        calc
          (1 - gaussianTail d p η σ) * indicatorOne A x
              = 1 - μ.real E := by rw [htail, hxAind]; ring
          _ = μ.real Eᶜ := by rw [hcompl]
          _ = ∫ z, indicatorOne Eᶜ z ∂μ := hIntIndEcomp.symm
          _ ≤ ∫ z, smoothG A p η (x + σ • z) ∂μ := hIntegralLe
          _ = smoothF A p η σ x := rfl
      · have hxAind : indicatorOne A x = 0 := by simp [indicatorOne, hxA]
        have hNonnegIntegral :
            0 ≤ ∫ z, smoothG A p η (x + σ • z) ∂μ :=
          integral_nonneg fun z => (hgbounds (x + σ • z)).1
        calc
          (1 - gaussianTail d p η σ) * indicatorOne A x = 0 := by
            rw [hxAind]; ring
          _ ≤ ∫ z, smoothG A p η (x + σ • z) ∂μ := hNonnegIntegral
          _ = smoothF A p η σ x := rfl
    · by_cases hxB : x ∈ B
      · have hPoint : ∀ z : Fin d → ℝ, smoothG A p η (x + σ • z) ≤ 1 :=
          fun z => (hgbounds (x + σ • z)).2
        have hIntegralLe :
            ∫ z, smoothG A p η (x + σ • z) ∂μ ≤
              ∫ _ : Fin d → ℝ, (1 : ℝ) ∂μ :=
          integral_mono hGInt hConstInt hPoint
        have hOneInt :
            ∫ _ : Fin d → ℝ, (1 : ℝ) ∂μ = 1 := by
          rw [integral_const, hμuniv]
          simp
        have hUp : ∫ z, smoothG A p η (x + σ • z) ∂μ ≤ 1 := by
          simpa [hOneInt] using hIntegralLe
        have hxB1 : indicatorOne B x = 1 := by simp [indicatorOne, hxB]
        calc
          smoothF A p η σ x = ∫ z, smoothG A p η (x + σ • z) ∂μ := rfl
          _ ≤ 1 := hUp
          _ = gaussianTail d p η σ +
                (1 - gaussianTail d p η σ) *
                  indicatorOne (strictEnlarge A p (3 * η)) x := by
            simp [B, hxB1]
      · have hPoint :
            ∀ z : Fin d → ℝ,
              smoothG A p η (x + σ • z) ≤ indicatorOne E z := by
          intro z
          by_cases hz : z ∈ E
          · have hz1 : indicatorOne E z = 1 := by simp [indicatorOne, hz]
            rw [hz1]
            exact (hgbounds (x + σ • z)).2
          · have hgzero : smoothG A p η (x + σ • z) = 0 := by
              by_contra hne
              have hpos : 0 < smoothG A p η (x + σ • z) :=
                lt_of_le_of_ne (hgbounds (x + σ • z)).1 (Ne.symm hne)
              obtain ⟨a, haA, hda⟩ := hg_pos (x + σ • z) hpos
              have hnorm := hnorm_smul_le z hz
              have htriApp := htri ((x + σ • z) - a) (-(σ • z))
              have hsym : lpNorm p (-(σ • z)) = lpNorm p (σ • z) :=
                hsymm (σ • z)
              have hsum : ((x + σ • z) - a) + (-(σ • z)) = x - a := by abel
              have hlt : lpNorm p (x - a) < 3 * η := by
                have hleSum :
                    lpNorm p (x - a) ≤
                      lpNorm p ((x + σ • z) - a) +
                        lpNorm p (-(σ • z)) := by
                  simpa [hsum] using htriApp
                have hltSum :
                    lpNorm p ((x + σ • z) - a) +
                        lpNorm p (-(σ • z)) < 3 * η := by
                  have hstep :
                      lpNorm p ((x + σ • z) - a) +
                          lpNorm p (-(σ • z)) < 2 * η + η :=
                    add_lt_add_of_lt_of_le hda
                      (by simpa [hsym] using hnorm)
                  linarith
                exact lt_of_le_of_lt hleSum hltSum
              exact hxB ⟨a, haA, hlt⟩
            simp [hgzero, indicatorOne, hz]
        have hIntegralLe :
            ∫ z, smoothG A p η (x + σ • z) ∂μ ≤
              ∫ z, indicatorOne E z ∂μ :=
          integral_mono hGInt hIndEInt hPoint
        calc
          smoothF A p η σ x = ∫ z, smoothG A p η (x + σ • z) ∂μ := rfl
          _ ≤ ∫ z, indicatorOne E z ∂μ := hIntegralLe
          _ = μ.real E := hIntIndE
          _ = gaussianTail d p η σ +
                (1 - gaussianTail d p η σ) *
                  indicatorOne (strictEnlarge A p (3 * η)) x := by
            have hxB0 : indicatorOne B x = 0 := by simp [indicatorOne, hxB]
            rw [htail]
            simp [B, hxB0]
  /- @proof-region region.root.53c453e16d88 end -/

end Statlib.Imported

