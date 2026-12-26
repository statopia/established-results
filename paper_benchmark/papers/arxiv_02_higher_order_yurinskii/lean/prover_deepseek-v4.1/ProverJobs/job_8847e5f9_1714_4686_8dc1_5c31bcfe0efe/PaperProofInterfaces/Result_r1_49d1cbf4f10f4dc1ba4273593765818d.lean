import Lean
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.ExternalNodes.Node_2c5dd415a90140b685a8
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.Vocabulary
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.ProvedNodes
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.Base

namespace PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology ENNReal

theorem paper_17b54b83acfd407fa0c9835f96a50b93.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 1 ≤ d)
    (Z : Ω → Fin d → ℝ) (hZ_meas : Measurable Z)
    (hZ_law : Measure.map Z μ =
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.real μ {ω : Ω | lpNorm p (Z ω) > phi d p t} ≤
      Real.exp (- t ^ 2 / 2)
:= by
  /- @proof-region region.root.8b18d5d326f4 begin -/
  let e := PiLp.uniformEquiv 2 (fun _ : Fin d => ℝ)
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hstd : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
      Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
    rfl
  have hIpsd : I.PosSemidef := by
    simpa [I] using (Matrix.PosSemidef.one : Matrix.PosSemidef (1 : Matrix (Fin d) (Fin d) ℝ))
  haveI : IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d
  have hid : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      (id : (Fin d → ℝ) → Fin d → ℝ) I := by
    have hc := Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
      (m := d) (by omega) I hIpsd
    simpa [I, Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.identity_canonicalGaussianVector d] using hc
  have hExpRaw :=
    PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported.paper_b12eb923834d421f94004dd8d5ed4298
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) d hd p hp I hIpsd
      (id : (Fin d → ℝ) → Fin d → ℝ) hid
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsqrt : Real.sqrt ((d : ℝ) ^ (2 / p.toReal)) = (d : ℝ) ^ (1 / p.toReal) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]
    congr 1
    ring
  have hExpBound : ∫ z, lpNorm p z ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ≤
      phi d p 0 := by
    simpa [I, phi, iSup_const, hsqrt, lpNorm,
      PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported.lpNorm,
      PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported.phiLpNormBound]
      using hExpRaw
  let Lreal : ℝ :=
    if p = ⊤ then 1 else if p < 2 then (d : ℝ) ^ (1 / p.toReal - 1 / 2) else 1
  have hLpos : 0 < Lreal := by
    simp only [Lreal]
    split_ifs
    · norm_num
    · exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) _
    · norm_num
  let L : NNReal := ⟨Lreal, le_of_lt hLpos⟩
  have hL : 0 < L := by
    simpa [L] using hLpos
  let fE : EuclideanSpace ℝ (Fin d) → ℝ := fun x => lpNorm p (e x)
  have hlip : LipschitzWith L fE := by
    have hIfL :
        (if p = ⊤ ∨ (2 : ℝ≥0∞) ≤ p then (1 : ℝ)
          else (d : ℝ) ^ ((1 : ℝ) / p.toReal - (1 : ℝ) / 2)) = Lreal := by
      simp only [Lreal]
      by_cases htop : p = ⊤
      · simp [htop]
      · by_cases hlt : p < 2
        · have hnot : ¬ (2 : ℝ≥0∞) ≤ p := not_le.mpr hlt
          simp [htop, hlt, hnot]
        · have hge : (2 : ℝ≥0∞) ≤ p := le_of_not_gt hlt
          simp [htop, hlt, hge]
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hcoord := lp_norm_euclidean_lipschitz_bound_455863e1 d hd p hp (e x) (e y)
    rw [hIfL] at hcoord
    have hcoord' :
        |lpNorm p (e x) - lpNorm p (e y)| ≤
          Lreal * Real.sqrt (∑ j : Fin d, ((e x) j - (e y) j) ^ (2 : ℕ)) := hcoord
    have hnorm : ‖x - y‖ =
        Real.sqrt (∑ j : Fin d, ((e x) j - (e y) j) ^ (2 : ℕ)) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      have hdiff : (x - y).ofLp j = (e x) j - (e y) j := by
        simp [e, PiLp.uniformEquiv, WithLp.equiv]
      rw [hdiff, Real.norm_eq_abs, sq_abs]
    rw [Real.dist_eq]
    change |fE x - fE y| ≤ Lreal * dist x y
    rw [dist_eq_norm, hnorm]
    simpa [fE] using hcoord'
  have hphi : phi d p t = phi d p 0 + Lreal * t := by
    simp [phi, Lreal]
    split_ifs <;> ring
  let Q : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.map e.symm (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
  have hLt : 0 ≤ Lreal * t := mul_nonneg (le_of_lt hLpos) ht
  have hConc :=
    ext_gaussian_concentration_inequality_for_lipschitz_4e38c0b2
      d fE L hL hlip (Lreal * t) hLt
  have hIntQ : ∫ y, fE y ∂Q =
      ∫ z, lpNorm p z ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    have hQstd : Q = Measure.map e.symm
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      simp [Q, hstd]
    calc
      ∫ y, fE y ∂Q
          = ∫ y, fE y ∂(Measure.map e.symm
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
                rw [hQstd]
      _ = ∫ z, fE (e.symm z) ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
            rw [MeasureTheory.integral_map
              (φ := (e.symm : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
              (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
              e.symm.continuous.measurable.aemeasurable
              (hlip.continuous.aestronglyMeasurable)]
      _ = ∫ z, lpNorm p z ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
            simp [fE]
  have hExpEq :
      Real.exp (- (Lreal * t) ^ 2 / (2 * (L : ℝ) ^ 2)) =
        Real.exp (- t ^ 2 / 2) := by
    have hLcoe : (L : ℝ) = Lreal := rfl
    rw [hLcoe]
    congr 1
    field_simp [ne_of_gt hLpos]
  have hConcExp :
      Q.real {x : EuclideanSpace ℝ (Fin d) |
          fE x ≥ (∫ y, fE y ∂Q) + Lreal * t} ≤ Real.exp (- t ^ 2 / 2) := by
    have hc := hConc
    rw [hIntQ] at hc
    rw [hExpEq] at hc
    simpa [Q, e, hIntQ] using hc
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω => e.symm (Z ω)
  have hg_meas : Measurable g := e.symm.continuous.measurable.comp hZ_meas
  have hg_law : Measure.map g μ = Q := by
    change Measure.map (e.symm ∘ Z) μ = Q
    rw [← MeasureTheory.Measure.map_map e.symm.continuous.measurable hZ_meas]
    rw [hZ_law, hstd]
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | fE x ≥ (∫ y, fE y ∂Q) + Lreal * t}
  have hA_meas : MeasurableSet A := by
    exact measurableSet_le measurable_const hlip.continuous.measurable
  have hpre : Q.real A = μ.real (g ⁻¹' A) := by
    rw [← hg_law]
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hg_meas hA_meas]
  have hsubset : {ω : Ω | lpNorm p (Z ω) > phi d p t} ⊆ g ⁻¹' A := by
    intro ω hω
    have hExpA : (∫ y, fE y ∂Q) ≤ phi d p 0 := by
      rw [hIntQ]
      exact hExpBound
    have hω' : fE (g ω) > phi d p 0 + Lreal * t := by
      simpa [fE, g, hphi] using hω
    change fE (g ω) ≥ (∫ y, fE y ∂Q) + Lreal * t
    linarith
  have hμle : μ.real {ω : Ω | lpNorm p (Z ω) > phi d p t} ≤ μ.real (g ⁻¹' A) := by
    exact MeasureTheory.measureReal_mono hsubset
  calc
    μ.real {ω : Ω | lpNorm p (Z ω) > phi d p t}
        ≤ μ.real (g ⁻¹' A) := hμle
    _ = Q.real A := hpre.symm
    _ ≤ Real.exp (- t ^ 2 / 2) := by simpa [A] using hConcExp
  /- @proof-region region.root.8b18d5d326f4 end -/

end Statlib.Imported

