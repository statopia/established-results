import Lean
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Vocabulary
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Base

namespace PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScoreA1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScoreA1))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1
open DecorrelatedScoreA1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScoreA1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScoreA1))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1

set_option autoImplicit false in
theorem gaussian_cdf_shift_on_event_fc934b40 : ∀ {X : Type*} [MeasurableSpace X] (mu : Measure X) [IsProbabilityMeasure mu]
    (Y Z : X → ℝ) (G : Set X) (q d : ℝ)
    (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hshift : ∀ x : X, x ∈ G → |Y x - Z x| ≤ q)
    (horacle : ∀ u : ℝ, |mu.real {x : X | Z x ≤ u} - normalCDF u| ≤ d),
    ∀ t : ℝ, |mu.real {x : X | Y x ≤ t} - normalCDF t| ≤
      d + q / Real.sqrt (2 * Real.pi) + mu.real (Gᶜ) := by
  /- @proof-region region.target-node.session.fe39fa51aec353bd begin -/
  intro X _ mu _ Y Z G q d hq hd hClose hOracle t
  have hInc (a b : ℝ) (hab : a ≤ b) :
      normalCDF b - normalCDF a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
    have hUnion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (hx | hx)
        · exact hx.trans hab
        · exact hx.2
      · intro hx
        by_cases h : x ≤ a
        · exact Or.inl h
        · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    have hDisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      exact (not_lt_of_ge hx) hy.1
    have hAdd := measureReal_union (μ := gaussianReal 0 1) hDisj measurableSet_Ioc
    rw [hUnion] at hAdd
    have hMass : (gaussianReal 0 1).real (Set.Ioc a b) ≤
        (b - a) / Real.sqrt (2 * Real.pi) := by
      have hPDF (x : ℝ) : gaussianPDF 0 1 x ≤
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [gaussianPDF_def, gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hExp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
          calc
            _ ≤ Real.exp 0 := by
              gcongr
              nlinarith [sq_nonneg x]
            _ = 1 := by simp
        gcongr
        calc
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by gcongr
          _ = _ := by rw [mul_one]
      have hBound : gaussianReal 0 1 (Set.Ioc a b) ≤
          ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (b - a) := by
        rw [gaussianReal_apply 0 (show (1 : ℝ≥0) ≠ 0 by norm_num)]
        calc
          _ ≤ ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ :=
            lintegral_mono hPDF
          _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]
      have hh := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hBound
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hh
      change (gaussianReal 0 1 (Set.Ioc a b)).toReal ≤ _
      simpa [div_eq_mul_inv, mul_comm] using hh
    unfold normalCDF
    rw [cdf_eq_real, cdf_eq_real, hAdd]
    linarith only [hMass]
  have hUp : {x : X | Y x ≤ t} ⊆ {x : X | Z x ≤ t + q} ∪ Gᶜ := by
    intro x hx
    by_cases hg : x ∈ G
    · left
      change Z x ≤ t + q
      change Y x ≤ t at hx
      have hc := (abs_le.mp (hClose x hg)).1
      linarith
    · exact Or.inr hg
  have hLo : {x : X | Z x ≤ t - q} ⊆ {x : X | Y x ≤ t} ∪ Gᶜ := by
    intro x hx
    by_cases hg : x ∈ G
    · left
      change Y x ≤ t
      change Z x ≤ t - q at hx
      have hc := (abs_le.mp (hClose x hg)).2
      linarith
    · exact Or.inr hg
  have hU := (measureReal_mono (μ := mu) hUp (measure_ne_top mu _)).trans
    (measureReal_union_le _ _)
  have hL := (measureReal_mono (μ := mu) hLo (measure_ne_top mu _)).trans
    (measureReal_union_le _ _)
  have hu := hInc t (t + q) (by linarith)
  have hl := hInc (t - q) t (by linarith)
  rw [show t + q - t = q by ring] at hu
  rw [show t - (t - q) = q by ring] at hl
  have hou := (abs_le.mp (hOracle (t + q))).2
  have hol := (abs_le.mp (hOracle (t - q))).1
  apply abs_le.mpr
  constructor <;> linarith
  /- @proof-region region.target-node.session.fe39fa51aec353bd end -/

end

end Statlib.Imported

