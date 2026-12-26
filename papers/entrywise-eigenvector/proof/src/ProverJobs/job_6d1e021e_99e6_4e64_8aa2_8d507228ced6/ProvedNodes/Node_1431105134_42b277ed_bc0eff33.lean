import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21
open Theorem21

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

set_option autoImplicit false in
theorem independent_random_row_tests_42b277ed : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (d gamma delta : ℝ) (hd : 0 < d) (hGamma : 0 < gamma)
    (hDelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (F : Fin n → Ω → Matrix (Fin 1) (Fin n) ℝ)
    (W : Fin n → Ω → Matrix (Fin n) (Fin r) ℝ)
    (hF : ∀ m : Fin n, Measurable (F m))
    (hW : ∀ m : Fin n, Measurable (W m))
    (hIndep : ∀ m : Fin n, IndepFun (F m) (W m) μ)
    (phi : ℝ → ℝ)
    (hPhiNonneg : Set.MapsTo phi (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    (hPhiMono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (hPhiZero : phi 0 = 0)
    (hPhiRatio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
    (hFixed : ∀ (m : Fin n) (V : Matrix (Fin n) (Fin r) ℝ), V ≠ 0 →
      1 - delta / (n : ℝ) ≤ μ.real {ω : Ω |
        rowNorm ((F m ω * V) (0 : Fin 1)) ≤ d * twoToInf V *
          phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
            (Real.sqrt (n : ℝ) * twoToInf V))}),
    let G : Set Ω := {ω : Ω | ∀ m : Fin n,
      rowNorm ((F m ω * W m ω) (0 : Fin 1)) ≤ d * phi gamma *
        max (twoToInf (W m ω))
          (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (W m ω) /
            (Real.sqrt (n : ℝ) * gamma))}
    MeasurableSet G ∧ 1 - delta ≤ μ.real G := by
  /- @proof-region region.target-node.session.634285e677752f62 begin -/
  intro Ω _ μ _ n r hn hr d gamma delta hd hGamma hDelta F W hF hW hIndep
    phi hPhiNonneg hPhiMono hPhiZero hPhiRatio hFixed
  let A := Matrix (Fin 1) (Fin n) ℝ
  let B := Matrix (Fin n) (Fin r) ℝ
  let Q : B → ℝ := Statlib.HighDim.MatrixAnalysis.frobeniusNorm
  let c : ℝ := Real.sqrt (n : ℝ)
  let T : B → ℝ := fun V => d * phi gamma * max (twoToInf V) (Q V / (c * gamma))
  let i₀ : Fin n := ⟨0, hn⟩
  letI : Nonempty (Fin n) := ⟨i₀⟩
  have hc : 0 < c := by
    apply Real.sqrt_pos.2
    exact_mod_cast hn
  have hp : 0 ≤ phi gamma := hPhiNonneg hGamma.le
  have hQ (V : B) : 0 ≤ Q V := by
    unfold Q Statlib.HighDim.MatrixAnalysis.frobeniusNorm
    positivity
  have hrow (v : Fin r → ℝ) : 0 ≤ rowNorm v := Real.sqrt_nonneg _
  have hR (V : B) (i : Fin n) : rowNorm (V i) ≤ twoToInf V :=
    Finite.le_ciSup (fun j : Fin n => rowNorm (V j)) i
  have hRnonneg (V : B) : 0 ≤ twoToInf V := (hrow (V i₀)).trans (hR V i₀)
  have hRpos (V : B) (hV : V ≠ 0) : 0 < twoToInf V := by
    by_contra! h
    apply hV
    ext i j
    have hz : rowNorm (V i) = 0 := le_antisymm ((hR V i).trans h) (hrow _)
    have hs : (∑ k : Fin r, V i k ^ 2) = 0 := by
      have he := Real.sq_sqrt (show 0 ≤ ∑ k : Fin r, V i k ^ 2 by positivity)
      change Real.sqrt (∑ k : Fin r, V i k ^ 2) = 0 at hz
      rw [hz] at he
      simpa using he.symm
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (V i k))).1 hs j (by simp)
    change V i j = 0
    nlinarith
  have hT (V : B) : 0 ≤ T V := by
    exact mul_nonneg (mul_nonneg hd.le hp) ((hRnonneg V).trans (le_max_left _ _))
  have hcompare (V : B) (hV : V ≠ 0) :
      d * twoToInf V * phi (Q V / (c * twoToInf V)) ≤ T V := by
    let R := twoToInf V
    let a := Q V / (c * R)
    have hR' : 0 < R := hRpos V hV
    have ha : 0 ≤ a := div_nonneg (hQ V) (mul_nonneg hc.le hR'.le)
    change d * R * phi a ≤ d * phi gamma * max R (Q V / (c * gamma))
    by_cases h : a ≤ gamma
    · have hh : phi a ≤ phi gamma := hPhiMono ha hGamma.le h
      calc
        d * R * phi a ≤ d * R * phi gamma := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = d * phi gamma * R := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hd.le hp)
    · have ha' : 0 < a := hGamma.trans (lt_of_not_ge h)
      have hh : phi a / a ≤ phi gamma / gamma := hPhiRatio hGamma ha' (le_of_lt (lt_of_not_ge h))
      have hh' : phi a ≤ phi gamma / gamma * a := (div_le_iff₀ ha').1 hh
      calc
        d * R * phi a ≤ d * R * (phi gamma / gamma * a) :=
          mul_le_mul_of_nonneg_left hh' (by positivity)
        _ = d * phi gamma * (Q V / (c * gamma)) := by
          dsimp only [a]
          field_simp [hGamma.ne', hc.ne', hR'.ne']
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hd.le hp)
  have hsection (m : Fin n) (V : B) :
      1 - delta / (n : ℝ) ≤ μ.real {ω : Ω | rowNorm ((F m ω * V) 0) ≤ T V} := by
    by_cases hV : V = 0
    · subst V
      have he : {ω : Ω | rowNorm ((F m ω * (0 : B)) 0) ≤ T 0} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        change rowNorm ((F m ω * (0 : Matrix (Fin n) (Fin r) ℝ)) 0) ≤ T 0
        have hz : rowNorm ((0 : Matrix (Fin 1) (Fin r) ℝ) 0) = 0 := by
          simp [rowNorm]
        rw [Matrix.mul_zero, hz]
        exact hT 0
      rw [he]
      have hdn : 0 ≤ delta / (n : ℝ) := div_nonneg hDelta.1.le (by positivity)
      simpa using (show 1 - delta / (n : ℝ) ≤ 1 by linarith)
    · refine (hFixed m V hV).trans (measureReal_mono ?_)
      intro ω hω
      exact hω.trans (hcompare V hV)
  let S : Set (A × B) := {p | T p.2 < rowNorm ((p.1 * p.2) 0)}
  have hMS : MeasurableSet S := by
    have hMR : Measurable (fun V : B => twoToInf V) := by
      change Measurable (fun V : B => ⨆ i : Fin n, rowNorm (V i))
      apply Measurable.iSup
      intro i
      apply Continuous.measurable
      unfold rowNorm
      fun_prop
    have hMQ : Measurable Q := by
      apply Continuous.measurable
      unfold Q Statlib.HighDim.MatrixAnalysis.frobeniusNorm
      fun_prop
    have hMT : Measurable T := by
      unfold T
      fun_prop
    have hML : Measurable (fun p : A × B => rowNorm ((p.1 * p.2) 0)) := by
      change Measurable (fun p : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ =>
        rowNorm ((p.1 * p.2) 0))
      apply Continuous.measurable
      unfold rowNorm
      simp only [Matrix.mul_apply]
      fun_prop
    exact measurableSet_lt (hMT.comp measurable_snd) hML
  let J (m : Fin n) (ω : Ω) : A × B := (F m ω, W m ω)
  have hJ (m : Fin n) : Measurable (J m) := (hF m).prodMk (hW m)
  let E (m : Fin n) : Set Ω := J m ⁻¹' S
  have hME (m : Fin n) : MeasurableSet (E m) := hMS.preimage (hJ m)
  let q : ℝ := delta / (n : ℝ)
  have hq : 0 ≤ q := div_nonneg hDelta.1.le (by positivity)
  have hbad (m : Fin n) (V : B) :
      μ {ω : Ω | T V < rowNorm ((F m ω * V) 0)} ≤ ENNReal.ofReal q := by
    let D : Set Ω := {ω : Ω | T V < rowNorm ((F m ω * V) 0)}
    have hm : Measurable (fun ω : Ω => (F m ω, V) : Ω → A × B) := by fun_prop
    have hMD : MeasurableSet D := hMS.preimage hm
    have hDc : Dᶜ = {ω : Ω | rowNorm ((F m ω * V) 0) ≤ T V} := by
      ext ω
      change (¬ T V < rowNorm ((F m ω * V) 0)) ↔ _
      simp
    have hs := hsection m V
    rw [← hDc, measureReal_compl hMD] at hs
    have h1 : μ.real Set.univ = 1 := by simp
    rw [h1] at hs
    apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hq).2
    change μ.real D ≤ q
    change 1 - q ≤ 1 - μ.real D at hs
    linarith
  have hE (m : Fin n) : μ (E m) ≤ ENNReal.ofReal q := by
    let ν : Measure A := Measure.map (F m) μ
    let η : Measure B := Measure.map (W m) μ
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hF m).aemeasurable
    letI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map (hW m).aemeasurable
    have hmap : Measure.map (J m) μ = ν.prod η :=
      (indepFun_iff_map_prod_eq_prod_map_map (hF m).aemeasurable (hW m).aemeasurable).1 (hIndep m)
    have hpoint (V : B) : ν ((fun X : A => (X, V)) ⁻¹' S) ≤ ENNReal.ofReal q := by
      have hm : Measurable (fun X : A => (X, V)) := by fun_prop
      change (Measure.map (F m) μ) ((fun X : A => (X, V)) ⁻¹' S) ≤ ENNReal.ofReal q
      rw [Measure.map_apply (hF m) (hMS.preimage hm)]
      exact hbad m V
    change μ (J m ⁻¹' S) ≤ _
    rw [← Measure.map_apply (hJ m) hMS, hmap, Measure.prod_apply_symm hMS]
    calc
      (∫⁻ V : B, ν ((fun X : A => (X, V)) ⁻¹' S) ∂η) ≤
          ∫⁻ _ : B, ENNReal.ofReal q ∂η := lintegral_mono hpoint
      _ = ENNReal.ofReal q := by rw [lintegral_const]; simp
  let U : Set Ω := ⋃ m : Fin n, E m
  have hMU : MeasurableSet U := MeasurableSet.iUnion hME
  have hU : μ U ≤ ENNReal.ofReal delta := by
    have he : n • q = delta := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [nsmul_eq_mul]
      change (n : ℝ) * (delta / (n : ℝ)) = delta
      field_simp
    calc
      μ U ≤ ∑' m : Fin n, μ (E m) := measure_iUnion_le E
      _ = ∑ m : Fin n, μ (E m) := tsum_fintype _
      _ ≤ ∑ _ : Fin n, ENNReal.ofReal q := Finset.sum_le_sum fun m _ => hE m
      _ = ENNReal.ofReal delta := by
        calc
          (∑ _ : Fin n, ENNReal.ofReal q) = n • ENNReal.ofReal q := by simp
          _ = ENNReal.ofReal (n • q) := ENNReal.ofReal_nsmul.symm
          _ = ENNReal.ofReal delta := congrArg ENNReal.ofReal he
  change MeasurableSet {ω : Ω | ∀ m : Fin n, rowNorm ((F m ω * W m ω) 0) ≤ T (W m ω)} ∧
    1 - delta ≤ μ.real {ω : Ω | ∀ m : Fin n, rowNorm ((F m ω * W m ω) 0) ≤ T (W m ω)}
  have hg : {ω : Ω | ∀ m : Fin n, rowNorm ((F m ω * W m ω) 0) ≤ T (W m ω)} = Uᶜ := by
    ext ω
    simp only [U, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    change (∀ m : Fin n, rowNorm ((F m ω * W m ω) 0) ≤ T (W m ω)) ↔
      (∀ m : Fin n, ¬ T (W m ω) < rowNorm ((F m ω * W m ω) 0))
    simp
  rw [hg]
  refine ⟨hMU.compl, ?_⟩
  rw [measureReal_compl hMU]
  have h1 : μ.real Set.univ = 1 := by simp
  rw [h1]
  exact sub_le_sub_left ((ENNReal.le_ofReal_iff_toReal_le (by finiteness) hDelta.1.le).1 hU) 1
  /- @proof-region region.target-node.session.634285e677752f62 end -/

end Statlib.Imported

