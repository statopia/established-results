import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_d495b29104be40339950

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1
open PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem slepian_finite_law_transport_41e4ecf7 : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (X : Fin n → Ω → Support r) (G : ΩG → Support r)
    (hX : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun X P)
    (hMean : ∀ i : Fin n, (∫ omega, X i omega ∂P) = 0)
    (hBound : ∀ i : Fin n, ∀ᵐ omega ∂P, ∀ j : Fin (p + p),
      |∑ k : Fin r, signedNormal Gamma j k * EuclideanSpace.equiv (Fin r) ℝ (X i omega) k| ≤ delta)
    (hSecond : ∀ k l : Fin r,
      (∑ i : Fin n, ∫ omega, EuclideanSpace.equiv (Fin r) ℝ (X i omega) k *
        EuclideanSpace.equiv (Fin r) ℝ (X i omega) l ∂P) =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l)
    (hG : Measurable G)
    (hGMean : (∫ g, G g ∂Q) = 0)
    (hGaussian : IsGaussian (Measure.map G Q))
    (hCov : ∀ k l : Fin r,
      covariance (fun g => EuclideanSpace.equiv (Fin r) ℝ (G g) k)
        (fun g => EuclideanSpace.equiv (Fin r) ℝ (G g) l) Q =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l),
    let c : Support r → Fin r → ℝ := EuclideanSpace.equiv (Fin r) ℝ
    let U : Ω → (Fin n → Support r) := fun omega i => X i omega
    let μ := Measure.map U P
    let ν := Measure.map G Q
    let X' : Fin n → (Fin n → Support r) → Support r := fun i x => x i
    let G' : Support r → Support r := id
    let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
    let S' : (Fin n → Support r) → Support r := fun x => ∑ i : Fin n, X' i x
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ i : Fin n, Measurable (X' i)) ∧
      iIndepFun X' μ ∧
      (∀ i : Fin n, (∫ x, X' i x ∂μ) = 0) ∧
      (∀ i : Fin n, ∀ᵐ x ∂μ, ∀ j : Fin (p + p),
        |∑ k : Fin r, signedNormal Gamma j k * c (X' i x) k| ≤ delta) ∧
      (∀ k l : Fin r,
        (∑ i : Fin n, ∫ x, c (X' i x) k * c (X' i x) l ∂μ) =
          (1 : Matrix (Fin r) (Fin r) ℝ) k l) ∧
      Measurable G' ∧
      (∫ y, G' y ∂ν) = 0 ∧
      IsGaussian (Measure.map G' ν) ∧
      (∀ k l : Fin r,
        covariance (fun y => c (G' y) k) (fun y => c (G' y) l) ν =
          (1 : Matrix (Fin r) (Fin r) ℝ) k l) ∧
      (∫ omega, rectangleFaceNorm Gamma (c (S omega)) ∂P) =
        (∫ x, rectangleFaceNorm Gamma (c (S' x)) ∂μ) ∧
      (∫ g, rectangleFaceNorm Gamma (c (G g)) ∂Q) =
        (∫ y, rectangleFaceNorm Gamma (c (G' y)) ∂ν) ∧
      (∀ (v w : ℝ) (b : Fin (p + p) → ℝ),
        let a : Fin (2 * p) → ℝ := fun j => b (Fin.cast (two_mul p) j)
        let B := rectangleShiftedRegion Gamma a w \ rectangleShiftedRegion Gamma a (-w)
        let E : Set (Ω × ΩG) := {z | c (slepian X G v z) ∈ B}
        let E' : Set ((Fin n → Support r) × Support r) := {z | c (slepian X' G' v z) ∈ B}
        (P.prod Q) E = (μ.prod ν) E' ∧ (P.prod Q).real E = (μ.prod ν).real E') := by
  /- @proof-region region.target-node.session.3e12091cbdfec91a begin -/
  classical
  intro Ω ΩG _ _ P Q _ _ n p r delta Gamma X G hX hIndep hMean hBound hSecond hG hGMean hGaussian hCov
  dsimp only
  let U : Ω → Fin n → Support r := fun ω i => X i ω
  let μ := Measure.map U P
  let ν := Measure.map G Q
  let X' : Fin n → (Fin n → Support r) → Support r := fun i x => x i
  let c : Support r → Fin r → ℝ := EuclideanSpace.equiv (Fin r) ℝ
  have hU : Measurable U := by fun_prop
  have hXm (i : Fin n) : Measurable (X' i) := by fun_prop
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hU.aemeasurable
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hG.aemeasurable
  have hIndep' : iIndepFun X' μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S C hC
    have hsets (i : Fin n) (hi : i ∈ S) : MeasurableSet (X' i ⁻¹' C i) :=
      (hXm i) (hC i hi)
    have hInter : MeasurableSet (⋂ i ∈ S, X' i ⁻¹' C i) := by
      exact MeasurableSet.biInter S.countable_toSet hsets
    have hpull : U ⁻¹' (⋂ i ∈ S, X' i ⁻¹' C i) = ⋂ i ∈ S, X i ⁻¹' C i := by
      ext ω
      simp [U, X']
    change (Measure.map U P) _ = _
    rw [Measure.map_apply hU hInter, hpull,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIndep S hC]
    apply Finset.prod_congr rfl
    intro i hi
    exact (Measure.map_apply hU (hsets i hi)).symm
  have hc : Measurable c := (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable
  have hcoord (k : Fin r) : Measurable (fun z : Support r => c z k) :=
    (continuous_apply k).measurable.comp hc
  have hmulVec : Measurable (Matrix.mulVec Gamma) :=
    Gamma.mulVecLin.continuous_of_finiteDimensional.measurable
  have hnorm : Measurable (rectangleFaceNorm Gamma) := hmulVec.norm
  have hS' : Measurable (fun x => ∑ i : Fin n, X' i x) :=
    Finset.measurable_sum _ (fun i _ => hXm i)
  refine ⟨hμ, hν, hXm, hIndep', ?_, ?_, ?_, measurable_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (integral_map hU.aemeasurable (hXm i).aestronglyMeasurable).trans (hMean i)
  · intro i
    have henv : MeasurableSet {x | ∀ j : Fin (p + p),
        |∑ k : Fin r, signedNormal Gamma j k * c (X' i x) k| ≤ delta} := by
      rw [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      have hf : Measurable (fun x => ∑ k : Fin r, signedNormal Gamma j k * c (X' i x) k) :=
        Finset.measurable_sum _ (fun k _ => measurable_const.mul ((hcoord k).comp (hXm i)))
      exact measurableSet_le hf.abs measurable_const
    exact (ae_map_iff hU.aemeasurable henv).2 (hBound i)
  · intro k l
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hSecond k l)
    exact integral_map hU.aemeasurable
      (((hcoord k).comp (hXm i)).mul ((hcoord l).comp (hXm i))).aestronglyMeasurable
  · exact (integral_map hG.aemeasurable measurable_id.aestronglyMeasurable).trans hGMean
  · simpa only [Measure.map_id] using hGaussian
  · intro k l
    exact (covariance_map_fun (hcoord k).aestronglyMeasurable (hcoord l).aestronglyMeasurable
      hG.aemeasurable).trans (hCov k l)
  · exact (integral_map hU.aemeasurable (hnorm.comp (hc.comp hS')).aestronglyMeasurable).symm
  · exact (integral_map hG.aemeasurable (hnorm.comp hc).aestronglyMeasurable).symm
  · intro v w b
    let a : Fin (2 * p) → ℝ := fun j => b (Fin.cast (two_mul p) j)
    let B := rectangleShiftedRegion Gamma a w \ rectangleShiftedRegion Gamma a (-w)
    let E' : Set ((Fin n → Support r) × Support r) :=
      {z | c (slepian X' id v z) ∈ B}
    have hface (j : Fin (p + p)) : Measurable (fun x : Fin r → ℝ =>
        Fin.addCases (motive := fun _ : Fin (p + p) => ℝ)
          (fun i : Fin p => Matrix.mulVec Gamma x i)
          (fun i : Fin p => -(Matrix.mulVec Gamma x i)) j) := by
      induction j using Fin.addCases with
      | left i =>
        simpa only [Fin.addCases_left] using (continuous_apply i).measurable.comp hmulVec
      | right i =>
        simpa only [Fin.addCases_right] using ((continuous_apply i).measurable.comp hmulVec).neg
    have hshift (s : ℝ) : MeasurableSet (rectangleShiftedRegion Gamma a s) := by
      rw [rectangleShiftedRegion, Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le (hface (Fin.cast (two_mul p) j)) measurable_const
    have hB : MeasurableSet B := (hshift w).diff (hshift (-w))
    have hT : Measurable (slepian X' (id : Support r → Support r) v) :=
      ((hS'.comp measurable_fst).const_smul (Real.sqrt (1 - v))).add
        (measurable_snd.const_smul (Real.sqrt v))
    have hE' : MeasurableSet E' := hB.preimage (hc.comp hT)
    have heq : (P.prod Q) (Prod.map U G ⁻¹' E') = (μ.prod ν) E' :=
      calc
        _ = (Measure.map (Prod.map U G) (P.prod Q)) E' :=
          (Measure.map_apply (hU.prodMap hG) hE').symm
        _ = _ := by rw [← Measure.map_prod_map P Q hU hG]
    exact ⟨heq, congrArg ENNReal.toReal heq⟩
  /- @proof-region region.target-node.session.3e12091cbdfec91a end -/

end

end Statlib.Imported

