import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base


namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem local_gaussian_sample_density_flatten_e0b60d07 : ∀ (d n : ℕ),
    ∃ e : MeasurableEquiv (Fin n → Vec d) (Vec (n * d)),
      ∀ (lower upper : ℝ), 0 < lower → lower ≤ upper →
        ∀ (m : Vec d) (A : Mat d), A ∈ covClass d lower upper →
          IsProbabilityMeasure (sampleLaw n m A) ∧
            ∃ f : Vec (n * d) → ENNReal,
              Measurable f ∧ (∀ y : Vec (n * d), 0 < f y) ∧
                Measure.map e (sampleLaw n m A) =
                  (volume : Measure (Vec (n * d))).withDensity f := by
  /- @proof-region region.target-node.session.9b6c1f858a47101e begin -/
  intro d n
  let r : (Fin n → Vec d) ≃ᵐ (Fin n → Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ => (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
  let c : ((Fin n × Fin d) → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) :=
    { toEquiv := Equiv.curry (Fin n) (Fin d) ℝ
      measurable_toFun := measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => measurable_pi_apply (i,j)))
      measurable_invFun := measurable_pi_lambda _ (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) }
  let k := MeasurableEquiv.piCongrLeft (fun _ : Fin (n * d) => ℝ) finProdFinEquiv
  let e := ((r.trans c.symm).trans k).trans (MeasurableEquiv.toLp 2 (Fin (n * d) → ℝ))
  refine ⟨e, ?_⟩
  intro lower upper hl _ m A hA
  have hPiAC {X : Type} [MeasurableSpace X] (μ ν : Measure X)
      [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (j : ℕ) :
      Measure.pi (fun _ : Fin j => μ) ≪ Measure.pi (fun _ : Fin j => ν) := by
    induction j with
    | zero =>
      let E := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit
      have hμ := (measurePreserving_pi_empty (fun _ : Fin 0 => μ)).symm E
      have hν := (measurePreserving_pi_empty (fun _ : Fin 0 => ν)).symm E
      rw [← hμ.map_eq, ← hν.map_eq]
    | succ j ih =>
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => X) 0
      have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0).symm E
      have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => ν) 0).symm E
      rw [← hμ.map_eq, ← hν.map_eq]
      exact (h.prod ih).map E.symm.measurable
  have hPD : A.PosDef := by
    change A.transpose = A ∧ _ at hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change A.conjTranspose = A
      calc
        A.conjTranspose = A.transpose := by
          ext i j
          change star (A j i) = A j i
          simp
        _ = A := hA.1
    · intro u hu
      let x : Vec d := WithLp.toLp 2 u
      have hx : x ≠ 0 := by
        intro h
        exact hu ((WithLp.ofLp_eq_zero 2).2 h)
      have hp := lt_of_lt_of_le (mul_pos hl (pow_pos (norm_pos_iff.mpr hx) 2)) (hA.2 x).1
      convert hp using 1
      simp [quadratic, x, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hRow : IsProbabilityMeasure (gaussianLaw m A) ∧
      (gaussianLaw m A ≪ (volume : Measure (Vec d))) ∧
      ((volume : Measure (Vec d)) ≪ gaussianLaw m A) := by
    have hsym : (1 / 2 : ℝ) • (A + A.transpose) = A := by
      have ht : A.transpose = A := hA.1
      rw [ht]
      ext i j
      change (1 / 2 : ℝ) * (A i j + A i j) = A i j
      ring
    unfold gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    let S := (1 / 2 : ℝ) • (A + A.transpose)
    have hS : S.PosDef := by
      change ((1 / 2 : ℝ) • (A + A.transpose)).PosDef
      rw [hsym]
      exact hPD
    rw [dif_pos hS.posSemidef]
    let B := hS.posSemidef.sqrt
    have hB : IsUnit B := by
      let U := hS.posSemidef.isHermitian.eigenvectorUnitary
      have hU : IsUnit (U : Mat d) := by
        exact ⟨⟨↑U, star (U : Mat d), Unitary.mul_star_self_of_mem U.property,
          Unitary.star_mul_self_of_mem U.property⟩, rfl⟩
      have hV : IsUnit (star (U : Mat d)) := by
        exact ⟨⟨star (U : Mat d), ↑U, Unitary.star_mul_self_of_mem U.property,
          Unitary.mul_star_self_of_mem U.property⟩, rfl⟩
      let a : Fin d → ℝ := RCLike.ofReal ∘ Real.sqrt ∘ hS.posSemidef.isHermitian.eigenvalues
      have ha : IsUnit (Matrix.diagonal a) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        have hi : 0 < hS.posSemidef.isHermitian.eigenvalues i := hS.eigenvalues_pos i
        simpa [a, Function.comp_def] using (Real.sqrt_pos.2 hi).ne'
      change IsUnit ((U : Mat d) * Matrix.diagonal a * star (U : Mat d))
      exact (hU.mul ha).mul hV
    have hF : Measurable (fun y : Fin d → ℝ => m.ofLp + B.mulVec y) :=
      (continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable
    let w := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    letI := Measure.isProbabilityMeasure_map (μ := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) hF.aemeasurable
    refine ⟨Measure.isProbabilityMeasure_map w.measurable.aemeasurable, ?_⟩
    let v : Measure (Fin d → ℝ) := volume
    obtain ⟨b, hb⟩ := hB
    let F : (Fin d → ℝ) → (Fin d → ℝ) := fun y => m.ofLp + B.mulVec y
    let G : (Fin d → ℝ) → (Fin d → ℝ) := fun y => (↑(b⁻¹) : Mat d).mulVec (y - m.ofLp)
    have hGF : G ∘ F = id := by
      funext y
      change (↑(b⁻¹) : Mat d).mulVec ((m.ofLp + B.mulVec y) - m.ofLp) = y
      rw [add_sub_cancel_left, Matrix.mulVec_mulVec, ← hb]
      simp [Matrix.one_mulVec]
    have hFG : F ∘ G = id := by
      funext y
      change m.ofLp + B.mulVec ((↑(b⁻¹) : Mat d).mulVec (y - m.ofLp)) = y
      rw [Matrix.mulVec_mulVec, ← hb]
      simp [Matrix.one_mulVec, sub_eq_add_neg, add_left_comm, add_comm]
    have hLin (u : (Mat d)ˣ) : Measure.QuasiMeasurePreserving
        (fun y => (↑u : Mat d).mulVec y) v v := by
      simpa only [Matrix.toLin'_apply] using
        (Measure.LinearMap.quasiMeasurePreserving v (Matrix.toLin' (↑u : Mat d)) (by
          rw [← LinearMap.det_toMatrix']
          have hh : LinearMap.toMatrix' (Matrix.toLin' (↑u : Mat d)) = ↑u := by
            exact (Matrix.toLin' (R := ℝ)).symm_apply_apply (↑u : Mat d)
          rw [hh]
          exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ⟨u, rfl⟩)))
    have hFq : Measure.QuasiMeasurePreserving F v v := by
      have h := (measurePreserving_add_left v m.ofLp).quasiMeasurePreserving.comp (hLin b)
      simpa only [F, ← hb, Function.comp_def] using h
    have hGq : Measure.QuasiMeasurePreserving G v v :=
      (hLin b⁻¹).comp (measurePreserving_sub_right v m.ofLp).quasiMeasurePreserving
    let γ := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    have hγ : γ ≪ v ∧ v ≪ γ := by
      have hpos : (1 : NNReal) ≠ 0 := one_ne_zero
      have h1 : ProbabilityTheory.gaussianReal 0 1 ≪ (volume : Measure ℝ) :=
        ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hpos
      have h2 : (volume : Measure ℝ) ≪ ProbabilityTheory.gaussianReal 0 1 := by
        rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hpos]
        intro s hs
        have hall : {x | ProbabilityTheory.gaussianPDF 0 1 x ≠ 0} = Set.univ := by
          ext x
          simp [(ProbabilityTheory.gaussianPDF_pos 0 hpos x).ne']
        have hm : Measurable (ProbabilityTheory.gaussianPDF 0 1) := by fun_prop
        simpa only [hall, Set.univ_inter] using (withDensity_apply_eq_zero hm).mp hs
      exact ⟨hPiAC _ _ h1 d, hPiAC _ _ h2 d⟩
    have hV : MeasurePreserving w v (volume : Measure (Vec d)) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm w.symm
    have hFV : Measure.map F γ ≪ v := (hγ.1.map hF).trans hFq.absolutelyContinuous
    have hVF : v ≪ Measure.map F γ := by
      have h : Measure.map F (Measure.map G v) ≪ Measure.map F γ :=
        ((hGq.absolutelyContinuous.trans hγ.2).map hF)
      rwa [Measure.map_map hF hGq.measurable, hFG, Measure.map_id] at h
    change Measure.map w (Measure.map F γ) ≪ volume ∧ volume ≪ Measure.map w (Measure.map F γ)
    rw [← hV.map_eq]
    exact ⟨hFV.map w.measurable, hVF.map w.measurable⟩
  letI : IsProbabilityMeasure (gaussianLaw m A) := hRow.1
  have hProb : IsProbabilityMeasure (sampleLaw n m A) := by
    unfold sampleLaw
    infer_instance
  refine ⟨hProb, ?_⟩
  have hVolMap : Measure.map e (volume : Measure (Fin n → Vec d)) ≪
      (volume : Measure (Vec (n * d))) ∧
      (volume : Measure (Vec (n * d))) ≪ Measure.map e (volume : Measure (Fin n → Vec d)) := by
    let w := MeasurableEquiv.toLp 2 (Fin (n * d) → ℝ)
    have hr : MeasurePreserving r (volume : Measure (Fin n → Vec d))
        (volume : Measure (Fin n → Fin d → ℝ)) :=
      measurePreserving_pi _ _ (fun _ => EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    have hk : MeasurePreserving k (volume : Measure ((Fin n × Fin d) → ℝ))
        (volume : Measure (Fin (n * d) → ℝ)) :=
      volume_measurePreserving_piCongrLeft _ finProdFinEquiv
    have hw : MeasurePreserving w (volume : Measure (Fin (n * d) → ℝ))
        (volume : Measure (Vec (n * d))) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n * d))).symm w.symm
    let C : (Fin n → Fin d → ℝ) ≃ₜ+ ((Fin n × Fin d) → ℝ) :=
      { toEquiv := c.symm.toEquiv
        map_add' := by intros; rfl
        continuous_toFun := by
          change Continuous (fun (x : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => x p.1 p.2)
          fun_prop
        continuous_invFun := by
          change Continuous (fun (x : (Fin n × Fin d) → ℝ) (i : Fin n) (j : Fin d) => x (i,j))
          fun_prop }
    let v₁ : Measure (Fin n → Fin d → ℝ) := volume
    let v₂ : Measure ((Fin n × Fin d) → ℝ) := volume
    haveI : v₁.IsAddHaarMeasure := by
      change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))).IsAddHaarMeasure
      exact Measure.pi.isAddHaarMeasure _
    haveI : (Measure.map c.symm v₁).IsAddHaarMeasure := C.isAddHaarMeasure_map v₁
    have hc₁ : Measure.map c.symm v₁ ≪ v₂ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
    have hc₂ : v₂ ≪ Measure.map c.symm v₁ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
    have hkw := hw.comp hk
    have he : (e : (Fin n → Vec d) → Vec (n * d)) = (w ∘ k) ∘ c.symm ∘ r := rfl
    rw [he, ← Measure.map_map hkw.measurable (c.symm.measurable.comp r.measurable),
      ← Measure.map_map c.symm.measurable r.measurable, hr.map_eq, ← hkw.map_eq]
    exact ⟨hc₁.map hkw.measurable, hc₂.map hkw.measurable⟩
  let P := Measure.map e (sampleLaw n m A)
  let V : Measure (Vec (n * d)) := volume
  have hPV : P ≪ V := (hPiAC _ _ hRow.2.1 n |>.map e.measurable).trans hVolMap.1
  have hVP : V ≪ P := hVolMap.2.trans (hPiAC _ _ hRow.2.2 n |>.map e.measurable)
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  let g := P.rnDeriv V
  have hg : Measurable g := P.measurable_rnDeriv V
  have hgpos : ∀ᵐ x ∂V, 0 < g x := (Measure.rnDeriv_pos hPV).filter_mono hVP.ae_le
  classical
  let f := fun x => if 0 < g x then g x else 1
  refine ⟨f, hg.ite (measurableSet_lt measurable_const hg) measurable_const, ?_, ?_⟩
  · intro x
    by_cases hx : 0 < g x
    · simpa [f, hx] using hx
    · simp [f, hx]
  · change P = V.withDensity f
    have hfg : f =ᶠ[ae V] g := hgpos.mono (fun x hx => if_pos hx)
    rw [withDensity_congr_ae hfg]
    exact (P.withDensity_rnDeriv_eq V hPV).symm
  /- @proof-region region.target-node.session.9b6c1f858a47101e end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
