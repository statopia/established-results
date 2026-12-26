import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1406174255_4435a63f_c742e399

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem convolution_slice_deriv_identity_2d0357ea : ∀ (d n : ℕ) (hn : 0 < n)
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K) (hK_supp : HasCompactSupport K)
    (DK : (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hDK : ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ (i : Fin n) (a : Fin d),
        DK z i a =
          pderiv (fun y : DataSpace d => K (Function.update z i y)) (z i) a)
    (ρ : (Fin n → DataSpace d) → ℝ)
    (hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρ_supp : HasCompactSupport ρ)
    (φ : (Fin n → DataSpace d) → ℝ)
    (hφ : ∀ x : Fin n → DataSpace d,
      φ x = ∫ w : Fin n → DataSpace d,
        K (x - w) * ρ w ∂(volume : Measure (Fin n → DataSpace d))),
    ∀ x : Fin n → DataSpace d, ∀ (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => φ (Function.update x i y)) (x i) a =
        ∫ w : Fin n → DataSpace d,
          DK (x - w) i a * ρ w ∂(volume : Measure (Fin n → DataSpace d)) := by
  /- @proof-region region.target-node.session.61dc27b317e19ee1 begin -/
  intro d n hn K hK_lip hK_supp DK hDK ρ hρ_smooth hρ_supp φ hφ x i a
  rw [pderiv]
  let X := Fin n → DataSpace d
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let C : X → ℝ := MeasureTheory.convolution K ρ L volume
  have hC_eq : C = φ := by
    funext y
    dsimp [C]
    rw [MeasureTheory.convolution_def]
    calc
      ∫ t, K t * ρ (y - t) ∂volume
          = ∫ t, K (y - t) * ρ t ∂volume := by
              simpa only [sub_sub_cancel] using
                (MeasureTheory.integral_sub_left_eq_self
                  (fun z : X => K z * ρ (y - z)) volume y).symm
      _ = φ y := (hφ y).symm
  have hK_locint : LocallyIntegrable K volume := hK_lip.continuous.locallyIntegrable
  have hρ_diff : ContDiff ℝ (1 : WithTop ℕ∞) ρ := hρ_smooth.of_le (by simp)
  have hC_deriv : HasFDerivAt C
      (MeasureTheory.convolution K (fderiv ℝ ρ)
        (ContinuousLinearMap.precompR X L) volume x) x :=
    hρ_supp.hasFDerivAt_convolution_right (𝕜 := ℝ) L hK_locint hρ_diff x
  have hφ_deriv : HasFDerivAt φ
      (MeasureTheory.convolution K (fderiv ℝ ρ)
        (ContinuousLinearMap.precompR X L) volume x) x := by
    simpa [hC_eq] using hC_deriv
  let v : DataSpace d := Pi.single a (1 : ℝ)
  let e : X := Pi.single i v
  let U : DataSpace d →L[ℝ] X :=
    ContinuousLinearMap.pi (fun j : Fin n =>
      if j = i then ContinuousLinearMap.id ℝ (DataSpace d) else 0)
  have hU_apply : ∀ (y : DataSpace d) (j : Fin n),
      U y j = if j = i then y else 0 := by
    intro y j
    dsimp [U]
    rw [ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  have hU_v : U v = e := by
    funext j
    rw [hU_apply]
    by_cases hj : j = i <;> simp [e, v, hj]
  have hUpdate : HasFDerivAt (fun y : DataSpace d => Function.update x i y)
      U (x i) := by
    have hlin : HasFDerivAt (fun y : DataSpace d =>
        Function.update x i 0 + U y) U (x i) :=
      (ContinuousLinearMap.hasFDerivAt U (x := x i)).const_add (Function.update x i 0)
    convert hlin using 1
    funext y j c
    change Function.update x i y j c = Function.update x i 0 j c + U y j c
    rw [hU_apply]
    by_cases hj : j = i <;> simp [Function.update_apply, hj]
  have hslice : HasFDerivAt (fun y : DataSpace d => φ (Function.update x i y))
      ((MeasureTheory.convolution K (fderiv ℝ ρ)
        (ContinuousLinearMap.precompR X L) volume x).comp U) (x i) := by
    have hφ_deriv' : HasFDerivAt φ
        (MeasureTheory.convolution K (fderiv ℝ ρ)
          (ContinuousLinearMap.precompR X L) volume x)
        (Function.update x i (x i)) := by
      simpa using hφ_deriv
    have hcomp := HasFDerivAt.comp (x i) hφ_deriv' hUpdate
    simpa only [Function.comp_def] using hcomp
  rw [hslice.fderiv]
  have hInt : Integrable (fun z : X =>
      ContinuousLinearMap.precompR X L (K z) (fderiv ℝ ρ (x - z))) volume := by
    have hfd_cont : Continuous (fderiv ℝ ρ) :=
      hρ_smooth.continuous_fderiv (by simp)
    have hInt_cont : Continuous (fun z : X =>
        ContinuousLinearMap.precompR X L (K z) (fderiv ℝ ρ (x - z))) := by
      have h1 : Continuous (fun z : X =>
          ContinuousLinearMap.precompR X L (K z)) :=
        (ContinuousLinearMap.precompR X L).continuous.comp hK_lip.continuous
      have h2 : Continuous (fun z : X => fderiv ℝ ρ (x - z)) :=
        hfd_cont.comp (continuous_const.sub continuous_id)
      exact h1.clm_apply h2
    have hInt_supp : HasCompactSupport (fun z : X =>
        ContinuousLinearMap.precompR X L (K z) (fderiv ℝ ρ (x - z))) := by
      have hsub : Function.support (fun z : X =>
          ContinuousLinearMap.precompR X L (K z) (fderiv ℝ ρ (x - z))) ⊆
          Function.support K := by
        intro z hz
        by_contra hzero
        apply hz
        have hK0 : K z = 0 := by
          by_contra h
          exact hzero h
        simp [hK0]
      have hK_supp' : IsCompact (closure (Function.support K)) := hK_supp
      exact hK_supp'.of_isClosed_subset isClosed_closure (closure_mono hsub)
    exact hInt_cont.integrable_of_hasCompactSupport hInt_supp
  have hLHS : ((MeasureTheory.convolution K (fderiv ℝ ρ)
        (ContinuousLinearMap.precompR X L) volume x).comp U) v =
      ∫ z : X, K z * (fderiv ℝ ρ (x - z)) e ∂volume := by
    rw [ContinuousLinearMap.comp_apply, hU_v]
    rw [MeasureTheory.convolution_def]
    rw [ContinuousLinearMap.integral_apply hInt e]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => by
      simp [L, ContinuousLinearMap.precompR_apply]
      exact Or.inl rfl)
  rw [hLHS]
  let g : X → ℝ := fun z => ρ (x - z)
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    dsimp [g]
    exact hρ_smooth.comp (contDiff_const.sub contDiff_id)
  have hg_supp : HasCompactSupport g := by
    let S : X → X := fun z => x - z
    have hS_cont : Continuous S := continuous_const.sub continuous_id
    have hKcompact : IsCompact (S '' closure (Function.support ρ)) :=
      hρ_supp.image hS_cont
    have hKclosed : IsClosed (S '' closure (Function.support ρ)) :=
      hKcompact.isClosed
    have hsub : Function.support g ⊆ S '' closure (Function.support ρ) := by
      intro z hz
      refine ⟨S z, subset_closure ?_, ?_⟩
      · simpa [g, S] using hz
      · dsimp [S]
        exact sub_sub_cancel x z
    have hclosure : closure (Function.support g) ⊆
        S '' closure (Function.support ρ) :=
      closure_minimal hsub hKclosed
    exact hKcompact.of_isClosed_subset isClosed_closure hclosure
  have hfg : ∀ z : X, fderiv ℝ g z e = - fderiv ℝ ρ (x - z) e := by
    intro z
    have hρ_has : HasFDerivAt ρ (fderiv ℝ ρ (x - z)) (x - z) :=
      (hρ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hS_has : HasFDerivAt (fun y : X => x - y)
        (- ContinuousLinearMap.id ℝ X) z := by
      simpa [sub_eq_add_neg] using
        (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.id ℝ X)
          (x := z)).neg.const_add x
    have hcomp := hρ_has.comp z hS_has
    have hfg_has : HasFDerivAt g
        ((fderiv ℝ ρ (x - z)).comp (- ContinuousLinearMap.id ℝ X)) z := by
      simpa [g, Function.comp_def] using hcomp
    rw [hfg_has.fderiv]
    simp
    rfl
  have hIBP := lipschitz_compact_support_integration_by_parts_4435a63f
    d n K hK_lip hK_supp DK hDK g hg_smooth hg_supp i a
  have hInt_e : Integrable (fun z : X =>
      (ContinuousLinearMap.precompR X L (K z) (fderiv ℝ ρ (x - z))) e) volume :=
    hInt.apply_continuousLinearMap e
  have hKE_int : Integrable (fun z : X =>
      K z * fderiv ℝ ρ (x - z) e) volume := by
    refine hInt_e.congr ?_
    filter_upwards with z
    simp [L, ContinuousLinearMap.precompR_apply]
    exact Or.inl rfl
  have hleft_eq : (∫ z : X, K z * fderiv ℝ g z e ∂volume) =
      ∫ z : X, K z * (- fderiv ℝ ρ (x - z) e) ∂volume := by
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => by
      dsimp only
      rw [hfg z])
  have hnegint : (∫ z : X, K z * (- fderiv ℝ ρ (x - z) e) ∂volume) =
      - ∫ z : X, K z * fderiv ℝ ρ (x - z) e ∂volume := by
    simpa [mul_neg] using
      MeasureTheory.integral_neg (μ := volume)
        (fun z : X => K z * fderiv ℝ ρ (x - z) e)
  have hneg_eq : (- ∫ z : X, K z * fderiv ℝ ρ (x - z) e ∂volume) =
      - ∫ z : X, DK z i a * g z ∂volume := by
    rw [← hnegint, ← hleft_eq]
    exact hIBP
  have hIeqJ : (∫ z : X, K z * fderiv ℝ ρ (x - z) e ∂volume) =
      ∫ z : X, DK z i a * g z ∂volume :=
    neg_injective hneg_eq
  have hTrans : (∫ z : X, DK z i a * ρ (x - z) ∂volume) =
      ∫ w : X, DK (x - w) i a * ρ w ∂volume := by
    simpa [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun z : X => DK z i a * ρ (x - z)) volume x).symm
  calc
    ∫ z : X, K z * fderiv ℝ ρ (x - z) e ∂volume
        = ∫ z : X, DK z i a * g z ∂volume := hIeqJ
    _ = ∫ z : X, DK z i a * ρ (x - z) ∂volume := rfl
    _ = ∫ w : X, DK (x - w) i a * ρ w ∂volume := hTrans
  /- @proof-region region.target-node.session.61dc27b317e19ee1 end -/

end Statlib.Imported

