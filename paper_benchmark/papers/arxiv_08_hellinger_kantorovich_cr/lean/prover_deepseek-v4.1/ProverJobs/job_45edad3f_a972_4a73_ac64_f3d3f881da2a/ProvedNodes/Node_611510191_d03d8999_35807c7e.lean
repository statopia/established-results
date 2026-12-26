import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2249691693_7e0b5b86_1d964a75
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_566483823_99d91dc4_b1b079b0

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
theorem clip_slice_deriv_ae_bound_measurable_d03d8999 : ∀ {d n : ℕ} (hn : 0 < n)
    (ν : Measure (Fin n → DataSpace d))
    (hν : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (G : (Fin n → DataSpace d) → ℝ)
    (hG : LocallyLipschitz G),
    (∀ F : (Fin n → DataSpace d) → ℝ, LocallyLipschitz F →
      ∀ (i : Fin n) (a : Fin d),
        AEMeasurable (fun x : Fin n → DataSpace d =>
          pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a) ν) ∧
    (∀ F : (Fin n → DataSpace d) → ℝ, LocallyLipschitz F →
      ∀ (i : Fin n) (a : Fin d) (x : Fin n → DataSpace d),
        DifferentiableAt ℝ F x →
        pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a =
          fderiv ℝ F x (Pi.single i (Pi.single a (1 : ℝ)))) ∧
    (∀ᵐ x ∂ν, ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d =>
          max (-((k : ℝ) + 1)) (min (G (Function.update x i y)) ((k : ℝ) + 1)))
          (x i) a| ≤
        |pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a| ∧
      (|G x| < (k : ℝ) + 1 →
        pderiv (fun y : DataSpace d =>
          max (-((k : ℝ) + 1)) (min (G (Function.update x i y)) ((k : ℝ) + 1)))
          (x i) a =
        pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a)) := by
  /- @proof-region region.target-node.session.26fca1ac659e085b begin -/
  intro d n hn ν hν G hG
  refine ⟨?_, ?_, ?_⟩
  · intro F hF i a
    exact locally_lipschitz_slice_deriv_ae_measurable_7e0b5b86 hn ν hν F hF i a
  · intro F hF i a x hx
    have hupd : HasFDerivAt (Function.update x i)
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))) (x i) :=
      hasFDerivAt_update (𝕜 := ℝ) (i := i) x (x i)
    have hx' : DifferentiableAt ℝ F (Function.update x i (x i)) := by
      simpa using hx
    have hcomp : HasFDerivAt (fun y : DataSpace d => F (Function.update x i y))
        ((fderiv ℝ F (Function.update x i (x i))).comp
          (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d))))) (x i) :=
      hx'.hasFDerivAt.comp (x i) hupd
    dsimp [pderiv]
    rw [hcomp.fderiv]
    let Lfun : (j : Fin n) → (DataSpace d →L[ℝ] DataSpace d) :=
      Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d))
    have hvec : (fun j : Fin n => (Lfun j) (Pi.single a (1 : ℝ) : DataSpace d)) =
        Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) := by
      funext j
      by_cases h : j = i
      · rw [h]
        simp [Lfun]
      · simp [Lfun, h]
    dsimp [Lfun] at hvec
    simp
    rw [hvec]
  · have hGdiff : ∀ᵐ x ∂ν, DifferentiableAt ℝ G x := by
      rw [ae_iff]
      exact locally_lipschitz_ae_differentiable_99d91dc4 hn ν hν G hG
    have hGk_loc : ∀ k : ℕ, LocallyLipschitz (fun x : Fin n → DataSpace d =>
        max (-((k : ℝ) + 1)) (min (G x) ((k : ℝ) + 1))) := by
      intro k
      let M : ℝ := (k : ℝ) + 1
      have hT : LipschitzWith 1 (fun t : ℝ => max (-M) (min t M)) := by
        have hmin : LipschitzWith 1 (fun t : ℝ => min t M) :=
          LipschitzWith.min_const (LipschitzWith.id (α := ℝ)) M
        simpa [max_comm] using hmin.max_const (-M)
      have hcomp := hT.locallyLipschitz.comp hG
      simpa [Function.comp_def, M] using hcomp
    have hGk_diff : ∀ k : ℕ, ∀ᵐ x ∂ν, DifferentiableAt ℝ (fun x : Fin n → DataSpace d =>
        max (-((k : ℝ) + 1)) (min (G x) ((k : ℝ) + 1))) x := by
      intro k
      rw [ae_iff]
      exact locally_lipschitz_ae_differentiable_99d91dc4 hn ν hν _ (hGk_loc k)
    have hGk_all : ∀ᵐ x ∂ν, ∀ k : ℕ, DifferentiableAt ℝ (fun x : Fin n → DataSpace d =>
        max (-((k : ℝ) + 1)) (min (G x) ((k : ℝ) + 1))) x := by
      rw [MeasureTheory.ae_all_iff]
      exact hGk_diff
    filter_upwards [hGdiff, hGk_all] with x hxG hxGk
    intro k i a
    let M : ℝ := (k : ℝ) + 1
    let Gk : (Fin n → DataSpace d) → ℝ := fun z => max (-M) (min (G z) M)
    have hxk : DifferentiableAt ℝ Gk x := by
      simpa [Gk, M] using hxGk k
    have slice_eq : ∀ (F : (Fin n → DataSpace d) → ℝ) (z : Fin n → DataSpace d),
        DifferentiableAt ℝ F z →
        pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          fderiv ℝ F z (Pi.single i (Pi.single a (1 : ℝ))) := by
      intro F z hz
      have hupd : HasFDerivAt (Function.update z i)
          (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))) (z i) :=
        hasFDerivAt_update (𝕜 := ℝ) (i := i) z (z i)
      have hz' : DifferentiableAt ℝ F (Function.update z i (z i)) := by
        simpa using hz
      have hcomp : HasFDerivAt (fun y : DataSpace d => F (Function.update z i y))
          ((fderiv ℝ F (Function.update z i (z i))).comp
            (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d))))) (z i) :=
        hz'.hasFDerivAt.comp (z i) hupd
      dsimp [pderiv]
      rw [hcomp.fderiv]
      let Lfun : (j : Fin n) → (DataSpace d →L[ℝ] DataSpace d) :=
        Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d))
      have hvec : (fun j : Fin n => (Lfun j) (Pi.single a (1 : ℝ) : DataSpace d)) =
          Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) := by
        funext j
        by_cases h : j = i
        · rw [h]
          simp [Lfun]
        · simp [Lfun, h]
      dsimp [Lfun] at hvec
      simp
      rw [hvec]
    let e : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have ht : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hφ : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ht.const_add x
    have hxG' : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • e) := by
      simpa using hxG.hasFDerivAt
    have hxk' : HasFDerivAt Gk (fderiv ℝ Gk x) (x + (0 : ℝ) • e) := by
      simpa using hxk.hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ => G (x + t • e)) (fderiv ℝ G x e) 0 :=
      hxG'.comp_hasDerivAt 0 hφ
    have hgk0 : HasDerivAt (Gk ∘ fun t : ℝ => x + t • e) ((fderiv ℝ Gk x) e) 0 :=
      hxk'.comp_hasDerivAt 0 hφ
    have hgk : HasDerivAt (fun t : ℝ => Gk (x + t • e)) ((fderiv ℝ Gk x) e) 0 :=
      hgk0
    have hT : LipschitzWith 1 (fun t : ℝ => max (-M) (min t M)) := by
      have hmin : LipschitzWith 1 (fun t : ℝ => min t M) :=
        LipschitzWith.min_const (LipschitzWith.id (α := ℝ)) M
      simpa [max_comm] using hmin.max_const (-M)
    have hlip : ∀ t : ℝ,
        |Gk (x + t • e) - Gk x| ≤ |G (x + t • e) - G x| := by
      intro t
      have h := (lipschitzWith_iff_dist_le_mul.mp hT) (G (x + t • e)) (G x)
      simpa [Gk, Real.dist_eq] using h
    let slopeg : ℝ → ℝ := fun t => t⁻¹ * (G (x + t • e) - G x)
    let slopeh : ℝ → ℝ := fun t => t⁻¹ * (Gk (x + t • e) - Gk x)
    have hslopeg : Tendsto slopeg (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
        (nhds (fderiv ℝ G x e)) := by
      simpa [slopeg] using hg.tendsto_slope_zero_right
    have hslopeh : Tendsto slopeh (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
        (nhds (fderiv ℝ Gk x e)) := by
      simpa [slopeh] using hgk.tendsto_slope_zero_right
    have habsg : Tendsto (fun t : ℝ => |slopeg t|) (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
        (nhds |fderiv ℝ G x e|) :=
      (continuous_abs.tendsto (fderiv ℝ G x e)).comp hslopeg
    have habsh : Tendsto (fun t : ℝ => |slopeh t|) (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
        (nhds |fderiv ℝ Gk x e|) :=
      (continuous_abs.tendsto (fderiv ℝ Gk x e)).comp hslopeh
    have hle : (fun t : ℝ => |slopeh t|) ≤ᶠ[nhdsWithin 0 (Set.Ioi (0 : ℝ))]
        (fun t : ℝ => |slopeg t|) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht)
      have hbase := hlip t
      calc
        |slopeh t| = |t⁻¹| * |Gk (x + t • e) - Gk x| := by
          simp [slopeh, abs_mul]
        _ = t⁻¹ * |Gk (x + t • e) - Gk x| := by
          rw [abs_of_nonneg htpos]
        _ ≤ t⁻¹ * |G (x + t • e) - G x| :=
          mul_le_mul_of_nonneg_left hbase htpos
        _ = |slopeg t| := by
          simp [slopeg, abs_mul, abs_of_nonneg htpos]
    have hineq_fderiv : |fderiv ℝ Gk x e| ≤ |fderiv ℝ G x e| :=
      le_of_tendsto_of_tendsto habsh habsg hle
    change |pderiv (fun y : DataSpace d => Gk (Function.update x i y)) (x i) a| ≤
        |pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a| ∧
      (|G x| < M →
        pderiv (fun y : DataSpace d => Gk (Function.update x i y)) (x i) a =
        pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a)
    constructor
    · rw [slice_eq Gk x hxk, slice_eq G x hxG]
      exact hineq_fderiv
    · intro hsmall
      have hcont_abs : Tendsto (fun z : Fin n → DataSpace d => |G z|) (nhds x) (nhds |G x|) :=
        continuous_abs.continuousAt.comp hxG.continuousAt
      have hevent : ∀ᶠ z in nhds x, |G z| < M :=
        hcont_abs.eventually (isOpen_Iio.mem_nhds hsmall)
      have hGk_eq : Gk =ᶠ[nhds x] G := by
        filter_upwards [hevent] with z hz
        rw [abs_lt] at hz
        dsimp [Gk]
        rw [min_eq_left (le_of_lt hz.2), max_eq_right (le_of_lt hz.1)]
      have hGk_has : HasFDerivAt Gk (fderiv ℝ G x) x :=
        hxG.hasFDerivAt.congr_of_eventuallyEq hGk_eq
      have hfderiv_eq : fderiv ℝ Gk x = fderiv ℝ G x :=
        hGk_has.fderiv
      rw [slice_eq Gk x hxk, slice_eq G x hxG]
      exact congrArg (fun L : (Fin n → DataSpace d) →L[ℝ] ℝ => L e) hfderiv_eq
  /- @proof-region region.target-node.session.26fca1ac659e085b end -/

end Statlib.Imported

