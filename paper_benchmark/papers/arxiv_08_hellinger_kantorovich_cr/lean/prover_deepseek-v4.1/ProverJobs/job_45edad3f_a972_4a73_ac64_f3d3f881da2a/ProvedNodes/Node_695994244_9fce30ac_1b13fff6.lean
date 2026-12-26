import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2220474674_8824aad8_ce2af934
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2237906723_05e526a9_52cad081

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
theorem product_measure_derivative_limit_passage_9fce30ac : ∀ {d : ℕ} {n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace d))
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (ψ ψtilde : ℝ → DataSpace d → ℝ)
    (g : ℝ → ℝ)
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_int : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (h_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧
      ψ t =ᵐ[μ t] ψtilde t ∧
      Integrable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) ∧
      (∫ x : DataSpace d,
        (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)
          ∂(μ t)) ≤ g t)
    (G : (Fin n → DataSpace d) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G)
    (H : ℕ → (Fin n → DataSpace d) → ℝ)
    (hH : ∀ k : ℕ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H k) ∧ HasCompactSupport (H k))
    (hH_val : ∀ (k : ℕ) (z : Fin n → DataSpace d),
      |G z - H k z| ≤ (1 : ℝ) / ((k : ℝ) + 1))
    (hH_grad : ∀ (k : ℕ) (z : Fin n → DataSpace d)
      (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a|
        ≤ (1 : ℝ) / ((k : ℝ) + 1))
    (hMk_ac : ∀ k : ℕ,
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z : Fin n → DataSpace d, H k z
          ∂(Measure.pi (fun _ : Fin n => μ t))) 0 1)
    (hMk_deriv : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt
          (fun s : ℝ => ∫ z : Fin n → DataSpace d, H k z
            ∂(Measure.pi (fun _ : Fin n => μ s)))
          ((1 - lam) *
             (∫ z : Fin n → DataSpace d,
               (∑ i : Fin n, gradInner
                 (fun y : DataSpace d => H k (Function.update z i y))
                 (ψtilde t) (z i))
               ∂(Measure.pi (fun _ : Fin n => μ t))) +
           lam *
             (∫ z : Fin n → DataSpace d,
               H k z * (∑ i : Fin n, ψ t (z i))
               ∂(Measure.pi (fun _ : Fin n => μ t)))) t),
    AbsolutelyContinuousOnInterval
      (fun t : ℝ => ∫ z : Fin n → DataSpace d, G z
        ∂(Measure.pi (fun _ : Fin n => μ t))) 0 1 ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt
        (fun s : ℝ => ∫ z : Fin n → DataSpace d, G z
          ∂(Measure.pi (fun _ : Fin n => μ s)))
        ((1 - lam) *
           (∫ z : Fin n → DataSpace d,
             (∑ i : Fin n, gradInner
               (fun y : DataSpace d => G (Function.update z i y))
               (ψtilde t) (z i))
             ∂(Measure.pi (fun _ : Fin n => μ t))) +
         lam *
           (∫ z : Fin n → DataSpace d,
             G z * (∑ i : Fin n, ψ t (z i))
             ∂(Measure.pi (fun _ : Fin n => μ t)))) t := by
  /- @proof-region region.target-node.session.6f4b08bedfddd155 begin -/
  intro d n hn lam hlam0 hlam1 μ hμ ψ ψtilde g hg_nonneg hg_int h_ae
    G hG H hH hH_val hH_grad hMk_ac hMk_deriv
  let MG : ℝ → ℝ := fun t =>
    ∫ z : Fin n → DataSpace d, G z ∂(Measure.pi (fun _ : Fin n => μ t))
  let Mk : ℕ → ℝ → ℝ := fun k t =>
    ∫ z : Fin n → DataSpace d, H k z ∂(Measure.pi (fun _ : Fin n => μ t))
  let RG : ℝ → ℝ := fun t =>
    (1 - lam) * (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n,
        gradInner (fun y : DataSpace d => G (Function.update z i y))
          (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))) +
    lam * (∫ z : Fin n → DataSpace d,
      G z * (∑ i : Fin n, ψ t (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t)))
  let Rk : ℕ → ℝ → ℝ := fun k t =>
    (1 - lam) * (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n,
        gradInner (fun y : DataSpace d => H k (Function.update z i y))
          (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))) +
    lam * (∫ z : Fin n → DataSpace d,
      H k z * (∑ i : Fin n, ψ t (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t)))
  obtain ⟨C, hC, hEst⟩ :=
    rg_derivative_estimates_ae_05e526a9 d n hn lam hlam0 hlam1 G hG
  have hEst' := hEst μ hμ ψ ψtilde g hg_nonneg hg_int H hH hH_val hH_grad h_ae
  obtain ⟨E, hE_sub, hE_ae, hE_prop, hsqrt_int⟩ := hEst'
  have hq_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sqrt (g t) := by
    intro t ht
    exact Real.sqrt_nonneg _
  have hMk_close : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |Mk k t - MG t| ≤ 1 / ((k : ℝ) + 1) := by
    intro k t ht
    haveI : IsProbabilityMeasure (μ t) := hμ t ht
    let ν : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => μ t)
    haveI : IsProbabilityMeasure ν := by
      dsimp [ν]
      infer_instance
    have hG_int : Integrable G ν :=
      hG.1.continuous.integrable_of_hasCompactSupport hG.2
    have hH_int : Integrable (H k) ν :=
      (hH k).1.continuous.integrable_of_hasCompactSupport (hH k).2
    have hdiff_int : Integrable (fun z : Fin n → DataSpace d => H k z - G z) ν :=
      hH_int.sub hG_int
    have hnorm_int : Integrable (fun z : Fin n → DataSpace d => |H k z - G z|) ν := by
      simpa [Real.norm_eq_abs] using hdiff_int.norm
    calc
      |Mk k t - MG t| = |∫ z : Fin n → DataSpace d, (H k z - G z) ∂ν| := by
        simp [Mk, MG, ν, MeasureTheory.integral_sub hH_int hG_int]
      _ ≤ ∫ z : Fin n → DataSpace d, |H k z - G z| ∂ν := by
        simpa [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm
            (μ := ν) (fun z : Fin n → DataSpace d => H k z - G z)
      _ ≤ ∫ _z : Fin n → DataSpace d, (1 / ((k : ℝ) + 1)) ∂ν := by
        apply MeasureTheory.integral_mono_ae hnorm_int
        · exact integrable_const _
        · filter_upwards with z
          simpa [Real.norm_eq_abs, abs_sub_comm] using hH_val k z
      _ = 1 / ((k : ℝ) + 1) := by simp
  have hMk_ac' : ∀ k : ℕ, AbsolutelyContinuousOnInterval (Mk k) 0 1 := by
    intro k
    simpa [Mk] using hMk_ac k
  have hMk_deriv' : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (Mk k) (Rk k t) t := by
    intro k
    filter_upwards [hMk_deriv k] with t ht
    simpa [Mk, Rk] using ht
  have hDk_close : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ k : ℕ, |Rk k t - RG t| ≤
        C * (1 / ((k : ℝ) + 1)) * Real.sqrt (g t) := by
    filter_upwards [hE_ae] with t ht
    intro k
    have hb := (((hE_prop t ht).2.2 k).2.2).2
    simpa [Rk, RG] using hb
  have hmain :=
    ae_has_deriv_at_of_ac_derivative_approximants_8824aad8
      Mk MG Rk RG (fun t => Real.sqrt (g t)) C hq_nonneg hsqrt_int
      hMk_close hMk_ac' hMk_deriv' hDk_close
  simpa [MG, RG] using hmain
  /- @proof-region region.target-node.session.6f4b08bedfddd155 end -/

end Statlib.Imported

