import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3130625603_c7ed2b8d_fbef0062
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_4188791976_de14ebf4_5a80823f

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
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
theorem energy_transport_source_l1_common_compact_3ef58161 : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hpsi : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (henergy : (∫⁻ t,
        (∫⁻ x, ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 +
            (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F)
    (G : ℕ → (Fin n → DataSpace d) → ℝ)
    (eps : ℕ → ℝ)
    (heps_pos : ∀ k, 0 < eps k)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hvalue : ∀ k (z : Fin n → DataSpace d), |G k z - F z| ≤ eps k)
    (hderiv : ∀ k (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      HasDerivAt (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s))))
        (deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0) 0 ∧
      |deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0 -
        deriv (fun s : ℝ => F (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0| ≤ eps k)
    (hcompact : ∃ K : Set (Fin n → DataSpace d),
      IsCompact K ∧ Function.support F ⊆ K ∧ ∀ k, Function.support (G k) ⊆ K)
    (hmeas_value : ∀ k, Measurable (G k))
    (hmeas_partial : ∀ k (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d =>
        deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0)),
    let nu : ℝ → Measure (Fin n → DataSpace d) :=
      fun t => Measure.pi (fun _ : Fin n => mu t)
    let Rk : ℕ → ℝ → ℝ :=
      fun k t =>
        (1 - lam) * ∫ z, (∑ i : Fin n, ∑ a : Fin d,
            deriv (fun s : ℝ => G k (Function.update z i
              (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (psiTilde t) (z i) a) ∂(nu t)
        + lam * ∫ z, G k z * (∑ i : Fin n, psi t (z i)) ∂(nu t)
    let R : ℝ → ℝ :=
      fun t =>
        (1 - lam) * ∫ z, (∑ i : Fin n, ∑ a : Fin d,
            deriv (fun s : ℝ => F (Function.update z i
              (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (psiTilde t) (z i) a) ∂(nu t)
        + lam * ∫ z, F z * (∑ i : Fin n, psi t (z i)) ∂(nu t)
    (∀ k, AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z, G k z ∂(nu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ z, G k z ∂(nu s)) (Rk k t) t) →
    Integrable R (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ k, Integrable (Rk k) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      Tendsto (fun k : ℕ =>
        ∫ t, |Rk k t - R t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
        atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.e0020fcc770b772f begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hpsi henergy F hF G eps
    heps_pos heps_lim hvalue hderiv hcompact hmeas_value hmeas_partial nu Rk R hAC
  let V : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let H : ℝ → ENNReal := fun t =>
    ∫⁻ x, ENNReal.ofReal
      (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t)
  have hHouter : ∫⁻ t, H t ∂V < ⊤ := henergy
  change Integrable R V ∧ (∀ k, Integrable (Rk k) V) ∧
    Tendsto (fun k : ℕ => ∫ t, |Rk k t - R t| ∂V) atTop (𝓝 (0 : ℝ))
  have hRk_int : ∀ k, Integrable (Rk k) V := by
    intro k
    let M : ℝ → ℝ := fun t => ∫ z, G k z ∂(nu t)
    have hM_ac : AbsolutelyContinuousOnInterval M 0 1 := (hAC k).1
    have hM_deriv : ∀ᵐ t ∂V, HasDerivAt M (Rk k t) t := (hAC k).2
    have hderiv_int : IntervalIntegrable (deriv M) volume 0 1 :=
      hM_ac.intervalIntegrable_deriv
    have hint0 : Integrable (deriv M) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      simpa [IntervalIntegrable, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hderiv_int
    have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) =
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.Measure.restrict_congr_set (MeasureTheory.Ioc_ae_eq_Icc (μ := volume))
    have hint : Integrable (deriv M) V := by
      change Integrable (deriv M) (volume.restrict (Set.Icc (0 : ℝ) 1))
      rw [← hrestrict]
      exact hint0
    have hae : deriv M =ᵐ[V] Rk k := by
      filter_upwards [hM_deriv] with t ht
      exact ht.deriv
    exact hint.congr hae
  have hshift_apply : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d) (s : ℝ),
      Function.update z i (Function.update (z i) a ((z i) a + s)) =
        Function.update z i ((z i) + Pi.single a s) := by
    intro z i a s
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      funext b
      by_cases hb : b = a
      · subst hb
        simp [Pi.single_apply]
      · simp [Function.update_apply, Pi.single_apply, hb]
    · simp [Function.update_apply, hj]
  have hderiv_eq : ∀ (Φ : (Fin n → DataSpace d) → ℝ)
      (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      deriv (fun s : ℝ => Φ (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0 =
        deriv (fun s : ℝ => Φ (Function.update z i ((z i) + Pi.single a s))) 0 := by
    intro Φ z i a
    congr 1
    funext s
    exact congrArg Φ (hshift_apply z i a s)
  have hI_ae : ∀ᵐ t ∂V, t ∈ Set.Icc (0 : ℝ) 1 := by
    exact MeasureTheory.ae_restrict_mem (μ := volume) measurableSet_Icc
  have hgood : ∀ᵐ t ∂V,
      t ∈ Set.Icc (0 : ℝ) 1 ∧ InP2ac (mu t) ∧
        LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t := by
    filter_upwards [hI_ae, hpsi] with t htI hpsi_t
    exact ⟨htI, hmu t htI, hpsi_t.1, hpsi_t.2⟩
  have hF_diff : Differentiable ℝ F := hF.1.differentiable (by simp)
  obtain ⟨K, hK_compact, hFK, hGK⟩ := hcompact
  have hbound_base := pointwise_transport_source_energy_bound_c7ed2b8d d n hn lam hlam0 hlam1
    F hF.1 hF.2
  obtain ⟨C, C', hCpos, hC'pos, hEst⟩ := hbound_base.1
  have hbounds : ∀ᵐ t ∂V,
      ENNReal.ofReal |R t| ≤ ENNReal.ofReal C * (1 + H t) ∧
      ∀ k : ℕ,
        ENNReal.ofReal |Rk k t - R t| ≤
          ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∧
        (H t < ⊤ →
          |R t| ≤ C * (1 + (H t).toReal) ∧
          |Rk k t - R t| ≤ C' * eps k * (1 + (H t).toReal)) := by
    filter_upwards [hgood] with t ht
    rcases ht with ⟨htI, hmu_t, hlip, hpsi_eq⟩
    have hdiff_shift : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        DifferentiableAt ℝ (fun s : ℝ => G k (Function.update z i ((z i) + Pi.single a s))) 0 := by
      intro k z i a
      have h := (hderiv k z i a).1
      have hfun : (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) =
          (fun s : ℝ => G k (Function.update z i ((z i) + Pi.single a s))) := by
        funext s
        rw [hshift_apply z i a s]
      rw [← hfun]
      exact h.differentiableAt
    have hddiff_shift : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |deriv (fun s : ℝ => G k (Function.update z i ((z i) + Pi.single a s))) 0 -
         deriv (fun s : ℝ => F (Function.update z i ((z i) + Pi.single a s))) 0| ≤ eps k := by
      intro k z i a
      have h := (hderiv k z i a).2
      rw [← hderiv_eq (G k) z i a, ← hderiv_eq F z i a]
      exact h
    have hdmeas_shift : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
        Measurable (fun z : Fin n → DataSpace d =>
          deriv (fun s : ℝ => G k (Function.update z i ((z i) + Pi.single a s))) 0) := by
      intro k i a
      have hfun : (fun z : Fin n → DataSpace d =>
          deriv (fun s : ℝ => G k (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0) =
          (fun z : Fin n → DataSpace d =>
          deriv (fun s : ℝ => G k (Function.update z i ((z i) + Pi.single a s))) 0) := by
        funext z
        exact hderiv_eq (G k) z i a
      rw [← hfun]
      exact hmeas_partial k i a
    have happly : ∀ (k : ℕ),
        ENNReal.ofReal |R t| ≤ ENNReal.ofReal C * (1 + H t) ∧
        ENNReal.ofReal |Rk k t - R t| ≤
          ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∧
        (H t < ⊤ → |R t| ≤ C * (1 + (H t).toReal) ∧
          |Rk k t - R t| ≤ C' * eps k * (1 + (H t).toReal)) := by
      intro k
      have hEst_t := hEst (mu t) hmu_t (psi t) (psiTilde t) hlip hpsi_eq
        (G k) (hmeas_value k) (eps k) (heps_pos k) (hvalue k)
        (hdiff_shift k) (hddiff_shift k) (hdmeas_shift k)
      have h1 : ENNReal.ofReal |R t| ≤ ENNReal.ofReal C * (1 + H t) := by
        simpa only [R, nu, H, gradSq, hderiv_eq] using hEst_t.1
      have h2 : ENNReal.ofReal |Rk k t - R t| ≤
          ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) := by
        simpa only [R, Rk, nu, H, gradSq, hderiv_eq] using hEst_t.2.1
      have h3 : H t < ⊤ → |R t| ≤ C * (1 + (H t).toReal) ∧
          |Rk k t - R t| ≤ C' * eps k * (1 + (H t).toReal) := by
        simpa only [R, Rk, nu, H, gradSq, hderiv_eq] using hEst_t.2.2
      exact ⟨h1, h2, h3⟩
    exact ⟨(happly 0).1, fun k => ⟨(happly k).2.1, (happly k).2.2⟩⟩
  have hconv : ∀ᵐ t ∂V, Tendsto (fun k : ℕ => Rk k t) atTop (𝓝 (R t)) := by
    filter_upwards [hgood] with t ht
    rcases ht with ⟨htI, hmu_t, hlip, hpsi_eq⟩
    have hderiv_diff_t : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        DifferentiableAt ℝ
          (fun s : ℝ => G k (Function.update z i (Function.update (z i) a ((z i) a + s)))) 0 ∧
        DifferentiableAt ℝ
          (fun s : ℝ => F (Function.update z i (Function.update (z i) a ((z i) a + s)))) 0 ∧
        |deriv (fun s : ℝ => G k (Function.update z i (Function.update (z i) a ((z i) a + s)))) 0 -
         deriv (fun s : ℝ => F (Function.update z i (Function.update (z i) a ((z i) a + s)))) 0| ≤ eps k := by
      intro k z i a
      refine ⟨(hderiv k z i a).1.differentiableAt, ?_, (hderiv k z i a).2⟩
      let v : Fin n → DataSpace d :=
        Function.update (0 : Fin n → DataSpace d) i (Pi.single a (1 : ℝ))
      have hslice_eq : (fun s : ℝ => Function.update z i
            (Function.update (z i) a ((z i) a + s))) = fun s : ℝ => z + s • v := by
        funext s
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, v]
          funext b
          by_cases hb : b = a
          · subst hb
            simp [Pi.single_apply, Pi.add_apply, Pi.smul_apply]
          · simp [Function.update_apply, Pi.single_apply, hb, Pi.add_apply, Pi.smul_apply]
        · simp [Function.update_apply, hj, v]
      have hL : DifferentiableAt ℝ (fun s : ℝ => z + s • v) 0 := by
        fun_prop
      have hcomp : DifferentiableAt ℝ (fun s : ℝ => F (z + s • v)) 0 :=
        DifferentiableAt.comp (0 : ℝ) hF_diff.differentiableAt hL
      have hFslice : (fun s : ℝ => F (Function.update z i (Function.update (z i) a ((z i) a + s)))) =
          (fun s : ℝ => F (z + s • v)) := by
        funext s
        exact congrArg F (congrFun hslice_eq s)
      rw [hFslice]
      exact hcomp
    have hres := pointwise_tendsto_transport_source_de14ebf4 d n hn lam hlam0 hlam1
      (mu t) hmu_t (psi t) (psiTilde t) hlip hpsi_eq F hF.1 hF.2 G eps
      heps_pos heps_lim hvalue hderiv_diff_t K hK_compact hFK hGK hmeas_value hmeas_partial
    simpa only [R, Rk, nu] using hres.2.2.2.2
  have hR_ae_meas : AEStronglyMeasurable R V := by
    have hA : ∀ k : ℕ, AEMeasurable (Rk k) V := by
      intro k
      exact (hRk_int k).1.aemeasurable
    have hAlim : AEMeasurable R V := by
      exact aemeasurable_of_tendsto_metrizable_ae (μ := V) (f := fun k : ℕ => Rk k)
        (g := R) (u := atTop) hA hconv
    exact hAlim.aestronglyMeasurable
  have hVuniv : V Set.univ = (1 : ENNReal) := by
    simp [V, Measure.restrict_apply_univ, Real.volume_Icc]
  have hint_one : ∫⁻ t, (1 : ENNReal) ∂V = 1 := by
    rw [lintegral_one, hVuniv]
  have hR_lintegral_lt : ∫⁻ t, ENNReal.ofReal |R t| ∂V < ⊤ := by
    have hmono : ∫⁻ t, ENNReal.ofReal |R t| ∂V ≤
        ∫⁻ t, ENNReal.ofReal C * (1 + H t) ∂V := by
      refine lintegral_mono_ae ?_
      filter_upwards [hbounds] with t hbt
      exact hbt.1
    have hRHS : ∫⁻ t, ENNReal.ofReal C * (1 + H t) ∂V < ⊤ := by
      rw [lintegral_const_mul']
      · rw [lintegral_add_left measurable_const, hint_one]
        refine ENNReal.mul_lt_top ?_ ?_
        · simp
        · exact ENNReal.add_lt_top.mpr ⟨by simp, hHouter⟩
      · exact ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hmono hRHS
  have hR_int : Integrable R V := by
    refine ⟨hR_ae_meas, ?_⟩
    have habs_fin : HasFiniteIntegral (fun t => |R t|) V :=
      (MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (fun t => abs_nonneg _))).2 hR_lintegral_lt
    simpa [MeasureTheory.HasFiniteIntegral, Real.norm_eq_abs, abs_abs] using habs_fin
  have hdiff_int : ∀ k, Integrable (fun t => |Rk k t - R t|) V := by
    intro k
    exact ((hRk_int k).sub hR_int).abs
  let J : ENNReal := 1 + ∫⁻ t, H t ∂V
  have hHne : ∫⁻ t, H t ∂V ≠ ⊤ := ne_top_of_lt hHouter
  have hJtop : J ≠ ⊤ := by
    simp [J, hHne]
  let M : ℝ := J.toReal
  have hdiff_le : ∀ k : ℕ, ∫ t, |Rk k t - R t| ∂V ≤ C' * eps k * M := by
    intro k
    have hmono : ∫⁻ t, ENNReal.ofReal |Rk k t - R t| ∂V ≤
        ∫⁻ t, ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∂V := by
      refine lintegral_mono_ae ?_
      filter_upwards [hbounds] with t hbt
      exact (hbt.2 k).1
    have hlin_int : ENNReal.ofReal (∫ t, |Rk k t - R t| ∂V) =
        ∫⁻ t, ENNReal.ofReal |Rk k t - R t| ∂V := by
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hdiff_int k)
        (Filter.Eventually.of_forall (fun t => abs_nonneg _))
    have hJ_eq : (∫⁻ t, (1 + H t) ∂V) = J := by
      rw [lintegral_add_left measurable_const, hint_one]
    have hRHS_eq : ∫⁻ t, ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∂V =
        ENNReal.ofReal C' * ENNReal.ofReal (eps k) * J := by
      rw [lintegral_const_mul']
      · rw [hJ_eq]
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hRHS_ne_top : ∫⁻ t, ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∂V ≠ ⊤ := by
      rw [hRHS_eq]
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hJtop
    have hto : (∫⁻ t, ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∂V).toReal =
        C' * eps k * M := by
      rw [hRHS_eq]
      simp only [M]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (le_of_lt hC'pos),
        ENNReal.toReal_ofReal (le_of_lt (heps_pos k))]
    calc
      ∫ t, |Rk k t - R t| ∂V
          = (ENNReal.ofReal (∫ t, |Rk k t - R t| ∂V)).toReal := by
              rw [ENNReal.toReal_ofReal]
              exact integral_nonneg (fun t => abs_nonneg _)
      _ = (∫⁻ t, ENNReal.ofReal |Rk k t - R t| ∂V).toReal := by rw [hlin_int]
      _ ≤ (∫⁻ t, ENNReal.ofReal C' * ENNReal.ofReal (eps k) * (1 + H t) ∂V).toReal :=
          ENNReal.toReal_mono hRHS_ne_top hmono
      _ = C' * eps k * M := hto
  have htend : Tendsto (fun k : ℕ => ∫ t, |Rk k t - R t| ∂V) atTop (𝓝 0) := by
    have hscalar : Tendsto (fun k : ℕ => C' * eps k * M) atTop (𝓝 0) := by
      have htmp := (heps_lim.const_mul C').mul_const M
      simpa using htmp
    refine squeeze_zero (fun k => integral_nonneg (fun t => abs_nonneg _)) hdiff_le hscalar
  exact ⟨hR_int, hRk_int, htend⟩
  /- @proof-region region.target-node.session.e0020fcc770b772f end -/

end Statlib.Imported

