import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1425924463_f420745d_c296c812
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3181467983_7c29d665_756c6a36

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
theorem time_changed_competitor_action_bound_995bbecd : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : ℝ → Measure (Fin n → DataSpace d))
    (hν : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (ν u))
    (Ψ : ℝ → (Fin n → DataSpace d) → ℝ)
    (V : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hweak : ∀ f : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
      AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ z, f z ∂(ν u)) 0 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(ν u'))
          ((1 - lam) * (∫ z,
              (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * V u z i a) ∂(ν u)) +
            lam * (∫ z, f z * Ψ u z ∂(ν u))) u)
    (htangent : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ ε : ℝ, 0 < ε →
        ∃ φ : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
          (∫⁻ z, ENNReal.ofReal
              (lam * (Ψ u z - φ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V u z i a -
                    fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν u))
            < ENNReal.ofReal ε)
    (h : ℝ → ℝ)
    (hh_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_sq : Integrable (fun u => (h u) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (henergy : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ z, ENNReal.ofReal
          (lam * (Ψ u z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(ν u))
        ≤ ENNReal.ofReal ((h u) ^ 2))
    (s t η : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hη : 0 < η),
    ∃ μ : ℝ → Measure (Fin n → DataSpace d),
      ∃ ξ : ℝ → (Fin n → DataSpace d) → ℝ,
        ∃ v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d),
          μ 0 = ν s ∧ μ 1 = ν t ∧
          (∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (μ u)) ∧
          (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            ∀ ε : ℝ, 0 < ε →
              ∃ φ : (Fin n → DataSpace d) → ℝ,
                ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
                (∫⁻ z, ENNReal.ofReal
                    (lam * (ξ u z - φ z) ^ 2 +
                      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                        (v u z i a -
                          fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                            (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(μ u))
                  < ENNReal.ofReal ε) ∧
          (∀ f : (Fin n → DataSpace d) → ℝ,
            (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
            AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ z, f z ∂(μ u)) 0 1 ∧
            ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
              HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(μ u'))
                ((1 - lam) * (∫ z,
                    (∑ i : Fin n, ∑ a : Fin d,
                      fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                        (z i) (Pi.single a (1 : ℝ)) * v u z i a) ∂(μ u)) +
                  lam * (∫ z, f z * ξ u z ∂(μ u))) u) ∧
          (∫⁻ u, (∫⁻ z, ENNReal.ofReal
              (lam * (ξ u z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v u z i a) ^ 2) ∂(μ u))
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
            ≤ ENNReal.ofReal
                (((∫ u in s..t, h u) + η * (t - s)) * (∫ u in s..t, h u)) := by
  /- @proof-region region.target-node.session.ae3076fed868155a begin -/
  classical
  intro d n hn lam hlam0 hlam1 ν hν Ψ V hweak htangent h hh_nonneg hh_meas hh_sq henergy s t η hs hst ht hη
  have hh_nonneg_ae : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hh_nonneg u hu
  obtain ⟨hLpos, hLint, τ, c, hτ0, hτ1, hτ_image, hτ_cont, hτ_strict,
    hτ_lip_abs, hc_pos, hc_aemeas, hc_eq_ae, hτ_nonneg_ae, hτ_deriv, hτ_null,
    haction_eq, haction_le⟩ :=
    time_change_inverse_cumulative_derivative_f420745d s t η hs hst ht hη h hh_meas hh_nonneg_ae hh_sq
  let μ : ℝ → Measure (Fin n → DataSpace d) := fun r => ν (τ r)
  let ξ : ℝ → (Fin n → DataSpace d) → ℝ := fun r z => c r * Ψ (τ r) z
  let v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d) := fun r z i a => c r * V (τ r) z i a
  have hτ_mem : ∀ r ∈ Set.Icc (0 : ℝ) 1, τ r ∈ Set.Icc s t := by
    intro r hr
    have hmem : τ r ∈ τ '' Set.Icc (0 : ℝ) 1 := ⟨r, hr, rfl⟩
    simpa [hτ_image] using hmem
  have hτ_mem_Icc : ∀ r ∈ Set.Icc (0 : ℝ) 1, τ r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    have hst_mem := hτ_mem r hr
    constructor <;> linarith [hst_mem.1, hst_mem.2, hs, ht]
  have hτ_lip : ∃ K : ℝ, 0 ≤ K ∧
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
        |τ r₁ - τ r₂| ≤ K * |r₁ - r₂| :=
    ⟨(∫ u in s..t, (h u + η)) / η, le_of_lt (div_pos hLpos hη), hτ_lip_abs⟩
  have ae_pullback : ∀ (P : ℝ → Prop),
      (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P u) →
      ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P (τ r) := by
    intro P hP
    rw [ae_restrict_iff' measurableSet_Icc] at hP ⊢
    rw [ae_iff] at hP ⊢
    refine measure_mono_null ?_ (hτ_null {u : ℝ | ¬(u ∈ Set.Icc (0 : ℝ) 1 → P u)} hP)
    intro r hr
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hr
    refine ⟨hr.1, ?_⟩
    simp only [Set.mem_setOf_eq, _root_.not_imp]
    exact ⟨hτ_mem_Icc r hr.1, hr.2⟩
  have hweakμ : ∀ f : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
      AbsolutelyContinuousOnInterval (fun r : ℝ => ∫ z, f z ∂(μ r)) 0 1 ∧
      ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun r' : ℝ => ∫ z, f z ∂(μ r'))
          ((1 - lam) * (∫ z,
              (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * v r z i a) ∂(μ r)) +
            lam * (∫ z, f z * ξ r z ∂(μ r))) r := by
    intro f hf
    have hchild := reparametrized_weak_moment_identity_7c29d665 d n hn lam hlam0 hlam1 ν hν Ψ V h
      hweak henergy s t hs hst ht τ c hτ_image hτ0 hτ1 hτ_lip hc_pos hτ_deriv hτ_null
    exact hchild f hf
  have htangent_rest : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ ε : ℝ, 0 < ε →
        ∃ φ : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
          (∫⁻ z, ENNReal.ofReal
              (lam * (ξ u z - φ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (v u z i a -
                    fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(μ u))
            < ENNReal.ofReal ε := by
    have htan_pull := ae_pullback
      (fun u : ℝ => ∀ ε : ℝ, 0 < ε →
        ∃ φ : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
          (∫⁻ z, ENNReal.ofReal
              (lam * (Ψ u z - φ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V u z i a -
                    fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν u))
            < ENNReal.ofReal ε) htangent
    filter_upwards [htan_pull, ae_restrict_mem measurableSet_Icc] with r hgood hr
    intro ε hε
    have hcr : 0 < c r := hc_pos r hr
    have hc2pos : 0 < (c r) ^ 2 := pow_pos hcr 2
    obtain ⟨ψ, hψ_cont, hψ_comp, hψ_int⟩ := hgood (ε / (c r) ^ 2) (div_pos hε hc2pos)
    let φ : (Fin n → DataSpace d) → ℝ := fun z => c r * ψ z
    have hφ_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
      simpa [φ] using (contDiff_const (c := c r)).mul hψ_cont
    have hφ_comp : HasCompactSupport φ := by
      have hconst_mul : HasCompactSupport
          ((fun _ : Fin n → DataSpace d => c r) * ψ) :=
        HasCompactSupport.mul_left (f := fun _ : Fin n → DataSpace d => c r) hψ_comp
      simpa [φ] using hconst_mul
    have hdiff_update : ∀ (z : Fin n → DataSpace d) (i : Fin n),
        DifferentiableAt ℝ (fun y : DataSpace d => ψ (Function.update z i y)) (z i) := by
      intro z i
      have hupd : DifferentiableAt ℝ (fun y : DataSpace d => Function.update z i y) (z i) := by
        refine (differentiableAt_pi (Φ := fun y : DataSpace d => Function.update z i y)).2 ?_
        intro j
        by_cases hji : j = i
        · subst j
          have hi : (fun y : DataSpace d => Function.update z i y i) = id := by
            funext y
            simp [Function.update]
          rw [hi]
          exact differentiableAt_id
        · have hj : (fun y : DataSpace d => Function.update z i y j) = fun _ => z j := by
            funext y
            simp [Function.update, hji]
          rw [hj]
          exact differentiableAt_const (c := z j)
      exact ((hψ_cont.differentiable (by simp)).differentiableAt).comp (z i) hupd
    have hderivφ : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
            (z i) (Pi.single a (1 : ℝ)) =
          c r * fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
            (z i) (Pi.single a (1 : ℝ)) := by
      intro z i a
      have hd := hdiff_update z i
      change fderiv ℝ (fun y : DataSpace d => c r * ψ (Function.update z i y))
          (z i) (Pi.single a (1 : ℝ)) = _
      rw [fderiv_const_mul hd (c r)]
      simp
    have hA : ∀ z : Fin n → DataSpace d,
        lam * (ξ r z - φ z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (v r z i a -
                fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2 =
          (c r) ^ 2 *
            (lam * (Ψ (τ r) z - ψ z) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (V (τ r) z i a -
                  fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                    (z i) (Pi.single a (1 : ℝ))) ^ 2) := by
      intro z
      have hsum_terms :
          ∑ i : Fin n, ∑ a : Fin d,
              (c r * V (τ r) z i a -
                fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2 =
            ∑ i : Fin n, ∑ a : Fin d, (c r) ^ 2 *
              (V (τ r) z i a -
                fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [hderivφ z i a]
        ring
      have hsum_scale :
          ∑ i : Fin n, ∑ a : Fin d, (c r) ^ 2 *
              (V (τ r) z i a -
                fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2 =
            (c r) ^ 2 * ∑ i : Fin n, ∑ a : Fin d,
              (V (τ r) z i a -
                fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
      simp only [ξ, v, φ]
      rw [hsum_terms, hsum_scale]
      ring
    have hlin_eq :
        (∫⁻ z, ENNReal.ofReal
            (lam * (ξ r z - φ z) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (v r z i a -
                  fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                    (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(μ r)) =
          ENNReal.ofReal ((c r) ^ 2) *
            (∫⁻ z, ENNReal.ofReal
              (lam * (Ψ (τ r) z - ψ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V (τ r) z i a -
                    fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν (τ r))) := by
      change (∫⁻ z, ENNReal.ofReal
          (lam * (ξ r z - φ z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (v r z i a -
                fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν (τ r))) = _
      simp_rw [hA]
      simp_rw [ENNReal.ofReal_mul (sq_nonneg (c r))]
      rw [lintegral_const_mul' (ENNReal.ofReal ((c r) ^ 2)) _ ENNReal.ofReal_ne_top]
    have hmul_lt :
        ENNReal.ofReal ((c r) ^ 2) *
            (∫⁻ z, ENNReal.ofReal
              (lam * (Ψ (τ r) z - ψ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V (τ r) z i a -
                    fderiv ℝ (fun y : DataSpace d => ψ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν (τ r))) <
          ENNReal.ofReal ((c r) ^ 2) * ENNReal.ofReal (ε / (c r) ^ 2) := by
      have hm := ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr hc2pos))
        ENNReal.ofReal_ne_top hψ_int
      simpa [mul_comm] using hm
    have hrhs : ENNReal.ofReal ((c r) ^ 2) * ENNReal.ofReal (ε / (c r) ^ 2) =
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (sq_nonneg (c r))]
      congr 1
      field_simp [ne_of_gt hc2pos]
    refine ⟨φ, hφ_cont, hφ_comp, ?_⟩
    rw [hlin_eq]
    simpa [hrhs] using hmul_lt
  have haction_bound :
      (∫⁻ u, (∫⁻ z, ENNReal.ofReal
          (lam * (ξ u z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v u z i a) ^ 2) ∂(μ u))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
        ENNReal.ofReal
          (((∫ u in s..t, h u) + η * (t - s)) * (∫ u in s..t, h u)) := by
    have henergy_pull := ae_pullback
      (fun u : ℝ =>
        (∫⁻ z, ENNReal.ofReal
            (lam * (Ψ u z) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(ν u)) ≤
          ENNReal.ofReal ((h u) ^ 2)) henergy
    calc
      (∫⁻ r, (∫⁻ z, ENNReal.ofReal
          (lam * (ξ r z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v r z i a) ^ 2) ∂(μ r))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
          ∫⁻ r, ENNReal.ofReal ((c r) ^ 2 * (h (τ r)) ^ 2)
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        apply lintegral_mono_ae
        filter_upwards [henergy_pull] with r hEr
        have hsum_step : ∀ z : Fin n → DataSpace d,
            ∑ i : Fin n, ∑ a : Fin d, (c r * V (τ r) z i a) ^ 2 =
              ∑ i : Fin n, ∑ a : Fin d, (c r) ^ 2 * (V (τ r) z i a) ^ 2 := by
          intro z
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro a _
          ring
        have hsum_scale : ∀ z : Fin n → DataSpace d,
            ∑ i : Fin n, ∑ a : Fin d, (c r) ^ 2 * (V (τ r) z i a) ^ 2 =
              (c r) ^ 2 * ∑ i : Fin n, ∑ a : Fin d, (V (τ r) z i a) ^ 2 := by
          intro z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.mul_sum]
        have hscale : ∀ z : Fin n → DataSpace d,
            lam * (ξ r z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v r z i a) ^ 2 =
              (c r) ^ 2 *
                (lam * (Ψ (τ r) z) ^ 2 +
                  (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V (τ r) z i a) ^ 2) := by
          intro z
          simp only [ξ, v]
          rw [hsum_step z, hsum_scale z]
          ring
        have hinner_eq :
            (∫⁻ z, ENNReal.ofReal
                (lam * (ξ r z) ^ 2 +
                  (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v r z i a) ^ 2) ∂(μ r)) =
              ENNReal.ofReal ((c r) ^ 2) *
                (∫⁻ z, ENNReal.ofReal
                  (lam * (Ψ (τ r) z) ^ 2 +
                    (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                      (V (τ r) z i a) ^ 2) ∂(ν (τ r))) := by
          change (∫⁻ z, ENNReal.ofReal
              (lam * (ξ r z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v r z i a) ^ 2) ∂(ν (τ r))) = _
          simp_rw [hscale]
          simp_rw [ENNReal.ofReal_mul (sq_nonneg (c r))]
          rw [lintegral_const_mul' (ENNReal.ofReal ((c r) ^ 2)) _ ENNReal.ofReal_ne_top]
        rw [hinner_eq]
        calc
          ENNReal.ofReal ((c r) ^ 2) *
              (∫⁻ z, ENNReal.ofReal
                (lam * (Ψ (τ r) z) ^ 2 +
                  (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                    (V (τ r) z i a) ^ 2) ∂(ν (τ r))) ≤
            ENNReal.ofReal ((c r) ^ 2) *
              ENNReal.ofReal ((h (τ r)) ^ 2) := by
                exact mul_le_mul_left' hEr _
          _ = ENNReal.ofReal ((c r) ^ 2 * (h (τ r)) ^ 2) := by
                rw [ENNReal.ofReal_mul (sq_nonneg (c r))]
      _ ≤ ENNReal.ofReal
          (((∫ u in s..t, h u) + η * (t - s)) * (∫ u in s..t, h u)) := haction_le
  exact ⟨μ, ξ, v, by simp [μ, hτ0], by simp [μ, hτ1],
    by
      intro r hr
      exact hν (τ r) (hτ_mem_Icc r hr),
    htangent_rest, hweakμ, haction_bound⟩
  /- @proof-region region.target-node.session.ae3076fed868155a end -/

end Statlib.Imported

