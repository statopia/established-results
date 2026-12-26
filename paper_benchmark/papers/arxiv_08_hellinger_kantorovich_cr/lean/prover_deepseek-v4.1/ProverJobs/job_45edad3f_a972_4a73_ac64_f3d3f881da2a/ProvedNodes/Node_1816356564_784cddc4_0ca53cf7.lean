import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
open scoped Topology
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
theorem cutoff_pairing_l1_convergence_784cddc4 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace d))
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (μ t))
    (ν : ℝ → Measure (Fin n → DataSpace d))
    (hν : ∀ t : ℝ, ν t = Measure.pi (fun _ : Fin n => μ t))
    (ψ ψtilde : ℝ → DataSpace d → ℝ)
    (g : ℝ → ℝ)
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume)
    (hψ : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧
      (ψ t =ᵐ[μ t] ψtilde t) ∧
      (MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t)))
    (F : (Fin n → DataSpace d) → ℝ)
    (hF_lip : LocallyLipschitz F)
    (hF_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable F (ν t))
    (hA_meas : AEMeasurable
        (fun t : ℝ =>
          MeasureTheory.lintegral (ν t)
            (fun z : Fin n → DataSpace d => ENNReal.ofReal ((F z) ^ 2)))
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hB_meas : AEMeasurable
        (fun t : ℝ =>
          MeasureTheory.lintegral (ν t)
            (fun z : Fin n → DataSpace d =>
              ENNReal.ofReal
                (∑ i : Fin n,
                  gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i))))
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hA_fin :
      MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun t : ℝ =>
          MeasureTheory.lintegral (ν t)
            (fun z : Fin n → DataSpace d => ENNReal.ofReal ((F z) ^ 2)))
        < (⊤ : ENNReal))
    (hB_fin :
      MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun t : ℝ =>
          MeasureTheory.lintegral (ν t)
            (fun z : Fin n → DataSpace d =>
              ENNReal.ofReal
                (∑ i : Fin n,
                  gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i))))
        < (⊤ : ENNReal))
    (Fr : ℕ → (Fin n → DataSpace d) → ℝ)
    (hFr_lip : ∀ r : ℕ, LocallyLipschitz (Fr r))
    (L : ℕ → ℝ)
    (hL_nonneg : ∀ r : ℕ, 0 ≤ L r)
    (hL_tendsto : Tendsto L atTop (𝓝 0))
    (hFr_dom : ∀ (r : ℕ) (z : Fin n → DataSpace d), |Fr r z| ≤ |F z|)
    (hFr_pt : ∀ z : Fin n → DataSpace d,
      Tendsto (fun r : ℕ => Fr r z) atTop (𝓝 (F z)))
    (hFr_deriv : ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))),
      (∀ i : Fin n,
        DifferentiableAt ℝ
          (fun y : DataSpace d => F (Function.update z i y)) (z i)) ∧
      (∀ (r : ℕ) (i : Fin n),
        DifferentiableAt ℝ
          (fun y : DataSpace d => Fr r (Function.update z i y)) (z i)) ∧
      (∀ (i : Fin n) (a : Fin d),
        Tendsto
          (fun r : ℕ =>
            pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a)
          atTop
          (𝓝 (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a))) ∧
      (∀ (r : ℕ) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a|
        ≤ |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
            L r * |F z|))
    (R : ((Fin n → DataSpace d) → ℝ) → ℝ → ℝ)
    (hR : ∀ (H : (Fin n → DataSpace d) → ℝ) (t : ℝ),
      R H t =
        (1 - lam) *
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner
                    (fun y : DataSpace d => H (Function.update z i y))
                    (ψtilde t) (z i)) +
          lam *
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                H z * ∑ i : Fin n, ψ t (z i)))
    (hR_meas : ∀ r : ℕ,
      AEStronglyMeasurable (fun t : ℝ => R (Fr r) t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1))),
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (lam = 1 ∨
        Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i))
          (ν t)) ∧
      (lam = 0 ∨
        Integrable
          (fun z : Fin n → DataSpace d =>
            F z * ∑ i : Fin n, ψ t (z i))
          (ν t))) ∧
    AEStronglyMeasurable (fun t : ℝ => R F t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun t : ℝ => R F t) (Set.Ioo (0 : ℝ) 1) volume ∧
    (∀ r : ℕ,
      IntegrableOn
        (fun t : ℝ => |R (Fr r) t - R F t|)
        (Set.Ioo (0 : ℝ) 1) volume) ∧
    Tendsto
      (fun r : ℕ =>
        MeasureTheory.integral (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (fun t : ℝ => |R (Fr r) t - R F t|))
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.079f8b1a176704b8 begin -/
  intro d n hn lam hlam0 hlam1 μ hμ ν hν ψ ψtilde g hg_nonneg hg_int hψ
    F hF_lip hF_int hA_meas hB_meas hA_fin hB_fin Fr hFr_lip L hL_nonneg hL_tendsto
    hFr_dom hFr_pt hFr_deriv R hR hR_meas
  let A : ℝ → ENNReal := fun t =>
    MeasureTheory.lintegral (ν t)
      (fun z : Fin n → DataSpace d => ENNReal.ofReal ((F z) ^ 2))
  let B : ℝ → ENNReal := fun t =>
    MeasureTheory.lintegral (ν t)
      (fun z : Fin n → DataSpace d =>
        ENNReal.ofReal
          (∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)))
  have hA_meas' : AEMeasurable A (volume.restrict (Set.Icc (0 : ℝ) 1)) := hA_meas
  have hB_meas' : AEMeasurable B (volume.restrict (Set.Icc (0 : ℝ) 1)) := hB_meas
  rcases hA_meas' with ⟨A', hA'_meas, hA_ae⟩
  rcases hB_meas' with ⟨B', hB'_meas, hB_ae⟩
  have hA'_fin : MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1)) A' < (⊤ : ENNReal) := by
    rw [← MeasureTheory.lintegral_congr_ae hA_ae]
    exact hA_fin
  have hB'_fin : MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1)) B' < (⊤ : ENNReal) := by
    rw [← MeasureTheory.lintegral_congr_ae hB_ae]
    exact hB_fin
  have hA'_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), A' t < (⊤ : ENNReal) :=
    ae_lt_top hA'_meas (ne_of_lt hA'_fin)
  have hB'_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), B' t < (⊤ : ENNReal) :=
    ae_lt_top hB'_meas (ne_of_lt hB'_fin)
  have hA_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), A t < (⊤ : ENNReal) := by
    filter_upwards [hA'_top, hA_ae] with t ht heq
    simpa [heq] using ht
  have hB_top : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), B t < (⊤ : ENNReal) := by
    filter_upwards [hB'_top, hB_ae] with t ht heq
    simpa [heq] using ht
  have hIoo_subset_Icc : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self
  have hrestrict_le : (volume.restrict (Set.Ioo (0 : ℝ) 1) : Measure ℝ) ≤
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    exact MeasureTheory.Measure.restrict_mono hIoo_subset_Icc (le_refl volume)
  have hA_top_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), A t < (⊤ : ENNReal) :=
    ae_mono hrestrict_le hA_top
  have hB_top_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), B t < (⊤ : ENNReal) :=
    ae_mono hrestrict_le hB_top
  have hψ_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧
      (ψ t =ᵐ[μ t] ψtilde t) ∧
      (MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t)) :=
    ae_mono hrestrict_le hψ
  have hg_int_Ioo : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    hg_int.mono_set Set.Ioo_subset_Icc_self
  let E : ℝ → ENNReal := fun t =>
    MeasureTheory.lintegral (μ t) (fun x : DataSpace d => ENNReal.ofReal ((ψtilde t x) ^ 2))
  let G : ℝ → ENNReal := fun t =>
    MeasureTheory.lintegral (μ t) (fun x : DataSpace d => ENNReal.ofReal (gradSq (ψtilde t) x))
  have hF_cont : Continuous (F : (Fin n → DataSpace d) → ℝ) := hF_lip.continuous
  have hF2_int : ∀ t : ℝ, A t < (⊤ : ENNReal) →
      Integrable (fun z : Fin n → DataSpace d => (F z) ^ 2) (ν t) := by
    intro t hAt
    have hcont : Continuous (fun z : Fin n → DataSpace d => (F z) ^ 2) := hF_cont.pow 2
    have hae0 : 0 ≤ᶠ[ae (ν t)] (fun z : Fin n → DataSpace d => (F z) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg (F z))
    exact ⟨hcont.aestronglyMeasurable, (MeasureTheory.hasFiniteIntegral_iff_ofReal hae0).2 hAt⟩
  have hA_real : ∀ t : ℝ, A t < (⊤ : ENNReal) →
      MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => (F z) ^ 2) = (A t).toReal := by
    intro t hAt
    have hint := hF2_int t hAt
    have hae0 : 0 ≤ᶠ[ae (ν t)] (fun z : Fin n → DataSpace d => (F z) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg (F z))
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae0
    have hint_nonneg : 0 ≤ MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => (F z) ^ 2) :=
      MeasureTheory.integral_nonneg (fun z => sq_nonneg (F z))
    calc
      MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => (F z) ^ 2)
          = ENNReal.toReal (ENNReal.ofReal
              (MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => (F z) ^ 2))) := by
              rw [ENNReal.toReal_ofReal hint_nonneg]
      _ = ENNReal.toReal (A t) := by rw [hEq]
  have hA_toReal_ae : (fun t : ℝ => (A t).toReal) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun t : ℝ => (A' t).toReal) := by
    filter_upwards [hA_ae] with t ht
    rw [ht]
  have hB_toReal_ae : (fun t : ℝ => (B t).toReal) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun t : ℝ => (B' t).toReal) := by
    filter_upwards [hB_ae] with t ht
    rw [ht]
  have hA_toReal_asm : AEStronglyMeasurable (fun t : ℝ => (A t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ((ENNReal.measurable_toReal.comp hA'_meas).aestronglyMeasurable).congr hA_toReal_ae.symm
  have hB_toReal_asm : AEStronglyMeasurable (fun t : ℝ => (B t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ((ENNReal.measurable_toReal.comp hB'_meas).aestronglyMeasurable).congr hB_toReal_ae.symm
  have hA_toReal_fin : HasFiniteIntegral (fun t : ℝ => (A t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    apply (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun t => ENNReal.toReal_nonneg))).2
    have hlin : MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun t : ℝ => ENNReal.ofReal ((A t).toReal)) =
        MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1)) A := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hA_top] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    rw [hlin]
    exact hA_fin
  have hB_toReal_fin : HasFiniteIntegral (fun t : ℝ => (B t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    apply (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun t => ENNReal.toReal_nonneg))).2
    have hlin : MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun t : ℝ => ENNReal.ofReal ((B t).toReal)) =
        MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1)) B := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hB_top] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    rw [hlin]
    exact hB_fin
  have hA_toReal_int_Icc : Integrable (fun t : ℝ => (A t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨hA_toReal_asm, hA_toReal_fin⟩
  have hB_toReal_int_Icc : Integrable (fun t : ℝ => (B t).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨hB_toReal_asm, hB_toReal_fin⟩
  have hA_toReal_int_Ioo : IntegrableOn (fun t : ℝ => (A t).toReal) (Set.Ioo (0 : ℝ) 1) volume :=
    hA_toReal_int_Icc.mono_measure hrestrict_le
  have hB_toReal_int_Ioo : IntegrableOn (fun t : ℝ => (B t).toReal) (Set.Ioo (0 : ℝ) 1) volume :=
    hB_toReal_int_Icc.mono_measure hrestrict_le
  have hdom_int_Ioo : IntegrableOn
      (fun t : ℝ => (A t).toReal + (B t).toReal + g t) (Set.Ioo (0 : ℝ) 1) volume :=
    (hA_toReal_int_Ioo.add hB_toReal_int_Ioo).add hg_int_Ioo
  have hOneMinusNonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hgradSq_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
    intro f x
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv f x a))
  have hE_top_of_pos : ∀ t : ℝ, 0 < lam →
      MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t) →
      E t < (⊤ : ENNReal) := by
    intro t hlam_pos henergy
    have hEnergy_lt : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d =>
          ENNReal.ofReal
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        < (⊤ : ENNReal) := lt_of_le_of_lt henergy ENNReal.ofReal_lt_top
    have hlow : (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) ≤
        (fun x : DataSpace d =>
          ENNReal.ofReal (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_right
        (mul_nonneg hOneMinusNonneg (hgradSq_nonneg (ψtilde t) x))
    have hlin_lam : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) < (⊤ : ENNReal) :=
      lt_of_le_of_lt (MeasureTheory.lintegral_mono hlow) hEnergy_lt
    have hmul_lin : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) =
        ENNReal.ofReal lam * E t := by
      calc
        MeasureTheory.lintegral (μ t)
            (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2))
            = MeasureTheory.lintegral (μ t)
                (fun x : DataSpace d =>
                  ENNReal.ofReal lam * ENNReal.ofReal ((ψtilde t x) ^ 2)) := by
                refine MeasureTheory.lintegral_congr ?_
                intro x
                exact ENNReal.ofReal_mul hlam0
        _ = ENNReal.ofReal lam * E t := by
                exact MeasureTheory.lintegral_const_mul' (ENNReal.ofReal lam)
                  (fun x : DataSpace d => ENNReal.ofReal ((ψtilde t x) ^ 2))
                  ENNReal.ofReal_ne_top
    rw [hmul_lin] at hlin_lam
    rcases ENNReal.mul_lt_top_iff.mp hlin_lam with hboth | hzero | hEzero
    · exact hboth.2
    · exact absurd hzero ((ENNReal.ofReal_ne_zero_iff).2 hlam_pos)
    · rw [hEzero]
      exact ENNReal.zero_lt_top
  have hG_top_of_pos : ∀ t : ℝ, 0 < 1 - lam →
      MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t) →
      G t < (⊤ : ENNReal) := by
    intro t hcoef_pos henergy
    have hEnergy_lt : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d =>
          ENNReal.ofReal
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        < (⊤ : ENNReal) := lt_of_le_of_lt henergy ENNReal.ofReal_lt_top
    have hlow : (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) ≤
        (fun x : DataSpace d =>
          ENNReal.ofReal (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_left (mul_nonneg hlam0 (sq_nonneg (ψtilde t x)))
    have hlin_coef : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) <
        (⊤ : ENNReal) :=
      lt_of_le_of_lt (MeasureTheory.lintegral_mono hlow) hEnergy_lt
    have hmul_lin : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) =
        ENNReal.ofReal (1 - lam) * G t := by
      calc
        MeasureTheory.lintegral (μ t)
            (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x))
            = MeasureTheory.lintegral (μ t)
                (fun x : DataSpace d =>
                  ENNReal.ofReal (1 - lam) * ENNReal.ofReal (gradSq (ψtilde t) x)) := by
                refine MeasureTheory.lintegral_congr ?_
                intro x
                exact ENNReal.ofReal_mul hOneMinusNonneg
        _ = ENNReal.ofReal (1 - lam) * G t := by
                exact MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (1 - lam))
                  (fun x : DataSpace d => ENNReal.ofReal (gradSq (ψtilde t) x))
                  ENNReal.ofReal_ne_top
    rw [hmul_lin] at hlin_coef
    rcases ENNReal.mul_lt_top_iff.mp hlin_coef with hboth | hzero | hGzero
    · exact hboth.2
    · exact absurd hzero ((ENNReal.ofReal_ne_zero_iff).2 hcoef_pos)
    · rw [hGzero]
      exact ENNReal.zero_lt_top
  have hpderiv_meas : ∀ (f : DataSpace d → ℝ) (a : Fin d),
      Measurable (fun x : DataSpace d => pderiv f x a) := by
    intro f a
    have hfd : Measurable (fun x : DataSpace d => fderiv ℝ f x) := measurable_fderiv ℝ f
    have hev : Continuous (fun L : DataSpace d →L[ℝ] ℝ => L (Pi.single a (1 : ℝ))) := by
      continuity
    exact hev.measurable.comp hfd
  have hgradSq_meas : ∀ f : DataSpace d → ℝ, Measurable (gradSq f) := by
    intro f
    unfold gradSq
    measurability
  have hpsi2_int : ∀ t : ℝ, Continuous (ψtilde t) → E t < (⊤ : ENNReal) →
      Integrable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
    intro t hcont hEt
    have hasm : AEStronglyMeasurable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) :=
      (hcont.pow 2).aestronglyMeasurable
    have hnn : 0 ≤ᶠ[ae (μ t)] (fun x : DataSpace d => (ψtilde t x) ^ 2) :=
      Filter.Eventually.of_forall (fun x => sq_nonneg (ψtilde t x))
    exact ⟨hasm, (MeasureTheory.hasFiniteIntegral_iff_ofReal hnn).2 hEt⟩
  have hG_int : ∀ t : ℝ, G t < (⊤ : ENNReal) →
      Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
    intro t hGt
    have hasm : AEStronglyMeasurable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) :=
      (hgradSq_meas (ψtilde t)).aestronglyMeasurable
    have hnn : 0 ≤ᶠ[ae (μ t)] (fun x : DataSpace d => gradSq (ψtilde t) x) :=
      Filter.Eventually.of_forall (hgradSq_nonneg (ψtilde t))
    exact ⟨hasm, (MeasureTheory.hasFiniteIntegral_iff_ofReal hnn).2 hGt⟩
  have hE_real : ∀ t : ℝ, Continuous (ψtilde t) → E t < (⊤ : ENNReal) →
      MeasureTheory.integral (μ t) (fun x : DataSpace d => (ψtilde t x) ^ 2) = (E t).toReal := by
    intro t hcont hEt
    have hint := hpsi2_int t hcont hEt
    have hae0 : 0 ≤ᶠ[ae (μ t)] (fun x : DataSpace d => (ψtilde t x) ^ 2) :=
      Filter.Eventually.of_forall (fun x => sq_nonneg (ψtilde t x))
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae0
    have hint_nonneg : 0 ≤ MeasureTheory.integral (μ t)
        (fun x : DataSpace d => (ψtilde t x) ^ 2) :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg (ψtilde t x))
    calc
      MeasureTheory.integral (μ t) (fun x : DataSpace d => (ψtilde t x) ^ 2)
          = ENNReal.toReal (ENNReal.ofReal
              (MeasureTheory.integral (μ t) (fun x : DataSpace d => (ψtilde t x) ^ 2))) := by
              rw [ENNReal.toReal_ofReal hint_nonneg]
      _ = ENNReal.toReal (E t) := by rw [hEq]
  have hG_real : ∀ t : ℝ, G t < (⊤ : ENNReal) →
      MeasureTheory.integral (μ t) (fun x : DataSpace d => gradSq (ψtilde t) x) = (G t).toReal := by
    intro t hGt
    have hint := hG_int t hGt
    have hae0 : 0 ≤ᶠ[ae (μ t)] (fun x : DataSpace d => gradSq (ψtilde t) x) :=
      Filter.Eventually.of_forall (hgradSq_nonneg (ψtilde t))
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae0
    have hint_nonneg : 0 ≤ MeasureTheory.integral (μ t)
        (fun x : DataSpace d => gradSq (ψtilde t) x) :=
      MeasureTheory.integral_nonneg (hgradSq_nonneg (ψtilde t))
    calc
      MeasureTheory.integral (μ t) (fun x : DataSpace d => gradSq (ψtilde t) x)
          = ENNReal.toReal (ENNReal.ofReal
              (MeasureTheory.integral (μ t) (fun x : DataSpace d => gradSq (ψtilde t) x))) := by
              rw [ENNReal.toReal_ofReal hint_nonneg]
      _ = ENNReal.toReal (G t) := by rw [hEq]
  have hν_prob : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (ν t) := by
    intro t ht
    rw [hν t]
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    infer_instance
  have hν_eval_map : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin n,
      MeasureTheory.Measure.map (Function.eval i) (ν t) = μ t := by
    intro t ht i
    rw [hν t]
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    rw [MeasureTheory.Measure.pi_map_eval (fun _ : Fin n => μ t) i]
    simp
  have hcoord_int : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (i : Fin n) (φ : DataSpace d → ℝ),
      Measurable φ → (∀ x : DataSpace d, 0 ≤ φ x) → Integrable φ (μ t) →
      Integrable (fun z : Fin n → DataSpace d => φ (z i)) (ν t) := by
    intro t ht i φ hφ hφ0 hφ_int
    have heval_meas : Measurable (Function.eval i : (Fin n → DataSpace d) → DataSpace d) :=
      (continuous_apply i).measurable
    have hφ_eval_asm : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d => φ (z i)) (ν t) :=
      (hφ.comp heval_meas).aestronglyMeasurable
    have hfmeas : Measurable (fun y : DataSpace d => ENNReal.ofReal (φ y)) :=
      ENNReal.measurable_ofReal.comp hφ
    have hlin : MeasureTheory.lintegral (ν t)
        (fun z : Fin n → DataSpace d => ENNReal.ofReal (φ (z i))) =
        MeasureTheory.lintegral (μ t) (fun y : DataSpace d => ENNReal.ofReal (φ y)) := by
      calc
        MeasureTheory.lintegral (ν t)
            (fun z : Fin n → DataSpace d => ENNReal.ofReal (φ (z i)))
            = MeasureTheory.lintegral
                (MeasureTheory.Measure.map (Function.eval i) (ν t))
                (fun y : DataSpace d => ENNReal.ofReal (φ y)) := by
              exact (MeasureTheory.lintegral_map
                (μ := ν t)
                (g := (Function.eval i : (Fin n → DataSpace d) → DataSpace d))
                (f := fun y : DataSpace d => ENNReal.ofReal (φ y))
                hfmeas heval_meas).symm
        _ = MeasureTheory.lintegral (μ t) (fun y : DataSpace d => ENNReal.ofReal (φ y)) := by
              rw [hν_eval_map t ht i]
    have hnn : 0 ≤ᶠ[ae (ν t)] (fun z : Fin n → DataSpace d => φ (z i)) :=
      Filter.Eventually.of_forall (fun z => hφ0 (z i))
    exact ⟨hφ_eval_asm, (MeasureTheory.hasFiniteIntegral_iff_ofReal hnn).2 (by
      rw [hlin]
      exact hφ_int.lintegral_lt_top)⟩
  have hcoord_integral : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (i : Fin n) (φ : DataSpace d → ℝ),
      Measurable φ → (∀ x : DataSpace d, 0 ≤ φ x) → Integrable φ (μ t) →
      MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => φ (z i)) =
        MeasureTheory.integral (μ t) φ := by
    intro t ht i φ hφ hφ0 hφ_int
    have heval_meas : Measurable (Function.eval i : (Fin n → DataSpace d) → DataSpace d) :=
      (continuous_apply i).measurable
    have hφ_asm : AEStronglyMeasurable φ
        (MeasureTheory.Measure.map (Function.eval i) (ν t)) := by
      rw [hν_eval_map t ht i]
      exact hφ_int.1
    calc
      MeasureTheory.integral (ν t) (fun z : Fin n → DataSpace d => φ (z i))
          = MeasureTheory.integral
              (MeasureTheory.Measure.map (Function.eval i) (ν t)) φ := by
            exact (MeasureTheory.integral_map
              (μ := ν t)
              (φ := (Function.eval i : (Fin n → DataSpace d) → DataSpace d))
              heval_meas.aemeasurable hφ_asm).symm
      _ = MeasureTheory.integral (μ t) φ := by rw [hν_eval_map t ht i]
  have pi_ac_of_ac : ∀ (k : ℕ) (ρ : Fin k → Measure (DataSpace d)),
      (∀ i : Fin k, IsProbabilityMeasure (ρ i)) →
      (∀ i : Fin k, ρ i ≪ (volume : Measure (DataSpace d))) →
      MeasureTheory.Measure.pi ρ ≪
        MeasureTheory.Measure.pi (fun _ : Fin k => (volume : Measure (DataSpace d))) := by
    intro k
    induction k with
    | zero =>
        intro ρ hprob hac
        refine fun {s} hsvol => ?_
        by_cases hne : s.Nonempty
        · rcases hne with ⟨x, hx⟩
          have hs_univ : s = Set.univ := by
            ext y
            refine ⟨fun _ => trivial, fun _ => ?_⟩
            rw [show y = x from Subsingleton.elim y x]
            exact hx
          rw [hs_univ] at hsvol
          have huniv : MeasureTheory.Measure.pi
              (fun _ : Fin 0 => (volume : Measure (DataSpace d))) Set.univ = 1 := by
            rw [MeasureTheory.Measure.pi_univ]
            simp
          rw [huniv] at hsvol
          exact absurd hsvol one_ne_zero
        · have hs_empty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          rw [hs_empty]
          simp
    | succ k ih =>
        intro ρ hprob hac
        let ρ' : Fin k → Measure (DataSpace d) := fun j => ρ (Fin.succAbove (0 : Fin (k + 1)) j)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => DataSpace d) 0
        have hprob' : ∀ j : Fin k, IsProbabilityMeasure (ρ' j) := fun j => hprob _
        have hac' : ∀ j : Fin k, ρ' j ≪ (volume : Measure (DataSpace d)) := fun j => hac _
        have hrest := ih ρ' hprob' hac'
        have hprod : (ρ 0).prod (MeasureTheory.Measure.pi ρ') ≪
            (volume : Measure (DataSpace d)).prod
              (MeasureTheory.Measure.pi (fun _ : Fin k => (volume : Measure (DataSpace d)))) :=
          MeasureTheory.Measure.AbsolutelyContinuous.prod (hac 0) hrest
        have hmpρ := measurePreserving_piFinSuccAbove ρ (0 : Fin (k + 1))
        have hmpvol := measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) => (volume : Measure (DataSpace d))) (0 : Fin (k + 1))
        have hpush := hprod.map (e.symm).measurable_toFun
        have hmapρ : MeasureTheory.Measure.map (⇑e) (MeasureTheory.Measure.pi ρ) =
            (ρ 0).prod (MeasureTheory.Measure.pi ρ') := hmpρ.map_eq
        have hmapvol : MeasureTheory.Measure.map (⇑e)
              (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) => (volume : Measure (DataSpace d)))) =
            (volume : Measure (DataSpace d)).prod
              (MeasureTheory.Measure.pi (fun _ : Fin k => (volume : Measure (DataSpace d)))) :=
          hmpvol.map_eq
        rw [← hmapρ, ← hmapvol] at hpush
        change MeasureTheory.Measure.map (⇑e.symm.toEquiv)
              (MeasureTheory.Measure.map (⇑e.toEquiv) (MeasureTheory.Measure.pi ρ)) ≪
            MeasureTheory.Measure.map (⇑e.symm.toEquiv)
              (MeasureTheory.Measure.map (⇑e.toEquiv)
                (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) =>
                  (volume : Measure (DataSpace d))))) at hpush
        rw [MeasureTheory.Measure.map_map (e.symm).measurable_toFun e.measurable_toFun] at hpush
        simpa [Function.comp_def, MeasureTheory.Measure.map_id] using hpush
  have hν_ac : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ν t ≪ MeasureTheory.Measure.pi
        (fun _ : Fin n => (volume : Measure (DataSpace d))) := by
    intro t ht
    have h := pi_ac_of_ac n (fun _ : Fin n => μ t)
      (fun _ => (hμ t ht).1) (fun _ => (hμ t ht).2.1)
    simpa [hν t] using h
  have hFr_deriv_ν : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ᵐ z ∂(ν t),
      (∀ i : Fin n,
        DifferentiableAt ℝ
          (fun y : DataSpace d => F (Function.update z i y)) (z i)) ∧
      (∀ (r : ℕ) (i : Fin n),
        DifferentiableAt ℝ
          (fun y : DataSpace d => Fr r (Function.update z i y)) (z i)) ∧
      (∀ (i : Fin n) (a : Fin d),
        Tendsto
          (fun r : ℕ =>
            pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a)
          atTop
          (𝓝 (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a))) ∧
      (∀ (r : ℕ) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a|
        ≤ |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
            L r * |F z|) := by
    intro t ht
    exact (hν_ac t ht).ae_le hFr_deriv
  have slice_pderiv_aemeasurable :
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀
        (G : (Fin n → DataSpace d) → ℝ), Continuous G →
        (∀ᵐ z ∂(ν t),
          ∀ i : Fin n,
            DifferentiableAt ℝ
              (fun y : DataSpace d => G (Function.update z i y)) (z i)) →
        ∀ (i : Fin n) (a : Fin d),
          AEMeasurable
            (fun z : Fin n → DataSpace d =>
              pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a)
            (ν t) := by
    intro t ht G hG hderiv i a
    let v : DataSpace d := Pi.single a (1 : ℝ)
    let e : Fin n → DataSpace d := Pi.single i v
    let Q : ℝ → (Fin n → DataSpace d) → ℝ := fun s z =>
      s⁻¹ * (G (Function.update z i (z i + s • v)) - G z)
    have hQmeas : ∀ s : ℝ, AEMeasurable (Q s) (ν t) := by
      intro s
      have hfeq : Q s = fun z : Fin n → DataSpace d =>
          s⁻¹ * (G (z + s • e) - G z) := by
        funext z
        have heq : z + s • e = Function.update z i (z i + s • v) := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [e, Function.update]
          · simp [e, Function.update, hji]
        rw [show Q s z = s⁻¹ * (G (Function.update z i (z i + s • v)) - G z) from rfl,
            ← heq]
      rw [hfeq]
      have hcontG : Continuous (fun z : Fin n → DataSpace d => G (z + s • e)) :=
        hG.comp (continuous_id.add continuous_const)
      have hcont : Continuous (fun z : Fin n → DataSpace d =>
          s⁻¹ * (G (z + s • e) - G z)) :=
        continuous_const.mul (hcontG.sub hG)
      exact hcont.measurable.aemeasurable
    refine aemeasurable_of_tendsto_metrizable_ae (u := 𝓝[≠] (0 : ℝ)) (f := Q) ?_ ?_
    · exact hQmeas
    · filter_upwards [hderiv] with z hz
      have hdiff := hz i
      let f : DataSpace d → ℝ := fun y => G (Function.update z i y)
      have hline := (hdiff.hasFDerivAt).hasLineDerivAt v
      have hlim := HasLineDerivAt.tendsto_slope_zero hline
      simpa [Q, f, v, pderiv] using hlim
  have hBF_asm : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ z ∂(ν t),
        ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i)) →
      AEStronglyMeasurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) (ν t) := by
    intro t ht hderivF
    have hp : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) (ν t) :=
      fun i a => slice_pderiv_aemeasurable t ht F hF_cont hderivF i a
    have hgrad_i : ∀ i : Fin n,
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) (ν t) := by
      intro i
      unfold gradSq
      exact Finset.aemeasurable_fun_sum Finset.univ (fun a _ =>
        (continuous_pow 2).measurable.comp_aemeasurable (hp i a))
    have hae : AEMeasurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) (ν t) :=
      Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hgrad_i i)
    exact hae.aestronglyMeasurable
  have hBF_int : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ z ∂(ν t),
        ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i)) →
      B t < (⊤ : ENNReal) →
      Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) (ν t) := by
    intro t ht hderivF hBt
    have hasm := hBF_asm t ht hderivF
    have hnn : 0 ≤ᶠ[ae (ν t)]
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) :=
      Filter.Eventually.of_forall (fun z =>
        Finset.sum_nonneg (fun i _ => hgradSq_nonneg _ (z i)))
    exact ⟨hasm, (MeasureTheory.hasFiniteIntegral_iff_ofReal hnn).2 hBt⟩
  have hBF_real : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ z ∂(ν t),
        ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i)) →
      B t < (⊤ : ENNReal) →
      MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) =
        (B t).toReal := by
    intro t ht hderivF hBt
    have hint := hBF_int t ht hderivF hBt
    have hae0 : 0 ≤ᶠ[ae (ν t)]
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) :=
      Filter.Eventually.of_forall (fun z =>
        Finset.sum_nonneg (fun i _ => hgradSq_nonneg _ (z i)))
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae0
    have hint_nonneg : 0 ≤ MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) :=
      MeasureTheory.integral_nonneg (fun z =>
        Finset.sum_nonneg (fun i _ => hgradSq_nonneg _ (z i)))
    calc
      MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i))
          = ENNReal.toReal (ENNReal.ofReal
              (MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)))) := by
              rw [ENNReal.toReal_ofReal hint_nonneg]
      _ = ENNReal.toReal (B t) := by rw [hEq]
  have hpsiSum2 : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → Continuous (ψtilde t) →
      E t < (⊤ : ENNReal) →
      Integrable (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ψtilde t (z i)) ^ 2) (ν t) ∧
        MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            (∑ i : Fin n, ψtilde t (z i)) ^ 2) ≤
          (n : ℝ) ^ 2 * (E t).toReal := by
    intro t ht hcont hEt
    have hpsi2μ := hpsi2_int t hcont hEt
    have hφmeas : Measurable (fun x : DataSpace d => (ψtilde t x) ^ 2) :=
      (hcont.pow 2).measurable
    have hcoord : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => (ψtilde t (z i)) ^ 2) (ν t) :=
      fun i => hcoord_int t ht i (fun x => (ψtilde t x) ^ 2) hφmeas
        (fun x => sq_nonneg (ψtilde t x)) hpsi2μ
    have hsum_int : Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, (ψtilde t (z i)) ^ 2) (ν t) :=
      MeasureTheory.integrable_finset_sum Finset.univ
        (fun i _ => hcoord i)
    have hcoord_eq : ∀ i : Fin n,
        MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d => (ψtilde t (z i)) ^ 2) =
          (E t).toReal := by
      intro i
      rw [hcoord_integral t ht i (fun x => (ψtilde t x) ^ 2) hφmeas
        (fun x => sq_nonneg (ψtilde t x)) hpsi2μ,
        hE_real t hcont hEt]
    have hsum_integral : MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, (ψtilde t (z i)) ^ 2) = (n : ℝ) * (E t).toReal := by
      rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hcoord i)]
      simp [hcoord_eq]
    have hbound_int : Integrable
        (fun z : Fin n → DataSpace d =>
          (n : ℝ) * ∑ i : Fin n, (ψtilde t (z i)) ^ 2) (ν t) :=
      MeasureTheory.Integrable.const_mul hsum_int (n : ℝ)
    have hS_cont : Continuous (fun z : Fin n → DataSpace d =>
        ∑ i : Fin n, ψtilde t (z i)) :=
      continuous_finset_sum Finset.univ
        (fun i _ => hcont.comp (continuous_apply i))
    have hS2_asm : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ψtilde t (z i)) ^ 2) (ν t) :=
      (hS_cont.pow 2).aestronglyMeasurable
    have hS_bound : ∀ᵐ z ∂(ν t),
        ‖(∑ i : Fin n, ψtilde t (z i)) ^ 2‖ ≤
          (n : ℝ) * ∑ i : Fin n, (ψtilde t (z i)) ^ 2 := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa using (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => ψtilde t (z i)))
    have hS2_int : Integrable
        (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ψtilde t (z i)) ^ 2) (ν t) :=
      hbound_int.mono' hS2_asm hS_bound
    have hmono : (fun z : Fin n → DataSpace d =>
          (∑ i : Fin n, ψtilde t (z i)) ^ 2) ≤ᵐ[ν t]
        (fun z : Fin n → DataSpace d =>
          (n : ℝ) * ∑ i : Fin n, (ψtilde t (z i)) ^ 2) := by
      filter_upwards [hS_bound] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hz
      exact hz
    refine ⟨hS2_int, ?_⟩
    calc
      MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            (∑ i : Fin n, ψtilde t (z i)) ^ 2)
          ≤ MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                (n : ℝ) * ∑ i : Fin n, (ψtilde t (z i)) ^ 2) :=
            MeasureTheory.integral_mono_ae hS2_int hbound_int hmono
      _ = (n : ℝ) * MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n, (ψtilde t (z i)) ^ 2) :=
            MeasureTheory.integral_const_mul (n : ℝ) _
      _ = (n : ℝ) ^ 2 * (E t).toReal := by
            rw [hsum_integral]
            ring
  have hψ_coord_ae : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ψ t =ᵐ[μ t] ψtilde t →
      ∀ᵐ z ∂(ν t), ∀ i : Fin n, ψ t (z i) = ψtilde t (z i) := by
    intro t ht hψeq
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hv := MeasureTheory.Measure.ae_eq_pi
      (μ := fun _ : Fin n => μ t)
      (f := fun _ : Fin n => ψ t)
      (f' := fun _ : Fin n => ψtilde t)
      (fun _ => hψeq)
    have hv' : (fun z : Fin n → DataSpace d => fun i : Fin n => ψ t (z i)) =ᵐ[ν t]
        (fun z : Fin n → DataSpace d => fun i : Fin n => ψtilde t (z i)) := by
      rw [hν t]
      exact hv
    filter_upwards [hv'] with z hz i
    exact congrFun hz i
  have hgradSum : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      G t < (⊤ : ENNReal) →
      Integrable (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, gradSq (ψtilde t) (z i)) (ν t) ∧
        MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, gradSq (ψtilde t) (z i)) =
          (n : ℝ) * (G t).toReal := by
    intro t ht hGt
    have hGmu := hG_int t hGt
    have hgrad_meas : Measurable (gradSq (ψtilde t)) := hgradSq_meas (ψtilde t)
    have hcoord : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => gradSq (ψtilde t) (z i)) (ν t) :=
      fun i => hcoord_int t ht i (gradSq (ψtilde t)) hgrad_meas
        (hgradSq_nonneg (ψtilde t)) hGmu
    have hsum_int : Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, gradSq (ψtilde t) (z i)) (ν t) :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hcoord i)
    have hcoord_eq : ∀ i : Fin n,
        MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d => gradSq (ψtilde t) (z i)) =
          (G t).toReal := by
      intro i
      rw [hcoord_integral t ht i (gradSq (ψtilde t)) hgrad_meas
        (hgradSq_nonneg (ψtilde t)) hGmu, hG_real t hGt]
    refine ⟨hsum_int, ?_⟩
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hcoord i)]
    simp [hcoord_eq]
  have abs_prod_le : ∀ a b : ℝ, |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    intro a b
    have h2 : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
      rw [abs_mul]
      have ha : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith [sq_nonneg (|a| - |b|)]
    linarith
  have abs_doubleSum_le : ∀ (u v : Fin n → Fin d → ℝ),
      |∑ i : Fin n, ∑ a : Fin d, u i a * v i a| ≤
        ((∑ i : Fin n, ∑ a : Fin d, (u i a) ^ 2) +
          (∑ i : Fin n, ∑ a : Fin d, (v i a) ^ 2)) / 2 := by
    intro u v
    calc
      |∑ i : Fin n, ∑ a : Fin d, u i a * v i a|
          ≤ ∑ i : Fin n, |∑ a : Fin d, u i a * v i a| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ a : Fin d, |u i a * v i a| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ a : Fin d, ((u i a) ^ 2 + (v i a) ^ 2) / 2 :=
            Finset.sum_le_sum (fun i _ =>
              Finset.sum_le_sum (fun a _ => abs_prod_le _ _))
      _ = ((∑ i : Fin n, ∑ a : Fin d, (u i a) ^ 2) +
            (∑ i : Fin n, ∑ a : Fin d, (v i a) ^ 2)) / 2 := by
            simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
  have hE_toReal_le_g : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → E t < (⊤ : ENNReal) →
      MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t) →
      lam * (E t).toReal ≤ g t := by
    intro t ht hEt henergy
    have hlow : (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) ≤
        (fun x : DataSpace d =>
          ENNReal.ofReal (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_right
        (mul_nonneg hOneMinusNonneg (hgradSq_nonneg (ψtilde t) x))
    have hle : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) ≤
        ENNReal.ofReal (g t) := (MeasureTheory.lintegral_mono hlow).trans henergy
    have hmul_lin : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2)) =
        ENNReal.ofReal lam * E t := by
      calc
        MeasureTheory.lintegral (μ t)
            (fun x : DataSpace d => ENNReal.ofReal (lam * (ψtilde t x) ^ 2))
            = MeasureTheory.lintegral (μ t)
                (fun x : DataSpace d =>
                  ENNReal.ofReal lam * ENNReal.ofReal ((ψtilde t x) ^ 2)) := by
                refine MeasureTheory.lintegral_congr ?_
                intro x
                exact ENNReal.ofReal_mul hlam0
        _ = ENNReal.ofReal lam * E t := by
                exact MeasureTheory.lintegral_const_mul' (ENNReal.ofReal lam)
                  (fun x : DataSpace d => ENNReal.ofReal ((ψtilde t x) ^ 2))
                  ENNReal.ofReal_ne_top
    rw [hmul_lin] at hle
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam0,
      ENNReal.toReal_ofReal (hg_nonneg t ht)] using hto
  have hG_toReal_le_g : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → G t < (⊤ : ENNReal) →
      MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t) →
      (1 - lam) * (G t).toReal ≤ g t := by
    intro t ht hGt henergy
    have hlow : (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) ≤
        (fun x : DataSpace d =>
          ENNReal.ofReal (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_left (mul_nonneg hlam0 (sq_nonneg (ψtilde t x)))
    have hle : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) ≤
        ENNReal.ofReal (g t) := (MeasureTheory.lintegral_mono hlow).trans henergy
    have hmul_lin : MeasureTheory.lintegral (μ t)
        (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x)) =
        ENNReal.ofReal (1 - lam) * G t := by
      calc
        MeasureTheory.lintegral (μ t)
            (fun x : DataSpace d => ENNReal.ofReal ((1 - lam) * gradSq (ψtilde t) x))
            = MeasureTheory.lintegral (μ t)
                (fun x : DataSpace d =>
                  ENNReal.ofReal (1 - lam) * ENNReal.ofReal (gradSq (ψtilde t) x)) := by
                refine MeasureTheory.lintegral_congr ?_
                intro x
                exact ENNReal.ofReal_mul hOneMinusNonneg
        _ = ENNReal.ofReal (1 - lam) * G t := by
                exact MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (1 - lam))
                  (fun x : DataSpace d => ENNReal.ofReal (gradSq (ψtilde t) x))
                  ENNReal.ofReal_ne_top
    rw [hmul_lin] at hle
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hOneMinusNonneg,
      ENNReal.toReal_ofReal (hg_nonneg t ht)] using hto
  have hSψ_cont : ∀ (t : ℝ), Continuous (ψtilde t) →
      Continuous (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
    intro t hcont
    exact continuous_finset_sum Finset.univ
      (fun i _ => hcont.comp (continuous_apply i))
  have hscore_int : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → Continuous (ψtilde t) →
      ψ t =ᵐ[μ t] ψtilde t → A t < (⊤ : ENNReal) → E t < (⊤ : ENNReal) →
      Integrable
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, ψ t (z i)) (ν t) := by
    intro t ht hcont hψeq hAt hEt
    have hF2 := hF2_int t hAt
    have hS2 := (hpsiSum2 t ht hcont hEt).1
    have hScont := hSψ_cont t hcont
    let S : (Fin n → DataSpace d) → ℝ := fun z => ∑ i : Fin n, ψtilde t (z i)
    have hbound_int : Integrable
        (fun z : Fin n → DataSpace d => ((F z) ^ 2 + (S z) ^ 2) / 2) (ν t) := by
      have h := (hF2.add hS2).const_mul ((1 : ℝ) / 2)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hprod_asm : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d => F z * S z) (ν t) :=
      (hF_cont.mul hScont).aestronglyMeasurable
    have hprod_bound : ∀ᵐ z ∂(ν t),
        ‖F z * S z‖ ≤ ((F z) ^ 2 + (S z) ^ 2) / 2 := by
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact abs_prod_le (F z) (S z)
    have hprod_int : Integrable (fun z : Fin n → DataSpace d => F z * S z) (ν t) :=
      hbound_int.mono' hprod_asm hprod_bound
    have hcoord := hψ_coord_ae t ht hψeq
    have hae_eq : (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, ψ t (z i)) =ᵐ[ν t]
        (fun z : Fin n → DataSpace d => F z * S z) := by
      filter_upwards [hcoord] with z hz
      have hsum : (∑ i : Fin n, ψ t (z i)) = ∑ i : Fin n, ψtilde t (z i) :=
        Finset.sum_congr rfl (fun i _ => hz i)
      simp [S, hsum]
    exact hprod_int.congr hae_eq.symm
  have hgradF_int : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ z ∂(ν t),
        ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i)) →
      B t < (⊤ : ENNReal) → G t < (⊤ : ENNReal) →
      Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) (ν t) := by
    intro t ht hderivF hBt hGt
    have hBF := hBF_int t ht hderivF hBt
    have hGS := (hgradSum t ht hGt).1
    have hbound_int : Integrable
        (fun z : Fin n → DataSpace d =>
          ((∑ i : Fin n,
              gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
            (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2) (ν t) := by
      have h := (hBF.add hGS).const_mul ((1 : ℝ) / 2)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hpF : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) (ν t) :=
      fun i a => slice_pderiv_aemeasurable t ht F hF_cont hderivF i a
    have hpψ : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d => pderiv (ψtilde t) (z i) a) (ν t) := by
      intro i a
      exact ((hpderiv_meas (ψtilde t) a).comp (continuous_apply i).measurable).aemeasurable
    have hmul_ae : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a *
              pderiv (ψtilde t) (z i) a) (ν t) := by
      intro i a
      exact (hpF i a).mul (hpψ i a)
    have hinner_ae : ∀ i : Fin n,
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            ∑ a : Fin d,
              pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a *
                pderiv (ψtilde t) (z i) a) (ν t) := by
      intro i
      exact Finset.aemeasurable_fun_sum Finset.univ (fun a _ => hmul_ae i a)
    have hpair_ae : AEMeasurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) (ν t) := by
      unfold gradInner
      exact Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hinner_ae i)
    have hpair_asm := hpair_ae.aestronglyMeasurable
    have hbound : ∀ᵐ z ∂(ν t),
        ‖(∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i))‖ ≤
          ((∑ i : Fin n,
              gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
            (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2 := by
      filter_upwards with z
      rw [Real.norm_eq_abs]
      have h := abs_doubleSum_le
        (fun (i : Fin n) (a : Fin d) =>
          pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
        (fun (i : Fin n) (a : Fin d) => pderiv (ψtilde t) (z i) a)
      simpa only [gradInner, gradSq] using h
    exact hbound_int.mono' hpair_asm hbound
  have hgradPair_asm_gen : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (G : (Fin n → DataSpace d) → ℝ), Continuous G →
      (∀ᵐ z ∂(ν t), ∀ i : Fin n,
        DifferentiableAt ℝ
          (fun y : DataSpace d => G (Function.update z i y)) (z i)) →
      AEStronglyMeasurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => G (Function.update z i y))
              (ψtilde t) (z i)) (ν t) := by
    intro t ht G hGc hderivG
    have hpG : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a)
          (ν t) := fun i a =>
      slice_pderiv_aemeasurable t ht G hGc hderivG i a
    have hpψ : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d => pderiv (ψtilde t) (z i) a) (ν t) := by
      intro i a
      exact ((hpderiv_meas (ψtilde t) a).comp
        (continuous_apply i).measurable).aemeasurable
    have hmul : ∀ (i : Fin n) (a : Fin d),
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a *
              pderiv (ψtilde t) (z i) a) (ν t) :=
      fun i a => (hpG i a).mul (hpψ i a)
    have hinner : ∀ i : Fin n,
        AEMeasurable
          (fun z : Fin n → DataSpace d =>
            gradInner
              (fun y : DataSpace d => G (Function.update z i y))
              (ψtilde t) (z i)) (ν t) := by
      intro i
      unfold gradInner
      exact Finset.aemeasurable_fun_sum Finset.univ
        (fun a _ => hmul i a)
    have hsum : AEMeasurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => G (Function.update z i y))
              (ψtilde t) (z i)) (ν t) :=
      Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hinner i)
    exact hsum.aestronglyMeasurable
  have h_good_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (ψ t =ᵐ[μ t] ψtilde t) ∧
      (Continuous (ψtilde t)) ∧
      (MeasureTheory.lintegral (μ t)
          (fun x : DataSpace d =>
            ENNReal.ofReal
              (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x))
        ≤ ENNReal.ofReal (g t)) ∧
      A t < (⊤ : ENNReal) ∧ B t < (⊤ : ENNReal) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo,
      hψ_Ioo, hA_top_Ioo, hB_top_Ioo] with t hmem ht hAt hBt
    exact ⟨hmem, ht.2.1, ht.1.continuous, ht.2.2, hAt, hBt⟩
  have hint_grad_or : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      lam = 1 ∨
        Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i)) (ν t) := by
    filter_upwards [h_good_Ioo] with t ht
    by_cases hlamEq1 : lam = 1
    · exact Or.inl hlamEq1
    · right
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
      have hderivF := (hFr_deriv_ν t htIcc).mono fun z hz => hz.1
      have hlamlt : lam < 1 := lt_of_le_of_ne hlam1 hlamEq1
      have hpos : 0 < 1 - lam := by linarith
      have hGt : G t < (⊤ : ENNReal) :=
        hG_top_of_pos t hpos ht.2.2.2.1
      exact hgradF_int t htIcc hderivF ht.2.2.2.2.2 hGt
  have hint_score_or : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      lam = 0 ∨
        Integrable
          (fun z : Fin n → DataSpace d =>
            F z * ∑ i : Fin n, ψ t (z i))
          (ν t) := by
    filter_upwards [h_good_Ioo] with t ht
    by_cases hlamEq0 : lam = 0
    · exact Or.inl hlamEq0
    · right
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
      have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamEq0)
      have hEt : E t < (⊤ : ENNReal) := hE_top_of_pos t hpos ht.2.2.2.1
      exact hscore_int t htIcc ht.2.2.1 ht.2.1 ht.2.2.2.2.1 hEt
  have hL_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℕ, L r ≤ M := by
    have hev : ∀ᶠ r in atTop, L r ∈ Set.Iio (1 : ℝ) :=
      hL_tendsto.eventually
        (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max 1 (∑ r ∈ Finset.range N, L r), le_trans zero_le_one (le_max_left _ _), ?_⟩
    intro r
    by_cases hr : r < N
    · have hle : L r ≤ ∑ k ∈ Finset.range N, L k :=
        Finset.single_le_sum (fun k _ => hL_nonneg k) (Finset.mem_range.mpr hr)
      exact hle.trans (le_max_right _ _)
    · have hrN : N ≤ r := Nat.le_of_not_gt hr
      exact le_trans (le_of_lt (hN r hrN)) (le_max_left _ _)
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hL_bdd
  have sq_two_le : ∀ x y : ℝ, (|x| + |y|) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    intro x y
    have hx : |x| ^ 2 = x ^ 2 := sq_abs x
    have hy : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|x| - |y|)]
  have h_score_int_conv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      lam = 0 ∨
        Tendsto
          (fun r : ℕ =>
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                Fr r z * ∑ i : Fin n, ψ t (z i)))
          atTop
          (𝓝
            (MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                F z * ∑ i : Fin n, ψ t (z i)))) := by
    filter_upwards [h_good_Ioo] with t ht
    by_cases hlamEq0 : lam = 0
    · exact Or.inl hlamEq0
    · right
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
      have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamEq0)
      have hEt : E t < (⊤ : ENNReal) := hE_top_of_pos t hpos ht.2.2.2.1
      have hF2 := hF2_int t ht.2.2.2.2.1
      have hS2 := (hpsiSum2 t htIcc ht.2.2.1 hEt).1
      have hKf : Integrable
          (fun z : Fin n → DataSpace d =>
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2) (ν t) := by
        have h := (hF2.add hS2).const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_add, mul_comm, mul_left_comm, mul_assoc] using h
      have hScont := hSψ_cont t ht.2.2.1
      have hcoord := hψ_coord_ae t htIcc ht.2.1
      have hmeas : ∀ r : ℕ, AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            Fr r z * ∑ i : Fin n, ψ t (z i)) (ν t) := by
        intro r
        have hbase : AEStronglyMeasurable
            (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψtilde t (z i)) (ν t) :=
          (((hFr_lip r).continuous).mul hScont).aestronglyMeasurable
        have heq : (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψtilde t (z i)) =ᵐ[ν t]
            (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψ t (z i)) := by
          filter_upwards [hcoord] with z hz
          have hsum : (∑ i : Fin n, ψtilde t (z i)) =
              ∑ i : Fin n, ψ t (z i) :=
            Finset.sum_congr rfl (fun i _ => (hz i).symm)
          simp [hsum]
        exact hbase.congr heq
      have hbound : ∀ r : ℕ, ∀ᵐ z ∂(ν t),
          ‖Fr r z * ∑ i : Fin n, ψ t (z i)‖ ≤
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2 := by
        intro r
        filter_upwards [hcoord] with z hz
        rw [Real.norm_eq_abs]
        have hsum : (∑ i : Fin n, ψ t (z i)) =
            ∑ i : Fin n, ψtilde t (z i) :=
          Finset.sum_congr rfl (fun i _ => hz i)
        rw [hsum]
        have hFr := hFr_dom r z
        calc
          |Fr r z * ∑ i : Fin n, ψtilde t (z i)|
              = |Fr r z| * |∑ i : Fin n, ψtilde t (z i)| := abs_mul _ _
          _ ≤ |F z| * |∑ i : Fin n, ψtilde t (z i)| :=
                mul_le_mul_of_nonneg_right hFr (abs_nonneg _)
          _ = |F z * ∑ i : Fin n, ψtilde t (z i)| := (abs_mul _ _).symm
          _ ≤ ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2 :=
                abs_prod_le _ _
      have hlim : ∀ᵐ z ∂(ν t),
          Tendsto
            (fun r : ℕ =>
              Fr r z * ∑ i : Fin n, ψ t (z i))
            atTop
            (𝓝 (F z * ∑ i : Fin n, ψ t (z i))) := by
        filter_upwards with z
        exact (hFr_pt z).mul_const _
      exact MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun z : Fin n → DataSpace d =>
          ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2)
        hmeas hKf hbound hlim
  have h_grad_int_conv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      lam = 1 ∨
        Tendsto
          (fun r : ℕ =>
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner
                    (fun y : DataSpace d => Fr r (Function.update z i y))
                    (ψtilde t) (z i)))
          atTop
          (𝓝
            (MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner
                    (fun y : DataSpace d => F (Function.update z i y))
                    (ψtilde t) (z i)))) := by
    filter_upwards [h_good_Ioo] with t ht
    by_cases hlamEq1 : lam = 1
    · exact Or.inl hlamEq1
    · right
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
      have hlamlt : lam < 1 := lt_of_le_of_ne hlam1 hlamEq1
      have hpos : 0 < 1 - lam := by linarith
      have hGt : G t < (⊤ : ENNReal) :=
        hG_top_of_pos t hpos ht.2.2.2.1
      have hderiv := hFr_deriv_ν t htIcc
      have hderivF : ∀ᵐ z ∂(ν t), ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i) :=
        hderiv.mono fun z hz => hz.1
      have hBF := hBF_int t htIcc hderivF ht.2.2.2.2.2
      have hGS := (hgradSum t htIcc hGt).1
      have hBF' : Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2)
          (ν t) := by
        simpa only [gradSq] using hBF
      have hGS' : Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ a : Fin d,
              (pderiv (ψtilde t) (z i) a) ^ 2) (ν t) := by
        simpa only [gradSq] using hGS
      have hF2 := hF2_int t ht.2.2.2.2.1
      have hSF2 : Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) (ν t) := by
        have hinner : ∀ i : Fin n, Integrable
            (fun z : Fin n → DataSpace d =>
              ∑ _a : Fin d, (F z) ^ 2) (ν t) := fun i =>
          MeasureTheory.integrable_finset_sum Finset.univ
            (fun a _ => hF2)
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun i _ => hinner i)
      have hKint : Integrable
          (fun z : Fin n → DataSpace d =>
            ((8 * (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
              (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (ψtilde t) (z i) a) ^ 2)) / 2)) (ν t) := by
        have h := (((hBF'.const_mul 8).add
          (hSF2.const_mul (2 * M ^ 2))).add hGS').const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_add, add_comm, add_left_comm, add_assoc,
          mul_comm, mul_left_comm, mul_assoc] using h
      have hmeas : ∀ r : ℕ, AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => Fr r (Function.update z i y))
                (ψtilde t) (z i)) (ν t) := by
        intro r
        have hderivFr : ∀ᵐ z ∂(ν t), ∀ i : Fin n,
            DifferentiableAt ℝ
              (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) :=
          hderiv.mono fun z hz => hz.2.1 r
        have hpFr : ∀ (i : Fin n) (a : Fin d),
            AEMeasurable
              (fun z : Fin n → DataSpace d =>
                pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a)
              (ν t) := fun i a =>
          slice_pderiv_aemeasurable t htIcc (Fr r) (hFr_lip r).continuous
            hderivFr i a
        have hpψ : ∀ (i : Fin n) (a : Fin d),
            AEMeasurable
              (fun z : Fin n → DataSpace d => pderiv (ψtilde t) (z i) a) (ν t) := by
          intro i a
          exact ((hpderiv_meas (ψtilde t) a).comp
            (continuous_apply i).measurable).aemeasurable
        have hmul : ∀ (i : Fin n) (a : Fin d),
            AEMeasurable
              (fun z : Fin n → DataSpace d =>
                pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a *
                  pderiv (ψtilde t) (z i) a) (ν t) :=
          fun i a => (hpFr i a).mul (hpψ i a)
        have hinner : ∀ i : Fin n,
            AEMeasurable
              (fun z : Fin n → DataSpace d =>
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i)) (ν t) := by
          intro i
          unfold gradInner
          exact Finset.aemeasurable_fun_sum Finset.univ
            (fun a _ => hmul i a)
        have hsum : AEMeasurable
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i)) (ν t) :=
          Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hinner i)
        exact hsum.aestronglyMeasurable
      have hbound : ∀ r : ℕ, ∀ᵐ z ∂(ν t),
          ‖(fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i)) z‖ ≤
            ((8 * (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
              (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (ψtilde t) (z i) a) ^ 2)) / 2) := by
        intro r
        filter_upwards [hderiv] with z hz
        rw [Real.norm_eq_abs]
        have h1 := abs_doubleSum_le
          (fun (i : Fin n) (a : Fin d) =>
            pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a)
          (fun (i : Fin n) (a : Fin d) => pderiv (ψtilde t) (z i) a)
        have hsqsum : (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a) ^ 2) ≤
            8 * (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) := by
          calc
            (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a) ^ 2)
                ≤ ∑ i : Fin n, ∑ a : Fin d,
                    (8 * (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2 +
                      2 * M ^ 2 * (F z) ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i _
                  apply Finset.sum_le_sum
                  intro a _
                  have hdiff := hz.2.2.2 r i a
                  have hLb := mul_le_mul_of_nonneg_right (hM_bound r) (abs_nonneg (F z))
                  have htri : |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a| ≤
                      2 * |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                        M * |F z| := by
                    calc
                      |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a|
                          = |(pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                              pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) +
                              pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| := by
                                ring
                      _ ≤ |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                              pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                            |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| :=
                              abs_add_le _ _
                      _ ≤ (|pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                            L r * |F z|) +
                            |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| := by
                              linarith
                      _ ≤ 2 * |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                            M * |F z| := by linarith
                  have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
                  rw [sq_abs] at hsq
                  have hstep : (2 * |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                        M * |F z|) ^ 2 ≤
                      8 * (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2 +
                        2 * M ^ 2 * (F z) ^ 2 := by
                    have h2 := sq_two_le
                      (2 * pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
                      (M * F z)
                    have h2a : |2 * pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| =
                        2 * |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| := by
                      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    have hMF : |M * F z| = M * |F z| := by
                      rw [abs_mul, abs_of_nonneg hM_nonneg]
                    rw [h2a, hMF] at h2
                    nlinarith
                  exact le_trans hsq hstep
            _ = 8 * (∑ i : Fin n, ∑ a : Fin d,
                  (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
                (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) := by
                  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        refine le_trans h1 ?_
        have hadd : (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a) ^ 2) +
            (∑ i : Fin n, ∑ a : Fin d, (pderiv (ψtilde t) (z i) a) ^ 2) ≤
            (8 * (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2)) +
            (∑ i : Fin n, ∑ a : Fin d, (pderiv (ψtilde t) (z i) a) ^ 2) := by
          linarith
        exact div_le_div_of_nonneg_right hadd (by norm_num : (0 : ℝ) ≤ 2)
      have hlim : ∀ᵐ z ∂(ν t),
          Tendsto
            (fun r : ℕ =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i))
            atTop
            (𝓝
              (∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))) := by
        filter_upwards [hderiv] with z hz
        apply tendsto_finset_sum
        intro i _
        unfold gradInner
        apply tendsto_finset_sum
        intro a _
        exact (hz.2.2.1 i a).mul_const _
      exact MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun z : Fin n → DataSpace d =>
          ((8 * (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
            (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
            (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (ψtilde t) (z i) a) ^ 2)) / 2))
        hmeas hKint hbound hlim
  have hconv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun r : ℕ => R (Fr r) t) atTop (𝓝 (R F t)) := by
    filter_upwards [h_score_int_conv, h_grad_int_conv] with t hS hG
    let Ig : ℕ → ℝ := fun r =>
      MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => Fr r (Function.update z i y))
              (ψtilde t) (z i))
    let IgF : ℝ :=
      MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i))
    let Is : ℕ → ℝ := fun r =>
      MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          Fr r z * ∑ i : Fin n, ψ t (z i))
    let IsF : ℝ :=
      MeasureTheory.integral (ν t)
        (fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, ψ t (z i))
    have hGterm : Tendsto (fun r : ℕ => (1 - lam) * (Ig r - IgF)) atTop (𝓝 0) := by
      rcases hG with hEq1 | hTend
      · have hzero : (fun r : ℕ => (1 - lam) * (Ig r - IgF)) = fun _ => 0 := by
          funext r
          simp [hEq1]
        rw [hzero]
        exact tendsto_const_nhds
      · have h0 : Tendsto (fun r : ℕ => Ig r - IgF) atTop (𝓝 0) := by
          simpa [Ig, IgF] using hTend.sub_const IgF
        have h := h0.const_mul (1 - lam)
        simpa [mul_comm] using h
    have hSterm : Tendsto (fun r : ℕ => lam * (Is r - IsF)) atTop (𝓝 0) := by
      rcases hS with hEq0 | hTend
      · have hzero : (fun r : ℕ => lam * (Is r - IsF)) = fun _ => 0 := by
          funext r
          simp [hEq0]
        rw [hzero]
        exact tendsto_const_nhds
      · have h0 : Tendsto (fun r : ℕ => Is r - IsF) atTop (𝓝 0) := by
          simpa [Is, IsF] using hTend.sub_const IsF
        have h := h0.const_mul lam
        simpa [mul_comm] using h
    have hsum := hGterm.add hSterm
    have hdiff : Tendsto (fun r : ℕ => R (Fr r) t - R F t) atTop (𝓝 0) := by
      have hEqr : (fun r : ℕ => R (Fr r) t - R F t) =
          fun r : ℕ => (1 - lam) * (Ig r - IgF) + lam * (Is r - IsF) := by
        funext r
        rw [hR (fun z => Fr r z) t, hR F t]
        simp only [Ig, IgF, Is, IsF]
        ring_nf
      rw [hEqr]
      simpa using hsum
    have hadd := hdiff.add (tendsto_const_nhds (x := R F t))
    simpa using hadd
  let C : ℝ := 20 + 20 * (n : ℝ) ^ 2 + 20 * M ^ 2 +
    20 * M ^ 2 * (n : ℝ) * (d : ℝ)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hC_ge_n2 : 1 + (n : ℝ) ^ 2 ≤ C := by
    have h1 : 0 ≤ 20 * M ^ 2 := by positivity
    have h2 : 0 ≤ 20 * M ^ 2 * (n : ℝ) * (d : ℝ) := by positivity
    have h3 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    dsimp [C]
    linarith
  have h_score_diff_bound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ r : ℕ,
        lam *
            |MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  Fr r z * ∑ i : Fin n, ψ t (z i)) -
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  F z * ∑ i : Fin n, ψ t (z i))|
          ≤ C * ((A t).toReal + (B t).toReal + g t) := by
    filter_upwards [h_good_Ioo] with t ht
    intro r
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
    have hAn : 0 ≤ (A t).toReal := ENNReal.toReal_nonneg
    have hBn : 0 ≤ (B t).toReal := ENNReal.toReal_nonneg
    have hgn : 0 ≤ g t := hg_nonneg t htIcc
    have hdomn : 0 ≤ (A t).toReal + (B t).toReal + g t := by linarith
    by_cases hlamEq0 : lam = 0
    · simp [hlamEq0, mul_nonneg hC_nonneg hdomn]
    · have hlampos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamEq0)
      have hEt : E t < (⊤ : ENNReal) := hE_top_of_pos t hlampos ht.2.2.2.1
      have hEmul : lam * (E t).toReal ≤ g t :=
        hE_toReal_le_g t htIcc hEt ht.2.2.2.1
      have hF2 := hF2_int t ht.2.2.2.2.1
      have hS2 := (hpsiSum2 t htIcc ht.2.2.1 hEt).1
      have hS2le := (hpsiSum2 t htIcc ht.2.2.1 hEt).2
      have hK2 : Integrable
          (fun z : Fin n → DataSpace d =>
            (F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) (ν t) :=
        hF2.add hS2
      have hcoord := hψ_coord_ae t htIcc ht.2.1
      have hQF_int := hscore_int t htIcc ht.2.2.1 ht.2.1 ht.2.2.2.2.1 hEt
      have hScont := hSψ_cont t ht.2.2.1
      have hQr_asm : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            Fr r z * ∑ i : Fin n, ψ t (z i)) (ν t) := by
        have hbase : AEStronglyMeasurable
            (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψtilde t (z i)) (ν t) :=
          (((hFr_lip r).continuous).mul hScont).aestronglyMeasurable
        have heq : (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψtilde t (z i)) =ᵐ[ν t]
            (fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψ t (z i)) := by
          filter_upwards [hcoord] with z hz
          have hsum : (∑ i : Fin n, ψtilde t (z i)) =
              ∑ i : Fin n, ψ t (z i) :=
            Finset.sum_congr rfl (fun i _ => (hz i).symm)
          simp [hsum]
        exact hbase.congr heq
      have hQr_bound : ∀ᵐ z ∂(ν t),
          ‖Fr r z * ∑ i : Fin n, ψ t (z i)‖ ≤
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2 := by
        filter_upwards [hcoord] with z hz
        rw [Real.norm_eq_abs]
        have hsum : (∑ i : Fin n, ψ t (z i)) =
            ∑ i : Fin n, ψtilde t (z i) :=
          Finset.sum_congr rfl (fun i _ => hz i)
        rw [hsum]
        have hFr := hFr_dom r z
        calc
          |Fr r z * ∑ i : Fin n, ψtilde t (z i)|
              = |Fr r z| * |∑ i : Fin n, ψtilde t (z i)| := abs_mul _ _
          _ ≤ |F z| * |∑ i : Fin n, ψtilde t (z i)| :=
                mul_le_mul_of_nonneg_right hFr (abs_nonneg _)
          _ = |F z * ∑ i : Fin n, ψtilde t (z i)| := (abs_mul _ _).symm
          _ ≤ ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2 :=
                abs_prod_le _ _
      have hKf : Integrable
          (fun z : Fin n → DataSpace d =>
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2) (ν t) := by
        have h := hK2.const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
      have hQr_int : Integrable
          (fun z : Fin n → DataSpace d =>
            Fr r z * ∑ i : Fin n, ψ t (z i)) (ν t) :=
        hKf.mono' hQr_asm hQr_bound
      have hdiff_eq :
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                Fr r z * ∑ i : Fin n, ψ t (z i)) -
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                F z * ∑ i : Fin n, ψ t (z i)) =
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                Fr r z * ∑ i : Fin n, ψ t (z i) -
                  F z * ∑ i : Fin n, ψ t (z i)) := by
        rw [MeasureTheory.integral_sub hQr_int hQF_int]
      have hdiff_bound : ∀ᵐ z ∂(ν t),
          ‖(fun z : Fin n → DataSpace d =>
              Fr r z * ∑ i : Fin n, ψ t (z i) -
                F z * ∑ i : Fin n, ψ t (z i)) z‖ ≤
            (F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2 := by
        filter_upwards [hcoord] with z hz
        rw [Real.norm_eq_abs]
        have hsum : (∑ i : Fin n, ψ t (z i)) =
            ∑ i : Fin n, ψtilde t (z i) :=
          Finset.sum_congr rfl (fun i _ => hz i)
        have halg : Fr r z * (∑ i : Fin n, ψ t (z i)) -
            F z * (∑ i : Fin n, ψ t (z i)) =
            (Fr r z - F z) * (∑ i : Fin n, ψ t (z i)) := by ring
        rw [halg, hsum, abs_mul]
        have hFr := hFr_dom r z
        have hsub : |Fr r z - F z| ≤ 2 * |F z| := by
          calc
            |Fr r z - F z| = |Fr r z + (-F z)| := by ring
            _ ≤ |Fr r z| + |-F z| := abs_add_le _ _
            _ = |Fr r z| + |F z| := by simp
            _ ≤ 2 * |F z| := by linarith
        have hSabs := abs_nonneg (∑ i : Fin n, ψtilde t (z i))
        have hmul : |Fr r z - F z| * |∑ i : Fin n, ψtilde t (z i)| ≤
            2 * |F z| * |∑ i : Fin n, ψtilde t (z i)| :=
          mul_le_mul_of_nonneg_right hsub hSabs
        have hprod := abs_prod_le (F z) (∑ i : Fin n, ψtilde t (z i))
        have h2 : 2 * |F z| * |∑ i : Fin n, ψtilde t (z i)| ≤
            (F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2 := by
          have habs : |F z| * |∑ i : Fin n, ψtilde t (z i)| =
              |F z * ∑ i : Fin n, ψtilde t (z i)| := (abs_mul _ _).symm
          linarith
        exact hmul.trans h2
      have hdiff_int : Integrable
          (fun z : Fin n → DataSpace d =>
            Fr r z * ∑ i : Fin n, ψ t (z i) -
              F z * ∑ i : Fin n, ψ t (z i)) (ν t) :=
        hQr_int.sub hQF_int
      have habs_int := MeasureTheory.abs_integral_le_integral_abs
        (μ := ν t)
        (f := fun z : Fin n → DataSpace d =>
          Fr r z * ∑ i : Fin n, ψ t (z i) -
            F z * ∑ i : Fin n, ψ t (z i))
      have hmono := MeasureTheory.integral_mono_ae hdiff_int.norm hK2 hdiff_bound
      have hint_sum : MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            (F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) =
          (A t).toReal +
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                (∑ i : Fin n, ψtilde t (z i)) ^ 2) := by
        rw [MeasureTheory.integral_add hF2 hS2, hA_real t ht.2.2.2.2.1]
      have hdiff_le : |MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                Fr r z * ∑ i : Fin n, ψ t (z i)) -
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                F z * ∑ i : Fin n, ψ t (z i))| ≤
          (A t).toReal + (n : ℝ) ^ 2 * (E t).toReal := by
        rw [hdiff_eq]
        have h1 := habs_int.trans hmono
        have h2 := hS2le
        rw [hint_sum] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_le hlam0
      have hAcoef : lam * (A t).toReal ≤ (A t).toReal := by
        have := mul_le_mul_of_nonneg_right hlam1 hAn
        simpa [one_mul] using this
      have hEcoef : lam * ((n : ℝ) ^ 2 * (E t).toReal) ≤ (n : ℝ) ^ 2 * g t := by
        have hnn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
        calc
          lam * ((n : ℝ) ^ 2 * (E t).toReal)
              = (n : ℝ) ^ 2 * (lam * (E t).toReal) := by ring
          _ ≤ (n : ℝ) ^ 2 * g t := mul_le_mul_of_nonneg_left hEmul hnn
      have hfirst : lam * |MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                Fr r z * ∑ i : Fin n, ψ t (z i)) -
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                F z * ∑ i : Fin n, ψ t (z i))| ≤
          (A t).toReal + (n : ℝ) ^ 2 * g t := by
        have hleft := mul_le_mul_of_nonneg_left hdiff_le hlam0
        have hdist : lam * ((A t).toReal + (n : ℝ) ^ 2 * (E t).toReal) =
            lam * (A t).toReal + lam * ((n : ℝ) ^ 2 * (E t).toReal) := by ring
        linarith
      have hdom_le1 : (A t).toReal ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hdom_leg : g t ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hgpart : (n : ℝ) ^ 2 * g t ≤ (n : ℝ) ^ 2 *
          ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_left hdom_leg hn2_nonneg
      have hcomb : (A t).toReal + (n : ℝ) ^ 2 * g t ≤
          (1 + (n : ℝ) ^ 2) * ((A t).toReal + (B t).toReal + g t) := by
        nlinarith
      have hCmul : (1 + (n : ℝ) ^ 2) *
            ((A t).toReal + (B t).toReal + g t) ≤
          C * ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_right hC_ge_n2 hdomn
      exact hfirst.trans (hcomb.trans hCmul)
  have h_score_F_bound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      |lam * MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            F z * ∑ i : Fin n, ψ t (z i))|
        ≤ C * ((A t).toReal + (B t).toReal + g t) := by
    filter_upwards [h_good_Ioo] with t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
    have hAn : 0 ≤ (A t).toReal := ENNReal.toReal_nonneg
    have hBn : 0 ≤ (B t).toReal := ENNReal.toReal_nonneg
    have hgn : 0 ≤ g t := hg_nonneg t htIcc
    have hdomn : 0 ≤ (A t).toReal + (B t).toReal + g t := by linarith
    by_cases hlamEq0 : lam = 0
    · simp [hlamEq0, mul_nonneg hC_nonneg hdomn]
    · have hlampos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamEq0)
      have hEt : E t < (⊤ : ENNReal) := hE_top_of_pos t hlampos ht.2.2.2.1
      have hEmul : lam * (E t).toReal ≤ g t :=
        hE_toReal_le_g t htIcc hEt ht.2.2.2.1
      have hF2 := hF2_int t ht.2.2.2.2.1
      have hS2 := (hpsiSum2 t htIcc ht.2.2.1 hEt).1
      have hS2le := (hpsiSum2 t htIcc ht.2.2.1 hEt).2
      have hcoord := hψ_coord_ae t htIcc ht.2.1
      have hQF_int := hscore_int t htIcc ht.2.2.1 ht.2.1 ht.2.2.2.2.1 hEt
      have hQF_bound : ∀ᵐ z ∂(ν t),
          ‖F z * ∑ i : Fin n, ψ t (z i)‖ ≤
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2 := by
        filter_upwards [hcoord] with z hz
        rw [Real.norm_eq_abs]
        have hsum : (∑ i : Fin n, ψ t (z i)) =
            ∑ i : Fin n, ψtilde t (z i) :=
          Finset.sum_congr rfl (fun i _ => hz i)
        rw [hsum]
        exact abs_prod_le _ _
      have hKf : Integrable
          (fun z : Fin n → DataSpace d =>
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2) (ν t) := by
        have h := (hF2.add hS2).const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_add, mul_comm, mul_left_comm, mul_assoc] using h
      have hmono := MeasureTheory.integral_mono_ae
        hQF_int.norm hKf hQF_bound
      have habs := MeasureTheory.abs_integral_le_integral_abs
        (μ := ν t)
        (f := fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, ψ t (z i))
      have hint_K : MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2) =
          ((A t).toReal +
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                (∑ i : Fin n, ψtilde t (z i)) ^ 2)) / 2 := by
        calc
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) / 2)
              = MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    ((1 : ℝ) / 2) *
                      ((F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2)) := by
                    congr 1; ext z; ring
          _ = ((1 : ℝ) / 2) * MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  (F z) ^ 2 + (∑ i : Fin n, ψtilde t (z i)) ^ 2) :=
                MeasureTheory.integral_const_mul _ _
          _ = ((A t).toReal +
                MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    (∑ i : Fin n, ψtilde t (z i)) ^ 2)) / 2 := by
                rw [MeasureTheory.integral_add hF2 hS2, hA_real t ht.2.2.2.2.1]
                ring
      have hQF_abs_le : |MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            F z * ∑ i : Fin n, ψ t (z i))| ≤
          ((A t).toReal + (n : ℝ) ^ 2 * (E t).toReal) / 2 := by
        have h1 := habs.trans hmono
        rw [hint_K] at h1
        have hEint := hS2le
        have : ((A t).toReal +
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  (∑ i : Fin n, ψtilde t (z i)) ^ 2)) / 2 ≤
            ((A t).toReal + (n : ℝ) ^ 2 * (E t).toReal) / 2 := by linarith
        exact h1.trans this
      have hmul := mul_le_mul_of_nonneg_left hQF_abs_le hlam0
      have habs_mul : |lam * MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              F z * ∑ i : Fin n, ψ t (z i))| =
          lam * |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              F z * ∑ i : Fin n, ψ t (z i))| := by
        rw [abs_mul, abs_of_nonneg hlam0]
      rw [habs_mul]
      have hAcoef : lam * (A t).toReal ≤ (A t).toReal := by
        have := mul_le_mul_of_nonneg_right hlam1 hAn
        simpa [one_mul] using this
      have hEcoef : lam * ((n : ℝ) ^ 2 * (E t).toReal) ≤ (n : ℝ) ^ 2 * g t := by
        have hnn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
        calc
          lam * ((n : ℝ) ^ 2 * (E t).toReal)
              = (n : ℝ) ^ 2 * (lam * (E t).toReal) := by ring
          _ ≤ (n : ℝ) ^ 2 * g t := mul_le_mul_of_nonneg_left hEmul hnn
      have hle : lam * |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              F z * ∑ i : Fin n, ψ t (z i))| ≤
          ((A t).toReal + (n : ℝ) ^ 2 * g t) / 2 := by
        have := mul_le_mul_of_nonneg_left hQF_abs_le hlam0
        have hdist : lam * (((A t).toReal +
              (n : ℝ) ^ 2 * (E t).toReal) / 2) =
            (lam * (A t).toReal + lam * ((n : ℝ) ^ 2 * (E t).toReal)) / 2 := by ring
        linarith
      have hdom_le1 : (A t).toReal ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hdom_leg : g t ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hgpart : (n : ℝ) ^ 2 * g t ≤ (n : ℝ) ^ 2 *
          ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_left hdom_leg hn2_nonneg
      have hcomb : ((A t).toReal + (n : ℝ) ^ 2 * g t) / 2 ≤
          (1 + (n : ℝ) ^ 2) * ((A t).toReal + (B t).toReal + g t) := by
        nlinarith
      have hCmul : (1 + (n : ℝ) ^ 2) *
            ((A t).toReal + (B t).toReal + g t) ≤
          C * ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_right hC_ge_n2 hdomn
      exact hle.trans (hcomb.trans hCmul)
  have h_grad_F_bound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      |(1 - lam) * MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i))|
        ≤ C * ((A t).toReal + (B t).toReal + g t) := by
    filter_upwards [h_good_Ioo] with t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
    have hAn : 0 ≤ (A t).toReal := ENNReal.toReal_nonneg
    have hBn : 0 ≤ (B t).toReal := ENNReal.toReal_nonneg
    have hgn : 0 ≤ g t := hg_nonneg t htIcc
    have hdomn : 0 ≤ (A t).toReal + (B t).toReal + g t := by linarith
    by_cases hlamEq1 : lam = 1
    · simp [hlamEq1, mul_nonneg hC_nonneg hdomn]
    · have hlamlt : lam < 1 := lt_of_le_of_ne hlam1 hlamEq1
      have hpos : 0 < 1 - lam := by linarith
      have hGt : G t < (⊤ : ENNReal) :=
        hG_top_of_pos t hpos ht.2.2.2.1
      have hGmul : (1 - lam) * (G t).toReal ≤ g t :=
        hG_toReal_le_g t htIcc hGt ht.2.2.2.1
      have hderiv := hFr_deriv_ν t htIcc
      have hderivF : ∀ᵐ z ∂(ν t), ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i) :=
        hderiv.mono fun z hz => hz.1
      have hBF := hBF_int t htIcc hderivF ht.2.2.2.2.2
      have hGS := (hgradSum t htIcc hGt).1
      have hPF_int := hgradF_int t htIcc hderivF ht.2.2.2.2.2 hGt
      have hPF_bound : ∀ᵐ z ∂(ν t),
          ‖(∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i))‖ ≤
            ((∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2 := by
        filter_upwards with z
        rw [Real.norm_eq_abs]
        have h := abs_doubleSum_le
          (fun (i : Fin n) (a : Fin d) =>
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
          (fun (i : Fin n) (a : Fin d) => pderiv (ψtilde t) (z i) a)
        simpa only [gradInner, gradSq] using h
      have hKgrad : Integrable
          (fun z : Fin n → DataSpace d =>
            ((∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2) (ν t) := by
        have h := (hBF.add hGS).const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_add, mul_comm, mul_left_comm, mul_assoc] using h
      have hmono := MeasureTheory.integral_mono_ae
        hPF_int.norm hKgrad hPF_bound
      have habs := MeasureTheory.abs_integral_le_integral_abs
        (μ := ν t)
        (f := fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner
              (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i))
      have hint_K : MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ((∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2) =
          ((B t).toReal + (n : ℝ) * (G t).toReal) / 2 := by
        have h := (hBF.add hGS).const_mul ((1 : ℝ) / 2)
        calc
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ((∑ i : Fin n,
                    gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                  (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2)
              = MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    ((1 : ℝ) / 2) *
                      ((∑ i : Fin n,
                          gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                        (∑ i : Fin n, gradSq (ψtilde t) (z i)))) := by
                    congr 1; ext z; ring
          _ = ((1 : ℝ) / 2) * MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  (∑ i : Fin n,
                      gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                    (∑ i : Fin n, gradSq (ψtilde t) (z i))) :=
                MeasureTheory.integral_const_mul _ _
          _ = ((B t).toReal + (n : ℝ) * (G t).toReal) / 2 := by
                rw [MeasureTheory.integral_add hBF hGS,
                  hBF_real t htIcc hderivF ht.2.2.2.2.2,
                  (hgradSum t htIcc hGt).2]
                ring
      have hPF_abs_le : |MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i))| ≤
          ((B t).toReal + (n : ℝ) * (G t).toReal) / 2 := by
        have h1 := habs.trans hmono
        rw [hint_K] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_left hPF_abs_le hOneMinusNonneg
      have habs_mul : |(1 - lam) * MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))| =
          (1 - lam) * |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))| := by
        rw [abs_mul, abs_of_nonneg hOneMinusNonneg]
      rw [habs_mul]
      have hBncoef : (1 - lam) * (B t).toReal ≤ (B t).toReal := by
        have := mul_le_mul_of_nonneg_right hlam1 hBn
        have : (1 - lam) * (B t).toReal ≤ 1 * (B t).toReal := by
          exact mul_le_mul_of_nonneg_right (by linarith) hBn
        simpa using this
      have hGcoef : (1 - lam) * ((n : ℝ) * (G t).toReal) ≤ (n : ℝ) ^ 2 * g t := by
        have hn1_nat : 1 ≤ n := hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnn : 0 ≤ (n : ℝ) := by linarith
        have hle_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc
          (1 - lam) * ((n : ℝ) * (G t).toReal)
              = (n : ℝ) * ((1 - lam) * (G t).toReal) := by ring
          _ ≤ (n : ℝ) * g t := mul_le_mul_of_nonneg_left hGmul hnn
          _ ≤ (n : ℝ) ^ 2 * g t := mul_le_mul_of_nonneg_right hle_n2 hgn
      have hle : (1 - lam) * |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))| ≤
          ((B t).toReal + (n : ℝ) ^ 2 * g t) / 2 := by
        have hdist : (1 - lam) *
              (((B t).toReal + (n : ℝ) * (G t).toReal) / 2) =
            ((1 - lam) * (B t).toReal +
              (1 - lam) * ((n : ℝ) * (G t).toReal)) / 2 := by ring
        linarith
      have hdom_leg : g t ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hgpart : (n : ℝ) ^ 2 * g t ≤ (n : ℝ) ^ 2 *
          ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_left hdom_leg hn2_nonneg
      have hdom_leB : (B t).toReal ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hcomb : ((B t).toReal + (n : ℝ) ^ 2 * g t) / 2 ≤
          (1 + (n : ℝ) ^ 2) * ((A t).toReal + (B t).toReal + g t) := by
        nlinarith
      have hCmul : (1 + (n : ℝ) ^ 2) *
            ((A t).toReal + (B t).toReal + g t) ≤
          C * ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_right hC_ge_n2 hdomn
      exact hle.trans (hcomb.trans hCmul)
  have h_grad_diff_bound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ r : ℕ,
        |(1 - lam) *
            (MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => Fr r (Function.update z i y))
                      (ψtilde t) (z i)) -
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i)))|
          ≤ C * ((A t).toReal + (B t).toReal + g t) := by
    filter_upwards [h_good_Ioo] with t ht
    intro r
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := hIoo_subset_Icc ht.1
    have hAn : 0 ≤ (A t).toReal := ENNReal.toReal_nonneg
    have hBn : 0 ≤ (B t).toReal := ENNReal.toReal_nonneg
    have hgn : 0 ≤ g t := hg_nonneg t htIcc
    have hdomn : 0 ≤ (A t).toReal + (B t).toReal + g t := by linarith
    by_cases hlamEq1 : lam = 1
    · simp [hlamEq1, mul_nonneg hC_nonneg hdomn]
    · have hlamlt : lam < 1 := lt_of_le_of_ne hlam1 hlamEq1
      have hpos : 0 < 1 - lam := by linarith
      have hGt : G t < (⊤ : ENNReal) :=
        hG_top_of_pos t hpos ht.2.2.2.1
      have hGmul : (1 - lam) * (G t).toReal ≤ g t :=
        hG_toReal_le_g t htIcc hGt ht.2.2.2.1
      have hderiv := hFr_deriv_ν t htIcc
      have hderivF : ∀ᵐ z ∂(ν t), ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => F (Function.update z i y)) (z i) :=
        hderiv.mono fun z hz => hz.1
      have hderivFr : ∀ᵐ z ∂(ν t), ∀ i : Fin n,
          DifferentiableAt ℝ
            (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) :=
        hderiv.mono fun z hz => hz.2.1 r
      have hBF := hBF_int t htIcc hderivF ht.2.2.2.2.2
      have hGS := (hgradSum t htIcc hGt).1
      have hF2 := hF2_int t ht.2.2.2.2.1
      have hSF2 : Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) (ν t) := by
        have hinner : ∀ i : Fin n, Integrable
            (fun z : Fin n → DataSpace d =>
              ∑ _a : Fin d, (F z) ^ 2) (ν t) := fun i =>
          MeasureTheory.integrable_finset_sum Finset.univ
            (fun a _ => hF2)
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun i _ => hinner i)
      have hinnerF2_int : ∀ i : Fin n, Integrable
          (fun z : Fin n → DataSpace d =>
            ∑ _a : Fin d, (F z) ^ 2) (ν t) := fun i =>
        MeasureTheory.integrable_finset_sum Finset.univ
          (fun a _ => hF2)
      have hinnerF2_eval : ∀ i : Fin n,
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ _a : Fin d, (F z) ^ 2) =
            (d : ℝ) * (A t).toReal := by
        intro i
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun a _ => hF2)]
        simp [hA_real t ht.2.2.2.2.1]
      have hSF2_eval : MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) =
          (n : ℝ) * (d : ℝ) * (A t).toReal := by
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun i _ => hinnerF2_int i)]
        calc
          (∑ i : Fin n, MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ _a : Fin d, (F z) ^ 2)) =
              ∑ _i : Fin n, (d : ℝ) * (A t).toReal := by
                apply Finset.sum_congr rfl
                intro i _
                exact hinnerF2_eval i
          _ = (n : ℝ) * ((d : ℝ) * (A t).toReal) := by simp
          _ = (n : ℝ) * (d : ℝ) * (A t).toReal := by ring
      have hPF_int := hgradF_int t htIcc hderivF ht.2.2.2.2.2 hGt
      have hPr_asm : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n,
              gradInner
                (fun y : DataSpace d => Fr r (Function.update z i y))
                (ψtilde t) (z i)) (ν t) :=
        hgradPair_asm_gen t htIcc (Fr r) (hFr_lip r).continuous hderivFr
      let PF : (Fin n → DataSpace d) → ℝ := fun z =>
        ∑ i : Fin n,
          gradInner
            (fun y : DataSpace d => F (Function.update z i y))
            (ψtilde t) (z i)
      let Pr : (Fin n → DataSpace d) → ℝ := fun z =>
        ∑ i : Fin n,
          gradInner
            (fun y : DataSpace d => Fr r (Function.update z i y))
            (ψtilde t) (z i)
      let Dr : (Fin n → DataSpace d) → ℝ := fun z => Pr z - PF z
      have hDr_asm : AEStronglyMeasurable Dr (ν t) := by
        exact hPr_asm.sub (by simpa [PF] using hPF_int.aestronglyMeasurable)
      have hKdiff : Integrable
          (fun z : Fin n → DataSpace d =>
            ((2 * (∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2)) (ν t) := by
        have h := (((hBF.const_mul 2).add
          (hSF2.const_mul (2 * M ^ 2))).add hGS).const_mul ((1 : ℝ) / 2)
        simpa [div_eq_mul_inv, mul_add, add_comm, add_left_comm, add_assoc,
          mul_comm, mul_left_comm, mul_assoc] using h
      have hDr_bound : ∀ᵐ z ∂(ν t),
          ‖Dr z‖ ≤
            ((2 * (∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2) := by
        filter_upwards [hderiv] with z hz
        have hDval : Dr z =
            ∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) *
              pderiv (ψtilde t) (z i) a := by
          dsimp [Dr, Pr, PF]
          simp only [gradInner]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
        rw [Real.norm_eq_abs, hDval]
        have h1 := abs_doubleSum_le
          (fun (i : Fin n) (a : Fin d) =>
            pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
              pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
          (fun (i : Fin n) (a : Fin d) => pderiv (ψtilde t) (z i) a)
        have hsqdiff : (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) ≤
            2 * (∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) := by
          calc
            (∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                  pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2)
                ≤ ∑ i : Fin n, ∑ a : Fin d,
                    (2 * (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2 +
                      2 * M ^ 2 * (F z) ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i _
                  apply Finset.sum_le_sum
                  intro a _
                  have hbound := hz.2.2.2 r i a
                  have hLb := mul_le_mul_of_nonneg_right (hM_bound r) (abs_nonneg (F z))
                  have htri : |pderiv (fun y : DataSpace d => Fr r (Function.update z i y)) (z i) a -
                        pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤
                      |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                        M * |F z| := by linarith
                  have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
                  rw [sq_abs] at hsq
                  have hstep :
                      (|pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
                        M * |F z|) ^ 2 ≤
                      2 * (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2 +
                        2 * M ^ 2 * (F z) ^ 2 := by
                    have h2 := sq_two_le
                      (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
                      (M * F z)
                    have hMF : |M * F z| = M * |F z| := by
                      rw [abs_mul, abs_of_nonneg hM_nonneg]
                    rw [hMF] at h2
                    nlinarith
                  exact le_trans hsq hstep
            _ = 2 * (∑ i : Fin n, ∑ a : Fin d,
                  (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) ^ 2) +
                (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) := by
                  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ = 2 * (∑ i : Fin n,
                  gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) := by
                  simp only [gradSq]
        refine le_trans h1 ?_
        simp only [gradSq]
        have hadd := add_le_add hsqdiff
          (le_refl (∑ i : Fin n, ∑ a : Fin d, (pderiv (ψtilde t) (z i) a) ^ 2))
        exact div_le_div_of_nonneg_right hadd (by norm_num : (0 : ℝ) ≤ 2)
      have hDr_int : Integrable Dr (ν t) :=
        hKdiff.mono' hDr_asm hDr_bound
      have hPr_int : Integrable Pr (ν t) := by
        have h := hDr_int.add (by simpa [PF] using hPF_int)
        convert h using 1
        ext z
        dsimp [Dr]
        ring
      have hdiff_eq :
          MeasureTheory.integral (ν t) Pr - MeasureTheory.integral (ν t) PF =
          MeasureTheory.integral (ν t) Dr := by
        rw [MeasureTheory.integral_sub hPr_int (by simpa [PF] using hPF_int)]
      have hmono := MeasureTheory.integral_mono_ae hDr_int.norm hKdiff hDr_bound
      have habs := MeasureTheory.abs_integral_le_integral_abs
        (μ := ν t) (f := Dr)
      have hKdiff_eval : MeasureTheory.integral (ν t)
          (fun z : Fin n → DataSpace d =>
            ((2 * (∑ i : Fin n,
                gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
              (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
              (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2)) =
          (B t).toReal + M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
            (1 / 2) * ((n : ℝ) * (G t).toReal) := by
        calc
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ((2 * (∑ i : Fin n,
                    gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                  (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
                  (∑ i : Fin n, gradSq (ψtilde t) (z i))) / 2))
              = MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    ((1 : ℝ) / 2) *
                      ((2 * (∑ i : Fin n,
                          gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                        (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
                        (∑ i : Fin n, gradSq (ψtilde t) (z i))))) := by
                    congr 1; ext z; ring
          _ = ((1 : ℝ) / 2) * MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  (2 * (∑ i : Fin n,
                      gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                    (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2) +
                    (∑ i : Fin n, gradSq (ψtilde t) (z i)))) :=
                MeasureTheory.integral_const_mul _ _
          _ = (B t).toReal + M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
                (1 / 2) * ((n : ℝ) * (G t).toReal) := by
                have hI1 : Integrable
                    (fun z : Fin n → DataSpace d =>
                      2 * (∑ i : Fin n,
                        gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)))
                    (ν t) := hBF.const_mul 2
                have hI2 : Integrable
                    (fun z : Fin n → DataSpace d =>
                      (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2))
                    (ν t) := hSF2.const_mul (2 * M ^ 2)
                have hI3 : Integrable
                    (fun z : Fin n → DataSpace d =>
                      ∑ i : Fin n, gradSq (ψtilde t) (z i)) (ν t) := hGS
                have hI12 : Integrable
                    (fun z : Fin n → DataSpace d =>
                      2 * (∑ i : Fin n,
                        gradSq (fun y : DataSpace d => F (Function.update z i y)) (z i)) +
                      (2 * M ^ 2) * (∑ i : Fin n, ∑ _a : Fin d, (F z) ^ 2))
                    (ν t) := hI1.add hI2
                rw [MeasureTheory.integral_add hI12 hI3,
                  MeasureTheory.integral_add hI1 hI2,
                  MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  hBF_real t htIcc hderivF ht.2.2.2.2.2, hSF2_eval,
                  (hgradSum t htIcc hGt).2]
                ring
      have hdiff_le : |MeasureTheory.integral (ν t) Pr -
          MeasureTheory.integral (ν t) PF| ≤
          (B t).toReal + M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
            (1 / 2) * ((n : ℝ) * (G t).toReal) := by
        have htmp := (habs.trans hmono)
        rw [hKdiff_eval] at htmp
        rw [hdiff_eq]
        exact htmp
      have hPF_Pr_eq :
          MeasureTheory.integral (ν t) Pr - MeasureTheory.integral (ν t) PF =
          MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner
                    (fun y : DataSpace d => Fr r (Function.update z i y))
                    (ψtilde t) (z i)) -
            MeasureTheory.integral (ν t)
              (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner
                    (fun y : DataSpace d => F (Function.update z i y))
                    (ψtilde t) (z i)) := by
        rfl
      have hdiff_abs : |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i)) -
          MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))| ≤
          (B t).toReal + M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
            (1 / 2) * ((n : ℝ) * (G t).toReal) := by
        rw [← hPF_Pr_eq]
        exact hdiff_le
      have habs_mul : |(1 - lam) *
            (MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => Fr r (Function.update z i y))
                      (ψtilde t) (z i)) -
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i)))| =
          (1 - lam) * |MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => Fr r (Function.update z i y))
                      (ψtilde t) (z i)) -
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i))| := by
        rw [abs_mul, abs_of_nonneg hOneMinusNonneg]
      rw [habs_mul]
      have hmul := mul_le_mul_of_nonneg_left hdiff_abs hOneMinusNonneg
      have hBcoef : (1 - lam) * (B t).toReal ≤ (B t).toReal := by
        have := mul_le_mul_of_nonneg_right hlam1 hBn
        have : (1 - lam) * (B t).toReal ≤ 1 * (B t).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) hBn
        simpa using this
      have hAcoef : (1 - lam) * (M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal)) ≤
          M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) := by
        have hnonneg : 0 ≤ M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) := by positivity
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - lam ≤ 1) hnonneg
        simpa using this
      have hGcoef : (1 - lam) * ((1 / 2) * ((n : ℝ) * (G t).toReal)) ≤
          (n : ℝ) ^ 2 * g t := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnn : 0 ≤ (n : ℝ) := by linarith
        have hle_n2 : (n : ℝ) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        have h1 : (1 - lam) * ((1 / 2) * ((n : ℝ) * (G t).toReal)) =
            ((n : ℝ) / 2) * ((1 - lam) * (G t).toReal) := by ring
        have h2 : ((n : ℝ) / 2) * ((1 - lam) * (G t).toReal) ≤
            ((n : ℝ) / 2) * g t :=
          mul_le_mul_of_nonneg_left hGmul (by linarith)
        have h3 : ((n : ℝ) / 2) * g t ≤ (n : ℝ) ^ 2 * g t :=
          mul_le_mul_of_nonneg_right hle_n2 hgn
        exact h1.trans_le (h2.trans h3)
      have hle : (1 - lam) * |MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => Fr r (Function.update z i y))
                  (ψtilde t) (z i)) -
          MeasureTheory.integral (ν t)
            (fun z : Fin n → DataSpace d =>
              ∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i))| ≤
          M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
            (B t).toReal + (n : ℝ) ^ 2 * g t := by
        have hdist : (1 - lam) *
              ((B t).toReal + M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
                (1 / 2) * ((n : ℝ) * (G t).toReal)) =
            (1 - lam) * (B t).toReal +
              (1 - lam) * (M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal)) +
              (1 - lam) * ((1 / 2) * ((n : ℝ) * (G t).toReal)) := by ring
        linarith
      have hdom_leA : (A t).toReal ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hdom_leB : (B t).toReal ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hdom_leg : g t ≤ (A t).toReal + (B t).toReal + g t := by linarith
      have hMA_nonneg : 0 ≤ M ^ 2 * ((n : ℝ) * (d : ℝ)) := by positivity
      have hMApart : M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) ≤
          (M ^ 2 * ((n : ℝ) * (d : ℝ))) *
            ((A t).toReal + (B t).toReal + g t) := by
        have hrew : M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) =
            (M ^ 2 * ((n : ℝ) * (d : ℝ))) * (A t).toReal := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hdom_leA hMA_nonneg
      have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hgpart : (n : ℝ) ^ 2 * g t ≤ (n : ℝ) ^ 2 *
          ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_left hdom_leg hn2_nonneg
      have hcomb : M ^ 2 * ((n : ℝ) * (d : ℝ) * (A t).toReal) +
            (B t).toReal + (n : ℝ) ^ 2 * g t ≤
          (1 + (n : ℝ) ^ 2 + M ^ 2 * ((n : ℝ) * (d : ℝ))) *
            ((A t).toReal + (B t).toReal + g t) := by
        nlinarith
      have hCbig : 1 + (n : ℝ) ^ 2 + M ^ 2 * ((n : ℝ) * (d : ℝ)) ≤ C := by
        have h1 : 0 ≤ 20 * M ^ 2 := by positivity
        have h2 : 0 ≤ 19 * M ^ 2 * (n : ℝ) * (d : ℝ) := by positivity
        have h3 : 0 ≤ 19 * (n : ℝ) ^ 2 := by positivity
        have h4 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
        have h5 : 0 ≤ M ^ 2 := sq_nonneg _
        have hrew : M ^ 2 * ((n : ℝ) * (d : ℝ)) =
            M ^ 2 * (n : ℝ) * (d : ℝ) := by ring
        dsimp [C]
        linarith
      have hCmul : (1 + (n : ℝ) ^ 2 + M ^ 2 * ((n : ℝ) * (d : ℝ))) *
            ((A t).toReal + (B t).toReal + g t) ≤
          C * ((A t).toReal + (B t).toReal + g t) :=
        mul_le_mul_of_nonneg_right hCbig hdomn
      exact hle.trans (hcomb.trans hCmul)
  have h_bound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∀ r : ℕ,
        |R (Fr r) t - R F t| ≤
          (2 * C) * ((A t).toReal + (B t).toReal + g t)) ∧
      |R F t| ≤ (2 * C) * ((A t).toReal + (B t).toReal + g t) := by
    filter_upwards [h_score_diff_bound_ae, h_grad_diff_bound_ae,
      h_score_F_bound_ae, h_grad_F_bound_ae] with t hSd hGd hSF hGF
    have hdiff : ∀ r : ℕ,
        |R (Fr r) t - R F t| ≤
          (2 * C) * ((A t).toReal + (B t).toReal + g t) := by
      intro r
      have hEq : R (Fr r) t - R F t =
          (1 - lam) *
              (MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    ∑ i : Fin n,
                      gradInner
                        (fun y : DataSpace d => Fr r (Function.update z i y))
                        (ψtilde t) (z i)) -
                MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    ∑ i : Fin n,
                      gradInner
                        (fun y : DataSpace d => F (Function.update z i y))
                        (ψtilde t) (z i))) +
            lam *
              (MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    Fr r z * ∑ i : Fin n, ψ t (z i)) -
                MeasureTheory.integral (ν t)
                  (fun z : Fin n → DataSpace d =>
                    F z * ∑ i : Fin n, ψ t (z i))) := by
        rw [hR (fun z => Fr r z) t, hR F t]
        ring
      have hSabs : |lam *
            (MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  Fr r z * ∑ i : Fin n, ψ t (z i)) -
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  F z * ∑ i : Fin n, ψ t (z i)))| ≤
          C * ((A t).toReal + (B t).toReal + g t) := by
        rw [abs_mul, abs_of_nonneg hlam0]
        exact hSd r
      calc
        |R (Fr r) t - R F t|
            = |(1 - lam) *
                  (MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        ∑ i : Fin n,
                          gradInner
                            (fun y : DataSpace d => Fr r (Function.update z i y))
                            (ψtilde t) (z i)) -
                    MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        ∑ i : Fin n,
                          gradInner
                            (fun y : DataSpace d => F (Function.update z i y))
                            (ψtilde t) (z i))) +
                lam *
                  (MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        Fr r z * ∑ i : Fin n, ψ t (z i)) -
                    MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        F z * ∑ i : Fin n, ψ t (z i)))| := by
                  rw [hEq]
        _ ≤ |(1 - lam) *
                  (MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        ∑ i : Fin n,
                          gradInner
                            (fun y : DataSpace d => Fr r (Function.update z i y))
                            (ψtilde t) (z i)) -
                    MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        ∑ i : Fin n,
                          gradInner
                            (fun y : DataSpace d => F (Function.update z i y))
                            (ψtilde t) (z i)))| +
              |lam *
                  (MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        Fr r z * ∑ i : Fin n, ψ t (z i)) -
                    MeasureTheory.integral (ν t)
                      (fun z : Fin n → DataSpace d =>
                        F z * ∑ i : Fin n, ψ t (z i)))| := abs_add_le _ _
        _ ≤ C * ((A t).toReal + (B t).toReal + g t) +
              C * ((A t).toReal + (B t).toReal + g t) :=
              add_le_add (hGd r) hSabs
        _ = (2 * C) * ((A t).toReal + (B t).toReal + g t) := by ring
    have hFbound : |R F t| ≤
        (2 * C) * ((A t).toReal + (B t).toReal + g t) := by
      calc
        |R F t| = |(1 - lam) *
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i)) +
            lam *
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  F z * ∑ i : Fin n, ψ t (z i))| := by
                rw [hR F t]
        _ ≤ |(1 - lam) *
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner
                      (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i))| +
            |lam *
              MeasureTheory.integral (ν t)
                (fun z : Fin n → DataSpace d =>
                  F z * ∑ i : Fin n, ψ t (z i))| := abs_add_le _ _
        _ ≤ C * ((A t).toReal + (B t).toReal + g t) +
              C * ((A t).toReal + (B t).toReal + g t) :=
              add_le_add hGF hSF
        _ = (2 * C) * ((A t).toReal + (B t).toReal + g t) := by ring
    exact ⟨hdiff, hFbound⟩
  have hRF_asm : AEStronglyMeasurable (fun t : ℝ => R F t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aemeasurable_of_tendsto_metrizable_ae'
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun r : ℕ => fun t : ℝ => R (Fr r) t)
      (g := fun t : ℝ => R F t)
      (fun r => (hR_meas r).aemeasurable) hconv_ae).aestronglyMeasurable
  have hbound_int : Integrable
      (fun t : ℝ =>
        (2 * C) * ((A t).toReal + (B t).toReal + g t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [mul_comm] using hdom_int_Ioo.const_mul (2 * C)
  have hRF_int : Integrable (fun t : ℝ => R F t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hbound_int.mono' hRF_asm (by
      filter_upwards [h_bound_ae] with t ht
      rw [Real.norm_eq_abs]
      exact ht.2)
  have habs_asm : ∀ r : ℕ, AEStronglyMeasurable
      (fun t : ℝ => |R (Fr r) t - R F t|)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r
    have hsub := (hR_meas r).sub hRF_asm
    have hnorm := hsub.norm
    simpa [Real.norm_eq_abs] using hnorm
  have habs_bound : ∀ r : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖|R (Fr r) t - R F t|‖ ≤
        (2 * C) * ((A t).toReal + (B t).toReal + g t) := by
    intro r
    filter_upwards [h_bound_ae] with t ht
    simpa [Real.norm_eq_abs] using ht.1 r
  have hlim_abs : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun r : ℕ => |R (Fr r) t - R F t|) atTop (𝓝 0) := by
    filter_upwards [hconv_ae] with t ht
    have h0 : Tendsto (fun r : ℕ => R (Fr r) t - R F t) atTop (𝓝 0) := by
      simpa using ht.sub_const (R F t)
    have h := h0.abs
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hint_grad_or, hint_score_or] with t h1 h2
    exact ⟨h1, h2⟩
  · exact hRF_asm
  · exact hRF_int
  · intro r
    have hdiff_int : Integrable
        (fun t : ℝ => R (Fr r) t - R F t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hbound_int.mono' ((hR_meas r).sub hRF_asm) (by
        filter_upwards [h_bound_ae] with t ht
        rw [Real.norm_eq_abs]
        exact ht.1 r)
    have hnorm_int := hdiff_int.norm
    simpa [Real.norm_eq_abs] using hnorm_int
  · simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ =>
        (2 * C) * ((A t).toReal + (B t).toReal + g t))
      habs_asm hbound_int habs_bound hlim_abs
  /- @proof-region region.target-node.session.079f8b1a176704b8 end -/

end Statlib.Imported

