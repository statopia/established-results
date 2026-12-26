import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem product_energy_finite_b02485df : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ (psi t) =ᵐ[mu t] (psiTilde t))
    (henergy :
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        (∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
          ∂(mu t)) ∂volume < ⊤),
    ∫⁻ t in Set.Icc (0 : ℝ) 1,
      (∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t))) ∂volume < ⊤ := by
  /- @proof-region region.target-node.session.941379feb0d45ed3 begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hreg henergy
  have hfixed : ∀ t : ℝ, IsProbabilityMeasure (mu t) →
      LocallyLipschitz (psiTilde t) →
      (psi t) =ᵐ[mu t] (psiTilde t) →
      (∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t)))
      ≤ (n : ENNReal) * (n : ENNReal) *
        (∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
          ∂(mu t)) := by
    intro t hmut hlip hae
    haveI : IsProbabilityMeasure (mu t) := hmut
    have haePi :
        (fun z : Fin n → DataSpace d => fun i : Fin n => psi t (z i))
          =ᵐ[Measure.pi (fun _ : Fin n => mu t)]
        fun z : Fin n → DataSpace d => fun i : Fin n => psiTilde t (z i) := by
      apply Measure.ae_eq_pi
      intro i
      exact hae
    have hsumAE :
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, psi t (z i))
          =ᵐ[Measure.pi (fun _ : Fin n => mu t)]
        fun z : Fin n → DataSpace d => ∑ i : Fin n, psiTilde t (z i) := by
      exact haePi.mono fun z hz =>
        congrArg (fun f : Fin n → ℝ => ∑ i : Fin n, f i) hz
    have hintegrandAE :
        (fun z : Fin n → DataSpace d =>
          ENNReal.ofReal
            (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
              (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i)))
          =ᵐ[Measure.pi (fun _ : Fin n => mu t)]
        fun z : Fin n → DataSpace d =>
          ENNReal.ofReal
            (lam * (∑ i : Fin n, psiTilde t (z i)) ^ 2 +
              (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i)) := by
      refine hsumAE.mono ?_
      intro z hz
      have hz' : (∑ i : Fin n, psi t (z i)) = ∑ i : Fin n, psiTilde t (z i) := hz
      simpa [hz']
    rw [MeasureTheory.lintegral_congr_ae hintegrandAE]
    have hpderiv_meas : ∀ a : Fin d,
        Measurable (fun x : DataSpace d => pderiv (psiTilde t) x a) := by
      intro a
      unfold pderiv
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).continuous.measurable.comp
        (measurable_fderiv ℝ (psiTilde t))
    have hgrad_meas : Measurable (gradSq (psiTilde t)) := by
      unfold gradSq
      refine Finset.measurable_sum Finset.univ ?_
      intro a _
      simpa [pow_two] using (hpderiv_meas a).mul (hpderiv_meas a)
    have hpsi_meas : Measurable (psiTilde t) := hlip.continuous.measurable
    have hreal_meas : Measurable (fun x : DataSpace d =>
        lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) := by
      have h1 : Measurable (fun _ : DataSpace d => lam) := measurable_const
      have h2 : Measurable (fun _ : DataSpace d => 1 - lam) := measurable_const
      have hsq : Measurable (fun x : DataSpace d => (psiTilde t x) ^ 2) := by
        simpa [pow_two] using hpsi_meas.mul hpsi_meas
      exact (h1.mul hsq).add (h2.mul hgrad_meas)
    have hF_meas : Measurable (fun x : DataSpace d =>
        ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)) :=
      ENNReal.measurable_ofReal.comp hreal_meas
    let F : DataSpace d → ENNReal := fun x : DataSpace d =>
      ENNReal.ofReal
        (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
    have hF : Measurable F := hF_meas
    let I : ENNReal := ∫⁻ x : DataSpace d, F x ∂(mu t)
    have hbound : ∀ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psiTilde t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ≤ (n : ENNReal) * ∑ i : Fin n, F (z i) := by
      intro z
      let a : Fin n → ℝ := fun i => psiTilde t (z i)
      let q : Fin n → ℝ := fun i => gradSq (psiTilde t) (z i)
      have hq_nonneg : ∀ i : Fin n, 0 ≤ q i := by
        intro i
        simp only [q, gradSq]
        exact Finset.sum_nonneg fun a _ => sq_nonneg _
      have hqsum_nonneg : 0 ≤ ∑ i : Fin n, q i :=
        Finset.sum_nonneg fun i _ => hq_nonneg i
      have hsq_le : (∑ i : Fin n, a i) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
        simpa [a] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a))
      have honelam : 0 ≤ 1 - lam := by linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hn
      have hsqterm : lam * (∑ i : Fin n, a i) ^ 2 ≤
          (n : ℝ) * (lam * ∑ i : Fin n, (a i) ^ 2) := by
        calc lam * (∑ i : Fin n, a i) ^ 2
            ≤ lam * ((n : ℝ) * ∑ i : Fin n, (a i) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_le hlam0
          _ = (n : ℝ) * (lam * ∑ i : Fin n, (a i) ^ 2) := by ring
      have hqterm : (1 - lam) * ∑ i : Fin n, q i ≤
          (n : ℝ) * ((1 - lam) * ∑ i : Fin n, q i) := by
        calc (1 - lam) * ∑ i : Fin n, q i
            = (1 : ℝ) * ((1 - lam) * ∑ i : Fin n, q i) := by ring
          _ ≤ (n : ℝ) * ((1 - lam) * ∑ i : Fin n, q i) :=
                mul_le_mul_of_nonneg_right hn1 (mul_nonneg honelam hqsum_nonneg)
      have hsum_decomp :
          ∑ i : Fin n, (lam * (a i) ^ 2 + (1 - lam) * q i) =
            lam * (∑ i : Fin n, (a i) ^ 2) +
              (1 - lam) * ∑ i : Fin n, q i := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      have hreal_le :
          lam * (∑ i : Fin n, a i) ^ 2 +
              (1 - lam) * ∑ i : Fin n, q i
            ≤ (n : ℝ) *
              ∑ i : Fin n, (lam * (a i) ^ 2 + (1 - lam) * q i) := by
        rw [hsum_decomp]
        calc lam * (∑ i : Fin n, a i) ^ 2 +
              (1 - lam) * ∑ i : Fin n, q i
            ≤ (n : ℝ) * (lam * ∑ i : Fin n, (a i) ^ 2) +
                (n : ℝ) * ((1 - lam) * ∑ i : Fin n, q i) :=
                add_le_add hsqterm hqterm
          _ = (n : ℝ) * (lam * ∑ i : Fin n, (a i) ^ 2 +
                (1 - lam) * ∑ i : Fin n, q i) := by ring
      have hhi_nonneg : ∀ i : Fin n,
          0 ≤ lam * (a i) ^ 2 + (1 - lam) * q i := by
        intro i
        exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
          (mul_nonneg honelam (hq_nonneg i))
      have hsum_ofReal :
          ENNReal.ofReal (∑ i : Fin n,
              (lam * (a i) ^ 2 + (1 - lam) * q i)) =
            ∑ i : Fin n,
              ENNReal.ofReal (lam * (a i) ^ 2 + (1 - lam) * q i) := by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
        · simp
        · intro b s hb ih
          rw [Finset.sum_insert hb, Finset.sum_insert hb]
          rw [ENNReal.ofReal_add (hhi_nonneg b)
            (Finset.sum_nonneg fun i _ => hhi_nonneg i), ih]
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
      calc
        ENNReal.ofReal
            (lam * (∑ i : Fin n, psiTilde t (z i)) ^ 2 +
              (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
          ≤ ENNReal.ofReal
              ((n : ℝ) *
                ∑ i : Fin n,
                  (lam * (a i) ^ 2 + (1 - lam) * q i)) :=
              ENNReal.ofReal_le_ofReal hreal_le
        _ = (n : ENNReal) * ∑ i : Fin n, F (z i) := by
              rw [ENNReal.ofReal_mul hn_nonneg, ENNReal.ofReal_natCast,
                hsum_ofReal]
    have hmono :
        (∫⁻ z : Fin n → DataSpace d,
          ENNReal.ofReal
            (lam * (∑ i : Fin n, psiTilde t (z i)) ^ 2 +
              (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        ≤ ∫⁻ z : Fin n → DataSpace d,
            ((n : ENNReal) * ∑ i : Fin n, F (z i))
            ∂(Measure.pi (fun _ : Fin n => mu t)) :=
      MeasureTheory.lintegral_mono hbound
    have hmap : ∀ i : Fin n,
        Measure.map (Function.eval i)
            (Measure.pi (fun _ : Fin n => mu t)) = mu t := by
      intro i
      rw [Measure.pi_map_eval]
      simp
    have hmarg : ∀ i : Fin n,
        (∫⁻ z : Fin n → DataSpace d, F (z i)
          ∂(Measure.pi (fun _ : Fin n => mu t))) = I := by
      intro i
      calc
        (∫⁻ z : Fin n → DataSpace d, F (z i)
            ∂(Measure.pi (fun _ : Fin n => mu t)))
          = ∫⁻ x : DataSpace d, F x
              ∂(Measure.map (Function.eval i)
                (Measure.pi (fun _ : Fin n => mu t))) := by
                symm
                exact MeasureTheory.lintegral_map hF (measurable_pi_apply i)
        _ = ∫⁻ x : DataSpace d, F x ∂(mu t) := by rw [hmap i]
    have hIntegralSum :
        (∫⁻ z : Fin n → DataSpace d,
          ((n : ENNReal) * ∑ i : Fin n, F (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
          = (n : ENNReal) * (n : ENNReal) * I := by
      calc
        (∫⁻ z : Fin n → DataSpace d,
          ((n : ENNReal) * ∑ i : Fin n, F (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
          = ∫⁻ z : Fin n → DataSpace d,
              (∑ i : Fin n, (n : ENNReal) * F (z i))
              ∂(Measure.pi (fun _ : Fin n => mu t)) := by
                simp only [Finset.mul_sum]
        _ = ∑ i : Fin n,
              (∫⁻ z : Fin n → DataSpace d,
                (n : ENNReal) * F (z i)
                ∂(Measure.pi (fun _ : Fin n => mu t))) := by
                apply MeasureTheory.lintegral_finset_sum
                intro i hi
                exact (hF.comp (measurable_pi_apply i)).const_mul (n : ENNReal)
        _ = ∑ i : Fin n,
              ((n : ENNReal) *
                (∫⁻ z : Fin n → DataSpace d, F (z i)
                  ∂(Measure.pi (fun _ : Fin n => mu t)))) := by
                apply Finset.sum_congr rfl
                intro i hi
                exact MeasureTheory.lintegral_const_mul' (n : ENNReal)
                  (fun z : Fin n → DataSpace d => F (z i)) (by simp)
        _ = ∑ i : Fin n, ((n : ENNReal) * I) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [hmarg i]
        _ = (n : ENNReal) * (n : ENNReal) * I := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                rw [mul_assoc]
    refine le_trans hmono ?_
    rw [hIntegralSum]
  have hpoint : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t)))
      ≤ (n : ENNReal) * (n : ENNReal) *
        (∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
          ∂(mu t)) :=
    (hreg.and (MeasureTheory.ae_restrict_mem measurableSet_Icc)).mono
      fun t ht => hfixed t (hmu t ht.2).1 ht.1.1 ht.1.2
  calc
    (∫⁻ t in Set.Icc (0 : ℝ) 1,
      (∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t))) ∂volume)
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1,
          ((n : ENNReal) * (n : ENNReal) *
            (∫⁻ x : DataSpace d,
              ENNReal.ofReal
                (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
              ∂(mu t))) ∂volume := lintegral_mono_ae hpoint
    _ = (n : ENNReal) * (n : ENNReal) *
          (∫⁻ t in Set.Icc (0 : ℝ) 1,
            (∫⁻ x : DataSpace d,
              ENNReal.ofReal
                (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x)
              ∂(mu t)) ∂volume) := by
        apply MeasureTheory.lintegral_const_mul'
        exact ENNReal.mul_ne_top (by simp) (by simp)
    _ < ⊤ := by
        apply ENNReal.mul_lt_top
        · apply ENNReal.mul_lt_top <;> simp
        · exact henergy
  /- @proof-region region.target-node.session.941379feb0d45ed3 end -/

end Statlib.Imported

