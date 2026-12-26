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
theorem pointwise_transport_source_energy_bound_c7ed2b8d : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hF_compact : HasCompactSupport F),
    let shift : (Fin n → DataSpace d) → Fin n → Fin d → ℝ → (Fin n → DataSpace d) :=
      fun z i a s => Function.update z i ((z i) + Pi.single a s)
    let DF : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
      fun z i a => deriv (fun s : ℝ => F (shift z i a s)) 0
    let Est : ℝ → ℝ → Prop := fun C C' =>
      ∀ (mu : Measure (DataSpace d)), InP2ac mu →
      ∀ (psi psiTilde : DataSpace d → ℝ),
        LocallyLipschitz psiTilde → psi =ᵐ[mu] psiTilde →
      ∀ (G : (Fin n → DataSpace d) → ℝ), Measurable G →
      let DG : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
        fun z i a => deriv (fun s : ℝ => G (shift z i a s)) 0
      ∀ (eps : ℝ), 0 < eps →
      (∀ z : Fin n → DataSpace d, |G z - F z| ≤ eps) →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        DifferentiableAt ℝ (fun s : ℝ => G (shift z i a s)) 0) →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |DG z i a - DF z i a| ≤ eps) →
      (∀ (i : Fin n) (a : Fin d),
        Measurable (fun z : Fin n → DataSpace d => DG z i a)) →
      let nu : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => mu)
      let H : ENNReal :=
        ∫⁻ x : DataSpace d,
          ENNReal.ofReal (lam * (psiTilde x) ^ 2 +
            (1 - lam) * ∑ a : Fin d, (pderiv psiTilde x a) ^ 2) ∂mu
      let RF : ℝ :=
        (1 - lam) * (∫ z : Fin n → DataSpace d,
          ∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a ∂nu) +
        lam * (∫ z : Fin n → DataSpace d,
          F z * ∑ i : Fin n, psi (z i) ∂nu)
      let RG : ℝ :=
        (1 - lam) * (∫ z : Fin n → DataSpace d,
          ∑ i : Fin n, ∑ a : Fin d, DG z i a * pderiv psiTilde (z i) a ∂nu) +
        lam * (∫ z : Fin n → DataSpace d,
          G z * ∑ i : Fin n, psi (z i) ∂nu)
      ENNReal.ofReal |RF| ≤ ENNReal.ofReal C * (1 + H) ∧
      ENNReal.ofReal |RG - RF| ≤ ENNReal.ofReal C' * ENNReal.ofReal eps * (1 + H) ∧
      (H < ⊤ → |RF| ≤ C * (1 + H.toReal) ∧
        |RG - RF| ≤ C' * eps * (1 + H.toReal))
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ Est C C') ∧
    (∀ M : ℝ, 1 ≤ M →
      (∀ z : Fin n → DataSpace d, |F z| ≤ M) →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d), |DF z i a| ≤ M) →
      0 < M * (n : ℝ) * ((d : ℝ) + 1) / 2 ∧
      0 < (n : ℝ) * ((d : ℝ) + 1) / 2 ∧
      Est (M * (n : ℝ) * ((d : ℝ) + 1) / 2) ((n : ℝ) * ((d : ℝ) + 1) / 2)) := by
  /- @proof-region region.target-node.session.523669a9e40031c9 begin -/
  intro d n hn lam hlam0 hlam1 F hF_smooth hF_compact
  let shift : (Fin n → DataSpace d) → Fin n → Fin d → ℝ → (Fin n → DataSpace d) :=
    fun z i a s => Function.update z i ((z i) + Pi.single a s)
  let DF : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
    fun z i a => deriv (fun s : ℝ => F (shift z i a s)) 0
  let Est : ℝ → ℝ → Prop := fun C C' =>
    ∀ (mu : Measure (DataSpace d)), InP2ac mu →
    ∀ (psi psiTilde : DataSpace d → ℝ),
      LocallyLipschitz psiTilde → psi =ᵐ[mu] psiTilde →
    ∀ (G : (Fin n → DataSpace d) → ℝ), Measurable G →
    let DG : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
      fun z i a => deriv (fun s : ℝ => G (shift z i a s)) 0
    ∀ (eps : ℝ), 0 < eps →
    (∀ z : Fin n → DataSpace d, |G z - F z| ≤ eps) →
    (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DifferentiableAt ℝ (fun s : ℝ => G (shift z i a s)) 0) →
    (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |DG z i a - DF z i a| ≤ eps) →
    (∀ (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d => DG z i a)) →
    let nu : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => mu)
    let H : ENNReal :=
      ∫⁻ x : DataSpace d,
        ENNReal.ofReal (lam * (psiTilde x) ^ 2 +
          (1 - lam) * ∑ a : Fin d, (pderiv psiTilde x a) ^ 2) ∂mu
    let RF : ℝ :=
      (1 - lam) * (∫ z : Fin n → DataSpace d,
        ∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a ∂nu) +
      lam * (∫ z : Fin n → DataSpace d,
        F z * ∑ i : Fin n, psi (z i) ∂nu)
    let RG : ℝ :=
      (1 - lam) * (∫ z : Fin n → DataSpace d,
        ∑ i : Fin n, ∑ a : Fin d, DG z i a * pderiv psiTilde (z i) a ∂nu) +
      lam * (∫ z : Fin n → DataSpace d,
        G z * ∑ i : Fin n, psi (z i) ∂nu)
    ENNReal.ofReal |RF| ≤ ENNReal.ofReal C * (1 + H) ∧
    ENNReal.ofReal |RG - RF| ≤ ENNReal.ofReal C' * ENNReal.ofReal eps * (1 + H) ∧
    (H < ⊤ → |RF| ≤ C * (1 + H.toReal) ∧
      |RG - RF| ≤ C' * eps * (1 + H.toReal))
  change (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ Est C C') ∧
    (∀ M : ℝ, 1 ≤ M →
      (∀ z : Fin n → DataSpace d, |F z| ≤ M) →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d), |DF z i a| ≤ M) →
      0 < M * (n : ℝ) * ((d : ℝ) + 1) / 2 ∧
      0 < (n : ℝ) * ((d : ℝ) + 1) / 2 ∧
      Est (M * (n : ℝ) * ((d : ℝ) + 1) / 2) ((n : ℝ) * ((d : ℝ) + 1) / 2))
  have hDF_eq : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DF z i a = fderiv ℝ F z (Pi.single i (Pi.single a (1 : ℝ))) := by
    intro z i a
    let e : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hshift : (fun s : ℝ => F (shift z i a s)) = fun s : ℝ => F (z + s • e) := by
      funext s
      congr 1
      ext j b
      by_cases hji : j = i
      · subst hji
        simp [shift, e, Function.update, Pi.single]
      · simp [shift, e, Function.update, Pi.single, hji]
    have hDiff : DifferentiableAt ℝ F z :=
      hF_smooth.contDiffAt.differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s) (1 : ℝ) 0 := hasDerivAt_id 0
      have h2 : HasDerivAt (fun s : ℝ => s • e) e 0 := by
        simpa using h1.smul_const e
      simpa using h2.const_add z
    have hFderivAt : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • e) := by
      simpa using hDiff.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => F (z + s • e)) (fderiv ℝ F z e) 0 := by
      simpa [Function.comp] using hFderivAt.comp_hasDerivAt 0 hline
    change deriv (fun s : ℝ => F (shift z i a s)) 0 = _
    rw [hshift]
    exact hcomp.deriv
  have hDF_meas : ∀ (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d => DF z i a) := by
    intro i a
    have hEq : (fun z : Fin n → DataSpace d => DF z i a) =
        fun z => fderiv ℝ F z (Pi.single i (Pi.single a (1 : ℝ))) := by
      funext z
      exact hDF_eq z i a
    rw [hEq]
    exact (Continuous.measurable
      (by continuity : Continuous fun L : (Fin n → DataSpace d) →L[ℝ] ℝ =>
        L (Pi.single i (Pi.single a (1 : ℝ))))).comp (measurable_fderiv ℝ F)

  have hEst_bound : ∀ (M : ℝ), 1 ≤ M →
      (∀ z : Fin n → DataSpace d, |F z| ≤ M) →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d), |DF z i a| ≤ M) →
      Est (M * (n : ℝ) * ((d : ℝ) + 1) / 2) ((n : ℝ) * ((d : ℝ) + 1) / 2) := by
    intro M hM hFM hDFM
    let C : ℝ := M * (n : ℝ) * ((d : ℝ) + 1) / 2
    let C' : ℝ := (n : ℝ) * ((d : ℝ) + 1) / 2
    change Est C C'
    dsimp only [Est]
    intro mu hmu psi psiTilde hLip hpsi G hG
    intro eps heps hGF hGsmooth hDGclose hDGmeas
    let DG : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
      fun z i a => deriv (fun s : ℝ => G (shift z i a s)) 0
    let nu : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => mu)
    let H : ENNReal :=
      ∫⁻ x : DataSpace d,
        ENNReal.ofReal (lam * (psiTilde x) ^ 2 +
          (1 - lam) * ∑ a : Fin d, (pderiv psiTilde x a) ^ 2) ∂mu
    let RF : ℝ :=
      (1 - lam) * (∫ z : Fin n → DataSpace d,
        ∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a ∂nu) +
      lam * (∫ z : Fin n → DataSpace d,
        F z * ∑ i : Fin n, psi (z i) ∂nu)
    let RG : ℝ :=
      (1 - lam) * (∫ z : Fin n → DataSpace d,
        ∑ i : Fin n, ∑ a : Fin d, DG z i a * pderiv psiTilde (z i) a ∂nu) +
      lam * (∫ z : Fin n → DataSpace d,
        G z * ∑ i : Fin n, psi (z i) ∂nu)
    change ENNReal.ofReal |RF| ≤ ENNReal.ofReal C * (1 + H) ∧
      ENNReal.ofReal |RG - RF| ≤ ENNReal.ofReal C' * ENNReal.ofReal eps * (1 + H) ∧
      (H < ⊤ → |RF| ≤ C * (1 + H.toReal) ∧
        |RG - RF| ≤ C' * eps * (1 + H.toReal))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdR : 0 < (d : ℝ) + 1 := by positivity
    have hCpos : 0 < C := by dsimp [C]; positivity
    have hC'pos : 0 < C' := by dsimp [C']; positivity
    by_cases hHlt : H < ⊤
    · haveI : IsProbabilityMeasure mu := hmu.1
      let g : DataSpace d → ℝ :=
        fun x => lam * (psiTilde x) ^ 2 +
          (1 - lam) * ∑ a : Fin d, (pderiv psiTilde x a) ^ 2
      have hpsiTilde_cont : Continuous psiTilde := hLip.continuous
      have hpderiv_meas (a : Fin d) :
          Measurable (fun x : DataSpace d => pderiv psiTilde x a) := by
        unfold pderiv
        exact (Continuous.measurable
          (by continuity : Continuous fun L : DataSpace d →L[ℝ] ℝ =>
            L (Pi.single a (1 : ℝ)))).comp (measurable_fderiv ℝ psiTilde)
      have hg_meas : Measurable g := by
        dsimp [g]
        measurability
      have hlamc : 0 ≤ 1 - lam := by linarith
      have hg_nonneg : ∀ x : DataSpace d, 0 ≤ g x := by
        intro x
        dsimp [g]
        have hs : 0 ≤ ∑ a : Fin d, (pderiv psiTilde x a) ^ 2 :=
          Finset.sum_nonneg (fun a _ => sq_nonneg _)
        exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hlamc hs)
      have hHlint : ∫⁻ x : DataSpace d, ENNReal.ofReal (g x) ∂mu < ⊤ := by
        simpa [H, g] using hHlt
      have hg_fin : HasFiniteIntegral g mu :=
        (MeasureTheory.hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall hg_nonneg)).2 hHlint
      have hg_integrable : Integrable g mu :=
        ⟨hg_meas.aestronglyMeasurable, hg_fin⟩
      have hg_eq : ∫ x : DataSpace d, g x ∂mu = H.toReal := by
        have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_integrable
          (Filter.Eventually.of_forall hg_nonneg)
        have hint_nonneg : 0 ≤ ∫ x : DataSpace d, g x ∂mu :=
          MeasureTheory.integral_nonneg hg_nonneg
        have hto := congrArg ENNReal.toReal hof
        rw [ENNReal.toReal_ofReal hint_nonneg] at hto
        simpa [H, g] using hto
      let c : ℝ := 1 - lam
      have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
      let TF : (Fin n → DataSpace d) → ℝ :=
        fun z => ∑ i : Fin n, ∑ a : Fin d, DF z i a * pderiv psiTilde (z i) a
      let TG : (Fin n → DataSpace d) → ℝ :=
        fun z => ∑ i : Fin n, ∑ a : Fin d, DG z i a * pderiv psiTilde (z i) a
      let SF : (Fin n → DataSpace d) → ℝ :=
        fun z => F z * ∑ i : Fin n, psi (z i)
      let SG : (Fin n → DataSpace d) → ℝ :=
        fun z => G z * ∑ i : Fin n, psi (z i)
      have hpderiv_coord_meas (i : Fin n) (a : Fin d) :
          Measurable (fun z : Fin n → DataSpace d => pderiv psiTilde (z i) a) :=
        (hpderiv_meas a).comp (measurable_pi_apply i)
      have hTF_meas : Measurable TF := by
        dsimp [TF]
        measurability
      have hTG_meas : Measurable TG := by
        dsimp [TG]
        measurability
      have hpsiCoord_ae (i : Fin n) :
          (fun z : Fin n → DataSpace d => psi (z i)) =ᵐ[nu] fun z => psiTilde (z i) := by
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => mu) i
        simpa [nu, Function.comp] using hmp.quasiMeasurePreserving.ae_eq_comp hpsi
      have hpsi_expr_ae (i : Fin n) :
          (fun z : Fin n → DataSpace d => psi (z i)) =ᵐ[nu]
            fun z => psiTilde (z i) := hpsiCoord_ae i
      have hpsi_coord_ae_meas (i : Fin n) :
          AEStronglyMeasurable (fun z : Fin n → DataSpace d => psi (z i)) nu := by
        have hcont : Continuous (fun z : Fin n → DataSpace d => psiTilde (z i)) :=
          hpsiTilde_cont.comp (continuous_apply i)
        exact (hcont.aestronglyMeasurable).congr (hpsiCoord_ae i).symm
      have hF_cont : Continuous F := hF_smooth.continuous
      have hsum_psi_ae_meas :
          AEStronglyMeasurable (fun z : Fin n → DataSpace d => ∑ i : Fin n, psi (z i)) nu := by
        have hsumfun : (∑ i : Fin n, fun z : Fin n → DataSpace d => psi (z i)) =
            fun z => ∑ i : Fin n, psi (z i) := by
          funext z
          exact Finset.sum_apply z Finset.univ (fun i z => psi (z i))
        rw [← hsumfun]
        exact Finset.aestronglyMeasurable_sum (s := Finset.univ)
          (fun i _ => hpsi_coord_ae_meas i)
      have hSF_ae_meas : AEStronglyMeasurable SF nu := by
        dsimp [SF]
        exact hF_cont.aestronglyMeasurable.mul hsum_psi_ae_meas
      have hSG_ae_meas : AEStronglyMeasurable SG nu := by
        dsimp [SG]
        exact hG.aestronglyMeasurable.mul hsum_psi_ae_meas
      have hterm_mu (a : Fin d) :
          Integrable (fun x : DataSpace d => c * (pderiv psiTilde x a) ^ 2) mu := by
        refine MeasureTheory.Integrable.mono' hg_integrable ?_ ?_
        · exact (by measurability :
            Measurable (fun x : DataSpace d => c * (pderiv psiTilde x a) ^ 2)).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nonneg (sq_nonneg _))]
          have ha : (pderiv psiTilde x a) ^ 2 ≤
              ∑ b : Fin d, (pderiv psiTilde x b) ^ 2 :=
            Finset.single_le_sum (fun b _ => sq_nonneg (pderiv psiTilde x b))
              (Finset.mem_univ a)
          have h1 : c * (pderiv psiTilde x a) ^ 2 ≤
              c * ∑ b : Fin d, (pderiv psiTilde x b) ^ 2 :=
            mul_le_mul_of_nonneg_left ha hc_nonneg
          have h2 : 0 ≤ lam * (psiTilde x) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
          dsimp [g, c]
          exact le_trans h1 (le_add_of_nonneg_left h2)
      have hpsiTerm_mu :
          Integrable (fun x : DataSpace d => lam * (psiTilde x) ^ 2) mu := by
        refine MeasureTheory.Integrable.mono' hg_integrable ?_ ?_
        · exact (by measurability :
            Measurable (fun x : DataSpace d => lam * (psiTilde x) ^ 2)).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam0 (sq_nonneg _))]
          have hs : 0 ≤ ∑ a : Fin d, (pderiv psiTilde x a) ^ 2 :=
            Finset.sum_nonneg (fun a _ => sq_nonneg _)
          dsimp [g, c]
          exact le_add_of_nonneg_right (mul_nonneg hc_nonneg hs)
      have hterm_nu (i : Fin n) (a : Fin d) :
          Integrable (fun z : Fin n → DataSpace d =>
            c * (pderiv psiTilde (z i) a) ^ 2) nu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d => c * (pderiv psiTilde x a) ^ 2) (hterm_mu a))
      have hpsiTerm_nu (i : Fin n) :
          Integrable (fun z : Fin n → DataSpace d =>
            lam * (psiTilde (z i)) ^ 2) nu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d => lam * (psiTilde x) ^ 2) hpsiTerm_mu)
      have hc_le_one : c ≤ 1 := by dsimp [c]; linarith
      have hTsum_mu :
          Integrable (fun x : DataSpace d =>
            ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) mu :=
        MeasureTheory.integrable_finset_sum Finset.univ (fun a _ => hterm_mu a)
      have hTsum_nonneg : ∀ x : DataSpace d,
          0 ≤ ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2 :=
        fun x => Finset.sum_nonneg (fun a _ => mul_nonneg hc_nonneg (sq_nonneg _))
      have hTsum_bound_mu :
          ∫ x : DataSpace d, (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu ≤
            H.toReal := by
        have hle : (fun x : DataSpace d =>
              ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ≤ g := by
          intro x
          dsimp [g, c]
          rw [Finset.mul_sum]
          exact le_add_of_nonneg_left (mul_nonneg hlam0 (sq_nonneg _))
        calc ∫ x : DataSpace d, (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu
            ≤ ∫ x : DataSpace d, g x ∂mu :=
              MeasureTheory.integral_mono hTsum_mu hg_integrable hle
          _ = H.toReal := hg_eq
      have hpsiTerm_bound_mu :
          ∫ x : DataSpace d, lam * (psiTilde x) ^ 2 ∂mu ≤ H.toReal := by
        have hle : (fun x : DataSpace d => lam * (psiTilde x) ^ 2) ≤ g := by
          intro x
          dsimp [g]
          have hs : 0 ≤ (1 - lam) * ∑ a : Fin d, (pderiv psiTilde x a) ^ 2 :=
            mul_nonneg (by linarith) (Finset.sum_nonneg (fun a _ => sq_nonneg _))
          exact le_add_of_nonneg_right hs
        calc ∫ x : DataSpace d, lam * (psiTilde x) ^ 2 ∂mu
            ≤ ∫ x : DataSpace d, g x ∂mu :=
              MeasureTheory.integral_mono hpsiTerm_mu hg_integrable hle
          _ = H.toReal := hg_eq
      have hTsum_nu (i : Fin n) :
          Integrable (fun z : Fin n → DataSpace d =>
            ∑ a : Fin d, c * (pderiv psiTilde (z i) a) ^ 2) nu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d =>
              ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) hTsum_mu)
      have hTsum_ae_mu :
          AEStronglyMeasurable (fun x : DataSpace d =>
            ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) mu := by
        have hm : Measurable (fun x : DataSpace d =>
            ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) := by
          measurability
        exact hm.aestronglyMeasurable
      have hTsum_integral_eval (i : Fin n) :
          ∫ z : Fin n → DataSpace d,
              (∑ a : Fin d, c * (pderiv psiTilde (z i) a) ^ 2) ∂nu =
            ∫ x : DataSpace d,
              (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d =>
              ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) hTsum_ae_mu)
      have hpsiTerm_ae_mu :
          AEStronglyMeasurable (fun x : DataSpace d => lam * (psiTilde x) ^ 2) mu := by
        exact hpsiTerm_mu.aestronglyMeasurable
      have hpsiTerm_integral_eval (i : Fin n) :
          ∫ z : Fin n → DataSpace d, lam * (psiTilde (z i)) ^ 2 ∂nu =
            ∫ x : DataSpace d, lam * (psiTilde x) ^ 2 ∂mu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d => lam * (psiTilde x) ^ 2) hpsiTerm_ae_mu)
      have hterm_integral_eval (i : Fin n) (a : Fin d) :
          ∫ z : Fin n → DataSpace d,
              c * (pderiv psiTilde (z i) a) ^ 2 ∂nu =
            ∫ x : DataSpace d, c * (pderiv psiTilde x a) ^ 2 ∂mu := by
        simpa [nu, Function.comp] using
          (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => mu) (i := i)
            (f := fun x : DataSpace d => c * (pderiv psiTilde x a) ^ 2)
            (hterm_mu a).aestronglyMeasurable)
      haveI : IsProbabilityMeasure nu := by
        dsimp [nu]
        infer_instance
      let TMajor : (Fin n → DataSpace d) → ℝ :=
        fun z => (M / 2) * ∑ i : Fin n, ∑ a : Fin d,
          (1 + c * (pderiv psiTilde (z i) a) ^ 2)
      let SMajor : (Fin n → DataSpace d) → ℝ :=
        fun z => (M / 2) * ∑ i : Fin n,
          (1 + lam * (psiTilde (z i)) ^ 2)
      have hTterm_nu_integrable (i : Fin n) (a : Fin d) :
          Integrable (fun z : Fin n → DataSpace d =>
            1 + c * (pderiv psiTilde (z i) a) ^ 2) nu :=
        (MeasureTheory.integrable_const (1 : ℝ)).add (hterm_nu i a)
      have hTinner_nu_integrable (i : Fin n) :
          Integrable (fun z : Fin n → DataSpace d =>
            ∑ a : Fin d, (1 + c * (pderiv psiTilde (z i) a) ^ 2)) nu :=
        MeasureTheory.integrable_finset_sum Finset.univ
          (fun a _ => hTterm_nu_integrable i a)
      have hTTall_nu_integrable :
          Integrable (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, ∑ a : Fin d,
              (1 + c * (pderiv psiTilde (z i) a) ^ 2)) nu :=
        MeasureTheory.integrable_finset_sum Finset.univ
          (fun i _ => hTinner_nu_integrable i)
      have hTMajor_integrable : Integrable TMajor nu := by
        exact hTTall_nu_integrable.const_mul (M / 2)
      have hSterm_nu_integrable (i : Fin n) :
          Integrable (fun z : Fin n → DataSpace d =>
            1 + lam * (psiTilde (z i)) ^ 2) nu :=
        (MeasureTheory.integrable_const (1 : ℝ)).add (hpsiTerm_nu i)
      have hSMajor_integrable : Integrable SMajor nu := by
        have hsum : Integrable (fun z : Fin n → DataSpace d =>
            ∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2)) nu :=
          MeasureTheory.integrable_finset_sum Finset.univ
            (fun i _ => hSterm_nu_integrable i)
        exact hsum.const_mul (M / 2)
      have hTterm_integral_eval (i : Fin n) (a : Fin d) :
          ∫ z : Fin n → DataSpace d,
              (1 + c * (pderiv psiTilde (z i) a) ^ 2) ∂nu =
            1 + ∫ x : DataSpace d, c * (pderiv psiTilde x a) ^ 2 ∂mu := by
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (1 : ℝ))
          (hterm_nu i a), hterm_integral_eval i a]
        simp
      have hTinner_integral_eval (i : Fin n) :
          ∫ z : Fin n → DataSpace d,
              (∑ a : Fin d,
                (1 + c * (pderiv psiTilde (z i) a) ^ 2)) ∂nu =
            (d : ℝ) + ∫ x : DataSpace d,
              (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu := by
        calc ∫ z : Fin n → DataSpace d,
            (∑ a : Fin d, (1 + c * (pderiv psiTilde (z i) a) ^ 2)) ∂nu
            = ∑ a : Fin d, ∫ z : Fin n → DataSpace d,
                (1 + c * (pderiv psiTilde (z i) a) ^ 2) ∂nu :=
              MeasureTheory.integral_finset_sum Finset.univ
                (fun a _ => hTterm_nu_integrable i a)
          _ = ∑ a : Fin d, (1 + ∫ x : DataSpace d,
                c * (pderiv psiTilde x a) ^ 2 ∂mu) := by
              apply Finset.sum_congr rfl
              intro a _
              exact hTterm_integral_eval i a
          _ = (d : ℝ) + ∑ a : Fin d, ∫ x : DataSpace d,
                c * (pderiv psiTilde x a) ^ 2 ∂mu := by
              rw [Finset.sum_add_distrib]
              simp
          _ = (d : ℝ) + ∫ x : DataSpace d,
                (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu := by
              rw [← MeasureTheory.integral_finset_sum Finset.univ
                (fun a _ => hterm_mu a)]
      have hTall_integral_eval :
          ∫ z : Fin n → DataSpace d,
              (∑ i : Fin n, ∑ a : Fin d,
                (1 + c * (pderiv psiTilde (z i) a) ^ 2)) ∂nu =
            (n : ℝ) * ((d : ℝ) + ∫ x : DataSpace d,
              (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu) := by
        calc ∫ z : Fin n → DataSpace d,
            (∑ i : Fin n, ∑ a : Fin d,
              (1 + c * (pderiv psiTilde (z i) a) ^ 2)) ∂nu
            = ∑ i : Fin n, ∫ z : Fin n → DataSpace d,
                (∑ a : Fin d,
                  (1 + c * (pderiv psiTilde (z i) a) ^ 2)) ∂nu :=
              MeasureTheory.integral_finset_sum Finset.univ
                (fun i _ => hTinner_nu_integrable i)
          _ = ∑ _i : Fin n, ((d : ℝ) + ∫ x : DataSpace d,
                (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hTinner_integral_eval i
          _ = (n : ℝ) * ((d : ℝ) + ∫ x : DataSpace d,
                (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hTMajor_integral_eq :
          ∫ z : Fin n → DataSpace d, TMajor z ∂nu =
            (M / 2) * ((n : ℝ) * ((d : ℝ) + ∫ x : DataSpace d,
              (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu)) := by
        dsimp only [TMajor]
        rw [MeasureTheory.integral_const_mul, hTall_integral_eval]
      have hSterm_integral_eval (i : Fin n) :
          ∫ z : Fin n → DataSpace d,
              (1 + lam * (psiTilde (z i)) ^ 2) ∂nu =
            1 + ∫ x : DataSpace d, lam * (psiTilde x) ^ 2 ∂mu := by
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (1 : ℝ))
          (hpsiTerm_nu i), hpsiTerm_integral_eval i]
        simp
      have hSall_integral_eval :
          ∫ z : Fin n → DataSpace d,
              (∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2)) ∂nu =
            (n : ℝ) * (1 + ∫ x : DataSpace d,
              lam * (psiTilde x) ^ 2 ∂mu) := by
        calc ∫ z : Fin n → DataSpace d,
            (∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2)) ∂nu
            = ∑ i : Fin n, ∫ z : Fin n → DataSpace d,
                (1 + lam * (psiTilde (z i)) ^ 2) ∂nu :=
              MeasureTheory.integral_finset_sum Finset.univ
                (fun i _ => hSterm_nu_integrable i)
          _ = ∑ _i : Fin n, (1 + ∫ x : DataSpace d,
                lam * (psiTilde x) ^ 2 ∂mu) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hSterm_integral_eval i
          _ = (n : ℝ) * (1 + ∫ x : DataSpace d,
                lam * (psiTilde x) ^ 2 ∂mu) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hSMajor_integral_eq :
          ∫ z : Fin n → DataSpace d, SMajor z ∂nu =
            (M / 2) * ((n : ℝ) * (1 + ∫ x : DataSpace d,
              lam * (psiTilde x) ^ 2 ∂mu)) := by
        dsimp only [SMajor]
        rw [MeasureTheory.integral_const_mul, hSall_integral_eval]
      have hcoeff_abs_le : ∀ (a u : ℝ), 0 ≤ a → a ≤ 1 →
          a * |u| ≤ (1 + a * u ^ 2) / 2 := by
        intro a u ha0 ha1
        have h1 : 2 * |a * u| ≤ 1 + (a * u) ^ 2 := by
          have hsq := sq_nonneg (1 - |a * u|)
          have hsqabs : |a * u| ^ 2 = (a * u) ^ 2 := sq_abs _
          nlinarith [hsq, hsqabs]
        have habs : |a * u| = a * |u| := by
          rw [abs_mul, abs_of_nonneg ha0]
        have ha2 : a ^ 2 ≤ a := by
          nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
        have hsquare : (a * u) ^ 2 ≤ a * u ^ 2 := by
          have hu2 := sq_nonneg u
          have h := mul_le_mul_of_nonneg_right ha2 hu2
          nlinarith [h]
        rw [habs] at h1
        nlinarith [h1, hsquare]
      have hTransportPointwise :
          ∀ (A : (Fin n → DataSpace d) → Fin n → Fin d → ℝ) (K : ℝ),
            0 ≤ K → (∀ z i a, |A z i a| ≤ K) → ∀ z,
            c * |∑ i : Fin n, ∑ a : Fin d, A z i a * pderiv psiTilde (z i) a| ≤
              (K / 2) * ∑ i : Fin n, ∑ a : Fin d,
                (1 + c * (pderiv psiTilde (z i) a) ^ 2) := by
        intro A K hK hA z
        have hterm : ∀ (i : Fin n) (a : Fin d),
            c * |A z i a * pderiv psiTilde (z i) a| ≤
              (K / 2) * (1 + c * (pderiv psiTilde (z i) a) ^ 2) := by
          intro i a
          have h1 : c * |A z i a * pderiv psiTilde (z i) a| ≤
              c * (K * |pderiv psiTilde (z i) a|) := by
            apply mul_le_mul_of_nonneg_left _ hc_nonneg
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hA z i a) (abs_nonneg _)
          have h2 : c * (K * |pderiv psiTilde (z i) a|) =
              K * (c * |pderiv psiTilde (z i) a|) := by ring
          have h3 : K * (c * |pderiv psiTilde (z i) a|) ≤
              K * ((1 + c * (pderiv psiTilde (z i) a) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left
              (hcoeff_abs_le c (pderiv psiTilde (z i) a) hc_nonneg hc_le_one) hK
          have h4 : K * ((1 + c * (pderiv psiTilde (z i) a) ^ 2) / 2) =
              (K / 2) * (1 + c * (pderiv psiTilde (z i) a) ^ 2) := by ring
          exact le_trans h1 (le_trans (by rw [h2]; exact h3) (le_of_eq h4))
        have habs1 : |∑ i : Fin n,
              ∑ a : Fin d, A z i a * pderiv psiTilde (z i) a| ≤
            ∑ i : Fin n,
              |∑ a : Fin d, A z i a * pderiv psiTilde (z i) a| :=
          Finset.abs_sum_le_sum_abs _ _
        have habs2 : ∀ i : Fin n,
            |∑ a : Fin d, A z i a * pderiv psiTilde (z i) a| ≤
              ∑ a : Fin d, |A z i a * pderiv psiTilde (z i) a| :=
          fun i => Finset.abs_sum_le_sum_abs _ _
        have habs : |∑ i : Fin n,
              ∑ a : Fin d, A z i a * pderiv psiTilde (z i) a| ≤
            ∑ i : Fin n, ∑ a : Fin d,
              |A z i a * pderiv psiTilde (z i) a| := by
          refine le_trans habs1 ?_
          exact Finset.sum_le_sum (fun i _ => habs2 i)
        calc c * |∑ i : Fin n,
              ∑ a : Fin d, A z i a * pderiv psiTilde (z i) a|
            ≤ c * (∑ i : Fin n, ∑ a : Fin d,
                |A z i a * pderiv psiTilde (z i) a|) :=
              mul_le_mul_of_nonneg_left habs hc_nonneg
          _ = ∑ i : Fin n, ∑ a : Fin d,
                c * |A z i a * pderiv psiTilde (z i) a| := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin n, ∑ a : Fin d,
                (K / 2) * (1 + c * (pderiv psiTilde (z i) a) ^ 2) := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro a _
              exact hterm i a
          _ = (K / 2) * ∑ i : Fin n, ∑ a : Fin d,
                (1 + c * (pderiv psiTilde (z i) a) ^ 2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
      have hTF_c_abs_bound : ∀ z : Fin n → DataSpace d,
          c * |TF z| ≤ TMajor z := by
        intro z
        dsimp only [TF, TMajor]
        exact hTransportPointwise DF M hMpos.le hDFM z
      let TDelta : (Fin n → DataSpace d) → ℝ :=
        fun z => ∑ i : Fin n, ∑ a : Fin d,
          (DG z i a - DF z i a) * pderiv psiTilde (z i) a
      have hTDelta_c_abs_bound : ∀ z : Fin n → DataSpace d,
          c * |TDelta z| ≤ (eps / M) * TMajor z := by
        intro z
        have hbase := hTransportPointwise (fun z i a => DG z i a - DF z i a) eps heps.le
          (by intro z i a; exact hDGclose z i a) z
        have hscale : (eps / 2) * ∑ i : Fin n, ∑ a : Fin d,
              (1 + c * (pderiv psiTilde (z i) a) ^ 2) =
            (eps / M) * TMajor z := by
          dsimp only [TMajor]
          field_simp [hMpos.ne']
        simpa [TDelta, hscale] using hbase
      have hpsiSum_ae :
          (fun z : Fin n → DataSpace d => ∑ i : Fin n, psi (z i)) =ᵐ[nu]
            fun z => ∑ i : Fin n, psiTilde (z i) := by
        have hall : ∀ᵐ z : Fin n → DataSpace d ∂nu,
            ∀ i : Fin n, psi (z i) = psiTilde (z i) :=
          Filter.eventually_all.mpr (fun i => hpsiCoord_ae i)
        filter_upwards [hall] with z hz
        exact Finset.sum_congr rfl (fun i _ => hz i)
      have hSF_lam_abs_bound : ∀ᵐ z : Fin n → DataSpace d ∂nu,
          lam * |SF z| ≤ SMajor z := by
        filter_upwards [hpsiSum_ae] with z hz
        dsimp only [SF, SMajor]
        have hsum_abs : |∑ i : Fin n, psi (z i)| ≤
            ∑ i : Fin n, |psiTilde (z i)| := by
          rw [hz]
          exact Finset.abs_sum_le_sum_abs _ _
        calc lam * |F z * ∑ i : Fin n, psi (z i)|
            = lam * (|F z| * |∑ i : Fin n, psi (z i)|) := by
              rw [abs_mul]
          _ ≤ lam * (M * |∑ i : Fin n, psi (z i)|) := by
              apply mul_le_mul_of_nonneg_left _ hlam0
              exact mul_le_mul_of_nonneg_right (hFM z) (abs_nonneg _)
          _ ≤ lam * (M * ∑ i : Fin n, |psiTilde (z i)|) := by
              apply mul_le_mul_of_nonneg_left _ hlam0
              exact mul_le_mul_of_nonneg_left hsum_abs hMpos.le
          _ = M * ∑ i : Fin n, lam * |psiTilde (z i)| := by
              have hfactor : (∑ i : Fin n, lam * |psiTilde (z i)|) =
                  lam * ∑ i : Fin n, |psiTilde (z i)| := by
                rw [Finset.mul_sum]
              rw [hfactor]
              ring
          _ ≤ M * ∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2) / 2 := by
              apply mul_le_mul_of_nonneg_left _ hMpos.le
              exact Finset.sum_le_sum (fun i _ =>
                hcoeff_abs_le lam (psiTilde (z i)) hlam0 hlam1)
          _ = (M / 2) * ∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2) := by
              simp_rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
      have hSDiff_lam_abs_bound : ∀ᵐ z : Fin n → DataSpace d ∂nu,
          lam * |SG z - SF z| ≤ (eps / M) * SMajor z := by
        filter_upwards [hpsiSum_ae] with z hz
        dsimp only [SG, SF, SMajor]
        have hdiff_eq : G z * (∑ i : Fin n, psi (z i)) -
              F z * (∑ i : Fin n, psi (z i)) =
            (G z - F z) * ∑ i : Fin n, psi (z i) := by ring
        have hsum_abs : |∑ i : Fin n, psi (z i)| ≤
            ∑ i : Fin n, |psiTilde (z i)| := by
          rw [hz]
          exact Finset.abs_sum_le_sum_abs _ _
        have hbase : lam * |(G z - F z) * (∑ i : Fin n, psi (z i))| ≤
            (eps / 2) * ∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2) := by
          calc lam * |(G z - F z) * (∑ i : Fin n, psi (z i))|
              = lam * (|G z - F z| * |∑ i : Fin n, psi (z i)|) := by
                rw [abs_mul]
            _ ≤ lam * (eps * |∑ i : Fin n, psi (z i)|) := by
                apply mul_le_mul_of_nonneg_left _ hlam0
                exact mul_le_mul_of_nonneg_right (hGF z) (abs_nonneg _)
            _ ≤ lam * (eps * ∑ i : Fin n, |psiTilde (z i)|) := by
                apply mul_le_mul_of_nonneg_left _ hlam0
                exact mul_le_mul_of_nonneg_left hsum_abs heps.le
            _ = M * ∑ i : Fin n, (eps / M) * (lam * |psiTilde (z i)|) := by
                have hfactor : (∑ i : Fin n, (eps / M) * (lam * |psiTilde (z i)|)) =
                    (eps / M) * (lam * ∑ i : Fin n, |psiTilde (z i)|) := by
                  simp_rw [Finset.mul_sum]
                rw [hfactor]
                field_simp [hMpos.ne']
            _ ≤ M * ∑ i : Fin n, (eps / M) *
                  ((1 + lam * (psiTilde (z i)) ^ 2) / 2) := by
                apply mul_le_mul_of_nonneg_left _ hMpos.le
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_left
                  (hcoeff_abs_le lam (psiTilde (z i)) hlam0 hlam1)
                  (div_nonneg heps.le hMpos.le)
            _ = (eps / 2) * ∑ i : Fin n, (1 + lam * (psiTilde (z i)) ^ 2) := by
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                field_simp [hMpos.ne']
        have hscaled : (eps / 2) * ∑ i : Fin n,
              (1 + lam * (psiTilde (z i)) ^ 2) =
            (eps / M) * ((M / 2) * ∑ i : Fin n,
              (1 + lam * (psiTilde (z i)) ^ 2)) := by
          field_simp [hMpos.ne']
        rw [hdiff_eq]
        exact le_trans hbase (le_of_eq hscaled)
      have hTDelta_meas : Measurable TDelta := by
        dsimp only [TDelta]
        measurability
      have hTDiff_fun : (fun z : Fin n → DataSpace d => TG z - TF z) = TDelta := by
        funext z
        dsimp only [TG, TF, TDelta]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hSDiff_ae_meas :
          AEStronglyMeasurable (fun z : Fin n → DataSpace d => SG z - SF z) nu :=
        hSG_ae_meas.sub hSF_ae_meas
      have hTF_integrable_of_pos (hcpos : 0 < c) : Integrable TF nu := by
        refine MeasureTheory.Integrable.mono'
          (hTMajor_integrable.const_mul (1 / c)) hTF_meas.aestronglyMeasurable ?_
        apply Filter.Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs]
        have hbound := hTF_c_abs_bound z
        calc |TF z| = (1 / c) * (c * |TF z|) := by
              field_simp [hcpos.ne']
          _ ≤ (1 / c) * TMajor z :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
      have hTDelta_integrable_of_pos (hcpos : 0 < c) : Integrable TDelta nu := by
        refine MeasureTheory.Integrable.mono'
          ((hTMajor_integrable.const_mul (eps / M)).const_mul (1 / c))
          hTDelta_meas.aestronglyMeasurable ?_
        apply Filter.Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs]
        have hbound := hTDelta_c_abs_bound z
        calc |TDelta z| = (1 / c) * (c * |TDelta z|) := by
              field_simp [hcpos.ne']
          _ ≤ (1 / c) * ((eps / M) * TMajor z) :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = (1 / c) * (eps / M * TMajor z) := rfl
      have hTG_integrable_of_pos (hcpos : 0 < c) : Integrable TG nu := by
        have hTFint := hTF_integrable_of_pos hcpos
        have hDTint := hTDelta_integrable_of_pos hcpos
        have hTG_eq : TG = fun z => TF z + TDelta z := by
          funext z
          have h := congr_fun hTDiff_fun z
          linarith
        rw [hTG_eq]
        exact hTFint.add hDTint
      have hTransport_F_integral_bound (hcpos : 0 < c) :
          |c * (∫ z : Fin n → DataSpace d, TF z ∂nu)| ≤
            ∫ z : Fin n → DataSpace d, TMajor z ∂nu := by
        have hTFint := hTF_integrable_of_pos hcpos
        calc |c * (∫ z : Fin n → DataSpace d, TF z ∂nu)|
            = c * |∫ z : Fin n → DataSpace d, TF z ∂nu| := by
              rw [abs_mul, abs_of_nonneg hc_nonneg]
          _ ≤ c * ∫ z : Fin n → DataSpace d, |TF z| ∂nu :=
              mul_le_mul_of_nonneg_left
                (MeasureTheory.abs_integral_le_integral_abs) hc_nonneg
          _ = ∫ z : Fin n → DataSpace d, c * |TF z| ∂nu :=
              (MeasureTheory.integral_const_mul c (fun z => |TF z|)).symm
          _ ≤ ∫ z : Fin n → DataSpace d, TMajor z ∂nu := by
              apply MeasureTheory.integral_mono
              · exact hTFint.abs.const_mul c
              · exact hTMajor_integrable
              · intro z
                exact hTF_c_abs_bound z
      have hTransport_diff_integral_bound (hcpos : 0 < c) :
          |c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
                (∫ z : Fin n → DataSpace d, TF z ∂nu))| ≤
            (eps / M) * (∫ z : Fin n → DataSpace d, TMajor z ∂nu) := by
        have hTFint := hTF_integrable_of_pos hcpos
        have hDTint := hTDelta_integrable_of_pos hcpos
        have hTGint := hTG_integrable_of_pos hcpos
        have hdiffInt : (∫ z : Fin n → DataSpace d, TG z ∂nu) -
              (∫ z : Fin n → DataSpace d, TF z ∂nu) =
            ∫ z : Fin n → DataSpace d, TDelta z ∂nu := by
          rw [← MeasureTheory.integral_sub hTGint hTFint]
          rw [hTDiff_fun]
        calc |c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
              (∫ z : Fin n → DataSpace d, TF z ∂nu))|
            = c * |∫ z : Fin n → DataSpace d, TDelta z ∂nu| := by
              rw [hdiffInt, abs_mul, abs_of_nonneg hc_nonneg]
          _ ≤ c * ∫ z : Fin n → DataSpace d, |TDelta z| ∂nu :=
              mul_le_mul_of_nonneg_left
                (MeasureTheory.abs_integral_le_integral_abs) hc_nonneg
          _ = ∫ z : Fin n → DataSpace d, c * |TDelta z| ∂nu :=
              (MeasureTheory.integral_const_mul c (fun z => |TDelta z|)).symm
          _ ≤ ∫ z : Fin n → DataSpace d, (eps / M) * TMajor z ∂nu := by
              apply MeasureTheory.integral_mono
              · exact hDTint.abs.const_mul c
              · exact hTMajor_integrable.const_mul (eps / M)
              · intro z
                exact hTDelta_c_abs_bound z
          _ = (eps / M) * (∫ z : Fin n → DataSpace d, TMajor z ∂nu) :=
              MeasureTheory.integral_const_mul (eps / M) (fun z => TMajor z)
      have hSF_integrable_of_pos (hlpos : 0 < lam) : Integrable SF nu := by
        refine MeasureTheory.Integrable.mono'
          (hSMajor_integrable.const_mul (1 / lam)) hSF_ae_meas ?_
        filter_upwards [hSF_lam_abs_bound] with z hz
        rw [Real.norm_eq_abs]
        calc |SF z| = (1 / lam) * (lam * |SF z|) := by
              field_simp [hlpos.ne']
          _ ≤ (1 / lam) * SMajor z :=
              mul_le_mul_of_nonneg_left hz (by positivity)
      have hSDiff_integrable_of_pos (hlpos : 0 < lam) :
          Integrable (fun z : Fin n → DataSpace d => SG z - SF z) nu := by
        refine MeasureTheory.Integrable.mono'
          ((hSMajor_integrable.const_mul (eps / M)).const_mul (1 / lam))
          hSDiff_ae_meas ?_
        filter_upwards [hSDiff_lam_abs_bound] with z hz
        rw [Real.norm_eq_abs]
        calc |SG z - SF z| = (1 / lam) * (lam * |SG z - SF z|) := by
              field_simp [hlpos.ne']
          _ ≤ (1 / lam) * ((eps / M) * SMajor z) :=
              mul_le_mul_of_nonneg_left hz (by positivity)
          _ = (1 / lam) * (eps / M * SMajor z) := rfl
      have hSG_integrable_of_pos (hlpos : 0 < lam) : Integrable SG nu := by
        have hSFint := hSF_integrable_of_pos hlpos
        have hSDint := hSDiff_integrable_of_pos hlpos
        have hSG_eq : SG = fun z => SF z + (SG z - SF z) := by
          funext z
          ring
        rw [hSG_eq]
        exact hSFint.add hSDint
      have hSource_F_integral_bound (hlpos : 0 < lam) :
          |lam * (∫ z : Fin n → DataSpace d, SF z ∂nu)| ≤
            ∫ z : Fin n → DataSpace d, SMajor z ∂nu := by
        have hSFint := hSF_integrable_of_pos hlpos
        calc |lam * (∫ z : Fin n → DataSpace d, SF z ∂nu)|
            = lam * |∫ z : Fin n → DataSpace d, SF z ∂nu| := by
              rw [abs_mul, abs_of_nonneg hlam0]
          _ ≤ lam * ∫ z : Fin n → DataSpace d, |SF z| ∂nu :=
              mul_le_mul_of_nonneg_left
                (MeasureTheory.abs_integral_le_integral_abs) hlam0
          _ = ∫ z : Fin n → DataSpace d, lam * |SF z| ∂nu :=
              (MeasureTheory.integral_const_mul lam (fun z => |SF z|)).symm
          _ ≤ ∫ z : Fin n → DataSpace d, SMajor z ∂nu := by
              apply MeasureTheory.integral_mono_ae
              · exact hSFint.abs.const_mul lam
              · exact hSMajor_integrable
              · exact hSF_lam_abs_bound
      have hSource_diff_integral_bound (hlpos : 0 < lam) :
          |lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
                (∫ z : Fin n → DataSpace d, SF z ∂nu))| ≤
            (eps / M) * (∫ z : Fin n → DataSpace d, SMajor z ∂nu) := by
        have hSFint := hSF_integrable_of_pos hlpos
        have hSGint := hSG_integrable_of_pos hlpos
        have hdiffInt : (∫ z : Fin n → DataSpace d, SG z ∂nu) -
              (∫ z : Fin n → DataSpace d, SF z ∂nu) =
            ∫ z : Fin n → DataSpace d, (SG z - SF z) ∂nu := by
          exact (MeasureTheory.integral_sub hSGint hSFint).symm
        calc |lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
              (∫ z : Fin n → DataSpace d, SF z ∂nu))|
            = lam * |∫ z : Fin n → DataSpace d, (SG z - SF z) ∂nu| := by
              rw [hdiffInt, abs_mul, abs_of_nonneg hlam0]
          _ ≤ lam * ∫ z : Fin n → DataSpace d, |SG z - SF z| ∂nu :=
              mul_le_mul_of_nonneg_left
                (MeasureTheory.abs_integral_le_integral_abs) hlam0
          _ = ∫ z : Fin n → DataSpace d, lam * |SG z - SF z| ∂nu :=
              (MeasureTheory.integral_const_mul lam (fun z => |SG z - SF z|)).symm
          _ ≤ ∫ z : Fin n → DataSpace d, (eps / M) * SMajor z ∂nu := by
              apply MeasureTheory.integral_mono_ae
              · exact (hSDiff_integrable_of_pos hlpos).abs.const_mul lam
              · exact hSMajor_integrable.const_mul (eps / M)
              · exact hSDiff_lam_abs_bound
          _ = (eps / M) * (∫ z : Fin n → DataSpace d, SMajor z ∂nu) :=
              MeasureTheory.integral_const_mul (eps / M) (fun z => SMajor z)
      have hTMajor_nonneg : ∀ z : Fin n → DataSpace d, 0 ≤ TMajor z := by
        intro z
        dsimp only [TMajor]
        apply mul_nonneg (div_nonneg hMpos.le (by norm_num))
        apply Finset.sum_nonneg
        intro i _
        apply Finset.sum_nonneg
        intro a _
        have hs := mul_nonneg hc_nonneg (sq_nonneg (pderiv psiTilde (z i) a))
        linarith
      have hSMajor_nonneg : ∀ z : Fin n → DataSpace d, 0 ≤ SMajor z := by
        intro z
        dsimp only [SMajor]
        apply mul_nonneg (div_nonneg hMpos.le (by norm_num))
        apply Finset.sum_nonneg
        intro i _
        have hs := mul_nonneg hlam0 (sq_nonneg (psiTilde (z i)))
        linarith
      have hTMajor_integral_nonneg : 0 ≤ ∫ z : Fin n → DataSpace d, TMajor z ∂nu :=
        MeasureTheory.integral_nonneg hTMajor_nonneg
      have hSMajor_integral_nonneg : 0 ≤ ∫ z : Fin n → DataSpace d, SMajor z ∂nu :=
        MeasureTheory.integral_nonneg hSMajor_nonneg
      let Aint : ℝ := ∫ x : DataSpace d,
        (∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu
      let Bint : ℝ := ∫ x : DataSpace d, lam * (psiTilde x) ^ 2 ∂mu
      have hAB : Bint + Aint = H.toReal := by
        have hpoint : g = fun x : DataSpace d =>
            lam * (psiTilde x) ^ 2 +
              ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2 := by
          funext x
          dsimp [g, c]
          rw [Finset.mul_sum]
        calc Bint + Aint
            = ∫ x : DataSpace d, (lam * (psiTilde x) ^ 2 +
                ∑ a : Fin d, c * (pderiv psiTilde x a) ^ 2) ∂mu :=
              (MeasureTheory.integral_add hpsiTerm_mu hTsum_mu).symm
          _ = ∫ x : DataSpace d, g x ∂mu := by rw [hpoint]
          _ = H.toReal := hg_eq
      have hTMajor_integral_eq' :
          ∫ z : Fin n → DataSpace d, TMajor z ∂nu =
            (M / 2) * ((n : ℝ) * ((d : ℝ) + Aint)) := by
        simpa [Aint] using hTMajor_integral_eq
      have hSMajor_integral_eq' :
          ∫ z : Fin n → DataSpace d, SMajor z ∂nu =
            (M / 2) * ((n : ℝ) * (1 + Bint)) := by
        simpa [Bint] using hSMajor_integral_eq
      have hMajorSum_eq :
          (∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
              (∫ z : Fin n → DataSpace d, SMajor z ∂nu) =
            (M * (n : ℝ) / 2) * ((d : ℝ) + 1 + H.toReal) := by
        rw [hTMajor_integral_eq', hSMajor_integral_eq']
        have hAB' : Aint + Bint = H.toReal := by linarith
        calc (M / 2) * ((n : ℝ) * ((d : ℝ) + Aint)) +
              (M / 2) * ((n : ℝ) * (1 + Bint))
            = (M * (n : ℝ) / 2) * ((d : ℝ) + 1 + (Aint + Bint)) := by ring
          _ = (M * (n : ℝ) / 2) * ((d : ℝ) + 1 + H.toReal) := by rw [hAB']
      have hRF_split :
          RF = c * (∫ z : Fin n → DataSpace d, TF z ∂nu) +
            lam * (∫ z : Fin n → DataSpace d, SF z ∂nu) := by
        dsimp [RF, c, TF, SF]
      have hT_RF_bound :
          |c * (∫ z : Fin n → DataSpace d, TF z ∂nu)| ≤
            ∫ z : Fin n → DataSpace d, TMajor z ∂nu := by
        by_cases hc0 : c = 0
        · simp [hc0]
          exact hTMajor_integral_nonneg
        · have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
          exact hTransport_F_integral_bound hcpos
      have hS_RF_bound :
          |lam * (∫ z : Fin n → DataSpace d, SF z ∂nu)| ≤
            ∫ z : Fin n → DataSpace d, SMajor z ∂nu := by
        by_cases hl0 : lam = 0
        · simp [hl0]
          exact hSMajor_integral_nonneg
        · have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
          exact hSource_F_integral_bound hlpos
      have hRF_base :
          |RF| ≤ (∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
            (∫ z : Fin n → DataSpace d, SMajor z ∂nu) := by
        calc |RF|
            = |c * (∫ z : Fin n → DataSpace d, TF z ∂nu) +
                lam * (∫ z : Fin n → DataSpace d, SF z ∂nu)| := by rw [hRF_split]
          _ ≤ |c * (∫ z : Fin n → DataSpace d, TF z ∂nu)| +
                |lam * (∫ z : Fin n → DataSpace d, SF z ∂nu)| := abs_add_le _ _
          _ ≤ (∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
                (∫ z : Fin n → DataSpace d, SMajor z ∂nu) :=
              add_le_add hT_RF_bound hS_RF_bound
      have hRF_real : |RF| ≤ C * (1 + H.toReal) := by
        refine hRF_base.trans ?_
        rw [hMajorSum_eq]
        dsimp only [C]
        have hK : 0 ≤ M * (n : ℝ) / 2 := by positivity
        have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hH0 : 0 ≤ H.toReal := ENNReal.toReal_nonneg
        have hpoly : (d : ℝ) + 1 + H.toReal ≤
            ((d : ℝ) + 1) * (1 + H.toReal) := by
          nlinarith [mul_nonneg hd0 hH0]
        calc (M * (n : ℝ) / 2) * ((d : ℝ) + 1 + H.toReal)
            ≤ (M * (n : ℝ) / 2) * (((d : ℝ) + 1) * (1 + H.toReal)) :=
              mul_le_mul_of_nonneg_left hpoly hK
          _ = M * (n : ℝ) * ((d : ℝ) + 1) / 2 * (1 + H.toReal) := by ring
      have hRG_diff_split :
          RG - RF =
            c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
              (∫ z : Fin n → DataSpace d, TF z ∂nu)) +
            lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
              (∫ z : Fin n → DataSpace d, SF z ∂nu)) := by
        dsimp [RG, RF, c, TG, TF, SG, SF]
        ring
      have hT_diff_bound :
          |c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
            (∫ z : Fin n → DataSpace d, TF z ∂nu))| ≤
            (eps / M) * (∫ z : Fin n → DataSpace d, TMajor z ∂nu) := by
        by_cases hc0 : c = 0
        · simp [hc0]
          exact mul_nonneg (div_nonneg heps.le hMpos.le) hTMajor_integral_nonneg
        · have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
          exact hTransport_diff_integral_bound hcpos
      have hS_diff_bound :
          |lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
            (∫ z : Fin n → DataSpace d, SF z ∂nu))| ≤
            (eps / M) * (∫ z : Fin n → DataSpace d, SMajor z ∂nu) := by
        by_cases hl0 : lam = 0
        · simp [hl0]
          exact mul_nonneg (div_nonneg heps.le hMpos.le) hSMajor_integral_nonneg
        · have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
          exact hSource_diff_integral_bound hlpos
      have hDiff_base :
          |RG - RF| ≤ (eps / M) *
            ((∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
              (∫ z : Fin n → DataSpace d, SMajor z ∂nu)) := by
        calc |RG - RF|
            = |c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
                  (∫ z : Fin n → DataSpace d, TF z ∂nu)) +
                lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
                  (∫ z : Fin n → DataSpace d, SF z ∂nu))| := by
              rw [hRG_diff_split]
          _ ≤ |c * ((∫ z : Fin n → DataSpace d, TG z ∂nu) -
                  (∫ z : Fin n → DataSpace d, TF z ∂nu))| +
                |lam * ((∫ z : Fin n → DataSpace d, SG z ∂nu) -
                  (∫ z : Fin n → DataSpace d, SF z ∂nu))| := abs_add_le _ _
          _ ≤ (eps / M) * (∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
                (eps / M) * (∫ z : Fin n → DataSpace d, SMajor z ∂nu) :=
              add_le_add hT_diff_bound hS_diff_bound
          _ = (eps / M) * ((∫ z : Fin n → DataSpace d, TMajor z ∂nu) +
                (∫ z : Fin n → DataSpace d, SMajor z ∂nu)) := by ring
      have hDiff_real : |RG - RF| ≤ C' * eps * (1 + H.toReal) := by
        refine hDiff_base.trans ?_
        rw [hMajorSum_eq]
        dsimp only [C']
        have hcoef :
            (eps / M) * ((M * (n : ℝ) / 2) *
                ((d : ℝ) + 1 + H.toReal)) =
              (eps * (n : ℝ) / 2) * ((d : ℝ) + 1 + H.toReal) := by
          field_simp [hMpos.ne']
        rw [hcoef]
        have hK : 0 ≤ eps * (n : ℝ) / 2 := by positivity
        have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hH0 : 0 ≤ H.toReal := ENNReal.toReal_nonneg
        have hpoly : (d : ℝ) + 1 + H.toReal ≤
            ((d : ℝ) + 1) * (1 + H.toReal) := by
          nlinarith [mul_nonneg hd0 hH0]
        calc (eps * (n : ℝ) / 2) * ((d : ℝ) + 1 + H.toReal)
            ≤ (eps * (n : ℝ) / 2) * (((d : ℝ) + 1) * (1 + H.toReal)) :=
              mul_le_mul_of_nonneg_left hpoly hK
          _ = (n : ℝ) * ((d : ℝ) + 1) / 2 * eps * (1 + H.toReal) := by ring
      have hHto : ENNReal.ofReal H.toReal = H := ENNReal.ofReal_toReal hHlt.ne
      have honeH : ENNReal.ofReal (1 + H.toReal) = 1 + H := by
        rw [ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
          ENNReal.ofReal_one, hHto]
      have hC_enn : ENNReal.ofReal (C * (1 + H.toReal)) =
          ENNReal.ofReal C * (1 + H) := by
        rw [ENNReal.ofReal_mul hCpos.le, honeH]
      have hC'_enn : ENNReal.ofReal (C' * eps * (1 + H.toReal)) =
          ENNReal.ofReal C' * ENNReal.ofReal eps * (1 + H) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC'pos.le heps.le),
          ENNReal.ofReal_mul hC'pos.le, honeH]
      refine ⟨?_, ?_, ?_⟩
      · calc ENNReal.ofReal |RF|
            ≤ ENNReal.ofReal (C * (1 + H.toReal)) :=
              ENNReal.ofReal_le_ofReal hRF_real
          _ = ENNReal.ofReal C * (1 + H) := hC_enn
      · calc ENNReal.ofReal |RG - RF|
            ≤ ENNReal.ofReal (C' * eps * (1 + H.toReal)) :=
              ENNReal.ofReal_le_ofReal hDiff_real
          _ = ENNReal.ofReal C' * ENNReal.ofReal eps * (1 + H) := hC'_enn
      · intro _
        exact ⟨hRF_real, hDiff_real⟩
    · have hHtop : H = ⊤ := top_le_iff.mp (not_lt.mp hHlt)
      have hCne : ENNReal.ofReal C ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hCpos)
      have hC'epsne : ENNReal.ofReal C' * ENNReal.ofReal eps ≠ 0 := by
        exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hC'pos))
          (ne_of_gt (ENNReal.ofReal_pos.mpr heps))
      refine ⟨?_, ?_, ?_⟩
      · rw [hHtop, add_top, ENNReal.mul_top hCne]
        exact le_top
      · rw [hHtop, add_top, ENNReal.mul_top hC'epsne]
        exact le_top
      · intro h; exact (hHlt h).elim
  constructor
  · obtain ⟨MF, hF_bound⟩ :=
      hF_compact.exists_bound_of_continuous hF_smooth.continuous
    have hFderiv_cont : Continuous (fderiv ℝ F) :=
      hF_smooth.continuous_fderiv (by simp)
    have hFderiv_compact : HasCompactSupport (fderiv ℝ F) :=
      hF_compact.fderiv ℝ
    obtain ⟨MK, hK_bound⟩ :=
      hFderiv_compact.exists_bound_of_continuous hFderiv_cont
    let M0 : ℝ := max 1 (max MF MK)
    have hM0 : 1 ≤ M0 := le_max_left _ _
    have hFM0 : ∀ z : Fin n → DataSpace d, |F z| ≤ M0 := by
      intro z
      have h1 : |F z| ≤ MF := by
        simpa [Real.norm_eq_abs] using hF_bound z
      exact le_trans h1
        (le_trans (le_max_left MF MK) (le_max_right 1 (max MF MK)))
    have hDFM0 : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |DF z i a| ≤ M0 := by
      intro z i a
      let e : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]
        rw [Pi.norm_single, Pi.norm_single]
        norm_num
      calc |DF z i a|
          = |fderiv ℝ F z e| := by rw [hDF_eq z i a]
        _ = ‖fderiv ℝ F z e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ F z‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm (fderiv ℝ F z) e
        _ = ‖fderiv ℝ F z‖ := by rw [he_norm, mul_one]
        _ ≤ MK := hK_bound z
        _ ≤ M0 := le_trans (le_max_right MF MK) (le_max_right 1 (max MF MK))
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdR : 0 < (d : ℝ) + 1 := by positivity
    have hM0pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0
    refine ⟨M0 * (n : ℝ) * ((d : ℝ) + 1) / 2,
      (n : ℝ) * ((d : ℝ) + 1) / 2, ?_, ?_, ?_⟩
    · positivity
    · positivity
    · exact hEst_bound M0 hM0 hFM0 hDFM0
  · intro M hM hFM hDFM
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdR : 0 < (d : ℝ) + 1 := by positivity
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    refine ⟨?_, ?_, hEst_bound M hM hFM hDFM⟩
    · positivity
    · positivity
  /- @proof-region region.target-node.session.523669a9e40031c9 end -/

end Statlib.Imported

