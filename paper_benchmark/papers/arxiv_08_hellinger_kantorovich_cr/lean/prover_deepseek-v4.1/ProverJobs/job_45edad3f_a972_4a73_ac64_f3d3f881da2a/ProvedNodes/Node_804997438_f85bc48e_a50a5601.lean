import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_795996108_45072211_6eac1bc7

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
theorem cutoff_weighted_error_tendsto_zero_f85bc48e : ∀ (d n : ℕ)
    (ν : Measure (Fin n → DataSpace d))
    (hνfin : IsFiniteMeasure ν)
    (hνabs : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (F : (Fin n → DataSpace d) → ℝ)
    (hFlip : LocallyLipschitz F)
    (M : ℝ) (hM : 0 ≤ M) (hFbound : ∀ x, |F x| ≤ M)
    (hEnergy :
      ∫⁻ x, ENNReal.ofReal
        (lam * (F x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d => F (Function.update x i y))
              (x i) a) ^ 2) ∂ν < (⊤ : ENNReal))
    (C : ℝ) (hC : 0 ≤ C)
    (χ : ℕ → (Fin n → DataSpace d) → ℝ)
    (hχsmooth : ∀ k : ℕ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ k))
    (hχrange : ∀ (k : ℕ) (x : Fin n → DataSpace d),
      0 ≤ χ k x ∧ χ k x ≤ 1)
    (hχone : ∀ (k : ℕ) (x : Fin n → DataSpace d),
      ‖x‖ ≤ (k : ℝ) + 1 → χ k x = 1)
    (hχgrad : ∀ (k : ℕ) (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => χ k (Function.update x i y)) (x i) a|
        ≤ C / ((k : ℝ) + 1)),
    Tendsto
      (fun k : ℕ =>
        ∫⁻ x, ENNReal.ofReal
          (lam * (F x - χ k x * F x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => F (Function.update x i y))
                  (x i) a -
                pderiv
                  (fun y : DataSpace d =>
                    χ k (Function.update x i y) * F (Function.update x i y))
                  (x i) a) ^ 2) ∂ν)
      atTop (𝓝 (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.f23200478fe6b95a begin -/
  intro d n ν hνfin hνabs lam hlam0 hlam1 F hFlip M hM hFbound hEnergy C hC χ hχsmooth hχrange hχone hχgrad
  have hslice_all :
      ∀ᵐ x ∂ν, ∀ k : ℕ,
        DifferentiableAt ℝ F x ∧
          ∀ (i : Fin n) (a : Fin d),
            pderiv (fun y : DataSpace d =>
                χ k (Function.update x i y) * F (Function.update x i y)) (x i) a =
              χ k x * pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a +
                F x * pderiv (fun y : DataSpace d => χ k (Function.update x i y)) (x i) a := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    have hk := slice_product_rule_ae_45072211 d n ν hνfin hνabs F hFlip (χ k) (hχsmooth k)
    filter_upwards [hk] with x hx
    refine ⟨hx.1, ?_⟩
    intro i a
    simpa [pderiv] using hx.2 i a
  have ae_meas_pderiv_slice :
      ∀ (g : (Fin n → DataSpace d) → ℝ),
        (∀ᵐ x ∂ν, DifferentiableAt ℝ g x) →
        ∀ (i : Fin n) (a : Fin d),
          AEMeasurable (fun x : Fin n → DataSpace d =>
            pderiv (fun y : DataSpace d => g (Function.update x i y)) (x i) a) ν := by
    intro g hg i a
    let v : Fin n → DataSpace d := Pi.single i (Pi.single a (1 : ℝ))
    have hm : Measurable (fun x : Fin n → DataSpace d => fderiv ℝ g x v) := by
      have heval : Measurable (fun L : (Fin n → DataSpace d) →L[ℝ] ℝ => L v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).measurable
      exact heval.comp (measurable_fderiv ℝ g)
    have heq : (fun x : Fin n → DataSpace d =>
        pderiv (fun y : DataSpace d => g (Function.update x i y)) (x i) a)
        =ᵐ[ν] (fun x : Fin n → DataSpace d => fderiv ℝ g x v) := by
      filter_upwards [hg] with x hx
      let A : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
        ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))
      have hupd : HasFDerivAt (Function.update x i) A (x i) := by
        simpa [A] using hasFDerivAt_update (𝕜 := ℝ) x (x i)
      have hcomp : HasFDerivAt (g ∘ Function.update x i)
          ((fderiv ℝ g x).comp A) (x i) := by
        have hgAT : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
          simpa using hx.hasFDerivAt
        simpa [Function.comp_def, Function.update_eq_self] using
          hgAT.comp (x i) hupd
      have hfderiv : fderiv ℝ (fun y : DataSpace d => g (Function.update x i y)) (x i)
          = (fderiv ℝ g x).comp A := by
        simpa [Function.comp_def, Function.update_eq_self] using hcomp.fderiv
      have hAv : A (Pi.single a (1 : ℝ)) = v := by
        ext j
        by_cases hji : j = i <;> simp [A, v, ContinuousLinearMap.pi, Pi.single, hji]
      change fderiv ℝ (fun y : DataSpace d => g (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ)) = fderiv ℝ g x v
      rw [hfderiv]
      simp [hAv]
    exact hm.aemeasurable.congr heq.symm
  let DF : (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
    fun x i a => pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a
  let DG : ℕ → (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
    fun k x i a =>
      pderiv
        (fun y : DataSpace d => χ k (Function.update x i y) * F (Function.update x i y))
        (x i) a
  let S : (Fin n → DataSpace d) → ℝ :=
    fun x => ∑ i : Fin n, ∑ a : Fin d, (DF x i a) ^ 2
  let c0 : ℝ := lam * M ^ 2 + 2 * (1 - lam) * ((n : ℝ) * (d : ℝ)) * M ^ 2 * C ^ 2
  let B : (Fin n → DataSpace d) → ENNReal :=
    fun x => ENNReal.ofReal c0 + ENNReal.ofReal (2 * ((1 - lam) * S x))
  have hFdiff : ∀ᵐ x ∂ν, DifferentiableAt ℝ F x :=
    hslice_all.mono (fun x hx => (hx 0).1)
  have hGdiff : ∀ k : ℕ, ∀ᵐ x ∂ν,
      DifferentiableAt ℝ (fun z : Fin n → DataSpace d => χ k z * F z) x := by
    intro k
    filter_upwards [hFdiff] with x hx
    exact (((hχsmooth k).differentiable (by simp)) x).mul hx
  have hFmeas : Measurable F := hFlip.continuous.measurable
  have hχmeas : ∀ k : ℕ, Measurable (χ k) := by
    intro k
    exact (hχsmooth k).continuous.measurable
  have hDFmeas : ∀ (i : Fin n) (a : Fin d),
      AEMeasurable (fun x : Fin n → DataSpace d => DF x i a) ν := by
    intro i a
    simpa [DF] using ae_meas_pderiv_slice F hFdiff i a
  have hDGmeas : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      AEMeasurable (fun x : Fin n → DataSpace d => DG k x i a) ν := by
    intro k i a
    simpa [DG] using
      ae_meas_pderiv_slice (fun z : Fin n → DataSpace d => χ k z * F z) (hGdiff k) i a
  have hAmeas : ∀ k : ℕ,
      AEMeasurable
        (fun x : Fin n → DataSpace d =>
          ENNReal.ofReal
            (lam * (F x - χ k x * F x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (DF x i a - DG k x i a) ^ 2)) ν := by
    intro k
    have hsum : AEMeasurable
        (fun x : Fin n → DataSpace d =>
          ∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2) ν := by
      have hsum_pi : AEMeasurable
          (∑ i : Fin n, fun x : Fin n → DataSpace d =>
            ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2) ν := by
        refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin n))) (M := ℝ)
          (f := fun i x => ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2) ?_
        intro i _
        have hi : AEMeasurable
            (∑ a : Fin d, fun x : Fin n → DataSpace d =>
              (DF x i a - DG k x i a) ^ 2) ν := by
          refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d))) (M := ℝ)
            (f := fun a x => (DF x i a - DG k x i a) ^ 2) ?_
          intro a _
          exact (continuous_pow 2).measurable.comp_aemeasurable
            ((hDFmeas i a).sub (hDGmeas k i a))
        convert hi using 1
        ext x
        simp [Finset.sum_apply]
      convert hsum_pi using 1
      ext x
      simp [Finset.sum_apply]
    have hval : AEMeasurable
        (fun x : Fin n → DataSpace d => lam * (F x - χ k x * F x) ^ 2) ν := by
      have hbase : AEMeasurable (fun x : Fin n → DataSpace d => F x - χ k x * F x) ν :=
        hFmeas.aemeasurable.sub ((hχmeas k).aemeasurable.mul hFmeas.aemeasurable)
      have hsq : AEMeasurable
          (fun x : Fin n → DataSpace d => (F x - χ k x * F x) ^ 2) ν :=
        (continuous_pow 2).measurable.comp_aemeasurable hbase
      exact hsq.const_mul lam
    have hreal : AEMeasurable
        (fun x : Fin n → DataSpace d =>
          lam * (F x - χ k x * F x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (DF x i a - DG k x i a) ^ 2) ν :=
      hval.add (hsum.const_mul (1 - lam))
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable hreal
  have hS_nonneg : ∀ x : Fin n → DataSpace d, 0 ≤ S x := by
    intro x
    dsimp [S]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun a _ => sq_nonneg (DF x i a)))
  have hc0_nonneg : 0 ≤ c0 := by
    have h1ml : 0 ≤ 1 - lam := by linarith
    have hnd : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    have hCsq : 0 ≤ C ^ 2 := sq_nonneg C
    have hterm2 : 0 ≤ 2 * (1 - lam) * ((n : ℝ) * (d : ℝ)) * M ^ 2 * C ^ 2 := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1ml) hnd) hMsq) hCsq
    have hterm1 : 0 ≤ lam * M ^ 2 := mul_nonneg hlam0 hMsq
    dsimp [c0]
    linarith
  have hBfinite : ∫⁻ x, B x ∂ν ≠ ⊤ := by
    have h1ml : 0 ≤ 1 - lam := by linarith
    have hG_le : ∀ x : Fin n → DataSpace d,
        ENNReal.ofReal (2 * ((1 - lam) * S x)) ≤
          2 * ENNReal.ofReal (lam * (F x) ^ 2 + (1 - lam) * S x) := by
      intro x
      have hRnonneg : 0 ≤ (1 - lam) * S x := mul_nonneg h1ml (hS_nonneg x)
      have hmul2 : ENNReal.ofReal (2 * ((1 - lam) * S x)) =
          ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal ((1 - lam) * S x) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
      have hF2 : 0 ≤ lam * (F x) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
      have hleR : (1 - lam) * S x ≤ lam * (F x) ^ 2 + (1 - lam) * S x := by
        linarith
      have hop : ENNReal.ofReal ((1 - lam) * S x) ≤
          ENNReal.ofReal (lam * (F x) ^ 2 + (1 - lam) * S x) :=
        ENNReal.ofReal_le_ofReal hleR
      calc
        ENNReal.ofReal (2 * ((1 - lam) * S x))
            = (2 : ENNReal) * ENNReal.ofReal ((1 - lam) * S x) := by
              rw [hmul2, h2eq]
        _ ≤ 2 * ENNReal.ofReal (lam * (F x) ^ 2 + (1 - lam) * S x) :=
              mul_le_mul_left' hop 2
    have hE_lt : ∫⁻ x, ENNReal.ofReal
        (lam * (F x) ^ 2 + (1 - lam) * S x) ∂ν < ⊤ := by
      simpa [S, DF] using hEnergy
    have hG_lt : ∫⁻ x, ENNReal.ofReal (2 * ((1 - lam) * S x)) ∂ν < ⊤ := by
      calc
        ∫⁻ x, ENNReal.ofReal (2 * ((1 - lam) * S x)) ∂ν
            ≤ ∫⁻ x, 2 * ENNReal.ofReal
                (lam * (F x) ^ 2 + (1 - lam) * S x) ∂ν :=
              lintegral_mono hG_le
        _ = 2 * ∫⁻ x, ENNReal.ofReal
                (lam * (F x) ^ 2 + (1 - lam) * S x) ∂ν :=
              lintegral_const_mul' 2 _ (by norm_num)
        _ < ⊤ := ENNReal.mul_lt_top (by norm_num) hE_lt
    have hCint : ∫⁻ _ : Fin n → DataSpace d, ENNReal.ofReal c0 ∂ν < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hνfin.measure_univ_lt_top
    have hBeq : ∫⁻ x, B x ∂ν =
        ∫⁻ _ : Fin n → DataSpace d, ENNReal.ofReal c0 ∂ν +
          ∫⁻ x, ENNReal.ofReal (2 * ((1 - lam) * S x)) ∂ν := by
      simpa [B] using
        (lintegral_add_left (μ := ν)
          (f := fun _ : Fin n → DataSpace d => ENNReal.ofReal c0) measurable_const
          (g := fun x : Fin n → DataSpace d =>
            ENNReal.ofReal (2 * ((1 - lam) * S x))))
    rw [hBeq]
    exact ne_of_lt (ENNReal.add_lt_top.mpr ⟨hCint, hG_lt⟩)
  have hdom : ∀ k : ℕ,
      (fun x : Fin n → DataSpace d =>
        ENNReal.ofReal
          (lam * (F x - χ k x * F x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (DF x i a - DG k x i a) ^ 2)) ≤ᵐ[ν] B := by
    intro k
    filter_upwards [hslice_all] with x hxk
    have hchi0 : 0 ≤ χ k x := (hχrange k x).1
    have hchi1 : χ k x ≤ 1 := (hχrange k x).2
    have h1chi0 : 0 ≤ 1 - χ k x := by linarith
    have h1chi1 : 1 - χ k x ≤ 1 := by linarith
    have h1ml : 0 ≤ 1 - lam := by linarith
    have hFx2 : (F x) ^ 2 ≤ M ^ 2 := by
      have hb := abs_le.mp (hFbound x)
      have h1 : 0 ≤ M + F x := by linarith [hb.1]
      have h2 : 0 ≤ M - F x := by linarith [hb.2]
      have hmul := mul_nonneg h1 h2
      nlinarith
    have hval_sq : (F x - χ k x * F x) ^ 2 ≤ M ^ 2 := by
      rw [show F x - χ k x * F x = (1 - χ k x) * F x by ring, mul_pow]
      have hfac : (1 - χ k x) ^ 2 ≤ 1 := by nlinarith
      have hmul := mul_le_mul hfac hFx2 (sq_nonneg (F x)) (by norm_num)
      simpa using hmul
    have hdiff_sq : ∀ (i : Fin n) (a : Fin d),
        (DF x i a - DG k x i a) ^ 2 ≤ 2 * (DF x i a) ^ 2 + 2 * (M ^ 2 * C ^ 2) := by
      intro i a
      let dchi : ℝ :=
        pderiv (fun y : DataSpace d => χ k (Function.update x i y)) (x i) a
      let A : ℝ := (1 - χ k x) * DF x i a
      let Bv : ℝ := F x * dchi
      have hDG_repr : DG k x i a = χ k x * DF x i a + F x * dchi := by
        simpa [DG, DF, dchi] using (hxk k).2 i a
      have hdiff_rew : DF x i a - DG k x i a = A - Bv := by
        dsimp [A, Bv, dchi]
        rw [hDG_repr]
        ring
      have hsq : (A - Bv) ^ 2 ≤ 2 * A ^ 2 + 2 * Bv ^ 2 := by
        nlinarith [sq_nonneg (A + Bv)]
      have hA_le : A ^ 2 ≤ (DF x i a) ^ 2 := by
        have hfac : (1 - χ k x) ^ 2 ≤ 1 := by nlinarith
        have hmul := mul_le_mul hfac (le_refl ((DF x i a) ^ 2))
          (sq_nonneg (DF x i a)) (by norm_num)
        dsimp [A]
        rw [mul_pow]
        simpa using hmul
      have hdchi_sq : dchi ^ 2 ≤ C ^ 2 := by
        have hgrad := hχgrad k x i a
        have hRpos : 0 < (k : ℝ) + 1 := by positivity
        have hRge : 1 ≤ (k : ℝ) + 1 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have hCR : C / ((k : ℝ) + 1) ≤ C := by
          rw [div_le_iff₀ hRpos]
          nlinarith [hC, hRge]
        have hdchi_le : |dchi| ≤ C := le_trans hgrad hCR
        have hb := abs_le.mp hdchi_le
        have h1 : 0 ≤ C + dchi := by linarith [hb.1]
        have h2 : 0 ≤ C - dchi := by linarith [hb.2]
        have hmul := mul_nonneg h1 h2
        nlinarith
      have hB_le : Bv ^ 2 ≤ M ^ 2 * C ^ 2 := by
        have hmul := mul_le_mul hFx2 hdchi_sq (sq_nonneg dchi) (sq_nonneg M)
        dsimp [Bv]
        rw [mul_pow]
        exact hmul
      rw [hdiff_rew]
      nlinarith
    have hsum_bound :
        (∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2) ≤
          2 * S x + 2 * ((n : ℝ) * (d : ℝ)) * M ^ 2 * C ^ 2 := by
      calc
        (∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2)
            ≤ ∑ i : Fin n, ∑ a : Fin d,
                (2 * (DF x i a) ^ 2 + 2 * (M ^ 2 * C ^ 2)) := by
              refine Finset.sum_le_sum ?_
              intro i _
              refine Finset.sum_le_sum ?_
              intro a _
              exact hdiff_sq i a
        _ = 2 * S x + 2 * ((n : ℝ) * (d : ℝ)) * M ^ 2 * C ^ 2 := by
              dsimp [S]
              simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hreal_le :
        lam * (F x - χ k x * F x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (DF x i a - DG k x i a) ^ 2 ≤
          c0 + 2 * ((1 - lam) * S x) := by
      have h1 := mul_le_mul_of_nonneg_left hval_sq hlam0
      have h2 := mul_le_mul_of_nonneg_left hsum_bound h1ml
      dsimp [c0]
      nlinarith
    have hsum_nonneg : 0 ≤ 2 * ((1 - lam) * S x) :=
      mul_nonneg (by norm_num) (mul_nonneg h1ml (hS_nonneg x))
    have hEnn := ENNReal.ofReal_le_ofReal hreal_le
    have hadd := ENNReal.ofReal_add hc0_nonneg hsum_nonneg
    simpa [B] using hEnn.trans (le_of_eq hadd)
  have hconv_ae :
      ∀ᵐ x ∂ν, Tendsto
        (fun k : ℕ =>
          ENNReal.ofReal
            (lam * (F x - χ k x * F x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (DF x i a - DG k x i a) ^ 2))
        atTop (𝓝 0) := by
    filter_upwards [hslice_all] with x hxk
    let e : ℕ → ℝ := fun k =>
      lam * (F x - χ k x * F x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
          (DF x i a - DG k x i a) ^ 2
    have h1ml : 0 ≤ 1 - lam := by linarith
    have he_nonneg : ∀ k : ℕ, 0 ≤ e k := by
      intro k
      have hsum_nonneg :
          0 ≤ ∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2 := by
        refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => ?_))
        exact sq_nonneg _
      have h1 := mul_nonneg hlam0 (sq_nonneg (F x - χ k x * F x))
      have h2 := mul_nonneg h1ml hsum_nonneg
      dsimp [e]
      exact add_nonneg h1 h2
    have hFx2 : (F x) ^ 2 ≤ M ^ 2 := by
      have hb := abs_le.mp (hFbound x)
      have h1 : 0 ≤ M + F x := by linarith [hb.1]
      have h2 : 0 ≤ M - F x := by linarith [hb.2]
      have hmul := mul_nonneg h1 h2
      nlinarith
    obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    have hχ_event : ∀ᶠ k : ℕ in atTop, χ k x = 1 := by
      rw [Filter.eventually_atTop]
      refine ⟨K, ?_⟩
      intro k hk
      apply hχone k x
      have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    let u : ℕ → ℝ := fun k => C / ((k : ℝ) + 1)
    let c' : ℝ := (1 - lam) * ((n : ℝ) * (d : ℝ)) * M ^ 2
    let major : ℕ → ℝ := fun k => c' * (u k * u k)
    have he_upper : ∀ᶠ k : ℕ in atTop, e k ≤ major k := by
      filter_upwards [hχ_event] with k hχk_one
      have hvalue0 : lam * (F x - χ k x * F x) ^ 2 = 0 := by
        rw [hχk_one]
        ring
      have hdiff_sq : ∀ (i : Fin n) (a : Fin d),
          (DF x i a - DG k x i a) ^ 2 ≤ M ^ 2 * (u k) ^ 2 := by
        intro i a
        let dchi : ℝ :=
          pderiv (fun y : DataSpace d => χ k (Function.update x i y)) (x i) a
        have hDG_repr : DG k x i a = χ k x * DF x i a + F x * dchi := by
          simpa [DG, DF, dchi] using (hxk k).2 i a
        have hdiff_rew : DF x i a - DG k x i a = -(F x * dchi) := by
          rw [hDG_repr, hχk_one]
          ring
        have hdchi_sq : dchi ^ 2 ≤ (u k) ^ 2 := by
          have hgrad : |dchi| ≤ u k := by
            simpa [dchi, u] using hχgrad k x i a
          have hu_nonneg : 0 ≤ u k := by
            dsimp [u]
            exact div_nonneg hC (by positivity)
          have hb := abs_le.mp hgrad
          have h1 : 0 ≤ u k + dchi := by linarith [hb.1]
          have h2 : 0 ≤ u k - dchi := by linarith [hb.2]
          have hmul := mul_nonneg h1 h2
          nlinarith
        have hmul := mul_le_mul hFx2 hdchi_sq (sq_nonneg dchi) (sq_nonneg M)
        rw [hdiff_rew, neg_sq, mul_pow]
        exact hmul
      have hsum_le :
          (∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2) ≤
            ((n : ℝ) * (d : ℝ)) * (M ^ 2 * (u k) ^ 2) := by
        calc
          (∑ i : Fin n, ∑ a : Fin d, (DF x i a - DG k x i a) ^ 2)
              ≤ ∑ i : Fin n, ∑ a : Fin d, (M ^ 2 * (u k) ^ 2) := by
                refine Finset.sum_le_sum ?_
                intro i _
                refine Finset.sum_le_sum ?_
                intro a _
                exact hdiff_sq i a
          _ = ((n : ℝ) * (d : ℝ)) * (M ^ 2 * (u k) ^ 2) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                ring
      have hsum_term := mul_le_mul_of_nonneg_left hsum_le h1ml
      have hmajor_eq :
          (1 - lam) * (((n : ℝ) * (d : ℝ)) * (M ^ 2 * (u k) ^ 2)) = major k := by
        dsimp [major, c']
        ring
      dsimp [e]
      rw [hvalue0, zero_add]
      exact hsum_term.trans_eq hmajor_eq
    have hu0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto u atTop (𝓝 0) := by
      have h := hu0.const_mul C
      have hfun : (fun k : ℕ => C * (1 / ((k : ℝ) + 1))) = u := by
        funext k
        dsimp [u]
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      rw [hfun] at h
      simpa using h
    have hmajor_tend : Tendsto major atTop (𝓝 0) := by
      have hprod : Tendsto (fun k : ℕ => u k * u k) atTop (𝓝 0) := by
        simpa using hu.mul hu
      have h := hprod.const_mul c'
      simpa [major] using h
    have hreal_tend : Tendsto e atTop (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall he_nonneg) he_upper hmajor_tend
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_tend
    simpa [e, ENNReal.ofReal_zero] using hcomp
  have hmain := MeasureTheory.tendsto_lintegral_of_dominated_convergence'
    (μ := ν)
    (F := fun (k : ℕ) (x : Fin n → DataSpace d) =>
      ENNReal.ofReal
        (lam * (F x - χ k x * F x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (DF x i a - DG k x i a) ^ 2))
    (f := fun _ : Fin n → DataSpace d => (0 : ENNReal))
    B hAmeas hdom hBfinite hconv_ae
  simpa [DF, DG] using hmain
  /- @proof-region region.target-node.session.f23200478fe6b95a end -/

end Statlib.Imported

