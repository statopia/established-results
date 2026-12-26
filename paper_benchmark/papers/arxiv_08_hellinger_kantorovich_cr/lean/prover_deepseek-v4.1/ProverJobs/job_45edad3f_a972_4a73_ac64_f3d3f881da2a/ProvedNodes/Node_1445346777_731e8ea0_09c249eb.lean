import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1455810556_29cf764d_59839359
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2750194925_cc821e35_ac39dc8e
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3133334958_d34f83a8_0cfe6ff5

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
theorem weighted_lipschitz_smooth_compact_approx_731e8ea0 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (nu : Measure (Fin n → DataSpace d)) (hnuFin : IsFiniteMeasure nu)
    (hac : nu ≪ (volume : Measure (Fin n → DataSpace d)))
    (G : (Fin n → DataSpace d) → ℝ) (hG : LocallyLipschitz G)
    (henergy : ∫⁻ x : Fin n → DataSpace d,
      ENNReal.ofReal
        (lam * (G x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ∂nu < ⊤),
    ∀ eps : ℝ, 0 < eps → ∃ phi : (Fin n → DataSpace d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
      ∫⁻ x : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (G x - phi x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
               fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ∂nu <
        ENNReal.ofReal eps := by
  /- @proof-region region.target-node.session.c20d6abe533f7a92 begin -/
  classical
  intro d n hn lam hlam0 hlam1 nu hnuFin hac G hG henergy eps heps
  let eta : ℝ := eps / 4
  have heta : 0 < eta := by
    dsimp [eta]
    positivity
  obtain ⟨K, hKlip, hKcs, hGK⟩ :=
    truncate_localize_lipschitz_approx_29cf764d hn lam hlam0 hlam1 nu hnuFin hac G hG
      henergy eta heta
  let DK : (Fin n → DataSpace d) → Fin n → DataSpace d := fun x i a =>
    fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
      (x i) (Pi.single a (1 : ℝ) : DataSpace d)
  have hDK : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ i : Fin n, ∀ a : Fin d,
        DK x i a =
          fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d) := by
    filter_upwards with x i a
    rfl
  obtain ⟨phi, hphidiff, hphics, hKphi⟩ :=
    mollify_compact_support_vector_approx_cc821e35 d n hn lam hlam0 hlam1 nu hnuFin hac
      K hKlip hKcs DK hDK eta heta
  let wGK : (Fin n → DataSpace d) → ℝ := fun x =>
    lam * (G x - K x) ^ 2 +
      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
        (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
          fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2
  let wKφ : (Fin n → DataSpace d) → ℝ := fun x =>
    lam * (K x - phi x) ^ 2 +
      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
        (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
          fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2
  let wGφ : (Fin n → DataSpace d) → ℝ := fun x =>
    lam * (G x - phi x) ^ 2 +
      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
        (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
          fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2
  have hsum_nonneg : ∀ (f : (Fin n → DataSpace d) → Fin n → DataSpace d) x,
      0 ≤ ∑ i : Fin n, ∑ a : Fin d, (f x i a) ^ 2 := by
    intro f x
    refine Finset.sum_nonneg ?_
    intro i hi
    refine Finset.sum_nonneg ?_
    intro a ha
    exact sq_nonneg _
  have hwGK_nonneg : ∀ x, 0 ≤ wGK x := by
    intro x
    dsimp [wGK]
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hlam1)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _))
  have hwKφ_nonneg : ∀ x, 0 ≤ wKφ x := by
    intro x
    dsimp [wKφ]
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hlam1)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _))
  have hwGφ_nonneg : ∀ x, 0 ≤ wGφ x := by
    intro x
    dsimp [wGφ]
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hlam1)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _))
  have hwGφ_le : ∀ x, wGφ x ≤ (wGK x + wGK x) + (wKφ x + wKφ x) := by
    intro x
    have hsum_le :
        (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ≤
        2 * (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) +
        2 * (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) := by
      calc
        (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ≤
            ∑ i : Fin n, ∑ a : Fin d,
              (2 * (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                    (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
                  fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                    (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2 +
               2 * (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                    (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
                  fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                    (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          refine Finset.sum_le_sum ?_
          intro a ha
          nlinarith [sq_nonneg (
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) -
            (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)))]
        _ = 2 * (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) +
        2 * (∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hval :
        (G x - phi x) ^ 2 ≤ 2 * (G x - K x) ^ 2 + 2 * (K x - phi x) ^ 2 := by
      nlinarith [sq_nonneg ((G x - K x) - (K x - phi x))]
    calc
      wGφ x = lam * (G x - phi x) ^ 2 + (1 - lam) *
          (∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) := rfl
      _ ≤ lam * (2 * (G x - K x) ^ 2 + 2 * (K x - phi x) ^ 2) +
          (1 - lam) * (2 * (∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) +
            2 * (∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hval hlam0)
          (mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hlam1))
      _ = (wGK x + wGK x) + (wKφ x + wKφ x) := by
        dsimp [wGK, wKφ]
        ring
  have hphi_C1 : ContDiff ℝ (1 : WithTop ℕ∞) phi := hphidiff.of_le (by simp)
  have hphi_lip : LocallyLipschitz phi := hphi_C1.locallyLipschitz
  have hAK :=
    aemeasurable_slice_fderiv_locally_lipschitz_d34f83a8 (d := d) (n := n) hn K hKlip
  have hAφ :=
    aemeasurable_slice_fderiv_locally_lipschitz_d34f83a8 (d := d) (n := n) hn phi hphi_lip
  have hKder : ∀ (i : Fin n) (a : Fin d),
      AEMeasurable
        (fun x : Fin n → DataSpace d =>
          fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d)) nu := hAK.2.2 nu hac
  have hφder : ∀ (i : Fin n) (a : Fin d),
      AEMeasurable
        (fun x : Fin n → DataSpace d =>
          fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d)) nu := hAφ.2.2 nu hac
  have hKcont : Continuous K := hKlip.continuous
  have hφcont : Continuous phi := hphidiff.continuous
  have hval : AEMeasurable (fun x : Fin n → DataSpace d => K x - phi x) nu :=
    (hKcont.measurable.aemeasurable).sub hφcont.measurable.aemeasurable
  have hder_sum : AEMeasurable
      (fun x : Fin n → DataSpace d =>
        ∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
            fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) nu := by
    convert
      Finset.aemeasurable_sum (M := ℝ) (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x =>
          ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ?_ using 1
    · ext x
      simp only [Finset.sum_apply]
    · intro i hi
      convert
        Finset.aemeasurable_sum (M := ℝ) (s := (Finset.univ : Finset (Fin d)))
          (f := fun a x =>
            (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ?_ using 1
      · ext x
        simp only [Finset.sum_apply]
      · intro a ha
        have hdiff : AEMeasurable
            (fun x : Fin n → DataSpace d =>
              fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
                fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d)) nu :=
          (hKder i a).sub (hφder i a)
        simpa only [pow_two] using hdiff.mul hdiff
  have hwKφ_meas : AEMeasurable wKφ nu := by
    dsimp [wKφ]
    have hsq : AEMeasurable (fun x : Fin n → DataSpace d => (K x - phi x) ^ 2) nu := by
      simpa only [pow_two] using hval.mul hval
    have hterm1 : AEMeasurable
        (fun x : Fin n → DataSpace d => lam * (K x - phi x) ^ 2) nu :=
      aemeasurable_const.mul hsq
    have hterm2 : AEMeasurable
        (fun x : Fin n → DataSpace d =>
          (1 - lam) *
            ∑ i : Fin n, ∑ a : Fin d,
              (fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
                fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                  (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) nu :=
      aemeasurable_const.mul hder_sum
    exact hterm1.add hterm2
  have hKφ_enn_meas :
      AEMeasurable (fun x : Fin n → DataSpace d => ENNReal.ofReal (wKφ x)) nu := by
    measurability
  have hGK' :
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu < ENNReal.ofReal eta := by
    simpa [wGK] using hGK
  have hKφ' :
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu < ENNReal.ofReal eta := by
    simpa [wKφ, DK] using hKphi
  have hmono :
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGφ x) ∂nu ≤
        ∫⁻ x : Fin n → DataSpace d,
          ENNReal.ofReal ((wGK x + wGK x) + (wKφ x + wKφ x)) ∂nu := by
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (hwGφ_le x)
  have hsplitFun :
      (fun x : Fin n → DataSpace d =>
        ENNReal.ofReal ((wGK x + wGK x) + (wKφ x + wKφ x))) =
      (fun x : Fin n → DataSpace d =>
        (2 : ENNReal) * ENNReal.ofReal (wGK x) +
          (2 : ENNReal) * ENNReal.ofReal (wKφ x)) := by
    funext x
    have hGK0 := hwGK_nonneg x
    have hKφ0 := hwKφ_nonneg x
    rw [ENNReal.ofReal_add (add_nonneg hGK0 hGK0) (add_nonneg hKφ0 hKφ0),
        ENNReal.ofReal_add hGK0 hGK0, ENNReal.ofReal_add hKφ0 hKφ0]
    rw [← two_mul (ENNReal.ofReal (wGK x)),
        ← two_mul (ENNReal.ofReal (wKφ x))]
  have hmeas2 :
      AEMeasurable
        (fun x : Fin n → DataSpace d =>
          (2 : ENNReal) * ENNReal.ofReal (wKφ x)) nu :=
    aemeasurable_const.mul hKφ_enn_meas
  have hInt_le :
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGφ x) ∂nu ≤
        (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu) +
        (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu) := by
    calc
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGφ x) ∂nu ≤
          ∫⁻ x : Fin n → DataSpace d,
            ENNReal.ofReal ((wGK x + wGK x) + (wKφ x + wKφ x)) ∂nu := hmono
      _ = ∫⁻ x : Fin n → DataSpace d,
            ((2 : ENNReal) * ENNReal.ofReal (wGK x) +
              (2 : ENNReal) * ENNReal.ofReal (wKφ x)) ∂nu := by
          rw [hsplitFun]
      _ = (∫⁻ x : Fin n → DataSpace d,
              (2 : ENNReal) * ENNReal.ofReal (wGK x) ∂nu) +
            (∫⁻ x : Fin n → DataSpace d,
              (2 : ENNReal) * ENNReal.ofReal (wKφ x) ∂nu) := by
          exact lintegral_add_right' _ hmeas2
      _ = (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu) +
            (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu) := by
          rw [lintegral_const_mul' (2 : ENNReal) _ (by norm_num),
              lintegral_const_mul' (2 : ENNReal) _ (by norm_num)]
  have h2A :
      (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu) <
        ENNReal.ofReal eta + ENNReal.ofReal eta := by
    rw [two_mul]
    exact ENNReal.add_lt_add hGK' hGK'
  have h2B :
      (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu) <
        ENNReal.ofReal eta + ENNReal.ofReal eta := by
    rw [two_mul]
    exact ENNReal.add_lt_add hKφ' hKφ'
  have hsumlt :
      ((2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu) +
        (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu)) <
      (ENNReal.ofReal eta + ENNReal.ofReal eta) +
        (ENNReal.ofReal eta + ENNReal.ofReal eta) :=
    ENNReal.add_lt_add h2A h2B
  have hRHS :
      (ENNReal.ofReal eta + ENNReal.ofReal eta) +
          (ENNReal.ofReal eta + ENNReal.ofReal eta) = ENNReal.ofReal eps := by
    have h2eta : 0 ≤ eta + eta := by linarith [heta]
    simp_rw [← ENNReal.ofReal_add heta.le heta.le]
    rw [← ENNReal.ofReal_add h2eta h2eta]
    congr 1
    dsimp [eta]
    ring
  have hfinal :
      ((2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wGK x) ∂nu) +
        (2 : ENNReal) * (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal (wKφ x) ∂nu)) <
      ENNReal.ofReal eps := by
    simpa only [hRHS] using hsumlt
  refine ⟨phi, hphidiff, hphics, ?_⟩
  simpa [wGφ] using lt_of_le_of_lt hInt_le hfinal
  /- @proof-region region.target-node.session.c20d6abe533f7a92 end -/

end Statlib.Imported

