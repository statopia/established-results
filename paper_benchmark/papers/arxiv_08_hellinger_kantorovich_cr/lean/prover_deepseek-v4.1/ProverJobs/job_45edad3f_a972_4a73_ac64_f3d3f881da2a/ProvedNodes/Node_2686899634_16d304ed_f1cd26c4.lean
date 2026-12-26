import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2780269026_1efc3269_2aa9022e
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_795996108_45072211_6eac1bc7
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_804997438_f85bc48e_a50a5601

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
theorem bounded_radial_compact_localization_16d304ed : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : Measure (Fin n → DataSpace d))
    (hνfin : IsFiniteMeasure ν)
    (hνac : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (F : (Fin n → DataSpace d) → ℝ)
    (hFlip : LocallyLipschitz F)
    (hFbdd : ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : Fin n → DataSpace d, |F x| ≤ M)
    (hEnergy : ∫⁻ x : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (F x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d => F (Function.update x i y))
                (x i) a) ^ 2) ∂ν < ⊤)
    (ε : ℝ) (hε : 0 < ε),
    ∃ K : (Fin n → DataSpace d) → ℝ,
      LocallyLipschitz K ∧ HasCompactSupport K ∧
      ∫⁻ x : Fin n → DataSpace d,
          ENNReal.ofReal
            (lam * (F x - K x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (pderiv (fun y : DataSpace d => F (Function.update x i y))
                    (x i) a -
                  pderiv (fun y : DataSpace d => K (Function.update x i y))
                    (x i) a) ^ 2) ∂ν
        < ENNReal.ofReal ε := by
  /- @proof-region region.target-node.session.a2690868b9580176 begin -/
  intro d n hn lam hlam0 hlam1 ν hνfin hνac F hFlip hFbdd hEnergy ε hε
  classical
  obtain ⟨M, hM0, hM⟩ := hFbdd
  obtain ⟨C, hC0, hcut⟩ := radial_cutoff_derivative_bound_1efc3269 d n
  have hex : ∀ k : ℕ, ∃ χ : (Fin n → DataSpace d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ (k : ℝ) + 1 → χ x = 1) ∧
      (∀ x, 2 * ((k : ℝ) + 1) < ‖x‖ → χ x = 0) ∧
      HasCompactSupport χ ∧
      (∀ (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |fderiv ℝ (fun y : DataSpace d => χ (Function.update x i y)) (x i)
          (Pi.single a (1 : ℝ))| ≤ C / ((k : ℝ) + 1)) := by
    intro k
    simpa using hcut ((k : ℝ) + 1) (by positivity)
  choose χ hχ using hex
  have hχsmooth : ∀ k : ℕ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ k) := fun k => (hχ k).1
  have hχrange : ∀ (k : ℕ) (x : Fin n → DataSpace d),
      0 ≤ χ k x ∧ χ k x ≤ 1 := fun k => (hχ k).2.1
  have hχone : ∀ (k : ℕ) (x : Fin n → DataSpace d),
      ‖x‖ ≤ (k : ℝ) + 1 → χ k x = 1 := fun k => (hχ k).2.2.1
  have hχgrad : ∀ (k : ℕ) (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => χ k (Function.update x i y)) (x i) a|
        ≤ C / ((k : ℝ) + 1) := by
    intro k x i a
    simpa [pderiv] using (hχ k).2.2.2.2.2 x i a
  have hconv := cutoff_weighted_error_tendsto_zero_f85bc48e
    d n ν hνfin hνac lam hlam0 hlam1 F hFlip M hM0 hM hEnergy C hC0 χ
    hχsmooth hχrange hχone hχgrad
  have hlt_event : ∀ᶠ k in atTop,
      (∫⁻ x, ENNReal.ofReal
        (lam * (F x - χ k x * F x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d => F (Function.update x i y))
                (x i) a -
              pderiv
                (fun y : DataSpace d =>
                  χ k (Function.update x i y) * F (Function.update x i y))
                (x i) a) ^ 2) ∂ν) < ENNReal.ofReal ε :=
    hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  rw [Filter.eventually_atTop] at hlt_event
  obtain ⟨k, hk⟩ := hlt_event
  let K : (Fin n → DataSpace d) → ℝ := fun x => χ k x * F x
  refine ⟨K, ?_, ?_, ?_⟩
  · change LocallyLipschitz (fun x : Fin n → DataSpace d => χ k x * F x)
    have hχLL : LocallyLipschitz (χ k) :=
      ((hχsmooth k).of_le (by simp)).locallyLipschitz
    rw [LocallyLipschitz] at hχLL hFlip ⊢
    intro x
    rcases hχLL x with ⟨Kχ, Uχ, hUχ, hLipχ⟩
    rcases hFlip x with ⟨KF, UF, hUF, hLipF⟩
    let Mr : NNReal := ⟨M, hM0⟩
    let Kp : NNReal := KF + Mr * Kχ
    refine ⟨Kp, Uχ ∩ UF, Filter.inter_mem hUχ hUF, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hFyz : |F y - F z| ≤ (KF : ℝ) * dist y z := by
      simpa [Real.dist_eq] using hLipF.dist_le_mul y hy.2 z hz.2
    have hχyz : |χ k y - χ k z| ≤ (Kχ : ℝ) * dist y z := by
      simpa [Real.dist_eq] using hLipχ.dist_le_mul y hy.1 z hz.1
    have hχabs : |χ k y| ≤ 1 := by
      rcases hχrange k y with ⟨h0, h1⟩
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hdiff : |χ k y * F y - χ k z * F z| ≤
        |χ k y| * |F y - F z| + |χ k y - χ k z| * |F z| := by
      calc
        |χ k y * F y - χ k z * F z|
            = |χ k y * (F y - F z) + (χ k y - χ k z) * F z| := by ring_nf
        _ ≤ |χ k y * (F y - F z)| + |(χ k y - χ k z) * F z| := abs_add_le _ _
        _ = |χ k y| * |F y - F z| + |χ k y - χ k z| * |F z| := by
          rw [abs_mul, abs_mul]
    calc
      dist (χ k y * F y) (χ k z * F z)
          = |χ k y * F y - χ k z * F z| := by simp [Real.dist_eq]
      _ ≤ (KF : ℝ) * dist y z + ((Kχ : ℝ) * dist y z) * M := by
        refine hdiff.trans ?_
        have hd0 : 0 ≤ dist y z := dist_nonneg
        have hKF0 : 0 ≤ (KF : ℝ) := KF.2
        have hKχ0 : 0 ≤ (Kχ : ℝ) := Kχ.2
        have h1 : |χ k y| * |F y - F z| ≤ (KF : ℝ) * dist y z := by
          calc
            |χ k y| * |F y - F z| ≤ 1 * |F y - F z| :=
              mul_le_mul_of_nonneg_right hχabs (abs_nonneg _)
            _ = |F y - F z| := one_mul _
            _ ≤ (KF : ℝ) * dist y z := hFyz
        have h2 : |χ k y - χ k z| * |F z| ≤ ((Kχ : ℝ) * dist y z) * M := by
          exact mul_le_mul hχyz (hM z) (abs_nonneg _) (mul_nonneg hKχ0 hd0)
        exact add_le_add h1 h2
      _ = (Kp : ℝ) * dist y z := by
        simp [Kp, Mr]
        ring
  · simpa [K] using (hχ k).2.2.2.2.1.mul_right (f' := F)
  · simpa [K] using hk k le_rfl
  /- @proof-region region.target-node.session.a2690868b9580176 end -/

end Statlib.Imported

