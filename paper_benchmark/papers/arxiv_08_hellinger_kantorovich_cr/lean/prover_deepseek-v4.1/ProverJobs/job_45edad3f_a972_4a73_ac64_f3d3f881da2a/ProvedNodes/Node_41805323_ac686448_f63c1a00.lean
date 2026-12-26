import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1445346777_731e8ea0_09c249eb
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_4109372480_3fb8a006_236d233a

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
theorem product_tangent_approx_ac686448 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (hFmeas : AEMeasurable
      (fun t : ℝ => ∫⁻ x : DataSpace d,
        ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hFint : ∫⁻ t : ℝ,
      (∫⁻ x : DataSpace d,
        ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) < ⊤),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ eps : ℝ, 0 < eps →
        ∃ phi : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
          (∫⁻ x : Fin n → DataSpace d,
            ENNReal.ofReal
              (lam * ((∑ i : Fin n, psi t (x i)) - phi x) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                 (pderiv (psiTilde t) (x i) a -
                  pderiv (fun y : DataSpace d => phi (Function.update x i y))
                    (x i) a) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => mu t))) <
          ENNReal.ofReal eps := by
  /- @proof-region region.target-node.session.f43372f58e601afa begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hreg hFmeas hFint
  have hfin : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ x, ENNReal.ofReal
        (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t)) < ⊤ :=
    ae_lt_top' hFmeas (ne_of_lt hFint)
  filter_upwards [hreg, hfin, ae_restrict_mem measurableSet_Icc] with t ht hifen htI
  intro eps heps
  have hmu_t : InP2ac (mu t) := hmu t htI
  rcases hmu_t with ⟨hprob, hac, hint⟩
  let ν : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => mu t)
  haveI : IsProbabilityMeasure (mu t) := hprob
  have hνFin : IsFiniteMeasure ν := inferInstance
  have hνac : ν ≪ (volume : Measure (Fin n → DataSpace d)) := by
    have hvol : (volume : Measure (Fin n → DataSpace d)) =
        Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d))) :=
      MeasureTheory.volume_pi
    rw [hvol]
    exact pi_measure_absolutely_continuous_volume_3fb8a006 d n hn
      (fun _ : Fin n => mu t) (fun _ => inferInstance) (fun _ => hac)
  let G : (Fin n → DataSpace d) → ℝ := fun x => ∑ i : Fin n, psiTilde t (x i)
  have hG : LocallyLipschitz G := by
    have hterm : ∀ i : Fin n, LocallyLipschitz (fun x : Fin n → DataSpace d => psiTilde t (x i)) := by
      intro i
      simpa [ContinuousLinearMap.proj_apply] using ht.1.comp
        (ContinuousLinearMap.lipschitz
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => DataSpace d) i)).locallyLipschitz
    change LocallyLipschitz (fun x : Fin n → DataSpace d => ∑ i : Fin n, psiTilde t (x i))
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
    · simpa using (LocallyLipschitz.const (0 : ℝ))
    · intro a s ha ih
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hdiff : ∀ᵐ y ∂(mu t), DifferentiableAt ℝ (psiTilde t) y := by
    have hvol : ∀ᵐ y ∂(volume : Measure (DataSpace d)),
        DifferentiableAt ℝ (psiTilde t) y := by
      rw [MeasureTheory.ae_iff]
      have hcover : {y : DataSpace d | ¬ DifferentiableAt ℝ (psiTilde t) y} =
          ⋃ k : ℕ, ({y : DataSpace d | ¬ DifferentiableAt ℝ (psiTilde t) y} ∩
            Metric.ball (0 : DataSpace d) ((k : ℝ) + 1)) := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · intro hy
          obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
          refine ⟨k, hy, ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          linarith
        · rintro ⟨k, hy, _⟩
          exact hy
      rw [hcover, MeasureTheory.measure_iUnion_null_iff]
      intro k
      let s : Set (DataSpace d) := Metric.closedBall (0 : DataSpace d) ((k : ℝ) + 1)
      have hsmeas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
      have hcomp : IsCompact s := ProperSpace.isCompact_closedBall (0 : DataSpace d) ((k : ℝ) + 1)
      have hlocLipOn : LocallyLipschitzOn s (psiTilde t) := ht.1.locallyLipschitzOn
      obtain ⟨C, hLipOn⟩ := hlocLipOn.exists_lipschitzOnWith_of_compact hcomp
      have haeWithin : ∀ᵐ y ∂((volume : Measure (DataSpace d)).restrict s),
          DifferentiableWithinAt ℝ (psiTilde t) s y :=
        hLipOn.ae_differentiableWithinAt hsmeas
      have hWithinZero : (volume : Measure (DataSpace d))
          ({y : DataSpace d | ¬ DifferentiableWithinAt ℝ (psiTilde t) s y} ∩ s) = 0 := by
        have hglobal := (MeasureTheory.ae_restrict_iff' hsmeas).mp haeWithin
        have hzero := MeasureTheory.ae_iff.mp hglobal
        have hset : {a : DataSpace d | ¬(a ∈ s → DifferentiableWithinAt ℝ (psiTilde t) s a)} =
            ({y : DataSpace d | ¬ DifferentiableWithinAt ℝ (psiTilde t) s y} ∩ s) := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          constructor
          · intro h
            refine ⟨fun hd => h (fun _ => hd), ?_⟩
            by_contra hys
            exact h (fun hys' => False.elim (hys hys'))
          · rintro ⟨hnd, hys⟩ hysd
            exact hnd (hysd hys)
        rwa [hset] at hzero
      refine measure_mono_null ?_ hWithinZero
      intro y hy
      refine ⟨?_, ?_⟩
      · intro hyWithin
        have hyball : y ∈ Metric.ball (0 : DataSpace d) ((k : ℝ) + 1) := hy.2
        have hnhd : s ∈ nhds y :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyball)
            Metric.ball_subset_closedBall
        exact hy.1 (hyWithin.differentiableAt hnhd)
      · exact Metric.ball_subset_closedBall hy.2
    exact hac (by simpa [MeasureTheory.ae_iff] using hvol)
  have hcoord_diff : ∀ᵐ x : Fin n → DataSpace d ∂ν,
      ∀ i : Fin n, DifferentiableAt ℝ (psiTilde t) (x i) := by
    have hdiff_mu_zero : (mu t) {y : DataSpace d | ¬ DifferentiableAt ℝ (psiTilde t) y} = 0 :=
      MeasureTheory.ae_iff.mp hdiff
    obtain ⟨N, hNsub, hNmeas, hNzero⟩ :=
      MeasureTheory.exists_measurable_superset_of_null hdiff_mu_zero
    have hcoord : ∀ i : Fin n, ∀ᵐ x : Fin n → DataSpace d ∂ν,
        DifferentiableAt ℝ (psiTilde t) (x i) := by
      intro i
      have hmap : Measure.map (Function.eval i) ν = mu t := by
        change Measure.map (Function.eval i) (Measure.pi (fun _ : Fin n => mu t)) = mu t
        rw [Measure.pi_map_eval]
        simp
      have hpreN : ν (Function.eval i ⁻¹' N) = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply i) hNmeas, hmap, hNzero]
      have hpreBad : ν (Function.eval i ⁻¹'
          {y : DataSpace d | ¬ DifferentiableAt ℝ (psiTilde t) y}) = 0 :=
        measure_mono_null (fun x hx => hNsub hx) hpreN
      exact MeasureTheory.ae_iff.mpr hpreBad
    rw [MeasureTheory.ae_all_iff]
    exact hcoord
  have hslice_deriv_ae : ∀ᵐ x : Fin n → DataSpace d ∂ν,
      ∀ i : Fin n, ∀ a : Fin d,
        fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
          (x i) (Pi.single a (1 : ℝ) : DataSpace d) =
        pderiv (psiTilde t) (x i) a := by
    filter_upwards [hcoord_diff] with x hx
    intro i a
    let C : ℝ := ∑ j ∈ Finset.univ.erase i, psiTilde t (x j)
    have hfun : (fun y : DataSpace d => G (Function.update x i y)) =
        (fun y => psiTilde t y + C) := by
      funext y
      dsimp only [G, C]
      rw [← Finset.add_sum_erase (Finset.univ)
        (fun j : Fin n => psiTilde t (Function.update x i y j)) (Finset.mem_univ i)]
      have hi : psiTilde t (Function.update x i y i) = psiTilde t y := by simp
      have hrest : ∑ j ∈ Finset.univ.erase i, psiTilde t (Function.update x i y j) =
          ∑ j ∈ Finset.univ.erase i, psiTilde t (x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Function.update_of_ne hji]
      rw [hi, hrest]
    rw [hfun]
    have hder : HasFDerivAt (fun y : DataSpace d => psiTilde t y + C)
        (fderiv ℝ (psiTilde t) (x i)) (x i) :=
      (hx i).hasFDerivAt.add_const C
    rw [hder.fderiv]
    rfl
  have hf_meas : Measurable (psiTilde t) := ht.1.continuous.measurable
  have hfderiv_meas : Measurable (fderiv ℝ (psiTilde t)) :=
    measurable_fderiv ℝ (psiTilde t)
  have hpderiv_meas : ∀ a : Fin d, Measurable (fun y : DataSpace d => pderiv (psiTilde t) y a) := by
    intro a
    let v : DataSpace d := Pi.single a (1 : ℝ)
    have heval : Measurable (fun L : DataSpace d →L[ℝ] ℝ => L v) :=
      (ContinuousLinearMap.apply (𝕜 := ℝ) (E := DataSpace d) (Fₗ := ℝ) v).continuous.measurable
    simpa [pderiv, v] using heval.comp hfderiv_meas
  have hgrad_meas : Measurable (fun y : DataSpace d => gradSq (psiTilde t) y) := by
    change Measurable (fun y : DataSpace d => ∑ a : Fin d, (pderiv (psiTilde t) y a) ^ 2)
    exact Finset.measurable_sum Finset.univ
      (fun a _ => by
        simpa [pow_two] using (hpderiv_meas a).mul (hpderiv_meas a))
  have hGenergy : (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
        (lam * (G x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ∂ν) < ⊤ := by
    let H : DataSpace d → ENNReal := fun y => ENNReal.ofReal
      (lam * (psiTilde t y) ^ 2 + (1 - lam) * gradSq (psiTilde t) y)
    have hf_sq_meas : Measurable (fun y : DataSpace d => (psiTilde t y) ^ 2) := by
      simpa [pow_two] using hf_meas.mul hf_meas
    have hscalar_meas : Measurable (fun y : DataSpace d =>
        lam * (psiTilde t y) ^ 2 + (1 - lam) * gradSq (psiTilde t) y) :=
      (measurable_const.mul hf_sq_meas).add (measurable_const.mul hgrad_meas)
    have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp hscalar_meas
    have hH_eq :
        (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
          (lam * (G x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
              (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ∂ν) =
        ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
          (lam * (G x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) ∂ν := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [hslice_deriv_ae] with x hx
      have hsum : (∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
              (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) =
          ∑ i : Fin n, gradSq (psiTilde t) (x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [gradSq]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hx i a]
      simp only [hsum]
    have hmap (i : Fin n) : Measure.map (Function.eval i) ν = mu t := by
      change Measure.map (Function.eval i) (Measure.pi (fun _ : Fin n => mu t)) = mu t
      rw [Measure.pi_map_eval]
      simp
    have hcoord_int : ∀ i : Fin n,
        (∫⁻ x : Fin n → DataSpace d, H (x i) ∂ν) =
          ∫⁻ y : DataSpace d, H y ∂(mu t) := by
      intro i
      rw [← hmap i]
      exact (MeasureTheory.lintegral_map (μ := ν) (f := H) (g := Function.eval i)
        hH_meas (measurable_pi_apply i)).symm
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hn
    have hpoint : ∀ x : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (G x) ^ 2 + (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) ≤
        ∑ i : Fin n, (n : ENNReal) * H (x i) := by
      intro x
      have hcauchy : (G x) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (psiTilde t (x i)) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun i => psiTilde t (x i)) (fun _ => (1 : ℝ))
        simpa [G, pow_two, mul_assoc, mul_left_comm, mul_comm] using h
      have hgrad_nonneg : 0 ≤ ∑ i : Fin n, gradSq (psiTilde t) (x i) :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))
      have hgrad_le : (∑ i : Fin n, gradSq (psiTilde t) (x i)) ≤
          (n : ℝ) * ∑ i : Fin n, gradSq (psiTilde t) (x i) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hnR hgrad_nonneg
      have h1 : lam * (G x) ^ 2 ≤
          lam * ((n : ℝ) * ∑ i : Fin n, (psiTilde t (x i)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcauchy hlam0
      have hnonlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have h2 : (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i) ≤
          (1 - lam) * ((n : ℝ) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) :=
        mul_le_mul_of_nonneg_left hgrad_le hnonlam
      have hreal : lam * (G x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i) ≤
          (n : ℝ) * ∑ i : Fin n,
            (lam * (psiTilde t (x i)) ^ 2 + (1 - lam) * gradSq (psiTilde t) (x i)) := by
        calc
          lam * (G x) ^ 2 + (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i)
              ≤ lam * ((n : ℝ) * ∑ i : Fin n, (psiTilde t (x i)) ^ 2) +
                  (1 - lam) * ((n : ℝ) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) :=
                add_le_add h1 h2
          _ = (n : ℝ) * (lam * ∑ i : Fin n, (psiTilde t (x i)) ^ 2 +
                  (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) := by ring
          _ = (n : ℝ) * ∑ i : Fin n,
                (lam * (psiTilde t (x i)) ^ 2 +
                  (1 - lam) * gradSq (psiTilde t) (x i)) := by
                congr 1
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hscalar_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ lam * (psiTilde t (x i)) ^ 2 + (1 - lam) * gradSq (psiTilde t) (x i) := by
        intro i _
        have hg : 0 ≤ gradSq (psiTilde t) (x i) :=
          Finset.sum_nonneg (fun a _ => sq_nonneg _)
        exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hnonlam hg)
      have hsum_nonneg : 0 ≤ ∑ i : Fin n,
          (lam * (psiTilde t (x i)) ^ 2 + (1 - lam) * gradSq (psiTilde t) (x i)) :=
        Finset.sum_nonneg hscalar_nonneg
      have hrhs :
          ENNReal.ofReal ((n : ℝ) * ∑ i : Fin n,
            (lam * (psiTilde t (x i)) ^ 2 + (1 - lam) * gradSq (psiTilde t) (x i))) =
          ∑ i : Fin n, (n : ENNReal) * H (x i) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        rw [ENNReal.ofReal_sum_of_nonneg hscalar_nonneg]
        simp [H, ENNReal.ofReal_natCast, Finset.mul_sum]
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq hrhs
    have hmono :
        (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
          (lam * (G x) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (x i)) ∂ν) ≤
        ∫⁻ x : Fin n → DataSpace d,
          ∑ i : Fin n, (n : ENNReal) * H (x i) ∂ν :=
      MeasureTheory.lintegral_mono hpoint
    have hterm_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Measurable (fun x : Fin n → DataSpace d => (n : ENNReal) * H (x i)) := by
      intro i _
      exact measurable_const.mul (hH_meas.comp (measurable_pi_apply i))
    have hsum_int :
        (∫⁻ x : Fin n → DataSpace d,
          ∑ i : Fin n, (n : ENNReal) * H (x i) ∂ν) =
        ∑ i : Fin n, (n : ENNReal) * ∫⁻ y : DataSpace d, H y ∂(mu t) := by
      rw [MeasureTheory.lintegral_finset_sum Finset.univ hterm_meas]
      apply Finset.sum_congr rfl
      intro i hi
      rw [MeasureTheory.lintegral_const_mul (n : ENNReal)]
      · rw [hcoord_int i]
      · exact hH_meas.comp (measurable_pi_apply i)
    have hC_lt : (n : ENNReal) * ∫⁻ y : DataSpace d, H y ∂(mu t) < ⊤ :=
      ENNReal.mul_lt_top (by simp) (by simpa [H] using hifen)
    have hsum_lt : (∑ i : Fin n,
        (n : ENNReal) * ∫⁻ y : DataSpace d, H y ∂(mu t)) < ⊤ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) hC_lt
    rw [hH_eq]
    exact lt_of_le_of_lt (hmono.trans_eq hsum_int) hsum_lt
  obtain ⟨phi, hphiCont, hphiCS, hphiErr⟩ :=
    weighted_lipschitz_smooth_compact_approx_731e8ea0 d n hn lam hlam0 hlam1
      ν hνFin hνac G hG hGenergy eps heps
  refine ⟨phi, hphiCont, hphiCS, ?_⟩
  have hvec_ae : (fun (x : Fin n → DataSpace d) (i : Fin n) => psi t (x i)) =ᵐ[ν]
      (fun (x : Fin n → DataSpace d) (i : Fin n) => psiTilde t (x i)) :=
    Measure.ae_eq_pi (μ := fun _ : Fin n => mu t)
      (f := fun _ : Fin n => psi t) (f' := fun _ : Fin n => psiTilde t) (fun _ => ht.2)
  have hval_ae : (fun x : Fin n → DataSpace d => ∑ i : Fin n, psi t (x i)) =ᵐ[ν] G := by
    filter_upwards [hvec_ae] with x hx
    dsimp only [G]
    exact congrArg (fun f : Fin n → ℝ => ∑ i : Fin n, f i) hx
  have hfinal_eq :
      (∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
        (lam * ((∑ i : Fin n, psi t (x i)) - phi x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (pderiv (psiTilde t) (x i) a -
              pderiv (fun y : DataSpace d => phi (Function.update x i y)) (x i) a) ^ 2)
        ∂ν) =
      ∫⁻ x : Fin n → DataSpace d, ENNReal.ofReal
        (lam * (G x - phi x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
              fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2) ∂ν := by
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [hval_ae, hslice_deriv_ae] with x hval hder
    rw [hval]
    have hsum : (∑ i : Fin n, ∑ a : Fin d,
        (pderiv (psiTilde t) (x i) a -
          pderiv (fun y : DataSpace d => phi (Function.update x i y)) (x i) a) ^ 2) =
        ∑ i : Fin n, ∑ a : Fin d,
        (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d) -
          fderiv ℝ (fun y : DataSpace d => phi (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro a ha
      rw [← hder i a]
      rfl
    rw [hsum]
  rw [hfinal_eq]
  exact hphiErr
  /- @proof-region region.target-node.session.f43372f58e601afa end -/

end Statlib.Imported

