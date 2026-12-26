import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2097646342_a09bee4e_3711ed32
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2165821371_94bc7499_2913d138
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_695994244_9fce30ac_1b13fff6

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
theorem product_weak_equation_smooth_compact_support_09022fe5 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hpsi : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (g : ℝ → ℝ)
    (hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_meas : AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_int : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (h_energy : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace d =>
        lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) (mu t) ∧
      (∫ x : DataSpace d,
        lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x ∂(mu t)) ≤ g t)
    (h_weak : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x : DataSpace d, f x ∂(mu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, f x ∂(mu s))
          ((1 - lam) * (∫ x : DataSpace d, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x : DataSpace d, f x * psi t x ∂(mu t))) t)
    (G : (Fin n → DataSpace d) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G),
    AbsolutelyContinuousOnInterval
      (fun t : ℝ => ∫ z : Fin n → DataSpace d, G z
        ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt (fun s : ℝ => ∫ z : Fin n → DataSpace d, G z
        ∂(Measure.pi (fun _ : Fin n => mu s)))
        ((1 - lam) * (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => G (Function.update z i y))
                (psiTilde t) (z i))
            ∂(Measure.pi (fun _ : Fin n => mu t))) +
         lam * (∫ z : Fin n → DataSpace d,
            G z * (∑ i : Fin n, psi t (z i))
            ∂(Measure.pi (fun _ : Fin n => mu t)))) t := by
  /- @proof-region region.target-node.session.85bca5d56df81c7c begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hpsi g hg_nonneg hg_meas hg_int h_energy h_weak G hG
  classical
  have hprob : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (mu t) :=
    fun t ht => (hmu t ht).1
  have hAC : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x : DataSpace d, f x ∂(mu t)) 0 1 :=
    fun f hf => (h_weak f hf).1
  have hScoreInt : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace d => f x * psi t x) (mu t) := by
    intro f hf
    filter_upwards [hpsi, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
    haveI : IsProbabilityMeasure (mu t) := hprob t ht_mem
    have hcont : Continuous (fun x : DataSpace d => f x * psiTilde t x) :=
      hf.1.continuous.mul ht.1.continuous
    have hcs : HasCompactSupport (fun x : DataSpace d => f x * psiTilde t x) := by
      have hsub : Function.support (fun x : DataSpace d => f x * psiTilde t x) ⊆
          tsupport f := by
        intro x hx
        exact subset_closure (mul_ne_zero_iff.mp hx).1
      have hcl : closure (Function.support (fun x : DataSpace d => f x * psiTilde t x)) ⊆
          tsupport f :=
        closure_minimal hsub hf.2.isClosed
      have hcomp : IsCompact (tsupport (fun x : DataSpace d => f x * psiTilde t x)) :=
        IsCompact.of_isClosed_subset hf.2 isClosed_closure (by simpa [tsupport] using hcl)
      simpa [HasCompactSupport] using hcomp
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    have hIntTilde : Integrable (fun x : DataSpace d => f x * psiTilde t x) (mu t) :=
      MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable C
        (Filter.Eventually.of_forall hC)
    have hEq : (fun x : DataSpace d => f x * psi t x) =ᵐ[mu t]
        (fun x : DataSpace d => f x * psiTilde t x) :=
      ht.2.mono fun x hx => by simp [hx]
    exact hIntTilde.congr hEq.symm
  have hGradInt : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace d => gradInner f (psiTilde t) x) (mu t) := by
    intro f hf
    filter_upwards [hpsi, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
    haveI : IsProbabilityMeasure (mu t) := hprob t ht_mem
    let K : Set (DataSpace d) := tsupport (fderiv ℝ f)
    have hK : IsCompact K := by
      simpa [K, HasCompactSupport] using (hf.2.fderiv ℝ)
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
    let S : ℝ := max R 0 + 1
    have hSpos : 0 < S := by
      dsimp [S]
      linarith [le_max_right R 0]
    let Kb : Set (DataSpace d) := Metric.closedBall (0 : DataSpace d) S
    have hKb : IsCompact Kb := ProperSpace.isCompact_closedBall 0 S
    have hlocOn : LocallyLipschitzOn Kb (psiTilde t) := ht.1.locallyLipschitzOn
    obtain ⟨L, hLip⟩ := hlocOn.exists_lipschitzOnWith_of_compact hKb
    have hDerivBound : ∀ x ∈ K, ‖fderiv ℝ (psiTilde t) x‖ ≤ (L : ℝ) := by
      intro x hxK
      have hx_norm : ‖x‖ ≤ R := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hR x hxK
      have hx_lt : ‖x‖ < S := by
        dsimp [S]
        have hle : R ≤ max R 0 := le_max_left R 0
        linarith
      have hx_ball : x ∈ Metric.ball (0 : DataSpace d) S := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx_lt
      have hxKb : x ∈ Kb := Metric.ball_subset_closedBall hx_ball
      have hev : ∀ᶠ y in nhds x,
          ‖psiTilde t y - psiTilde t x‖ ≤ (L : ℝ) * ‖y - x‖ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
        exact hLip.norm_sub_le (Metric.ball_subset_closedBall hy) hxKb
      exact norm_fderiv_le_of_lip' ℝ (NNReal.coe_nonneg L) hev
    have hfderiv_cont : Continuous (fderiv ℝ f) :=
      hf.1.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := hfderiv_cont.bounded_above_of_compact_support (hf.2.fderiv ℝ)
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ f 0)) (hC 0)
    let M : ℝ := (d : ℝ) * C * (L : ℝ)
    have hM0 : 0 ≤ M :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC0) (NNReal.coe_nonneg L)
    have hbound_all : ∀ x : DataSpace d, ‖gradInner f (psiTilde t) x‖ ≤ M := by
      intro x
      by_cases hxK : x ∈ K
      · have hp_f : ∀ a : Fin d, |pderiv f x a| ≤ C := by
          intro a
          rw [pderiv, ← Real.norm_eq_abs]
          calc
            ‖(fderiv ℝ f x) (Pi.single a (1 : ℝ))‖
                ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ f x‖ := by rw [Pi.norm_single, norm_one, mul_one]
            _ ≤ C := hC x
        have hp_psi : ∀ a : Fin d, |pderiv (psiTilde t) x a| ≤ (L : ℝ) := by
          intro a
          rw [pderiv, ← Real.norm_eq_abs]
          calc
            ‖(fderiv ℝ (psiTilde t) x) (Pi.single a (1 : ℝ))‖
                ≤ ‖fderiv ℝ (psiTilde t) x‖ *
                    ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (psiTilde t) x‖ := by rw [Pi.norm_single, norm_one, mul_one]
            _ ≤ (L : ℝ) := hDerivBound x hxK
        rw [gradInner, Real.norm_eq_abs]
        calc
          |∑ a : Fin d, pderiv f x a * pderiv (psiTilde t) x a|
              ≤ ∑ a : Fin d,
                  |pderiv f x a * pderiv (psiTilde t) x a| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin d, |pderiv f x a| * |pderiv (psiTilde t) x a| := by
                simp [abs_mul]
          _ ≤ ∑ _a : Fin d, C * (L : ℝ) := by
                apply Finset.sum_le_sum
                intro a ha
                exact mul_le_mul (hp_f a) (hp_psi a) (abs_nonneg _) hC0
          _ = (d : ℝ) * (C * (L : ℝ)) := by simp
          _ = M := by ring
      · have hzero : fderiv ℝ f x = 0 := by
          by_contra hne
          exact hxK (subset_closure hne)
        have hg0 : gradInner f (psiTilde t) x = 0 := by
          simp [gradInner, pderiv, hzero]
        rw [hg0, norm_zero]
        exact hM0
    have hmeas : Measurable (fun x : DataSpace d => gradInner f (psiTilde t) x) := by
      unfold gradInner pderiv
      measurability
    exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable M
      (Filter.Eventually.of_forall hbound_all)
  have hderiv : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace d => gradInner f (psiTilde t) x) (mu t) ∧
        Integrable (fun x : DataSpace d => f x * psi t x) (mu t) ∧
        HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, f x ∂(mu s))
          ((1 - lam) * (∫ x, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x, f x * psi t x ∂(mu t))) t := by
    intro f hf
    filter_upwards [hGradInt f hf, hScoreInt f hf, (h_weak f hf).2] with t hG hS hW
    exact ⟨hG, hS, hW⟩
  have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧
      psi t =ᵐ[mu t] psiTilde t ∧
      Integrable (fun x : DataSpace d =>
        lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) (mu t) ∧
      (∫ x : DataSpace d,
        (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t)) ≤ g t := by
    filter_upwards [hpsi, h_energy] with t ht1 ht2
    exact ⟨ht1.1, ht1.2, ht2.1, ht2.2⟩
  have happrox : ∀ k : ℕ,
      ∃ (m : ℕ) (c : Fin m → ℝ) (fac : Fin m → Fin n → DataSpace d → ℝ),
        (∀ (j : Fin m) (i : Fin n), SmoothCompactSupport (fac j i)) ∧
        (∀ z : Fin n → DataSpace d,
          |G z - (∑ j : Fin m, c j * (∏ i : Fin n, fac j i (z i)))| ≤ (1 : ℝ) / ((k : ℝ) + 1)) ∧
        (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
          |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d =>
              (∑ j : Fin m, c j * (∏ l : Fin n, fac j l ((Function.update z i y) l))))
              (z i) a| ≤ (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro k
    exact smooth_compact_support_finite_tensor_c1_approx_94bc7499 d n hn G hG.1 hG.2
      ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  choose m coef fac hfac hval hgrad using happrox
  let H : ℕ → (Fin n → DataSpace d) → ℝ := fun k z =>
    ∑ j : Fin (m k), coef k j * (∏ i : Fin n, fac k j i (z i))
  have hvalH : ∀ (k : ℕ) (z : Fin n → DataSpace d),
      |G z - H k z| ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k z
    exact hval k z
  have hgradH : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a|
        ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k z i a
    exact hgrad k z i a
  have hH : ∀ k : ℕ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H k) ∧ HasCompactSupport (H k) := by
    intro k
    constructor
    · dsimp [H]
      apply ContDiff.sum
      intro j hj
      apply ContDiff.mul contDiff_const
      apply contDiff_prod
      intro i hi
      exact (hfac k j i).1.comp (contDiff_apply ℝ (DataSpace d) i)
    · let term : Fin (m k) → (Fin n → DataSpace d) → ℝ :=
        fun j z => coef k j * (∏ i : Fin n, fac k j i (z i))
      have hTermCS : ∀ j : Fin (m k), HasCompactSupport (term j) := by
        intro j
        let K : Set (Fin n → DataSpace d) :=
          Set.univ.pi (fun i : Fin n => tsupport (fac k j i))
        have hK : IsCompact K :=
          isCompact_univ_pi (fun i => (hfac k j i).2)
        have hsub : Function.support (term j) ⊆ K := by
          intro z hz
          rw [Set.mem_univ_pi]
          intro i
          have hpne : (∏ l : Fin n, fac k j l (z l)) ≠ 0 :=
            (mul_ne_zero_iff.mp hz).2
          by_contra hi
          have hne : fac k j i (z i) ≠ 0 := by
            intro h0
            exact hpne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          exact hi (subset_closure hne)
        have hcl : closure (Function.support (term j)) ⊆ K :=
          closure_minimal hsub hK.isClosed
        have hcomp : IsCompact (tsupport (term j)) :=
          IsCompact.of_isClosed_subset hK isClosed_closure (by simpa [tsupport] using hcl)
        simpa [HasCompactSupport] using hcomp
      have hAll : IsCompact (⋃ j : Fin (m k), tsupport (term j)) :=
        isCompact_iUnion (fun j => by
          have := hTermCS j
          simpa [HasCompactSupport] using this)
      have hsubSum : Function.support (H k) ⊆
          ⋃ j : Fin (m k), tsupport (term j) := by
        intro z hz
        have hne : (∑ j : Fin (m k), term j z) ≠ 0 := by
          simpa [H, term] using hz
        by_contra hnot
        apply hne
        apply Finset.sum_eq_zero
        intro j hj
        have hjn : z ∉ tsupport (term j) := by
          intro hm
          exact hnot (Set.mem_iUnion.mpr ⟨j, hm⟩)
        by_contra htj
        exact hjn (subset_closure htj)
      have hclSum : closure (Function.support (H k)) ⊆ ⋃ j, tsupport (term j) :=
        closure_minimal hsubSum hAll.isClosed
      have hcompSum : IsCompact (tsupport (H k)) :=
        IsCompact.of_isClosed_subset hAll isClosed_closure (by simpa [tsupport] using hclSum)
      simpa [HasCompactSupport] using hcompSum
  have htensor : ∀ k : ℕ,
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z : Fin n → DataSpace d, H k z
          ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt
          (fun s : ℝ => ∫ z : Fin n → DataSpace d, H k z
            ∂(Measure.pi (fun _ : Fin n => mu s)))
          ((1 - lam) *
             (∫ z : Fin n → DataSpace d,
               (∑ i : Fin n, gradInner
                 (fun y : DataSpace d => H k (Function.update z i y))
                 (psiTilde t) (z i))
               ∂(Measure.pi (fun _ : Fin n => mu t))) +
           lam *
             (∫ z : Fin n → DataSpace d,
               H k z * (∑ i : Fin n, psi t (z i))
               ∂(Measure.pi (fun _ : Fin n => mu t)))) t := by
    intro k
    exact finite_tensor_product_weak_derivative_a09bee4e hn lam hlam0 hlam1 mu hprob psi psiTilde
      hAC hderiv (m k) (coef k) (fac k) (hfac k)
  have hMk_ac : ∀ k : ℕ,
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z : Fin n → DataSpace d, H k z
          ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 :=
    fun k => (htensor k).1
  have hMk_deriv : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt
          (fun s : ℝ => ∫ z : Fin n → DataSpace d, H k z
            ∂(Measure.pi (fun _ : Fin n => mu s)))
          ((1 - lam) *
             (∫ z : Fin n → DataSpace d,
               (∑ i : Fin n, gradInner
                 (fun y : DataSpace d => H k (Function.update z i y))
                 (psiTilde t) (z i))
               ∂(Measure.pi (fun _ : Fin n => mu t))) +
           lam *
             (∫ z : Fin n → DataSpace d,
               H k z * (∑ i : Fin n, psi t (z i))
               ∂(Measure.pi (fun _ : Fin n => mu t)))) t :=
    fun k => (htensor k).2
  exact product_measure_derivative_limit_passage_9fce30ac hn lam hlam0 hlam1 mu hprob
    psi psiTilde g hg_nonneg hg_int h_ae G hG H hH hvalH hgradH hMk_ac hMk_deriv
  /- @proof-region region.target-node.session.85bca5d56df81c7c end -/

end Statlib.Imported

