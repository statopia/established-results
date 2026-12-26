import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1484749421_3ef58161_ec7a0848
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1572018361_a845262b_c5539d32
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1746074502_568c3f54_0bbfa0dc
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2942242648_0a5473c6_61beecbb
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_329076062_ecf37c88_a7f3af4a
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_601770291_01c647a6_bf9e0bdc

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
theorem product_weak_solution_ffd388c9 : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (hH_fin : ∫⁻ t, (∫⁻ x : DataSpace d,
        ENNReal.ofReal (lam * (psiTilde t x) ^ 2 +
          (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) < ⊤)
    (hscalar : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(mu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(mu s))
          ((1 - lam) * (∫ x, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x, f x * psi t x ∂(mu t))) t)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F),
    let nu : ℝ → Measure (Fin n → DataSpace d) :=
      fun t => Measure.pi (fun _ : Fin n => mu t)
    let M : ℝ → ℝ := fun t => ∫ z, F z ∂(nu t)
    AbsolutelyContinuousOnInterval M 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt M
          ((1 - lam) * (∫ z, (∑ i : Fin n,
              gradInner (fun y : DataSpace d => F (Function.update z i y)) (psiTilde t) (z i)) ∂(nu t)) +
           lam * (∫ z, F z * (∑ i : Fin n, psi t (z i)) ∂(nu t))) t := by
  /- @proof-region region.target-node.session.c7d455d896452d3e begin -/
  intro d n hn lam hlam0 hlam1 μ hμ ψ ψtilde hreg henergy hscalar F hF
  classical
  obtain ⟨G₀, eps₀, hepspos₀, hepslim₀, hGdata₀⟩ :=
    smooth_compact_support_c1_tensor_approximation_ecf37c88 d n hn F hF
  have hval₀ : ∀ (k : ℕ) (z : Fin n → DataSpace d), |G₀ k z - F z| ≤ eps₀ k :=
    fun k z => (hGdata₀ k).2.1 z
  have hderiv₀ : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => G₀ k (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ eps₀ k :=
    fun k z i a => (hGdata₀ k).2.2 z i a
  obtain ⟨K, G, eps, hK, hepspos, hepslim, hsupp, hGsmooth, hGtensor, hval, hderivP,
      hGmeasData⟩ :=
    common_compact_product_cutoff_approximants_568c3f54 d n hn F hF G₀ eps₀
      hepspos₀ hepslim₀ hval₀ hderiv₀ (fun k => (hGdata₀ k).1)
  choose m c f hrep using hGtensor
  have hf : ∀ (k : ℕ) (j : Fin (m k)) (i : Fin n), SmoothCompactSupport (f k j i) :=
    fun k => (hrep k).1
  have hGrep : ∀ (k : ℕ) (z : Fin n → DataSpace d),
      G k z = ∑ j : Fin (m k), c k j * ∏ i : Fin n, f k j i (z i) :=
    fun k => (hrep k).2
  let Mseq : ℕ → ℝ → ℝ := fun k t =>
    ∫ z, G k z ∂(Measure.pi (fun _ : Fin n => μ t))
  let M : ℝ → ℝ := fun t =>
    ∫ z, F z ∂(Measure.pi (fun _ : Fin n => μ t))
  let Rseq : ℕ → ℝ → ℝ := fun k t =>
    (1 - lam) *
        (∫ z, (∑ i : Fin n,
          gradInner (fun y : DataSpace d => G k (Function.update z i y))
            (ψtilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
      lam *
        (∫ z, G k z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))
  let R : ℝ → ℝ := fun t =>
    (1 - lam) *
        (∫ z, (∑ i : Fin n,
          gradInner (fun y : DataSpace d => F (Function.update z i y))
            (ψtilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
      lam *
        (∫ z, F z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))
  have hhint : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∀ j : Fin (m k), ∀ i : Fin n,
          Integrable (fun x : DataSpace d =>
            gradInner (f k j i) (ψtilde t) x) (μ t) ∧
          Integrable (fun x : DataSpace d => f k j i x * ψ t x) (μ t) := by
    intro k
    let P : ℝ → Fin (m k) × Fin n → Prop := fun t p =>
      Integrable (fun x : DataSpace d => gradInner (f k p.1 p.2) (ψtilde t) x) (μ t) ∧
      Integrable (fun x : DataSpace d => f k p.1 p.2 x * ψ t x) (μ t)
    have hpair : ∀ j : Fin (m k), ∀ i : Fin n,
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P t (j, i) := by
      intro j i
      exact scalar_factor_integrability_under_t_01c647a6 d μ ψ ψtilde hμ hreg
        (f k j i) (f k j i) (hf k j i) (hf k j i)
    have hfin : ∀ s : Finset (Fin (m k) × Fin n),
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          ∀ p ∈ s, P t p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          filter_upwards with t
          simp
      | insert p s hp ih =>
          filter_upwards [hpair p.1 p.2, ih] with t hpt hst
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hpt
          · exact hst q hqs
    filter_upwards [hfin Finset.univ] with t ht
    intro j i
    exact ht (j, i) (Finset.mem_univ _)
  have hACk : ∀ k : ℕ, AbsolutelyContinuousOnInterval (Mseq k) 0 1 := by
    intro k
    simpa only [Mseq, hGrep k] using
      (finite_tensor_sum_product_weak_solution_a845262b (d := d) (n := n) hn lam μ hμ ψ ψtilde
        hscalar (m k) (c k) (f k) (hf k) (hhint k)).1
  have hDERk : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (Mseq k) (Rseq k t) t := by
    intro k
    simpa only [Mseq, Rseq, hGrep k] using
      (finite_tensor_sum_product_weak_solution_a845262b (d := d) (n := n) hn lam μ hμ ψ ψtilde
        hscalar (m k) (c k) (f k) (hf k) (hhint k)).2
  have hM_uniform : ∀ η : ℝ, 0 < η →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Mseq k t - M t| ≤ η := by
    intro η hη
    rcases Metric.tendsto_atTop.mp hepslim η hη with ⟨K, hK⟩
    refine ⟨K, fun k hk t ht => ?_⟩
    have hepslt : eps k < η := by
      have hd := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hepspos k)] at hd
      exact hd
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    haveI : ∀ _ : Fin n, IsProbabilityMeasure (μ t) := fun _ => (hμ t ht).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ t)) := inferInstance
    let ν : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => μ t)
    have hGcont : Continuous (G k) := (hGsmooth k).continuous
    have hFcont : Continuous F := hF.1.continuous
    have hDiff : Integrable (fun z => G k z - F z) ν := by
      apply Integrable.of_bound (hGcont.sub hFcont).aestronglyMeasurable (eps k)
      filter_upwards with z
      simpa [Real.norm_eq_abs] using hval k z
    have hFint : Integrable F ν :=
      hFcont.integrable_of_hasCompactSupport hF.2
    have hGint : Integrable (G k) ν := by
      have hsum := hDiff.add hFint
      convert hsum using 1
      ext z
      simp
    have hsubint : ∫ z, G k z ∂ν - ∫ z, F z ∂ν =
        ∫ z, (G k z - F z) ∂ν := (integral_sub hGint hFint).symm
    have hbound := norm_integral_le_of_norm_le (μ := ν)
      (f := fun z => G k z - F z) (g := fun _ => eps k)
      (integrable_const (eps k))
      (Filter.Eventually.of_forall (fun z => by
        simpa [Real.norm_eq_abs] using hval k z))
    have hdiffeq : Mseq k t - M t = ∫ z, (G k z - F z) ∂ν := by
      simpa [Mseq, M, ν] using hsubint
    calc
      |Mseq k t - M t| = ‖∫ z, (G k z - F z) ∂ν‖ := by
        rw [hdiffeq, Real.norm_eq_abs]
      _ ≤ ∫ _z, eps k ∂ν := hbound
      _ = eps k := by simp [ν]
      _ ≤ η := le_of_lt hepslt
  have hlineG_deriv : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      deriv (fun s : ℝ => G k (Function.update z i
        (Function.update (z i) a ((z i) a + s)))) 0 =
      pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a := by
    intro k z i a
    have hbase := ((hGmeasData k).2 i a).2 z
    have hbase' : HasDerivAt
        (fun s : ℝ => G k (Function.update z i (Function.update (z i) a s)))
        (pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a)
        (0 + (z i) a) := by
      simpa using hbase
    have hs := hbase'.comp_add_const 0 ((z i) a)
    have hs' : HasDerivAt (fun s : ℝ => G k (Function.update z i
        (Function.update (z i) a ((z i) a + s))))
        (pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a) 0 := by
      simpa [add_comm] using hs
    exact hs'.deriv
  have hF_line_deriv : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      deriv (fun s : ℝ => F (Function.update z i
        (Function.update (z i) a ((z i) a + s)))) 0 =
      pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a := by
    intro z i a
    let x : DataSpace d := z i
    let h : DataSpace d → ℝ := fun y => F (Function.update z i y)
    have hFdiff : Differentiable ℝ F := hF.1.differentiable (by simp)
    let Llin : DataSpace d →ₗ[ℝ] (Fin n → DataSpace d) :=
      { toFun := fun y => Function.update 0 i y
        map_add' := by
          intro y₁ y₂
          ext j b
          by_cases hj : j = i <;> simp [Function.update, hj]
        map_smul' := by
          intro r y
          ext j b
          by_cases hj : j = i <;> simp [Function.update, hj] }
    let L : DataSpace d →L[ℝ] (Fin n → DataSpace d) := Llin.toContinuousLinearMap
    have hLineMap : (fun y : DataSpace d => Function.update z i y) =
        fun y => Function.update z i 0 + L y := by
      funext y
      ext j b
      by_cases hj : j = i <;> simp [L, Llin, Function.update, hj]
    have hhdiff : DifferentiableAt ℝ h x := by
      dsimp only [h]
      apply DifferentiableAt.comp x
      · exact hFdiff _
      · change DifferentiableAt ℝ (fun y : DataSpace d => Function.update z i y) x
        rw [hLineMap]
        fun_prop
    have hInner : HasDerivAt (fun s : ℝ => Function.update x a (x a + s))
        (Pi.single a (1 : ℝ) : DataSpace d) 0 := by
      let v : DataSpace d := Pi.single a (1 : ℝ)
      have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hconst : HasDerivAt (fun _ : ℝ => x) (0 : DataSpace d) 0 :=
        hasDerivAt_const (0 : ℝ) x
      have hadd := hconst.add hsmul
      convert hadd using 1
      · ext s b
        by_cases hb : b = a
        · subst hb
          simp [Function.update, Pi.single, v]
        · simp [Function.update, Pi.single, hb, v]
      · simp [v]
    have hcomp := hhdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hInner (by simp [Function.update])
    have htarget : HasDerivAt (fun s : ℝ => F (Function.update z i
        (Function.update x a (x a + s)))) (pderiv h x a) 0 := by
      simpa [h, pderiv, Function.comp_def] using hcomp
    simpa [h, x] using htarget.deriv
  have hderivE : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      HasDerivAt (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s))))
        (deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0) 0 ∧
      |deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0 -
        deriv (fun s : ℝ => F (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0| ≤ eps k := by
    intro k z i a
    refine ⟨?_, ?_⟩
    · have hbase := ((hGmeasData k).2 i a).2 z
      have hbase' : HasDerivAt
          (fun s : ℝ => G k (Function.update z i (Function.update (z i) a s)))
          (pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a)
          (0 + (z i) a) := by
        simpa using hbase
      have hs := hbase'.comp_add_const 0 ((z i) a)
      have hs' : HasDerivAt (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s))))
          (pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a) 0 := by
        simpa [add_comm] using hs
      simpa [hlineG_deriv k z i a] using hs'
    · rw [hlineG_deriv k z i a, hF_line_deriv z i a]
      exact hderivP k z i a
  have hcompactE : ∃ K : Set (Fin n → DataSpace d),
      IsCompact K ∧ Function.support F ⊆ K ∧ ∀ k, Function.support (G k) ⊆ K :=
    ⟨K, hK, (hsupp 0).1, fun k => (hsupp k).2⟩
  have hmeasValueE : ∀ k : ℕ, Measurable (G k) := by
    intro k
    exact (hGmeasData k).1
  have hmeasPartialE : ∀ (k : ℕ) (i : Fin n) (a : Fin d),
      Measurable (fun z : Fin n → DataSpace d =>
        deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0) := by
    intro k i a
    have heq : (fun z : Fin n → DataSpace d =>
        deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0) =
        (fun z : Fin n → DataSpace d =>
          pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a) := by
      funext z
      exact hlineG_deriv k z i a
    rw [heq]
    exact ((hGmeasData k).2 i a).1
  have hsumRseq : ∀ (k : ℕ) (t : ℝ),
      (∫ z, (∑ i : Fin n,
        gradInner (fun y : DataSpace d => G k (Function.update z i y))
          (ψtilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => μ t))) =
      (∫ z, (∑ i : Fin n, ∑ a : Fin d,
        deriv (fun s : ℝ => G k (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0 *
          pderiv (ψtilde t) (z i) a)
        ∂(Measure.pi (fun _ : Fin n => μ t))) := by
    intro k t
    congr 1
    funext z
    simp only [gradInner]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [← hlineG_deriv k z i a]
  have hsumR : ∀ t : ℝ,
      (∫ z, (∑ i : Fin n,
        gradInner (fun y : DataSpace d => F (Function.update z i y))
          (ψtilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => μ t))) =
      (∫ z, (∑ i : Fin n, ∑ a : Fin d,
        deriv (fun s : ℝ => F (Function.update z i
          (Function.update (z i) a ((z i) a + s)))) 0 *
          pderiv (ψtilde t) (z i) a)
        ∂(Measure.pi (fun _ : Fin n => μ t))) := by
    intro t
    congr 1
    funext z
    simp only [gradInner]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [← hF_line_deriv z i a]
  have hRseq_deriv : ∀ (k : ℕ) (t : ℝ),
      Rseq k t =
      ((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
          deriv (fun s : ℝ => G k (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (ψtilde t) (z i) a)
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
        lam * (∫ z, G k z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))) := by
    intro k t
    simp only [Rseq]
    rw [hsumRseq k t]
  have hR_deriv : ∀ t : ℝ,
      R t =
      ((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
          deriv (fun s : ℝ => F (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (ψtilde t) (z i) a)
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
        lam * (∫ z, F z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))) := by
    intro t
    simp only [R]
    rw [hsumR t]
  have hMallE : ∀ k : ℕ,
      let nu : ℝ → Measure (Fin n → DataSpace d) :=
        fun t => Measure.pi (fun _ : Fin n => μ t)
      let Mk : ℝ → ℝ := fun t => ∫ z, G k z ∂(nu t)
      let Rk : ℝ → ℝ := fun t =>
        (1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
          deriv (fun s : ℝ => G k (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (ψtilde t) (z i) a) ∂(nu t)) +
        lam * (∫ z, G k z * (∑ i : Fin n, ψ t (z i)) ∂(nu t))
      AbsolutelyContinuousOnInterval Mk 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt Mk (Rk t) t := by
    intro k
    dsimp only
    refine ⟨?_, ?_⟩
    · simpa only [Mseq] using hACk k
    · filter_upwards [hDERk k] with t ht
      simpa only [Mseq, hRseq_deriv k t] using ht
  have hEnergy :=
    energy_transport_source_l1_common_compact_3ef58161 (d := d) (n := n) hn lam hlam0 hlam1
      μ hμ ψ ψtilde hreg henergy F hF G eps hepspos hepslim hval hderivE hcompactE
      hmeasValueE hmeasPartialE hMallE
  have hR_int :
      Integrable R (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ∀ k : ℕ, Integrable (Rseq k) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hEqR : R = fun t : ℝ =>
        ((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
          deriv (fun s : ℝ => F (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (ψtilde t) (z i) a)
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
        lam * (∫ z, F z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))) := funext hR_deriv
    have hEqK : ∀ k : ℕ, Rseq k = fun t : ℝ =>
        ((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
          deriv (fun s : ℝ => G k (Function.update z i
            (Function.update (z i) a ((z i) a + s)))) 0 *
            pderiv (ψtilde t) (z i) a)
          ∂(Measure.pi (fun _ : Fin n => μ t))) +
        lam * (∫ z, G k z * (∑ i : Fin n, ψ t (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t)))) := fun k => funext (hRseq_deriv k)
    exact ⟨by simpa only [hEqR] using hEnergy.1,
      fun k => by simpa only [hEqK k] using hEnergy.2.1 k⟩
  have hR_l1 :
      Tendsto
        (fun k : ℕ =>
          ∫ t : ℝ, |Rseq k t - R t|
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
        atTop (nhds (0 : ℝ)) := by
    have hIntEq :
        (fun k : ℕ =>
          ∫ t : ℝ, |Rseq k t - R t|
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) =
        (fun k : ℕ =>
          ∫ t : ℝ,
            |((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
                deriv (fun s : ℝ => G k (Function.update z i
                  (Function.update (z i) a ((z i) a + s)))) 0 *
                  pderiv (ψtilde t) (z i) a)
                ∂(Measure.pi (fun _ : Fin n => μ t))) +
              lam * (∫ z, G k z * (∑ i : Fin n, ψ t (z i))
                ∂(Measure.pi (fun _ : Fin n => μ t)))) -
             ((1 - lam) * (∫ z, (∑ i : Fin n, ∑ a : Fin d,
                deriv (fun s : ℝ => F (Function.update z i
                  (Function.update (z i) a ((z i) a + s)))) 0 *
                  pderiv (ψtilde t) (z i) a)
                ∂(Measure.pi (fun _ : Fin n => μ t))) +
              lam * (∫ z, F z * (∑ i : Fin n, ψ t (z i))
                ∂(Measure.pi (fun _ : Fin n => μ t))))|
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      funext k
      congr 1
      funext t
      rw [hRseq_deriv k t, hR_deriv t]
    rw [hIntEq]
    exact hEnergy.2.2
  have hFinal :=
    ac_uniform_l1_limit_final_0a5473c6 Mseq M Rseq R
      hM_uniform hACk hDERk hR_int hR_l1
  simpa only [M, R] using hFinal
  /- @proof-region region.target-node.session.c7d455d896452d3e end -/

end Statlib.Imported

