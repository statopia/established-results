import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1002929247_7c440292_aed86e90
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1197401223_7f18c77f_215ebda2
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1324658980_a0514de2_6de81a6b
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2999078563_9d7b9fff_f8492f5d
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3130420486_994d9a4b_6d063993
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_411120306_ae96a58a_f6267a67
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ExternalNodes.Node_d68f6939f57f4910bbaa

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
theorem score_jacobian_pairing_58d526d1 : ∀ (d p n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (Θ : Set (ParamSpace p)) (hΘ : IsOpen Θ)
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (φ : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Θ φ)
    (hint1 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d => φ ϑ ℓ x * φ ϑ k x) (P ϑ))
    (hint2 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d =>
        gradInner (hkRep (P ϑ) (φ ϑ ℓ)) (hkRep (P ϑ) (φ ϑ k)) x) (P ϑ))
    (T : (Fin n → DataSpace d) → ParamSpace p)
    (hT : IsEstimatorClass n Θ P T)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (a b : ParamSpace p) (δ : ℝ) (hδ : 0 < δ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      θ + s • (δ • b) ∈ Θ),
    ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∑ ℓ : Fin p, a ℓ * b ℓ)
      = lam * (∫ z : Fin n → DataSpace d,
          (∑ ℓ : Fin p, a ℓ * (T z ℓ - (θ + s • (δ • b)) ℓ)) *
            (∑ i : Fin n, ∑ k : Fin p, b k * φ (θ + s • (δ • b)) k (z i))
          ∂(prodMeasure n P (θ + s • (δ • b))))
        + (1 - lam) * (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            ∑ ℓ : Fin p, ∑ k : Fin p, ∑ r : Fin d,
              a ℓ * b k *
                partialJac T i z ℓ r *
                pderiv (hkRep (P (θ + s • (δ • b))) (φ (θ + s • (δ • b)) k))
                  (z i) r)
          ∂(prodMeasure n P (θ + s • (δ • b)))) := by
  /- @proof-region region.target-node.session.c1ab8536265f7c0a begin -/
  intro d p n hp hn Θ hΘ P hP lam hlam0 hlam1 φ hHK hint1 hint2 T hT θ hθ a b δ hδ hseg
  let Theta : Set (ParamSpace p) := Θ
  let hTheta : IsOpen Theta := hΘ
  let phi : ParamSpace p → Fin p → DataSpace d → ℝ := φ
  let theta : ParamSpace p := θ
  let htheta : theta ∈ Theta := hθ
  let delta : ℝ := δ
  let hdelta : 0 < delta := hδ
  let h : ParamSpace p := delta • b
  let μ : ℝ → Measure (DataSpace d) := fun s => P (theta + s • h)
  let ψ : ℝ → DataSpace d → ℝ := fun s x => ∑ j : Fin p, h j * phi (theta + s • h) j x
  let ψtilde : ℝ → DataSpace d → ℝ := fun s => hkRep (μ s) (ψ s)
  have hseg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, theta + s • h ∈ Theta := by
    intro s hs
    simpa [h, Theta, theta, delta, mul_smul] using hseg s hs
  have hμ : ∀ s ∈ Set.Icc (0 : ℝ) 1, InP2ac (μ s) := by
    intro s hs
    exact hP (theta + s • h) (hseg' s hs)
  have hcurve := hHK.2.2 theta htheta h hseg'
  have hweak : IsWeakSolution lam P theta h ψ := by
    simpa [ψ] using hcurve.2.2
  have hRepMemHK1 : ∀ {μs : Measure (DataSpace d)} {φs : DataSpace d → ℝ},
      IsProbabilityMeasure μs → μs ≪ (volume : Measure (DataSpace d)) →
      MemHK1 lam μs φs →
      LocallyLipschitz (hkRep μs φs) ∧ φs =ᵐ[μs] hkRep μs φs ∧
        Integrable (fun x : DataSpace d =>
          lam * (hkRep μs φs x) ^ 2 + (1 - lam) * gradSq (hkRep μs φs) x) μs := by
    intro μs φs hprob hac hm
    rcases hm with ⟨g, hg_lip, hg_ae, hg_int⟩
    have hex : ∃ g : DataSpace d → ℝ, LocallyLipschitz g ∧ φs =ᵐ[μs] g :=
      ⟨g, hg_lip, hg_ae⟩
    have hrep_lip : LocallyLipschitz (hkRep μs φs) := by
      simpa [hkRep, hex] using (Classical.choose_spec hex).1
    have hφ_rep : φs =ᵐ[μs] hkRep μs φs := by
      simpa [hkRep, hex] using (Classical.choose_spec hex).2
    have hg_rep : g =ᵐ[μs] hkRep μs φs := hg_ae.symm.trans hφ_rep
    have hder := locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f
      d μs hprob hac g (hkRep μs φs) hg_lip hrep_lip hg_rep
    have hcongr :
        (fun x : DataSpace d =>
          lam * g x ^ 2 + (1 - lam) * gradSq g x) =ᵐ[μs]
        (fun x : DataSpace d =>
          lam * (hkRep μs φs x) ^ 2 + (1 - lam) * gradSq (hkRep μs φs) x) := by
      filter_upwards [hg_rep, hder] with x hx hdx
      have hgrad : gradSq g x = gradSq (hkRep μs φs) x := by
        unfold gradSq
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [(hdx a).2.2]
      rw [hx, hgrad]
    exact ⟨hrep_lip, hφ_rep, hg_int.congr hcongr⟩
  have hCombLip : ∀ (r : Fin p → DataSpace d → ℝ),
      (∀ j : Fin p, LocallyLipschitz (r j)) →
      LocallyLipschitz (fun x : DataSpace d => ∑ j : Fin p, h j * r j x) := by
    intro r hr
    classical
    have hscale : ∀ (c : ℝ) (f : DataSpace d → ℝ), LocallyLipschitz f →
        LocallyLipschitz (fun x : DataSpace d => c * f x) := by
      intro c f hf
      rw [LocallyLipschitz] at hf ⊢
      intro x
      rcases hf x with ⟨K, U, hU, hlip⟩
      let cK : NNReal := ⟨|c|, abs_nonneg c⟩
      refine ⟨cK * K, U, hU, ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hd : dist (f y) (f z) ≤ (K : ℝ) * dist y z := hlip.dist_le_mul y hy z hz
      calc
        dist (c * f y) (c * f z) = |c * f y - c * f z| := by
          rw [dist_eq_norm, Real.norm_eq_abs]
        _ = |c| * |f y - f z| := by
          rw [← abs_mul]
          congr 1
          ring
        _ = |c| * dist (f y) (f z) := by
          rw [show dist (f y) (f z) = |f y - f z| by
            rw [dist_eq_norm, Real.norm_eq_abs]]
        _ ≤ |c| * ((K : ℝ) * dist y z) := by
          exact mul_le_mul_of_nonneg_left hd (abs_nonneg c)
        _ = ((cK * K : NNReal) : ℝ) * dist y z := by
          simp [cK, NNReal.coe_mul]
          ring
    have hterm : ∀ j : Fin p, LocallyLipschitz (fun x : DataSpace d => h j * r j x) := by
      intro j
      exact hscale (h j) (r j) (hr j)
    have hsum : ∀ s : Finset (Fin p),
        LocallyLipschitz (fun x : DataSpace d => ∑ j ∈ s, h j * r j x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using LocallyLipschitz.const (0 : ℝ)
      | insert j s hj ih =>
          simpa [Finset.sum_insert hj] using (hterm j).add ih
    simpa using hsum Finset.univ
  have hreg : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde s) ∧ ψ s =ᵐ[μ s] ψtilde s := by
    filter_upwards [hweak.1] with s hs
    rcases hs with ⟨g, hg_lip, hg_ae, hg_int⟩
    have hex : ∃ g : DataSpace d → ℝ, LocallyLipschitz g ∧ ψ s =ᵐ[μ s] g :=
      ⟨g, hg_lip, hg_ae⟩
    have hch := Classical.choose_spec hex
    refine ⟨?_, ?_⟩
    · simpa [ψtilde, hkRep, hex] using hch.1
    · simpa [ψtilde, hkRep, hex] using hch.2
  let cardp : ℝ := (p : ℝ)
  have hnorm_bound : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      hkNormSq lam (μ s) (ψ s) ≤
        cardp *
          ∑ j : Fin p, (h j) ^ 2 * hkNormSq lam (μ s) (phi (theta + s • h) j) := by
    filter_upwards [hweak.1, MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hψMem hsI
    have hμs := hμ s hsI
    have hprob : IsProbabilityMeasure (μ s) := hμs.1
    have hac : μ s ≪ (volume : Measure (DataSpace d)) := hμs.2.1
    let r : Fin p → DataSpace d → ℝ := fun j => hkRep (μ s) (phi (theta + s • h) j)
    let rψ : DataSpace d → ℝ := hkRep (μ s) (ψ s)
    let comb : DataSpace d → ℝ := fun x => ∑ j : Fin p, h j * r j x
    have hψspec := hRepMemHK1 hprob hac hψMem
    have hr_lip : ∀ j : Fin p, LocallyLipschitz (r j) := by
      intro j
      exact (hRepMemHK1 hprob hac (hHK.1 (theta + s • h) (hseg' s hsI) j)).1
    have hr_ae : ∀ j : Fin p, phi (theta + s • h) j =ᵐ[μ s] r j := by
      intro j
      exact (hRepMemHK1 hprob hac (hHK.1 (theta + s • h) (hseg' s hsI) j)).2.1
    have hr_int : ∀ j : Fin p,
        Integrable (fun x : DataSpace d =>
          lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) (μ s) := by
      intro j
      exact (hRepMemHK1 hprob hac (hHK.1 (theta + s • h) (hseg' s hsI) j)).2.2
    have hcomb_lip : LocallyLipschitz comb := by
      simpa [comb] using hCombLip r hr_lip
    have hall_rep : ∀ᵐ x ∂(μ s), ∀ j : Fin p, r j x = phi (theta + s • h) j x := by
      rw [Filter.eventually_all]
      intro j
      exact (hr_ae j).symm
    have hcomb_ae : comb =ᵐ[μ s] ψ s := by
      filter_upwards [hall_rep] with x hx
      simp [comb, ψ, hx]
    have hψcomb : rψ =ᵐ[μ s] comb := by
      exact hψspec.2.1.symm.trans hcomb_ae.symm
    have hder_ψcomb := locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f
      d (μ s) hprob hac rψ comb hψspec.1 hcomb_lip hψcomb
    have hrj_deriv : ∀ j : Fin p,
        ∀ᵐ x ∂(μ s), ∀ a : Fin d,
          HasDerivAt (fun t : ℝ => r j (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
            (pderiv (r j) x a) 0 := by
      intro j
      have hself := locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f
        d (μ s) hprob hac (r j) (r j) (hr_lip j) (hr_lip j) Filter.EventuallyEq.rfl
      filter_upwards [hself] with x hx a
      exact (hx a).1
    have hrj_all : ∀ᵐ x ∂(μ s), ∀ j : Fin p, ∀ a : Fin d,
        HasDerivAt (fun t : ℝ => r j (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
          (pderiv (r j) x a) 0 := by
      rw [Filter.eventually_all]
      exact hrj_deriv
    have hpoint : ∀ᵐ x ∂(μ s),
        lam * (rψ x) ^ 2 + (1 - lam) * gradSq rψ x ≤
          cardp *
            ∑ j : Fin p, (h j) ^ 2 *
              (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) := by
      filter_upwards [hψcomb, hder_ψcomb, hrj_all] with x hx hdx hjs
      have hpder_comb : ∀ a : Fin d, pderiv comb x a = ∑ j : Fin p, h j * pderiv (r j) x a := by
        intro a
        let e : DataSpace d := (Pi.single a (1 : ℝ) : DataSpace d)
        have hc : HasDerivAt (fun t : ℝ => comb (x + t • e)) (pderiv comb x a) 0 :=
          (hdx a).2.1
        have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin p, h j * r j (x + t • e))
            (∑ j : Fin p, h j * pderiv (r j) x a) 0 := by
          apply HasDerivAt.fun_sum
          intro j _
          exact HasDerivAt.const_mul (h j) (hjs j a)
        have hc' : HasDerivAt (fun t : ℝ => ∑ j : Fin p, h j * r j (x + t • e))
            (pderiv comb x a) 0 := by
          simpa [comb] using hc
        exact hc'.unique hsum
      have hpder_ψ : ∀ a : Fin d, pderiv rψ x a = ∑ j : Fin p, h j * pderiv (r j) x a := by
        intro a
        exact (hdx a).2.2.trans (hpder_comb a)
      have hsq : (rψ x) ^ 2 ≤
          cardp * ∑ j : Fin p, (h j) ^ 2 * (r j x) ^ 2 := by
        have hx' : rψ x = ∑ j : Fin p, h j * r j x := by
          simpa [comb] using hx
        rw [hx']
        calc
          (∑ j : Fin p, h j * r j x) ^ 2
              ≤ cardp *
                  ∑ j : Fin p, (h j * r j x) ^ 2 := by
            simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun j : Fin p => h j * r j x))
          _ = cardp *
                  ∑ j : Fin p, (h j) ^ 2 * (r j x) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
      have hgrad : gradSq rψ x ≤
          cardp * ∑ j : Fin p, (h j) ^ 2 * gradSq (r j) x := by
        unfold gradSq
        calc
          (∑ a : Fin d, (pderiv rψ x a) ^ 2)
              = ∑ a : Fin d, (∑ j : Fin p, h j * pderiv (r j) x a) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [hpder_ψ a]
          _ ≤ ∑ a : Fin d, (cardp *
                  ∑ j : Fin p, (h j * pderiv (r j) x a) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro a _
            simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun j : Fin p => h j * pderiv (r j) x a))
          _ = cardp *
                  ∑ j : Fin p, (h j) ^ 2 * gradSq (r j) x := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro j _
            unfold gradSq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro a _
            ring
      have hcard0 : 0 ≤ cardp := Nat.cast_nonneg _
      have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      calc
        lam * (rψ x) ^ 2 + (1 - lam) * gradSq rψ x
            ≤ lam * (cardp *
                  ∑ j : Fin p, (h j) ^ 2 * (r j x) ^ 2) +
                (1 - lam) * (cardp *
                  ∑ j : Fin p, (h j) ^ 2 * gradSq (r j) x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hsq hlam0)
            (mul_le_mul_of_nonneg_left hgrad h1mlam)
        _ = cardp *
              ∑ j : Fin p, (h j) ^ 2 *
                (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) := by
          calc
            lam * (cardp * ∑ j : Fin p, (h j) ^ 2 * (r j x) ^ 2) +
                (1 - lam) * (cardp * ∑ j : Fin p, (h j) ^ 2 * gradSq (r j) x)
                = cardp * (lam * (∑ j : Fin p, (h j) ^ 2 * (r j x) ^ 2) +
                    (1 - lam) * (∑ j : Fin p, (h j) ^ 2 * gradSq (r j) x)) := by ring
            _ = cardp * ∑ j : Fin p, (h j) ^ 2 *
                  (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) := by
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
    have hint : Integrable (fun x : DataSpace d =>
        lam * (rψ x) ^ 2 + (1 - lam) * gradSq rψ x) (μ s) := hψspec.2.2
    have hint_rhs : Integrable (fun x : DataSpace d =>
        cardp *
          ∑ j : Fin p, (h j) ^ 2 *
            (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x)) (μ s) := by
      refine Integrable.const_mul ?_ _
      refine integrable_finset_sum _ ?_
      intro j _
      exact (hr_int j).const_mul ((h j) ^ 2)
    have hint_ineq := MeasureTheory.integral_mono_ae hint hint_rhs hpoint
    have hrhs_eq :
        (∫ x : DataSpace d, cardp *
          ∑ j : Fin p, (h j) ^ 2 *
            (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) ∂(μ s)) =
          cardp * ∑ j : Fin p, (h j) ^ 2 *
            hkNormSq lam (μ s) (phi (theta + s • h) j) := by
      rw [integral_const_mul]
      congr 1
      have hsum_int : ∀ j ∈ (Finset.univ : Finset (Fin p)),
          Integrable (fun x : DataSpace d =>
            (h j) ^ 2 * (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x)) (μ s) := by
        intro j _
        exact (hr_int j).const_mul ((h j) ^ 2)
      rw [integral_finset_sum (Finset.univ : Finset (Fin p)) hsum_int]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_const_mul]
      rfl
    calc
      hkNormSq lam (μ s) (ψ s) =
          ∫ x : DataSpace d, lam * (rψ x) ^ 2 + (1 - lam) * gradSq rψ x ∂(μ s) := rfl
      _ ≤ ∫ x : DataSpace d, cardp *
            ∑ j : Fin p, (h j) ^ 2 *
              (lam * (r j x) ^ 2 + (1 - lam) * gradSq (r j) x) ∂(μ s) := hint_ineq
      _ = cardp * ∑ j : Fin p, (h j) ^ 2 *
            hkNormSq lam (μ s) (phi (theta + s • h) j) := hrhs_eq
  have henergy : MeasureTheory.lintegral (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun s => MeasureTheory.lintegral (μ s)
          (fun x => ENNReal.ofReal
            (lam * (ψtilde s x) ^ 2 +
             (1 - lam) * gradSq (ψtilde s) x))) < ⊤ := by
    have hinner_eq :
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          (∫⁻ x : DataSpace d, ENNReal.ofReal
            (lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) ∂(μ s)) =
          ENNReal.ofReal (hkNormSq lam (μ s) (ψ s)) := by
      filter_upwards [hweak.1, MeasureTheory.ae_restrict_mem measurableSet_Icc]
        with s hmem hsI
      have hspec := hRepMemHK1 (hμ s hsI).1 (hμ s hsI).2.1 hmem
      have hint_s : Integrable (fun x : DataSpace d =>
          lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) (μ s) := by
        exact hspec.2.2
      have hnn : ∀ x : DataSpace d,
          0 ≤ lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x := by
        intro x
        refine add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) ?_
        refine mul_nonneg (sub_nonneg.mpr hlam1) ?_
        unfold gradSq
        exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde s) x a))
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s
        (Filter.Eventually.of_forall hnn)).symm
    let gR : ℝ → ℝ := fun s =>
      cardp * ∑ j : Fin p, (h j) ^ 2 *
        hkNormSq lam (μ s) (phi (theta + s • h) j)
    have hcoord_int : ∀ j : Fin p,
        Integrable (fun s : ℝ => hkNormSq lam (μ s) (phi (theta + s • h) j))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      intro j
      exact (hcurve.1 j).integrableOn_isCompact isCompact_Icc
    have hgR_int : Integrable gR (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine Integrable.const_mul ?_ cardp
      refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
      intro j _
      exact (hcoord_int j).const_mul ((h j) ^ 2)
    have hgR_abs_int : Integrable (fun s : ℝ => |gR s|)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs] using hgR_int.norm
    have hR_lt : (∫⁻ s : ℝ, ENNReal.ofReal |gR s|
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤ := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgR_abs_int
        (Filter.Eventually.of_forall (fun s : ℝ => abs_nonneg (gR s)))]
      exact ENNReal.ofReal_lt_top
    have htarget_le :
        (∫⁻ s : ℝ, (∫⁻ x : DataSpace d, ENNReal.ofReal
          (lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) ∂(μ s))
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal |gR s|
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [hinner_eq, hnorm_bound] with s hi hb
      rw [hi]
      exact le_trans (ENNReal.ofReal_le_ofReal hb)
        (ENNReal.ofReal_le_ofReal (le_abs_self (gR s)))
    exact lt_of_le_of_lt htarget_le hR_lt
  let g0 : ℝ → ℝ := fun s =>
    cardp * ∑ j : Fin p, (h j) ^ 2 *
      hkNormSq lam (μ s) (phi (theta + s • h) j)
  let gM : ℝ → ℝ := fun s => |g0 s|
  have hcoord_intM : ∀ j : Fin p,
      Integrable (fun s : ℝ => hkNormSq lam (μ s) (phi (theta + s • h) j))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro j
    exact (hcurve.1 j).integrableOn_isCompact isCompact_Icc
  have hg0_int : Integrable g0 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine Integrable.const_mul ?_ cardp
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro j _
    exact (hcoord_intM j).const_mul ((h j) ^ 2)
  have hgM_int : Integrable gM (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [gM, Real.norm_eq_abs] using hg0_int.norm
  have hgM_meas : AEMeasurable gM (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [gM] using hgM_int.aemeasurable
  have hinner_eqM :
      ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ x : DataSpace d, ENNReal.ofReal
          (lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) ∂(μ s)) =
        ENNReal.ofReal (hkNormSq lam (μ s) (ψ s)) := by
    filter_upwards [hweak.1, MeasureTheory.ae_restrict_mem measurableSet_Icc]
      with s hmem hsI
    have hspec := hRepMemHK1 (hμ s hsI).1 (hμ s hsI).2.1 hmem
    have hint_s : Integrable (fun x : DataSpace d =>
        lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) (μ s) := hspec.2.2
    have hnn : ∀ x : DataSpace d,
        0 ≤ lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x := by
      intro x
      refine add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) ?_
      refine mul_nonneg (sub_nonneg.mpr hlam1) ?_
      unfold gradSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv (ψtilde s) x a))
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s
      (Filter.Eventually.of_forall hnn)).symm
  have h1 : ∃ g : ℝ → ℝ,
      AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ x : DataSpace d, ENNReal.ofReal
          (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)) ≤
        ENNReal.ofReal (g t) := by
    refine ⟨gM, hgM_meas, ?_, hgM_int, ?_⟩
    · intro t ht
      exact abs_nonneg (g0 t)
    · filter_upwards [hinner_eqM, hnorm_bound] with s hi hb
      rw [hi]
      exact le_trans (ENNReal.ofReal_le_ofReal hb)
        (ENNReal.ofReal_le_ofReal (le_abs_self (g0 s)))
  have hCombLipProd : ∀ (c : Fin p → ℝ) (r : Fin p → (Fin n → DataSpace d) → ℝ),
      (∀ j : Fin p, LocallyLipschitz (r j)) →
      LocallyLipschitz (fun z : Fin n → DataSpace d => ∑ j : Fin p, c j * r j z) := by
    intro c r hr
    classical
    have hscale : ∀ (q : ℝ) (f : (Fin n → DataSpace d) → ℝ), LocallyLipschitz f →
        LocallyLipschitz (fun z : Fin n → DataSpace d => q * f z) := by
      intro q f hf
      rw [LocallyLipschitz] at hf ⊢
      intro z
      rcases hf z with ⟨K, U, hU, hlip⟩
      let qK : NNReal := ⟨|q|, abs_nonneg q⟩
      refine ⟨qK * K, U, hU, ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy w hw
      have hd : dist (f y) (f w) ≤ (K : ℝ) * dist y w := hlip.dist_le_mul y hy w hw
      calc
        dist (q * f y) (q * f w) = |q * f y - q * f w| := by
          rw [dist_eq_norm, Real.norm_eq_abs]
        _ = |q| * |f y - f w| := by
          rw [← abs_mul]
          congr 1
          ring
        _ = |q| * dist (f y) (f w) := by
          rw [show dist (f y) (f w) = |f y - f w| by
            rw [dist_eq_norm, Real.norm_eq_abs]]
        _ ≤ |q| * ((K : ℝ) * dist y w) := by
          exact mul_le_mul_of_nonneg_left hd (abs_nonneg q)
        _ = ((qK * K : NNReal) : ℝ) * dist y w := by
          simp [qK, NNReal.coe_mul]
          ring
    have hterm : ∀ j : Fin p, LocallyLipschitz (fun z : Fin n → DataSpace d => c j * r j z) := by
      intro j
      exact hscale (c j) (r j) (hr j)
    have hsum : ∀ s : Finset (Fin p),
        LocallyLipschitz (fun z : Fin n → DataSpace d => ∑ j ∈ s, c j * r j z) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using LocallyLipschitz.const (0 : ℝ)
      | insert j s hj ih =>
          simpa [Finset.sum_insert hj] using (hterm j).add ih
    simpa using hsum Finset.univ
  let F : (Fin n → DataSpace d) → ℝ := fun z => ∑ l : Fin p, a l * T z l
  have hTcoord_lip : ∀ l : Fin p, LocallyLipschitz (fun z : Fin n → DataSpace d => T z l) := by
    intro l
    have hTlip := hT.1
    rw [LocallyLipschitz] at hTlip ⊢
    intro z
    rcases hTlip z with ⟨K, U, hU, hLip⟩
    refine ⟨K, U, hU, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hd : dist (T y) (T z) ≤ (K : ℝ) * dist y z := hLip.dist_le_mul y hy z hz
    have hcoord : dist (T y l) (T z l) ≤ dist (T y) (T z) :=
      (dist_pi_le_iff (f := T y) (g := T z) dist_nonneg).mp le_rfl l
    exact le_trans hcoord hd
  have hF_lip : LocallyLipschitz F := by
    simpa [F] using hCombLipProd a (fun l z => T z l) hTcoord_lip
  have hTcoord_int : ∀ (l : Fin p) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fun z : Fin n → DataSpace d => T z l)
        (Measure.pi (fun _ : Fin n => μ s)) := by
    intro l s hs
    have hTint : Integrable T (Measure.pi (fun _ : Fin n => μ s)) := by
      simpa [μ, prodMeasure] using hT.2.1 (theta + s • h) (hseg' s hs)
    have haesm : AEStronglyMeasurable (fun z : Fin n → DataSpace d => T z l)
        (Measure.pi (fun _ : Fin n => μ s)) :=
      (hTcoord_lip l).continuous.aestronglyMeasurable
    refine MeasureTheory.Integrable.mono' hTint.norm haesm ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (T z) l
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable F (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro l _
    exact (hTcoord_int l s hs).const_mul (a l)
  let M : ℝ → ℝ := fun s => ∑ l : Fin p, a l * (theta + s • h) l
  have hMean : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∫ z : Fin n → DataSpace d, F z ∂(Measure.pi (fun _ : Fin n => μ s))) = M s := by
    intro s hs
    letI : IsProbabilityMeasure (μ s) := (hμ s hs).1
    have hTint_s : Integrable T (Measure.pi (fun _ : Fin n => μ s)) := by
      simpa [μ, prodMeasure] using hT.2.1 (theta + s • h) (hseg' s hs)
    have hunb : (∫ z : Fin n → DataSpace d, T z
        ∂(Measure.pi (fun _ : Fin n => μ s))) = theta + s • h := by
      simpa [μ, prodMeasure] using hT.2.2.1 (theta + s • h) (hseg' s hs)
    calc
      (∫ z : Fin n → DataSpace d, F z ∂(Measure.pi (fun _ : Fin n => μ s)))
          = ∫ z : Fin n → DataSpace d, ∑ l : Fin p, a l * T z l
              ∂(Measure.pi (fun _ : Fin n => μ s)) := by rfl
      _ = ∑ l : Fin p, ∫ z : Fin n → DataSpace d, a l * T z l
              ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        refine integral_finset_sum (Finset.univ : Finset (Fin p)) ?_
        intro l _
        exact (hTcoord_int l s hs).const_mul (a l)
      _ = ∑ l : Fin p, a l * (theta + s • h) l := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [integral_const_mul]
        have hcoord_int_eq :
            (∫ z : Fin n → DataSpace d, T z l
              ∂(Measure.pi (fun _ : Fin n => μ s))) =
            (∫ z : Fin n → DataSpace d, T z
              ∂(Measure.pi (fun _ : Fin n => μ s))) l := by
          simpa using (ContinuousLinearMap.integral_comp_comm
            (ContinuousLinearMap.proj (R := ℝ) l) hTint_s)
        rw [hcoord_int_eq, congr_fun hunb l]
      _ = M s := rfl
  have hCentered_eq : ∀ (s : ℝ) (z : Fin n → DataSpace d),
      F z - M s = ∑ l : Fin p, a l * (T z l - (theta + s • h) l) := by
    intro s z
    simp only [F, M]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    ring
  have hCentered_sq : ∀ (s : ℝ) (z : Fin n → DataSpace d),
      (F z - M s) ^ 2 =
        ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * ((T z l - (theta + s • h) l) *
            (T z k - (theta + s • h) k)) := by
    intro s z
    rw [hCentered_eq s z, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hVar_entry_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (l k : Fin p),
      Integrable (fun z : Fin n → DataSpace d =>
        (T z l - (theta + s • h) l) * (T z k - (theta + s • h) k))
        (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs l k
    have hv := hT.2.2.2.1 (theta + s • h) (hseg' s hs) l k
    simpa [μ, prodMeasure] using hv
  have hCentered_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      Integrable (fun z : Fin n → DataSpace d => (F z - M s) ^ 2)
        (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs
    have hfun : (fun z : Fin n → DataSpace d => (F z - M s) ^ 2) =
        fun z : Fin n → DataSpace d =>
          ∑ l : Fin p, ∑ k : Fin p,
            a l * a k * ((T z l - (theta + s • h) l) *
              (T z k - (theta + s • h) k)) := by
      funext z
      exact hCentered_sq s z
    rw [hfun]
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro l _
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro k _
    exact (hVar_entry_int s hs l k).const_mul (a l * a k)
  have hCentered_integral : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (∫ z : Fin n → DataSpace d, (F z - M s) ^ 2
          ∂(Measure.pi (fun _ : Fin n => μ s))) =
        ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * varMatrix n P (theta + s • h) T l k := by
    intro s hs
    have hfun : (fun z : Fin n → DataSpace d => (F z - M s) ^ 2) =
        fun z : Fin n → DataSpace d =>
          ∑ l : Fin p, ∑ k : Fin p,
            a l * a k * ((T z l - (theta + s • h) l) *
              (T z k - (theta + s • h) k)) := by
      funext z
      exact hCentered_sq s z
    rw [hfun]
    have hInner : ∀ l : Fin p,
        Integrable (fun z : Fin n → DataSpace d =>
          ∑ k : Fin p, a l * a k *
            ((T z l - (theta + s • h) l) *
              (T z k - (theta + s • h) k)))
          (Measure.pi (fun _ : Fin n => μ s)) := by
      intro l
      refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
      intro k _
      exact (hVar_entry_int s hs l k).const_mul (a l * a k)
    calc
      (∫ z : Fin n → DataSpace d,
          (∑ l : Fin p, ∑ k : Fin p,
            a l * a k * ((T z l - (theta + s • h) l) *
              (T z k - (theta + s • h) k)))
          ∂(Measure.pi (fun _ : Fin n => μ s)))
          = ∑ l : Fin p,
            ∫ z : Fin n → DataSpace d,
              (∑ k : Fin p, a l * a k *
                ((T z l - (theta + s • h) l) *
                  (T z k - (theta + s • h) k)))
              ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        exact integral_finset_sum (Finset.univ : Finset (Fin p)) (fun l _ => hInner l)
      _ = ∑ l : Fin p, ∑ k : Fin p,
            ∫ z : Fin n → DataSpace d,
              a l * a k * ((T z l - (theta + s • h) l) *
                (T z k - (theta + s • h) k))
              ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [integral_finset_sum (Finset.univ : Finset (Fin p))]
        intro k _
        exact (hVar_entry_int s hs l k).const_mul (a l * a k)
      _ = ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * varMatrix n P (theta + s • h) T l k := by
        refine Finset.sum_congr rfl ?_
        intro l _
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [integral_const_mul]
        rfl
  have hF_shift_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      Integrable (fun z : Fin n → DataSpace d => F z - M s)
        (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs
    letI : IsProbabilityMeasure (μ s) := (hμ s hs).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
    exact (hF_int s hs).sub (integrable_const (M s))
  have hInt_shift : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (∫ z : Fin n → DataSpace d, (F z - M s)
        ∂(Measure.pi (fun _ : Fin n => μ s))) = 0 := by
    intro s hs
    letI : IsProbabilityMeasure (μ s) := (hμ s hs).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
    rw [integral_sub (hF_int s hs) (integrable_const (M s))]
    rw [integral_const, hMean s hs]
    simp [M]
  have hF_sq_integral : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (∫ z : Fin n → DataSpace d, (F z) ^ 2
          ∂(Measure.pi (fun _ : Fin n => μ s))) =
        (∑ l : Fin p, ∑ k : Fin p,
          a l * a k * varMatrix n P (theta + s • h) T l k) + (M s) ^ 2 := by
    intro s hs
    letI : IsProbabilityMeasure (μ s) := (hμ s hs).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
    have hDelta := hCentered_int s hs
    have hShift := hF_shift_int s hs
    have hCross : Integrable (fun z : Fin n → DataSpace d => (2 * M s) * (F z - M s))
        (Measure.pi (fun _ : Fin n => μ s)) := hShift.const_mul (2 * M s)
    have hConst : Integrable (fun _ : Fin n → DataSpace d => (M s) ^ 2)
        (Measure.pi (fun _ : Fin n => μ s)) := integrable_const _
    calc
      (∫ z : Fin n → DataSpace d, (F z) ^ 2
          ∂(Measure.pi (fun _ : Fin n => μ s)))
          = ∫ z : Fin n → DataSpace d,
              (((F z - M s) ^ 2 + (2 * M s) * (F z - M s)) + (M s) ^ 2)
              ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        congr 1
        funext z
        ring
      _ = (∫ z : Fin n → DataSpace d, (F z - M s) ^ 2
              ∂(Measure.pi (fun _ : Fin n => μ s))) +
            (∫ z : Fin n → DataSpace d, (2 * M s) * (F z - M s)
              ∂(Measure.pi (fun _ : Fin n => μ s))) +
            (∫ z : Fin n → DataSpace d, (M s) ^ 2
              ∂(Measure.pi (fun _ : Fin n => μ s))) := by
        have h1 : (∫ z : Fin n → DataSpace d,
            ((F z - M s) ^ 2 + (2 * M s) * (F z - M s)) + (M s) ^ 2
            ∂(Measure.pi (fun _ : Fin n => μ s))) =
            (∫ z : Fin n → DataSpace d,
              ((F z - M s) ^ 2 + (2 * M s) * (F z - M s))
              ∂(Measure.pi (fun _ : Fin n => μ s))) +
            ∫ z : Fin n → DataSpace d, (M s) ^ 2
              ∂(Measure.pi (fun _ : Fin n => μ s)) :=
          MeasureTheory.integral_add
            (μ := Measure.pi (fun _ : Fin n => μ s))
            (f := fun z : Fin n → DataSpace d =>
              (F z - M s) ^ 2 + (2 * M s) * (F z - M s))
            (g := fun _ : Fin n → DataSpace d => (M s) ^ 2)
            (hDelta.add hCross) hConst
        have h2 : (∫ z : Fin n → DataSpace d,
              ((F z - M s) ^ 2 + (2 * M s) * (F z - M s))
              ∂(Measure.pi (fun _ : Fin n => μ s))) =
            (∫ z : Fin n → DataSpace d, (F z - M s) ^ 2
              ∂(Measure.pi (fun _ : Fin n => μ s))) +
            ∫ z : Fin n → DataSpace d, (2 * M s) * (F z - M s)
              ∂(Measure.pi (fun _ : Fin n => μ s)) :=
          MeasureTheory.integral_add
            (μ := Measure.pi (fun _ : Fin n => μ s))
            (f := fun z : Fin n → DataSpace d => (F z - M s) ^ 2)
            (g := fun z : Fin n → DataSpace d => (2 * M s) * (F z - M s))
            hDelta hCross
        rw [h1, h2]
      _ = (∑ l : Fin p, ∑ k : Fin p,
            a l * a k * varMatrix n P (theta + s • h) T l k) + (M s) ^ 2 := by
        rw [hCentered_integral s hs, integral_const_mul, hInt_shift s hs, integral_const]
        simp
  let GF : (Fin n → DataSpace d) → ℝ := fun z =>
    ∑ i : Fin n, ∑ r : Fin d,
      (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r) ^ 2
  let GS : (Fin n → DataSpace d) → ℝ := fun z =>
    ∑ l : Fin p, ∑ k : Fin p, a l * a k *
      ∑ i : Fin n, ∑ r : Fin d,
        partialJac T i z l r * partialJac T i z k r
  have hSen_entry_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (l k : Fin p),
      Integrable (fun z : Fin n → DataSpace d =>
        ∑ i : Fin n, ∑ r : Fin d,
          partialJac T i z l r * partialJac T i z k r)
        (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs l k
    have hsen := hT.2.2.2.2.1 (theta + s • h) (hseg' s hs) l k
    simpa [μ, prodMeasure] using hsen
  have hGS_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      Integrable GS (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro l _
    refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro k _
    exact (hSen_entry_int s hs l k).const_mul (a l * a k)
  have hGF_eq_GS : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      GF =ᵐ[Measure.pi (fun _ : Fin n => μ s)] GS := by
    intro s hs
    have hsec := product_section_pderiv_linear_combination_ae_9d7b9fff
      d p n (μ s) ⟨(hμ s hs).1, (hμ s hs).2.1⟩ T hT.1 a
    filter_upwards [hsec.2] with z hz
    have hstep1 : GF z = ∑ i : Fin n, ∑ r : Fin d,
        (∑ l : Fin p, a l * partialJac T i z l r) ^ 2 := by
      simp only [GF]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [show pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r =
          ∑ l : Fin p, a l * partialJac T i z l r from by
        simpa [F, partialJac] using hz i r]
    have hstep2 : (∑ i : Fin n, ∑ r : Fin d,
        (∑ l : Fin p, a l * partialJac T i z l r) ^ 2) =
        ∑ i : Fin n, ∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * (partialJac T i z l r * partialJac T i z k r) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    have hstep3 : (∑ i : Fin n, ∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * (partialJac T i z l r * partialJac T i z k r)) =
        ∑ l : Fin p, ∑ k : Fin p, a l * a k *
          ∑ i : Fin n, ∑ r : Fin d,
            partialJac T i z l r * partialJac T i z k r := by
      calc
        (∑ i : Fin n, ∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
            a l * a k * (partialJac T i z l r * partialJac T i z k r))
            = ∑ i : Fin n, ∑ l : Fin p, ∑ r : Fin d, ∑ k : Fin p,
                a l * a k * (partialJac T i z l r * partialJac T i z k r) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ r : Fin d, ∑ k : Fin p,
                a l * a k * (partialJac T i z l r * partialJac T i z k r) := by
          rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ k : Fin p, ∑ r : Fin d,
                a l * a k * (partialJac T i z l r * partialJac T i z k r) := by
          refine Finset.sum_congr rfl ?_
          intro l _
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ k : Fin p, ∑ i : Fin n, ∑ r : Fin d,
                a l * a k * (partialJac T i z l r * partialJac T i z k r) := by
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ k : Fin p, a l * a k *
              ∑ i : Fin n, ∑ r : Fin d,
                partialJac T i z l r * partialJac T i z k r := by
          refine Finset.sum_congr rfl ?_
          intro l _
          refine Finset.sum_congr rfl ?_
          intro k _
          simp only [Finset.mul_sum]
    rw [hstep1, hstep2, hstep3]
  have hGS_integral : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (∫ z : Fin n → DataSpace d, GS z ∂(Measure.pi (fun _ : Fin n => μ s))) =
        ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * senMatrix n P (theta + s • h) T l k := by
    intro s hs
    simp only [GS]
    have hInner : ∀ l : Fin p,
        Integrable (fun z : Fin n → DataSpace d =>
          ∑ k : Fin p, a l * a k *
            ∑ i : Fin n, ∑ r : Fin d,
              partialJac T i z l r * partialJac T i z k r)
          (Measure.pi (fun _ : Fin n => μ s)) := by
      intro l
      refine integrable_finset_sum (Finset.univ : Finset (Fin p)) ?_
      intro k _
      exact (hSen_entry_int s hs l k).const_mul (a l * a k)
    calc
      (∫ z : Fin n → DataSpace d,
          ∑ l : Fin p, ∑ k : Fin p, a l * a k *
            ∑ i : Fin n, ∑ r : Fin d,
              partialJac T i z l r * partialJac T i z k r
          ∂(Measure.pi (fun _ : Fin n => μ s)))
          = ∑ l : Fin p, ∫ z : Fin n → DataSpace d,
            ∑ k : Fin p, a l * a k *
              ∑ i : Fin n, ∑ r : Fin d,
                partialJac T i z l r * partialJac T i z k r
            ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        exact integral_finset_sum (Finset.univ : Finset (Fin p)) (fun l _ => hInner l)
      _ = ∑ l : Fin p, ∑ k : Fin p, ∫ z : Fin n → DataSpace d,
            a l * a k *
              ∑ i : Fin n, ∑ r : Fin d,
                partialJac T i z l r * partialJac T i z k r
            ∂(Measure.pi (fun _ : Fin n => μ s)) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [integral_finset_sum (Finset.univ : Finset (Fin p))]
        intro k _
        exact (hSen_entry_int s hs l k).const_mul (a l * a k)
      _ = ∑ l : Fin p, ∑ k : Fin p,
            a l * a k * senMatrix n P (theta + s • h) T l k := by
        refine Finset.sum_congr rfl ?_
        intro l _
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [integral_const_mul]
        rfl
  have hGF_int : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      Integrable GF (Measure.pi (fun _ : Fin n => μ s)) := by
    intro s hs
    exact (hGS_int s hs).congr (hGF_eq_GS s hs).symm
  have hGF_integral : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (∫ z : Fin n → DataSpace d, GF z ∂(Measure.pi (fun _ : Fin n => μ s))) =
        ∑ l : Fin p, ∑ k : Fin p,
          a l * a k * senMatrix n P (theta + s • h) T l k := by
    intro s hs
    rw [MeasureTheory.integral_congr_ae (hGF_eq_GS s hs)]
    exact hGS_integral s hs
  let RV : ℝ → ℝ := fun s =>
    (∑ l : Fin p, ∑ k : Fin p,
      a l * a k * varMatrix n P (theta + s • h) T l k) + (M s) ^ 2
  let RG : ℝ → ℝ := fun s =>
    ∑ l : Fin p, ∑ k : Fin p,
      a l * a k * senMatrix n P (theta + s • h) T l k
  have hseg_cont : Continuous (fun s : ℝ => theta + s • h) := by
    apply continuous_pi
    intro l
    change Continuous (fun s : ℝ => theta l + s * h l)
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hM_cont : Continuous M := by
    unfold M
    refine continuous_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro l _
    exact continuous_const.mul ((continuous_apply l).comp hseg_cont)
  have hVarMat_cont : ContinuousOn
      (fun s : ℝ => varMatrix n P (theta + s • h) T) (Set.Icc (0 : ℝ) 1) :=
    (hT.2.2.2.2.2.1).comp hseg_cont.continuousOn (fun s hs => hseg' s hs)
  have hSenMat_cont : ContinuousOn
      (fun s : ℝ => senMatrix n P (theta + s • h) T) (Set.Icc (0 : ℝ) 1) :=
    (hT.2.2.2.2.2.2).comp hseg_cont.continuousOn (fun s hs => hseg' s hs)
  have hVar_entry_cont : ∀ l k : Fin p, ContinuousOn
      (fun s : ℝ => varMatrix n P (theta + s • h) T l k) (Set.Icc (0 : ℝ) 1) := by
    intro l k
    have hproj : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A l k) :=
      (continuous_apply k).comp (continuous_apply l)
    exact hproj.comp_continuousOn hVarMat_cont
  have hSen_entry_cont : ∀ l k : Fin p, ContinuousOn
      (fun s : ℝ => senMatrix n P (theta + s • h) T l k) (Set.Icc (0 : ℝ) 1) := by
    intro l k
    have hproj : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A l k) :=
      (continuous_apply k).comp (continuous_apply l)
    exact hproj.comp_continuousOn hSenMat_cont
  have hRV_cont : ContinuousOn RV (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finset_sum (Finset.univ : Finset (Fin p)) ?_
      intro l _
      refine continuousOn_finset_sum (Finset.univ : Finset (Fin p)) ?_
      intro k _
      exact continuousOn_const.mul (hVar_entry_cont l k)
    · simpa [pow_two] using (hM_cont.mul hM_cont).continuousOn
  have hRG_cont : ContinuousOn RG (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro l _
    refine continuousOn_finset_sum (Finset.univ : Finset (Fin p)) ?_
    intro k _
    exact continuousOn_const.mul (hSen_entry_cont l k)
  have hF2_inner_eq :
      ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal ((F z) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => μ s))) =
          ENNReal.ofReal (RV s) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
    have hF2_int_s : Integrable (fun z : Fin n → DataSpace d => (F z) ^ 2)
        (Measure.pi (fun _ : Fin n => μ s)) := by
      have hfun : (fun z : Fin n → DataSpace d => (F z) ^ 2) =
          fun z : Fin n → DataSpace d =>
            (((F z - M s) ^ 2 + (2 * M s) * (F z - M s)) + (M s) ^ 2) := by
        funext z
        ring
      rw [hfun]
      have hDelta := hCentered_int s hs
      letI : IsProbabilityMeasure (μ s) := (hμ s hs).1
      haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
      have hShift := hF_shift_int s hs
      have hCross : Integrable (fun z : Fin n → DataSpace d => (2 * M s) * (F z - M s))
          (Measure.pi (fun _ : Fin n => μ s)) := hShift.const_mul (2 * M s)
      have hConst : Integrable (fun _ : Fin n → DataSpace d => (M s) ^ 2)
          (Measure.pi (fun _ : Fin n => μ s)) := integrable_const _
      exact (hDelta.add hCross).add hConst
    have hnn : ∀ z : Fin n → DataSpace d, 0 ≤ (F z) ^ 2 := fun z => sq_nonneg _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF2_int_s
      (Filter.Eventually.of_forall hnn)]
    rw [hF_sq_integral s hs]
  have hgrad_inner_eq :
      ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal (GF z)
            ∂(Measure.pi (fun _ : Fin n => μ s))) =
          ENNReal.ofReal (RG s) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
    have hGF_int_s := hGF_int s hs
    have hnn : ∀ z : Fin n → DataSpace d, 0 ≤ GF z := by
      intro z
      simp only [GF]
      exact Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun r _ => sq_nonneg _))
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGF_int_s
      (Filter.Eventually.of_forall hnn)]
    rw [hGF_integral s hs]
  have hcont_aemeas : ∀ (R : ℝ → ℝ), ContinuousOn R (Set.Icc (0 : ℝ) 1) →
      AEMeasurable (fun s : ℝ => ENNReal.ofReal (R s))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro R hR
    have hcomp : ContinuousOn (fun s : ℝ => ENNReal.ofReal (R s)) (Set.Icc (0 : ℝ) 1) :=
      ENNReal.continuous_ofReal.comp_continuousOn hR
    exact (hcomp.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hcont_lintegral_lt_top : ∀ (R : ℝ → ℝ), ContinuousOn R (Set.Icc (0 : ℝ) 1) →
      (∫⁻ s : ℝ, ENNReal.ofReal |R s|
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤ := by
    intro R hR
    have hR_int : Integrable R (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      hR.integrableOn_compact isCompact_Icc
    have hR_abs_int : Integrable (fun s : ℝ => |R s|)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs] using hR_int.norm
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hR_abs_int
      (Filter.Eventually.of_forall (fun s : ℝ => abs_nonneg (R s)))]
    exact ENNReal.ofReal_lt_top
  have hF2_meas : AEMeasurable
      (fun s : ℝ => ∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal ((F z) ^ 2)
        ∂(Measure.pi (fun _ : Fin n => μ s)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hR := hcont_aemeas RV hRV_cont
    have hfun : (fun s : ℝ => ENNReal.ofReal (RV s)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (fun s : ℝ => ∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal ((F z) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ s))) := by
      filter_upwards [hF2_inner_eq] with s hs
      exact hs.symm
    exact hR.congr hfun
  have hgrad_meas : AEMeasurable
      (fun s : ℝ => ∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal
        (∑ i : Fin n, ∑ r : Fin d,
          (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r) ^ 2)
        ∂(Measure.pi (fun _ : Fin n => μ s)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hR := hcont_aemeas RG hRG_cont
    have hfun : (fun s : ℝ => ENNReal.ofReal (RG s)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (fun s : ℝ => ∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal
          (∑ i : Fin n, ∑ r : Fin d,
            (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ s))) := by
      filter_upwards [hgrad_inner_eq] with s hs
      change ENNReal.ofReal (RG s) =
        (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal (GF z)
          ∂(Measure.pi (fun _ : Fin n => μ s)))
      exact hs.symm
    exact hR.congr hfun
  have hF2_int : (∫⁻ s : ℝ,
        (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal ((F z) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ s)))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤ := by
    have hle : (∫⁻ s : ℝ,
          (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal ((F z) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => μ s)))
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal |RV s|
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [hF2_inner_eq] with s hs
      rw [hs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (RV s))
    exact lt_of_le_of_lt hle (hcont_lintegral_lt_top RV hRV_cont)
  have hgrad_int : (∫⁻ s : ℝ,
        (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal
          (∑ i : Fin n, ∑ r : Fin d,
            (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ s)))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤ := by
    have hle : (∫⁻ s : ℝ,
          (∫⁻ z : Fin n → DataSpace d, ENNReal.ofReal
            (∑ i : Fin n, ∑ r : Fin d,
              (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => μ s)))
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal |RG s|
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [hgrad_inner_eq] with s hs
      rw [hs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (RG s))
    exact lt_of_le_of_lt hle (hcont_lintegral_lt_top RG hRG_cont)
  have hdiff := product_weak_equation_to_locally_lipschitz_a0514de2
    hn lam hlam0 hlam1 μ hμ ψ ψtilde hreg h1 hweak.2 F hF_lip hF_int
    hF2_meas hF2_int hgrad_meas hgrad_int
  have hderiv := hdiff.2
  have hcenterBase : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫ x : DataSpace d, ψ s x ∂(μ s)) = 0 := by
    by_cases hlampos : 0 < lam
    · have hrep : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          LocallyLipschitz (ψtilde s) ∧ ψ s =ᵐ[μ s] ψtilde s ∧
            Integrable (fun x : DataSpace d =>
              lam * (ψtilde s x) ^ 2 + (1 - lam) * gradSq (ψtilde s) x) (μ s) := by
        filter_upwards [hreg, hweak.1, MeasureTheory.ae_restrict_mem measurableSet_Icc]
          with s hrs hmem hsI
        have hprob := (hμ s hsI).1
        have hac := (hμ s hsI).2.1
        exact ⟨hrs.1, hrs.2, (hRepMemHK1 hprob hac hmem).2.2⟩
      have hmajor := h1.choose_spec.2.2.2
      exact hk_score_centering_with_energy_majorant_994d9a4b d lam hlampos hlam1 μ
        (fun t ht => ⟨(hμ t ht).1, (hμ t ht).2.2⟩) ψ ψtilde hrep h1.choose
        h1.choose_spec.1.aestronglyMeasurable h1.choose_spec.2.2.1
        (fun t ht => h1.choose_spec.2.1 t ht) hmajor hweak.2
    · have hlamzero : lam = 0 := le_antisymm (not_lt.mp hlampos) hlam0
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hsI
      have hprob := (hμ s hsI).1
      have hac := (hμ s hsI).2.1
      have hcoord : ∀ j : Fin p,
          Integrable (phi (theta + s • h) j) (μ s) ∧
            (∫ x : DataSpace d, phi (theta + s • h) j x ∂(μ s)) = 0 := by
        intro j
        have hmem := hHK.1 (theta + s • h) (hseg' s hsI) j
        have hspec := hRepMemHK1 hprob hac hmem
        have hcent := hHK.2.1 hlamzero (theta + s • h) (hseg' s hsI) j
        refine ⟨hcent.1.congr hspec.2.1.symm, ?_⟩
        rw [MeasureTheory.integral_congr_ae hspec.2.1]
        exact hcent.2
      unfold ψ
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_eq_zero ?_
        intro j hj
        rw [MeasureTheory.integral_const_mul, (hcoord j).2, mul_zero]
      · intro j hj
        exact (hcoord j).1.const_mul (h j)
  set M0 : ℝ := ∑ l : Fin p, a l * theta l
  set S : ℝ := ∑ l : Fin p, a l * h l
  have hM_eq : ∀ s : ℝ, M s = M0 + s * S := by
    intro s
    unfold M
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l hl
    ring
  have hMderiv : ∀ s : ℝ, HasDerivAt M S s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => M0 + u * S) S s := by
      have h := (hasDerivAt_const s M0).add ((hasDerivAt_id s).mul_const S)
      simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using h
    have hfun : M = fun u : ℝ => M0 + u * S := funext hM_eq
    simpa [hfun] using hlin
  have hS_eq : S = delta * (∑ l : Fin p, a l * b l) := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l hl
    simp [h, Pi.smul_apply, smul_eq_mul]
    ring
  have hderiv_eqS : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (1 - lam) *
          (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d =>
                  F (Function.update z i y)) (ψtilde s) (z i))
            ∂(Measure.pi (fun _ : Fin n => μ s))) +
        lam *
          (∫ z : Fin n → DataSpace d,
            F z * (∑ i : Fin n, ψ s (z i))
            ∂(Measure.pi (fun _ : Fin n => μ s))) = S := by
    filter_upwards [hderiv, MeasureTheory.ae_restrict_mem measurableSet_Ioo]
      with s hsD hsIoo
    have hG_M : HasDerivAt (fun u : ℝ => ∫ z : Fin n → DataSpace d, F z
        ∂(Measure.pi (fun _ : Fin n => μ u))) S s := by
      refine (hMderiv s).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hsIoo] with u hu
      exact hMean u (Set.Ioo_subset_Icc_self hu)
    exact hsD.unique hG_M
  have hleRestr : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
      volume.restrict (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl
  have hcenterIoo : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∫ x : DataSpace d, ψ s x ∂(μ s)) = 0 :=
    hcenterBase.filter_mono (MeasureTheory.ae_mono hleRestr)
  have hregIoo : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde s) ∧ ψ s =ᵐ[μ s] ψtilde s :=
    hreg.filter_mono (MeasureTheory.ae_mono hleRestr)
  have hsource_goal : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∫ z : Fin n → DataSpace d, F z * (∑ i : Fin n, ψ s (z i))
        ∂(Measure.pi (fun _ : Fin n => μ s))) =
      delta * (∫ z : Fin n → DataSpace d,
        (∑ l : Fin p, a l * (T z l - (theta + s • h) l)) *
          (∑ i : Fin n, ∑ k : Fin p, b k * phi (theta + s • h) k (z i))
        ∂(Measure.pi (fun _ : Fin n => μ s))) := by
    filter_upwards [hcenterIoo, hregIoo, MeasureTheory.ae_restrict_mem measurableSet_Ioo]
      with s hcenter hsreg hsIoo
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hsIoo
    have hprob := (hμ s hsI).1
    have hac := (hμ s hsI).2.1
    haveI : IsProbabilityMeasure (μ s) := hprob
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
    have hψ_ae : AEStronglyMeasurable (ψ s) (μ s) :=
      hsreg.1.continuous.aestronglyMeasurable.congr hsreg.2.symm
    have hψ2_int : Integrable (fun x : DataSpace d => (ψ s x) ^ 2) (μ s) := by
      have hsum : Integrable (fun x : DataSpace d =>
          ∑ j : Fin p, ∑ k : Fin p,
            h j * h k * (phi (theta + s • h) j x * phi (theta + s • h) k x)) (μ s) := by
        refine integrable_finset_sum Finset.univ ?_
        intro j hj
        refine integrable_finset_sum Finset.univ ?_
        intro k hk
        exact (hint1 (theta + s • h) (hseg' s hsI) j k).const_mul (h j * h k)
      refine hsum.congr ?_
      filter_upwards with x
      unfold ψ
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    have hψ_int : Integrable (ψ s) (μ s) := by
      have hbound : Integrable (fun x : DataSpace d => 1 + (ψ s x) ^ 2) (μ s) :=
        (integrable_const (1 : ℝ)).add hψ2_int
      refine hbound.mono' hψ_ae ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have hsq : |ψ s x| ^ 2 = (ψ s x) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|ψ s x| - 1), abs_nonneg (ψ s x), hsq]
    have hmap_eval : ∀ i : Fin n,
        Measure.map (Function.eval i) (Measure.pi (fun _ : Fin n => μ s)) = μ s := by
      intro i
      rw [Measure.pi_map_eval]
      simp
    have hψ_coord_int : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => ψ s (z i))
          (Measure.pi (fun _ : Fin n => μ s)) := by
      intro i
      haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ s)) := inferInstance
      have hgmap : Integrable (ψ s) (Measure.map (Function.eval i)
          (Measure.pi (fun _ : Fin n => μ s))) := by
        rwa [hmap_eval i]
      have hae_eval : AEMeasurable (Function.eval i)
          (Measure.pi (fun _ : Fin n => μ s)) := (measurable_pi_apply i).aemeasurable
      exact (MeasureTheory.integrable_map_measure hgmap.aestronglyMeasurable hae_eval).mp hgmap
    have hψ_coord_eq : ∀ i : Fin n,
        (∫ z : Fin n → DataSpace d, ψ s (z i)
          ∂(Measure.pi (fun _ : Fin n => μ s))) = 0 := by
      intro i
      have hgmap_ae : AEStronglyMeasurable (ψ s)
          (Measure.map (Function.eval i) (Measure.pi (fun _ : Fin n => μ s))) := by
        rw [hmap_eval i]
        exact hψ_int.aestronglyMeasurable
      have h := MeasureTheory.integral_map
        (μ := Measure.pi (fun _ : Fin n => μ s))
        (φ := Function.eval i) (f := ψ s)
        (measurable_pi_apply i).aemeasurable hgmap_ae
      rw [hmap_eval i] at h
      rw [← h]
      exact hcenter
    have hψ2_coord_int : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => (ψ s (z i)) ^ 2)
          (Measure.pi (fun _ : Fin n => μ s)) := by
      intro i
      have hgmap : Integrable (fun x => (ψ s x) ^ 2) (Measure.map (Function.eval i)
          (Measure.pi (fun _ : Fin n => μ s))) := by
        rwa [hmap_eval i]
      have hae_eval : AEMeasurable (Function.eval i)
          (Measure.pi (fun _ : Fin n => μ s)) := (measurable_pi_apply i).aemeasurable
      exact (MeasureTheory.integrable_map_measure hgmap.aestronglyMeasurable hae_eval).mp hgmap
    let J : (Fin n → DataSpace d) → ℝ := fun z => ∑ i : Fin n, ψ s (z i)
    have hJ_int : Integrable J (Measure.pi (fun _ : Fin n => μ s)) := by
      exact integrable_finset_sum Finset.univ (fun i _ => hψ_coord_int i)
    have hJ_ae : AEStronglyMeasurable J (Measure.pi (fun _ : Fin n => μ s)) :=
      hJ_int.aestronglyMeasurable
    have hJ_sq_int : Integrable (fun z : Fin n → DataSpace d => (J z) ^ 2)
        (Measure.pi (fun _ : Fin n => μ s)) := by
      have hsum_sq : Integrable (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, (ψ s (z i)) ^ 2) (Measure.pi (fun _ : Fin n => μ s)) :=
        integrable_finset_sum Finset.univ (fun i _ => hψ2_coord_int i)
      have hbound : Integrable (fun z : Fin n → DataSpace d =>
          (n : ℝ) * ∑ i : Fin n, (ψ s (z i)) ^ 2)
          (Measure.pi (fun _ : Fin n => μ s)) := hsum_sq.const_mul (n : ℝ)
      have hJ_sq_ae : AEStronglyMeasurable (fun z : Fin n → DataSpace d => (J z) ^ 2)
          (Measure.pi (fun _ : Fin n => μ s)) := by
        simpa [sq] using hJ_ae.mul hJ_ae
      refine hbound.mono' hJ_sq_ae ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (J z))]
      simpa [J, Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => ψ s (z i)))
    have hShift_ae : AEStronglyMeasurable (fun z : Fin n → DataSpace d => F z - M s)
        (Measure.pi (fun _ : Fin n => μ s)) :=
      (hF_lip.continuous.sub continuous_const).aestronglyMeasurable
    have hShiftJ_int : Integrable (fun z : Fin n → DataSpace d => (F z - M s) * J z)
        (Measure.pi (fun _ : Fin n => μ s)) := by
      have hbound := (hCentered_int s hsI |>.add hJ_sq_int).const_mul ((1 : ℝ) / 2)
      have hmeas : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d => (F z - M s) * J z)
          (Measure.pi (fun _ : Fin n => μ s)) := hShift_ae.mul hJ_ae
      refine hbound.mono' hmeas ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : 0 ≤ (|F z - M s| - |J z|) ^ 2 := sq_nonneg _
      have h2 : |F z - M s| ^ 2 = (F z - M s) ^ 2 := sq_abs _
      have h3 : |J z| ^ 2 = (J z) ^ 2 := sq_abs _
      have hsq_sum : 2 * (|F z - M s| * |J z|) ≤
          (F z - M s) ^ 2 + (J z) ^ 2 := by
        nlinarith
      show |F z - M s| * |J z| ≤
        ((1 : ℝ) / 2) * ((F z - M s) ^ 2 + (J z) ^ 2)
      linarith [hsq_sum]
    have hIntJ : (∫ z : Fin n → DataSpace d, J z
        ∂(Measure.pi (fun _ : Fin n => μ s))) = 0 := by
      dsimp [J]
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_eq_zero ?_
        intro i hi
        exact hψ_coord_eq i
      · intro i hi
        exact hψ_coord_int i
    have hsource_shift :
        (∫ z : Fin n → DataSpace d, F z * J z
          ∂(Measure.pi (fun _ : Fin n => μ s))) =
        ∫ z : Fin n → DataSpace d, (F z - M s) * J z
          ∂(Measure.pi (fun _ : Fin n => μ s)) := by
      have hConstJ : Integrable (fun z : Fin n → DataSpace d => M s * J z)
          (Measure.pi (fun _ : Fin n => μ s)) := hJ_int.const_mul (M s)
      have hdecomp : (fun z : Fin n → DataSpace d => F z * J z) =
          fun z => (F z - M s) * J z + M s * J z := by
        funext z
        ring
      rw [hdecomp]
      rw [MeasureTheory.integral_add hShiftJ_int hConstJ]
      rw [MeasureTheory.integral_const_mul, hIntJ, mul_zero, add_zero]
    have hpoint : ∀ z : Fin n → DataSpace d,
        (F z - M s) * J z =
          delta * ((∑ l : Fin p, a l * (T z l - (theta + s • h) l)) *
            (∑ i : Fin n, ∑ k : Fin p,
              b k * phi (theta + s • h) k (z i))) := by
      intro z
      have hJ_delta : J z = delta *
          (∑ i : Fin n, ∑ k : Fin p,
            b k * phi (theta + s • h) k (z i)) := by
        dsimp [J, ψ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        simp [h, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hJ_delta, hCentered_eq s z]
      ring
    have hint_eq := MeasureTheory.integral_congr_ae
      (μ := Measure.pi (fun _ : Fin n => μ s))
      (Filter.Eventually.of_forall (fun z : Fin n → DataSpace d => hpoint z))
    calc
      (∫ z : Fin n → DataSpace d, F z * J z
          ∂(Measure.pi (fun _ : Fin n => μ s))) =
          ∫ z : Fin n → DataSpace d, (F z - M s) * J z
            ∂(Measure.pi (fun _ : Fin n => μ s)) := hsource_shift
      _ = ∫ z : Fin n → DataSpace d,
            delta * ((∑ l : Fin p, a l * (T z l - (theta + s • h) l)) *
              (∑ i : Fin n, ∑ k : Fin p,
                b k * phi (theta + s • h) k (z i)))
            ∂(Measure.pi (fun _ : Fin n => μ s)) := hint_eq
      _ = delta * (∫ z : Fin n → DataSpace d,
            (∑ l : Fin p, a l * (T z l - (theta + s • h) l)) *
              (∑ i : Fin n, ∑ k : Fin p,
                b k * phi (theta + s • h) k (z i))
            ∂(Measure.pi (fun _ : Fin n => μ s))) :=
          MeasureTheory.integral_const_mul _ _
  have hgrad_goal : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∫ z : Fin n → DataSpace d,
        (∑ i : Fin n,
          gradInner (fun y : DataSpace d => F (Function.update z i y))
            (ψtilde s) (z i))
        ∂(Measure.pi (fun _ : Fin n => μ s))) =
      delta * (∫ z : Fin n → DataSpace d,
        (∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
          a l * b k * partialJac T i z l r *
            pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r)
        ∂(Measure.pi (fun _ : Fin n => μ s))) := by
    filter_upwards [hregIoo, MeasureTheory.ae_restrict_mem measurableSet_Ioo]
      with s hsreg hsIoo
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hsIoo
    have hprob := (hμ s hsI).1
    have hac := (hμ s hsI).2.1
    have hrep_lip : ∀ k : Fin p,
        LocallyLipschitz (hkRep (μ s) (phi (theta + s • h) k)) := by
      intro k
      exact (hRepMemHK1 hprob hac (hHK.1 (theta + s • h) (hseg' s hsI) k)).1
    let comb : DataSpace d → ℝ := fun x =>
      ∑ k : Fin p, h k * hkRep (μ s) (phi (theta + s • h) k) x
    have hcomb_lip : LocallyLipschitz comb := by
      simpa [comb] using hCombLip (fun k => hkRep (μ s) (phi (theta + s • h) k)) hrep_lip
    have hall_rep : ∀ᵐ x ∂(μ s), ∀ k : Fin p,
        phi (theta + s • h) k x = hkRep (μ s) (phi (theta + s • h) k) x := by
      rw [Filter.eventually_all]
      intro k
      exact (hRepMemHK1 hprob hac (hHK.1 (theta + s • h) (hseg' s hsI) k)).2.1
    have hcomb_ae : comb =ᵐ[μ s] ψ s := by
      filter_upwards [hall_rep] with x hx
      simp [comb, ψ, hx]
    have hψcomb : ψtilde s =ᵐ[μ s] comb :=
      hsreg.2.symm.trans hcomb_ae.symm
    have hder_ψcomb := locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f
      d (μ s) hprob hac (ψtilde s) comb hsreg.1 hcomb_lip hψcomb
    have hrj_deriv : ∀ j : Fin p,
        ∀ᵐ x ∂(μ s), ∀ a : Fin d,
          HasDerivAt
            (fun t : ℝ =>
              hkRep (μ s) (phi (theta + s • h) j)
                (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
            (pderiv (hkRep (μ s) (phi (theta + s • h) j)) x a) 0 := by
      intro j
      have hself := locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f
        d (μ s) hprob hac
        (hkRep (μ s) (phi (theta + s • h) j))
        (hkRep (μ s) (phi (theta + s • h) j))
        (hrep_lip j) (hrep_lip j) Filter.EventuallyEq.rfl
      filter_upwards [hself] with x hx a
      exact (hx a).1
    have hrj_all : ∀ᵐ x ∂(μ s), ∀ j : Fin p, ∀ a : Fin d,
        HasDerivAt
          (fun t : ℝ =>
            hkRep (μ s) (phi (theta + s • h) j)
              (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
          (pderiv (hkRep (μ s) (phi (theta + s • h) j)) x a) 0 := by
      rw [Filter.eventually_all]
      exact hrj_deriv
    have hψder_coord : ∀ᵐ x ∂(μ s), ∀ a : Fin d,
        pderiv (ψtilde s) x a =
          ∑ k : Fin p, h k *
            pderiv (hkRep (μ s) (phi (theta + s • h) k)) x a := by
      filter_upwards [hder_ψcomb, hrj_all] with x hdx hjs
      intro a
      let e : DataSpace d := (Pi.single a (1 : ℝ) : DataSpace d)
      have hsum : HasDerivAt
          (fun t : ℝ => ∑ k : Fin p,
            h k * hkRep (μ s) (phi (theta + s • h) k) (x + t • e))
          (∑ k : Fin p, h k *
            pderiv (hkRep (μ s) (phi (theta + s • h) k)) x a) 0 := by
        apply HasDerivAt.fun_sum
        intro k _
        exact HasDerivAt.const_mul (h k) (hjs k a)
      have hcomb_der : HasDerivAt (fun t : ℝ => comb (x + t • e))
          (pderiv (ψtilde s) x a) 0 := by
        have hEq : pderiv comb x a = pderiv (ψtilde s) x a := (hdx a).2.2.symm
        simpa [hEq] using (hdx a).2.1
      exact hcomb_der.unique hsum
    have hψder_prod :
        (fun (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d) =>
          pderiv (ψtilde s) (z i) a) =ᵐ[Measure.pi (fun _ : Fin n => μ s)]
        (fun (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d) =>
          ∑ k : Fin p, h k *
            pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) a) := by
      refine MeasureTheory.Measure.ae_eq_pi (μ := fun _ : Fin n => μ s)
        (f := fun (_ : Fin n) (x : DataSpace d) (a : Fin d) =>
          pderiv (ψtilde s) x a)
        (f' := fun (_ : Fin n) (x : DataSpace d) (a : Fin d) =>
          ∑ k : Fin p, h k *
            pderiv (hkRep (μ s) (phi (theta + s • h) k)) x a) ?_
      intro i
      filter_upwards [hψder_coord] with x hx
      funext a
      exact hx a
    have hFsec := (product_section_pderiv_linear_combination_ae_9d7b9fff
      d p n (μ s) ⟨hprob, hac⟩ T hT.1 a).2
    have hgrad_integrand_ae :
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde s) (z i))
        =ᵐ[Measure.pi (fun _ : Fin n => μ s)]
        (fun z : Fin n → DataSpace d =>
          delta * (∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
            a l * b k * partialJac T i z l r *
              pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r)) := by
      filter_upwards [hFsec, hψder_prod] with z hFz hψz
      have hterm : ∀ i : Fin n,
          (∑ r : Fin d,
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r *
              pderiv (ψtilde s) (z i) r) =
          delta * (∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
            a l * b k * partialJac T i z l r *
              pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
        intro i
        calc
          (∑ r : Fin d,
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r *
              pderiv (ψtilde s) (z i) r) =
              ∑ r : Fin d, (∑ l : Fin p,
                a l * partialJac T i z l r) *
                (∑ k : Fin p, h k *
                  pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
            refine Finset.sum_congr rfl ?_
            intro r hr
            change pderiv (fun y : DataSpace d =>
                ∑ l : Fin p, a l * T (Function.update z i y) l) (z i) r *
              pderiv (ψtilde s) (z i) r =
              (∑ l : Fin p, a l * partialJac T i z l r) *
                (∑ k : Fin p, h k *
                  pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r)
            rw [hFz i r, congr_fun (congr_fun hψz i) r]
            simp only [partialJac]
          _ = ∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
              (a l * partialJac T i z l r) *
                (h k *
                  pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
            refine Finset.sum_congr rfl ?_
            intro r hr
            rw [Finset.sum_mul_sum]
          _ = ∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
              delta * (a l * b k * partialJac T i z l r *
                pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
            refine Finset.sum_congr rfl ?_
            intro r hr
            refine Finset.sum_congr rfl ?_
            intro l hl
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hhk : h k = delta * b k := by
              simp [h, Pi.smul_apply, smul_eq_mul]
            rw [hhk]
            ring
          _ = delta * (∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
              a l * b k * partialJac T i z l r *
                pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
            simp_rw [← Finset.mul_sum]
          _ = delta * (∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
              a l * b k * partialJac T i z l r *
                pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
            congr 1
            calc
              (∑ r : Fin d, ∑ l : Fin p, ∑ k : Fin p,
                a l * b k * partialJac T i z l r *
                  pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) =
                  ∑ l : Fin p, ∑ r : Fin d, ∑ k : Fin p,
                    a l * b k * partialJac T i z l r *
                      pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r :=
                Finset.sum_comm
              _ = ∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
                    a l * b k * partialJac T i z l r *
                      pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r := by
                refine Finset.sum_congr rfl ?_
                intro l hl
                rw [Finset.sum_comm]
      simp only [gradInner]
      calc
        (∑ i : Fin n, ∑ r : Fin d,
          pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) r *
            pderiv (ψtilde s) (z i) r) =
            ∑ i : Fin n, delta * (∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
              a l * b k * partialJac T i z l r *
                pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hterm i
        _ = delta * (∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
              a l * b k * partialJac T i z l r *
                pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r) := by
          simp_rw [← Finset.mul_sum]
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae
      (μ := Measure.pi (fun _ : Fin n => μ s))
      hgrad_integrand_ae
  filter_upwards [hderiv_eqS, hsource_goal, hgrad_goal,
    MeasureTheory.ae_restrict_mem measurableSet_Ioo]
    with s hd hsrc hgra hsIoo
  let Isrc : ℝ := ∫ z : Fin n → DataSpace d,
    (∑ l : Fin p, a l * (T z l - (theta + s • h) l)) *
      (∑ i : Fin n, ∑ k : Fin p, b k * phi (theta + s • h) k (z i))
    ∂(Measure.pi (fun _ : Fin n => μ s))
  let Ijac : ℝ := ∫ z : Fin n → DataSpace d,
    (∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ r : Fin d,
      a l * b k * partialJac T i z l r *
        pderiv (hkRep (μ s) (phi (theta + s • h) k)) (z i) r)
    ∂(Measure.pi (fun _ : Fin n => μ s))
  have hgra' : (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n,
        gradInner (fun y : DataSpace d => F (Function.update z i y))
          (ψtilde s) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ s))) = delta * Ijac := by
    exact hgra
  have hEq : delta * (∑ l : Fin p, a l * b l) =
      (1 - lam) * (delta * Ijac) + lam * (delta * Isrc) := by
    calc
      delta * (∑ l : Fin p, a l * b l) = S := hS_eq.symm
      _ = (1 - lam) *
            (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde s) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ s))) +
          lam * (∫ z : Fin n → DataSpace d,
            F z * (∑ i : Fin n, ψ s (z i))
            ∂(Measure.pi (fun _ : Fin n => μ s))) := hd.symm
      _ = (1 - lam) * (delta * Ijac) + lam * (delta * Isrc) := by
        rw [hgra', hsrc]
  have hEq2 : delta * (∑ l : Fin p, a l * b l) =
      delta * (lam * Isrc + (1 - lam) * Ijac) := by
    rw [hEq]
    ring
  have hgoal : (∑ l : Fin p, a l * b l) = lam * Isrc + (1 - lam) * Ijac :=
    mul_left_cancel₀ (ne_of_gt hdelta) hEq2
  simpa [Isrc, Ijac, prodMeasure, μ, h] using hgoal
  /- @proof-region region.target-node.session.c1ab8536265f7c0a end -/

end Statlib.Imported

