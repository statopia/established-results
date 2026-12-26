import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem bounded_mask_path_regularity_72a32f21 : ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n m : ℕ) (eta : Fin n → S → (Fin m → ℝ)) (delta : ℝ)
    (hdelta : 0 ≤ delta) (heta : ∀ i : Fin n, Measurable (eta i))
    (hbound : ∀ i : Fin n, ∀ᵐ omega : S ∂μ, ‖eta i omega‖ ≤ delta)
    (d : Fin m → ℝ) (B : ℝ) (hB : 0 < B)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ((Set.Icc (0 : ℝ) B)ᶜ) = 0)
    (b c : ℝ) (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ (1 : ℝ) / 2),
    let amplitude (t : ℝ) : ℝ := 1 + t
    let retention (t : ℝ) : ℝ := (1 - t) / (amplitude t) ^ (2 : ℕ)
    let M (t : ℝ) (J : Finset (Fin n)) (omega : S) : Fin m → ℝ :=
      amplitude t • (∑ i ∈ J, eta i omega)
    let X (t : ℝ) (J : Finset (Fin n)) (pair : S × ℝ) : Fin m → ℝ :=
      M t J pair.1 - d - pair.2 • (1 : Fin m → ℝ)
    let L (t : ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) : ℝ :=
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i : Fin n, if i ∈ J then retention t else 1 - retention t) *
          (∫ pair : S × ℝ, f (M t J pair.1) (X t J pair) ∂(μ.prod ν))
    (∀ w : ℝ × (Fin m → ℝ) → ℝ,
      ContinuousOn w (Set.prod (Set.Icc b c) Set.univ) →
      ContDiffOn ℝ 1 w (Set.prod (Set.Ioo b c) Set.univ) →
      let F : ℝ → ℝ := fun t => L t (fun _ x => w (t, x))
      ContinuousOn F (Set.Icc b c) ∧ ContDiffOn ℝ 1 F (Set.Ioo b c)) ∧
    (∀ t : ℝ, t ∈ Set.Icc b c → ∀ (J : Finset (Fin n)) (g : (Fin m → ℝ) → ℝ),
      Continuous g → Integrable (fun pair : S × ℝ => g (X t J pair)) (μ.prod ν)) := by
  /- @proof-region region.target-node.session.e1fe9c0f06f23968 begin -/
  intro S _ μ _ n m eta delta hdelta heta hbound d B hB ν _ hν b c hb hbc hc
  dsimp only
  let E := Fin m → ℝ
  let V (J : Finset (Fin n)) (p : S × ℝ) : E × ℝ := (∑ i ∈ J, eta i p.1, p.2)
  let K : Set (E × ℝ) := (Metric.closedBall 0 ((n : ℝ) * delta)).prod (Set.Icc 0 B)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hVK (J : Finset (Fin n)) : ∀ᵐ p ∂μ.prod ν, V J p ∈ K := by
    have hv : ∀ᵐ p ∂μ.prod ν, ∀ i, ‖eta i p.1‖ ≤ delta :=
      Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hbound)
    have hz : ∀ᵐ p ∂μ.prod ν, p.2 ∈ Set.Icc 0 B :=
      Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hν)
    filter_upwards [hv, hz] with p hp hzp
    refine ⟨?_, hzp⟩
    change dist (∑ i ∈ J, eta i p.1) 0 ≤ (n : ℝ) * delta
    rw [dist_zero_right]
    calc
      ‖∑ i ∈ J, eta i p.1‖ ≤ ∑ i ∈ J, ‖eta i p.1‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ J, delta := Finset.sum_le_sum (fun i _ => hp i)
      _ = (J.card : ℝ) * delta := by simp
      _ ≤ (n : ℝ) * delta := by
        apply mul_le_mul_of_nonneg_right _ hdelta
        exact_mod_cast (show J.card ≤ n by simpa using Finset.card_le_univ J)
  have hVm (J : Finset (Fin n)) : Measurable (V J) := by
    refine Measurable.prodMk ?_ measurable_snd
    change Measurable (fun p : S × ℝ => ∑ i ∈ J, eta i p.1)
    fun_prop (disch := exact heta _)
  let A (q : ℝ × (E × ℝ)) : ℝ × E :=
    (q.1, (1 + q.1) • q.2.1 - d - q.2.2 • (1 : E))
  have hA : ContDiff ℝ 1 A := by unfold A E; fun_prop
  have hInt (J : Finset (Fin n)) (f : E × ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun p => f (V J p)) (μ.prod ν) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine (integrable_const C).mono' (hf.measurable.comp (hVm J)).aestronglyMeasurable ?_
    filter_upwards [hVK J] with p hp
    exact hC _ hp
  constructor
  · classical
    intro w hw hwd
    let Q (s : Set ℝ) : Set (ℝ × (E × ℝ)) := s.prod Set.univ
    let H : ℝ × (E × ℝ) → ℝ := fun q => w (A q)
    have hHc : ContinuousOn H (Q (Set.Icc b c)) :=
      hw.comp hA.continuous.continuousOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have hHd : ContDiffOn ℝ 1 H (Q (Set.Ioo b c)) :=
      hwd.comp hA.contDiffOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have hQo : IsOpen (Q (Set.Ioo b c)) := isOpen_Ioo.prod isOpen_univ
    have hMeas (U : ℝ × (E × ℝ) → ℝ) (t : ℝ) (J : Finset (Fin n))
        (hu : ContinuousOn (fun y => U (t, y)) K) :
        AEStronglyMeasurable (fun p => U (t, V J p)) (μ.prod ν) := by
      have hm := hu.measurable_piecewise (continuous_const.continuousOn (s := Kᶜ))
        hK.isClosed.measurableSet (g := fun _ => (0 : ℝ))
      refine (hm.comp (hVm J)).aestronglyMeasurable.congr ?_
      filter_upwards [hVK J] with p hp
      simp [Set.piecewise, hp]
    have hSlices (U : ℝ × (E × ℝ) → ℝ) (s : Set ℝ) (hu : ContinuousOn U (Q s))
        (t : ℝ) (ht : t ∈ s) : ContinuousOn (fun y => U (t, y)) K := by
      exact hu.comp (by fun_prop) (fun y _ => ⟨ht, Set.mem_univ y⟩)
    have hIntegral (U : ℝ × (E × ℝ) → ℝ) (s T : Set ℝ) (hT : IsCompact T)
        (hTs : T ⊆ s) (hu : ContinuousOn U (Q s)) (J : Finset (Fin n)) :
        ContinuousOn (fun t => ∫ p, U (t, V J p) ∂μ.prod ν) T := by
      obtain ⟨C, hC⟩ := (hT.prod hK).exists_bound_of_continuousOn
        (hu.mono (fun q hq => ⟨hTs hq.1, Set.mem_univ _⟩))
      intro t ht
      apply continuousWithinAt_of_dominated (bound := fun _ => C)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact hMeas U r J (hSlices U s hu r (hTs hr))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        filter_upwards [hVK J] with p hp
        exact hC (r, V J p) ⟨hr, hp⟩
      · exact integrable_const C
      · exact Filter.Eventually.of_forall (fun p =>
          (hu.comp (by fun_prop) (fun r hr => ⟨hTs hr, Set.mem_univ (V J p)⟩)) t ht)
    have hClosed (J : Finset (Fin n)) :=
      hIntegral H (Set.Icc b c) (Set.Icc b c) isCompact_Icc (fun _ h => h) hHc J
    let D : ℝ × (E × ℝ) → ℝ := fun q => fderiv ℝ H q (1, 0)
    have hDc : ContinuousOn D (Q (Set.Ioo b c)) :=
      (hHd.fderiv_of_isOpen (m := 0) hQo (by simp)).continuousOn.clm_apply
        continuous_const.continuousOn
    have hD (t : ℝ) (ht : t ∈ Set.Ioo b c) (y : E × ℝ) :
        HasDerivAt (fun r => H (r, y)) (D (t, y)) t := by
      have hd := (hHd.differentiableOn (by simp)).differentiableAt
        (hQo.mem_nhds (show (t, y) ∈ Q (Set.Ioo b c) from ⟨ht, Set.mem_univ _⟩))
      exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have hLocal (t : ℝ) (ht : t ∈ Set.Ioo b c) :
        ∃ l r : ℝ, t ∈ Set.Ioo l r ∧ Set.Icc l r ⊆ Set.Ioo b c := by
      refine ⟨(b + t) / 2, (t + c) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      intro x hx
      exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
    let I (J : Finset (Fin n)) (t : ℝ) := ∫ p, H (t, V J p) ∂μ.prod ν
    let I' (J : Finset (Fin n)) (t : ℝ) := ∫ p, D (t, V J p) ∂μ.prod ν
    have hI' (J : Finset (Fin n)) (t : ℝ) (ht : t ∈ Set.Ioo b c) :
        HasDerivAt (I J) (I' J t) t := by
      obtain ⟨l, r, hlr, hrange⟩ := hLocal t ht
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
        (hDc.mono (fun q hq => ⟨hrange (show q.1 ∈ Set.Icc l r from hq.1), Set.mem_univ _⟩))
      have hnb := Icc_mem_nhds hlr.1 hlr.2
      have hm (x : ℝ) (hx : x ∈ Set.Ioo b c) :=
        hMeas H x J (hSlices H _ hHc x (Set.Ioo_subset_Icc_self hx))
      have hIt : Integrable (fun p => H (t, V J p)) (μ.prod ν) := by
        obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
          (hSlices H _ hHc t (Set.Ioo_subset_Icc_self ht))
        refine (integrable_const C₀).mono' (hm t ht) ?_
        filter_upwards [hVK J] with p hp
        exact hC₀ _ hp
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x p => H (x, V J p)) (F' := fun x p => D (x, V J p))
        (s := Set.Icc l r) (bound := fun _ => C) hnb ?_ hIt
        (hMeas D t J (hSlices D _ hDc t ht)) ?_ (integrable_const C) ?_).2
      · filter_upwards [hnb] with x hx
        exact hm x (hrange hx)
      · filter_upwards [hVK J] with p hp x hx
        exact hC (x, V J p) ⟨hx, hp⟩
      · exact Filter.Eventually.of_forall (fun p x hx => hD x (hrange hx) (V J p))
    have hI'c (J : Finset (Fin n)) : ContinuousOn (I' J) (Set.Ioo b c) := by
      intro t ht
      obtain ⟨l, r, hlr, hrange⟩ := hLocal t ht
      exact ((hIntegral D _ _ isCompact_Icc hrange hDc J) t
          (Set.Ioo_subset_Icc_self hlr)).continuousAt (Icc_mem_nhds hlr.1 hlr.2)
        |>.continuousWithinAt
    have hOpen (J : Finset (Fin n)) : ContDiffOn ℝ 1 (I J) (Set.Ioo b c) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo, contDiffOn_zero]
      refine ⟨fun t ht => (hI' J t ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (hI'c J).congr (fun t ht => (hI' J t ht).deriv)
    let ρ (t : ℝ) := (1 - t) / (1 + t) ^ (2 : ℕ)
    have hρ : ContDiffOn ℝ 1 ρ (Set.Icc b c) := by
      have hn : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := by fun_prop
      have hd : ContDiff ℝ 1 (fun t : ℝ => (1 + t) ^ (2 : ℕ)) := by fun_prop
      refine hn.contDiffOn.div hd.contDiffOn ?_
      intro t ht
      have ht0 : 0 ≤ t := hb.trans ht.1
      positivity
    let W (J : Finset (Fin n)) (t : ℝ) := ∏ i : Fin n, if i ∈ J then ρ t else 1 - ρ t
    have hW (J : Finset (Fin n)) : ContDiffOn ℝ 1 (W J) (Set.Icc b c) := by
      have hf (i : Fin n) : ContDiffOn ℝ 1
          (fun t => if i ∈ J then ρ t else 1 - ρ t) (Set.Icc b c) := by
        by_cases hi : i ∈ J
        · simpa only [if_pos hi] using hρ
        · have h1 : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (Set.Icc b c) := by fun_prop
          simpa only [if_neg hi] using h1.sub hρ
      have hp (s : Finset (Fin n)) : ContDiffOn ℝ 1
          (fun t => ∏ i ∈ s, if i ∈ J then ρ t else 1 - ρ t) (Set.Icc b c) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; fun_prop
        | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih
      exact hp Finset.univ
    let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
    change ContinuousOn (fun t => ∑ J ∈ P, W J t * I J t) (Set.Icc b c) ∧
      ContDiffOn ℝ 1 (fun t => ∑ J ∈ P, W J t * I J t) (Set.Ioo b c)
    constructor
    · have hsum (s : Finset (Finset (Fin n))) :
          ContinuousOn (fun t => ∑ J ∈ s, W J t * I J t) (Set.Icc b c) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; fun_prop
        | insert J s hJ ih =>
          simpa only [Finset.sum_insert hJ] using ((hW J).continuousOn.mul (hClosed J)).add ih
      exact hsum P
    · exact ContDiffOn.sum (fun J _ => ((hW J).mono Set.Ioo_subset_Icc_self).mul (hOpen J))
  · intro t ht J g hg
    exact hInt J (fun y => g (A (t, y)).2) (by
      apply hg.comp
      have h := hA.continuous
      fun_prop)
  /- @proof-region region.target-node.session.e1fe9c0f06f23968 end -/

end Statlib.Imported

