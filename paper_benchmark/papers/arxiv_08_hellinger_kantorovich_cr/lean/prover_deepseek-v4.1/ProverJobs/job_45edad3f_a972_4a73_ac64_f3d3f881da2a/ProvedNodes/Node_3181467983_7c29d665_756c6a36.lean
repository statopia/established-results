import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1425924463_f420745d_c296c812
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_248186132_79481039_da5aec5c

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
theorem reparametrized_weak_moment_identity_7c29d665 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : ℝ → Measure (Fin n → DataSpace d))
    (hν : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (ν u))
    (Ψ : ℝ → (Fin n → DataSpace d) → ℝ)
    (V : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (h : ℝ → ℝ)
    (hweak : ∀ f : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
      AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ z, f z ∂(ν u)) 0 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(ν u'))
          ((1 - lam) * (∫ z,
              (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * V u z i a) ∂(ν u)) +
            lam * (∫ z, f z * Ψ u z ∂(ν u))) u)
    (henergy : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ z, ENNReal.ofReal
          (lam * (Ψ u z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(ν u))
        ≤ ENNReal.ofReal ((h u) ^ 2))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (τ c : ℝ → ℝ)
    (hτ_image : τ '' Set.Icc (0 : ℝ) 1 = Set.Icc s t)
    (hτ0 : τ 0 = s) (hτ1 : τ 1 = t)
    (hτ_lip : ∃ K : ℝ, 0 ≤ K ∧
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
        |τ r₁ - τ r₂| ≤ K * |r₁ - r₂|)
    (hc_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c r)
    (hτ_deriv : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt τ (c r) r)
    (hτ_null : ∀ N : Set ℝ, volume N = 0 →
      volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ τ r ∈ N} = 0), let M : ℝ → Measure (Fin n → DataSpace d) := fun r => ν (τ r)
      let ξ : ℝ → (Fin n → DataSpace d) → ℝ := fun r z => c r * Ψ (τ r) z
      let v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d) :=
        fun r z i a => c r * V (τ r) z i a
      ∀ f : (Fin n → DataSpace d) → ℝ,
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
          AbsolutelyContinuousOnInterval (fun r : ℝ => ∫ z, f z ∂(M r)) 0 1 ∧
          ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            HasDerivAt (fun r' : ℝ => ∫ z, f z ∂(M r'))
              ((1 - lam) * (∫ z,
                  (∑ i : Fin n, ∑ a : Fin d,
                    fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ)) * v r z i a) ∂(M r)) +
                lam * (∫ z, f z * ξ r z ∂(M r))) r := by
  /- @proof-region region.target-node.session.93db547712868c61 begin -/
  classical
  intro d n hn lam hlam0 hlam1 ν hν Ψ V h hweak henergy s t hs hst ht τ c
    hτ_image hτ0 hτ1 hτ_lip hc_pos hτ_deriv hτ_null M ξ v f hf
  have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs ht
  have hτ_mem : ∀ r ∈ Set.Icc (0 : ℝ) 1, τ r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    have hrt : τ r ∈ Set.Icc s t := by
      rw [← hτ_image]
      exact ⟨r, hr, rfl⟩
    exact hsub hrt
  rcases hτ_lip with ⟨K, hK0, hKbound⟩
  have hτ_lip_uIcc : LipschitzOnWith (Real.toNNReal K) τ (Set.uIcc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    rw [Real.coe_toNNReal K hK0]
    exact hKbound x hx y hy
  have hτ_AC : AbsolutelyContinuousOnInterval τ 0 1 :=
    hτ_lip_uIcc.absolutelyContinuousOnInterval
  have hτ_mono : MonotoneOn τ (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact lipschitz_positive_ae_deriv_monotone_79481039
      τ c K hK0 hKbound hc_pos hτ_deriv x hx y hy hxy
  have hτ_min : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 → min (τ x) (τ y) = τ (min x y) := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have hτxy := hτ_mono hx hy hxy
      rw [min_eq_left hxy, min_eq_left hτxy]
    · have hτyx := hτ_mono hy hx hyx
      rw [min_eq_right hyx, min_eq_right hτyx]
  have hτ_max : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 → max (τ x) (τ y) = τ (max x y) := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have hτxy := hτ_mono hx hy hxy
      rw [max_eq_right hxy, max_eq_right hτxy]
    · have hτyx := hτ_mono hy hx hyx
      rw [max_eq_left hyx, max_eq_left hτyx]
  have hmin_mem : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 → min x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y hx hy
    exact ⟨le_min hx.1 hy.1, min_le_iff.mpr (Or.inl hx.2)⟩
  have hmax_mem : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 → max x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y hx hy
    exact ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩
  constructor
  · rcases hweak f hf with ⟨hACf, _⟩
    rw [absolutelyContinuousOnInterval_iff] at hACf ⊢
    intro ε hε
    rcases hACf ε hε with ⟨δ, hδpos, hδ⟩
    have hden : 0 < K + 1 := by linarith
    refine ⟨δ / (K + 1), div_pos hδpos hden, ?_⟩
    intro E hE hlen
    have hEnds : ∀ i ∈ Finset.range E.1,
        (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      have hEi := hE.1 i hi
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hEi
    let E' : ℕ × (ℕ → ℝ × ℝ) :=
      (E.1, fun i => (τ (E.2 i).1, τ (E.2 i).2))
    have hE'mem : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (0 : ℝ) 1 := by
      have hIoc_minmax : ∀ x y : ℝ,
          Set.uIoc x y = Set.Ioc (min x y) (max x y) := by
        intro x y
        rcases le_total x y with hxy | hyx
        · rw [Set.uIoc_of_le hxy, min_eq_left hxy, max_eq_right hxy]
        · rw [Set.uIoc_of_ge hyx, min_eq_right hyx, max_eq_left hyx]
      constructor
      · intro i hi
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ⟨hτ_mem _ (hEnds i hi).1, hτ_mem _ (hEnds i hi).2⟩
      · rw [Set.pairwiseDisjoint_iff]
        intro i hi j hj hne
        by_contra hij
        have hi_ends := hEnds i hi
        have hj_ends := hEnds j hj
        have hsource_not : ¬ (Set.uIoc (E.2 i).1 (E.2 i).2 ∩
            Set.uIoc (E.2 j).1 (E.2 j).2).Nonempty := by
          intro hx
          exact hij ((Set.pairwiseDisjoint_iff.mp hE.2) hi hj hx)
        have hsource_disj : Disjoint
            (Set.uIoc (E.2 i).1 (E.2 i).2)
            (Set.uIoc (E.2 j).1 (E.2 j).2) := by
          rw [Set.disjoint_iff_inter_eq_empty]
          ext x
          constructor
          · intro hx
            exact (hsource_not ⟨x, hx⟩).elim
          · intro hx
            exact hx.elim
        have hsource_Ioc : Disjoint
            (Set.Ioc (min (E.2 i).1 (E.2 i).2) (max (E.2 i).1 (E.2 i).2))
            (Set.Ioc (min (E.2 j).1 (E.2 j).2) (max (E.2 j).1 (E.2 j).2)) := by
          simpa only [hIoc_minmax] using hsource_disj
        have hineq := Set.Ioc_disjoint_Ioc.mp hsource_Ioc
        have hmax_i : max (E.2 i).1 (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 :=
          hmax_mem hi_ends.1 hi_ends.2
        have hmax_j : max (E.2 j).1 (E.2 j).2 ∈ Set.Icc (0 : ℝ) 1 :=
          hmax_mem hj_ends.1 hj_ends.2
        have hmin_i : min (E.2 i).1 (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 :=
          hmin_mem hi_ends.1 hi_ends.2
        have hmin_j : min (E.2 j).1 (E.2 j).2 ∈ Set.Icc (0 : ℝ) 1 :=
          hmin_mem hj_ends.1 hj_ends.2
        have hτineq :
            τ (min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2))
              ≤ τ (max (min (E.2 i).1 (E.2 i).2) (min (E.2 j).1 (E.2 j).2)) := by
          exact hτ_mono (hmin_mem hmax_i hmax_j) (hmax_mem hmin_i hmin_j) hineq
        have hupper_i : max (τ (E.2 i).1) (τ (E.2 i).2) =
            τ (max (E.2 i).1 (E.2 i).2) := hτ_max hi_ends.1 hi_ends.2
        have hupper_j : max (τ (E.2 j).1) (τ (E.2 j).2) =
            τ (max (E.2 j).1 (E.2 j).2) := hτ_max hj_ends.1 hj_ends.2
        have hlower_i : min (τ (E.2 i).1) (τ (E.2 i).2) =
            τ (min (E.2 i).1 (E.2 i).2) := hτ_min hi_ends.1 hi_ends.2
        have hlower_j : min (τ (E.2 j).1) (τ (E.2 j).2) =
            τ (min (E.2 j).1 (E.2 j).2) := hτ_min hj_ends.1 hj_ends.2
        have hmapped_Ioc : Disjoint
            (Set.Ioc (min (τ (E.2 i).1) (τ (E.2 i).2))
              (max (τ (E.2 i).1) (τ (E.2 i).2)))
            (Set.Ioc (min (τ (E.2 j).1) (τ (E.2 j).2))
              (max (τ (E.2 j).1) (τ (E.2 j).2))) := by
          apply Set.Ioc_disjoint_Ioc.mpr
          rw [hupper_i, hupper_j, hlower_i, hlower_j]
          rw [hτ_min hmax_i hmax_j, hτ_max hmin_i hmin_j]
          exact hτineq
        have hmapped_disj : Disjoint
            (Set.uIoc ((E'.2 i).1) ((E'.2 i).2))
            (Set.uIoc ((E'.2 j).1) ((E'.2 j).2)) := by
          simpa only [E', hIoc_minmax] using hmapped_Ioc
        rcases hne with ⟨x, hx⟩
        have hEq : Set.uIoc ((E'.2 i).1) ((E'.2 i).2) ∩
            Set.uIoc ((E'.2 j).1) ((E'.2 j).2) = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp hmapped_disj
        have hxempty : x ∈ (∅ : Set ℝ) := by
          rw [← hEq]
          exact hx
        exact hxempty
    have hE'len : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
      change ∑ i ∈ Finset.range E.1, |τ (E.2 i).1 - τ (E.2 i).2| < δ
      have hsum_lt : ∑ i ∈ Finset.range E.1,
          |(E.2 i).1 - (E.2 i).2| < δ / (K + 1) := by
        simpa [Real.dist_eq] using hlen
      calc
        ∑ i ∈ Finset.range E.1, |τ (E.2 i).1 - τ (E.2 i).2|
            ≤ ∑ i ∈ Finset.range E.1,
                K * |(E.2 i).1 - (E.2 i).2| := by
              apply Finset.sum_le_sum
              intro i hi
              exact hKbound _ (hEnds i hi).1 _ (hEnds i hi).2
        _ = K * ∑ i ∈ Finset.range E.1, |(E.2 i).1 - (E.2 i).2| := by
              rw [Finset.mul_sum]
        _ ≤ K * (δ / (K + 1)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hsum_lt) hK0
        _ < δ := by
              have hKδ : K * (δ / (K + 1)) = (K * δ) / (K + 1) := by ring
              rw [hKδ, div_lt_iff₀ hden]
              nlinarith [mul_pos hδpos hden]
    have hclosed := hδ E' hE'mem hE'len
    simpa [E', M, Function.comp_def] using hclosed
  · rcases hweak f hf with ⟨hACf, hDerivU⟩
    let A : ℝ → ℝ := fun u =>
      ∫ z, (∑ i : Fin n, ∑ a : Fin d,
        fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
          (z i) (Pi.single a (1 : ℝ)) * V u z i a) ∂(ν u)
    let B : ℝ → ℝ := fun u => ∫ z, f z * Ψ u z ∂(ν u)
    let P : ℝ → Prop := fun u =>
      HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(ν u'))
        ((1 - lam) * A u + lam * B u) u
    have hPU : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P u := by
      simpa [P, A, B] using hDerivU
    have hPUglobal : ∀ᵐ u ∂(volume : Measure ℝ),
        u ∈ Set.Icc (0 : ℝ) 1 → P u :=
      (MeasureTheory.ae_restrict_iff'
        (by measurability : MeasurableSet (Set.Icc (0 : ℝ) 1))).mp hPU
    let N : Set ℝ := {u : ℝ | ¬ (u ∈ Set.Icc (0 : ℝ) 1 → P u)}
    have hNvol : volume N = 0 := MeasureTheory.ae_iff.mp hPUglobal
    have hprevol : volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ τ r ∈ N} = 0 :=
      hτ_null N hNvol
    have hPglobal : ∀ᵐ r ∂(volume : Measure ℝ),
        r ∈ Set.Icc (0 : ℝ) 1 → P (τ r) := by
      rw [MeasureTheory.ae_iff]
      refine measure_mono_null ?_ hprevol
      intro r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ P (τ r) := (_root_.not_imp.mp hr)
      refine ⟨hr'.1, ?_⟩
      intro himp
      exact hr'.2 (himp (hτ_mem r hr'.1))
    have hPull : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P (τ r) :=
      (MeasureTheory.ae_restrict_iff'
        (by measurability : MeasurableSet (Set.Icc (0 : ℝ) 1))).mpr hPglobal
    have hBoth : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        P (τ r) ∧ HasDerivAt τ (c r) r := by
      filter_upwards [hPull, hτ_deriv] with r hpr hdr
      exact ⟨hpr, hdr⟩
    have hAr : ∀ r : ℝ,
        (∫ z, (∑ i : Fin n, ∑ a : Fin d,
            fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
              (z i) (Pi.single a (1 : ℝ)) * v r z i a) ∂(M r))
          = c r * A (τ r) := by
      intro r
      have hM : M r = ν (τ r) := rfl
      have hfun : (fun z => ∑ i : Fin n, ∑ a : Fin d,
            fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
              (z i) (Pi.single a (1 : ℝ)) * v r z i a)
          = fun z => c r * (∑ i : Fin n, ∑ a : Fin d,
            fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
              (z i) (Pi.single a (1 : ℝ)) * V (τ r) z i a) := by
        funext z
        simp only [v]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hM, hfun]
      exact MeasureTheory.integral_const_mul (c r) _
    have hBr : ∀ r : ℝ,
        (∫ z, f z * ξ r z ∂(M r)) = c r * B (τ r) := by
      intro r
      have hM : M r = ν (τ r) := rfl
      have hfun : (fun z => f z * ξ r z)
          = fun z => c r * (f z * Ψ (τ r) z) := by
        funext z
        simp only [ξ]
        ring
      rw [hM, hfun]
      exact MeasureTheory.integral_const_mul (c r) _
    have hDerivEq : ∀ r : ℝ,
        (((1 - lam) * A (τ r) + lam * B (τ r)) * c r)
          = (1 - lam) *
              (∫ z, (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * v r z i a) ∂(M r)) +
            lam * (∫ z, f z * ξ r z ∂(M r)) := by
      intro r
      rw [hAr r, hBr r]
      ring
    filter_upwards [hBoth] with r hr
    rcases hr with ⟨hPτ, hτr⟩
    have hcomp : HasDerivAt
        ((fun u' : ℝ => ∫ z, f z ∂(ν u')) ∘ τ)
        (((1 - lam) * A (τ r) + lam * B (τ r)) * c r) r :=
      hPτ.comp r hτr
    have hcomp' : HasDerivAt (fun r' : ℝ => ∫ z, f z ∂(M r'))
        (((1 - lam) * A (τ r) + lam * B (τ r)) * c r) r := by
      simpa [M, Function.comp_def] using hcomp
    rwa [hDerivEq r] at hcomp'
  /- @proof-region region.target-node.session.93db547712868c61 end -/

end Statlib.Imported

