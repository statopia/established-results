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
theorem continuous_of_continuous_coordinate_directional_658fef7a : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (D : ι → (ι → ℝ) → ℝ)
    (hD : ∀ (i : ι) (x : ι → ℝ),
      HasDerivAt (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) (D i x) 0)
    (hDcont : ∀ i : ι, Continuous (D i)),
    Continuous f := by
  /- @proof-region region.target-node.session.d075f364d9257301 begin -/
  intro ι _ _ f D hD hDcont
  rw [continuous_iff_continuousAt]
  intro x0
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ι → ℝ := fun i => |D i x0| + 1
  have hM_nonneg : ∀ i, 0 ≤ M i := by
    intro i
    exact add_nonneg (abs_nonneg _) zero_le_one
  have hloc_each : ∀ i, ∀ᶠ z in nhds x0, |D i z| ≤ M i := by
    intro i
    have hcont : ContinuousAt (D i) x0 := (hDcont i).continuousAt
    have hev : ∀ᶠ z in nhds x0, dist (D i z) (D i x0) < 1 := by
      obtain ⟨δi, hδipos, hδiball⟩ :=
        (Metric.continuousAt_iff.mp hcont) 1 zero_lt_one
      exact Metric.mem_nhds_iff.mpr ⟨δi, hδipos, fun z hz => hδiball hz⟩
    filter_upwards [hev] with z hz
    have hdz : |D i z - D i x0| < 1 := by
      simpa [Real.dist_eq] using hz
    calc
      |D i z| = |(D i z - D i x0) + D i x0| := by
        congr 1
        ring
      _ ≤ |D i z - D i x0| + |D i x0| := abs_add_le _ _
      _ ≤ 1 + |D i x0| := by linarith
      _ = M i := by simp [M, add_comm]
  have hloc : ∀ᶠ z in nhds x0, ∀ i, |D i z| ≤ M i := by
    rw [Filter.eventually_all]
    exact hloc_each
  obtain ⟨R, hRpos, hRball⟩ := Metric.mem_nhds_iff.mp hloc
  let S : ℝ := ∑ i, M i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => hM_nonneg i
  let δ : ℝ := min (R / 2) (ε / (2 * (S + 1)))
  have hδpos : 0 < δ := by
    refine lt_min ?_ ?_
    · linarith
    · exact div_pos hε (by linarith)
  have hδR : δ < R := by
    have hle : δ ≤ R / 2 := min_le_left _ _
    linarith
  have hS1pos : 0 < S + 1 := by linarith
  have hδeps : (S + 1) * δ < ε := by
    have hle : δ ≤ ε / (2 * (S + 1)) := min_le_right _ _
    have hmul : (S + 1) * δ ≤ (S + 1) * (ε / (2 * (S + 1))) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hS1pos)
    have hcancel : (S + 1) * (ε / (2 * (S + 1))) = ε / 2 := by
      field_simp [ne_of_gt hS1pos]
    linarith
  refine ⟨δ, hδpos, ?_⟩
  intro y hy
  have hcoord_lt : ∀ i, |y i - x0 i| < δ := by
    intro i
    have hdist : dist (y i) (x0 i) < δ :=
      (dist_pi_lt_iff hδpos).mp hy i
    simpa [Real.dist_eq] using hdist
  have hcoord : ∀ i, |y i - x0 i| ≤ δ := fun i => le_of_lt (hcoord_lt i)
  have hline : ∀ (z : ι → ℝ) (i : ι) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (Function.update z i s))
        (D i (Function.update z i t)) t := by
    intro z i t
    let F : ℝ → ℝ := fun u =>
      f (Function.update z i t + u • (Pi.single i (1 : ℝ) : ι → ℝ))
    have h0 : HasDerivAt F (D i (Function.update z i t)) 0 := hD i _
    have h0' : HasDerivAt F (D i (Function.update z i t)) (t - t) := by
      simpa using h0
    have hshift := h0'.comp_sub_const t t
    have heq : (fun s : ℝ => Function.update z i s)
        = (fun s : ℝ =>
            Function.update z i t + (s - t) • (Pi.single i (1 : ℝ) : ι → ℝ)) := by
      funext s j
      by_cases hji : j = i
      · subst j
        simp
      · simp [Function.update, Pi.single, hji]
    have hfeq : (fun s : ℝ => f (Function.update z i s))
        = (fun s : ℝ =>
            f (Function.update z i t + (s - t) • (Pi.single i (1 : ℝ) : ι → ℝ))) := by
      funext s
      exact congrArg f (congrFun heq s)
    rw [hfeq]
    exact hshift
  have hP : ∀ T : Finset ι,
      |f (fun j => if j ∈ T then y j else x0 j) - f x0|
        ≤ ∑ i ∈ T, M i * |y i - x0 i| := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp
    | insert i T hi ih =>
      let z : ι → ℝ := fun j => if j ∈ T then y j else x0 j
      let w : ι → ℝ := fun j => if j ∈ insert i T then y j else x0 j
      have hw : w = Function.update z i (y i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [w, z, Function.update]
        · simp [w, z, Function.update, hji]
      have ih' : |f z - f x0| ≤ ∑ j ∈ T, M j * |y j - x0 j| := by
        simpa [z] using ih
      have hstep : |f w - f z| ≤ M i * |y i - x0 i| := by
        let zi : ℝ := z i
        let yi : ℝ := y i
        have hzi : zi = x0 i := by
          simp [zi, z, hi]
        let g : ℝ → ℝ := fun t => f (Function.update z i t)
        let g' : ℝ → ℝ := fun t => D i (Function.update z i t)
        let Iseg : Set ℝ := Set.Icc (min zi yi) (max zi yi)
        have hderiv : ∀ t ∈ Iseg, HasDerivWithinAt g (g' t) Iseg t := by
          intro t ht
          exact (hline z i t).hasDerivWithinAt
        have hbound : ∀ t ∈ Iseg, ‖g' t‖ ≤ M i := by
          intro t ht
          let p : ι → ℝ := Function.update z i t
          have ht_abs : |t - x0 i| ≤ δ := by
            have ht2 : t ∈ Set.Icc (min (x0 i) (y i)) (max (x0 i) (y i)) := by
              simpa [Iseg, zi, yi, hzi] using ht
            have hci := hcoord i
            rcases le_total (x0 i) (y i) with hxy | hyx
            · simp only [Set.mem_Icc, min_eq_left hxy, max_eq_right hxy] at ht2
              have h₁ : |t - x0 i| = t - x0 i := abs_of_nonneg (by linarith [ht2.1])
              have h₂ : |y i - x0 i| = y i - x0 i :=
                abs_of_nonneg (sub_nonneg.mpr hxy)
              linarith
            · simp only [Set.mem_Icc, min_eq_right hyx, max_eq_left hyx] at ht2
              have h₁ : |t - x0 i| = -(t - x0 i) :=
                abs_of_nonpos (by linarith [ht2.2])
              have h₂ : |y i - x0 i| = -(y i - x0 i) :=
                abs_of_nonpos (sub_nonpos.mpr hyx)
              linarith
          have hp_dist_le : dist p x0 ≤ δ := by
            rw [dist_pi_le_iff (le_of_lt hδpos)]
            intro j
            by_cases hji : j = i
            · subst j
              simpa [p, Function.update, Real.dist_eq] using ht_abs
            · by_cases hjT : j ∈ T
              · have hzval : z j = y j := by simp [z, hjT]
                have hcj := hcoord j
                simpa [p, Function.update, hji, hzval, Real.dist_eq] using hcj
              · have hzval : z j = x0 j := by simp [z, hjT]
                have hpj : p j = x0 j := by
                  simp [p, Function.update, hji, hzval]
                simp [hpj, Real.dist_eq, le_of_lt hδpos]
          have hp_mem : p ∈ Metric.ball x0 R := by
            rw [Metric.mem_ball]
            exact lt_of_le_of_lt hp_dist_le hδR
          have hDi : |D i p| ≤ M i := (hRball hp_mem) i
          simpa [g', p] using hDi
        have hconv : Convex ℝ Iseg := convex_Icc _ _
        have hzi_mem : zi ∈ Iseg := by simp [Iseg]
        have hyi_mem : yi ∈ Iseg := by simp [Iseg]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g) (f' := g') (s := Iseg) (x := zi) (y := yi) (C := M i)
          hderiv hbound hconv hzi_mem hyi_mem
        have hupd_self : Function.update z i (z i) = z := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [Function.update]
          · simp [Function.update, hji]
        have hg_zi : g zi = f z := by
          simp only [g, zi]
          rw [hupd_self]
        have hg_yi : g yi = f w := by
          simp [g, yi, hw]
        have hnorm_eq : ‖g yi - g zi‖ = |f w - f z| := by
          rw [hg_yi, hg_zi]
          simp [Real.norm_eq_abs]
        have hdiff_eq : ‖yi - zi‖ = |y i - x0 i| := by
          simp [yi, zi, hzi, Real.norm_eq_abs]
        rw [hnorm_eq, hdiff_eq] at hmvt
        exact hmvt
      calc
        |f w - f x0| = |(f w - f z) + (f z - f x0)| := by
          congr 1
          ring
        _ ≤ |f w - f z| + |f z - f x0| := abs_add_le _ _
        _ ≤ M i * |y i - x0 i| + ∑ j ∈ T, M j * |y j - x0 j| :=
          add_le_add hstep ih'
        _ = ∑ j ∈ insert i T, M j * |y j - x0 j| := by
          rw [Finset.sum_insert hi]
  have hyfun : (fun j : ι => if j ∈ (Finset.univ : Finset ι) then y j else x0 j) = y := by
    funext j
    simp
  have hPuniv := hP Finset.univ
  rw [hyfun] at hPuniv
  have hsum_le :
      ∑ i ∈ (Finset.univ : Finset ι), M i * |y i - x0 i| ≤ S * δ := by
    calc
      ∑ i ∈ (Finset.univ : Finset ι), M i * |y i - x0 i|
          ≤ ∑ i ∈ (Finset.univ : Finset ι), M i * δ := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_left (hcoord i) (hM_nonneg i)
      _ = S * δ := by
        simp [S, Finset.sum_mul]
  have hfinal_abs : |f y - f x0| < ε := by
    have h1 : |f y - f x0| ≤ S * δ := le_trans hPuniv hsum_le
    have h2 : S * δ ≤ (S + 1) * δ := by
      nlinarith [hδpos.le]
    linarith
  simpa [Real.dist_eq] using hfinal_abs
  /- @proof-region region.target-node.session.d075f364d9257301 end -/

end Statlib.Imported

