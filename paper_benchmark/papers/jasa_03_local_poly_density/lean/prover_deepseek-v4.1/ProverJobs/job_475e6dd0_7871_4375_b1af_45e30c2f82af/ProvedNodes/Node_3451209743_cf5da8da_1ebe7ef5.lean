import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_support_taylor_bounds_cf5da8da : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hd_pos : 0 < densityAt ν x)
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀))),
    ∃ δ_B : ℝ, 0 < δ_B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ_B) (x + δ_B),
        |densityAt ν y - densityAt ν x| ≤ C * |y - x| ∧
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x -
            densityAt ν x * (y - x)| ≤ C * (y - x) ^ 2 := by
  /- @proof-region region.target-node.session.6cc4a6223ed8a317 begin -/
  intro ν _inst p hp x hx_support hF_cont hd_pos h_support_smooth
  obtain ⟨δ₀, hδ₀_pos, hOrd, hCD⟩ := h_support_smooth
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let A : Set ℝ := S ∩ Set.Ioo (x - δ₀) (x + δ₀)
  have hx_A : x ∈ A := by
    refine ⟨hx_support, ?_⟩
    exact ⟨by linarith, by linarith⟩
  by_cases hA : ∀ y ∈ A, y = x
  · refine ⟨δ₀ / 2, by linarith, 0, le_rfl, ?_⟩
    intro y hy
    have hyA : y ∈ A := by
      refine ⟨hy.1, ?_⟩
      exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hyx : y = x := hA y hyA
    subst y
    simp
  · push_neg at hA
    obtain ⟨w, hwA, hwx⟩ := hA
    have hUniqueA : UniqueDiffOn ℝ A := by
      intro z hz
      have hOther : ∃ v ∈ A, v ≠ z := by
        by_cases hzx : z = x
        · refine ⟨w, hwA, ?_⟩
          subst z
          exact hwx
        · exact ⟨x, hx_A, Ne.symm hzx⟩
      obtain ⟨v, hvA, hvz⟩ := hOther
      rcases lt_or_gt_of_ne hvz with hvzlt | hvzgt
      · have hsub : Set.Icc v z ⊆ A := hOrd.out hvA hz
        have hzIcc : z ∈ Set.Icc v z := ⟨le_of_lt hvzlt, le_rfl⟩
        exact ((uniqueDiffOn_Icc hvzlt).uniqueDiffWithinAt hzIcc).mono hsub
      · have hsub : Set.Icc z v ⊆ A := hOrd.out hz hvA
        have hzIcc : z ∈ Set.Icc z v := ⟨le_rfl, le_of_lt hvzgt⟩
        exact ((uniqueDiffOn_Icc hvzgt).uniqueDiffWithinAt hzIcc).mono hsub
    let r : ℝ := δ₀ / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt : r < δ₀ := by dsimp [r]; linarith
    let K : Set ℝ := S ∩ Set.Icc (x - r) (x + r)
    have hK_subset_A : K ⊆ A := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      exact ⟨by linarith [hz.2.1, hr_lt], by linarith [hz.2.2, hr_lt]⟩
    have hK_closed : IsClosed K := by
      exact (MeasureTheory.Measure.isClosed_support (μ := ν)).inter isClosed_Icc
    have hK_compact : IsCompact K := by
      exact IsCompact.of_isClosed_subset isCompact_Icc hK_closed (fun z hz => hz.2)
    have hxK : x ∈ K := ⟨hx_support, ⟨by linarith, by linarith⟩⟩
    have h2le : (2 : WithTop ℕ∞) ≤ ↑(p + 1) := by
      exact_mod_cast (show 2 ≤ p + 1 by omega)
    have hcont2 : ContinuousOn (iteratedDerivWithin 2 F A) A := by
      exact hCD.continuousOn_iteratedDerivWithin h2le hUniqueA
    obtain ⟨M, hMbound⟩ := hK_compact.exists_bound_of_continuousOn (hcont2.mono hK_subset_A)
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hMbound x hxK)
    have hEqWithin : ∀ z ∈ A, ∀ n : ℕ,
        iteratedDerivWithin n F S z = iteratedDerivWithin n F A z := by
      intro z hz n
      have hO : Set.Ioo (x - δ₀) (x + δ₀) ∈ nhds z := isOpen_Ioo.mem_nhds hz.2
      have hset : S =ᶠ[nhds z] A := by
        filter_upwards [hO] with t ht
        exact propext ⟨fun htS => ⟨htS, ht⟩, fun htA => htA.1⟩
      calc
        iteratedDerivWithin n F S z
            = (iteratedFDerivWithin ℝ n F S z) (fun _ => (1 : ℝ)) := by
              exact iteratedDerivWithin_eq_iteratedFDerivWithin
        _ = (iteratedFDerivWithin ℝ n F A z) (fun _ => (1 : ℝ)) := by
              rw [iteratedFDerivWithin_congr_set hset n]
        _ = iteratedDerivWithin n F A z := by
              exact (iteratedDerivWithin_eq_iteratedFDerivWithin).symm
    have hDiffA : DifferentiableOn ℝ (iteratedDerivWithin 1 F A) A := by
      apply hCD.differentiableOn_iteratedDerivWithin (m := 1) ?_ hUniqueA
      exact_mod_cast (show 1 < p + 1 by omega)
    have hDiffF : DifferentiableOn ℝ F A := by
      have h := hCD.differentiableOn_iteratedDerivWithin (m := 0) ?_ hUniqueA
      · simpa [iteratedDerivWithin_zero] using h
      · exact_mod_cast (show 0 < p + 1 by omega)
    refine ⟨r, hr_pos, M, hM_nonneg, ?_⟩
    intro y hy
    let slope : ℝ := y - x
    let zfun : ℝ → ℝ := fun t => x + t * slope
    let dA : ℝ → ℝ := iteratedDerivWithin 1 F A
    have hyA : y ∈ A := by
      refine ⟨hy.1, ?_⟩
      exact ⟨by linarith [hy.2.1, hr_lt], by linarith [hy.2.2, hr_lt]⟩
    have hzA : ∀ t ∈ Set.Icc (0 : ℝ) 1, zfun t ∈ A := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      rcases le_total x y with hxy | hyx
      · apply hOrd.out hx_A hyA
        constructor
        · dsimp [zfun, slope]; nlinarith
        · dsimp [zfun, slope]; nlinarith
      · apply hOrd.out hyA hx_A
        constructor
        · dsimp [zfun, slope]; nlinarith
        · dsimp [zfun, slope]; nlinarith
    have hzK : ∀ t ∈ Set.Icc (0 : ℝ) 1, zfun t ∈ K := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hzAt : zfun t ∈ A := hzA t ht
      refine ⟨hzAt.1, ?_⟩
      constructor
      · dsimp [zfun, slope]; nlinarith [hy.2.1, hr_pos]
      · dsimp [zfun, slope]; nlinarith [hy.2.2, hr_pos]
    have hzfun_deriv : ∀ t : ℝ,
        HasDerivWithinAt zfun slope (Set.Icc (0 : ℝ) 1) t := by
      intro t
      have h : HasDerivAt (fun s : ℝ => x + s * slope) slope t := by
        simpa using (((hasDerivAt_id t).mul_const slope).const_add x)
      simpa [zfun] using h.hasDerivWithinAt
    have hdA_deriv : ∀ z ∈ A,
        HasDerivWithinAt dA (iteratedDerivWithin 2 F A z) A z := by
      intro z hz
      have h := (hDiffA z hz).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at h
      exact h
    let H : ℝ → ℝ := fun t => dA (zfun t)
    have hHdiff : DifferentiableOn ℝ H (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hzAt : zfun t ∈ A := hzA t ht
      have h1 : DifferentiableWithinAt ℝ dA A (zfun t) := hDiffA (zfun t) hzAt
      have h2 : DifferentiableWithinAt ℝ zfun (Set.Icc (0 : ℝ) 1) t :=
        (hzfun_deriv t).differentiableWithinAt
      exact h1.comp t h2 hzA
    have hboundedDeriv :
        ∀ t ∈ Set.Ico (0 : ℝ) 1,
          ‖derivWithin H (Set.Icc (0 : ℝ) 1) t‖ ≤ M * |y - x| := by
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
      have hzAt : zfun t ∈ A := hzA t htIcc
      have hzKt : zfun t ∈ K := hzK t htIcc
      have hcomp : HasDerivWithinAt (dA ∘ zfun)
          (iteratedDerivWithin 2 F A (zfun t) * slope) (Set.Icc (0 : ℝ) 1) t := by
        exact (hdA_deriv (zfun t) hzAt).comp t (hzfun_deriv t) hzA
      have hcompH : HasDerivWithinAt H
          (iteratedDerivWithin 2 F A (zfun t) * slope) (Set.Icc (0 : ℝ) 1) t := by
        simpa [H] using hcomp
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt htIcc
      have hderivEq : derivWithin H (Set.Icc (0 : ℝ) 1) t =
          iteratedDerivWithin 2 F A (zfun t) * slope :=
        hcompH.derivWithin huniq
      rw [hderivEq]
      have hm := mul_le_mul_of_nonneg_right (hMbound (zfun t) hzKt) (norm_nonneg slope)
      simpa [slope, Real.norm_eq_abs] using hm
    have hdens_x : densityAt ν x = dA x := by
      simpa [densityAt, F, S, dA] using hEqWithin x hx_A 1
    have hdens_y : densityAt ν y = dA y := by
      simpa [densityAt, F, S, dA] using hEqWithin y hyA 1
    have hH_apply0 : H 0 = densityAt ν x := by
      simpa [H, zfun, slope] using hdens_x.symm
    have hH_apply1 : H 1 = densityAt ν y := by
      simpa [H, zfun, slope] using hdens_y.symm
    have hdens_bound_all := norm_image_sub_le_of_norm_deriv_le_segment
      (f := H) (a := (0 : ℝ)) (b := 1) (C := M * |y - x|)
      hHdiff hboundedDeriv
    have hdens_bound_raw := hdens_bound_all 1 ⟨by norm_num, le_rfl⟩
    have hdens_bound : |densityAt ν y - densityAt ν x| ≤ M * |y - x| := by
      simpa [hH_apply1, hH_apply0, Real.norm_eq_abs] using hdens_bound_raw
    have hF_deriv : ∀ z ∈ A, HasDerivWithinAt F (dA z) A z := by
      intro z hz
      have h := (hDiffF z hz).hasDerivWithinAt
      have h0 : dA z = derivWithin F A z := by
        dsimp [dA]
        simpa using (iteratedDerivWithin_succ (n := 0) (f := F) (s := A) (x := z))
      simpa [h0] using h
    have hLin_deriv : ∀ t : ℝ, HasDerivWithinAt
        (fun s : ℝ => densityAt ν x * (s * slope))
        (densityAt ν x * slope) (Set.Icc (0 : ℝ) 1) t := by
      intro t
      have h : HasDerivAt (fun s : ℝ => densityAt ν x * (s * slope))
          (densityAt ν x * slope) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * slope) slope t := by
          simpa using (hasDerivAt_id t).mul_const slope
        simpa using h1.const_mul (densityAt ν x)
      exact h.hasDerivWithinAt
    let G : ℝ → ℝ := fun t => F (zfun t) - densityAt ν x * (t * slope)
    have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt G ((dA (zfun t) - densityAt ν x) * slope)
          (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have hzAt : zfun t ∈ A := hzA t ht
      have hFcomp := (hF_deriv (zfun t) hzAt).comp t (hzfun_deriv t) hzA
      have hsub := hFcomp.sub (hLin_deriv t)
      simpa [G, sub_mul] using hsub
    have hGdiff : DifferentiableOn ℝ G (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      exact (hG_deriv t ht).differentiableWithinAt
    have hG_deriv_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖derivWithin G (Set.Icc (0 : ℝ) 1) t‖ ≤ M * (y - x) ^ 2 := by
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt htIcc
      have hderivEq : derivWithin G (Set.Icc (0 : ℝ) 1) t =
          (dA (zfun t) - densityAt ν x) * slope :=
        (hG_deriv t htIcc).derivWithin huniq
      have hHpoint : |dA (zfun t) - densityAt ν x| ≤ M * |zfun t - x| := by
        have hraw := hdens_bound_all t htIcc
        have hraw' : |dA (zfun t) - densityAt ν x| ≤ (M * |y - x|) * t := by
          simpa [H, hH_apply0, Real.norm_eq_abs] using hraw
        have hzAbs : |zfun t - x| = t * |y - x| := by
          rw [show zfun t - x = t * slope by dsimp [zfun]; ring, abs_mul,
            abs_of_nonneg ht.1]
        rw [hzAbs]
        calc
          |dA (zfun t) - densityAt ν x| ≤ (M * |y - x|) * t := hraw'
          _ = M * (t * |y - x|) := by ring
      rw [hderivEq]
      calc
        ‖(dA (zfun t) - densityAt ν x) * slope‖
            = |dA (zfun t) - densityAt ν x| * |slope| := by
              rw [Real.norm_eq_abs, abs_mul]
        _ ≤ (M * |zfun t - x|) * |slope| :=
              mul_le_mul_of_nonneg_right hHpoint (abs_nonneg slope)
        _ = M * (y - x) ^ 2 * t := by
              have hzAbs : |zfun t - x| = t * |slope| := by
                rw [show zfun t - x = t * slope by dsimp [zfun]; ring, abs_mul,
                  abs_of_nonneg ht.1]
              rw [hzAbs]
              have hsq : |slope| * |slope| = slope ^ 2 := by
                rw [← sq_abs slope]
                ring
              calc
                (M * (t * |slope|)) * |slope|
                    = M * t * (|slope| * |slope|) := by ring
                _ = M * t * slope ^ 2 := by rw [hsq]
                _ = M * (y - x) ^ 2 * t := by dsimp [slope]; ring
        _ ≤ M * (y - x) ^ 2 := by
              have hMsq : 0 ≤ M * (y - x) ^ 2 :=
                mul_nonneg hM_nonneg (sq_nonneg (y - x))
              simpa using mul_le_mul_of_nonneg_left (le_of_lt ht.2) hMsq
    have hz1 : zfun 1 = y := by dsimp [zfun, slope]; ring
    have hz0 : zfun 0 = x := by dsimp [zfun, slope]; ring
    have hG_combine : G 1 - G 0 =
        F y - F x - densityAt ν x * (y - x) := by
      dsimp [G]
      rw [hz1, hz0]
      dsimp [slope]
      ring
    have hrem_bound_raw := norm_image_sub_le_of_norm_deriv_le_segment
      (f := G) (a := (0 : ℝ)) (b := 1) (C := M * (y - x) ^ 2)
      hGdiff hG_deriv_bound 1 ⟨by norm_num, le_rfl⟩
    have hrem_bound : |F y - F x - densityAt ν x * (y - x)| ≤ M * (y - x) ^ 2 := by
      have htmp : ‖G 1 - G 0‖ ≤ M * (y - x) ^ 2 := by
        simpa using hrem_bound_raw
      rw [hG_combine, Real.norm_eq_abs] at htmp
      exact htmp
    refine ⟨hdens_bound, ?_⟩
    simpa [F] using hrem_bound
  /- @proof-region region.target-node.session.6cc4a6223ed8a317 end -/

end Statlib.Imported

