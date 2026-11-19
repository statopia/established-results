import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2145055476_95972b8d : ∀ (P : (Fin 1 → ℝ) → ℝ)
    (hdiff : DifferentiableOn ℝ P (unitCube 1))
    (hval : ∀ z : Fin 1 → ℝ, z ∈ unitCube 1 → |fderiv ℝ P z (dirVec (0 : Fin 1))| ≤ 1)
    (z : Fin 1 → ℝ) (hz : z ∈ unitCube 1),
    ‖fderivWithin ℝ P (unitCube 1) z‖ ≤ 1 := by
  /- @proof-region region.target-node.session.3e25a4edb5c04618 begin -/
  intro P hdiff hval z hz
  have hnorm : ∀ v : Fin 1 → ℝ, ‖v‖ = |v 0| := by
    intro v
    rw [Pi.norm_def]
    simp
  have hcoord : ∀ v : Fin 1 → ℝ, |v 0| ≤ ‖v‖ := by
    intro v
    rw [hnorm v]
  set c : ℝ → (Fin 1 → ℝ) := fun t (_ : Fin 1) => t with hcdef
  have hcontc : Continuous c := continuous_pi (fun _ => continuous_id)
  have hcw : ∀ w : Fin 1 → ℝ, w = c (w 0) := by
    intro w
    funext i
    rw [Subsingleton.elim i 0]
  have hc_mem : ∀ t : ℝ, c t ∈ unitCube 1 ↔ 0 ≤ t ∧ t ≤ 1 := by
    intro t
    rw [unitCube, Set.mem_Icc, Pi.le_def, Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 0, h2 0⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; simpa [hcdef] using h1,
        fun i => by rw [Subsingleton.elim i 0]; simpa [hcdef] using h2⟩
  have hcsub : ∀ t a : ℝ, c t - c a = (t - a) • dirVec (0 : Fin 1) := by
    intro t a
    funext i
    rw [Subsingleton.elim i 0]
    simp [hcdef, dirVec, Pi.sub_apply, Pi.smul_apply]
  have hnhds : ∀ w : Fin 1 → ℝ, 0 < w 0 → w 0 < 1 → unitCube 1 ∈ nhds w := by
    intro w h0 h1
    refine mem_nhds_iff.mpr ⟨(fun x : Fin 1 → ℝ => x 0) ⁻¹' (Set.Ioo (0:ℝ) 1), ?_, ?_, ⟨h0, h1⟩⟩
    · intro x hx
      rw [hcw x]
      exact (hc_mem (x 0)).mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    · exact isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))
  have hDerivAt : ∀ u : ℝ, 0 < u → u < 1 →
      HasDerivAt (fun s => P (c s)) (fderiv ℝ P (c u) (dirVec 0)) u := by
    intro u hu0 hu1
    have hnh : unitCube 1 ∈ nhds (c u) :=
      hnhds (c u) (by simpa [hcdef] using hu0) (by simpa [hcdef] using hu1)
    have hdP : HasFDerivAt P (fderiv ℝ P (c u)) (c u) :=
      (hdiff.differentiableAt hnh).hasFDerivAt
    have hdc : HasDerivAt c (dirVec (0 : Fin 1)) u := by
      have h := (hasDerivAt_id u).smul_const (dirVec (0 : Fin 1))
      have h2 : HasDerivAt (fun s : ℝ => s • dirVec (0 : Fin 1)) (dirVec (0 : Fin 1)) u := by
        simpa using h
      have hfun : (fun s : ℝ => s • dirVec (0 : Fin 1)) = c := by
        funext s i
        rw [Subsingleton.elim i 0]
        simp [hcdef, dirVec]
      rw [hfun] at h2
      exact h2
    have hcomp := hdP.comp_hasDerivAt u hdc
    simpa using hcomp
  have hglip : ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      ‖P (c t) - P (c s)‖ ≤ |t - s| := by
    intro s t hs0 hs1 ht0 ht1
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
      (f := fun u => P (c u)) (s := Set.Ioo (0:ℝ) 1) (x := s) (y := t) (C := 1)
      (fun u hu => (hDerivAt u hu.1 hu.2).differentiableAt)
      (fun u hu => by
        rw [(hDerivAt u hu.1 hu.2).deriv, Real.norm_eq_abs]
        exact hval (c u) ((hc_mem u).mpr ⟨le_of_lt hu.1, le_of_lt hu.2⟩))
      (convex_Ioo (0:ℝ) 1) ⟨hs0, hs1⟩ ⟨ht0, ht1⟩
    rwa [one_mul, Real.norm_eq_abs] at h
  have hinterior : ∀ w : Fin 1 → ℝ, 0 < w 0 → w 0 < 1 →
      |(fderivWithin ℝ P (unitCube 1) w) (dirVec 0)| ≤ 1 := by
    intro w h0 h1
    have hnh : unitCube 1 ∈ nhds w := hnhds w h0 h1
    have hwmem : w ∈ unitCube 1 := by
      rw [hcw w]
      exact (hc_mem (w 0)).mpr ⟨le_of_lt h0, le_of_lt h1⟩
    have h2 : HasFDerivAt P (fderivWithin ℝ P (unitCube 1) w) w :=
      (hdiff w hwmem).hasFDerivWithinAt.hasFDerivAt hnh
    have h4 : fderiv ℝ P w = fderivWithin ℝ P (unitCube 1) w := h2.fderiv
    rw [← h4]
    exact hval w hwmem
  have corner : ∀ (v : Fin 1 → ℝ) (γ : ℝ → (Fin 1 → ℝ)) (w : Fin 1 → ℝ),
      w ∈ unitCube 1 → γ 0 = w →
      Filter.Tendsto γ (nhds (0:ℝ)) (nhds w) →
      (∀ s : ℝ, 0 < s → s < 1 → γ s ∈ unitCube 1) →
      (∀ s : ℝ, γ s - w = s • v) →
      (∀ s r : ℝ, 0 < s → s < 1 → 0 < r → r < 1 → ‖P (γ s) - P (γ r)‖ ≤ |s - r|) →
      |(fderivWithin ℝ P (unitCube 1) w) v| ≤ 1 := by
    intro v γ w hw hγ0 hγtend hγmem hγsub hLip
    haveI hne : (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)).NeBot := by
      rw [nhdsWithin_neBot]
      intro t ht
      obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp ht
      have hy : 0 < min eps 1 / 2 := by
        have h2 : 0 < min eps 1 := lt_min heps zero_lt_one
        linarith
      refine ⟨min eps 1 / 2, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy]
        have hle : min eps 1 ≤ eps := min_le_left _ _
        linarith
      · exact ⟨hy, by
          have hle : min eps 1 ≤ 1 := min_le_right _ _
          linarith⟩
    have hγtend' : Filter.Tendsto γ (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1))
        (nhdsWithin w (unitCube 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hγtend.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hγmem s hs.1 hs.2
    have hPtend : Filter.Tendsto (fun s : ℝ => P (γ s))
        (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)) (nhds (P w)) := by
      have hcont : Filter.Tendsto P (nhdsWithin w (unitCube 1)) (nhds (P w)) :=
        hdiff.continuousOn w hw
      simpa using hcont.comp hγtend'
    have hLip2 : ∀ s : ℝ, 0 < s → s < 1 → ‖P (γ s) - P w‖ ≤ s := by
      intro s hs0 hs1
      have hc1 : Filter.Tendsto (fun _ : ℝ => P (γ s))
          (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)) (nhds (P (γ s))) :=
        (continuous_const.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      have h1 : Filter.Tendsto (fun r : ℝ => ‖P (γ s) - P (γ r)‖)
          (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)) (nhds ‖P (γ s) - P w‖) := by
        have hsub := hc1.sub hPtend
        simpa using hsub.norm
      have h2 : Filter.Tendsto (fun r : ℝ => |s - r|)
          (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1)) (nhds s) := by
        have hid : Filter.Tendsto (fun r : ℝ => r) (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1))
            (nhds 0) := (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
        have hcst : Filter.Tendsto (fun _ : ℝ => s) (nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1))
            (nhds s) := (continuous_const.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
        have hsub := (hcst.sub hid).abs
        simpa [abs_of_pos hs0] using hsub
      have h3 : ∀ᶠ r : ℝ in nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1),
          ‖P (γ s) - P (γ r)‖ ≤ |s - r| := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hLip s r hs0 hs1 hr.1 hr.2
      have hres := le_of_tendsto_of_tendsto h1 h2 h3
      simpa using hres
    have hT : (fun x' : Fin 1 → ℝ => P x' - P w - (fderivWithin ℝ P (unitCube 1) w) (x' - w))
        =o[nhdsWithin w (unitCube 1)] (fun x' : Fin 1 → ℝ => x' - w) :=
      hasFDerivAtFilter_iff_isLittleO.mp ((hdiff w hw).hasFDerivWithinAt)
    have hbound : ∀ cc : ℝ, 0 < cc → ∀ᶠ x' : Fin 1 → ℝ in nhdsWithin w (unitCube 1),
        ‖P x' - P w - (fderivWithin ℝ P (unitCube 1) w) (x' - w)‖ ≤ cc * ‖x' - w‖ := by
      intro cc hcc
      exact Asymptotics.isLittleO_iff.mp hT hcc
    have hmain : ∀ cc : ℝ, 0 < cc → ‖(fderivWithin ℝ P (unitCube 1) w) v‖ ≤ 1 + cc * ‖v‖ := by
      intro cc hcc
      have hb : ∀ᶠ x' : Fin 1 → ℝ in nhdsWithin w (unitCube 1),
          ‖P x' - P w - (fderivWithin ℝ P (unitCube 1) w) (x' - w)‖ ≤ cc * ‖x' - w‖ :=
        hbound cc hcc
      have hb2 : ∀ᶠ s : ℝ in nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1),
          ‖P (γ s) - P w - (fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ ≤ cc * ‖γ s - w‖ :=
        hγtend'.eventually hb
      have hb3 : ∀ᶠ s : ℝ in nhdsWithin (0:ℝ) (Set.Ioo (0:ℝ) 1),
          0 < s ∧ s < 1 ∧
            ‖P (γ s) - P w - (fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ ≤ cc * ‖γ s - w‖ := by
        filter_upwards [hb2, self_mem_nhdsWithin] with s hs hI
        exact ⟨hI.1, hI.2, hs⟩
      obtain ⟨s, hs0, hs1, hsb⟩ := Filter.Eventually.exists hb3
      have h2 : ‖γ s - w‖ = s * ‖v‖ := by
        rw [hγsub s, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      have hk : ‖(fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ ≤
          ‖P (γ s) - P w‖ + cc * ‖γ s - w‖ := by
        have hsplit : (fderivWithin ℝ P (unitCube 1) w) (γ s - w) =
            (P (γ s) - P w) - (P (γ s) - P w -
              (fderivWithin ℝ P (unitCube 1) w) (γ s - w)) := by
          abel
        rw [hsplit]
        have h1 := norm_sub_le (P (γ s) - P w)
          (P (γ s) - P w - (fderivWithin ℝ P (unitCube 1) w) (γ s - w))
        linarith
      have hk' : ‖(fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ ≤
          ‖P (γ s) - P w‖ + cc * (s * ‖v‖) := by
        simpa only [h2] using hk
      have hTsv : ‖(fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ =
          s * ‖(fderivWithin ℝ P (unitCube 1) w) v‖ := by
        have h3 : (fderivWithin ℝ P (unitCube 1) w) (γ s - w) =
            s • (fderivWithin ℝ P (unitCube 1) w) v := by
          rw [hγsub s, map_smul]
        rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      have hbnd : s * ‖(fderivWithin ℝ P (unitCube 1) w) v‖ ≤ s + cc * (s * ‖v‖) := by
        rw [← hTsv]
        calc ‖(fderivWithin ℝ P (unitCube 1) w) (γ s - w)‖ ≤
              ‖P (γ s) - P w‖ + cc * (s * ‖v‖) := hk'
          _ ≤ s + cc * (s * ‖v‖) := by
              have h4 : ‖P (γ s) - P w‖ ≤ s := hLip2 s hs0 hs1
              linarith
      have hEqL : (s * ‖(fderivWithin ℝ P (unitCube 1) w) v‖) / s =
          ‖(fderivWithin ℝ P (unitCube 1) w) v‖ := by
        have hsne : s ≠ 0 := ne_of_gt hs0
        field_simp
      rw [← hEqL, div_le_iff₀ hs0]
      calc s * ‖(fderivWithin ℝ P (unitCube 1) w) v‖ ≤ s + cc * (s * ‖v‖) := hbnd
        _ = (1 + cc * ‖v‖) * s := by ring
    have hfin : ‖(fderivWithin ℝ P (unitCube 1) w) v‖ ≤ 1 := by
      haveI : (nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hcont : Continuous (fun cc : ℝ => 1 + cc * ‖v‖) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have ht1 : Filter.Tendsto (fun cc : ℝ => 1 + cc * ‖v‖)
          (nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ))) (nhds (1 + 0 * ‖v‖)) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto (fun _ : ℝ => ‖(fderivWithin ℝ P (unitCube 1) w) v‖)
          (nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)))
          (nhds ‖(fderivWithin ℝ P (unitCube 1) w) v‖) :=
        (continuous_const.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ cc : ℝ in nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)),
          ‖(fderivWithin ℝ P (unitCube 1) w) v‖ ≤ 1 + cc * ‖v‖ := by
        filter_upwards [self_mem_nhdsWithin] with cc hcc
        exact hmain cc hcc
      have hres := le_of_tendsto_of_tendsto ht2 ht1 hev
      simpa using hres
    simpa [Real.norm_eq_abs] using hfin
  have key : |fderivWithin ℝ P (unitCube 1) z (dirVec 0)| ≤ 1 := by
    have hzI : 0 ≤ z 0 ∧ z 0 ≤ 1 := (hc_mem (z 0)).mp (by rw [← hcw z]; exact hz)
    by_cases h0 : z 0 = 0
    · have hz0 : z = c 0 := by rw [hcw z, h0]
      refine corner (dirVec (0 : Fin 1)) c z hz ?_ ?_ ?_ ?_ ?_
      · exact hz0.symm
      · have ht := hcontc.tendsto 0
        simpa [hz0] using ht
      · intro s hs0 hs1
        exact (hc_mem s).mpr ⟨le_of_lt hs0, le_of_lt hs1⟩
      · intro s
        rw [hz0, hcsub, sub_zero]
      · intro s r hs0 hs1 hr0 hr1
        have h := hglip s r hs0 hs1 hr0 hr1
        rw [norm_sub_rev, abs_sub_comm]
        exact h
    · by_cases h1 : z 0 = 1
      · have hz1 : z = c 1 := by rw [hcw z, h1]
        have hglue : |(fderivWithin ℝ P (unitCube 1) z) (-(dirVec (0 : Fin 1)))| ≤ 1 := by
          refine corner (-(dirVec (0 : Fin 1))) (fun s : ℝ => c (1 - s)) z hz ?_ ?_ ?_ ?_ ?_
          · simpa using hz1.symm
          · have hsub : Continuous fun s : ℝ => (1:ℝ) - s :=
              continuous_const.sub continuous_id
            have ht := (hcontc.comp hsub).tendsto 0
            simpa [hz1] using ht
          · intro s hs0 hs1
            exact (hc_mem (1 - s)).mpr ⟨by linarith, by linarith⟩
          · intro s
            rw [hz1, hcsub, show (1:ℝ) - s - 1 = -s by ring, neg_smul, smul_neg]
          · intro s r hs0 hs1 hr0 hr1
            have h := hglip (1 - r) (1 - s) (by linarith) (by linarith) (by linarith) (by linarith)
            rwa [show (1:ℝ) - s - (1 - r) = -(s - r) by ring, abs_neg] at h
        rw [map_neg, abs_neg] at hglue
        exact hglue
      · exact hinterior z (lt_of_le_of_ne hzI.1 (Ne.symm h0)) (lt_of_le_of_ne hzI.2 h1)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro v
  have hv : v = (v 0) • dirVec (0 : Fin 1) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [dirVec]
  have hTv : (fderivWithin ℝ P (unitCube 1) z) v =
      (v 0) * (fderivWithin ℝ P (unitCube 1) z) (dirVec 0) := by
    calc (fderivWithin ℝ P (unitCube 1) z) v
        = (fderivWithin ℝ P (unitCube 1) z) ((v 0) • dirVec (0 : Fin 1)) :=
          congrArg (fderivWithin ℝ P (unitCube 1) z) hv
      _ = (v 0) * (fderivWithin ℝ P (unitCube 1) z) (dirVec 0) := by
            rw [map_smul, smul_eq_mul]
  rw [hTv, Real.norm_eq_abs, abs_mul, one_mul]
  calc |v 0| * |(fderivWithin ℝ P (unitCube 1) z) (dirVec 0)| ≤ |v 0| * 1 :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = |v 0| := mul_one _
    _ ≤ ‖v‖ := hcoord v
  /- @proof-region region.target-node.session.3e25a4edb5c04618 end -/

end Statlib.Imported
end

