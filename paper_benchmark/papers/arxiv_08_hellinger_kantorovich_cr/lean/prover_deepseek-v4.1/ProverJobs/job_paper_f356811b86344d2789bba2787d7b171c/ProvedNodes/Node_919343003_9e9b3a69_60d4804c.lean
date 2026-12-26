import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem locally_lipschitz_mul_smooth_compact_product_9e9b3a69 : ∀ (m : ℕ) (f h : DataSpace m → ℝ)
    (hf : LocallyLipschitz f)
    (hh : SmoothCompactSupport h),
    ∃ K : NNReal,
      LipschitzWith K (fun x : DataSpace m => f x * h x) ∧
      HasCompactSupport (fun x : DataSpace m => f x * h x) := by
  /- @proof-region region.target-node.session.ae3b41b2f1195963 begin -/
  intro m f h hf hh
  let g : DataSpace m → ℝ := fun x => f x * h x
  have h_cont_f : Continuous f := hf.continuous
  have h_cont_h : Continuous h := hh.1.continuous
  have h_supp : HasCompactSupport g :=
    HasCompactSupport.mul_left (f := f) (f' := h) hh.2
  have hK_compact : IsCompact (closure (Function.support h)) := hh.2
  obtain ⟨r, hr⟩ := hK_compact.isBounded.subset_closedBall (0 : DataSpace m)
  let R : ℝ := max r 0 + 1
  have hR_gt_r : r < R := lt_of_le_of_lt (le_max_left r 0) (by dsimp [R]; linarith)
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    linarith [le_max_right r 0]
  let B : Set (DataSpace m) := Metric.closedBall 0 R
  have hzeroB : (0 : DataSpace m) ∈ B := by
    simp [B, Metric.mem_closedBall, hR_nonneg]
  have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall (0 : DataSpace m) R
  have hf_lip_on : ∃ Kf : NNReal, LipschitzOnWith Kf f B :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB_compact hf.locallyLipschitzOn
  have hh_contdiff1 : ContDiff ℝ 1 h := hh.1.of_le (by simp)
  have hh_locally : LocallyLipschitz h := ContDiff.locallyLipschitz hh_contdiff1
  have hh_lip_on : ∃ Kh : NNReal, LipschitzOnWith Kh h B :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB_compact hh_locally.locallyLipschitzOn
  obtain ⟨Kf, hKf⟩ := hf_lip_on
  obtain ⟨Kh, hKh⟩ := hh_lip_on
  let Mf : ℝ := |f 0| + (Kf : ℝ) * R
  let Mh : ℝ := |h 0| + (Kh : ℝ) * R
  let L : ℝ := Mh * (Kf : ℝ) + Mf * (Kh : ℝ)
  have hMf_nonneg : 0 ≤ Mf := by
    dsimp [Mf]
    positivity
  have hMh_nonneg : 0 ≤ Mh := by
    dsimp [Mh]
    positivity
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (mul_nonneg hMh_nonneg (NNReal.coe_nonneg Kf))
      (mul_nonneg hMf_nonneg (NNReal.coe_nonneg Kh))
  have hf_bound : ∀ x ∈ B, |f x| ≤ Mf := by
    intro x hx
    have hxR : dist x (0 : DataSpace m) ≤ R := (Metric.mem_closedBall).mp hx
    have hdist_f : |f x - f 0| ≤ (Kf : ℝ) * R := by
      have h := hKf.dist_le_mul x hx 0 hzeroB
      rw [Real.dist_eq] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hxR (NNReal.coe_nonneg Kf))
    have htri : |f x| ≤ |f x - f 0| + |f 0| := by
      simpa [sub_add_cancel] using abs_add_le (f x - f 0) (f 0)
    dsimp [Mf]
    linarith
  have hh_bound : ∀ x ∈ B, |h x| ≤ Mh := by
    intro x hx
    have hxR : dist x (0 : DataSpace m) ≤ R := (Metric.mem_closedBall).mp hx
    have hdist_h : |h x - h 0| ≤ (Kh : ℝ) * R := by
      have h := hKh.dist_le_mul x hx 0 hzeroB
      rw [Real.dist_eq] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hxR (NNReal.coe_nonneg Kh))
    have htri : |h x| ≤ |h x - h 0| + |h 0| := by
      simpa [sub_add_cancel] using abs_add_le (h x - h 0) (h 0)
    dsimp [Mh]
    linarith
  have hB_dist : ∀ x ∈ B, ∀ y ∈ B, dist (g x) (g y) ≤ L * dist x y := by
    intro x hx y hy
    rw [Real.dist_eq]
    have hd_f : |f x - f y| ≤ (Kf : ℝ) * dist x y := by
      have h := hKf.dist_le_mul x hx y hy
      simpa [Real.dist_eq] using h
    have hd_h : |h x - h y| ≤ (Kh : ℝ) * dist x y := by
      have h := hKh.dist_le_mul x hx y hy
      simpa [Real.dist_eq] using h
    have hprod1 : |h x| * |f x - f y| ≤ Mh * ((Kf : ℝ) * dist x y) :=
      mul_le_mul (hh_bound x hx) hd_f (abs_nonneg _) hMh_nonneg
    have hprod2 : |f y| * |h x - h y| ≤ Mf * ((Kh : ℝ) * dist x y) :=
      mul_le_mul (hf_bound y hy) hd_h (abs_nonneg _) hMf_nonneg
    have htri : |g x - g y| ≤ |h x| * |f x - f y| + |f y| * |h x - h y| := by
      have hident : g x - g y = h x * (f x - f y) + f y * (h x - h y) := by
        dsimp [g]
        ring
      calc
        |g x - g y| ≤ |h x * (f x - f y)| + |f y * (h x - h y)| := by
          rw [hident]
          exact abs_add_le _ _
        _ = |h x| * |f x - f y| + |f y| * |h x - h y| := by
          rw [abs_mul, abs_mul]
    calc
      |g x - g y| ≤ |h x| * |f x - f y| + |f y| * |h x - h y| := htri
      _ ≤ Mh * ((Kf : ℝ) * dist x y) + Mf * ((Kh : ℝ) * dist x y) :=
        add_le_add hprod1 hprod2
      _ = L * dist x y := by
        dsimp [L]
        ring
  have hB_lip : LipschitzOnWith L.toNNReal g B := LipschitzOnWith.of_dist_le' hB_dist
  have hzero_of_gt : ∀ z : DataSpace m, r < dist z (0 : DataSpace m) → g z = 0 := by
    intro z hz
    have hz_not_mem : z ∉ closure (Function.support h) := by
      intro hmem
      have hzball := hr hmem
      rw [Metric.mem_closedBall] at hzball
      linarith
    have hz0 : h z = 0 := by
      by_contra hne
      exact hz_not_mem (subset_closure (show z ∈ Function.support h from hne))
    simp [g, hz0]
  have hmixed : ∀ a ∈ B, ∀ b, b ∉ B → dist (g a) (g b) ≤ L * dist a b := by
    intro a ha b hb
    have haR : dist a (0 : DataSpace m) ≤ R := (Metric.mem_closedBall).mp ha
    have hbR : R < dist b (0 : DataSpace m) := by
      by_contra hle
      exact hb (by simpa [B, Metric.mem_closedBall] using le_of_not_gt hle)
    let φ : ℝ → ℝ := fun t => dist (a + t • (b - a)) (0 : DataSpace m)
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      continuity
    have hφ0 : φ 0 ≤ R := by
      simpa [φ] using haR
    have hφ1 : R ≤ φ 1 := by
      simpa [φ] using le_of_lt hbR
    have hRmem : R ∈ Set.Icc (φ 0) (φ 1) := ⟨hφ0, hφ1⟩
    obtain ⟨t, htmem, htval⟩ :=
      intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont.continuousOn hRmem
    have ht0 : 0 ≤ t := htmem.1
    have ht1 : t ≤ 1 := htmem.2
    let z : DataSpace m := a + t • (b - a)
    have hz_norm : dist z (0 : DataSpace m) = R := by
      simpa [z, φ] using htval
    have hzB : z ∈ B := by
      simpa [B, Metric.mem_closedBall] using hz_norm.le
    have hgz : g z = 0 := hzero_of_gt z (by rw [hz_norm]; exact hR_gt_r)
    have hgb : g b = 0 := hzero_of_gt b (lt_trans hR_gt_r hbR)
    have hdist_az : dist a z ≤ dist a b := by
      have hdiff : a - z = t • (a - b) := by
        ext i
        dsimp [z]
        ring
      have heq : dist a z = t * dist a b := by
        rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0]
      rw [heq]
      calc
        t * dist a b ≤ 1 * dist a b :=
          mul_le_mul_of_nonneg_right ht1 (dist_nonneg)
        _ = dist a b := one_mul _
    have hzbound : dist (g a) (g z) ≤ L * dist a z := hB_dist a ha z hzB
    calc
      dist (g a) (g b) = dist (g a) (g z) := by rw [hgz, hgb]
      _ ≤ L * dist a z := hzbound
      _ ≤ L * dist a b := mul_le_mul_of_nonneg_left hdist_az hL_nonneg
  have h_global_dist : ∀ x y : DataSpace m, dist (g x) (g y) ≤ L * dist x y := by
    intro x y
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · exact hB_dist x hx y hy
      · exact hmixed x hx y hy
    · by_cases hy : y ∈ B
      · calc
          dist (g x) (g y) = dist (g y) (g x) := dist_comm _ _
          _ ≤ L * dist y x := hmixed y hy x hx
          _ = L * dist x y := by rw [dist_comm y x]
      · have hxR : R < dist x (0 : DataSpace m) := by
          by_contra hle
          exact hx (by simpa [B, Metric.mem_closedBall] using le_of_not_gt hle)
        have hyR : R < dist y (0 : DataSpace m) := by
          by_contra hle
          exact hy (by simpa [B, Metric.mem_closedBall] using le_of_not_gt hle)
        have hgx : g x = 0 := hzero_of_gt x (lt_trans hR_gt_r hxR)
        have hgy : g y = 0 := hzero_of_gt y (lt_trans hR_gt_r hyR)
        rw [hgx, hgy, dist_self]
        exact mul_nonneg hL_nonneg (dist_nonneg)
  have h_lip : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le' h_global_dist
  exact ⟨L.toNNReal, h_lip, h_supp⟩
  /- @proof-region region.target-node.session.ae3b41b2f1195963 end -/

end Statlib.Imported

