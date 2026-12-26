import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3000388346_0f0f8d56_1729e353
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3024044276_008dceda_4de69889

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa


open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_gradient_ae_congr_117a349e : ∀ {m : ℕ}
    (mu : Measure (HKSpace m))
    (hmu : mu.AbsolutelyContinuous (volume : Measure (HKSpace m)))
    (u v : HKSpace m → ℝ) (hu : LocallyLipschitz u) (hv : LocallyLipschitz v)
    (huv : ∀ᵐ x : HKSpace m ∂mu, u x = v x),
    ∀ᵐ x : HKSpace m ∂mu, hkGradient u x = hkGradient v x := by
  /- @proof-region region.target-node.session.b0e8815d4ba14b11 begin -/
  intro m mu hmu u v hu hv huv
  classical
  by_cases hm : m = 0
  · subst m
    exact Filter.Eventually.of_forall fun x => Subsingleton.elim _ _
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let A : Set (HKSpace m) := {x | u x = v x}
  have hA : MeasurableSet A := (isClosed_eq hu.continuous hv.continuous).measurableSet
  have hden : ∀ᵐ x ∂mu, Filter.Tendsto
      (fun r : ℝ => (volume : Measure (HKSpace m)).real (A ∩ Metric.ball x r) /
        (volume : Measure (HKSpace m)).real (Metric.ball x r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (statopia_math_node_3024044276_008dceda m hmpos A hA.nullMeasurableSet).1
    have hh := (ae_restrict_iff' hA).mp h
    filter_upwards [hmu.ae_le hh, huv] with x hx he
    exact hx he
  have hdiff : ∀ (f : HKSpace m → ℝ), LocallyLipschitz f →
      ∀ᵐ x ∂(volume : Measure (HKSpace m)), DifferentiableAt ℝ f x := by
    intro f hf
    let g : HKSpace m → HKSpace 1 := fun x => EuclideanSpace.single 0 (f x)
    have hdg (a b : HKSpace m) : dist (g a) (g b) = dist (f a) (f b) := by
      have hs : g a - g b = EuclideanSpace.single 0 (f a - f b) := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        change (g a).ofLp 0 - (g b).ofLp 0 = _
        simp [g, EuclideanSpace.single_apply]
      rw [dist_eq_norm, dist_eq_norm, hs, EuclideanSpace.norm_single]
    have hballs : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (HKSpace m)),
        x ∈ Metric.ball (0 : HKSpace m) (n : ℝ) → DifferentiableAt ℝ f x := by
      intro n
      let s := Metric.ball (0 : HKSpace m) (n : ℝ)
      have hs : IsOpen s := Metric.isOpen_ball
      obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (ProperSpace.isCompact_closedBall (0 : HKSpace m) (n : ℝ)) hf.locallyLipschitzOn
      have hfK : LipschitzOnWith K f s := hK.mono Metric.ball_subset_closedBall
      have hgK : LipschitzOnWith K g s := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a ha b hb
        rw [hdg]
        exact (lipschitzOnWith_iff_dist_le_mul.mp hfK) a ha b hb
      have hg := (ae_restrict_iff' hs.measurableSet).mp
        (statopia_math_node_3000388346_0f0f8d56 m 1 hmpos (by decide) s hs g K hgK)
      filter_upwards [hg] with x hx hxs
      have hd := (hx hxs).differentiableAt (hs.mem_nhds hxs)
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp x hd
      have heq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ g = f := by
        funext y
        change (EuclideanSpace.single (0 : Fin 1) (f y)).ofLp 0 = f y
        simp [EuclideanSpace.single_apply]
      rwa [heq] at hc
    filter_upwards [ae_all_iff.mpr hballs] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : HKSpace m))
    exact hx n hn
  have hlocal : ∀ x : HKSpace m, u x = v x →
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      Filter.Tendsto (fun r : ℝ => (volume : Measure (HKSpace m)).real
        (A ∩ Metric.ball x r) / (volume : Measure (HKSpace m)).real (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) →
      fderiv ℝ u x = fderiv ℝ v x := by
    intro x he hdu hdv hd
    let T := fderiv ℝ u x - fderiv ℝ v x
    suffices hT : T = 0 by
      exact sub_eq_zero.mp hT
    by_contra hnT
    have hw : ∃ w : HKSpace m, T w ≠ 0 := by
      by_contra! h
      apply hnT
      ext w
      exact h w
    obtain ⟨w, hw⟩ := hw
    let a : ℝ := |T w|
    have ha : 0 < a := abs_pos.mpr hw
    let δ : ℝ := a / (2 * (‖T‖ + 1))
    have hδ : 0 < δ := by positivity
    have hδT : δ * (‖T‖ + 1) = a / 2 := by
      have hh : ‖T‖ + 1 ≠ 0 := by positivity
      dsimp [δ]
      field_simp
    have hδbound : ‖T‖ * δ ≤ a / 2 := by
      nlinarith
    let C : ℝ := ‖w‖ + δ
    have hC : 0 < C := by positivity
    let b : ℝ := a / (2 * C)
    have hb : 0 < b := by positivity
    have hbC : b * C = a / 2 := by
      dsimp [b]
      field_simp
    have hder : HasFDerivAt (u - v) T x := hdu.hasFDerivAt.sub hdv.hasFDerivAt
    obtain ⟨ε, hε, hrem⟩ := Metric.eventually_nhds_iff.mp
      ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hder).bound hb)
    have hhole (r : ℝ) (hr : 0 < r) (hrε : C * r < ε) :
        Metric.ball (x + r • w) (δ * r) ⊆ Metric.ball x (C * r) ∧
        Disjoint (A ∩ Metric.ball x (C * r)) (Metric.ball (x + r • w) (δ * r)) := by
      have hnear (z : HKSpace m) (hz : z ∈ Metric.ball (x + r • w) (δ * r)) :
          ‖z - x‖ < C * r := by
        have hzd : ‖z - (x + r • w)‖ < δ * r := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hz
        calc
          ‖z - x‖ = ‖(z - (x + r • w)) + r • w‖ := by congr 1 <;> abel
          _ ≤ ‖z - (x + r • w)‖ + ‖r • w‖ := norm_add_le _ _
          _ < C * r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; dsimp [C]; nlinarith
      refine ⟨fun z hz => by simpa only [Metric.mem_ball, dist_eq_norm] using hnear z hz, ?_⟩
      rw [Set.disjoint_left]
      intro z hz hzs
      have hzd : ‖z - (x + r • w)‖ < δ * r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hzs
      have hnear' := hnear z hzs
      have harg : dist (z - x) 0 < ε := by
        simpa only [dist_eq_norm, sub_zero] using hnear'.trans hrε
      have hsmall := hrem harg
      have hzx : x + (z - x) = z := by abel
      have hze : u z = v z := hz.1
      change ‖(u (x + (z - x)) - v (x + (z - x))) - (u x - v x) - T (z - x)‖ ≤ _ at hsmall
      rw [hzx, sub_eq_zero.mpr hze, sub_eq_zero.mpr he, sub_zero, zero_sub, norm_neg] at hsmall
      have hsmall' : ‖T (z - x)‖ < (a / 2) * r := by
        calc
          _ ≤ b * ‖z - x‖ := hsmall
          _ < b * (C * r) := mul_lt_mul_of_pos_left hnear' hb
          _ = (a / 2) * r := by rw [← mul_assoc, hbC]
      have hbound : ‖T (z - (x + r • w))‖ ≤ (a / 2) * r := by
        calc
          _ ≤ ‖T‖ * ‖z - (x + r • w)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (δ * r) := mul_le_mul_of_nonneg_left hzd.le (norm_nonneg _)
          _ ≤ (a / 2) * r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδbound hr.le
      have hid : r • w = (z - x) - (z - (x + r • w)) := by abel
      have hlarge : r * a ≤ ‖T (z - x)‖ + ‖T (z - (x + r • w))‖ := by
        calc
          r * a = ‖T (r • w)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; rfl
          _ ≤ ‖T (z - x)‖ + ‖T (z - (x + r • w))‖ := by
            have hmap : T (r • w) = T (z - x) - T (z - (x + r • w)) := by
              calc
                T (r • w) = T ((z - x) - (z - (x + r • w))) := congrArg T hid
                _ = _ := map_sub T _ _
            rw [hmap]
            exact norm_sub_le (T (z - x)) (T (z - (x + r • w)))
      linarith
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hmpos
    let V : Measure (HKSpace m) := volume
    let K : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
    have hK : 0 < K := by
      dsimp [K]
      exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
    have hvol (y : HKSpace m) (s : ℝ) (hs : 0 ≤ s) :
        V.real (Metric.ball y s) = s ^ m * K := by
      change (volume (Metric.ball y s)).toReal = _
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal hK.le]
    let q : ℝ := (δ / C) ^ m
    have hq : 0 < q := pow_pos (div_pos hδ hC) _
    have hd' : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        1 - q < V.real (A ∩ Metric.ball x R) / V.real (Metric.ball x R) :=
      hd.eventually (Ioi_mem_nhds (by linarith : 1 - q < 1))
    have hp : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < R := self_mem_nhdsWithin
    have hlt : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < ε :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hε)
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨R, hratio, hR, hRε⟩ := (hd'.and (hp.and hlt)).exists
    let r := R / C
    have hr : 0 < r := div_pos hR hC
    have hCr : C * r = R := by
      dsimp [r]
      field_simp
    have hdisj := hhole r hr (hCr ▸ hRε)
    rw [hCr] at hdisj
    let B := Metric.ball x R
    let D := Metric.ball (x + r • w) (δ * r)
    have hBfin : V B < ⊤ := measure_ball_lt_top
    have hDfin : V D < ⊤ := measure_ball_lt_top
    have hABfin : V (A ∩ B) < ⊤ := (measure_mono Set.inter_subset_right).trans_lt hBfin
    have hadd : V.real (A ∩ B) + V.real D ≤ V.real B := by
      rw [← measureReal_union hdisj.2 Metric.isOpen_ball.measurableSet hABfin.ne hDfin.ne]
      exact measureReal_mono (Set.union_subset Set.inter_subset_right hdisj.1) hBfin.ne
    have hD : V.real D = q * V.real B := by
      have hrad : δ * r = (δ / C) * R := by dsimp [r]; ring
      change V.real (Metric.ball (x + r • w) (δ * r)) = q * V.real (Metric.ball x R)
      rw [hvol _ _ (mul_nonneg hδ.le hr.le), hvol _ _ hR.le, hrad, mul_pow, mul_assoc]
    have hBpos : 0 < V.real B := by
      change 0 < V.real (Metric.ball x R)
      rw [hvol _ _ hR.le]
      positivity
    have hh := (lt_div_iff₀ hBpos).mp hratio
    change (1 - q) * V.real B < V.real (A ∩ B) at hh
    rw [hD] at hadd
    linarith
  filter_upwards [huv, hmu.ae_le (hdiff u hu), hmu.ae_le (hdiff v hv), hden] with x he hdu hdv hd
  unfold hkGradient
  rw [hlocal x he hdu hdv hd]
  /- @proof-region region.target-node.session.b0e8815d4ba14b11 end -/

end

end Statlib.Imported

