import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa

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

theorem paper_c3ab47a9c8b24320b4e5e42219b96daa {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : Measure (HKSpace m)) (hmu : HKModelLaw mu) :
    HKH1Pairs lam mu ⊆ HKTangent lam mu
:= by
  /- @proof-region region.root.6b1f2af2f2db begin -/
  letI : IsProbabilityMeasure mu := hmu.1
  have hac := hmu.2.1
  intro q hq
  rcases hq with ⟨f, ⟨v, ⟨hv, hvfin⟩, hva⟩, u, hu, hua, rfl⟩
  have huv : u =ᶠ[ae mu] v := by
    filter_upwards [mu.support_mem_ae, hua, hva] with x hx hxu hxv
    exact (hxu hx).trans (hxv hx).symm
  have hgrad := hk_gradient_ae_congr_117a349e mu hac u v hu hv huv
  have hfin : hkEnergySq lam mu u < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hvfin
    filter_upwards [huv, hgrad] with x hx hg
    change ENNReal.ofReal (lam * (u x)^2 + (1-lam) * ‖hkGradient u x‖^2) =
      ENNReal.ofReal (lam * (v x)^2 + (1-lam) * ‖hkGradient v x‖^2)
    rw [hx, hg]
  have gradMeas (w : HKSpace m → ℝ) : Measurable (hkGradient w) := by
    exact (EuclideanSpace.measurableEquiv (Fin m)).symm.measurable.comp
      (measurable_pi_lambda _ fun k => measurable_fderiv_apply_const ℝ w (EuclideanSpace.single k 1))
  refine ⟨fun _ => hu.continuous.measurable.aestronglyMeasurable,
    fun _ => (gradMeas u).aestronglyMeasurable, hfin, ?_⟩
  intro eps heps
  have normSq {F : Type} [SeminormedAddCommGroup F] (w : HKSpace m → F) :
      (∫⁻ x, ‖w x‖ₑ ^ (2 : ℕ) ∂mu) = eLpNorm w 2 mu ^ (2 : ℕ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
    rw [ENNReal.toReal_ofNat]
    have hpow (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast z 2
    simpa only [hpow] using
      (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := mu) (f := w) (q := 2) (by norm_num))
  have splitEnergy (a : HKSpace m → ℝ) (b : HKSpace m → HKSpace m)
      (ha : Measurable a) (hb : Measurable b) :
      hkFieldEnergySq lam mu (a, b) =
        ENNReal.ofReal lam * eLpNorm a 2 mu ^ (2 : ℕ) +
        ENNReal.ofReal (1 - lam) * eLpNorm b 2 mu ^ (2 : ℕ) := by
    have ha' : Measurable (fun x => ‖a x‖ₑ ^ (2 : ℕ)) := ha.enorm.pow_const _
    have hb' : Measurable (fun x => ‖b x‖ₑ ^ (2 : ℕ)) := hb.enorm.pow_const _
    calc
      _ = ∫⁻ x, ENNReal.ofReal lam * ‖a x‖ₑ ^ (2 : ℕ) +
          ENNReal.ofReal (1 - lam) * ‖b x‖ₑ ^ (2 : ℕ) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [] with x
        change ENNReal.ofReal (lam * (a x)^2 + (1-lam) * ‖b x‖^2) = _
        rw [ENNReal.ofReal_add (mul_nonneg hlam0 (sq_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg _)),
            ENNReal.ofReal_mul hlam0, ENNReal.ofReal_mul (sub_nonneg.mpr hlam1),
            ← sq_abs (a x), ← Real.norm_eq_abs,
            ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.ofReal_pow (norm_nonneg _) 2,
            ofReal_norm, ofReal_norm]
      _ = _ := by
        rw [lintegral_add_left (measurable_const.mul ha'),
          lintegral_const_mul _ ha', lintegral_const_mul _ hb', normSq, normSq]
  have hsplit := splitEnergy u (hkGradient u) hu.continuous.measurable (gradMeas u)
  change hkFieldEnergySq lam mu (u, hkGradient u) < ∞ at hfin
  rw [hsplit] at hfin
  have unweight {c A : ℝ≥0∞} (hc : 0 < c) (h : c * A ^ (2 : ℕ) < ∞) : A < ∞ := by
    refine lt_top_iff_ne_top.mpr (fun hA => h.ne ?_)
    rw [hA, ENNReal.top_pow (by decide)]
    exact ENNReal.mul_eq_top.mpr (Or.inl ⟨ne_of_gt hc, rfl⟩)
  have hu2 (h : 0 < lam) : MemLp u 2 mu :=
    ⟨hu.continuous.measurable.aestronglyMeasurable,
      unweight (ENNReal.ofReal_pos.mpr h) (lt_of_le_of_lt le_self_add hfin)⟩
  have hg2 (h : lam < 1) : MemLp (hkGradient u) 2 mu :=
    ⟨(gradMeas u).aestronglyMeasurable,
      unweight (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)) (lt_of_le_of_lt le_add_self hfin)⟩
  have subTri {F : Type} [NormedAddCommGroup F] {a b c : HKSpace m → F}
      (hab : AEStronglyMeasurable (fun x => a x - b x) mu)
      (hbc : AEStronglyMeasurable (fun x => b x - c x) mu) :
      eLpNorm (fun x => a x - c x) 2 mu ≤
        eLpNorm (fun x => a x - b x) 2 mu + eLpNorm (fun x => b x - c x) 2 mu := by
    have heq : (fun x => a x - c x) = (fun x => a x - b x) + (fun x => b x - c x) := by
      funext x
      change a x - c x = (a x - b x) + (b x - c x)
      abel
    rw [heq]
    have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    let ab : HKSpace m → F := fun x => a x - b x
    let bc : HKSpace m → F := fun x => b x - c x
    change eLpNorm (ab + bc) 2 mu ≤ eLpNorm ab 2 mu + eLpNorm bc 2 mu
    have hab' : AEStronglyMeasurable ab mu := hab
    have hbc' : AEStronglyMeasurable bc mu := hbc
    have hh := @eLpNorm_add_le (HKSpace m) F _ _ _ (2 : ℝ≥0∞) mu ab bc hab' hbc' hp
    exact hh
  have normSubComm {F : Type} [NormedAddCommGroup F] (a b : HKSpace m → F) :
      eLpNorm (fun x => a x - b x) 2 mu = eLpNorm (fun x => b x - a x) 2 mu := by
    have h : (fun x => a x - b x) = -(fun x => b x - a x) := by
      funext x
      change a x - b x = -(b x - a x)
      rw [neg_sub]
    rw [h, eLpNorm_neg]
  have eventuallySmall {l : Filter ℝ} {A : ℝ → ℝ≥0∞}
      (hA : Filter.Tendsto A l (nhds 0)) {d : ℝ} (hd : 0 < d) :
      ∀ᶠ s in l, A s < ENNReal.ofReal d :=
    hA.eventually_lt tendsto_const_nhds (ENNReal.ofReal_pos.mpr hd)
  have closeSum {A B : ℝ≥0∞} {d : ℝ} (hd : 0 < d)
      (hA : A < ENNReal.ofReal (d / 2)) (hB : B < ENNReal.ofReal (d / 2)) :
      A + B < ENNReal.ofReal d := by
    have hd' : 0 ≤ d / 2 := by linarith
    have h := ENNReal.add_lt_add hA hB
    rw [← ENNReal.ofReal_add hd' hd', show d / 2 + d / 2 = d by ring] at h
    exact h
  have approx (w : HKSpace m → ℝ) (hw : LocallyLipschitz w) (hw2 : MemLp w 2 mu)
      (needGrad : Prop) (hwG : needGrad → MemLp (hkGradient w) 2 mu)
      (d : ℝ) (hd : 0 < d) :
      ∃ g : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        eLpNorm (fun x => g x - w x) 2 mu < ENNReal.ofReal d ∧
        (needGrad → eLpNorm (fun x => hkGradient g x - hkGradient w x) 2 mu < ENNReal.ofReal d) := by
    let wR (R : ℝ) (x : HKSpace m) : ℝ := w x * max 0 (min 1 (2 - ‖x‖ / R))
    obtain ⟨hcut, hcv, hcg⟩ := hk_radial_cutoff_l2_74343f63 m mu hac w hw hw2
    have hsmall : 0 < d / 2 := by linarith
    have hG : ∀ᶠ R : ℝ in Filter.atTop, needGrad →
        eLpNorm (fun x => hkGradient (wR R) x - hkGradient w x) 2 mu <
          ENNReal.ofReal (d / 2) := by
      by_cases h : needGrad
      · have hlim := (hcg (hwG h)).2
        filter_upwards [eventuallySmall hlim hsmall] with R hR _ using hR
      · filter_upwards [] with R hn using (h hn).elim
    obtain ⟨R, hR, hRv, hRg⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
      ((eventuallySmall hcv hsmall).and hG)).exists
    obtain ⟨⟨L, hLip⟩, hcompact, _⟩ := hcut R hR
    have hLip' : LipschitzWith L (wR R) := hLip
    obtain ⟨z, hz, hzv, hzg⟩ :=
      hk_mollify_compact_lipschitz_13e370c7 mu hac (wR R) ⟨L, hLip'⟩ hcompact
    have htpos : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htv, htg⟩ := (htpos.and
      ((eventuallySmall hzv hsmall).and (eventuallySmall hzg hsmall))).exists
    obtain ⟨hs, hc, _, _⟩ := hz t ht
    have hgMeas : Measurable (z t) := hs.continuous.measurable
    have hrMeas : Measurable (wR R) := hLip'.continuous.measurable
    have hwMeas : Measurable w := hw.continuous.measurable
    refine ⟨z t, hs, hc, ?_, ?_⟩
    · exact lt_of_le_of_lt
        (subTri (hgMeas.sub hrMeas).aestronglyMeasurable (hrMeas.sub hwMeas).aestronglyMeasurable)
        (closeSum hd htv hRv)
    · intro h
      exact lt_of_le_of_lt
        (subTri ((gradMeas (z t)).sub (gradMeas (wR R))).aestronglyMeasurable
          ((gradMeas (wR R)).sub (gradMeas w)).aestronglyMeasurable)
        (closeSum hd htg (hRg h))
  let d := eps / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hApprox : ∃ g : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (0 < lam → eLpNorm (fun x => g x - u x) 2 mu < ENNReal.ofReal d) ∧
      (lam < 1 → eLpNorm (fun x => hkGradient g x - hkGradient u x) 2 mu < ENNReal.ofReal d) := by
    by_cases hpos : 0 < lam
    · obtain ⟨g, hs, hc, hval, hgr⟩ := approx u hu (hu2 hpos) (lam < 1) hg2 d hd
      exact ⟨g, hs, hc, fun _ => hval, hgr⟩
    · have hlt : lam < 1 := lt_of_le_of_lt (le_of_not_gt hpos) (by norm_num)
      let wM (M : ℝ) (x : HKSpace m) : ℝ := M * Real.arctan (u x / M)
      obtain ⟨htr, hlim⟩ := hk_arctan_gradient_truncation_ca555b90 mu hac u hu (hg2 hlt)
      have hd' : 0 < d / 2 := by linarith
      obtain ⟨M, hM, hMg⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
        (eventuallySmall hlim hd')).exists
      obtain ⟨hw, hw2, hwg⟩ := htr M hM
      obtain ⟨g, hs, hc, _, hgg⟩ :=
        approx (wM M) hw hw2 True (fun _ => hwg) (d / 2) hd'
      refine ⟨g, hs, hc, fun h => (hpos h).elim, fun _ => ?_⟩
      exact lt_of_le_of_lt
        (subTri ((gradMeas g).sub (gradMeas (wM M))).aestronglyMeasurable
          ((gradMeas (wM M)).sub (gradMeas u)).aestronglyMeasurable)
        (closeSum hd (hgg trivial) hMg)
  obtain ⟨g, hs, hc, hval, hgr⟩ := hApprox
  have bound {c : ℝ} {A : ℝ≥0∞} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
      (hA : 0 < c → A < ENNReal.ofReal d) :
      ENNReal.ofReal c * A ^ (2 : ℕ) ≤ ENNReal.ofReal (d ^ 2) := by
    by_cases hz : c = 0
    · simp [hz]
    · have hc' : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hz)
      have hcle : ENNReal.ofReal c ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hc1
      calc
        _ ≤ 1 * A ^ (2 : ℕ) := mul_le_mul_right' hcle _
        _ = A ^ (2 : ℕ) := one_mul _
        _ ≤ ENNReal.ofReal d ^ (2 : ℕ) := pow_le_pow_left' (hA hc').le _
        _ = _ := (ENNReal.ofReal_pow hd.le 2).symm
  have hva' (h : 0 < lam) : eLpNorm (fun x => u x - g x) 2 mu < ENNReal.ofReal d := by
    rw [normSubComm u g]
    exact hval h
  have hgr' (h : 0 < 1 - lam) :
      eLpNorm (fun x => hkGradient u x - hkGradient g x) 2 mu < ENNReal.ofReal d := by
    rw [normSubComm (hkGradient u) (hkGradient g)]
    exact hgr (sub_pos.mp h)
  refine ⟨g, hs, hc, ?_⟩
  change hkFieldEnergySq lam mu
    ((fun x => u x - g x), (fun x => hkGradient u x - hkGradient g x)) < _
  rw [splitEnergy _ _ (hu.continuous.measurable.sub hs.continuous.measurable)
    ((gradMeas u).sub (gradMeas g))]
  calc
    _ ≤ ENNReal.ofReal (d ^ 2) + ENNReal.ofReal (d ^ 2) :=
      add_le_add (bound hlam0 hlam1 hva')
        (bound (sub_nonneg.mpr hlam1) (by linarith) hgr')
    _ = ENNReal.ofReal (d ^ 2 + d ^ 2) :=
      (ENNReal.ofReal_add (sq_nonneg d) (sq_nonneg d)).symm
    _ < ENNReal.ofReal (eps ^ 2) := by
      have hp : 0 < eps ^ 2 := by positivity
      apply (ENNReal.ofReal_lt_ofReal_iff hp).mpr
      dsimp [d]
      nlinarith
  /- @proof-region region.root.6b1f2af2f2db end -/

end

end Statlib.Imported

