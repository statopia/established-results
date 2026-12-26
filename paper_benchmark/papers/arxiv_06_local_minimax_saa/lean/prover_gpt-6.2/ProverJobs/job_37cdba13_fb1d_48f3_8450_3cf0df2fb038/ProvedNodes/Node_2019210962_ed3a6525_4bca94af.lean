import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem smooth_support_quadratic_remainder_ed3a6525 : ∀ (d : ℕ) (Omega : Set (Vec d)) (hCompact : IsCompact Omega)
    (mu a : Vec d) (ha : a ∈ LocalGaussianRegret.argmax Omega mu)
    (hSmooth : ∃ U : Set (Vec d), IsOpen U ∧ mu ∈ U ∧
      ContDiffOn ℝ 2 (LocalGaussianRegret.support Omega) U),
    let f : Vec d → ℝ := LocalGaussianRegret.support Omega
    let H : Mat d := LocalGaussianRegret.hessian f mu
    let qH : Vec d → ℝ := LocalGaussianRegret.quadratic H
    let r : Vec d → ℝ := fun h => f (mu + h) - f mu - inner ℝ a h
    (H.transpose = H ∧ ∀ v : Vec d, 0 ≤ qH v) ∧
      (∀ M : ℝ, 0 < M → ∃ eM : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ eM k) ∧ Tendsto eM atTop (𝓝 (0 : ℝ)) ∧
          (∀ᶠ k : ℕ in atTop, ∀ v : Vec d, ‖v‖ ≤ M →
            let n : ℕ := k + 1
            |(n : ℝ) * r ((Real.sqrt (n : ℝ))⁻¹ • v) - qH v / 2| ≤ eM k)) := by
  /- @proof-region region.target-node.session.01de68fa85064a1d begin -/
  intro d Omega hCompact mu a ha hSmooth f H qH r
  obtain ⟨U, hU, hmu, hC⟩ := hSmooth
  have hAt : ContDiffAt ℝ 2 f mu := hC.contDiffAt (hU.mem_nhds hmu)
  change a ∈ Omega ∧ inner ℝ a mu = f mu at ha
  have hbelow (z : Vec d) : inner ℝ a z ≤ f z := by
    have hc : Continuous (fun w : Vec d => inner ℝ w z) :=
      continuous_inner.comp (continuous_id.prodMk continuous_const)
    have hb : BddAbove (Set.range (fun w : {v : Vec d // v ∈ Omega} =>
        inner ℝ (w : Vec d) z)) := by
      have he : Set.range (fun w : {v : Vec d // v ∈ Omega} =>
          inner ℝ (w : Vec d) z) = (fun w : Vec d => inner ℝ w z) '' Omega := by
        ext t
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨w, w.property, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, hw⟩, rfl⟩
      rw [he]
      exact (hCompact.image hc).bddAbove
    exact le_ciSup hb ⟨a, ha.1⟩
  have hr (h : Vec d) : 0 ≤ r h := by
    have hh := hbelow (mu + h)
    rw [inner_add_right, ha.2] at hh
    change 0 ≤ f (mu + h) - f mu - inner ℝ a h
    linarith
  let L := (InnerProductSpace.toDual ℝ (Vec d)) a
  have hL (z : Vec d) : L z = inner ℝ a z := InnerProductSpace.toDual_apply_apply
  have hdf : fderiv ℝ f mu = L := by
    have hmin : IsLocalMin (fun z => f z - L z) mu := by
      filter_upwards [] with z
      rw [hL, hL, ha.2]
      linarith [hbelow z]
    have hD := (hAt.differentiableAt (by norm_num)).hasFDerivAt
    exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hD.sub L.hasFDerivAt))
  let B := iteratedFDeriv ℝ 2 f mu
  let E (i : Fin d) : Vec d := EuclideanSpace.single i 1
  have hBsym : ∀ x y : Vec d, B ![y, x] = B ![x, y] := by
    intro x y
    have hs := isSymmSndFDerivAt_iff_iteratedFDeriv.mp
      (hAt.isSymmSndFDerivAt (by norm_num))
    change ContinuousMultilinearMap.domDomCongr Fin.revPerm B = B at hs
    have hh : (ContinuousMultilinearMap.domDomCongr Fin.revPerm B) ![x, y] = B ![x, y] :=
      congrArg (fun b => b ![x, y]) hs
    rw [ContinuousMultilinearMap.domDomCongr_apply] at hh
    have he : (fun i : Fin 2 => (![x, y] : Fin 2 → Vec d) (Fin.revPerm i)) = ![y, x] := by
      funext i
      fin_cases i <;> rfl
    rwa [he] at hh
  have hHsym : H.transpose = H := by
    funext i j
    exact hBsym (E i) (E j)
  have hscale (c : ℝ) (v : Vec d) : B (fun _ => c • v) = c ^ 2 * B (fun _ => v) := by
    rw [B.map_smul_univ (fun _ => c) (fun _ => v)]
    simp [pow_two]
  let D := fderiv ℝ (fderiv ℝ f) mu
  have hB (x y : Vec d) : B ![x, y] = D x y :=
    iteratedFDeriv_two_apply f mu ![x, y]
  have hDsym (x y : Vec d) : D y x = D x y := by
    rw [← hB y x, ← hB x y]
    exact hBsym x y
  have hdiag (v : Vec d) : B (fun _ => v) = D v v :=
    iteratedFDeriv_two_apply f mu _
  have hcoords (v : Vec d) : (∑ i, v.ofLp i • E i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, E] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hq (v : Vec d) : qH v = D v v := by
    change (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * H i j * v.ofLp j) = D v v
    conv_rhs => rw [← hcoords v]
    simp only [map_sum, ContinuousLinearMap.map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hij : H i j = D (E i) (E j) := hB _ _
    rw [hij, hDsym (E i) (E j)]
    ring
  have hTaylor (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ h : Vec d, ‖h‖ < δ → |r h - qH h / 2| ≤ ε * ‖h‖ ^ 2 := by
    have hD : HasFDerivAt (fderiv ℝ f) D mu :=
      ((hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have ho := hasFDerivAtFilter_iff_isLittleO.mp (hD.hasFDerivAtFilter le_rfl)
    have hv := Asymptotics.isLittleO_iff.mp ho hε
    obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hv
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hmu)
    refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
    intro h hh
    have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_left _ _)
    have hhρ : ‖h‖ < ρ := lt_of_lt_of_le hh (min_le_right _ _)
    let F (z : Vec d) := f z - f mu - L (z - mu) - (1 / 2 : ℝ) * D (z - mu) (z - mu)
    let G (z : Vec d) := fderiv ℝ f z - L - D (z - mu)
    have hderiv (z : Vec d) (hz : z ∈ Metric.closedBall mu ‖h‖) : HasFDerivAt F (G z) z := by
      have hzU := hρU (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hhρ))
      have hf := ((hC.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)).hasFDerivAt
      have ht : HasFDerivAt (fun y : Vec d => y - mu) (ContinuousLinearMap.id ℝ (Vec d)) z :=
        (hasFDerivAt_id z).sub_const mu
      have hlin : HasFDerivAt (fun y : Vec d => L (y - mu)) L z := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp z ht
      have hinner : HasFDerivAt (fun y : Vec d => D (y - mu)) D z := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using D.hasFDerivAt.comp z ht
      have hp := (hinner.clm_apply ht).const_smul (1 / 2 : ℝ)
      have hpeq : (1 / 2 : ℝ) • ((D (z - mu)).comp (ContinuousLinearMap.id ℝ (Vec d)) +
          D.flip (z - mu)) = D (z - mu) := by
        ext u
        change (1 / 2 : ℝ) * (D (z - mu) u + D u (z - mu)) = D (z - mu) u
        rw [hDsym (z - mu) u]
        ring
      rw [hpeq] at hp
      exact ((hf.sub_const (f mu)).fun_sub hlin).fun_sub hp
    have hnorm (z : Vec d) (hz : z ∈ Metric.closedBall mu ‖h‖) : ‖G z‖ ≤ ε * ‖h‖ := by
      have hz' := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at hz'
      have hx := hδbound (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hhδ)
      change ‖fderiv ℝ f z - fderiv ℝ f mu - D (z - mu)‖ ≤ ε * ‖z - mu‖ at hx
      rw [hdf] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left hz' hε.le)
    have hx : mu ∈ Metric.closedBall mu ‖h‖ := by simp
    have hy : mu + h ∈ Metric.closedBall mu ‖h‖ := by
      simp [Metric.mem_closedBall, dist_eq_norm]
    have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hderiv z hz).hasFDerivWithinAt) hnorm (convex_closedBall mu ‖h‖) hx hy
    have hFzero : F mu = 0 := by simp [F]
    have hFh : F (mu + h) = r h - qH h / 2 := by
      simp only [F, add_sub_cancel_left, hL, hq]
      change f (mu + h) - f mu - inner ℝ a h - 1 / 2 * D h h =
        f (mu + h) - f mu - inner ℝ a h - D h h / 2
      ring
    rw [hFzero, sub_zero, hFh, Real.norm_eq_abs] at hb
    simpa only [dist_eq_norm, add_sub_cancel_left, pow_two, mul_assoc] using hb
  have hqscale (c : ℝ) (v : Vec d) : qH (c • v) = c ^ 2 * qH v := by
    rw [hq, hq, ← hdiag, ← hdiag]
    exact hscale c v
  refine ⟨⟨hHsym, ?_⟩, ?_⟩
  · intro v
    by_contra! hv
    let ε : ℝ := -qH v / (4 * (‖v‖ ^ 2 + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨δ, hδ, ht⟩ := hTaylor ε hε
    let c : ℝ := δ / (‖v‖ + 1)
    have hc : 0 < c := div_pos hδ (by positivity)
    have hnorm : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hh : ‖c • v‖ < δ := by
      rw [hnorm, show c * ‖v‖ = (δ * ‖v‖) / (‖v‖ + 1) by unfold c; ring]
      apply (div_lt_iff₀ (by positivity : 0 < ‖v‖ + 1)).2
      linarith
    have hb := le_trans (le_abs_self _) (ht (c • v) hh)
    rw [hqscale, hnorm] at hb
    have hp : c ^ 2 * (-(qH v / 2)) ≤ c ^ 2 * (ε * ‖v‖ ^ 2) := by
      nlinarith only [hb, hr (c • v)]
    have hbad := le_of_mul_le_mul_left hp (show 0 < c ^ 2 by positivity)
    have heq : ε * (‖v‖ ^ 2 + 1) = -qH v / 4 := by
      dsimp [ε]
      field_simp
    nlinarith only [hbad, heq, hv, hε]
  · intro M hM
    classical
    let N (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)
    let c (k : ℕ) : ℝ := (Real.sqrt (N k))⁻¹
    let err (k : ℕ) (v : Vec d) : ℝ := |N k * r (c k • v) - qH v / 2|
    have hN (k : ℕ) : 0 < N k := by dsimp [N]; positivity
    have hc (k : ℕ) : 0 ≤ c k := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hcancel (k : ℕ) : N k * c k ^ 2 = 1 := by
      change N k * (Real.sqrt (N k))⁻¹ ^ 2 = 1
      rw [inv_pow, Real.sq_sqrt (hN k).le]
      field_simp [(hN k).ne']
    have hNt : Tendsto N atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hct : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNt)
    have hMt : Tendsto (fun k => M * c k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hct.const_mul M
    have hunif (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k in atTop, ∀ v : Vec d, ‖v‖ ≤ M → err k v ≤ ε := by
      have hM2 : 0 < M ^ 2 := by positivity
      obtain ⟨δ, hδ, hbound⟩ := hTaylor (ε / M ^ 2) (div_pos hε hM2)
      filter_upwards [Metric.tendsto_nhds.mp hMt δ hδ] with k hk v hv
      have hk' : M * c k < δ := by
        simpa only [dist_eq_norm, sub_zero, Real.norm_of_nonneg (mul_nonneg hM.le (hc k))] using hk
      have hnorm : ‖c k • v‖ = c k * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (hc k)]
      have hlt : ‖c k • v‖ < δ := by
        rw [hnorm]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (hc k)) (by simpa only [mul_comm] using hk')
      have herr : err k v = N k * |r (c k • v) - qH (c k • v) / 2| := by
        have heq : N k * r (c k • v) - qH v / 2 =
            N k * (r (c k • v) - qH (c k • v) / 2) := by
          rw [hqscale]
          linear_combination (qH v / 2) * hcancel k
        dsimp only [err]
        rw [heq, abs_mul, abs_of_nonneg (hN k).le]
      rw [herr]
      calc
        _ ≤ N k * (ε / M ^ 2 * ‖c k • v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound _ hlt) (hN k).le
        _ = ε / M ^ 2 * ‖v‖ ^ 2 := by
          rw [hnorm]
          linear_combination (ε / M ^ 2 * ‖v‖ ^ 2) * hcancel k
        _ ≤ ε / M ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM.le).2 hv) (by positivity)
        _ = ε := by field_simp [hM2.ne']
    let S (k : ℕ) : Set ℝ := insert 0 (Set.range (fun v : {v : Vec d // ‖v‖ ≤ M} => err k v))
    let e (k : ℕ) : ℝ := if BddAbove (S k) then sSup (S k) else 0
    have hzero (k : ℕ) : 0 ∈ S k := Set.mem_insert _ _
    have hnonneg (k : ℕ) : 0 ≤ e k := by
      dsimp only [e]
      split
      · exact le_csSup ‹BddAbove (S k)› (hzero k)
      · exact le_rfl
    have hub (k : ℕ) (b : ℝ) (hb : 0 ≤ b) (hk : ∀ v : Vec d, ‖v‖ ≤ M → err k v ≤ b) :
        ∀ x ∈ S k, x ≤ b := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨v, rfl⟩
      · exact hb
      · exact hk v v.property
    refine ⟨e, hnonneg, ?_, ?_⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hunif (ε / 2) (by positivity)] with k hk
      have hu := hub k (ε / 2) (by positivity) hk
      have hb : BddAbove (S k) := ⟨ε / 2, hu⟩
      rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (hnonneg k)]
      change (if BddAbove (S k) then sSup (S k) else 0) < ε
      rw [if_pos hb]
      exact lt_of_le_of_lt (csSup_le ⟨0, hzero k⟩ hu) (by linarith)
    · filter_upwards [hunif 1 zero_lt_one] with k hk v hv
      have hb : BddAbove (S k) := ⟨1, hub k 1 zero_le_one hk⟩
      change err k v ≤ if BddAbove (S k) then sSup (S k) else 0
      rw [if_pos hb]
      apply le_csSup hb
      change err k v ∈ insert (0 : ℝ) (Set.range (fun w : {w : Vec d // ‖w‖ ≤ M} => err k w))
      apply Set.mem_insert_of_mem
      exact ⟨⟨v, hv⟩, rfl⟩
  /- @proof-region region.target-node.session.01de68fa85064a1d end -/

end Statlib.Imported
