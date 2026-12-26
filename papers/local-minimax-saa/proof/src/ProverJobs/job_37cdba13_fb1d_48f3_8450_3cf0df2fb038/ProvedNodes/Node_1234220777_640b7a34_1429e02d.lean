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
theorem smooth_support_remainder_640b7a34 : ∀ (d : ℕ) (Omega : Set (Vec d)) (hNonempty : Omega.Nonempty)
    (hCompact : IsCompact Omega) (hConvex : Convex ℝ Omega)
    (w : Vec d → Vec d) (hSelected : ∀ x : Vec d, w x ∈ LocalGaussianRegret.argmax Omega x)
    (mu : Vec d) (U : Set (Vec d)) (hOpen : IsOpen U) (hMu : mu ∈ U)
    (hSmooth : ContDiffOn ℝ 2 (LocalGaussianRegret.support Omega) U),
    let H : Mat d := LocalGaussianRegret.hessian (LocalGaussianRegret.support Omega) mu
    Matrix.PosSemidef H ∧
      ∃ (r C : ℝ) (eta : ℝ → ℝ),
        0 < r ∧ 0 ≤ C ∧ Metric.closedBall mu r ⊆ U ∧
        (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) r → 0 ≤ eta a) ∧
        Tendsto eta (nhdsWithin (0 : ℝ) (Set.Ioc (0 : ℝ) r)) (𝓝 (0 : ℝ)) ∧
        (∀ (a : ℝ), a ∈ Set.Icc (0 : ℝ) r →
          ∀ (x y : Vec d), x ∈ Metric.closedBall mu a → y ∈ Metric.closedBall mu a →
            |LocalGaussianRegret.regret Omega y (w x) -
                LocalGaussianRegret.quadratic H (y - x) / 2| ≤
              eta a * ‖y - x‖ ^ (2 : ℕ) / 2) ∧
        (∀ (x y : Vec d), x ∈ Metric.closedBall mu r → y ∈ Metric.closedBall mu r →
          0 ≤ LocalGaussianRegret.regret Omega y (w x) ∧
            LocalGaussianRegret.regret Omega y (w x) ≤ C * ‖y - x‖ ^ (2 : ℕ) / 2) ∧
        (∀ v : Vec d, 0 ≤ LocalGaussianRegret.quadratic H v ∧
          LocalGaussianRegret.quadratic H v ≤ C * ‖v‖ ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.7b3179a00947f8e4 begin -/
  intro d Omega hNonempty hCompact hConvex w hSelected mu U hOpen hMu hSmooth
  dsimp only
  let f := LocalGaussianRegret.support Omega
  let H := LocalGaussianRegret.hessian f mu
  change Matrix.PosSemidef H ∧ _
  have hle (x : Vec d) {p : Vec d} (hp : p ∈ Omega) : inner ℝ p x ≤ f x := by
    have hb : BddAbove ((fun z : Vec d => inner ℝ z x) '' Omega) :=
      hCompact.bddAbove_image (continuous_id.inner continuous_const).continuousOn
    have hb' : BddAbove (Set.range fun z : {z : Vec d // z ∈ Omega} => inner ℝ (z : Vec d) x) :=
      hb.mono (by rintro _ ⟨z, rfl⟩; exact ⟨z, z.property, rfl⟩)
    exact le_ciSup hb' ⟨p, hp⟩
  have hsel (x : Vec d) : w x ∈ Omega ∧ inner ℝ (w x) x = f x := hSelected x
  have hregnonneg (x y : Vec d) : 0 ≤ LocalGaussianRegret.regret Omega y (w x) :=
    sub_nonneg.mpr (hle y (hsel x).1)
  have hs (x : Vec d) (hx : x ∈ U) : ContDiffAt ℝ 2 f x :=
    hSmooth.contDiffAt (hOpen.mem_nhds hx)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMu)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrU : Metric.closedBall mu r ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith : r < R)).trans hRU
  have hdf (x : Vec d) (hx : x ∈ U) (v : Vec d) :
      fderiv ℝ f x v = inner ℝ (w x) v := by
    let L : Vec d →L[ℝ] ℝ := innerSL ℝ (w x)
    have hmin : IsMinOn (fun z => f z - L z) Set.univ x := by
      intro z _
      change f x - inner ℝ (w x) x ≤ f z - inner ℝ (w x) z
      rw [(hsel x).2, sub_self]
      exact sub_nonneg.mpr (hle z (hsel x).1)
    have hzero := (hmin.isLocalMin (by simp)).fderiv_eq_zero
    have hd := ((hs x hx).differentiableAt (by norm_num)).hasFDerivAt.sub
      (L.hasFDerivAt (x := x))
    have heq : fderiv ℝ f x - L = 0 := hd.fderiv.symm.trans hzero
    have hv := congrArg (fun A : Vec d →L[ℝ] ℝ => A v) (sub_eq_zero.mp heq)
    exact hv
  have hreg (x y : Vec d) (hx : x ∈ U) :
      LocalGaussianRegret.regret Omega y (w x) = f y - f x - fderiv ℝ f x (y - x) := by
    rw [hdf x hx, inner_sub_right, (hsel x).2]
    change f y - inner ℝ (w x) y = _
    ring
  let D := iteratedFDeriv ℝ 2 f
  have hDc (x : Vec d) (hx : x ∈ U) : ContinuousAt D x :=
    (hs x hx).continuousAt_iteratedFDeriv (by norm_num)
  have hDnorm (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec d) ℝ) (v : Vec d) :
      |A (fun _ => v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      A.le_opNorm (fun _ => v)
  have hdf2 (x : Vec d) (hx : x ∈ U) :
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := by
    have hh : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hs x hx).fderiv_right (by norm_num)
    exact (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hDsym (v q : Vec d) : D mu ![v, q] = D mu ![q, v] := by
    have hh := (hs mu hMu).isSymmSndFDerivAt (by norm_num)
    exact (iteratedFDeriv_two_apply f mu ![v, q]).trans
      ((hh.eq v q).trans (iteratedFDeriv_two_apply f mu ![q, v]).symm)
  have hTaylor (a : ℝ) (ha : a ≤ r) (x y : Vec d)
      (hx : x ∈ Metric.closedBall mu a) (hy : y ∈ Metric.closedBall mu a) :
      ∃ z ∈ Metric.closedBall mu a,
        LocalGaussianRegret.regret Omega y (w x) = D z (fun _ => y - x) / 2 := by
    let v := y - x
    let p := fun t : ℝ => x + t • v
    let g := f ∘ p
    have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : p t ∈ Metric.closedBall mu a :=
      (convex_closedBall mu a).add_smul_sub_mem hx hy ht
    have hpU (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : p t ∈ U :=
      hrU (Metric.closedBall_subset_closedBall ha (hp t ht))
    have hpc : ContDiff ℝ 2 p :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hpd (t : ℝ) : HasDerivAt p v t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      exact ((hs _ (hpU t ht)).comp t hpc.contDiffAt).contDiffWithinAt
    have hgd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt g (fderiv ℝ f (p t) v) t :=
      ((hs _ (hpU t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hpd t)
    have hgdd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
        iteratedDeriv 2 g t = D (p t) (fun _ => v) := by
      have hh := (hdf2 _ (hpU t ⟨ht.1.le, ht.2.le⟩)).comp_hasDerivAt t (hpd t)
      have hk := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hh
      have he : deriv g =ᶠ[𝓝 t] (fun s => fderiv ℝ f (p s) v) := by
        have hmem : ∀ᶠ s in 𝓝 t, s ∈ Set.Icc (0 : ℝ) 1 := Icc_mem_nhds ht.1 ht.2
        exact hmem.mono fun s hst => (hgd s hst).deriv
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      rw [(hk.congr_of_eventuallyEq he).deriv]
      exact (iteratedFDeriv_two_apply f (p t) (fun _ => v)).symm
    have h01 : (0 : ℝ) < 1 := by norm_num
    obtain ⟨t, ht, htay⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h01
      (by simpa using hg)
    refine ⟨p t, hp t ⟨ht.1.le, ht.2.le⟩, ?_⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h0d := (hgd 0 h0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h01 0 h0)
    rw [taylorWithinEval_succ, iteratedDerivWithin_one, h0d, hgdd t ht] at htay
    have hp0 : p 0 = x := by simp [p]
    have hp1 : p 1 = y := by simp [p, v]
    rw [taylor_within_zero_eval] at htay
    change f (p 1) - (f (p 0) + _) = _ at htay
    rw [hp0, hp1] at htay
    rw [hreg x y (hp0 ▸ hpU 0 h0)]
    norm_num at htay
    linarith
  let e (i : Fin d) : Vec d := EuclideanSpace.single i 1
  let B := fderiv ℝ (fderiv ℝ f) mu
  have hH (i j : Fin d) : H i j = B (e i) (e j) :=
    iteratedFDeriv_two_apply f mu ![e i, e j]
  have hrepr (v : Vec d) : (∑ i, v.ofLp i • e i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hquad (v : Vec d) : LocalGaussianRegret.quadratic H v = D mu (fun _ => v) := by
    rw [iteratedFDeriv_two_apply] 
    change _ = B v v
    calc
      LocalGaussianRegret.quadratic H v =
          ∑ i, v.ofLp i * (∑ j, v.ofLp j * B (e i) (e j)) := by
        unfold LocalGaussianRegret.quadratic
        simp only [hH, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = B (∑ i, v.ofLp i • e i) (∑ j, v.ofLp j • e j) := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        exact (hs mu hMu).isSymmSndFDerivAt (by norm_num) |>.eq (e i) (e j)
      _ = B v v := by rw [hrepr]
  have hHerm : H.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change H j i = H i j
    exact hDsym (e j) (e i)
  let osc := fun z : Vec d => ‖D z - D mu‖
  have hosc (z : Vec d) (hz : z ∈ U) : ContinuousAt osc z :=
    ((hDc z hz).sub continuous_const.continuousAt).norm
  have hsmall (s : ℝ) (hs' : 0 < s) :
      ∃ δ > 0, ∀ z : Vec d, dist z mu < δ → osc z < s := by
    obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hosc mu hMu) s hs'
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have hh := hbound hz
    simpa [osc, Real.dist_eq, abs_of_nonneg (norm_nonneg (D z - D mu))] using hh
  let eta := fun a : ℝ => sSup (osc '' Metric.closedBall mu a)
  have hmax (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) r) :
      ∃ z ∈ Metric.closedBall mu a, eta a = osc z ∧
        ∀ q ∈ Metric.closedBall mu a, osc q ≤ eta a := by
    have hc : ContinuousOn osc (Metric.closedBall mu a) := fun q hq =>
      (hosc q (hrU (Metric.closedBall_subset_closedBall ha.2 hq))).continuousWithinAt
    obtain ⟨z, hz, hm⟩ := (ProperSpace.isCompact_closedBall mu a).exists_isMaxOn
      ⟨mu, Metric.mem_closedBall_self ha.1⟩ hc
    have heq : eta a = osc z := IsGreatest.csSup_eq
      ⟨⟨z, hz, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hm hq⟩
    exact ⟨z, hz, heq, fun q hq => heq.symm ▸ hm hq⟩
  have heta (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) r) : 0 ≤ eta a := by
    obtain ⟨z, _, hz, _⟩ := hmax a ha
    rw [hz]
    exact norm_nonneg _
  have hlim : Tendsto eta (nhdsWithin (0 : ℝ) (Set.Ioc (0 : ℝ) r)) (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro s hs'
    obtain ⟨δ, hδ, hb⟩ := hsmall s hs'
    have h₁ : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioc 0 r), a < δ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    have h₂ : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioc 0 r), a ∈ Set.Ioc 0 r := self_mem_nhdsWithin
    filter_upwards [h₁, h₂] with a ha' ha
    have ha₁ : a ∈ Set.Icc (0 : ℝ) r := ⟨ha.1.le, ha.2⟩
    obtain ⟨z, hz, heq, _⟩ := hmax a ha₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heta a ha₁), heq]
    exact hb z ((Metric.mem_closedBall.mp hz).trans_lt ha')
  have hDpos (v : Vec d) : 0 ≤ D mu (fun _ => v) := by
    by_cases hv : v = 0
    · subst v
      rw [iteratedFDeriv_two_apply]
      simp
    by_contra! hn
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨δ, hδ, hδb⟩ := hsmall (-D mu (fun _ => v) / ‖v‖ ^ 2)
      (div_pos (neg_pos.mpr hn) (pow_pos hvn 2))
    let a := min r δ / 2
    have ha : 0 < a := div_pos (lt_min hr hδ) (by norm_num)
    have har : a ≤ r := by
      dsimp [a] at ha ⊢
      linarith [min_le_left r δ]
    have haδ : a < δ := by
      dsimp [a] at ha ⊢
      linarith [min_le_right r δ]
    let t := a / ‖v‖
    have ht : 0 < t := div_pos ha hvn
    let y := mu + t • v
    have hyv : y - mu = t • v := add_sub_cancel_left _ _
    have hy : y ∈ Metric.closedBall mu a := by
      rw [Metric.mem_closedBall, dist_eq_norm, hyv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.le]
      exact (div_mul_cancel₀ a hvn.ne').le
    obtain ⟨z, hz, hzt⟩ := hTaylor a har mu y (Metric.mem_closedBall_self ha.le) hy
    rw [hyv, iteratedFDeriv_two_apply] at hzt
    simp only [map_smul, ContinuousLinearMap.smul_apply] at hzt
    have hzv : 0 ≤ D z (fun _ => v) := by
      have hh := hregnonneg mu y
      rw [hzt] at hh
      rw [iteratedFDeriv_two_apply]
      simp only [smul_eq_mul] at hh
      by_contra! hhneg
      have : t * (t * (fderiv ℝ (fderiv ℝ f) z v) v) < 0 := by
        exact mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg ht hhneg)
      linarith
    have ho := hδb z ((Metric.mem_closedBall.mp hz).trans_lt haδ)
    have ho' := mul_lt_mul_of_pos_right ho (pow_pos hvn 2)
    change osc z * ‖v‖ ^ 2 < (-D mu (fun _ => v) / ‖v‖ ^ 2) * ‖v‖ ^ 2 at ho'
    rw [div_mul_cancel₀ _ (pow_pos hvn 2).ne'] at ho'
    have hb := hDnorm (D z - D mu) v
    rw [ContinuousMultilinearMap.sub_apply] at hb
    exact (not_lt_of_ge hzv) (by linarith [le_abs_self (D z (fun _ => v) - D mu (fun _ => v))])
  have hPSD : Matrix.PosSemidef H := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
    intro x
    let v : Vec d := WithLp.toLp 2 x
    have hv : 0 ≤ LocalGaussianRegret.quadratic H v := by rw [hquad]; exact hDpos v
    change 0 ≤ ∑ i, x i * ∑ j, H i j * x j
    unfold LocalGaussianRegret.quadratic at hv
    simpa only [v, WithLp.ofLp_toLp, Finset.mul_sum, mul_assoc] using hv
  let C := ‖D mu‖ + eta r
  have hrr : r ∈ Set.Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (heta r hrr)
  have hfine (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) r) (x y : Vec d)
      (hx : x ∈ Metric.closedBall mu a) (hy : y ∈ Metric.closedBall mu a) :
      |LocalGaussianRegret.regret Omega y (w x) - LocalGaussianRegret.quadratic H (y - x) / 2| ≤
        eta a * ‖y - x‖ ^ 2 / 2 := by
    obtain ⟨z, hz, ht⟩ := hTaylor a ha.2 x y hx hy
    obtain ⟨_, _, _, hbound⟩ := hmax a ha
    rw [ht, hquad]
    let v := y - x
    change |D z (fun _ => v) / 2 - D mu (fun _ => v) / 2| ≤ _
    rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hh := hDnorm (D z - D mu) v
    rw [ContinuousMultilinearMap.sub_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hbound z hz) (sq_nonneg _))
  refine ⟨hPSD, r, C, eta, hr, hC, hrU, heta, hlim, hfine, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨hregnonneg x y, ?_⟩
    have hh := (abs_le.mp (hfine r hrr x y hx hy)).2
    have hb := (le_abs_self (D mu (fun _ => y - x))).trans (hDnorm (D mu) (y - x))
    rw [hquad] at hh
    dsimp only [C]
    linarith
  · intro v
    rw [hquad]
    refine ⟨hDpos v, (le_abs_self _).trans ((hDnorm (D mu) v).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (heta r hrr)) (sq_nonneg _)
  /- @proof-region region.target-node.session.7b3179a00947f8e4 end -/

end Statlib.Imported
