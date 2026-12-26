import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2569394973_9e6907d5_7c0af4ed
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3648888495_41e3536d_2bc26c69
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_7ea1fb34675429f4cdcc

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_sparse_conditioning_c301a27b : ∀ (delta rho : ℝ)
    (hRhoPos : 0 < rho) (hRhoLt : rho < delta),
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
      ∀ (n p : ℕ → ℕ),
        (∀ m : ℕ, 0 < n m) → (∀ m : ℕ, 0 < p m) →
        Tendsto n atTop atTop → Tendsto p atTop atTop →
        Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta) →
        let M : (m : ℕ) → Measure (LassoDesign (n m) (p m)) :=
          fun m => Measure.pi (fun _ : Fin (n m) =>
            Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
        ∃ A : (m : ℕ) → Set (LassoDesign (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (A m)) ∧
          Tendsto (fun m : ℕ => (M m).real (A m)) atTop (𝓝 (1 : ℝ)) ∧
          ∀ (m : ℕ) (X : LassoDesign (n m) (p m)), X ∈ A m →
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ ≤ K ∧
            ∀ v : LassoVec (p m), ((lassoSupport v).card : ℝ) ≤ rho * (p m : ℝ) →
              b * Real.sqrt (∑ j : Fin (p m), (v j) ^ 2) ≤
                Real.sqrt (∑ i : Fin (n m), (∑ j : Fin (p m), X i j * v j) ^ 2) := by
  /- @proof-region region.target-node.session.f00a21ee0ef4be3e begin -/
  classical
  intro delta rho hRhoPos hRhoLt
  have hDelta : 0 < delta := lt_trans hRhoPos hRhoLt
  let K : ℝ := (1 + (Real.sqrt delta)⁻¹) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hCore : ∃ b : ℝ, 0 < b ∧ ∀ n p : ℕ → ℕ,
      (∀ m, 0 < n m) → (∀ m, 0 < p m) →
      Tendsto p atTop atTop →
      Tendsto (fun m => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta) →
      let M : (m : ℕ) → Measure (LassoDesign (n m) (p m)) :=
        fun m => Measure.pi (fun _ : Fin (n m) =>
          Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
      ∃ B : (m : ℕ) → Set (LassoDesign (n m) (p m)),
        (∀ m, MeasurableSet (B m)) ∧
        Tendsto (fun m => (M m).real (B m)ᶜ) atTop (𝓝 (0 : ℝ)) ∧
        ∀ m X, X ∈ B m →
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ ≤ K →
          ∀ v : LassoVec (p m), ((lassoSupport v).card : ℝ) ≤ rho * (p m : ℝ) →
            b * Real.sqrt (∑ j : Fin (p m), (v j) ^ 2) ≤
              Real.sqrt (∑ i : Fin (n m), (∑ j : Fin (p m), X i j * v j) ^ 2) := by
    obtain ⟨C, hC, hSmall⟩ := gaussian_design_fixed_unit_small_ball_41e3536d
    have hCp : 0 < C := by linarith
    let r : ℝ := (rho + delta) / 2
    have hrr : rho < r := by dsimp [r]; linarith
    have hrd : r < delta := by dsimp [r]; linarith
    have hr : 0 < r := hRhoPos.trans hrr
    let F : ℝ := 1 + 2*K
    have hF : 1 ≤ F := by dsimp [F]; linarith
    let W : ℝ := 2 * F ^ rho * C ^ r
    have hW : 0 < W := by dsimp [W]; positivity
    let b : ℝ := min (1 / (2*C)) ((1 / (2*W)) ^ (r-rho)⁻¹)
    have hb : 0 < b := by dsimp [b]; positivity
    have hbC : b ≤ 1 / (2*C) := min_le_left _ _
    have hCb : C*b ≤ 1 / 2 := by
      have hh := (le_div_iff₀ (show 0 < 2*C by positivity)).mp hbC
      linarith
    have hb1 : b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hb.le]
    let q : ℝ := 2 * F ^ rho * C ^ r * b ^ (r-rho)
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq : q < 1 := by
      have hh : b ^ (r-rho) ≤ 1 / (2*W) := by
        calc
          _ ≤ ((1 / (2*W)) ^ (r-rho)⁻¹) ^ (r-rho) :=
            Real.rpow_le_rpow hb.le (min_le_right _ _) (sub_nonneg.mpr hrr.le)
          _ = _ := Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hrr.ne')
      change W * b ^ (r-rho) < 1
      calc
        _ ≤ W * (1 / (2*W)) := mul_le_mul_of_nonneg_left hh hW.le
        _ < 1 := by field_simp; linarith
    refine ⟨b, hb, ?_⟩
    intro n p hnPos hpPos hp hRatio
    dsimp only
    let M : (m : ℕ) → Measure (LassoDesign (n m) (p m)) :=
      fun m => Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    let E (d : ℕ) := EuclideanSpace ℝ (Fin d)
    let op {d k : ℕ} (X : LassoDesign d k) : E k →L[ℝ] E d :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
    have hNorm {d : ℕ} (x : E d) : ‖x‖ = Real.sqrt (∑ i : Fin d, (x.ofLp i)^2) := by
      rw [EuclideanSpace.norm_eq]
      simp
    have hOpNorm {d k : ℕ} (X : LassoDesign d k) (x : E k) :
        ‖op X x‖ = Real.sqrt (∑ i : Fin d, (∑ j : Fin k, X i j * x.ofLp j)^2) := by
      rw [hNorm]
      change Real.sqrt (∑ i : Fin d, ((Matrix.toEuclideanLin X x).ofLp i)^2) = _
      rw [Matrix.toEuclideanLin_apply]
      rfl
    have hNet (d : ℕ) (S : Finset (Fin d)) : ∃ T : Finset (E d),
        (∀ u ∈ T, ‖u‖ = 1) ∧
        (∀ x : E d, ‖x‖ = 1 → (∀ i, i ∉ S → x.ofLp i = 0) →
          ∃ u ∈ T, ‖x-u‖ ≤ b/K) ∧
        (T.card : ℝ) ≤ (1 + 2/(b/K)) ^ S.card := by
      obtain ⟨T,hTu,hTx,hTc⟩ := euclidean_unit_sphere_finset_net_9e6907d5 S.card (b/K) (div_pos hb hK)
      let e := S.equivFin
      let ext (z : E S.card) : E d := WithLp.toLp 2 (fun i => if hi : i ∈ S then z.ofLp (e ⟨i,hi⟩) else 0)
      let res (x : E d) : E S.card := WithLp.toLp 2 (fun i => x.ofLp (e.symm i).val)
      have hRes (x : E d) (hx : ∀ i, i ∉ S → x.ofLp i = 0) : ‖res x‖ = ‖x‖ := by
        rw [hNorm, hNorm]
        congr 1
        calc
          (∑ i : Fin S.card, (x.ofLp (e.symm i).val)^2) = ∑ j : S, (x.ofLp j.val)^2 :=
            Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          _ = ∑ j ∈ S, (x.ofLp j)^2 := (Finset.sum_subtype (p := fun j => j ∈ S) S (fun _ => Iff.rfl) (fun j => (x.ofLp j)^2)).symm
          _ = ∑ j : Fin d, (x.ofLp j)^2 := Finset.sum_subset (by simp) (by
            intro i _ hi
            rw [hx i hi]; norm_num)
      have hExt (z : E S.card) : ‖ext z‖ = ‖z‖ := by
        have hh : res (ext z) = z := by
          change WithLp.toLp 2 _ = _
          conv_rhs => rw [← WithLp.toLp_ofLp 2 z]
          congr 1
          funext i
          simp [ext]
        calc
          ‖ext z‖ = ‖res (ext z)‖ := (hRes (ext z) (by intro i hi; simp [ext, hi])).symm
          _ = ‖z‖ := congrArg norm hh
      refine ⟨T.image ext, ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
        rw [hExt, hTu z hz]
      · intro x hx hxs
        obtain ⟨z,hz,hd⟩ := hTx (res x) ((hRes x hxs).trans hx)
        refine ⟨ext z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
        have he : ext (res x - z) = x - ext z := by
          have hh : (ext (res x - z)).ofLp = (x - ext z).ofLp := by
            funext i
            change (if hi : i ∈ S then x.ofLp (e.symm (e ⟨i,hi⟩)).val - z.ofLp (e ⟨i,hi⟩) else 0) =
              x.ofLp i - (if hi : i ∈ S then z.ofLp (e ⟨i,hi⟩) else 0)
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi, hxs i hi]
          simpa only [WithLp.toLp_ofLp] using congrArg (WithLp.toLp 2) hh
        rwa [← he, hExt]
      · exact (by exact_mod_cast Finset.card_image_le : (↑(T.image ext).card : ℝ) ≤ (T.card : ℝ)).trans hTc
    let J (m : ℕ) : Finset (Finset (Fin (p m))) :=
      Finset.univ.filter (fun S => (S.card : ℝ) ≤ rho * (p m : ℝ))
    choose T hTu hTx hTc using fun (m : ℕ) (S : J m) => hNet (p m) S.val
    let G (m : ℕ) (u : E (p m)) : Set (LassoDesign (n m) (p m)) :=
      {X | 2*b ≤ ‖op X u‖}
    let B (m : ℕ) : Set (LassoDesign (n m) (p m)) :=
      ⋂ S : J m, ⋂ u : T m S, G m u.val
    have hG (m : ℕ) (u : E (p m)) : MeasurableSet (G m u) := by
      have hh : Continuous (fun X : LassoDesign (n m) (p m) => ‖op X u‖) := by
        let L : LassoDesign (n m) (p m) →ₗ[ℝ]
            (E (p m) →L[ℝ] E (n m)) :=
          (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
        exact (show Continuous (fun X => L X u) from L.continuous_of_finiteDimensional.clm_apply continuous_const).norm
      exact measurableSet_le measurable_const hh.measurable
    refine ⟨B, fun m => MeasurableSet.iInter (fun S => MeasurableSet.iInter (fun u => hG m u.val)), ?_, ?_⟩
    · change Tendsto (fun m => (M m).real (B m)ᶜ) atTop (𝓝 0)
      refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp hp)
      filter_upwards [hRatio.eventually (eventually_gt_nhds hrd)] with m hm
      have hp' : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
      have hn' : r * (p m : ℝ) ≤ (n m : ℝ) := le_of_lt ((lt_div_iff₀ hp').mp hm)
      let L : ℝ := 1 + 2/(b/K)
      have hL : 1 ≤ L := by
        dsimp [L]
        have hh : 0 ≤ 2/(b/K) := by positivity
        linarith
      have hLb : L ≤ F/b := by
        have hEq : L * b = b + 2*K := by dsimp [L]; field_simp
        apply (le_div_iff₀ hb).mpr
        dsimp [F]; linarith
      have hSmall' (S : J m) (u : T m S) : (M m).real (G m u.val)ᶜ ≤ (C*b) ^ (n m) := by
        have hsum : ∑ j : Fin (p m), (u.val.ofLp j)^2 = 1 := by
          have hsq : 0 ≤ ∑ j : Fin (p m), (u.val.ofLp j)^2 := by positivity
          have hunit := hTu m S u.val u.property
          rw [hNorm] at hunit
          simpa [hunit] using (Real.sq_sqrt hsq).symm
        change (M m).real {X | ¬ 2*b ≤ ‖op X u.val‖} ≤ _
        simpa only [not_le, hOpNorm] using hSmall (n m) (p m) (hnPos m) u.val.ofLp hsum b hb
      have hSupport (S : J m) : (M m).real (⋃ u : T m S, (G m u.val)ᶜ) ≤
          L ^ (rho * (p m : ℝ)) * (C*b) ^ (n m) := by
        have hs : (S.val.card : ℝ) ≤ rho * (p m : ℝ) := (Finset.mem_filter.mp S.property).2
        calc
          _ ≤ ∑ u : T m S, (M m).real (G m u.val)ᶜ := measureReal_iUnion_fintype_le _
          _ ≤ ∑ _u : T m S, (C*b) ^ (n m) := Finset.sum_le_sum (fun u _ => hSmall' S u)
          _ = ((T m S).card : ℝ) * (C*b) ^ (n m) := by
            rw [Finset.sum_const, nsmul_eq_mul]; simp
          _ ≤ L ^ (rho * (p m : ℝ)) * (C*b) ^ (n m) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            refine (hTc m S).trans ?_
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hL hs
      have hCard : ((J m).card : ℝ) ≤ (2 : ℝ) ^ (p m) := by
        have hh : (J m).card ≤ 2 ^ (p m) := by
          simpa [Fintype.card_finset] using Finset.card_le_univ (J m)
        exact_mod_cast hh
      change (M m).real (B m)ᶜ ≤ q ^ (p m)
      calc
        _ = (M m).real (⋃ S : J m, ⋃ u : T m S, (G m u.val)ᶜ) := by
          simp only [B, Set.compl_iInter]
        _ ≤ ∑ S : J m, (M m).real (⋃ u : T m S, (G m u.val)ᶜ) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _S : J m, L ^ (rho * (p m : ℝ)) * (C*b) ^ (n m) :=
          Finset.sum_le_sum (fun S _ => hSupport S)
        _ = ((J m).card : ℝ) * (L ^ (rho * (p m : ℝ)) * (C*b) ^ (n m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
        _ ≤ (2 : ℝ) ^ (p m) * ((F/b) ^ (rho * (p m : ℝ)) * (C*b) ^ (r * (p m : ℝ))) := by
          apply mul_le_mul hCard
          · apply mul_le_mul
            · exact Real.rpow_le_rpow (by linarith) hLb (by positivity)
            · rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hn'
            · positivity
            · positivity
          · positivity
          · positivity
        _ = q ^ (p m) := by
          rw [Real.rpow_mul (by positivity : 0 ≤ F/b), Real.rpow_mul (by positivity : 0 ≤ C*b),
            Real.rpow_natCast, Real.rpow_natCast, ← mul_pow, ← mul_pow]
          congr 1
          have hdiv : F/b = F * b⁻¹ := by ring
          rw [hdiv, Real.mul_rpow (by positivity : 0 ≤ F) (by positivity : 0 ≤ b⁻¹),
            Real.mul_rpow hCp.le hb.le]
          have hinv : (b⁻¹) ^ rho = b ^ (-rho) := by
            rw [Real.inv_rpow hb.le, Real.rpow_neg hb.le]
          rw [hinv]
          dsimp only [q]
          rw [sub_eq_add_neg, Real.rpow_add hb]
          ring
    · intro m X hX hcap v hv
      let x : E (p m) := WithLp.toLp 2 v
      change b * Real.sqrt (∑ j : Fin (p m), (x.ofLp j)^2) ≤ _
      rw [← hNorm x, ← hOpNorm X x]
      change ‖op X‖ ≤ K at hcap
      by_cases hx : x = 0
      · simp [hx]
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E (p m) := ‖x‖⁻¹ • x
      have hy : ‖y‖ = 1 := by
        dsimp only [y]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxp.le)]
        field_simp
      let S : J m := ⟨lassoSupport v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      have hys : ∀ i, i ∉ S.val → y.ofLp i = 0 := by
        intro i hi
        have hh : v i = 0 := by
          by_contra h
          apply hi
          simp [S, lassoSupport, h]
        change ‖x‖⁻¹ * v i = 0
        simp [hh]
      obtain ⟨u, hu, hd⟩ := hTx m S y hy hys
      have htest : 2*b ≤ ‖op X u‖ :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hX S) ⟨u, hu⟩
      have hdiff : ‖op X (u-y)‖ ≤ b := by
        calc
          _ ≤ ‖op X‖ * ‖u-y‖ := (op X).le_opNorm _
          _ ≤ K * (b/K) := by
            rw [norm_sub_rev u y]
            exact mul_le_mul hcap hd (norm_nonneg _) hK.le
          _ = b := by field_simp
      have hunit : b ≤ ‖op X y‖ := by
        have hh : ‖op X u‖ ≤ ‖op X (u-y)‖ + ‖op X y‖ := by
          rw [show op X u = op X (u-y) + op X y by rw [map_sub]; abel]
          exact norm_add_le _ _
        linarith
      have hscale : ‖op X y‖ = ‖x‖⁻¹ * ‖op X x‖ := by
        dsimp only [y]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxp.le)]
      rw [hscale] at hunit
      have hh := mul_le_mul_of_nonneg_left hunit hxp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm ‖x‖ b] at hh
  obtain ⟨b, hb, hB⟩ := hCore
  refine ⟨K, b, hK, hb, ?_⟩
  intro n p hnPos hpPos hn hp hRatio
  dsimp only
  let M : (m : ℕ) → Measure (LassoDesign (n m) (p m)) :=
    fun m => Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
  letI (m : ℕ) : IsProbabilityMeasure (M m) := by
    let G : Measure (Fin (p m) → ℝ) :=
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))
    letI : IsProbabilityMeasure G := by
      constructor
      dsimp [G]
      rw [Measure.pi_univ]
      simp
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin (n m) => G))
    constructor
    rw [Measure.pi_univ]
    simp
  have hTail := ext_gaussian_largest_singular_value_limit_7ea1fb34
    delta hDelta n p hnPos hpPos hn hp hRatio M (fun _ X => X)
    (fun _ => measurable_id) (fun _ => Measure.map_id') 1 zero_lt_one
  obtain ⟨B, hBm, hBt, hBlower⟩ := hB n p hnPos hpPos hp hRatio
  let D (m : ℕ) : Set (LassoDesign (n m) (p m)) :=
    {X | ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ ≤ K}
  have hDm (m : ℕ) : MeasurableSet (D m) := by
    let L : LassoDesign (n m) (p m) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin (p m)) →L[ℝ] EuclideanSpace ℝ (Fin (n m))) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact measurableSet_le L.continuous_of_finiteDimensional.norm.measurable measurable_const
  refine ⟨fun m => D m ∩ B m, fun m => (hDm m).inter (hBm m), ?_, ?_⟩
  · have hBad : Tendsto (fun m => (M m).real (D m ∩ B m)ᶜ) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) (by simpa only [add_zero] using hTail.add hBt)
      change (M m).real (D m ∩ B m)ᶜ ≤
        (M m).real {X | 1 < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ -
          (1 + (Real.sqrt delta)⁻¹)|} + (M m).real (B m)ᶜ
      rw [Set.compl_inter]
      have hSub : (D m)ᶜ ⊆ {X | 1 < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ -
          (1 + (Real.sqrt delta)⁻¹)|} := by
        intro X hX
        change ¬ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ ≤ K at hX
        change 1 < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ -
          (1 + (Real.sqrt delta)⁻¹)|
        have hx := lt_of_not_ge hX
        dsimp [K] at hx
        exact (show 1 < ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖ -
          (1 + (Real.sqrt delta)⁻¹) by linarith).trans_le (le_abs_self _)
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_mono (μ := M m) hSub (by finiteness)) le_rfl)
    have heq (m : ℕ) : (M m).real (D m ∩ B m) = 1 - (M m).real (D m ∩ B m)ᶜ := by
      rw [measureReal_compl ((hDm m).inter (hBm m)), probReal_univ]
      ring
    change Tendsto (fun m => (M m).real (D m ∩ B m)) atTop (𝓝 1)
    simp only [heq]
    simpa using tendsto_const_nhds.sub hBad
  · intro m X hX
    exact ⟨hX.1, hBlower m X hX.2 hX.1⟩
  /- @proof-region region.target-node.session.f00a21ee0ef4be3e end -/

end

end Statlib.Imported

