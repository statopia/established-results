import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1089774243_8c6ff2f9_40c75205
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3240018432_6276316e_8d47e97d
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
theorem gaussian_sparse_conditioning_d17efaf6 : ∀ (delta : ℝ) (hDelta : 0 < delta) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    {Ω : ℕ → Type*} [∀ m : ℕ, MeasurableSpace (Ω m)]
    (μ : ∀ m : ℕ, Measure (Ω m)) [∀ m : ℕ, IsProbabilityMeasure (μ m)]
    (X : ∀ m : ℕ, Ω m → LassoDesign (n m) (p m))
    (hX : ∀ m : ℕ, Measurable (X m))
    (hLaw : ∀ m : ℕ, (μ m).map (X m) =
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))))
    (rho K : ℝ) (hRhoPos : 0 < rho) (hRhoLt : rho < delta)
    (hK : 1 + (Real.sqrt delta)⁻¹ < K),
    ∃ b0 : ℝ, 0 < b0 ∧
      (let good := fun m : ℕ => {A : LassoDesign (n m) (p m) |
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ K ∧
          ∀ v : EuclideanSpace ℝ (Fin (p m)),
            ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
              b0 * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖}
       (∀ m : ℕ, MeasurableSet (good m)) ∧
         Tendsto (fun m : ℕ => (μ m).real (X m ⁻¹' good m)) atTop (𝓝 (1 : ℝ))) := by
  /- @proof-region region.target-node.session.df2124917df03f65 begin -/
  intro delta hDelta n p hnPos hpPos hn hp hRatio Ω _ μ _ X hX hLaw rho K hRhoPos hRhoLt hK
  classical
  let L : ℝ := 1 + (Real.sqrt delta)⁻¹
  have hKL : L < K := hK
  have hSpectral := ext_gaussian_largest_singular_value_limit_7ea1fb34
    delta hDelta n p hnPos hpPos hn hp hRatio μ X hX hLaw
    ((K - L) / 2) (by linarith)
  have hSpectralBad : Tendsto (fun m : ℕ => (μ m).real {ω : Ω m |
      K < ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖})
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) (g := _) _ hSpectral
    intro m
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top (μ m) _)
    
    change K < ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖ at hω
    change (K - L) / 2 < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖ - L|
    have hh := le_abs_self (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖ - L)
    linarith
  have hKpos : 0 < K := by
    have hh : 0 ≤ (Real.sqrt delta)⁻¹ := by positivity
    dsimp [L] at hKL
    linarith
  have hNet (k : ℕ) (b : ℝ) (hb : 0 < b) :=
    euclidean_unit_sphere_net_card_8c6ff2f9 k (b / K) (div_pos hb hKpos)
  have hContOp (m : ℕ) : Continuous (fun A : LassoDesign (n m) (p m) =>
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖) := by
    apply Continuous.norm
    exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (n m)) (n := Fin (p m))).trans
      LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional
  have hContVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (p m))) :
      Continuous (fun A : LassoDesign (n m) (p m) => ‖Matrix.toEuclideanLin A v‖) := by
    apply Continuous.norm
    exact ((LinearMap.applyₗ (R := ℝ) v).comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (n m)) (n := Fin (p m))).toLinearMap).continuous_of_finiteDimensional
  obtain ⟨C, hC, hCbound⟩ := gaussian_fixed_unit_small_ball_6276316e
  have hSmall (m : ℕ) (v : EuclideanSpace ℝ (Fin (p m))) (hv : ‖v‖ = 1)
      (b : ℝ) (hb : 0 < b) :
      (μ m).real {ω | ‖Matrix.toEuclideanLin (X m ω) v‖ ≤ 2 * b} ≤ (C * b) ^ n m := by
    let E : Set (LassoDesign (n m) (p m)) := {A | ‖Matrix.toEuclideanLin A v‖ ≤ 2 * b}
    have hE : MeasurableSet E := (isClosed_le (hContVec m v) continuous_const).measurableSet
    have heq (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
        ‖w‖ = Real.sqrt (∑ j : Fin d, (WithLp.ofLp w j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hE' : E = {A | Real.sqrt (∑ i : Fin (n m), ((Matrix.mulVec A (WithLp.ofLp v)) i) ^ 2) ≤ 2 * b} := by
      ext A
      change ‖Matrix.toEuclideanLin A v‖ ≤ 2*b ↔ _
      rw [heq, Matrix.toEuclideanLin_apply]
      rfl
    change (μ m).real (X m ⁻¹' E) ≤ _
    have hmap : (μ m).real (X m ⁻¹' E) = ((μ m).map (X m)).real E := by
      simp only [Measure.real, Measure.map_apply (hX m) hE]
    rw [hmap, hLaw m, hE']
    exact hCbound (n m) (p m) (hnPos m) (hpPos m) (WithLp.ofLp v) (by rw [← heq, hv]) b hb
  have hClosed (b : ℝ) (m : ℕ) : IsClosed {A : LassoDesign (n m) (p m) |
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ K ∧
      ∀ v : EuclideanSpace ℝ (Fin (p m)),
        ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
          b * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖} := by
    rw [Set.setOf_and, ← Set.iInter_setOf]
    refine (isClosed_le (hContOp m) continuous_const).inter (isClosed_iInter fun v => ?_)
    by_cases hv : ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ)
    · simpa only [hv, true_implies] using isClosed_le (continuous_const (y := b * ‖v‖)) (hContVec m v)
    · simp [hv]
  have hCover (d : ℕ) (s : Finset (Fin d)) (b : ℝ) (hb : 0 < b) :
      ∃ U : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ t ∈ U, ‖t‖ = 1) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
          (∀ j, j ∉ s → WithLp.ofLp x j = 0) →
          ∃ t ∈ U, ‖x - t‖ ≤ b / K) ∧
        (U.card : ℝ) ≤ (1 + 2 / (b / K)) ^ s.card := by
    let e := s.equivFin
    let E : EuclideanSpace ℝ (Fin s.card) → EuclideanSpace ℝ (Fin d) := fun u =>
      WithLp.toLp 2 (fun j => if hj : j ∈ s then WithLp.ofLp u (e ⟨j, hj⟩) else 0)
    have hE (u : EuclideanSpace ℝ (Fin s.card)) : ‖E u‖ = ‖u‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      calc
        _ = ∑ j ∈ s, ‖WithLp.ofLp (E u) j‖ ^ 2 := by
          symm
          apply Finset.sum_subset
          · intro j _
            exact Finset.mem_univ j
          · intro j _ hj
            simp [E, hj]
        _ = ∑ j : s, ‖WithLp.ofLp u (e j)‖ ^ 2 := by
          rw [Finset.univ_eq_attach]
          rw [← Finset.sum_attach s (fun j => ‖WithLp.ofLp (E u) j‖ ^ 2)]
          apply Finset.sum_congr rfl
          intro j _
          simp [E, j.property]
        _ = _ := e.sum_comp (fun j => ‖WithLp.ofLp u j‖ ^ 2)
    have hSub (u v : EuclideanSpace ℝ (Fin s.card)) : E (u - v) = E u - E v := by
      apply WithLp.ofLp_injective 2
      funext j
      by_cases hj : j ∈ s <;> simp [E, hj]
    obtain ⟨T, hUnit, hApprox, hCard⟩ := hNet s.card b hb
    refine ⟨T.image E, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact (hE u).trans (hUnit u hu)
    · intro x hx hs
      let u : EuclideanSpace ℝ (Fin s.card) := WithLp.toLp 2 (fun j => WithLp.ofLp x (e.symm j))
      have hEx : E u = x := by
        apply WithLp.ofLp_injective 2
        funext j
        by_cases hj : j ∈ s
        · simp [E, u, hj]
        · simpa [E, hj] using (hs j hj).symm
      obtain ⟨t, ht, hdist⟩ := hApprox u (by rw [← hE, hEx, hx])
      refine ⟨E t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [← hEx, ← hSub, hE]
      exact hdist
    · exact (by exact_mod_cast Finset.card_image_le : (T.image E).card ≤ T.card) |> fun h =>
        (show ((T.image E).card : ℝ) ≤ T.card by exact_mod_cast h).trans hCard
  let good (b : ℝ) (m : ℕ) : Set (LassoDesign (n m) (p m)) := {A |
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ K ∧
      ∀ v : EuclideanSpace ℝ (Fin (p m)),
        ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
          b * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖}
  let specBad (m : ℕ) : Set (Ω m) := {ω |
      K < ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖}
  have hFailure (b : ℝ) (hb : 0 < b) (m : ℕ) :
      (μ m).real (X m ⁻¹' good b m)ᶜ ≤ (μ m).real (specBad m) +
        (2 : ℝ) ^ p m * (1 + 2 / (b / K)) ^ (rho * (p m : ℝ)) * (C*b) ^ n m := by
    let S := (Finset.univ : Finset (Finset (Fin (p m)))).filter
      (fun s => (s.card : ℝ) ≤ rho * (p m : ℝ))
    let U (s : Finset (Fin (p m))) := Classical.choose (hCover (p m) s b hb)
    let F (t : EuclideanSpace ℝ (Fin (p m))) : Set (Ω m) :=
      {ω | ‖Matrix.toEuclideanLin (X m ω) t‖ ≤ 2*b}
    let B (s : Finset (Fin (p m))) : Set (Ω m) := ⋃ t ∈ U s, F t
    have hSubset : (X m ⁻¹' good b m)ᶜ ⊆ specBad m ∪ ⋃ s ∈ S, B s := by
      intro ω hω
      let A := X m ω
      let M := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      change ¬ (‖M‖ ≤ K ∧ ∀ v : EuclideanSpace ℝ (Fin (p m)),
        ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) → b * ‖v‖ ≤ ‖M v‖) at hω
      by_cases hM : ‖M‖ ≤ K
      · right
        have h : ¬ (∀ v : EuclideanSpace ℝ (Fin (p m)),
            ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
              b * ‖v‖ ≤ ‖M v‖) := fun hh => hω ⟨hM, hh⟩
        push_neg at h
        obtain ⟨v, hvS, hv⟩ := h
        have hv0 : 0 < ‖v‖ := by
          by_contra! hh
          have hh' : ‖v‖ = 0 := le_antisymm hh (norm_nonneg _)
          rw [hh', mul_zero] at hv
          exact (not_lt_of_ge (norm_nonneg _)) hv
        let x : EuclideanSpace ℝ (Fin (p m)) := ‖v‖⁻¹ • v
        have hx : ‖x‖ = 1 := by
          rw [show x = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
        have hMx : ‖M x‖ < b := by
          rw [show x = ‖v‖⁻¹ • v from rfl, map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hv0), ← div_eq_inv_mul]
          exact (div_lt_iff₀ hv0).2 hv
        let s := lassoSupport (WithLp.ofLp v)
        have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
        have hxs (j : Fin (p m)) (hj : j ∉ s) : WithLp.ofLp x j = 0 := by
          have hvj : WithLp.ofLp v j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          change ‖v‖⁻¹ * WithLp.ofLp v j = 0
          rw [hvj, mul_zero]
        obtain ⟨t, ht, hxt⟩ := (Classical.choose_spec (hCover (p m) s b hb)).2.1 x hx hxs
        have hMt : ‖M t‖ ≤ 2*b := by
          have hdiff : ‖M (t - x)‖ ≤ b := calc
            _ ≤ ‖M‖ * ‖t - x‖ := M.le_opNorm _
            _ ≤ K * (b / K) := by
              rw [norm_sub_rev t x]
              exact mul_le_mul hM hxt (norm_nonneg _) hKpos.le
            _ = b := by field_simp
          calc
            ‖M t‖ = ‖M x + M (t - x)‖ := by rw [map_sub]; congr 1 <;> abel
            _ ≤ ‖M x‖ + ‖M (t - x)‖ := norm_add_le _ _
            _ ≤ 2*b := by linarith
        exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨hs,
          Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ht, hMt⟩⟩⟩⟩
      · exact Or.inl (lt_of_not_ge hM)
    let D : ℝ := (1 + 2 / (b / K)) ^ (rho * (p m : ℝ)) * (C*b) ^ n m
    have hB (s : Finset (Fin (p m))) (hs : s ∈ S) : (μ m).real (B s) ≤ D := by
      have hU := Classical.choose_spec (hCover (p m) s b hb)
      have hs' : (s.card : ℝ) ≤ rho * (p m : ℝ) := (Finset.mem_filter.mp hs).2
      have hBase : 1 ≤ (1 + 2 / (b / K) : ℝ) := by
        have hpos : 0 ≤ (2 : ℝ) / (b / K) := by positivity
        linarith
      calc
        _ ≤ ∑ t ∈ U s, (μ m).real (F t) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _t ∈ U s, (C*b) ^ n m := Finset.sum_le_sum fun t ht => hSmall m t (hU.1 t ht) b hb
        _ = ((U s).card : ℝ) * (C*b) ^ n m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply hU.2.2.trans
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hBase hs'
    have hCardS : (S.card : ℝ) ≤ (2 : ℝ) ^ p m := by
      have hsc : S.card ≤ (2 : ℕ) ^ p m := by
        simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Finset (Fin (p m))))
            (fun s => (s.card : ℝ) ≤ rho * (p m : ℝ))
      exact_mod_cast hsc
    calc
      _ ≤ (μ m).real (specBad m ∪ ⋃ s ∈ S, B s) := measureReal_mono hSubset (measure_ne_top _ _)
      _ ≤ (μ m).real (specBad m) + (μ m).real (⋃ s ∈ S, B s) := measureReal_union_le _ _
      _ ≤ (μ m).real (specBad m) + ∑ s ∈ S, (μ m).real (B s) :=
        add_le_add_right (measureReal_biUnion_finset_le S B) _
      _ ≤ (μ m).real (specBad m) + ∑ _s ∈ S, D := add_le_add_right (Finset.sum_le_sum hB) _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply add_le_add_right _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hCardS (by dsimp [D]; positivity)
  let r := (rho + delta) / 2
  have hr : rho < r := by dsimp [r]; linarith
  have hr' : r < delta := by dsimp [r]; linarith
  have hrPos : 0 < r := hRhoPos.trans hr
  let g := r - rho
  have hg : 0 < g := sub_pos.mpr hr
  let D : ℝ := 2 * (1 + 2*K) ^ rho * C ^ r
  have hD : 0 < D := by dsimp [D]; positivity
  let a : ℝ := ((2*D)⁻¹) ^ g⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := min 1 (min (1 / (2*C)) a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hba : b ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  have hCb : C*b ≤ 1 := by
    have hh : b ≤ 1 / (2*C) := (min_le_right _ _).trans (min_le_left _ _)
    have hh' := (le_div_iff₀ (show 0 < 2*C by positivity)).1 hh
    nlinarith
  let N : ℝ := 1 + 2 / (b / K)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : N ≤ (1 + 2*K) / b := by
    apply (le_div_iff₀ hb).2
    have hh : N*b = b + 2*K := by dsimp [N]; field_simp <;> ring
    rw [hh]
    linarith
  have hBase : 2 * N ^ rho * (C*b) ^ r ≤ 1/2 := by
    have hh : D * b ^ g ≤ 1/2 := calc
      _ ≤ D * a ^ g := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hba hg.le) hD.le
      _ = 1/2 := by
        dsimp [a]
        rw [Real.rpow_inv_rpow (by positivity) hg.ne']
        field_simp
    calc
      _ ≤ 2 * (((1 + 2*K) / b) ^ rho) * (C*b) ^ r := by
        gcongr
      _ = D * b ^ g := by
        rw [Real.div_rpow (by positivity) hb.le, Real.mul_rpow hC.le hb.le]
        dsimp [D, g]
        rw [Real.rpow_sub hb]
        ring
      _ ≤ _ := hh
  have hEventually : ∀ᶠ m in atTop, r * (p m : ℝ) ≤ (n m : ℝ) := by
    filter_upwards [hRatio.eventually (lt_mem_nhds hr')] with m hm
    exact ((lt_div_iff₀ (show 0 < (p m : ℝ) by exact_mod_cast hpPos m)).1 hm).le
  have hBound : ∀ᶠ m in atTop,
      (2 : ℝ) ^ p m * N ^ (rho * (p m : ℝ)) * (C*b) ^ n m ≤ (1/2 : ℝ) ^ p m := by
    filter_upwards [hEventually] with m hm
    calc
      _ ≤ (2 : ℝ) ^ p m * N ^ (rho * (p m : ℝ)) * (C*b) ^ (r * (p m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hCb hm
      _ = (2 * N ^ rho * (C*b) ^ r) ^ p m := by
        rw [Real.rpow_mul hN.le, Real.rpow_mul (by positivity), Real.rpow_natCast,
          Real.rpow_natCast, mul_pow, mul_pow]
      _ ≤ _ := by gcongr
  refine ⟨b, hb, ?_⟩
  change (∀ m, MeasurableSet (good b m)) ∧ Tendsto (fun m => (μ m).real (X m ⁻¹' good b m)) atTop (𝓝 1)
  have hGood (m : ℕ) : MeasurableSet (good b m) := (hClosed b m).measurableSet
  refine ⟨hGood, ?_⟩
  have hHalf : Tendsto (fun m => (1/2 : ℝ) ^ p m) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).comp hp
  have hSum : Tendsto (fun m => (μ m).real (specBad m) + (1/2 : ℝ) ^ p m) atTop (𝓝 0) := by
    simpa only [add_zero] using hSpectralBad.add hHalf
  have hZero : Tendsto (fun m => (μ m).real (X m ⁻¹' good b m)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSum
    filter_upwards [hBound] with m hm
    exact (hFailure b hb m).trans (add_le_add_right hm _)
  have hOne := hZero.const_sub (1 : ℝ)
  have heq (m : ℕ) : 1 - (μ m).real (X m ⁻¹' good b m)ᶜ = (μ m).real (X m ⁻¹' good b m) := by
    rw [measureReal_compl ((hGood m).preimage (hX m)), measureReal_univ_eq_one, sub_sub_cancel]
  simpa only [heq, sub_zero] using hOne
  /- @proof-region region.target-node.session.df2124917df03f65 end -/

end

end Statlib.Imported

