import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_371750223_79f8731c_33c522f1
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
theorem model_kkt_tail_de121c70 : ∀ (delta : ℝ) (hDelta : 0 < delta) (s : ℝ≥0),
    ∃ cutoff : ℝ → ℝ → ℝ → ℝ,
      ∀ (eps : ℝ) (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
        (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
        (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
        (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
        (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
        (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
        let mu (m : ℕ) := lassoWorkingLaw (n m) (p m) prior s
        let selectedFraction (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) : ℝ :=
          ((lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)).card : ℝ) /
            (p m : ℝ)
        (∀ t : ℝ, 0 < t →
          Tendsto (fun m : ℕ => (mu m).real
            {sample : LassoSample (n m) (p m) |
              t < |((lassoSupport sample.2.1).card : ℝ) / (p m : ℝ) - eps|})
            atTop (𝓝 (0 : ℝ))) ∧
        (∀ c l : ℝ, 0 < c → 0 < l →
          let secondMoment := ∫ b : ℝ, b ^ 2 ∂prior
          let L := cutoff secondMoment c l
          l < L ∧
            ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
              (∀ m : ℕ, MeasurableSet (E m)) ∧
              Tendsto (fun m : ℕ => (mu m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
              (∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
                ∀ lam : ℝ, L < lam → selectedFraction m sample lam ≤ c) ∧
              Tendsto (fun m : ℕ => (mu m).real
                {sample : LassoSample (n m) (p m) |
                  ∃ lam : ℝ, L < lam ∧ c < selectedFraction m sample lam})
                atTop (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.aad826a7c4c0a71c begin -/
  classical
  intro delta hDelta s
  let A : ℝ := 1 + (Real.sqrt delta)⁻¹
  let K : ℝ := A + 1
  let Y : ℝ → ℝ := fun b => 2 * (K ^ 2 * (b + 1) + (delta + 1) * ((s : ℝ) ^ 2 + 1))
  refine ⟨fun b c l => l + 1 + Real.sqrt (K ^ 2 * Y b / c), ?_⟩
  intro eps hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath
  letI : IsProbabilityMeasure prior := hPrior.1
  let mu (m : ℕ) := lassoWorkingLaw (n m) (p m) prior s
  let selectedFraction (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) : ℝ :=
    ((lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)).card : ℝ) / (p m : ℝ)
  change (∀ t : ℝ, 0 < t → Tendsto (fun m : ℕ => (mu m).real
    {sample | t < |((lassoSupport sample.2.1).card : ℝ) / (p m : ℝ) - eps|})
    atTop (𝓝 (0 : ℝ))) ∧ _
  letI (m : ℕ) : IsProbabilityMeasure (mu m) := by
    dsimp [mu, lassoWorkingLaw]
    infer_instance
  have hLaw (m : ℕ) : (mu m).map Prod.fst =
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) := by
    dsimp [mu, lassoWorkingLaw]
    rw [Measure.map_fst_prod]
    simp
  let Xnorm (m : ℕ) (sample : LassoSample (n m) (p m)) :=
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin sample.1)‖
  have hXtail : Tendsto (fun m => (mu m).real {sample | K < Xnorm m sample}) atTop (𝓝 0) := by
    have hSpec := ext_gaussian_largest_singular_value_limit_7ea1fb34
      delta hDelta n p hnPos hpPos hn hp hRatio mu (fun _ => Prod.fst)
      (fun _ => measurable_fst) hLaw 1 (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSpec
      (fun _ => measureReal_nonneg) (fun m => measureReal_mono ?_)
    intro sample hs
    change K < Xnorm m sample at hs
    change 1 < |Xnorm m sample - A|
    have hh : 1 < Xnorm m sample - A := by dsimp [K] at hs; linarith
    exact hh.trans_le (le_abs_self _)
  have hBetaMeas (m : ℕ) : Measurable (fun w : LassoSample (n m) (p m) => w.2.1) :=
    measurable_fst.comp measurable_snd
  have hNoiseMeas (m : ℕ) : Measurable (fun w : LassoSample (n m) (p m) => w.2.2) :=
    measurable_snd.comp measurable_snd
  have hDesignMass (m : ℕ) : (Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))) Set.univ = 1 :=
    measure_univ
  have hBetaLaw (m : ℕ) : (mu m).map (fun w => w.2.1) =
      Measure.pi (fun _ : Fin (p m) => prior) := by
    change (mu m).map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    dsimp [mu, lassoWorkingLaw]
    simp [Measure.map_snd_prod, Measure.map_fst_prod]
    exact (congrArg (fun a : ENNReal => a • Measure.pi (fun _ : Fin (p m) => prior)) (hDesignMass m)).trans (one_smul _ _)
  have hNoiseLaw (m : ℕ) : (mu m).map (fun w => w.2.2) =
      Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2)) := by
    change (mu m).map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd]
    dsimp [mu, lassoWorkingLaw]
    simp [Measure.map_snd_prod]
    exact (congrArg (fun a : ENNReal => a • Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2)))
      (hDesignMass m)).trans (one_smul _ _)
  have hBetaDev (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f prior)
      (t : ℝ) (ht : 0 < t) : Tendsto (fun m => (mu m).real {w |
        t < |(∑ j : Fin (p m), f (w.2.1 j)) / (p m : ℝ) - ∫ u, f u ∂prior|})
        atTop (𝓝 0) := by
    obtain ⟨hm, hh⟩ := finite_iid_integrable_average_deviation_79f8731c prior hPrior.1 f hf hi t ht
    refine (hh.comp hp).congr fun m => ?_
    dsimp only [Function.comp_def]
    rw [← hBetaLaw m, Measure.real, Measure.map_apply (hBetaMeas m) (hm (p m))]
    simp [Measure.real, ne_of_gt (hpPos m), div_eq_mul_inv, mul_comm]
  constructor
  · intro t ht
    let S : Set ℝ := {u | u ≠ 0}
    let f : ℝ → ℝ := S.indicator (fun _ => 1)
    have hS : MeasurableSet S := by measurability
    have hf : Measurable f := Measurable.indicator measurable_const hS
    have hi : Integrable f prior := (integrable_const (1 : ℝ)).integrableOn.integrable_indicator hS
    have ha : ∫ u, f u ∂prior = eps := by
      dsimp only [f]
      rw [integral_indicator hS, integral_const, measureReal_restrict_apply MeasurableSet.univ]
      simp only [Set.univ_inter, smul_eq_mul, mul_one]
      rw [Measure.real]
      change (prior {b : ℝ | b ≠ 0}).toReal = eps
      rw [hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
    have hsum (d : ℕ) (x : LassoVec d) : (∑ j : Fin d, f (x j)) = (lassoSupport x).card := by
      calc
        (∑ j : Fin d, f (x j)) = ∑ j : Fin d, if x j ≠ 0 then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : x j = 0 <;> simp [f, S, h]
        _ = (lassoSupport x).card := by
          classical
          exact Finset.sum_boole (fun j : Fin d => x j ≠ 0) Finset.univ
    simpa only [hsum, ha] using hBetaDev f hf hi t ht
  · intro c l hc hl
    let b₂ := ∫ b : ℝ, b ^ 2 ∂prior
    let L := l + 1 + Real.sqrt (K ^ 2 * Y b₂ / c)
    let B (m : ℕ) (w : LassoSample (n m) (p m)) :=
      (∑ j : Fin (p m), w.2.1 j ^ 2) / (p m : ℝ)
    let Z (m : ℕ) (w : LassoSample (n m) (p m)) :=
      (∑ j : Fin (n m), w.2.2 j ^ 2) / (n m : ℝ)
    have hSq : Measurable (fun x : ℝ => x ^ 2) := by measurability
    have hBtail : Tendsto (fun m => (mu m).real {w | 1 < |B m w - b₂|}) atTop (𝓝 0) :=
      hBetaDev (fun x => x ^ 2) hSq hPrior.2.1 1 (by norm_num)
    let nu := gaussianReal 0 (s ^ 2)
    have hNu : IsProbabilityMeasure nu := by
      dsimp [nu]
      infer_instance
    have hInt : Integrable (fun x : ℝ => x ^ 2) nu := by
      have hh : MemLp (id : ℝ → ℝ) 2 nu := memLp_id_gaussianReal' 2 (by simp)
      exact hh.integrable_sq
    have hVar : ∫ x : ℝ, x ^ 2 ∂nu = (s : ℝ) ^ 2 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := s ^ 2)
      rw [variance_eq_integral measurable_id.aemeasurable] at hv
      simpa [nu, id, integral_id_gaussianReal] using hv
    have hZtail : Tendsto (fun m => (mu m).real {w | 1 < |Z m w - (s : ℝ) ^ 2|}) atTop (𝓝 0) := by
      obtain ⟨hm, hh⟩ := finite_iid_integrable_average_deviation_79f8731c nu hNu (fun x => x ^ 2) hSq hInt 1 (by norm_num)
      refine (hh.comp hn).congr fun m => ?_
      dsimp only [Function.comp_def]
      rw [← hNoiseLaw m, Measure.real, Measure.map_apply (hNoiseMeas m) (hm (n m))]
      simp [Measure.real, Z, hVar, ne_of_gt (hnPos m), div_eq_mul_inv, mul_comm]
    have hRat : ∀ᶠ m in atTop, (n m : ℝ) / (p m : ℝ) < delta + 1 :=
      hRatio.eventually_lt_const (by linarith)
    have hL : l < L := by
      dsimp [L]
      linarith [Real.sqrt_nonneg (K ^ 2 * Y b₂ / c)]
    let GX (m : ℕ) : Set (LassoSample (n m) (p m)) := {w | Xnorm m w ≤ K}
    let GB (m : ℕ) : Set (LassoSample (n m) (p m)) := {w | |B m w - b₂| ≤ 1}
    let GZ (m : ℕ) : Set (LassoSample (n m) (p m)) := {w | |Z m w - (s : ℝ) ^ 2| ≤ 1}
    let E (m : ℕ) := if (n m : ℝ) / (p m : ℝ) < delta + 1 then GX m ∩ (GB m ∩ GZ m) else ∅
    have hXmeas (m : ℕ) : Measurable (Xnorm m) := by
      let T : LassoDesign (n m) (p m) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin (p m)) →L[ℝ] EuclideanSpace ℝ (Fin (n m))) :=
        { toFun := fun X => (Matrix.toEuclideanLin X).toContinuousLinearMap
          map_add' := by
            intro X₁ X₂
            apply ContinuousLinearMap.ext
            intro v
            change Matrix.toEuclideanLin (X₁ + X₂) v = _
            rw [map_add]
            rfl
          map_smul' := by
            intro a X
            apply ContinuousLinearMap.ext
            intro v
            change Matrix.toEuclideanLin (a • X) v = _
            rw [map_smul]
            rfl }
      exact (T.continuous_of_finiteDimensional.norm.measurable).comp measurable_fst
    have hEmeas (m : ℕ) : MeasurableSet (E m) := by
      have hBm : Measurable (B m) := by
        dsimp [B]
        apply Measurable.div _ measurable_const
        apply Finset.measurable_sum
        intro i _
        exact hSq.comp ((measurable_pi_apply i).comp (hBetaMeas m))
      have hZm : Measurable (Z m) := by
        dsimp [Z]
        apply Measurable.div _ measurable_const
        apply Finset.measurable_sum
        intro i _
        exact hSq.comp ((measurable_pi_apply i).comp (hNoiseMeas m))
      unfold E
      split
      · exact (measurableSet_le (hXmeas m) measurable_const).inter
          ((measurableSet_le (hBm.sub measurable_const).abs measurable_const).inter
            (measurableSet_le (hZm.sub measurable_const).abs measurable_const))
      · exact MeasurableSet.empty
    have hEcompl : Tendsto (fun m => (mu m).real (E m)ᶜ) atTop (𝓝 0) := by
      have hUpper := hXtail.add (hBtail.add hZtail)
      rw [add_zero, add_zero] at hUpper
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
      filter_upwards [hRat] with m hm
      simp only [E, if_pos hm, Set.compl_inter]
      have hx : (GX m)ᶜ = {w | K < Xnorm m w} := by ext w; simp [GX, not_le]
      have hb : (GB m)ᶜ = {w | 1 < |B m w - b₂|} := by ext w; simp [GB, not_le]
      have hz : (GZ m)ᶜ = {w | 1 < |Z m w - (s : ℝ) ^ 2|} := by ext w; simp [GZ, not_le]
      rw [← hx, ← hb, ← hz]
      exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    have hEprob : Tendsto (fun m => (mu m).real (E m)) atTop (𝓝 1) := by
      have hh : Tendsto (fun m => 1 - (mu m).real (E m)ᶜ) atTop (𝓝 (1 - 0 : ℝ)) :=
        tendsto_const_nhds.sub hEcompl
      rw [sub_zero] at hh
      refine hh.congr (fun m => ?_)
      rw [probReal_compl_eq_one_sub (hEmeas m)]
      ring
    have hNormSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
        ‖u‖ ^ 2 = ∑ i : Fin d, u.ofLp i ^ 2 := by
      simpa using EuclideanSpace.norm_sq_eq u
    have hMatSq (m : ℕ) (w : LassoSample (n m) (p m)) (v : LassoVec (p m)) :
        (∑ i : Fin (n m), (∑ j : Fin (p m), w.1 i j * v j) ^ 2) ≤
          Xnorm m w ^ 2 * (∑ j : Fin (p m), v j ^ 2) := by
      let u : EuclideanSpace ℝ (Fin (p m)) := WithLp.toLp 2 v
      let T := (Matrix.toEuclideanLin w.1).toContinuousLinearMap
      have hr : ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
      rw [hNormSq, hNormSq u] at hr
      change (∑ i, (Matrix.toEuclideanLin w.1 u).ofLp i ^ 2) ≤ _ at hr
      rw [Matrix.ofLp_toEuclideanLin_apply] at hr
      exact hr
    have hDet (m : ℕ) (w : LassoSample (n m) (p m)) (lam : ℝ) (hlam : 0 < lam) :
        lam ^ 2 * ((lassoSupport ((fitPath m).fit w.1 (lassoResponse w) lam)).card : ℝ) ≤
          Xnorm m w ^ 2 * (∑ i : Fin (n m), lassoResponse w i ^ 2) := by
      let y := lassoResponse w
      let b := (fitPath m).fit w.1 y lam
      let k : ℝ := (lassoSupport b).card
      let v : LassoVec (p m) := fun j => if 0 < b j then 1 else if b j < 0 then -1 else 0
      let r : LassoVec (n m) := fun i => y i - ∑ j, w.1 i j * b j
      let u : LassoVec (n m) := fun i => ∑ j, w.1 i j * v j
      let R : ℝ := ∑ i, r i ^ 2
      let U : ℝ := ∑ i, u i ^ 2
      let D : ℝ := ∑ i, r i * u i
      let P : ℝ := ∑ j, |b j|
      have hcard : (∑ j : Fin (p m), if b j ≠ 0 then (1 : ℝ) else 0) = k :=
        Finset.sum_boole (fun j => b j ≠ 0) Finset.univ
      have hv : (∑ j, v j ^ 2) = k := by
        rw [← hcard]
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy (b j) 0 with h | h | h
        · simp [v, h, h.ne, not_lt_of_ge h.le]
        · simp [v, h]
        · simp [v, h, h.ne']
      have hR : R ≤ ∑ i : Fin (n m), y i ^ 2 := by
        have h0 := (fitPath m).minimizes w.1 y lam hlam.le (0 : LassoVec (p m))
        have hh : (1 / 2 : ℝ) * R + lam * P ≤ (1 / 2 : ℝ) * (∑ i, y i ^ 2) := by
          simpa [lassoObjective, b, r, R, P] using h0
        have hp0 : 0 ≤ P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith only [hh, mul_nonneg hlam.le hp0]
      let bstep (t : ℝ) : LassoVec (p m) := fun j => b j + t * v j
      have hloss (t : ℝ) : (∑ i : Fin (n m), (y i - ∑ j : Fin (p m), w.1 i j * bstep t j) ^ 2) =
          R - 2 * t * D + t ^ 2 * U := by
        calc
          _ = ∑ i, (r i ^ 2 - (2 * t) * (r i * u i) + t ^ 2 * u i ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            have he : (∑ j : Fin (p m), w.1 i j * bstep t j) = (∑ j, w.1 i j * b j) + t * u i := by
              rw [show t * u i = ∑ j, t * (w.1 i j * v j) from Finset.mul_sum .., ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              dsimp [bstep]
              ring
            rw [he]
            dsimp [r]
            ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hvabs : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin (p m),
          |bstep t j| = |b j| + t * (if b j ≠ 0 then (1 : ℝ) else 0) := by
        rw [Filter.eventually_all]
        intro j
        rcases lt_trichotomy (b j) 0 with h | h | h
        · have he : ∀ᶠ t : ℝ in 𝓝 0, t > b j := by
            exact tendsto_id.eventually_const_lt h
          filter_upwards [he] with t ht
          have hnot : ¬ 0 < b j := not_lt_of_ge h.le
          have hh : b j + -t < 0 := by linarith
          simp [bstep, v, hnot, h, h.ne, abs_of_neg]
          rw [abs_of_neg hh]
          ring
        · exact Filter.Eventually.of_forall (fun t => by simp [bstep, v, h])
        · have he : ∀ᶠ t : ℝ in 𝓝 0, t > -b j := by
            exact tendsto_id.eventually_const_lt (by linarith)
          filter_upwards [he] with t ht
          have hh : 0 ≤ b j + t := by linarith
          simp [bstep, v, h, h.ne', abs_of_nonneg, hh, h.le]
      let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (R - 2 * t * D + t ^ 2 * U) + lam * (P + t * k)
      have hEq : (fun t => lassoObjective w.1 y lam (bstep t)) =ᶠ[𝓝 0] F := by
        filter_upwards [hvabs] with t ht
        have hpen : (∑ j, |bstep t j|) = P + t * k := by
          rw [← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => ht j)
        simp only [lassoObjective, hloss, hpen, F]
      have hmin : IsLocalMin F 0 := hEq.isLocalMin_iff.mp (by
        apply Filter.Eventually.of_forall
        intro t
        have ht := (fitPath m).minimizes w.1 y lam hlam.le (bstep t)
        simpa [bstep, b] using ht)
      have hder : HasDerivAt F (lam * k - D) 0 := by
        have hi : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
        have h1 := (hasDerivAt_const (0 : ℝ) R).sub ((hi.const_mul 2).mul_const D)
        have h2 := (hi.fun_pow 2).mul_const U
        have h3 := (hasDerivAt_const (0 : ℝ) P).add (hi.mul_const k)
        convert ((h1.add h2).const_mul (1 / 2)).add (h3.const_mul lam) using 1 <;> norm_num <;> ring
      have heq : lam * k = D := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hder)
      let re : EuclideanSpace ℝ (Fin (n m)) := WithLp.toLp 2 r
      let ue : EuclideanSpace ℝ (Fin (n m)) := WithLp.toLp 2 u
      have hi : inner ℝ re ue = D := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [re, ue, D, dotProduct, mul_comm]
      have hD : D ^ 2 ≤ R * U := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm re ue) 2
        rw [hi, sq_abs, mul_pow, hNormSq re, hNormSq ue] at hh
        exact hh
      have hU : U ≤ Xnorm m w ^ 2 * k := by
        rw [← hv]
        exact hMatSq m w v
      by_cases hk : k = 0
      · change lam ^ 2 * k ≤ _
        rw [hk, mul_zero]
        positivity
      · have hk₀ : 0 < k := lt_of_le_of_ne (by dsimp [k]; positivity) (Ne.symm hk)
        have hY₀ : 0 ≤ ∑ i : Fin (n m), y i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have hh := hD.trans (mul_le_mul hR hU (Finset.sum_nonneg fun _ _ => sq_nonneg _) hY₀)
        rw [← heq, mul_pow] at hh
        have hf : (lam ^ 2 * k) * k ≤ (Xnorm m w ^ 2 * (∑ i : Fin (n m), y i ^ 2)) * k := by
          convert hh using 1 <;> ring
        exact le_of_mul_le_mul_right hf hk₀
    have hpR (m : ℕ) : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hnR (m : ℕ) : 0 < (n m : ℝ) := by exact_mod_cast hnPos m
    have hB₂ : 0 ≤ b₂ := integral_nonneg (fun x => sq_nonneg x)
    have hY : 0 ≤ Y b₂ := by dsimp [Y]; positivity
    have hCut : K ^ 2 * Y b₂ ≤ c * L ^ 2 := by
      have hq : 0 ≤ K ^ 2 * Y b₂ / c := by positivity
      have hsl : Real.sqrt (K ^ 2 * Y b₂ / c) ≤ L := by dsimp [L]; linarith
      have hh := Real.sq_sqrt hq
      have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsl 2) hc.le
      rw [hh, mul_div_cancel₀ _ hc.ne', mul_comm c] at hm
      simpa only [mul_comm (L ^ 2) c] using hm
    have hEnergy (m : ℕ) (w : LassoSample (n m) (p m)) (hw : w ∈ E m) :
        Xnorm m w ≤ K ∧ (∑ i : Fin (n m), lassoResponse w i ^ 2) ≤ Y b₂ * (p m : ℝ) := by
      have hr : (n m : ℝ) / (p m : ℝ) < delta + 1 := by
        by_contra h
        simp [E, h] at hw
      have hh : w ∈ GX m ∩ (GB m ∩ GZ m) := by simpa only [E, if_pos hr] using hw
      have hx : Xnorm m w ≤ K := hh.1
      have hbs : (∑ j : Fin (p m), w.2.1 j ^ 2) ≤ (b₂ + 1) * (p m : ℝ) := by
        have hb := (abs_le.mp (show |B m w - b₂| ≤ 1 from hh.2.1)).2
        exact (div_le_iff₀ (hpR m)).mp (show B m w ≤ b₂ + 1 by linarith)
      have hzs : (∑ j : Fin (n m), w.2.2 j ^ 2) ≤ ((s : ℝ) ^ 2 + 1) * (n m : ℝ) := by
        have hz := (abs_le.mp (show |Z m w - (s : ℝ) ^ 2| ≤ 1 from hh.2.2)).2
        exact (div_le_iff₀ (hnR m)).mp (show Z m w ≤ (s : ℝ) ^ 2 + 1 by linarith)
      refine ⟨hx, ?_⟩
      have hXβ : (∑ i : Fin (n m), (∑ j : Fin (p m), w.1 i j * w.2.1 j) ^ 2) ≤
          Xnorm m w ^ 2 * (∑ j : Fin (p m), w.2.1 j ^ 2) := hMatSq m w w.2.1
      have hXβ' : (∑ i : Fin (n m), (∑ j : Fin (p m), w.1 i j * w.2.1 j) ^ 2) ≤
          K ^ 2 * ((b₂ + 1) * (p m : ℝ)) := by
        exact hXβ.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2) hbs
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg K))
      have hRatio' := (div_lt_iff₀ (hpR m)).mp hr
      have hzs' := hzs.trans (mul_le_mul_of_nonneg_left hRatio'.le (by positivity : 0 ≤ (s : ℝ) ^ 2 + 1))
      have hy : (∑ i : Fin (n m), lassoResponse w i ^ 2) ≤
          ∑ i : Fin (n m), (2 * (∑ j : Fin (p m), w.1 i j * w.2.1 j) ^ 2 + 2 * (w.2.2 i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [lassoResponse]
        nlinarith [sq_nonneg ((∑ j : Fin (p m), w.1 i j * w.2.1 j) - w.2.2 i)]
      refine hy.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [Y]
      linarith only [hXβ', hzs']
    have hGood (m : ℕ) (w : LassoSample (n m) (p m)) (hw : w ∈ E m)
        (lam : ℝ) (hlam : L < lam) : selectedFraction m w lam ≤ c := by
      have hL₀ : 0 < L := hl.trans hL
      have hlam₀ : 0 < lam := hL₀.trans hlam
      obtain ⟨hx, hy⟩ := hEnergy m w hw
      have hsel := (hDet m w lam hlam₀).trans (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) hx 2) hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg K))
      have hh : K ^ 2 * (Y b₂ * (p m : ℝ)) ≤ lam ^ 2 * (c * (p m : ℝ)) := by
        calc
          K ^ 2 * (Y b₂ * (p m : ℝ)) = (K ^ 2 * Y b₂) * (p m : ℝ) := by ring
          _ ≤ (c * L ^ 2) * (p m : ℝ) := mul_le_mul_of_nonneg_right hCut (hpR m).le
          _ ≤ (c * lam ^ 2) * (p m : ℝ) := by gcongr
          _ = lam ^ 2 * (c * (p m : ℝ)) := by ring
      exact (div_le_iff₀ (hpR m)).mpr (le_of_mul_le_mul_left (hsel.trans hh) (by positivity))
    refine ⟨hL, E, hEmeas, hEprob, hGood, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEcompl
      (fun _ => measureReal_nonneg) (fun m => measureReal_mono ?_)
    intro w hw hwE
    obtain ⟨lam, hlam, hbad⟩ := hw
    exact (not_lt_of_ge (hGood m w hwE lam hlam)) hbad
  /- @proof-region region.target-node.session.aad826a7c4c0a71c end -/

end

end Statlib.Imported

