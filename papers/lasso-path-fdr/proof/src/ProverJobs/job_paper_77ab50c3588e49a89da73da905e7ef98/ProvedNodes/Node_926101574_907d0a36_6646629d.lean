import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ProvedNodes.Node_2705991750_a2f5b29d_1dd59a8c
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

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
theorem lasso_response_energy_907d0a36 : ∀ (delta : ℝ) (hDelta : 0 < delta)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPriorProb : IsProbabilityMeasure prior)
    (hPriorSecond : Integrable (fun b : ℝ => b ^ (2 : ℕ)) prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma),
    ∃ c5 : ℝ, 0 < c5 ∧
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) |
          (lassoL2Norm (lassoResponse sample)) ^ (2 : ℕ) ≤ c5 * (p m : ℝ)})
        atTop (𝓝 (1 : ℝ)) := by
  /- @proof-region region.target-node.session.f20558bfae09540b begin -/
  intro delta hDelta n p hnPos hpPos hn hp hRatio prior hPriorProb hPriorSecond sigma hSigma
  let R : ℝ := delta + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hdim : ∀ᶠ m in atTop, (n m : ℝ) ≤ R * (p m : ℝ) := by
    have hh : ∀ᶠ m in atTop, (n m : ℝ) / (p m : ℝ) < R :=
      hRatio.eventually (gt_mem_nhds (by dsimp [R]; linarith))
    filter_upwards [hh] with m hm
    have hpm : (0 : ℝ) < p m := by exact_mod_cast hpPos m
    exact le_of_lt ((div_lt_iff₀ hpm).mp hm)
  let U : ℝ := 2 + (Real.sqrt delta)⁻¹
  have hU : 0 < U := by dsimp [U]; positivity
  have hspec := (ext_gaussian_wishart_spectral_edge_limits_see_36_4e38c0b2
    delta hDelta n p hnPos hpPos hn hp hRatio).2.2 1 (by norm_num)
  let B : ℝ := 1 + ∫ b : ℝ, b ^ 2 ∂prior
  have hB : 0 < B := by
    have hh : 0 ≤ ∫ b : ℝ, b ^ 2 ∂prior := integral_nonneg (fun _ => sq_nonneg _)
    dsimp [B]
    linarith
  let D : ℝ := 1 + ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (sigma ^ 2)
  have hD : 0 < D := by
    have hh : 0 ≤ ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (sigma ^ 2) :=
      integral_nonneg (fun _ => sq_nonneg _)
    dsimp [D]
    linarith
  let Q : Measure ℝ := gaussianReal 0 (sigma ^ 2)
  have hQ : Integrable (fun x : ℝ => x ^ 2) Q :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
      (μ₀ := 0) (v := sigma ^ 2) 2 1 (by simp)).integrable (by norm_num)
  have hbeta := (finite_product_square_energy_tendsto_a2f5b29d prior hPriorProb
    hPriorSecond B (by dsimp [B]; linarith)).comp hp
  have hnoise := (finite_product_square_energy_tendsto_a2f5b29d Q (by dsimp [Q]; infer_instance)
    hQ D (by dsimp [D, Q]; linarith)).comp hn
  let lawX (m : ℕ) : Measure (LassoDesign (n m) (p m)) :=
    Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
  let lawB (m : ℕ) : Measure (LassoVec (p m)) := Measure.pi (fun _ : Fin (p m) => prior)
  let lawZ (m : ℕ) : Measure (LassoVec (n m)) := Measure.pi (fun _ : Fin (n m) => Q)
  let E (k : ℕ) (v : LassoVec k) : ℝ := ∑ j : Fin k, (v j) ^ 2
  have hE (k : ℕ) (v : LassoVec k) : (lassoL2Norm v) ^ 2 = E k v := by
    exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))
  let SB (m : ℕ) : Set (LassoVec (p m)) := {v | E (p m) v ≤ B * (p m : ℝ)}
  let SZ (m : ℕ) : Set (LassoVec (n m)) := {v | E (n m) v ≤ D * (n m : ℝ)}
  have hEc (k : ℕ) : Continuous (E k) := by
    unfold E
    fun_prop
  have hSB (m : ℕ) : MeasurableSet (SB m) := measurableSet_le (hEc _).measurable measurable_const
  have hSZ (m : ℕ) : MeasurableSet (SZ m) := measurableSet_le (hEc _).measurable measurable_const
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  haveI (m : ℕ) : IsProbabilityMeasure (lawX m) := by
    letI : ∀ _ : Fin (n m), IsProbabilityMeasure
        (Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) :=
      fun _ => by infer_instance
    unfold lawX
    exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
  haveI (m : ℕ) : IsProbabilityMeasure (lawB m) := by dsimp [lawB]; infer_instance
  haveI (m : ℕ) : IsProbabilityMeasure (lawZ m) := by dsimp [lawZ]; infer_instance
  exact open scoped Matrix.Norms.L2Operator in by
    have hXle (m : ℕ) (X : Matrix (Fin (n m)) (Fin (p m)) ℝ) :
        ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X‖ ≤
          Real.sqrt (sSup (spectrum ℝ (X.conjTranspose * X))) := by
      let G := X.conjTranspose * X
      letI : Nonempty (Fin (p m)) := Fin.pos_iff_nonempty.mp (hpPos m)
      have hG := Matrix.posSemidef_conjTranspose_mul_self X
      change G.PosSemidef at hG
      have hH := hG.isHermitian
      have hS : BddAbove (spectrum ℝ G) := (spectrum.isCompact G).bddAbove
      let i0 : Fin (p m) := Classical.choice inferInstance
      have hS0 : 0 ≤ sSup (spectrum ℝ G) :=
        (hG.eigenvalues_nonneg i0).trans (le_csSup hS (hH.eigenvalues_mem_spectrum_real i0))
      let V : Matrix (Fin (p m)) (Fin (p m)) ℝ := ↑hH.eigenvectorUnitary
      have hVu : V ∈ unitary (Matrix (Fin (p m)) (Fin (p m)) ℝ) := hH.eigenvectorUnitary.property
      have hdiag : G = V * Matrix.diagonal hH.eigenvalues * star V := by
        simpa [V, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hH.spectral_theorem
      have h1 : ‖(1 : Matrix (Fin (p m)) (Fin (p m)) ℝ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun _ => by simp)
      have hVs : ‖V‖ * ‖V‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
          Unitary.star_mul_self_of_mem hVu]
        exact h1
      have hV : ‖V‖ ≤ 1 := by nlinarith [norm_nonneg V]
      have hV' : ‖star V‖ ≤ 1 := by
        rwa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      have hnorm : ‖G‖ ≤ sSup (spectrum ℝ G) := calc
        ‖G‖ = ‖V * Matrix.diagonal hH.eigenvalues * star V‖ := congrArg norm hdiag
        _ ≤ ‖V * Matrix.diagonal hH.eigenvalues‖ * ‖star V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖V‖ * ‖Matrix.diagonal hH.eigenvalues‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hV' (norm_nonneg _) (by positivity)
        _ ≤ ‖Matrix.diagonal hH.eigenvalues‖ := by
          rw [mul_one]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (norm_nonneg (Matrix.diagonal hH.eigenvalues))
        _ ≤ sSup (spectrum ℝ G) := by
          rw [Matrix.l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg hS0).2 (fun i => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hG.eigenvalues_nonneg i)]
            exact le_csSup hS (hH.eigenvalues_mem_spectrum_real i))
      have hh := Real.sqrt_le_sqrt hnorm
      change Real.sqrt ‖X.conjTranspose * X‖ ≤ _ at hh
      rwa [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Matrix.l2_opNorm_def,
        Real.sqrt_sq (norm_nonneg _)] at hh
    let A (m : ℕ) : LassoDesign (n m) (p m) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin (p m)) →L[ℝ] EuclideanSpace ℝ (Fin (n m))) :=
      Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap
    let SX (m : ℕ) : Set (LassoDesign (n m) (p m)) := {X | ‖A m X‖ ≤ U}
    have hSX (m : ℕ) : MeasurableSet (SX m) := by
      have hh : Continuous (A m) := (A m).toLinearMap.continuous_of_finiteDimensional
      exact measurableSet_le hh.norm.measurable measurable_const
    have hXbad : Tendsto (fun m => (lawX m).real (SX m)ᶜ) atTop (𝓝 (0 : ℝ)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hspec
      · exact Eventually.of_forall (fun _ => measureReal_nonneg)
      · apply Eventually.of_forall
        intro m
        refine measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)
        have hh : U < ‖A m X‖ := lt_of_not_ge hX
        simp only [Set.mem_setOf_eq]
        apply le_trans _ (le_abs_self _)
        have ht := hh.trans_le (hXle m X)
        dsimp [U] at ht
        linarith
    have hXgood : Tendsto (fun m => (lawX m).real (SX m)) atTop (𝓝 (1 : ℝ)) := by
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hXbad
      have heq (m : ℕ) : 1 - (lawX m).real (SX m)ᶜ = (lawX m).real (SX m) := by
        rw [measureReal_compl (hSX m), measureReal_univ_eq_one]
        ring
      simpa only [heq, sub_zero] using hh
    let c : ℝ := 2 * U ^ 2 * B + 2 * D * R
    let SY (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      {s | E (n m) (lassoResponse s) ≤ c * (p m : ℝ)}
    have hSY (m : ℕ) : MeasurableSet (SY m) := by
      have hr : Continuous (lassoResponse : LassoSample (n m) (p m) → LassoVec (n m)) := by
        unfold lassoResponse
        fun_prop
      exact measurableSet_le ((hEc _).comp hr).measurable measurable_const
    let W (m : ℕ) := (lawX m).prod ((lawB m).prod (lawZ m))
    haveI (m : ℕ) : IsProbabilityMeasure (W m) := by
      change IsProbabilityMeasure ((lawX m).prod ((lawB m).prod (lawZ m)))
      infer_instance
    let S (m : ℕ) := (SX m) ×ˢ ((SB m) ×ˢ (SZ m))
    have hSprob : Tendsto (fun m => (W m).real (S m)) atTop (𝓝 (1 : ℝ)) := by
      have heq (m : ℕ) : (W m).real (S m) =
          (lawX m).real (SX m) * ((lawB m).real (SB m) * (lawZ m).real (SZ m)) := by
        simp only [W, S, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      have hb : Tendsto (fun m => (lawB m).real (SB m)) atTop (𝓝 (1 : ℝ)) := hbeta
      have hz : Tendsto (fun m => (lawZ m).real (SZ m)) atTop (𝓝 (1 : ℝ)) := hnoise
      simpa only [heq, mul_one] using hXgood.mul (hb.mul hz)
    have hnorm (k : ℕ) (v : LassoVec k) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 = E k v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [E, Real.norm_eq_abs, sq_abs]
    have hmul (m : ℕ) (X : LassoDesign (n m) (p m)) (b : LassoVec (p m))
        (hX : X ∈ SX m) : E (n m) (X.mulVec b) ≤ U ^ 2 * E (p m) b := by
      let v : EuclideanSpace ℝ (Fin (p m)) := WithLp.toLp 2 b
      have hAx : A m X v = (WithLp.toLp 2 (X.mulVec b) : EuclideanSpace ℝ (Fin (n m))) := by
        change Matrix.toEuclideanLin X v = _
        rw [Matrix.toEuclideanLin_apply]
      have hh := (ContinuousLinearMap.le_opNorm (A m X) v).trans
        (mul_le_mul_of_nonneg_right (show ‖A m X‖ ≤ U from hX) (norm_nonneg v))
      rw [hAx] at hh
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [mul_pow, hnorm] at hsq
      change E (n m) (X.mulVec b) ≤ U ^ 2 * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (p m)))‖ ^ 2 at hsq
      rwa [hnorm] at hsq
    have hsub : ∀ᶠ m in atTop, S m ⊆ SY m := by
      filter_upwards [hdim] with m hm
      intro s hs
      obtain ⟨hX, hb, hz⟩ := Set.mem_prod.mp hs |>.imp_right Set.mem_prod.mp
      have h1 : E (n m) (lassoResponse s) ≤
          2 * E (n m) (s.1.mulVec s.2.1) + 2 * E (n m) s.2.2 := by
        simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        change (s.1.mulVec s.2.1 i + s.2.2 i) ^ 2 ≤ _
        nlinarith [sq_nonneg (s.1.mulVec s.2.1 i - s.2.2 i)]
      have h2 : E (n m) (s.1.mulVec s.2.1) ≤ U ^ 2 * (B * (p m : ℝ)) :=
        (hmul m s.1 s.2.1 hX).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg U))
      have h3 : E (n m) s.2.2 ≤ D * (R * (p m : ℝ)) :=
        (show E (n m) s.2.2 ≤ D * (n m : ℝ) from hz).trans
          (mul_le_mul_of_nonneg_left hm hD.le)
      change E (n m) (lassoResponse s) ≤ c * (p m : ℝ)
      calc
        _ ≤ 2 * E (n m) (s.1.mulVec s.2.1) + 2 * E (n m) s.2.2 := h1
        _ ≤ 2 * (U ^ 2 * (B * (p m : ℝ))) + 2 * (D * (R * (p m : ℝ))) := by gcongr
        _ = _ := by dsimp [c]; ring
    refine ⟨c, by dsimp [c]; positivity, ?_⟩
    have hlim : Tendsto (fun m => (W m).real (SY m)) atTop (𝓝 (1 : ℝ)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hSprob tendsto_const_nhds
      · filter_upwards [hsub] with m hm
        exact measureReal_mono hm (measure_ne_top _ _)
      · exact Eventually.of_forall (fun _ => measureReal_le_one)
    simpa only [W, lawX, lawB, lawZ, Q, SY, lassoWorkingLaw, hE] using hlim
  /- @proof-region region.target-node.session.f20558bfae09540b end -/

end

end Statlib.Imported

