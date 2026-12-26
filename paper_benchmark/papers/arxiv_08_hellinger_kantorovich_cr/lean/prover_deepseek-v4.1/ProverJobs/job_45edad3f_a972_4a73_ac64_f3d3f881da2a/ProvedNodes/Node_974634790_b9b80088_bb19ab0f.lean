import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fderiv_zero_of_zero_set_density_one_b9b80088 : ∀ {d : ℕ} (hd : 0 < d) (x₀ : DataSpace d) (f : DataSpace d → ℝ)
    (hdiff : DifferentiableAt ℝ f x₀)
    (hf0 : f x₀ = 0)
    (hdensity :
      Filter.Tendsto
        (fun r : ℝ =>
          ((volume : Measure (DataSpace d))
              ({y : DataSpace d | f y = 0} ∩
                {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)})).toReal /
            ((volume : Measure (DataSpace d))
              {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (1 : ℝ))),
    fderiv ℝ f x₀ = 0 := by
  /- @proof-region region.target-node.session.ac8e3c9964765f04 begin -/
  intro d hd x₀ f hdiff hf0 hdensity
  classical
  by_contra hderiv_ne
  let L : DataSpace d →L[ℝ] ℝ := fderiv ℝ f x₀
  have hLdiff : HasFDerivAt f L x₀ := hdiff.hasFDerivAt
  have hLne' : L ≠ 0 := by
    simpa [L] using hderiv_ne
  have hbasis : ∃ i : Fin d, L (Pi.single i (1 : ℝ)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hLne'
    ext x
    have hx : x = ∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : DataSpace d) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L x = L (∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : DataSpace d)) := congrArg L hx
      _ = ∑ i : Fin d, x i • L (Pi.single i (1 : ℝ) : DataSpace d) := by simp
      _ = 0 := by simp [h]
  rcases hbasis with ⟨i, hi⟩
  let s : ℝ := 1 / (2 * ((d : ℝ) + 2))
  have hs_pos : 0 < s := by positivity
  let z₀ : DataSpace d := s • (Pi.single i (1 : ℝ) : DataSpace d)
  have hz₀_ne : L z₀ ≠ 0 := by
    dsimp [z₀]
    rw [map_smul]
    exact smul_ne_zero hs_pos.ne' hi
  let c : ℝ := |L z₀| / 2
  have hc_pos : 0 < c := by positivity
  let ρ : ℝ := min s (c / (2 * (‖L‖ + 1)))
  have hρ_pos : 0 < ρ := by
    exact lt_min hs_pos (by positivity)
  have hρ_le_s : ρ ≤ s := min_le_left _ _
  have hρ_le_c : ρ ≤ c / (2 * (‖L‖ + 1)) := min_le_right _ _
  let S : Set (DataSpace d) := Metric.closedBall z₀ ρ
  have hcoord : ∀ z ∈ S, ∀ k : Fin d, |z k| ≤ 1 / ((d : ℝ) + 2) := by
    intro z hz k
    have hdist : dist z z₀ ≤ ρ := Metric.mem_closedBall.mp hz
    have hcoorddist : ∀ j : Fin d, dist (z j) (z₀ j) ≤ ρ :=
      (dist_pi_le_iff hρ_pos.le).mp hdist
    have hk : |z k - z₀ k| ≤ ρ := by
      simpa [Real.dist_eq] using hcoorddist k
    have hz₀k : |z₀ k| ≤ s := by
      by_cases hki : k = i
      · subst k
        simp [z₀, Pi.single_apply, hs_pos.le, abs_of_pos hs_pos]
      · simp [z₀, Pi.single_apply, hki, hs_pos.le]
    have htri : |z k| ≤ |z k - z₀ k| + |z₀ k| := by
      calc
        |z k| = |(z k - z₀ k) + z₀ k| := by ring_nf
        _ ≤ |z k - z₀ k| + |z₀ k| := abs_add_le _ _
    have hsum : ρ + s ≤ s + s := by linarith
    have htwo_s : s + s = 1 / ((d : ℝ) + 2) := by
      dsimp [s]
      field_simp
      ring
    linarith
  have hS_sq_lt_one : ∀ z ∈ S, euclidNormSq z < 1 := by
    intro z hz
    let B : ℝ := 1 / ((d : ℝ) + 2)
    have hBpos : 0 ≤ B := by positivity
    have hsum_le : (∑ k : Fin d, (z k) ^ 2) ≤ ∑ _k : Fin d, B ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have habs := hcoord z hz k
      have hpow := pow_le_pow_left₀ (abs_nonneg (z k)) habs 2
      simpa [B, sq_abs] using hpow
    have hcard : ∑ _k : Fin d, B ^ 2 = (d : ℝ) * B ^ 2 := by simp
    have hfrac : (d : ℝ) * B ^ 2 < 1 := by
      dsimp [B]
      have hpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hsum_le' : (∑ k : Fin d, (z k) ^ 2) ≤ (d : ℝ) * B ^ 2 := by
      simpa [hcard] using hsum_le
    dsimp [euclidNormSq]
    exact lt_of_le_of_lt hsum_le' hfrac
  have hL_lower : ∀ z ∈ S, c ≤ |L z| := by
    intro z hz
    have hdist : dist z z₀ ≤ ρ := Metric.mem_closedBall.mp hz
    have hnorm : ‖z - z₀‖ ≤ ρ := by simpa [dist_eq_norm] using hdist
    have hdiffnorm : |L z - L z₀| ≤ ‖L‖ * ‖z - z₀‖ := by
      have h1 : L z - L z₀ = L (z - z₀) := by rw [map_sub]
      rw [h1]
      simpa [Real.norm_eq_abs] using L.le_opNorm (z - z₀)
    have hnormrho : ‖L‖ * ρ ≤ c / 2 := by
      have hdenpos : 0 < 2 * (‖L‖ + 1) := by positivity
      have h1 : ‖L‖ * ρ ≤ ‖L‖ * (c / (2 * (‖L‖ + 1))) :=
        mul_le_mul_of_nonneg_left hρ_le_c (norm_nonneg L)
      have h2 : ‖L‖ * (c / (2 * (‖L‖ + 1))) ≤ c / 2 := by
        calc
          ‖L‖ * (c / (2 * (‖L‖ + 1))) = (‖L‖ * c) / (2 * (‖L‖ + 1)) := by
            rw [mul_div_assoc]
          _ ≤ c / 2 := by
            rw [div_le_iff₀ hdenpos]
            nlinarith [hc_pos, norm_nonneg L]
      exact le_trans h1 h2
    have hclose : |L z - L z₀| ≤ c / 2 := by
      exact le_trans hdiffnorm (le_trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)) hnormrho)
    have habs_sub : |L z₀ - L z| = |L z - L z₀| := abs_sub_comm _ _
    have htri : |L z₀| ≤ |L z| + |L z₀ - L z| := by
      have hEq : L z₀ = L z + (L z₀ - L z) := by ring
      calc
        |L z₀| = |L z + (L z₀ - L z)| := congrArg abs hEq
        _ ≤ |L z| + |L z₀ - L z| := abs_add_le _ _
    have hz₀abs : |L z₀| = 2 * c := by dsimp [c]; ring
    linarith
  have hnormSq_smul : ∀ (a : ℝ) (z : DataSpace d),
      euclidNormSq (a • z) = a ^ 2 * euclidNormSq z := by
    intro a z
    change (∑ k : Fin d, (a • z) k ^ 2) = a ^ 2 * ∑ k : Fin d, (z k) ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  let U : Set (DataSpace d) := {z : DataSpace d | euclidNormSq z ≤ 1}
  have hS_sub_U : S ⊆ U := by
    intro z hz
    exact le_of_lt (hS_sq_lt_one z hz)
  have hS_measure : (volume : Measure (DataSpace d)) S = ENNReal.ofReal ((2 * ρ) ^ d) := by
    dsimp [S]
    simpa using Real.volume_pi_closedBall z₀ hρ_pos.le
  have hS_measure_pos : 0 < (volume : Measure (DataSpace d)) S := by
    rw [hS_measure]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by linarith) d)
  have hU_pos : 0 < (volume : Measure (DataSpace d)) U :=
    lt_of_lt_of_le hS_measure_pos (MeasureTheory.measure_mono hS_sub_U)
  have hU_sub_cube : U ⊆ Metric.closedBall (0 : DataSpace d) 1 := by
    intro z hz
    rw [Metric.mem_closedBall]
    have hcoord_le : ∀ k : Fin d, |z k| ≤ 1 := by
      intro k
      have hterm : (z k) ^ 2 ≤ ∑ j : Fin d, (z j) ^ 2 := by
        simpa using Finset.single_le_sum (f := fun j : Fin d => (z j) ^ 2)
          (by intro j _; positivity) (Finset.mem_univ k)
      have hzU : euclidNormSq z ≤ 1 := by simpa [U] using hz
      have hsum : ∑ j : Fin d, (z j) ^ 2 ≤ 1 := by
        dsimp [euclidNormSq] at hzU
        exact hzU
      exact (sq_le_one_iff_abs_le_one (z k)).mp (le_trans hterm hsum)
    rw [dist_pi_le_iff zero_le_one]
    intro k
    simpa [Real.dist_eq] using hcoord_le k
  have hcube_measure : (volume : Measure (DataSpace d)) (Metric.closedBall (0 : DataSpace d) 1)
      = ENNReal.ofReal ((2 * 1) ^ d) := by
    simpa using Real.volume_pi_closedBall (0 : DataSpace d) zero_le_one
  have hcube_finite : (volume : Measure (DataSpace d)) (Metric.closedBall (0 : DataSpace d) 1) < ⊤ := by
    rw [hcube_measure]
    exact ENNReal.ofReal_lt_top
  have hU_lt_top : (volume : Measure (DataSpace d)) U < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hU_sub_cube) hcube_finite
  have hS_lt_top : (volume : Measure (DataSpace d)) S < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hS_sub_U) hU_lt_top
  have hscale : ∀ (r : ℝ), 0 < r → ∀ E : Set (DataSpace d),
      (volume : Measure (DataSpace d)) ((fun z : DataSpace d => x₀ + r • z) '' E)
        = ENNReal.ofReal
            |LinearMap.det
              ((r • ContinuousLinearMap.id ℝ (DataSpace d) : DataSpace d →L[ℝ] DataSpace d) :
                DataSpace d →ₗ[ℝ] DataSpace d)| *
            (volume : Measure (DataSpace d)) E := by
    intro r _ E
    let T : DataSpace d →L[ℝ] DataSpace d := r • ContinuousLinearMap.id ℝ (DataSpace d)
    change (volume : Measure (DataSpace d)) ((fun z : DataSpace d => x₀ + r • z) '' E)
      = ENNReal.ofReal |LinearMap.det (T : DataSpace d →ₗ[ℝ] DataSpace d)| *
          (volume : Measure (DataSpace d)) E
    have hpre : (fun z : DataSpace d => x₀ + r • z) '' E
        = (fun y : DataSpace d => -x₀ + y) ⁻¹' (T '' E) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        simp [T]
      · rintro ⟨z, hz, hzy⟩
        refine ⟨z, hz, ?_⟩
        have hEq := congrArg (fun w : DataSpace d => x₀ + w) hzy
        simpa [T, add_assoc] using hEq
    calc
      (volume : Measure (DataSpace d)) ((fun z : DataSpace d => x₀ + r • z) '' E)
          = (volume : Measure (DataSpace d)) ((fun y : DataSpace d => -x₀ + y) ⁻¹' (T '' E)) := by
            rw [hpre]
      _ = (volume : Measure (DataSpace d)) (T '' E) :=
            MeasureTheory.measure_preimage_add (volume : Measure (DataSpace d)) (-x₀) (T '' E)
      _ = ENNReal.ofReal |LinearMap.det (T : DataSpace d →ₗ[ℝ] DataSpace d)| *
            (volume : Measure (DataSpace d)) E :=
            MeasureTheory.Measure.addHaar_image_continuousLinearMap
              (volume : Measure (DataSpace d)) T E
  have hball_eq : ∀ (r : ℝ), 0 < r →
      {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}
        = (fun z : DataSpace d => x₀ + r • z) '' U := by
    intro r hr
    ext y
    constructor
    · intro hy
      let z : DataSpace d := r⁻¹ • (y - x₀)
      refine ⟨z, ?_, ?_⟩
      · dsimp [U, z]
        rw [hnormSq_smul]
        have hpow : (r⁻¹) ^ 2 * r ^ 2 = 1 := by
          field_simp [hr.ne']
        calc
          (r⁻¹) ^ 2 * euclidNormSq (y - x₀)
              ≤ (r⁻¹) ^ 2 * r ^ 2 := by
                apply mul_le_mul_of_nonneg_left hy
                positivity
          _ = 1 := hpow
      · dsimp [z]
        rw [smul_smul]
        have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        rw [hmul, one_smul]
        abel
    · rintro ⟨z, hz, rfl⟩
      change euclidNormSq ((x₀ + r • z) - x₀) ≤ r ^ (2 : ℕ)
      have hz' : euclidNormSq z ≤ 1 := hz
      have hsub : (x₀ + r • z) - x₀ = r • z := by abel
      rw [hsub, hnormSq_smul]
      calc
        r ^ 2 * euclidNormSq z ≤ r ^ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left hz' (sq_nonneg r)
        _ = r ^ (2 : ℕ) := by ring
  have hD_sub_B : ∀ (r : ℝ), 0 < r →
      (fun z : DataSpace d => x₀ + r • z) '' S ⊆
        {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)} := by
    intro r hr
    rw [hball_eq r hr]
    exact Set.image_mono hS_sub_U
  have hlittle :
      (fun y : DataSpace d => f y - f x₀ - L (y - x₀)) =o[nhds x₀] (fun y => y - x₀) :=
    (hasFDerivAtFilter_iff_isLittleO).mp hLdiff
  have hbound_eventually :
      ∀ᶠ y : DataSpace d in nhds x₀,
        |f y - f x₀ - L (y - x₀)| ≤ (c / 2) * ‖y - x₀‖ := by
    have h := Asymptotics.IsLittleO.bound hlittle (show 0 < c / 2 by linarith)
    simpa [Real.norm_eq_abs] using h
  have hneighborhood :
      {y : DataSpace d | |f y - f x₀ - L (y - x₀)| ≤ (c / 2) * ‖y - x₀‖} ∈ nhds x₀ :=
    hbound_eventually
  rw [Metric.mem_nhds_iff] at hneighborhood
  rcases hneighborhood with ⟨δ, hδpos, hδball⟩
  have hball_norm_le : ∀ (r : ℝ), 0 < r → ∀ y : DataSpace d,
      euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ) → ‖y - x₀‖ ≤ r := by
    intro r hr y hy
    rw [pi_norm_le_iff_of_nonneg hr.le]
    intro k
    have hterm : ((y - x₀) k) ^ 2 ≤ ∑ j : Fin d, ((y - x₀) j) ^ 2 := by
      simpa using Finset.single_le_sum (f := fun j : Fin d => ((y - x₀) j) ^ 2)
        (by intro j _; positivity) (Finset.mem_univ k)
    have hsum : ∑ j : Fin d, ((y - x₀) j) ^ 2 ≤ r ^ (2 : ℕ) := by
      simpa [euclidNormSq] using hy
    have hsq : ((y - x₀) k) ^ 2 ≤ r ^ 2 := le_trans hterm hsum
    have habs : |(y - x₀) k| ≤ |r| := (sq_le_sq).mp hsq
    simpa [Real.norm_eq_abs, abs_of_pos hr] using habs
  have hD_disjoint : ∀ (r : ℝ), 0 < r → r < δ →
      ∀ y ∈ (fun z : DataSpace d => x₀ + r • z) '' S, f y ≠ 0 := by
    intro r hr hrδ y hy hfy0
    rcases hy with ⟨z, hzS, rfl⟩
    have hyB : x₀ + r • z ∈ {w : DataSpace d | euclidNormSq (w - x₀) ≤ r ^ (2 : ℕ)} :=
      hD_sub_B r hr ⟨z, hzS, rfl⟩
    have hnorm_y : ‖(x₀ + r • z) - x₀‖ ≤ r := hball_norm_le r hr _ hyB
    have hdist_y : dist (x₀ + r • z) x₀ < δ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm_y hrδ
    have hb := hδball hdist_y
    have hsub : (x₀ + r • z) - x₀ = r • z := by abel
    have hLscale : L ((x₀ + r • z) - x₀) = r • L z := by
      rw [hsub, map_smul]
    have habsL : |L ((x₀ + r • z) - x₀)| = r * |L z| := by
      rw [hLscale, smul_eq_mul, abs_mul, abs_of_pos hr]
    have hLow := hL_lower z hzS
    have habs_L_ge : c * r ≤ |L ((x₀ + r • z) - x₀)| := by
      rw [habsL, mul_comm r (|L z|)]
      exact mul_le_mul_of_nonneg_right hLow hr.le
    have hb' : |L ((x₀ + r • z) - x₀)| ≤ (c / 2) * ‖(x₀ + r • z) - x₀‖ := by
      simpa [hfy0, hf0] using hb
    have habs_bound : |L ((x₀ + r • z) - x₀)| ≤ (c / 2) * r :=
      le_trans hb' (mul_le_mul_of_nonneg_left hnorm_y (by linarith))
    have hcontra : c * r ≤ (c / 2) * r := le_trans habs_L_ge habs_bound
    nlinarith [hc_pos, hr]
  have hdet_pos : ∀ (r : ℝ), 0 < r →
      0 < |LinearMap.det
        ((r • ContinuousLinearMap.id ℝ (DataSpace d) : DataSpace d →L[ℝ] DataSpace d) :
          DataSpace d →ₗ[ℝ] DataSpace d)| := by
    intro r hr
    have hlin :
        ((r • ContinuousLinearMap.id ℝ (DataSpace d) : DataSpace d →L[ℝ] DataSpace d) :
          DataSpace d →ₗ[ℝ] DataSpace d) =
          r • (LinearMap.id : DataSpace d →ₗ[ℝ] DataSpace d) := by
      ext x
      simp
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact abs_pos.mpr (pow_ne_zero _ hr.ne')
  have hBvol : ∀ (r : ℝ), 0 < r →
      (volume : Measure (DataSpace d))
          {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}
        = ENNReal.ofReal
            |LinearMap.det
              ((r • ContinuousLinearMap.id ℝ (DataSpace d) : DataSpace d →L[ℝ] DataSpace d) :
                DataSpace d →ₗ[ℝ] DataSpace d)| *
          (volume : Measure (DataSpace d)) U := by
    intro r hr
    rw [hball_eq r hr]
    exact hscale r hr U
  have hS_toReal_pos : 0 < ((volume : Measure (DataSpace d)) S).toReal :=
    ENNReal.toReal_pos (ne_of_gt hS_measure_pos) (ne_of_lt hS_lt_top)
  have hU_toReal_pos : 0 < ((volume : Measure (DataSpace d)) U).toReal :=
    ENNReal.toReal_pos (ne_of_gt hU_pos) (ne_of_lt hU_lt_top)
  let δ0 : ℝ := ((volume : Measure (DataSpace d)) S).toReal /
    ((volume : Measure (DataSpace d)) U).toReal
  have hδ0_pos : 0 < δ0 := div_pos hS_toReal_pos hU_toReal_pos
  have hsmall_bound : ∀ (r : ℝ), 0 < r → r < δ →
      (((volume : Measure (DataSpace d))
          ({y : DataSpace d | f y = 0} ∩
            {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)})).toReal /
        ((volume : Measure (DataSpace d))
          {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}).toReal)
        ≤ 1 - δ0 := by
    intro r hr hrδ
    let D : Set (DataSpace d) := (fun z : DataSpace d => x₀ + r • z) '' S
    let B : Set (DataSpace d) := {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}
    let Z : Set (DataSpace d) := {y : DataSpace d | f y = 0}
    change ((volume : Measure (DataSpace d)) (Z ∩ B)).toReal /
        ((volume : Measure (DataSpace d)) B).toReal ≤ 1 - δ0
    let q : ENNReal := ENNReal.ofReal
      |LinearMap.det
        ((r • ContinuousLinearMap.id ℝ (DataSpace d) : DataSpace d →L[ℝ] DataSpace d) :
          DataSpace d →ₗ[ℝ] DataSpace d)|
    have hBvol_r : (volume : Measure (DataSpace d)) B =
        q * (volume : Measure (DataSpace d)) U := by
      simpa [B, q] using hBvol r hr
    have hDvol_r : (volume : Measure (DataSpace d)) D =
        q * (volume : Measure (DataSpace d)) S := by
      dsimp [D, q]
      exact hscale r hr S
    have hq_lt_top : q < ⊤ := by simp [q]
    have hq_toReal_pos : 0 < q.toReal := by
      dsimp [q]
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
      exact hdet_pos r hr
    have hB_lt_top : (volume : Measure (DataSpace d)) B < ⊤ := by
      rw [hBvol_r]
      exact ENNReal.mul_lt_top hq_lt_top hU_lt_top
    have hD_lt_top : (volume : Measure (DataSpace d)) D < ⊤ := by
      rw [hDvol_r]
      exact ENNReal.mul_lt_top hq_lt_top hS_lt_top
    have hDmeas : MeasurableSet D := by
      have hDpre : D = (fun y : DataSpace d => r⁻¹ • (y - x₀)) ⁻¹' S := by
        dsimp [D]
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          change r⁻¹ • ((x₀ + r • z) - x₀) ∈ S
          have hsub : (x₀ + r • z) - x₀ = r • z := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          exact hz
        · intro hy
          refine ⟨r⁻¹ • (y - x₀), hy, ?_⟩
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          abel
      have hg_cont : Continuous (fun y : DataSpace d => r⁻¹ • (y - x₀)) := by fun_prop
      rw [hDpre]
      exact (Metric.isClosed_closedBall.measurableSet).preimage hg_cont.measurable
    have hDsubB : D ⊆ B := hD_sub_B r hr
    have hZsub : Z ∩ B ⊆ B \ D := by
      intro y hy
      rcases hy with ⟨hyZ, hyB⟩
      refine ⟨hyB, ?_⟩
      intro hyD
      exact (hD_disjoint r hr hrδ y hyD) hyZ
    have hmeas_le : (volume : Measure (DataSpace d)) (Z ∩ B) ≤
        (volume : Measure (DataSpace d)) (B \ D) :=
      MeasureTheory.measure_mono hZsub
    have hD_null : NullMeasurableSet D (volume : Measure (DataSpace d)) :=
      hDmeas.nullMeasurableSet
    have hdiff : (volume : Measure (DataSpace d)) (B \ D)
        = (volume : Measure (DataSpace d)) B - (volume : Measure (DataSpace d)) D :=
      MeasureTheory.measure_diff hDsubB hD_null (ne_of_lt hD_lt_top)
    have hBD_lt_top : (volume : Measure (DataSpace d)) (B \ D) < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hB_lt_top
    have hZreal1 :
        ((volume : Measure (DataSpace d)) (Z ∩ B)).toReal ≤
          ((volume : Measure (DataSpace d)) (B \ D)).toReal :=
      ENNReal.toReal_mono (ne_of_lt hBD_lt_top) hmeas_le
    have hdiff_real :
        ((volume : Measure (DataSpace d)) (B \ D)).toReal =
          ((volume : Measure (DataSpace d)) B).toReal -
            ((volume : Measure (DataSpace d)) D).toReal := by
      rw [hdiff]
      exact ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hDsubB) (ne_of_lt hB_lt_top)
    have hZreal_le :
        ((volume : Measure (DataSpace d)) (Z ∩ B)).toReal ≤
          ((volume : Measure (DataSpace d)) B).toReal -
            ((volume : Measure (DataSpace d)) D).toReal := by
      rw [hdiff_real] at hZreal1
      exact hZreal1
    have hB_real : ((volume : Measure (DataSpace d)) B).toReal
        = q.toReal * ((volume : Measure (DataSpace d)) U).toReal := by
      rw [hBvol_r, ENNReal.toReal_mul]
    have hD_real : ((volume : Measure (DataSpace d)) D).toReal
        = q.toReal * ((volume : Measure (DataSpace d)) S).toReal := by
      rw [hDvol_r, ENNReal.toReal_mul]
    rw [hB_real, hD_real] at hZreal_le
    have hBreal_pos : 0 < ((volume : Measure (DataSpace d)) B).toReal := by
      rw [hB_real]
      exact mul_pos hq_toReal_pos hU_toReal_pos
    rw [div_le_iff₀ hBreal_pos]
    rw [hB_real]
    change ((volume : Measure (DataSpace d)) (Z ∩ B)).toReal ≤
      (1 - ((volume : Measure (DataSpace d)) S).toReal /
        ((volume : Measure (DataSpace d)) U).toReal) *
        (q.toReal * ((volume : Measure (DataSpace d)) U).toReal)
    calc
      ((volume : Measure (DataSpace d)) (Z ∩ B)).toReal
          ≤ q.toReal * ((volume : Measure (DataSpace d)) U).toReal -
              q.toReal * ((volume : Measure (DataSpace d)) S).toReal := hZreal_le
      _ = (1 - ((volume : Measure (DataSpace d)) S).toReal /
            ((volume : Measure (DataSpace d)) U).toReal) *
            (q.toReal * ((volume : Measure (DataSpace d)) U).toReal) := by
            field_simp [hq_toReal_pos.ne', hU_toReal_pos.ne']
  have hdens := (Metric.tendsto_nhdsWithin_nhds).mp hdensity
  rcases hdens (δ0 / 2) (by positivity) with ⟨δd, hδd_pos, hδd⟩
  have hmin_pos : 0 < min δ δd := lt_min hδpos hδd_pos
  let r : ℝ := min δ δd / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    exact half_pos hmin_pos
  have hr_lt_δ : r < δ := by
    dsimp [r]
    exact lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
  have hr_lt_δd : r < δd := by
    dsimp [r]
    exact lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_right _ _)
  have hdist_r0 : dist r 0 < δd := by
    rw [Real.dist_eq]
    simpa [abs_of_pos hr_pos] using hr_lt_δd
  have hdens_r := hδd (x := r) hr_pos hdist_r0
  rw [Real.dist_eq] at hdens_r
  have hratio_gt : 1 - δ0 / 2 <
      (((volume : Measure (DataSpace d))
          ({y : DataSpace d | f y = 0} ∩
            {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)})).toReal /
        ((volume : Measure (DataSpace d))
          {y : DataSpace d | euclidNormSq (y - x₀) ≤ r ^ (2 : ℕ)}).toReal) := by
    have h_abs := (abs_lt.mp hdens_r).1
    linarith
  have hratio_le := hsmall_bound r hr_pos hr_lt_δ
  linarith

  /- @proof-region region.target-node.session.ac8e3c9964765f04 end -/

end Statlib.Imported

