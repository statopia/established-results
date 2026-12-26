import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ExternalNodes.Node_c42a753a036445eeafc2
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ProvedNodes
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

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

theorem paper_77ab50c3588e49a89da73da905e7ef98
    (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (lamMin lamMax : ℝ) (hLamMin : 0 < lamMin) (hLamOrder : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) |
          ∀ lam : ℝ, lam ∈ Set.Icc lamMin lamMax →
            lassoL2Norm ((fitPath m).fit sample.1 (lassoResponse sample) lam) ≤
              C * Real.sqrt (p m : ℝ)}) atTop (𝓝 (1 : ℝ))
:= by
  /- @proof-region region.root.4eb90e864f3d begin -/
  classical
  letI : IsProbabilityMeasure prior := hPrior.1
  let μ (m : ℕ) := lassoWorkingLaw (n m) (p m) prior sigma
  let γ (m : ℕ) : Measure (LassoDesign (n m) (p m)) :=
    Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
  letI (m : ℕ) : IsProbabilityMeasure (γ m) := by
    letI (i : Fin (n m)) : IsProbabilityMeasure
        (Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) :=
      Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  letI (m : ℕ) : IsProbabilityMeasure (μ m) := by
    let β := Measure.pi (fun _ : Fin (p m) => prior)
    let ζ := Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (sigma ^ 2))
    letI : IsProbabilityMeasure β := Measure.pi.instIsProbabilityMeasure _
    letI : IsProbabilityMeasure ζ := Measure.pi.instIsProbabilityMeasure _
    change IsProbabilityMeasure ((γ m).prod (β.prod ζ))
    infer_instance
  obtain ⟨c, hc, hY⟩ := lasso_response_energy_907d0a36 delta hDelta n p hnPos hpPos
    hn hp hRatio prior hPrior.1 hPrior.2.1 sigma hSigma
  let Y (m : ℕ) : Set (LassoSample (n m) (p m)) :=
    {sample | lassoL2Norm (lassoResponse sample) ^ 2 ≤ c * (p m : ℝ)}
  change Tendsto (fun m => (μ m).real (Y m)) atTop (𝓝 1) at hY
  let L : ℝ := c / (2 * lamMin)
  have hL : 0 < L := by dsimp [L]; positivity
  have hnorm_sq {q : ℕ} (v : LassoVec q) : lassoL2Norm v ^ 2 = ∑ i, (v i) ^ 2 := by
    unfold lassoL2Norm
    exact Real.sq_sqrt (by positivity)
  have hnorm_nonneg {q : ℕ} (v : LassoVec q) : 0 ≤ lassoL2Norm v := Real.sqrt_nonneg _
  have hfit (m : ℕ) (sample : LassoSample (n m) (p m)) (hy : sample ∈ Y m)
      (lam : ℝ) (hlam : lam ∈ Set.Icc lamMin lamMax) :
      let b := (fitPath m).fit sample.1 (lassoResponse sample) lam
      (∑ j, |b j|) ≤ L * (p m : ℝ) ∧
        lassoL2Norm (sample.1.mulVec b) ^ 2 ≤ 4 * c * (p m : ℝ) := by
    let b := (fitPath m).fit sample.1 (lassoResponse sample) lam
    let y := lassoResponse sample
    let z := sample.1.mulVec b
    have hl : lamMin ≤ lam := hlam.1
    have hl0 : 0 ≤ lam := hLamMin.le.trans hl
    have ho := (fitPath m).minimizes sample.1 y lam hl0 0
    simp only [lassoObjective, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      sub_zero, abs_zero, add_zero] at ho
    change (1 / 2 : ℝ) * (∑ i, (y i - z i) ^ 2) + lam * (∑ j, |b j|) ≤
      (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) at ho
    change lassoL2Norm y ^ 2 ≤ c * (p m : ℝ) at hy
    rw [hnorm_sq] at hy
    have hres : 0 ≤ ∑ i, (y i - z i) ^ 2 := by positivity
    have hb1 : 0 ≤ ∑ j, |b j| := by positivity
    have hp1 := mul_le_mul_of_nonneg_right hl hb1
    have hp2 := mul_nonneg hl0 hb1
    change (∑ j, |b j|) ≤ L * (p m : ℝ) ∧ lassoL2Norm z ^ 2 ≤ _
    constructor
    · have hbound : (∑ j, |b j|) * (2 * lamMin) ≤ c * (p m : ℝ) := by linarith
      have hh := (le_div_iff₀ (show 0 < 2 * lamMin by positivity)).2 hbound
      convert hh using 1 <;> unfold L <;> ring
    · have hbound : (∑ i, (y i - z i) ^ 2) ≤ ∑ i, (y i) ^ 2 := by linarith
      rw [hnorm_sq]
      calc
        ∑ i, (z i) ^ 2 ≤ ∑ i, (2 * (y i) ^ 2 + 2 * (y i - z i) ^ 2) :=
          Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (2 * y i - z i)])
        _ = 2 * (∑ i, (y i) ^ 2) + 2 * (∑ i, (y i - z i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 4 * c * (p m : ℝ) := by linarith
  have hproj (m : ℕ) (S : Set (LassoDesign (n m) (p m))) :
      (μ m).real (Prod.fst ⁻¹' S) = (γ m).real S := by
    let β := (Measure.pi (fun _ : Fin (p m) => prior)).prod
      (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (sigma ^ 2)))
    letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin (p m) => prior)) :=
      Measure.pi.instIsProbabilityMeasure _
    letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (sigma ^ 2))) :=
      Measure.pi.instIsProbabilityMeasure _
    letI : IsProbabilityMeasure β := by dsimp [β]; infer_instance
    have heq : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set (LassoVec (p m) × LassoVec (n m))) := by
      ext x
      simp
    rw [heq]
    change ((γ m).prod β).real (S ×ˢ Set.univ) = _
    rw [measureReal_prod_prod, probReal_univ, mul_one]
  have htoSmall (A B : ∀ m, Set (LassoSample (n m) (p m)))
      (hA : Tendsto (fun m => (μ m).real (A m)) atTop (𝓝 1))
      (hB : Tendsto (fun m => (μ m).real (B m)) atTop (𝓝 0)) :
      Tendsto (fun m => (μ m).real (A m \ B m)) atTop (𝓝 1) := by
    have ht : Tendsto (fun m => (μ m).real (A m) - (μ m).real (B m)) atTop (𝓝 1) := by
      simpa only [sub_zero] using hA.sub hB
    apply ht.squeeze tendsto_const_nhds
    · intro m
      have hs : A m ⊆ (A m \ B m) ∪ B m := by
        intro x hx
        by_cases hb : x ∈ B m
        · exact Or.inr hb
        · exact Or.inl ⟨hx, hb⟩
      have hi := (measureReal_mono (μ := μ m) hs).trans (measureReal_union_le _ _)
      linarith
    · intro m
      rw [← probReal_univ (μ := μ m)]
      exact measureReal_mono (Set.subset_univ _)
  have htoGood (A B : ∀ m, Set (LassoSample (n m) (p m)))
      (hA : Tendsto (fun m => (μ m).real (A m)) atTop (𝓝 1))
      (hB : Tendsto (fun m => (μ m).real (B m)) atTop (𝓝 1))
      (hmB : ∀ m, MeasurableSet (B m)) :
      Tendsto (fun m => (μ m).real (A m ∩ B m)) atTop (𝓝 1) := by
    have heq (m : ℕ) : (μ m).real (B m)ᶜ = 1 - (μ m).real (B m) := by
      have h := measureReal_add_measureReal_compl (μ := μ m) (hmB m)
      rw [probReal_univ] at h
      linarith
    have ht : Tendsto (fun m => (μ m).real (B m)ᶜ) atTop (𝓝 0) := by
      simp only [heq]
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hB
    simpa using htoSmall A (fun m => (B m)ᶜ) hA ht
  have hfinish (C : ℝ) (hC : 0 < C) (A : ∀ m, Set (LassoSample (n m) (p m)))
      (hA : Tendsto (fun m => (μ m).real (A m)) atTop (𝓝 1))
      (hbound : ∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ A m →
        ∀ lam ∈ Set.Icc lamMin lamMax,
          lassoL2Norm ((fitPath m).fit sample.1 (lassoResponse sample) lam) ≤
            C * Real.sqrt (p m : ℝ)) :
      ∃ C : ℝ, 0 < C ∧ Tendsto (fun m => (μ m).real
        {sample | ∀ lam ∈ Set.Icc lamMin lamMax,
          lassoL2Norm ((fitPath m).fit sample.1 (lassoResponse sample) lam) ≤
            C * Real.sqrt (p m : ℝ)}) atTop (𝓝 1) := by
    refine ⟨C, hC, hA.squeeze tendsto_const_nhds ?_ ?_⟩
    · intro m
      exact measureReal_mono (fun x hx => hbound m x hx)
    · intro m
      rw [← probReal_univ (μ := μ m)]
      exact measureReal_mono (Set.subset_univ _)
  let ell : ℝ := ((Real.sqrt delta)⁻¹ - 1) ^ 2
  let low (m : ℕ) (X : LassoDesign (n m) (p m)) :=
    sInf {t : ℝ | t ∈ spectrum ℝ (X.conjTranspose * X) ∧ 0 < t}
  let up (m : ℕ) (X : LassoDesign (n m) (p m)) :=
    Real.sqrt (sSup (spectrum ℝ (X.conjTranspose * X)))
  have hedges := ext_gaussian_wishart_spectral_edge_limits_see_36_4e38c0b2
    delta hDelta n p hnPos hpPos hn hp hRatio
  have hlow (m : ℕ) (X : LassoDesign (n m) (p m)) (t : ℝ) (ht : 0 < t)
      (hv : ∃ v : LassoVec (p m), v ≠ 0 ∧ (X.transpose * X).mulVec v = t • v) :
      low m X ≤ t := by
    obtain ⟨v, hv0, hv⟩ := hv
    let G := X.conjTranspose * X
    have hfin : (spectrum ℝ G).Finite := by
      rw [(Matrix.isHermitian_conjTranspose_mul_self X).spectrum_real_eq_range_eigenvalues]
      exact Set.finite_range _
    have hmem : t ∈ spectrum ℝ G := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
      have hz : ((algebraMap ℝ (Matrix (Fin (p m)) (Fin (p m)) ℝ)) t - G).mulVec v = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]
        dsimp [G]
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hv, sub_self]
      rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hz⟩]
      simp
    exact csInf_le ((hfin.subset (fun _ hx => hx.1)).bddBelow) ⟨hmem, ht⟩
  by_cases hcrit : delta = 1
  · let s (m : ℕ) := Nat.ceil ((p m : ℝ) / 100)
    have hs : Tendsto (fun m => (s m : ℝ) / (p m : ℝ)) atTop (𝓝 (1 / 100)) := by
      have hp' : Tendsto (fun m => (p m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
      have hi := tendsto_inv_atTop_zero.comp hp'
      have ht : Tendsto (fun m => 1 / 100 + (p m : ℝ)⁻¹) atTop (𝓝 (1 / 100)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 100 : ℝ))).add hi
      apply tendsto_const_nhds.squeeze ht
      · intro m
        have hp0 : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
        apply (le_div_iff₀ hp0).2
        calc
          (1 / 100 : ℝ) * (p m : ℝ) = (p m : ℝ) / 100 := by ring
          _ ≤ (s m : ℝ) := Nat.le_ceil _
      · intro m
        have hp0 : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
        apply (div_le_iff₀ hp0).2
        have hb := Nat.ceil_lt_add_one (show 0 ≤ (p m : ℝ) / 100 by positivity)
        have hh : (1 / 100 + (p m : ℝ)⁻¹) * (p m : ℝ) = (p m : ℝ) / 100 + 1 := by
          field_simp
        exact hh ▸ hb.le
    have hcol := PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported.paper_b3f5a20377f741d5ba0cc3fe548adf11
      n p s hnPos hpPos hn hp (hcrit ▸ hRatio) hs sigma hSigma
    let W (m : ℕ) : Set (LassoDesign (n m) (p m)) :=
      {X | ∀ (S : Finset (Fin (p m))), S.card = s m →
        PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported.lassoColumnLowerBound X S (1 / 2)}
    have hW : Tendsto (fun m => (μ m).real (Prod.fst ⁻¹' W m)) atTop (𝓝 1) := by
      simp only [hproj]
      exact hcol
    let B (m : ℕ) : Set (LassoDesign (n m) (p m)) := {X | 1 ≤ |up m X - 2|}
    have hB : Tendsto (fun m => (μ m).real (Prod.fst ⁻¹' B m)) atTop (𝓝 0) := by
      simp only [hproj]
      have ht := hedges.2.2 1 zero_lt_one
      change Tendsto (fun m => (γ m).real {X | 1 ≤ |up m X - (1 + (Real.sqrt delta)⁻¹)|})
        atTop (𝓝 0) at ht
      simpa [B, hcrit, ← two_mul] using ht
    let M : ℝ := 100000000
    have hM : 17000000 < M := by norm_num [M]
    let κ := (1 / 2 : ℝ) * Real.sqrt (1 - 10 ^ 6 / M) - 3 * Real.sqrt (10 ^ 6 / M)
    have hκ : 0 < κ := by
      have hd : (10 : ℝ) ^ 6 / M = 1 / 100 := by norm_num [M]
      have hsmall : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 100 by norm_num)
        nlinarith [Real.sqrt_nonneg (1 / 100 : ℝ)]
      have hbig : (3 / 5 : ℝ) < Real.sqrt (1 - 1 / 100) := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - 1 / 100 by norm_num)
        nlinarith [Real.sqrt_nonneg (1 - 1 / 100 : ℝ)]
      dsimp [κ]
      rw [hd, hsmall]
      linarith
    have hcolLower (m : ℕ) (X : LassoDesign (n m) (p m)) (hX : X ∈ W m)
        (S : Finset (Fin (p m))) (hS : S.card = s m) (v : LassoVec (p m))
        (hv : ∀ j ∉ S, v j = 0) : (1 / 2 : ℝ) * lassoL2Norm v ≤ lassoL2Norm (X.mulVec v) := by
      have hw := hX S hS
      unfold PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported.lassoColumnLowerBound at hw
      have hsum (f : Fin (p m) → ℝ) (hf : ∀ j ∉ S, f j = 0) :
          (∑ j : {j // j ∈ S}, f j) = ∑ j, f j := by
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
        exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)
      have hw' := hw (fun j => v j)
      have he (i : Fin (n m)) : (∑ j : {j // j ∈ S}, X i j * v j) = ∑ j, X i j * v j :=
        hsum (fun j => X i j * v j) (fun j hj => by simp [hv j hj])
      simp only [hsum (fun j => (v j) ^ 2) (fun j hj => by simp [hv j hj]), he] at hw'
      simpa only [lassoL2Norm, Matrix.mulVec, dotProduct] using hw'
    have hWclosed (m : ℕ) : IsClosed (W m) := by
      have he : W m = ⋂ (S : Finset (Fin (p m))) (_ : S.card = s m)
          (v : {j // j ∈ S} → ℝ),
        {X : LassoDesign (n m) (p m) |
          (1 / 2 : ℝ) * Real.sqrt (∑ j, (v j) ^ 2) ≤
            Real.sqrt (∑ i, (∑ j : {j // j ∈ S}, X i j * v j) ^ 2)} := by
        ext X
        simp only [W, Set.mem_setOf_eq, Set.mem_iInter,
          PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported.lassoColumnLowerBound]
      rw [he]
      refine isClosed_iInter (fun S => isClosed_iInter (fun hS => isClosed_iInter (fun v => ?_)))
      apply isClosed_le continuous_const
      fun_prop
    let A (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      (Y m ∩ Prod.fst ⁻¹' W m) \ (Prod.fst ⁻¹' B m)
    have hA : Tendsto (fun m => (μ m).real (A m)) atTop (𝓝 1) := by
      apply htoSmall _ _ _ hB
      exact htoGood _ _ hY hW (fun m => (hWclosed m).measurableSet.preimage measurable_fst)
    have hupper (m : ℕ) (X : LassoDesign (n m) (p m)) (hu : up m X ≤ 3)
        (v : LassoVec (p m)) : lassoL2Norm (X.mulVec v) ≤ 3 * lassoL2Norm v := open scoped Matrix.Norms.L2Operator in by
        letI : Nonempty (Fin (p m)) := ⟨⟨0, hpPos m⟩⟩
        let G := X.conjTranspose * X
        let hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
        let R := sSup (spectrum ℝ G)
        have hbdd : BddAbove (spectrum ℝ G) := by
          rw [hG.isHermitian.spectrum_real_eq_range_eigenvalues]
          exact (Set.finite_range _).bddAbove
        have he (i : Fin (p m)) : hG.isHermitian.eigenvalues i ≤ R :=
          le_csSup hbdd (hG.isHermitian.eigenvalues_mem_spectrum_real i)
        have hR : 0 ≤ R := (hG.eigenvalues_nonneg ⟨0, hpPos m⟩).trans (he ⟨0, hpPos m⟩)
        let U := hG.isHermitian.eigenvectorUnitary
        let Q : Matrix (Fin (p m)) (Fin (p m)) ℝ := U
        let E := Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues : Fin (p m) → ℝ)
        have hdiag : ‖E‖ ≤ R := by
          rw [Matrix.l2_opNorm_diagonal]
          apply (pi_norm_le_iff_of_nonneg hR).2
          intro i
          change ‖hG.isHermitian.eigenvalues i‖ ≤ R
          rw [Real.norm_eq_abs, abs_of_nonneg (hG.eigenvalues_nonneg i)]
          exact he i
        have hunit : Q.conjTranspose * Q = 1 := Unitary.star_mul_self_of_mem U.property
        have hOne : ‖(1 : Matrix (Fin (p m)) (Fin (p m)) ℝ)‖ ≤ 1 := by
          rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).2 (by simp)
        have hQ : ‖Q‖ ≤ 1 := by
          have h := Matrix.l2_opNorm_conjTranspose_mul_self Q
          rw [hunit] at h
          nlinarith [norm_nonneg Q]
        have hstar : ‖star Q‖ ≤ 1 := by
          rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
          exact hQ
        have hGnorm : ‖G‖ ≤ R := calc
          ‖G‖ = ‖Q * E * star Q‖ := by
            congr 1
            exact hG.isHermitian.spectral_theorem
          _ ≤ ‖Q * E‖ * ‖star Q‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Q‖ * ‖E‖) * ‖star Q‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ ‖E‖ * 1 := by
            apply mul_le_mul _ hstar (norm_nonneg _) (norm_nonneg _)
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (norm_nonneg E)
          _ ≤ R := by simpa only [mul_one] using hdiag
        let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X
        have hX : ‖T‖ ≤ 3 := by
          have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self X
          rw [Matrix.l2_opNorm_def X] at hnorm
          change ‖G‖ = ‖T‖ * ‖T‖ at hnorm
          change Real.sqrt R ≤ 3 at hu
          have hh := pow_le_pow_left₀ (Real.sqrt_nonneg R) hu 2
          rw [Real.sq_sqrt hR] at hh
          apply (sq_le_sq₀ (norm_nonneg T) (show (0 : ℝ) ≤ 3 by norm_num)).1
          rw [pow_two, ← hnorm]
          exact hGnorm.trans hh
        have hEuclidean {q : ℕ} (w : LassoVec q) :
            ‖(EuclideanSpace.equiv (Fin q) ℝ).symm w‖ = lassoL2Norm w := by
          rw [EuclideanSpace.norm_eq, lassoL2Norm]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          change ‖w j‖ ^ 2 = (w j) ^ 2
          simp [Real.norm_eq_abs]
        have hmv := Matrix.l2_opNorm_mulVec X ((EuclideanSpace.equiv (Fin (p m)) ℝ).symm v)
        rw [Matrix.l2_opNorm_def X] at hmv
        change ‖(EuclideanSpace.equiv (Fin (n m)) ℝ).symm (X.mulVec v)‖ ≤
          ‖T‖ * ‖(EuclideanSpace.equiv (Fin (p m)) ℝ).symm v‖ at hmv
        rw [hEuclidean, hEuclidean] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_right hX (hnorm_nonneg v))
    let F := Real.sqrt (4 * c)
    have hF : 0 < F := Real.sqrt_pos.2 (by positivity)
    let C := max (Real.sqrt M * L) (F / κ)
    have hC : 0 < C := (div_pos hF hκ).trans_le (le_max_right _ _)
    refine hfinish C hC A hA ?_
    intro m sample hsA lam hlam
    have hsY : sample ∈ Y m := hsA.1.1
    have hsW : sample.1 ∈ W m := hsA.1.2
    have hsB : ¬ 1 ≤ |up m sample.1 - 2| := hsA.2
    have hu : up m sample.1 ≤ 3 := by linarith [(abs_lt.mp (lt_of_not_ge hsB)).2]
    have hp0 : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    let b := (fitPath m).fit sample.1 (lassoResponse sample) lam
    obtain ⟨hb1, hb2⟩ := hfit m sample hsY lam hlam
    change (∑ j, |b j|) ≤ L * (p m : ℝ) at hb1
    change lassoL2Norm (sample.1.mulVec b) ^ 2 ≤ _ at hb2
    change lassoL2Norm b ≤ C * Real.sqrt (p m : ℝ)
    by_cases hb : b = 0
    · rw [hb]
      simpa [lassoL2Norm] using mul_nonneg hC.le (Real.sqrt_nonneg (p m : ℝ))
    by_cases hlarge : M ≤ (p m : ℝ) * lassoL2Norm b ^ 2 / (∑ j, |b j|) ^ 2
    · have hco : κ * lassoL2Norm b ≤ lassoL2Norm (sample.1.mulVec b) :=
        lasso_critical_high_ratio_coercivity_68fee4fc (n m) (p m) (hnPos m) (hpPos m)
          sample.1 M hM 3 (by norm_num) (hupper m sample.1 hu) (hcolLower m sample.1 hsW)
          b hb hlarge
      have hsq : (F * Real.sqrt (p m : ℝ)) ^ 2 = 4 * c * (p m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hp0.le]
        dsimp [F]
        rw [Real.sq_sqrt (by positivity)]
      have hnon := mul_nonneg hF.le (Real.sqrt_nonneg (p m : ℝ))
      have hle : lassoL2Norm (sample.1.mulVec b) ≤ F * Real.sqrt (p m : ℝ) := by
        nlinarith [hnorm_nonneg (sample.1.mulVec b)]
      calc
        lassoL2Norm b ≤ (F * Real.sqrt (p m : ℝ)) / κ :=
          (le_div_iff₀ hκ).2 (by linarith [hco.trans hle])
        _ = (F / κ) * Real.sqrt (p m : ℝ) := by ring
        _ ≤ C * Real.sqrt (p m : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    · have hMpos : 0 < M := by linarith
      have hB1 : 0 < ∑ j, |b j| := by
        by_contra! hh
        apply hb
        ext j
        have hj : |b j| ≤ ∑ i, |b i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (b i)) (Finset.mem_univ j)
        have hz := abs_nonneg (b j)
        exact abs_eq_zero.mp (by linarith)
      have h := (div_lt_iff₀ (sq_pos_of_pos hB1)).1 (lt_of_not_ge hlarge)
      have hh := pow_le_pow_left₀ hB1.le hb1 2
      have h' : (p m : ℝ) * lassoL2Norm b ^ 2 ≤ (p m : ℝ) * (M * L ^ 2 * (p m : ℝ)) := calc
        _ ≤ M * (∑ j, |b j|) ^ 2 := h.le
        _ ≤ M * (L * (p m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hh hMpos.le
        _ = _ := by ring
      have hsq : (Real.sqrt M * L * Real.sqrt (p m : ℝ)) ^ 2 = M * L ^ 2 * (p m : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hp0.le]
      have hnon : 0 ≤ Real.sqrt M * L * Real.sqrt (p m : ℝ) := by positivity
      have hle : lassoL2Norm b ≤ Real.sqrt M * L * Real.sqrt (p m : ℝ) := by
        have hh' := le_of_mul_le_mul_left h' hp0
        nlinarith [hnorm_nonneg b]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hell : 0 < ell := by
      dsimp [ell]
      apply sq_pos_of_ne_zero
      intro he
      have hs : (Real.sqrt delta)⁻¹ = 1 := sub_eq_zero.mp he
      have hs' := congrArg Inv.inv hs
      simp only [inv_inv, inv_one] at hs'
      have hsq := Real.sq_sqrt hDelta.le
      rw [hs'] at hsq
      exact hcrit (by linarith)
    let a := ell / 2
    have ha : 0 < a := by dsimp [a]; positivity
    let B (m : ℕ) : Set (LassoDesign (n m) (p m)) := {X | a ≤ |low m X - ell|}
    have hB : Tendsto (fun m => (μ m).real (Prod.fst ⁻¹' B m)) atTop (𝓝 0) := by
      simp only [hproj]
      exact hedges.1 a ha
    obtain ⟨c1, K, hc1, hKm, hK, hKbound⟩ := lasso_gaussian_kernel_control_909c55fa
      delta hDelta hcrit n p hnPos hpPos hn hp hRatio
    let A (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      (Y m ∩ Prod.fst ⁻¹' K m) \ (Prod.fst ⁻¹' B m)
    have hA : Tendsto (fun m => (μ m).real (A m)) atTop (𝓝 1) := by
      apply htoSmall _ _ _ hB
      apply htoGood _ _ hY
      · simpa only [hproj] using hK
      · exact fun m => (hKm m).preimage measurable_fst
    let D := 2 * c1 * L ^ 2 + ((1 + 2 * c1) / a) * (4 * c)
    have hD : 0 < D := by dsimp [D]; positivity
    refine hfinish (Real.sqrt D) (Real.sqrt_pos.2 hD) A hA ?_
    intro m sample hs lam hlam
    have hs' : sample ∈ Y m ∧ sample.1 ∈ K m := hs.1
    have hnB : ¬ a ≤ |low m sample.1 - ell| := hs.2
    have hlo : a ≤ low m sample.1 := by
      have hh := (abs_lt.mp (lt_of_not_ge hnB)).1
      dsimp [a] at hh ⊢
      linarith
    let b := (fitPath m).fit sample.1 (lassoResponse sample) lam
    obtain ⟨hb1, hb2⟩ := hfit m sample hs'.1 lam hlam
    change (∑ j, |b j|) ≤ L * (p m : ℝ) at hb1
    change lassoL2Norm (sample.1.mulVec b) ^ 2 ≤ _ at hb2
    have hco := lasso_offcritical_coercivity_5f95d537 (n m) (p m) (hnPos m) (hpPos m)
      sample.1 c1 a hc1 ha (hKbound m sample.1 hs'.2)
      (fun t ht hv => hlo.trans (hlow m sample.1 t ht hv)) b
    have hp0 : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hb1sq : (∑ j, |b j|) ^ 2 ≤ (L * (p m : ℝ)) ^ 2 := by
      have hb10 : 0 ≤ ∑ j, |b j| := by positivity
      exact pow_le_pow_left₀ hb10 hb1 2
    have hsq : lassoL2Norm b ^ 2 ≤ D * (p m : ℝ) := calc
      _ ≤ _ := hco
      _ ≤ (2 * c1 / (p m : ℝ)) * (L * (p m : ℝ)) ^ 2 +
          ((1 + 2 * c1) / a) * (4 * c * (p m : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1sq (by positivity))
          (mul_le_mul_of_nonneg_left hb2 (by positivity))
      _ = _ := by dsimp [D]; field_simp
    change lassoL2Norm b ≤ Real.sqrt D * Real.sqrt (p m : ℝ)
    have hsq' : (Real.sqrt D * Real.sqrt (p m : ℝ)) ^ 2 = D * (p m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hp0.le]
    have hnon : 0 ≤ Real.sqrt D * Real.sqrt (p m : ℝ) := by positivity
    nlinarith [hnorm_nonneg b]
  /- @proof-region region.root.4eb90e864f3d end -/

end

end Statlib.Imported

