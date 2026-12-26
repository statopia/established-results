import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_1113984213_3809cc3c_0876321a
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb



open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem normalized_spectral_background_58f87722 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : SkewSpikeNoiseIndex → Ω → ℝ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (eps p) μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hVariance : ∀ p : SkewSpikeNoiseIndex, variance (eps p) μ = 1)
    (hFourth : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => (eps p ω) ^ (4 : ℕ)) μ)
    (H : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ (n : ℕ) (ω : Ω), (H n ω).IsHermitian)
    (D : ℤ)
    (hRank : ∀ ω : Ω, ∀ᶠ n : ℕ in atTop,
      let Wn : Matrix (Fin n) (Fin n) ℂ :=
        skewSpikeTimesI ((Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise eps n ω)
      (Module.finrank ℂ (LinearMap.range (H n ω - Wn).mulVecLin) : ℤ) ≤ D),
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
      (Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise eps n ω
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := skewSpikeTimesI (E n ω)
    let hSkew (n : ℕ) (ω : Ω) (a b : Fin n) : E n ω b a = -E n ω a b := by
      change (Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω b a =
        -((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω a b)
      dsimp only [skewSpikeNoise]
      by_cases hab : a.val < b.val
      · simp [hab, Nat.not_lt_of_ge (Nat.le_of_lt hab)]
      · by_cases hba : b.val < a.val <;> simp [hab, hba]
    let edge (fromBottom : Bool) (n : ℕ) (ω : Ω) : ℝ :=
      skewSpikeEigenvalue (E n ω) (hSkew n ω) fromBottom 0
    let muSC : Measure ℝ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let mSC (z : ℂ) : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂muSC
    let m (n : ℕ) (ω : Ω) (z : ℂ) : ℂ := by
      classical
      exact if z ∈ spectrum ℂ (W n ω) then 0
        else (n : ℂ)⁻¹ * Matrix.trace ((W n ω - z • 1)⁻¹)
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => edge false n ω) atTop (𝓝 (2 : ℝ)) ∧
      Tendsto (fun n : ℕ => edge true n ω) atTop (𝓝 (-2 : ℝ)) ∧
      Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n,
          f ((hH n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)))
          atTop (𝓝 (∫ t : ℝ, f t ∂muSC))) ∧
      (∀ z : ℂ, z ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2 →
        Tendsto (fun n : ℕ => m n ω z) atTop (𝓝 (mSC z))) := by
  /- @proof-region region.target-node.session.94ae706c7d2897b0 begin -/
  classical
  intro Ω _ μ _ eps hMeasurable hIndependent hIdentical hIntegrable hMean hVariance hFourth H hH D hRank
  intro E W hSkew edge muSC mSC m
  let T (n : ℕ) (ω : Ω) := skewSpikeTimesI (skewSpikeNoise eps n ω)
  have hRawSkew (n : ℕ) (ω : Ω) (a b : Fin n) :
      skewSpikeNoise eps n ω b a = -skewSpikeNoise eps n ω a b := by
    unfold skewSpikeNoise
    by_cases hab : a.val < b.val
    · simp [hab, Nat.not_lt_of_ge (Nat.le_of_lt hab)]
    · by_cases hba : b.val < a.val <;> simp [hab, hba]
  have hT (n : ℕ) (ω : Ω) : (T n ω).IsHermitian :=
    skewSpikeTimesI_isHermitian _ (hRawSkew n ω)
  have hW (n : ℕ) (ω : Ω) : (W n ω).IsHermitian :=
    skewSpikeTimesI_isHermitian _ (hSkew n ω)
  have hScale (n : ℕ) (ω : Ω) :
      W n ω = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • T n ω := by
    ext a b
    change Complex.I * (((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω a b : ℝ) : ℂ) =
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (Complex.I * (skewSpikeNoise eps n ω a b : ℂ))
    push_cast
    ring
  have hSq (p : SkewSpikeNoiseIndex) : (∫ ω, (eps p ω) ^ 2 ∂μ) = 1 := by
    simpa [ProbabilityTheory.variance_eq_integral (hMeasurable p).aemeasurable, hMean p] using hVariance p
  have hSqInt (p : SkewSpikeNoiseIndex) : Integrable (fun ω => (eps p ω) ^ 2) μ := by
    by_contra h
    have hh := hSq p
    rw [integral_undef h] at hh
    exact zero_ne_one hh
  have hLaws (c : ℂ) (hc : ‖c‖ = 1) :
      let η : SkewSpikeNoiseIndex → Ω → ℂ := fun p ω => c * (eps p ω : ℂ)
      (∀ p, Measurable (η p)) ∧ iIndepFun η μ ∧
      (∀ p q, IdentDistrib (η p) (η q) μ μ) ∧
      (∀ p, Integrable (η p) μ) ∧ (∀ p, (∫ ω, η p ω ∂μ) = 0) ∧
      (∀ p, Integrable (fun ω => ‖η p ω‖ ^ (2 : ℕ)) μ) ∧
      (∀ p, (∫ ω, ‖η p ω‖ ^ (2 : ℕ) ∂μ) = 1) ∧
      (∀ p, Integrable (fun ω => ‖η p ω‖ ^ (4 : ℕ)) μ) := by
    have hg : Measurable (fun x : ℝ => c * (x : ℂ)) := by fun_prop
    have hnorm (p : SkewSpikeNoiseIndex) (ω : Ω) :
        ‖c * (eps p ω : ℂ)‖ = |eps p ω| := by
      rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun p => hg.comp (hMeasurable p), hIndependent.comp _ (fun _ => hg),
      fun p q => (hIdentical p q).comp hg, fun p => (hIntegrable p).ofReal.const_mul c,
      ?_, ?_, ?_, ?_⟩
    · intro p
      change (∫ ω, c * (eps p ω : ℂ) ∂μ) = 0
      have hi : (∫ ω, (eps p ω : ℂ) ∂μ) = Complex.ofReal (∫ ω, eps p ω ∂μ) :=
        integral_ofReal (𝕜 := ℂ) (f := eps p) (μ := μ)
      rw [integral_const_mul, hi, hMean p]
      simp
    · intro p
      simpa only [hnorm, sq_abs] using hSqInt p
    · intro p
      simpa only [hnorm, sq_abs] using hSq p
    · intro p
      have hpow (ω : Ω) : |eps p ω| ^ (4 : ℕ) = eps p ω ^ (4 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      simpa only [hnorm, hpow] using hFourth p
  let η : SkewSpikeNoiseIndex → Ω → ℂ := fun p ω => Complex.I * (eps p ω : ℂ)
  obtain ⟨hme, hind, hid, hint, hzero, h2int, h2, h4⟩ := hLaws Complex.I Complex.norm_I
  have hdiag (n : ℕ) (ω : Ω) (a : Fin n) : T n ω a a = 0 := by
    simp [T, skewSpikeTimesI, skewSpikeNoise]
  have hupper (n : ℕ) (ω : Ω) (a b : Fin n) (hab : a.val < b.val) :
      T n ω a b = η ⟨(a.val, b.val), hab⟩ ω := by
    simp [T, skewSpikeTimesI, skewSpikeNoise, hab, η]
  have hentry (n : ℕ) (ω : Ω) (a b : Fin n) :
      T n ω a b = if hab : a.val < b.val then η ⟨(a.val, b.val), hab⟩ ω
        else if hba : b.val < a.val then star (η ⟨(b.val, a.val), hba⟩ ω) else 0 := by
    by_cases hab : a.val < b.val
    · simpa only [dif_pos hab] using hupper n ω a b hab
    · by_cases hba : b.val < a.val
      · rw [dif_neg hab, dif_pos hba, ← hupper n ω b a hba]
        exact (congrFun (congrFun (hT n ω) a) b).symm
      · simp [T, skewSpikeTimesI, skewSpikeNoise, hab, hba]
  have hscaled (n : ℕ) (ω : Ω) :
      (((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • T (n + 1) ω).IsHermitian :=
    hScale (n + 1) ω ▸ hW (n + 1) ω
  have hTop₀ := ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2 μ 1 one_pos η
    hme hind hid hint hzero h2int (fun p => by simpa only [one_pow] using h2 p) h4 T hentry hscaled
  have hTop : ∀ᵐ ω ∂μ, Tendsto (fun n => edge false n ω) atTop (𝓝 2) := by
    filter_upwards [hTop₀] with ω hω
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    convert hω using 1
    · funext n
      unfold edge skewSpikeEigenvalue
      rw [dif_pos (Nat.succ_pos n)]
      exact Matrix.IsHermitian.eigenvalues₀.congr_simp (hScale (n + 1) ω) (hW (n + 1) ω) _ _ rfl
    · norm_num
  have hSC₀ := ext_semicircle_law_bai_and_silverstein_2010_theorem_6515c10a μ η
    hme hind hid hint hzero h2int h2 T hT hdiag hupper
  have hCharScale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℂ) :
      (c • A).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (c * (hA.eigenvalues i : ℂ))) := by
    let U := hA.eigenvectorUnitary
    let d : Fin n → ℂ := fun i => (hA.eigenvalues i : ℂ)
    let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
    have hAeq : A = φ (Matrix.diagonal d) := hA.spectral_theorem
    have hEq : c • A = φ (Matrix.diagonal (c • d)) := by
      rw [Matrix.diagonal_smul, map_smul, ← hAeq]
    rw [hEq]
    change (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (c • d))).charpoly = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * U = 1 := by simp
    rw [hU, one_mul, Matrix.charpoly_diagonal]
    rfl
  have hRootsScale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℂ) :
      (c • A).charpoly.roots = Multiset.map (fun i : Fin n => c * (hA.eigenvalues i : ℂ)) Finset.univ.val := by
    rw [hCharScale hA c, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      (fun i _ => Polynomial.X_sub_C_ne_zero (c * (hA.eigenvalues i : ℂ))))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hSumRoots {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
      {M : Type} [AddCommMonoid M] (g : ℂ → M) :
      (A.charpoly.roots.map g).sum = ∑ j : Fin n,
        g ((hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) : ℝ) : ℂ) := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, Finset.sum_map_val]
    exact Finset.sum_equiv (finCongr (Fintype.card_fin n)) (by simp) (by intros; rfl)
  have hSym (n : ℕ) (ω : Ω) (i : Fin (Fintype.card (Fin n))) :
      ∃ j : Fin (Fintype.card (Fin n)), (hW n ω).eigenvalues₀ j = -(hW n ω).eigenvalues₀ i := by
    have ht : (W n ω).transpose = (-1 : ℂ) • W n ω := by
      ext a b
      change Complex.I * (E n ω b a : ℂ) = (-1 : ℂ) * (Complex.I * (E n ω a b : ℂ))
      rw [hSkew n ω a b, Complex.ofReal_neg]
      ring
    have hc : (((-1 : ℂ) • W n ω).charpoly).roots = (W n ω).charpoly.roots := by
      rw [← ht, Matrix.charpoly_transpose]
    have hm : ((hW n ω).eigenvalues₀ i : ℂ) ∈ (W n ω).charpoly.roots := by
      rw [(hW n ω).roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [← hc, hRootsScale (hW n ω)] at hm
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hm
    have hm' : ((hW n ω).eigenvalues k : ℂ) ∈ (W n ω).charpoly.roots := by
      rw [(hW n ω).roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
    rw [(hW n ω).roots_charpoly_eq_eigenvalues₀] at hm'
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm'
    refine ⟨j, Complex.ofReal_injective ?_⟩
    change ((hW n ω).eigenvalues₀ j : ℂ) = _ at hj
    rw [hj, Complex.ofReal_neg, ← hk, neg_one_mul, neg_neg]
  have hExtrema (n : ℕ) (ω : Ω) (i : Fin (Fintype.card (Fin (n + 1)))) :
      edge true (n + 1) ω ≤ (hW (n + 1) ω).eigenvalues₀ i ∧
      (hW (n + 1) ω).eigenvalues₀ i ≤ edge false (n + 1) ω := by
    let j := Fin.cast (Fintype.card_fin (n + 1)) i
    unfold edge skewSpikeEigenvalue
    rw [dif_pos (Nat.succ_pos n)]
    change (hW (n + 1) ω).eigenvalues₀ (Fin.cast _ ((0 : Fin (n + 1)).rev)) ≤ _ ∧
      _ ≤ (hW (n + 1) ω).eigenvalues₀ (Fin.cast _ (0 : Fin (n + 1)))
    have hj : Fin.cast (Fintype.card_fin (n + 1)).symm j = i := rfl
    rw [← hj, Fin.rev_zero]
    exact ⟨(hW (n + 1) ω).eigenvalues₀_antitone ((Fin.cast_le_cast _).2 (Fin.le_last j)),
      (hW (n + 1) ω).eigenvalues₀_antitone ((Fin.cast_le_cast _).2 (Fin.zero_le j))⟩
  have hOpp (n : ℕ) (ω : Ω) : edge true (n + 1) ω = -edge false (n + 1) ω := by
    have he (b : Bool) : edge b (n + 1) ω = (hW (n + 1) ω).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm (if b then (0 : Fin (n + 1)).rev else 0)) := by
      unfold edge skewSpikeEigenvalue
      rw [dif_pos (Nat.succ_pos n)]
      rfl
    obtain ⟨i, hi⟩ := hSym (n + 1) ω (Fin.cast (Fintype.card_fin (n + 1)).symm (0 : Fin (n + 1)))
    obtain ⟨j, hj⟩ := hSym (n + 1) ω (Fin.cast (Fintype.card_fin (n + 1)).symm (0 : Fin (n + 1)).rev)
    have hi' := (hExtrema n ω i).1
    have hj' := (hExtrema n ω j).2
    rw [hi, show (hW (n + 1) ω).eigenvalues₀ (Fin.cast _ (0 : Fin (n + 1))) = edge false (n + 1) ω from (he false).symm] at hi'
    rw [hj, show (hW (n + 1) ω).eigenvalues₀ (Fin.cast _ (0 : Fin (n + 1)).rev) = edge true (n + 1) ω from (he true).symm] at hj'
    linarith
  have hTailEq : (atTop : Filter ℕ) ⊓ Filter.principal {n : ℕ | 1 ≤ n} = atTop := by
    apply inf_eq_left.mpr
    exact Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop 1)
  filter_upwards [hTop, hSC₀] with ω hTopω hSCω
  have hNoise : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j : Fin n,
        f ((hW n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)))
        atTop (𝓝 (∫ t : ℝ, f t ∂muSC)) := by
    intro f
    apply (hSCω f).congr'
    filter_upwards with n
    congr 1
    let c : ℂ := ((Real.sqrt (n : ℝ) : ℂ)⁻¹)
    let g : ℂ → ℝ := fun z => f z.re
    change _ = ∑ j : Fin n, g ((hW n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) : ℂ)
    rw [← hSumRoots (hW n ω) g, hScale, hRootsScale (hT n ω),
      Multiset.map_map, Finset.sum_map_val]
    have hsum := hSumRoots (hT n ω) (fun z => g (c * z))
    rw [(hT n ω).roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_map_val] at hsum
    simpa [c, g, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_inv_mul] using hsum.symm
  have hPert := empirical_semicircle_rank_transfer_3809cc3c (fun n => W n ω) (fun n => H n ω)
    (fun n => hW n ω) (fun n => hH n ω) D (hRank ω) (by simpa only [hTailEq] using hNoise)
  rw [hTailEq] at hPert
  have hBotω : Tendsto (fun n => edge true n ω) atTop (𝓝 (-2 : ℝ)) := by
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    exact ((Filter.tendsto_add_atTop_iff_nat 1).mpr hTopω).neg.congr (fun n => (hOpp n ω).symm)
  have hNorm (n : ℕ) : ‖W (n + 1) ω‖ = edge false (n + 1) ω := by
    let A := W (n + 1) ω
    let hA : A.IsHermitian := hW (n + 1) ω
    let d : Fin (n + 1) → ℂ := fun i => (hA.eigenvalues i : ℂ)
    let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) hA.eigenvectorUnitary
    have hAeq : A = φ (Matrix.diagonal d) := hA.spectral_theorem
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := hA.eigenvectorUnitary
    have hu : star U * U = 1 := by simp [U]
    have hu' : U * star U = 1 := by simp [U]
    have hunit : ‖U‖ ≤ 1 := by
      have hs := Matrix.l2_opNorm_conjTranspose_mul_self U
      change ‖star U * U‖ = ‖U‖ * ‖U‖ at hs
      rw [hu] at hs
      have hone : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ ≤ 1 := by
        have hh : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = Matrix.diagonal (fun _ => 1) := by simp
        rw [hh, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
      nlinarith [norm_nonneg U]
    have hstar : ‖star U‖ ≤ 1 := by
      change ‖U.conjTranspose‖ ≤ 1
      simpa only [Matrix.l2_opNorm_conjTranspose] using hunit
    have hconj (B V Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (hv : ‖V‖ ≤ 1) (hz : ‖Z‖ ≤ 1) : ‖V * B * Z‖ ≤ ‖B‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by
        calc
          ‖V * B‖ * ‖Z‖ ≤ ‖V * B‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          _ = ‖V * B‖ := mul_one _
          _ ≤ ‖V‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖B‖ := by simpa using mul_le_mul_of_nonneg_right hv (norm_nonneg B))
    have heq : A = U * Matrix.diagonal d * star U := hAeq.trans (Unitary.conjStarAlgAut_apply _ _)
    have heq' : Matrix.diagonal d = star U * A * U := by
      rw [heq, ← mul_assoc (star U) (U * Matrix.diagonal d), ← mul_assoc (star U) U,
        hu, one_mul, mul_assoc, hu, mul_one]
    have hn : ‖A‖ = ‖d‖ := by
      rw [← Matrix.l2_opNorm_diagonal d]
      exact le_antisymm (heq.symm ▸ hconj _ _ _ hunit hstar) (heq'.symm ▸ hconj _ _ _ hstar hunit)
    have hto (i : Fin (n + 1)) : ∃ j, hA.eigenvalues i = hA.eigenvalues₀ j := by
      have hm : (hA.eigenvalues i : ℂ) ∈ A.charpoly.roots := by
        rw [hA.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
      rw [hA.roots_charpoly_eq_eigenvalues₀] at hm
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
      exact ⟨j, (Complex.ofReal_injective hj).symm⟩
    have hfrom (j : Fin (Fintype.card (Fin (n + 1)))) : ∃ i, hA.eigenvalues i = hA.eigenvalues₀ j := by
      have hm : (hA.eigenvalues₀ j : ℂ) ∈ A.charpoly.roots := by
        rw [hA.roots_charpoly_eq_eigenvalues₀]
        exact Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
      rw [hA.roots_charpoly_eq_eigenvalues] at hm
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
      exact ⟨i, Complex.ofReal_injective hi⟩
    let r := edge false (n + 1) ω
    let topIdx := Fin.cast (Fintype.card_fin (n + 1)).symm (0 : Fin (n + 1))
    have htopval : hA.eigenvalues₀ topIdx = r := by
      dsimp only [r, edge, skewSpikeEigenvalue]
      rw [dif_pos (Nat.succ_pos n)]
      rfl
    have hnonneg : 0 ≤ r := by
      have hh := (hExtrema n ω topIdx).1
      rw [hOpp n ω] at hh
      change -r ≤ hA.eigenvalues₀ topIdx at hh
      rw [htopval] at hh
      linarith
    change ‖A‖ = r
    rw [hn]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg hnonneg).2
      intro i
      obtain ⟨j, hj⟩ := hto i
      have ⟨hl, hu⟩ := hExtrema n ω j
      rw [hOpp n ω] at hl
      change -r ≤ hA.eigenvalues₀ j at hl
      change hA.eigenvalues₀ j ≤ r at hu
      change ‖(hA.eigenvalues i : ℂ)‖ ≤ r
      rw [Complex.norm_real, Real.norm_eq_abs, hj]
      exact abs_le.mpr ⟨hl, hu⟩
    · obtain ⟨i, hi⟩ := hfrom topIdx
      have hh := norm_le_pi_norm d i
      change ‖(hA.eigenvalues i : ℂ)‖ ≤ ‖d‖ at hh
      simpa only [Complex.norm_real, Real.norm_eq_abs, hi, htopval, abs_of_nonneg hnonneg] using hh
  have hNormω : Tendsto (fun n => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) := by
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    exact ((Filter.tendsto_add_atTop_iff_nat 1).mpr hTopω).congr (fun n => (hNorm n).symm)
  refine ⟨hTopω, hBotω, hNormω, hPert, ?_⟩
  intro z hz
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (-2 - δ) (2 + δ), (t : ℂ) ≠ z := by
    by_cases him : z.im = 0
    · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      have hr : ¬ (-2 ≤ z.re ∧ z.re ≤ 2) := fun h => hz ⟨z.re, h, hz'.symm⟩
      push_neg at hr
      have hout : z.re < -2 ∨ 2 < z.re := by
        by_cases h : -2 ≤ z.re
        · exact Or.inr (hr h)
        · exact Or.inl (lt_of_not_ge h)
      rcases hout with hl | hu
      · refine ⟨(-2 - z.re) / 2, by linarith, ?_⟩
        intro t ht he
        have he' : t = z.re := by simpa using congrArg Complex.re he
        have h := ht.1
        linarith
      · refine ⟨(z.re - 2) / 2, by linarith, ?_⟩
        intro t ht he
        have he' : t = z.re := by simpa using congrArg Complex.re he
        have h := ht.2
        linarith
    · refine ⟨1, one_pos, ?_⟩
      intro t _ he
      exact him (by simpa using (congrArg Complex.im he).symm)
  obtain ⟨δ, hδ, hsep⟩ := hsep
  let a : ℝ := -2 - δ
  let b : ℝ := 2 + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp (t : ℝ) : clamp t ∈ Set.Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hfix (t : ℝ) (ht : t ∈ Set.Icc a b) : clamp t = t := by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let k : ℝ → ℂ := fun t => ((t : ℂ) - z)⁻¹
  let g : ℝ → ℂ := k ∘ clamp
  have hk : ContinuousOn k (Set.Icc a b) := by
    apply (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀
    exact fun t ht => sub_ne_zero.mpr (hsep t ht)
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))).sub
      continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hsep _ (hclamp t)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hgC (t : ℝ) : ‖g t‖ ≤ C := hC _ (hclamp t)
  have hcut (t : ℝ) (ht : t ∈ Set.Icc a b) : g t = k t := by
    change k (clamp t) = k t
    rw [hfix t ht]
  have hconf : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (Fintype.card (Fin n)),
      (hW n ω).eigenvalues₀ j ∈ Set.Icc a b := by
    have hb : (2 : ℝ) < b := by dsimp [b]; linarith
    have ha : a < (-2 : ℝ) := by dsimp [a]; linarith
    filter_upwards [hTopω.eventually_lt_const hb, hBotω.eventually_const_lt ha,
      Filter.eventually_ge_atTop (1 : ℕ)] with n ht hl hn j
    cases n with
    | zero => omega
    | succ n =>
      have he := hExtrema n ω j
      exact ⟨hl.le.trans he.1, he.2.trans ht.le⟩
  let fR := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (g t).re)
    (Complex.reCLM.continuous.comp hg) C (fun t => (Complex.abs_re_le_norm _).trans (hgC t))
  let fI := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (g t).im)
    (Complex.imCLM.continuous.comp hg) C (fun t => (Complex.abs_im_le_norm _).trans (hgC t))
  letI : IsProbabilityMeasure muSC := Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hgint : Integrable g muSC :=
    BoundedContinuousFunction.integrable muSC (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hgC)
  have hIntR : (∫ t, fR t ∂muSC) = (∫ t, g t ∂muSC).re :=
    Complex.reCLM.integral_comp_comm hgint
  have hIntI : (∫ t, fI t ∂muSC) = (∫ t, g t ∂muSC).im :=
    Complex.imCLM.integral_comp_comm hgint
  have hConvG : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ∑ j : Fin n,
      g ((hW n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j))) atTop
      (𝓝 (∫ t, g t ∂muSC)) := by
    have hR := hNoise fR
    have hI := hNoise fI
    rw [hIntR] at hR
    rw [hIntI] at hI
    have hLim := ((Complex.continuous_ofReal.tendsto _).comp hR).add
      (((Complex.continuous_ofReal.tendsto _).comp hI).mul_const Complex.I)
    rw [Complex.re_add_im] at hLim
    apply hLim.congr
    intro n
    simp only [Function.comp_apply]
    change Complex.ofReal ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (g ((hW n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j))).re) +
      Complex.ofReal ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (g ((hW n ω).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j))).im) * Complex.I = _
    push_cast
    rw [mul_assoc, ← mul_add]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Complex.re_add_im _)
  have hSCsupp : ∀ᵐ t ∂muSC, t ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [ae_iff]
    change muSC (Set.Icc (-2 : ℝ) 2)ᶜ = 0
    change Statlib.RandomMatrix.Vocabulary.semicircleMeasure _ = _
    unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    rw [withDensity_apply _ isClosed_Icc.measurableSet.compl]
    calc
      _ = ∫⁻ _ : ℝ in (Set.Icc (-2 : ℝ) 2)ᶜ, (0 : ENNReal) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) isClosed_Icc.measurableSet.compl] with t ht
        have ht' : ¬ (-2 ≤ t ∧ t ≤ 2) := ht
        have hs : 4 - t ^ 2 ≤ 0 := by
          by_cases h : t < -2
          · nlinarith [sq_nonneg (t + 2)]
          · have ht2 : 2 < t := lt_of_not_ge (fun hb => ht' ⟨le_of_not_gt h, hb⟩)
            nlinarith [sq_nonneg (t - 2)]
        simp [Statlib.RandomMatrix.Vocabulary.semicircleDensity, ht, ht', Real.sqrt_eq_zero_of_nonpos hs]
      _ = 0 := by simp
  have hIntegral : (∫ t, g t ∂muSC) = mSC z := by
    apply integral_congr_ae
    filter_upwards [hSCsupp] with t ht
    apply hcut
    exact ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
  rw [← hIntegral]
  apply hConvG.congr'
  filter_upwards [hconf] with n hn
  let A := W n ω
  let hA : A.IsHermitian := hW n ω
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hA.eigenvectorUnitary
  let d : Fin n → ℂ := fun i => (hA.eigenvalues i : ℂ)
  let ds : Fin n → ℂ := fun i => d i - z
  let di : Fin n → ℂ := fun i => (ds i)⁻¹
  have hd (i : Fin n) : ds i ≠ 0 := by
    have hm : d i ∈ A.charpoly.roots := by
      rw [hA.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hA.roots_charpoly_eq_eigenvalues₀] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    change ((hA.eigenvalues₀ j : ℝ) : ℂ) = d i at hj
    change d i - z ≠ 0
    rw [← hj]
    exact sub_ne_zero.mpr (hsep _ (hn j))
  have hAeq : A = φ (Matrix.diagonal d) := hA.spectral_theorem
  have hD : A - z • 1 = φ (Matrix.diagonal ds) := by
    have he : Matrix.diagonal (fun _ : Fin n => z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      calc
        Matrix.diagonal (fun _ : Fin n => z) = Matrix.diagonal (z • (fun _ : Fin n => (1 : ℂ))) := by
          congr 1
          funext i
          change z = z * 1
          rw [mul_one]
        _ = _ := by rw [Matrix.diagonal_smul, Matrix.diagonal_one]
    change _ = φ (Matrix.diagonal (fun i => d i - (fun _ => z) i))
    rw [← Matrix.diagonal_sub, map_sub, he, map_smul, map_one, ← hAeq]
  have hProd : Matrix.diagonal ds * Matrix.diagonal di = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hh : (fun i => ds i * di i) = fun _ => 1 := by
      funext i
      exact mul_inv_cancel₀ (hd i)
    rw [hh, Matrix.diagonal_one]
  have hRight : (A - z • 1) * φ (Matrix.diagonal di) = 1 := by
    rw [hD, ← map_mul, hProd, map_one]
  have hzspec : z ∉ spectrum ℂ A := by
    rw [spectrum.mem_iff, not_not]
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
    exact (isUnit_of_mul_eq_one _ hRight).neg
  have hTrace : ((A - z • 1)⁻¹).trace = ∑ i : Fin n, di i := by
    rw [Matrix.inv_eq_right_inv hRight]
    change (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal di)).trace = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    have hU : star U * U = 1 := by simp [U]
    change (star U * U * Matrix.diagonal di).trace = _
    rw [hU, one_mul, Matrix.trace_diagonal]
  change _ = if z ∈ spectrum ℂ A then 0 else (n : ℂ)⁻¹ * ((A - z • 1)⁻¹).trace
  rw [if_neg hzspec, hTrace]
  congr 1
  have hsum := hSumRoots hA (fun w : ℂ => (w - z)⁻¹)
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_map_val] at hsum
  change (∑ i : Fin n, di i) = ∑ j : Fin n,
    k (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)) at hsum
  exact (Finset.sum_congr rfl (fun j _ => hcut _ (hn _))).trans hsum.symm
  /- @proof-region region.target-node.session.94ae706c7d2897b0 end -/

end Statlib.Imported

