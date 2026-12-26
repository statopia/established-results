import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_d0399619313e45819125
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_f73a504db8e9454db3de
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

theorem Theorem_3_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Mediation31.Array Ω)
    (SigmaB : (k : ℕ) → Matrix (Fin (T.d k + 1)) (Fin (T.d k + 1)) ℝ)
    (s1 s2 c1 c2 sigmaLo sigmaHi tau bA tM g a b kappa : ℝ)
    
    (hd : ∀ k : ℕ, T.d k + 1 < foldSize k)
    (hs1 : 0 < s1) (hs2 : 0 < s2 ∧ s2 < 1 / 2)
    (hpRatio : Tendsto (fun k : ℕ => (T.p k : ℝ) / (sampleSize k : ℝ)) atTop (𝓝 s1))
    (hdRatio : Tendsto (fun k : ℕ => (T.d k : ℝ) / (sampleSize k : ℝ)) atTop (𝓝 s2))
    (hc1 : 0 < c1 ∧
      Tendsto (fun k : ℕ => (T.p k : ℝ) / (T.residSize k : ℝ)) atTop (𝓝 c1))
    (hc2 : 0 < c2 ∧ c2 < 1 ∧ c2 = 2 * s2 ∧
      Tendsto (fun k : ℕ => ((T.d k : ℝ) + 1) / (foldSize k : ℝ)) atTop (𝓝 c2))
    (hmeas : ∀ k : ℕ, Measurable (T.B k) ∧ Measurable (T.E k) ∧ Measurable (T.D k) ∧
      Measurable (T.M k) ∧ Measurable (T.Y k))
    
    (hmodel : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      T.M k ω = T.B k ω * (T.rho k)ᵀ + T.E k ω ∧
      T.Y k ω = (T.M k ω *ᵥ T.thetaM k) + (T.B k ω *ᵥ T.thetaB k) + T.D k ω)
    
    (hBiid : ∀ k : ℕ,
      iIndepFun (fun (i : Fin (sampleSize k)) (ω : Ω) => T.B k ω i) μ ∧
      ∀ i : Fin (sampleSize k), IdentDistrib (fun ω : Ω => T.B k ω i) (fun ω : Ω => T.B k ω (firstIndex k)) μ μ)
    (hBmean : ∀ (k : ℕ) (j : Fin (T.d k + 1)),
      Integrable (fun ω : Ω => T.B k ω (firstIndex k) j) μ ∧ (∫ ω, T.B k ω (firstIndex k) j ∂μ) = 0)
    (hBcov : ∀ (k : ℕ) (i j : Fin (T.d k + 1)),
      Integrable (fun ω : Ω => T.B k ω (firstIndex k) i * T.B k ω (firstIndex k) j) μ ∧
      SigmaB k i j = ∫ ω, T.B k ω (firstIndex k) i * T.B k ω (firstIndex k) j ∂μ)
    (hSigma : ∀ k : ℕ, (SigmaB k).PosDef)
    (hSigmaLo : 0 < sigmaLo)
    (hSpectrum : ∀ (k : ℕ) (v : Fin (T.d k + 1) → ℝ),
      sigmaLo * dotProduct v v ≤ dotProduct v (SigmaB k *ᵥ v) ∧
      dotProduct v (SigmaB k *ᵥ v) ≤ sigmaHi * dotProduct v v)
    (hGram : TendstoInMeasure μ
      (fun (k : ℕ) (ω : Ω) =>
        let Ba := T.Ba k ω
        (((foldSize k : ℝ)⁻¹ • (Baᵀ * Ba))⁻¹) 0 0 - ((SigmaB k)⁻¹) 0 0 / (1 - c2))
      atTop (fun _ : Ω => (0 : ℝ)))
    (htau : 0 < tau)
    (htauLim : Tendsto (fun k : ℕ => ((SigmaB k)⁻¹) 0 0) atTop (𝓝 tau))
    (hRank : Tendsto (fun k : ℕ => μ.real {ω : Ω | (T.Ba k ω).rank = T.d k + 1}) atTop (𝓝 1))
    
    (hE : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (sampleSize k) × Fin (T.p k)) (ω : Ω) => T.E k ω ij.1 ij.2) μ ∧
      ∀ (i : Fin (sampleSize k)) (j : Fin (T.p k)),
        Measure.map (fun ω : Ω => T.E k ω i j) μ = gaussianReal 0 1)
    (hD : ∀ k : ℕ,
      iIndepFun (fun (i : Fin (sampleSize k)) (ω : Ω) => T.D k ω i) μ ∧
      ∀ i : Fin (sampleSize k), Measure.map (fun ω : Ω => T.D k ω i) μ = gaussianReal 0 1)
    (hInd : ∀ k : ℕ,
      IndepFun (T.E k) (T.D k) μ ∧ IndepFun (T.B k) (fun ω : Ω => (T.E k ω, T.D k ω)) μ)
    
    (hbA : 0 < bA) (htM : 0 < tM)
    (hBetaLim : Tendsto (fun k : ℕ => dotProduct (T.betaA k) (T.betaA k)) atTop (𝓝 bA))
    (hThetaLim : Tendsto (fun k : ℕ => dotProduct (T.thetaM k) (T.thetaM k)) atTop (𝓝 tM))
    (hGammaLim : Tendsto T.gamma atTop (𝓝 g))
    
    (ha : 0 < a) (hab : a < b) (hkappa : kappa ∈ Set.Icc a b) :
    let sigmaSq := Mediation31.variance kappa c1 c2 (Mediation31.f5 tau c2) bA tM g
    Mediation31.ConvergesInLaw μ
      (fun (k : ℕ) (ω : Ω) => Real.sqrt (sampleSize k : ℝ) * (T.hatGamma kappa k ω - T.gamma k))
      ⟨gaussianReal 0 (2 * sigmaSq).toNNReal, inferInstance⟩
:= by
  /- @proof-region region.root.49635500990f begin -/
  classical
  have hκ : 0 < kappa := lt_of_lt_of_le ha hkappa.1
  have hnPos (k : ℕ) : 0 < foldSize k := by simp [foldSize]
  have hrPos (k : ℕ) : 0 < T.residSize k := by
    have hh := hd k
    unfold Mediation31.Array.residSize
    omega
  have hnInf : Tendsto foldSize atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    dsimp [foldSize]
    omega
  have hnInfR : Tendsto (fun k => (foldSize k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hnInf
  have hrNorm : Tendsto (fun k => (T.residSize k : ℝ) / (foldSize k : ℝ))
      atTop (𝓝 (1 - c2)) := by
    refine (hc2.2.2.2.const_sub 1).congr' ?_
    filter_upwards [] with k
    have hn : (foldSize k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hnPos k))
    rw [Mediation31.Array.residSize, Nat.cast_sub (Nat.le_of_lt (hd k))]
    push_cast
    field_simp
  have hpNorm : Tendsto (fun k => (T.p k : ℝ) / (foldSize k : ℝ))
      atTop (𝓝 (c1 * (1 - c2))) := by
    refine (hc1.2.mul hrNorm).congr' ?_
    filter_upwards [] with k
    have hr : (T.residSize k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hrPos k))
    change (T.p k : ℝ) / (T.residSize k : ℝ) * ((T.residSize k : ℝ) / (foldSize k : ℝ)) = _
    have hn : (foldSize k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hnPos k))
    field_simp
  have hscalePos : 0 < 1 - c2 := sub_pos.mpr hc2.2.1
  have hdimInf (m : ℕ → ℕ) (L : ℝ) (hL : 0 < L)
      (hm : Tendsto (fun k => (m k : ℝ) / (foldSize k : ℝ)) atTop (𝓝 L)) :
      Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine tendsto_atTop_mono' atTop ?_ (hnInfR.const_mul_atTop (show 0 < L / 2 by linarith))
    filter_upwards [hm.eventually_const_lt (show L / 2 < L by linarith)] with k hk
    have hn : 0 < (foldSize k : ℝ) := by exact_mod_cast hnPos k
    exact ((lt_div_iff₀ hn).mp hk).le
  have hrInf : Tendsto T.residSize atTop atTop := hdimInf _ _ hscalePos hrNorm
  have hpInf : Tendsto T.p atTop atTop := hdimInf _ _ (mul_pos hc1.1 hscalePos) hpNorm
  have hpEventually : ∀ᶠ k in atTop, 0 < T.p k := tendsto_atTop.mp hpInf 1
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hpEventually
  have hinvRatio : Tendsto (fun k => (foldSize k : ℝ) / (T.residSize k : ℝ))
      atTop (𝓝 (1 - c2)⁻¹) := by
    refine (hrNorm.inv₀ hscalePos.ne').congr' ?_
    filter_upwards [] with k
    simp
  obtain ⟨Cβ, hCβ⟩ := hBetaLim.bddAbove_range
  obtain ⟨Cθ, hCθ⟩ := hThetaLim.bddAbove_range
  have hβBound (k : ℕ) : dotProduct (T.betaA k) (T.betaA k) ≤ Cβ := hCβ ⟨k, rfl⟩
  have hθBound (k : ℕ) : dotProduct (T.thetaM k) (T.thetaM k) ≤ Cθ := hCθ ⟨k, rfl⟩
  have hShift : Tendsto (fun k : ℕ => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  have hposShift (k : ℕ) : 0 < T.p (k + k₀) := hk₀ _ (by omega)
  have hCenter := finite_center_stability_e7dc8d24 kappa c1
    (fun k => T.p (k + k₀)) (fun k => T.residSize (k + k₀)) hκ hc1.1
    hposShift (fun k => hrPos (k + k₀)) (hpInf.comp hShift) (hc1.2.comp hShift)
  have hBias : Tendsto (T.biasFactor kappa) atTop (𝓝 ((1 - kappa * f1 kappa c1)⁻¹)) :=
    (tendsto_add_atTop_iff_nat k₀).mp hCenter.2.2.2
  have hrescale : Tendsto (fun k => (sampleSize k : ℝ) / (T.p k : ℝ)) atTop
      (𝓝 (2 / (c1 * (1 - c2)))) := by
    refine ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div
      hpNorm (mul_pos hc1.1 hscalePos).ne').congr' ?_
    filter_upwards [hpEventually] with k hk
    have hn : (foldSize k : ℝ) ≠ 0 := by exact_mod_cast (hnPos k).ne'
    have hp : (T.p k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    change 2 / ((T.p k : ℝ) / (foldSize k : ℝ)) = _
    rw [sampleSize, Nat.cast_add]
    field_simp
    ring
  have hFirst {α : Type} [MeasurableSpace α] {k : ℕ}
      {X : Ω → Fin (sampleSize k) → α} (hX : Measurable X) :
      Measurable (fun ω => firstFold (X ω)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_iff.mp hX _
  have hSecond {α : Type} [MeasurableSpace α] {k : ℕ}
      {X : Ω → Fin (sampleSize k) → α} (hX : Measurable X) :
      Measurable (fun ω => secondFold (X ω)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_iff.mp hX _
  let Ea (k : ℕ) (ω : Ω) : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ :=
    firstFold (T.E k ω)
  let Eb (k : ℕ) (ω : Ω) : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ :=
    secondFold (T.E k ω)
  let Da (k : ℕ) (ω : Ω) : Fin (foldSize k) → ℝ := firstFold (T.D k ω)
  have hBa : ∀ k, Measurable (T.Ba k) := fun k => hFirst (hmeas k).1
  have hBb : ∀ k, Measurable (T.Bb k) := fun k => hSecond (hmeas k).1
  have hEa : ∀ k, Measurable (Ea k) := fun k => hFirst (hmeas k).2.1
  have hEb : ∀ k, Measurable (Eb k) := fun k => hSecond (hmeas k).2.1
  have hDa : ∀ k, Measurable (Da k) := fun k => hFirst (hmeas k).2.2.1
  have hMa : ∀ k, Measurable (fun ω => firstFold (T.M k ω)) :=
    fun k => hFirst (hmeas k).2.2.2.1
  have hMb : ∀ k, Measurable (fun ω => secondFold (T.M k ω)) :=
    fun k => hSecond (hmeas k).2.2.2.1
  have hYa : ∀ k, Measurable (fun ω => firstFold (T.Y k ω)) :=
    fun k => hFirst (hmeas k).2.2.2.2
  have hFullRange {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
      A.rank = m ↔ LinearMap.range A.mulVecLin = ⊤ := by
    constructor
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card]
      simpa using h
    · intro h
      change Module.finrank ℝ A.mulVecLin.range = m
      rw [h]
      simp
  let P (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :
      Matrix (Fin (foldSize k)) (Fin (foldSize k)) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
  have hGramRank {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
      Z.rank = m ↔ (Zᵀ * Z).mulVecLin.range = ⊤ := by
    rw [← Matrix.rank_transpose_mul_self Z, hFullRange]
  have hFullDet {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
      A.rank = m ↔ IsUnit A.det := by
    rw [hFullRange, LinearMap.range_eq_top]
    constructor
    · intro h
      choose pre hpre using fun j : Fin m => h (fun i => (1 : Matrix (Fin m) (Fin m) ℝ) i j)
      let C : Matrix (Fin m) (Fin m) ℝ := fun i j => pre j i
      have hAC : A * C = 1 := by
        ext i j
        exact congrFun (hpre j) i
      have hu : A.det * C.det = 1 := by simpa using congrArg Matrix.det hAC
      exact isUnit_iff_ne_zero.mpr (by intro hz; simp [hz] at hu)
    · intro h x
      refine ⟨A⁻¹ *ᵥ x, ?_⟩
      change A *ᵥ (A⁻¹ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A h]
      simp
  have hRectDet {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
      Z.rank = m ↔ IsUnit (Zᵀ * Z).det := by
    rw [← Matrix.rank_transpose_mul_self Z, hFullDet]
  have hPSymm (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :
      (P k Z)ᵀ = P k Z := by
    simp [P, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hPZero (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ)
      (h : Z.rank = T.d k + 1) : P k Z * Z = 0 := by
    have hu := (hRectDet Z).mp h
    simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]
  have hPIdem (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ)
      (h : Z.rank = T.d k + 1) : P k Z * P k Z = P k Z := by
    calc
      P k Z * P k Z = P k Z * (1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ) := rfl
      _ = P k Z := by
        simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPZero k Z h,
          Matrix.zero_mul, sub_zero]
  have hPRank (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ)
      (h : Z.rank = T.d k + 1) : (P k Z).rank = T.residSize k := by
    have hZP : Zᵀ * P k Z = 0 := by
      simpa [Matrix.transpose_mul, hPSymm] using
        congrArg Matrix.transpose (hPZero k Z h)
    have hRange : (P k Z).mulVecLin.range = Zᵀ.mulVecLin.ker := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩
        change Zᵀ *ᵥ (P k Z *ᵥ u) = 0
        rw [Matrix.mulVec_mulVec, hZP]
        simp
      · intro hv
        change Zᵀ *ᵥ v = 0 at hv
        refine ⟨v, ?_⟩
        change P k Z *ᵥ v = v
        simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          hv, Matrix.mulVec_zero, sub_zero]
    change Module.finrank ℝ (P k Z).mulVecLin.range = T.residSize k
    rw [hRange]
    have hDim := LinearMap.finrank_range_add_finrank_ker Zᵀ.mulVecLin
    change Zᵀ.rank + Module.finrank ℝ Zᵀ.mulVecLin.ker = _ at hDim
    rw [Matrix.rank_transpose, h, Module.finrank_fintype_fun_eq_card] at hDim
    simp only [Fintype.card_fin] at hDim
    unfold Mediation31.Array.residSize
    omega
  have hmMul {U : Type} [MeasurableSpace U] {l m n : ℕ}
      {A : U → Matrix (Fin l) (Fin m) ℝ} {C : U → Matrix (Fin m) (Fin n) ℝ}
      (hA : Measurable A) (hC : Measurable C) : Measurable (fun x => A x * C x) := by
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun t _ =>
      (measurable_pi_iff.mp (measurable_pi_iff.mp hA i) t).mul
        (measurable_pi_iff.mp (measurable_pi_iff.mp hC t) j)
  have hmTr {U : Type} [MeasurableSpace U] {m n : ℕ}
      {A : U → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
      Measurable (fun x => (A x)ᵀ) := by
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    exact measurable_pi_iff.mp (measurable_pi_iff.mp hA j) i
  have hmDet {U : Type} [MeasurableSpace U] {m : ℕ}
      {A : U → Matrix (Fin m) (Fin m) ℝ} (hA : Measurable A) :
      Measurable (fun x => (A x).det) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun e _ => (Finset.measurable_prod _ fun i _ =>
      measurable_pi_iff.mp (measurable_pi_iff.mp hA (e i)) i).const_mul _
  have hmInv {U : Type} [MeasurableSpace U] {m : ℕ}
      {A : U → Matrix (Fin m) (Fin m) ℝ} (hA : Measurable A) :
      Measurable (fun x => (A x)⁻¹) := by
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    apply (hmDet hA).inv.mul
    apply hmDet
    refine measurable_pi_iff.mpr (fun u => measurable_pi_iff.mpr (fun v => ?_))
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact measurable_pi_iff.mp (measurable_pi_iff.mp hA u) v
  have hmRank {U : Type} [MeasurableSpace U] {n m : ℕ}
      {A : U → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) :
      MeasurableSet {x | (A x).rank = m} := by
    simp only [hRectDet, isUnit_iff_ne_zero]
    exact ((isClosed_singleton : IsClosed ({0} : Set ℝ)).measurableSet.compl).preimage
      (hmDet (hmMul (hmTr hA) hA))
  have hmP (k : ℕ) : Measurable (P k) := by
    have hid : Measurable (fun Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ => Z) :=
      measurable_id
    have hZ := hmMul (hmMul hid (hmInv (hmMul (hmTr hid) hid))) (hmTr hid)
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    simp only [P, Matrix.sub_apply]
    exact measurable_const.sub (measurable_pi_iff.mp (measurable_pi_iff.mp hZ i) j)
  have hRankSet (k : ℕ) : MeasurableSet
      {Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ | Z.rank = T.d k + 1} :=
    hmRank measurable_id
  have hGoodMeas (k : ℕ) : MeasurableSet {ω | T.fullRank k ω} :=
    ((hRankSet k).preimage (hBa k)).inter ((hRankSet k).preimage (hBb k))
  have hBaLaw (k : ℕ) : Measure.map (T.Ba k) μ = Measure.map (T.Bb k) μ := by
    let a : Fin (foldSize k) → Fin (sampleSize k) := Fin.castAdd (foldSize k)
    let b' : Fin (foldSize k) → Fin (sampleSize k) := Fin.natAdd (foldSize k)
    have haI := (hBiid k).1.precomp (g := a) (Fin.castAdd_injective _ _)
    have hbI := (hBiid k).1.precomp (g := b') (Fin.natAdd_injective _ _)
    have haM (i : Fin (foldSize k)) : AEMeasurable (fun ω => T.Ba k ω i) μ :=
      (measurable_pi_iff.mp (hBa k) i).aemeasurable
    have hbM (i : Fin (foldSize k)) : AEMeasurable (fun ω => T.Bb k ω i) μ :=
      (measurable_pi_iff.mp (hBb k) i).aemeasurable
    change Measure.map (fun ω i => T.Ba k ω i) μ = Measure.map (fun ω i => T.Bb k ω i) μ
    rw [(iIndepFun_iff_map_fun_eq_pi_map haM).mp haI,
      (iIndepFun_iff_map_fun_eq_pi_map hbM).mp hbI]
    congr 1
    funext i
    exact ((hBiid k).2 (a i)).map_eq.trans (((hBiid k).2 (b' i)).map_eq.symm)
  have hRankB : Tendsto (fun k => μ.real {ω | (T.Bb k ω).rank = T.d k + 1})
      atTop (𝓝 1) := by
    refine hRank.congr' ?_
    filter_upwards [] with k
    have hm := congrArg (fun ν : Measure (Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) =>
      ν {Z | Z.rank = T.d k + 1}) (hBaLaw k)
    dsimp only at hm
    rw [Measure.map_apply (hBa k) (hRankSet k), Measure.map_apply (hBb k) (hRankSet k)] at hm
    exact congrArg ENNReal.toReal hm
  have hEaCoords (k : ℕ) :
      iIndepFun (fun (ij : Fin (foldSize k) × Fin (T.p k)) ω => Ea k ω ij.1 ij.2) μ := by
    let a : Fin (foldSize k) × Fin (T.p k) → Fin (sampleSize k) × Fin (T.p k) :=
      fun ij => (Fin.castAdd (foldSize k) ij.1, ij.2)
    apply (hE k).1.precomp (g := a)
    intro i j hij
    have hfst : Fin.castAdd (foldSize k) i.1 = Fin.castAdd (foldSize k) j.1 :=
      congrArg Prod.fst hij
    have hsnd : i.2 = j.2 := congrArg (fun x : Fin (sampleSize k) × Fin (T.p k) => x.2) hij
    exact Prod.ext (Fin.castAdd_injective (foldSize k) (foldSize k) hfst) hsnd
  have hEaGauss (k : ℕ) (i : Fin (foldSize k)) (j : Fin (T.p k)) :
      Measure.map (fun ω => Ea k ω i j) μ = gaussianReal 0 1 :=
    (hE k).2 (Fin.castAdd (foldSize k) i) j
  have hEaInd (k : ℕ) : IndepFun (Ea k) (T.Ba k) μ := by
    have hF : Measurable (fun Z : Matrix (Fin (sampleSize k)) (Fin (T.d k + 1)) ℝ => firstFold Z) := by
      exact measurable_pi_iff.mpr (fun i => measurable_pi_iff.mp measurable_id (Fin.castAdd _ i))
    have hG : Measurable (fun Z : Matrix (Fin (sampleSize k)) (Fin (T.p k)) ℝ ×
        (Fin (sampleSize k) → ℝ) => firstFold Z.1) := by
      exact measurable_pi_iff.mpr (fun i => measurable_pi_iff.mp measurable_fst (Fin.castAdd _ i))
    exact ((hInd k).2.comp hF hG).symm
  have hWish (k : ℕ) := projected_wishart_localization_79a90396 μ
    (foldSize k) (T.p k) (T.residSize k) (hrPos k) (by unfold Mediation31.Array.residSize; omega)
    (T.Ba k) {Z | Z.rank = T.d k + 1} (P k) (hBa k) (hRankSet k) (hmP k)
    (fun Z hz => ⟨hPSymm k Z, hPIdem k Z hz, hPRank k Z hz⟩)
    (Ea k) (hEa k) (hEaInd k) (hEaCoords k) (hEaGauss k)
  have hrLe (k : ℕ) : T.residSize k ≤ foldSize k := by
    unfold Mediation31.Array.residSize
    omega
  let E₀ (k : ℕ) (ω : Ω) : Matrix (Fin (T.residSize k)) (Fin (T.p k)) ℝ :=
    fun i j => Ea k ω (Fin.castLE (hrLe k) i) j
  have hmE₀ (k : ℕ) : Measurable (E₀ k) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mp (hEa k) (Fin.castLE (hrLe k) i)
  have hE₀Coords (k : ℕ) : iIndepFun
      (fun (ij : Fin (T.residSize k) × Fin (T.p k)) ω => E₀ k ω ij.1 ij.2) μ := by
    let a : Fin (T.residSize k) × Fin (T.p k) → Fin (foldSize k) × Fin (T.p k) :=
      fun ij => (Fin.castLE (hrLe k) ij.1, ij.2)
    apply (hEaCoords k).precomp (g := a)
    intro i j he
    have h₁ : Fin.castLE (hrLe k) i.1 = Fin.castLE (hrLe k) j.1 := congrArg Prod.fst he
    have h₂ : i.2 = j.2 := congrArg (fun x : Fin (foldSize k) × Fin (T.p k) => x.2) he
    exact Prod.ext (Fin.castLE_injective (hrLe k) h₁) h₂
  have hE₀Gauss (k : ℕ) (i : Fin (T.residSize k)) (j : Fin (T.p k)) :
      Measure.map (fun ω => E₀ k ω i j) μ = gaussianReal 0 1 :=
    hEaGauss k (Fin.castLE (hrLe k) i) j
  have hE₀Pi (k : ℕ) : Measure.map
      (fun ω (ij : Fin (T.residSize k) × Fin (T.p k)) => E₀ k ω ij.1 ij.2) μ =
      Measure.pi (fun _ => gaussianReal 0 1) := by
    have hm (ij : Fin (T.residSize k) × Fin (T.p k)) :
        AEMeasurable (fun ω => E₀ k ω ij.1 ij.2) μ :=
      (measurable_pi_iff.mp (measurable_pi_iff.mp (hmE₀ k) ij.1) ij.2).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp (hE₀Coords k)]
    simp only [hE₀Gauss]
  have hD2 := PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.paper_7e4fa6bee9994a13855d532e82307589
    μ (fun k => T.residSize (k + k₀)) (fun k => T.p (k + k₀)) (fun k => E₀ (k + k₀))
    (fun k => T.betaA (k + k₀)) (fun k => T.thetaM (k + k₀)) c1 bA tM g kappa
    (fun k => hrPos (k + k₀)) hposShift (hrInf.comp hShift) hc1.1 (hc1.2.comp hShift)
    (fun k => hmE₀ (k + k₀)) (fun k => hE₀Coords (k + k₀)) (fun k => hE₀Gauss (k + k₀))
    hbA htM (hBetaLim.comp hShift) (hThetaLim.comp hShift) (hGammaLim.comp hShift) hκ
  have hD5 := PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.paper_a4a7bcc5340e4e499c8f263cf64a53f0
    μ (fun k => T.residSize (k + k₀)) (fun k => T.p (k + k₀))
    (fun k => hrPos (k + k₀)) hposShift (hrInf.comp hShift) c1 hc1.1 (hc1.2.comp hShift)
    (fun k => E₀ (k + k₀)) (fun k => hmE₀ (k + k₀))
    (fun k => ⟨hE₀Coords (k + k₀), hE₀Gauss (k + k₀)⟩)
  have hD5beta := hD5 (fun k => T.betaA (k + k₀)) (fun k => T.betaA (k + k₀))
    ⟨Cβ, fun k => hβBound (k + k₀)⟩ ⟨Cβ, fun k => hβBound (k + k₀)⟩
  have hD5theta := hD5 (fun k => T.thetaM (k + k₀)) (fun k => T.thetaM (k + k₀))
    ⟨Cθ, fun k => hθBound (k + k₀)⟩ ⟨Cθ, fun k => hθBound (k + k₀)⟩
  let Cov {n p : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin p) ℝ) :=
    (r : ℝ)⁻¹ • (Aᵀ * A)
  let S (k : ℕ) (ω : Ω) := Cov (T.residSize k) (P k (T.Ba k ω) * Ea k ω)
  let S₀ (k : ℕ) (ω : Ω) := Cov (T.residSize k) (E₀ k ω)
  let Res {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) := (A + kappa • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
  let v₀ := (kappa * f1 kappa c1) ^ 4 * h1 c1 (-kappa) * (g ^ 2 + bA * tM)
  have hv₀ : 0 ≤ v₀ := hD2.1
  have hD2Law : ConvergesInLaw μ (fun k ω =>
      Real.sqrt (T.p (k + k₀) : ℝ) *
        (dotProduct (T.betaA (k + k₀)) (Res (S₀ (k + k₀) ω) *ᵥ T.thetaM (k + k₀)) -
          finiteF1 (T.p (k + k₀)) (T.residSize (k + k₀)) kappa * T.gamma (k + k₀)))
      ⟨gaussianReal 0 v₀.toNNReal, inferInstance⟩ := by
    have he := hD2.2
    change ConvergesInLaw μ (fun k ω =>
      Real.sqrt (T.p (k + k₀) : ℝ) *
        (dotProduct (T.betaA (k + k₀)) (Res (S₀ (k + k₀) ω) *ᵥ T.thetaM (k + k₀)) -
          PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2.finiteF1
            (T.p (k + k₀)) (T.residSize (k + k₀)) kappa * T.gamma (k + k₀)))
      ⟨gaussianReal 0 v₀.toNNReal, inferInstance⟩ at he
    have hc (k : ℕ) := (hCenter.1 k).1
    simp only [hc] 
    exact he
  have hD5f1 := wishart_d5_resolvent_center_eq_325499f5 μ c1 bA hc1.1 hbA
    (fun k => T.residSize (k + k₀)) (fun k => T.p (k + k₀))
    (fun k => hrPos (k + k₀)) hposShift (hrInf.comp hShift) (hpInf.comp hShift)
    (hc1.2.comp hShift) (fun k => E₀ (k + k₀)) (fun k => hmE₀ (k + k₀))
    (fun k => ⟨hE₀Coords (k + k₀), hE₀Gauss (k + k₀)⟩)
    (fun k => T.betaA (k + k₀)) (hBetaLim.comp hShift)
  have hD5f1Near : (fun x => PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.f1 x c1)
      =ᶠ[𝓝 kappa] (fun x => f1 x c1) := by
    filter_upwards [Ioi_mem_nhds hκ] with x hx
    exact hD5f1 x hx
  have hD5deriv := hD5f1Near.deriv_eq
  have hD5thetaG : TendstoInMeasure μ (fun k ω =>
      dotProduct (T.thetaM (k + k₀)) (Res (S₀ (k + k₀) ω) *ᵥ T.thetaM (k + k₀)) -
      f1 kappa c1 * dotProduct (T.thetaM (k + k₀)) (T.thetaM (k + k₀)))
      atTop (fun _ => 0) := by
    have he := (hD5theta.2 kappa hκ).1
    rw [hD5f1 kappa hκ] at he
    exact he
  have hD5thetaG2 : TendstoInMeasure μ (fun k ω =>
      dotProduct (T.thetaM (k + k₀)) ((Res (S₀ (k + k₀) ω)) ^ 2 *ᵥ T.thetaM (k + k₀)) -
      (-deriv (fun x => f1 x c1) kappa) * dotProduct (T.thetaM (k + k₀)) (T.thetaM (k + k₀)))
      atTop (fun _ => 0) := by
    have he := (hD5theta.2 kappa hκ).2.1
    rw [hD5deriv] at he
    exact he
  have hD5betaK : TendstoInMeasure μ (fun k ω =>
      dotProduct (T.betaA (k + k₀)) ((Res (S₀ (k + k₀) ω) * S₀ (k + k₀) ω *
        Res (S₀ (k + k₀) ω)) *ᵥ T.betaA (k + k₀)) -
      f2 kappa c1 * dotProduct (T.betaA (k + k₀)) (T.betaA (k + k₀)))
      atTop (fun _ => 0) := by
    have he := (hD5beta.2 kappa hκ).2.2
    unfold PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.f2 at he
    rw [hD5f1 kappa hκ, hD5deriv] at he
    exact he
  let A (k : ℕ) : Set Ω := {ω | (T.Ba k ω).rank = T.d k + 1}
  have hmA (k : ℕ) : MeasurableSet (A k) := (hRankSet k).preimage (hBa k)
  have hBad (k : ℕ) : μ.real (A k)ᶜ = 1 - μ.real (A k) := by
    rw [measureReal_compl (hmA k), probReal_univ]
  have hBadLim : Tendsto (fun k => μ.real (A k)ᶜ) atTop (𝓝 0) := by
    simpa only [hBad, sub_self] using hRank.const_sub (1 : ℝ)
  have hmCov {n p : ℕ} (r : ℕ) : Measurable (fun Z : Matrix (Fin n) (Fin p) ℝ => Cov r Z) :=
    (hmMul (hmTr measurable_id) measurable_id).const_smul ((r : ℝ)⁻¹)
  have hmS₀ (k : ℕ) : Measurable (S₀ k) := (hmCov (T.residSize k)).comp (hmE₀ k)
  have hmS (k : ℕ) : Measurable (S k) := by
    have hm : Measurable (fun z : Matrix (Fin (foldSize k)) (Fin (foldSize k)) ℝ ×
        Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ => z.1 * z.2) :=
      hmMul measurable_fst measurable_snd
    exact (hmCov (T.residSize k)).comp
      (hm.comp (((hmP k).comp (hBa k)).prodMk (hEa k)))
  have hSRestrict (k : ℕ) (C : Set (Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ))
      (hC : MeasurableSet C) : μ.real {ω | S k ω ∈ C ∧ ω ∈ A k} =
      μ.real (A k) * μ.real {ω | S₀ k ω ∈ C} := by
    let cov : (Fin (T.residSize k) × Fin (T.p k) → ℝ) →
        Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ := fun x => Cov (T.residSize k) (fun i j => x (i,j))
    have hm : Measurable cov := (hmCov (T.residSize k)).comp <|
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        measurable_pi_iff.mp measurable_id (i,j)
    have he : Measure.map cov (Measure.pi (fun _ => gaussianReal 0 1)) = Measure.map (S₀ k) μ := by
      rw [← hE₀Pi k, Measure.map_map hm]
      · rfl
      · exact measurable_pi_iff.mpr fun ij =>
          measurable_pi_iff.mp (measurable_pi_iff.mp (hmE₀ k) ij.1) ij.2
    have hf := hWish k Set.univ C MeasurableSet.univ hC
    change μ {ω | S k ω ∈ C ∧ T.Ba k ω ∈ Set.univ ∩ {Z | Z.rank = T.d k + 1}} =
      μ {ω | T.Ba k ω ∈ Set.univ ∩ {Z | Z.rank = T.d k + 1}} *
        Measure.map cov (Measure.pi (fun _ => gaussianReal 0 1)) C at hf
    rw [he, Measure.map_apply (hmS₀ k) hC, Set.univ_inter] at hf
    simpa only [Measure.real_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hf
  have hSBound (k : ℕ) (C : Set (Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ))
      (hC : MeasurableSet C) : μ.real {ω | S k ω ∈ C} ≤
      μ.real {ω | S₀ k ω ∈ C} + μ.real (A k)ᶜ := by
    calc
      _ ≤ μ.real ({ω | S k ω ∈ C ∧ ω ∈ A k} ∪ (A k)ᶜ) := by
        refine measureReal_mono (fun ω hω => ?_)
        by_cases hz : ω ∈ A k
        · exact Or.inl ⟨hω, hz⟩
        · exact Or.inr hz
      _ ≤ μ.real {ω | S k ω ∈ C ∧ ω ∈ A k} + μ.real (A k)ᶜ := measureReal_union_le _ _
      _ ≤ _ := by
        rw [hSRestrict k C hC]
        have hle := measureReal_le_one (μ := μ) (s := A k)
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (measureReal_nonneg (μ := μ) (s := {ω | S₀ k ω ∈ C}))]
  have hWishProb (V : (k : ℕ) → Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ → ℝ)
      (hmV : ∀ k, Measurable (V k))
      (hV : TendstoInMeasure μ (fun k ω => V (k + k₀) (S₀ (k + k₀) ω)) atTop (fun _ => 0)) :
      TendstoInMeasure μ (fun k ω => V k (S k ω)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    have h0 := tendstoInMeasure_iff_measureReal_norm.mp hV ε hε
    have h0' : Tendsto (fun k => μ.real {ω | ε ≤ ‖V k (S₀ k ω) - 0‖}) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat k₀).mp h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using h0'.add hBadLim) (fun _ => measureReal_nonneg) ?_
    intro k
    exact hSBound k {z | ε ≤ ‖V k z - 0‖}
      (measurableSet_le measurable_const (((hmV k).sub measurable_const).norm))
  have hWishLaw (V : (k : ℕ) → Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ → ℝ)
      (hmV : ∀ k, Measurable (V k)) (ν : ProbabilityMeasure ℝ)
      (hV : ConvergesInLaw μ (fun k ω => V (k + k₀) (S₀ (k + k₀) ω)) ν) :
      ConvergesInLaw μ (fun k ω => V k (S k ω)) ν := by
    obtain ⟨hmes, hlim⟩ := hV
    let M : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
    have ha (k : ℕ) : AEMeasurable (fun ω => V k (S k ω)) μ := ((hmV k).comp (hmS k)).aemeasurable
    have hb (k : ℕ) : AEMeasurable (fun ω => V k (S₀ k ω)) μ := ((hmV k).comp (hmS₀ k)).aemeasurable
    have hl : Tendsto (fun k => M.map (hb k)) atTop (𝓝 ν) :=
      (tendsto_add_atTop_iff_nat k₀).mp hlim
    refine ⟨ha, tendsto_of_forall_isClosed_limsup_le' (fun C hC => ?_)⟩
    have hBad' : Tendsto (fun k => μ (A k)ᶜ) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        using ENNReal.tendsto_ofReal hBadLim
    have hcomp (k : ℕ) : μ {ω | V k (S k ω) ∈ C} ≤
        μ {ω | V k (S₀ k ω) ∈ C} + μ (A k)ᶜ := by
      have he := hSBound k ((V k) ⁻¹' C) (hC.measurableSet.preimage (hmV k))
      have h' := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg] at h'
      simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using h'
    have hma (k : ℕ) : ((M.map (ha k) : ProbabilityMeasure ℝ) : Measure ℝ) C =
        μ {ω | V k (S k ω) ∈ C} := Measure.map_apply ((hmV k).comp (hmS k)) hC.measurableSet
    have hmb (k : ℕ) : ((M.map (hb k) : ProbabilityMeasure ℝ) : Measure ℝ) C =
        μ {ω | V k (S₀ k ω) ∈ C} := Measure.map_apply ((hmV k).comp (hmS₀ k)) hC.measurableSet
    change limsup (fun k => ((M.map (ha k) : ProbabilityMeasure ℝ) : Measure ℝ) C) atTop ≤
      (ν : Measure ℝ) C
    simp only [hma]
    calc
      _ ≤ limsup ((fun k => μ {ω | V k (S₀ k ω) ∈ C}) + (fun k => μ (A k)ᶜ)) atTop :=
        limsup_le_limsup (Eventually.of_forall hcomp)
      _ = limsup (fun k => μ {ω | V k (S₀ k ω) ∈ C}) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero hBad' _
      _ ≤ (ν : Measure ℝ) C := by
        simpa only [hmb] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hC
  have hmRes {p : ℕ} : Measurable (fun Z : Matrix (Fin p) (Fin p) ℝ => Res Z) :=
    hmInv (measurable_id.add measurable_const)
  have hmVec {U : Type} [MeasurableSpace U] {m n : ℕ}
      {A : U → Matrix (Fin m) (Fin n) ℝ} {v : U → Fin n → ℝ}
      (hA : Measurable A) (hv : Measurable v) : Measurable (fun x => A x *ᵥ v x) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun x => ∑ j, A x i j * v x j)
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_pi_iff.mp (measurable_pi_iff.mp hA i) j).mul (measurable_pi_iff.mp hv j)
  have hmDot {U : Type} [MeasurableSpace U] {m : ℕ}
      {v w : U → Fin m → ℝ} (hv : Measurable v) (hw : Measurable w) :
      Measurable (fun x => dotProduct (v x) (w x)) := by
    change Measurable (fun x => ∑ j, v x j * w x j)
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_iff.mp hv j).mul (measurable_pi_iff.mp hw j)
  have hmQuad {p : ℕ} {J : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ}
      (hJ : Measurable J) (v w : Fin p → ℝ) : Measurable (fun X => dotProduct v (J X *ᵥ w)) :=
    hmDot measurable_const (hmVec hJ measurable_const)
  let G (k : ℕ) (ω : Ω) := Res (S k ω)
  let K (k : ℕ) (ω : Ω) := G k ω * S k ω * G k ω
  have hThetaG := hWishProb
    (fun k X => dotProduct (T.thetaM k) (Res X *ᵥ T.thetaM k) - f1 kappa c1 *
      dotProduct (T.thetaM k) (T.thetaM k))
    (fun k => (hmQuad hmRes _ _).sub measurable_const) hD5thetaG
  have hThetaG2 := hWishProb
    (fun k X => dotProduct (T.thetaM k) ((Res X)^2 *ᵥ T.thetaM k) -
      (-deriv (fun x => f1 x c1) kappa) * dotProduct (T.thetaM k) (T.thetaM k))
    (fun k => (hmQuad (by simpa only [pow_two] using hmMul hmRes hmRes) _ _).sub measurable_const)
    hD5thetaG2
  have hBetaK := hWishProb
    (fun k X => dotProduct (T.betaA k) ((Res X * X * Res X) *ᵥ T.betaA k) -
      f2 kappa c1 * dotProduct (T.betaA k) (T.betaA k))
    (fun k => (hmQuad (hmMul (hmMul hmRes measurable_id) hmRes) _ _).sub measurable_const) hD5betaK
  let U₃ (k : ℕ) (X : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ) :=
    Real.sqrt (T.p k : ℝ) * (dotProduct (T.betaA k) (Res X *ᵥ T.thetaM k) -
      finiteF1 (T.p k) (T.residSize k) kappa * T.gamma k)
  have hU₃ := hWishLaw U₃ (fun k => ((hmQuad hmRes _ _).sub measurable_const).const_mul _) _ hD2Law
  let ℓ := (1 - kappa * f1 kappa c1)⁻¹
  let d₃ (k : ℕ) := -kappa * T.biasFactor kappa k * Real.sqrt ((sampleSize k : ℝ) / (T.p k : ℝ))
  let a₃ := -kappa * ℓ * Real.sqrt (2 / (c1 * (1 - c2)))
  have hd₃ : Tendsto d₃ atTop (𝓝 a₃) := (hBias.const_mul (-kappa)).mul hrescale.sqrt
  let V₃ : NNReal := ⟨a₃ ^ 2, sq_nonneg _⟩ * v₀.toNNReal
  have hV₃ : (V₃ : ℝ) = 2 * kappa ^ 2 * ℓ ^ 2 * v₀ / (c1 * (1 - c2)) := by
    change a₃ ^ 2 * (v₀.toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ hv₀]
    have hn : 0 ≤ 2 / (c1 * (1 - c2)) := div_nonneg (by norm_num) (mul_pos hc1.1 hscalePos).le
    unfold a₃
    rw [mul_pow, Real.sq_sqrt hn]
    ring
  have hScaleLaw (X : ℕ → Ω → ℝ) (d : ℕ → ℝ) (l : ℝ) (v : NNReal)
      (hd : Tendsto d atTop (𝓝 l)) (hX : ConvergesInLaw μ X ⟨gaussianReal 0 v, inferInstance⟩) :
      ConvergesInLaw μ (fun k ω => d k * X k ω)
        ⟨gaussianReal 0 (⟨l ^ 2, sq_nonneg _⟩ * v), inferInstance⟩ := by
    obtain ⟨hm, hl⟩ := hX
    let M : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
    let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
    let δ (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩
    have hδ : Tendsto (fun k => δ (d k)) atTop (𝓝 (δ l)) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      change Tendsto (fun k => ∫ x, f x ∂Measure.dirac (d k)) atTop
        (𝓝 (∫ x, f x ∂Measure.dirac l))
      simpa only [integral_dirac, Function.comp_apply] using (f.continuous.tendsto l).comp hd
    let F : ℝ × ℝ → ℝ := fun z => z.1 * z.2
    have hF : Continuous F := continuous_fst.mul continuous_snd
    have hFmap (a : ℝ) (ρ : ProbabilityMeasure ℝ) :
        (((δ a).prod ρ).map hF.measurable.aemeasurable : ProbabilityMeasure ℝ).toMeasure =
          Measure.map (fun x => a * x) (ρ : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
      change Measure.map F ((Measure.dirac a).prod (ρ : Measure ℝ)) = _
      have hmk : Measurable (Prod.mk a : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
      rw [Measure.dirac_prod, Measure.map_map hF.measurable hmk]
      rfl
    have hProd : Tendsto (fun k => (δ (d k)).prod (M.map (hm k))) atTop (𝓝 ((δ l).prod ν)) :=
      (ProbabilityMeasure.continuous_prod.tendsto (δ l, ν)).comp (hδ.prodMk_nhds hl)
    have hFin := (ProbabilityMeasure.continuous_map hF).tendsto ((δ l).prod ν) |>.comp hProd
    have hm' (k : ℕ) : AEMeasurable (fun ω => d k * X k ω) μ := (hm k).const_mul _
    have hRow (k : ℕ) : (((δ (d k)).prod (M.map (hm k))).map hF.measurable.aemeasurable) =
        M.map (hm' k) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [hFmap, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun x => d k * x) (Measure.map (X k) μ) =
        Measure.map (fun ω => d k * X k ω) μ
      rw [Measure.map_congr (hm k).ae_eq_mk]
      have hmul : Measurable (fun x : ℝ => d k * x) := measurable_id.const_mul _
      rw [Measure.map_map hmul (hm k).measurable_mk]
      apply Measure.map_congr
      filter_upwards [(hm k).ae_eq_mk] with ω hω
      change d k * (hm k).mk (X k) ω = d k * X k ω
      rw [← hω]
    have hLim : ((δ l).prod ν).map hF.measurable.aemeasurable =
        (⟨gaussianReal 0 (⟨l ^ 2, sq_nonneg _⟩ * v), inferInstance⟩ : ProbabilityMeasure ℝ) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [hFmap]
      simpa only [ν, mul_zero] using gaussianReal_map_const_mul (μ := 0) (v := v) l
    refine ⟨hm', ?_⟩
    change Tendsto (fun k => M.map (hm' k)) atTop _
    change Tendsto (fun k => (((δ (d k)).prod (M.map (hm k))).map hF.measurable.aemeasurable))
      atTop (𝓝 (((δ l).prod ν).map hF.measurable.aemeasurable)) at hFin
    simp only [hLim, hRow] at hFin
    exact hFin
  have hΔ₃Law := hScaleLaw (fun k ω => U₃ k (S k ω)) d₃ a₃ v₀.toNNReal hd₃ hU₃
  have hProb₂ (X Y : ℕ → Ω → ℝ) (x y : ℝ)
      (hmX : ∀ k, Measurable (X k)) (hmY : ∀ k, Measurable (Y k))
      (hx : TendstoInMeasure μ X atTop (fun _ => x))
      (hy : TendstoInMeasure μ Y atTop (fun _ => y))
      (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      TendstoInMeasure μ (fun k ω => f (X k ω, Y k ω)) atTop (fun _ => f (x,y)) := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨s, hs, hx'⟩ := (hx.comp hns).exists_seq_tendsto_ae
    obtain ⟨t, ht, hy'⟩ := (hy.comp (hns.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
    have hae : ∀ᵐ ω ∂μ, Tendsto (fun k => f (X (ns (s (t k))) ω, Y (ns (s (t k))) ω))
        atTop (𝓝 (f (x,y))) := by
      filter_upwards [hx', hy'] with ω hω hω'
      exact (hf.tendsto (x,y)).comp ((hω.comp ht.tendsto_atTop).prodMk_nhds hω')
    have hm (k : ℕ) : Measurable (fun ω => f (X (ns (s (t k))) ω, Y (ns (s (t k))) ω)) :=
      hf.measurable.comp ((hmX _).prodMk (hmY _))
    have hl := tendstoInMeasure_of_tendsto_ae (fun k => (hm k).aestronglyMeasurable) hae
    exact ⟨fun k => s (t k), tendstoInMeasure_iff_measureReal_norm.mp hl ε hε⟩
  have hProbConst (X : ℕ → ℝ) (x : ℝ) (h : Tendsto X atTop (𝓝 x)) :
      TendstoInMeasure μ (fun k _ => X k) atTop (fun _ => x) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => measurable_const.aestronglyMeasurable)
      (Eventually.of_forall fun _ => h)
  have hProbNonneg (X : ℕ → Ω → ℝ) (x : ℝ)
      (hX : TendstoInMeasure μ X atTop (fun _ => x)) (hx : ∀ k ω, 0 ≤ X k ω) : 0 ≤ x := by
    obtain ⟨s, _, hs⟩ := hX.exists_seq_tendsto_ae
    obtain ⟨ω, hω⟩ := hs.exists
    exact ge_of_tendsto hω (Eventually.of_forall fun k => hx (s k) ω)
  let Bgood (k : ℕ) : Set Ω := {ω | (T.Bb k ω).rank = T.d k + 1}
  let R (k : ℕ) : Set Ω := {ω | T.fullRank k ω}
  have hRBad : Tendsto (fun k => μ.real (R k)ᶜ) atTop (𝓝 0) := by
    have hb (k : ℕ) : μ.real (Bgood k)ᶜ = 1 - μ.real (Bgood k) := by
      have hm : MeasurableSet (Bgood k) := (hRankSet k).preimage (hBb k)
      rw [measureReal_compl hm, probReal_univ]
    have hbLim : Tendsto (fun k => μ.real (Bgood k)ᶜ) atTop (𝓝 0) := by
      simpa only [hb, sub_self] using hRankB.const_sub (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hBadLim.add hbLim) (fun _ => measureReal_nonneg) ?_
    intro k
    change μ.real (A k ∩ Bgood k)ᶜ ≤ _
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  let F := f5 tau c2
  let qG (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :=
    (Cov (foldSize k) Z)⁻¹ 0 0
  let zG (k : ℕ) := ((SigmaB k)⁻¹) 0 0 / (1 - c2)
  have hmQG (k : ℕ) : Measurable (qG k) :=
    measurable_pi_iff.mp (measurable_pi_iff.mp (hmInv (hmCov (foldSize k))) 0) 0
  have hGramB : TendstoInMeasure μ (fun k ω => qG k (T.Bb k ω) - zG k) atTop (fun _ => 0) := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    have hl := tendstoInMeasure_iff_measureReal_norm.mp hGram ε hε
    refine hl.congr' ?_
    filter_upwards [] with k
    let C := {Z | ε ≤ ‖qG k Z - zG k - 0‖}
    have hmC : MeasurableSet C := measurableSet_le measurable_const
      ((((hmQG k).sub measurable_const).sub measurable_const).norm)
    have he : Measure.map (T.Ba k) μ C = Measure.map (T.Bb k) μ C := by rw [hBaLaw k]
    rw [Measure.map_apply (hBa k) hmC, Measure.map_apply (hBb k) hmC] at he
    exact congrArg ENNReal.toReal he
  have hQLim : TendstoInMeasure μ (fun k ω => qG k (T.Bb k ω)) atTop (fun _ => F) := by
    have hz : Tendsto zG atTop (𝓝 F) := htauLim.div tendsto_const_nhds hscalePos.ne'
    have hl := hProb₂ (fun k ω => qG k (T.Bb k ω) - zG k) (fun k _ => zG k) 0 F
      (fun k => ((hmQG k).comp (hBb k)).sub measurable_const) (fun _ => measurable_const)
      hGramB (hProbConst zG F hz) (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    simpa only [sub_add_cancel, zero_add] using hl
  have hCovPSD {n p : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin p) ℝ) : (Cov r Z).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Z
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.smul (inv_nonneg.mpr (Nat.cast_nonneg r))
  have hResUnit {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef) :
      IsUnit (C + kappa • (1 : Matrix (Fin p) (Fin p) ℝ)).det := by
    have hI : (kappa • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hκ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (by rw [add_comm]; exact (hI.add_posSemidef hC).isUnit)
  have hCovSymm {n p : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin p) ℝ) : (Cov r Z)ᵀ = Cov r Z := by
    simp only [Cov, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hResSymm {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (hC : Cᵀ = C) : (Res C)ᵀ = Res C := by
    simp only [Res, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hC]
  have hGSymm (k : ℕ) (ω : Ω) : (G k ω)ᵀ = G k ω := hResSymm _ (hCovSymm _ _)
  have hKSymm (k : ℕ) (ω : Ω) : (K k ω).IsSymm := by
    change (G k ω * S k ω * G k ω)ᵀ = G k ω * S k ω * G k ω
    have hs : (S k ω)ᵀ = S k ω := hCovSymm _ _
    simp only [Matrix.transpose_mul, hGSymm, hs, Matrix.mul_assoc]
  have hDotNonneg {p : ℕ} (x : Fin p → ℝ) : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hDotTrans {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
      dotProduct x (Z *ᵥ y) = dotProduct (Zᵀ *ᵥ x) y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  let wb (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :=
    (Z * (Zᵀ * Z)⁻¹) *ᵥ (Pi.single 0 1 : Fin (T.d k + 1) → ℝ)
  let q (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :=
    (foldSize k : ℝ) * dotProduct (wb k Z) (wb k Z)
  have hmWb (k : ℕ) : Measurable (wb k) :=
    hmVec (hmMul measurable_id (hmInv (hmMul (hmTr measurable_id) measurable_id))) measurable_const
  have hmq (k : ℕ) : Measurable (q k) := (hmDot (hmWb k) (hmWb k)).const_mul _
  have hqNonneg (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) : 0 ≤ q k Z :=
    mul_nonneg (Nat.cast_nonneg _) (hDotNonneg _)
  have hInvSmul {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (x : ℝ) (hx : x ≠ 0)
      (hC : IsUnit C.det) : (x • C)⁻¹ = x⁻¹ • C⁻¹ := by
    letI : Invertible x := invertibleOfNonzero hx
    rw [Matrix.inv_smul C x hC, invOf_eq_inv]
  have hqEq (k : ℕ) (Z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ) :
      q k Z = qG k Z := by
    let C := Zᵀ * Z
    have hC : Cᵀ = C := by simp [C, Matrix.transpose_mul]
    have hCi : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC]
    have hn : (foldSize k : ℝ) ≠ 0 := by exact_mod_cast (hnPos k).ne'
    by_cases hu : IsUnit C.det
    · have he : qG k Z = (foldSize k : ℝ) * C⁻¹ 0 0 := by
        change (((foldSize k : ℝ)⁻¹ • C)⁻¹) 0 0 = _
        rw [hInvSmul C _ (inv_ne_zero hn) hu, inv_inv, Matrix.smul_apply, smul_eq_mul]
      rw [he]
      unfold q
      congr 1
      let e : Fin (T.d k + 1) → ℝ := Pi.single 0 1
      change dotProduct ((Z * C⁻¹) *ᵥ e) ((Z * C⁻¹) *ᵥ e) = _
      rw [hDotTrans (Z * C⁻¹) ((Z * C⁻¹) *ᵥ e) e, Matrix.mulVec_mulVec,
        Matrix.transpose_mul, hCi]
      have ht : C⁻¹ * Zᵀ * (Z * C⁻¹) = C⁻¹ := by
        rw [Matrix.mul_assoc C⁻¹ Zᵀ (Z * C⁻¹), ← Matrix.mul_assoc Zᵀ Z C⁻¹]
        change C⁻¹ * (C * C⁻¹) = C⁻¹
        rw [Matrix.mul_nonsing_inv C hu, Matrix.mul_one]
      rw [ht]
      simp [e, dotProduct_single, Matrix.col_apply]
    · have hCu : ¬ IsUnit (((foldSize k : ℝ)⁻¹ • C).det) := by
        rw [Matrix.det_smul, isUnit_iff_ne_zero]
        have hz : C.det = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using hu
        simp [hz]
      change (foldSize k : ℝ) * dotProduct ((Z * C⁻¹) *ᵥ Pi.single 0 1)
        ((Z * C⁻¹) *ᵥ Pi.single 0 1) = (((foldSize k : ℝ)⁻¹ • C)⁻¹) 0 0
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hCu]
      have hi : C⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit C hu
      simp [hi, Matrix.mul_zero, dotProduct]
  have hqLim : TendstoInMeasure μ (fun k ω => q k (T.Bb k ω)) atTop (fun _ => F) := by
    simpa only [hqEq] using hQLim
  let LR {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) := 1 - kappa • Res C
  let Δ₃ (k : ℕ) (C : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ) :=
    Real.sqrt (sampleSize k : ℝ) *
      (T.biasFactor kappa k * dotProduct (T.betaA k) (LR C *ᵥ T.thetaM k) - T.gamma k)
  have hmLR {p : ℕ} : Measurable (fun C : Matrix (Fin p) (Fin p) ℝ => LR C) :=
    measurable_const.sub (hmRes.const_smul kappa)
  have hmΔ₃ (k : ℕ) : Measurable (Δ₃ k) :=
    (((hmQuad hmLR _ _).const_mul _).sub measurable_const).const_mul _
  have hΔ₃Exact : ∀ᶠ k in atTop, ∀ C, d₃ k * U₃ k C = Δ₃ k C := by
    filter_upwards [eventually_ge_atTop k₀] with k hk C
    obtain ⟨j, hj⟩ : ∃ j, k = j + k₀ := ⟨k - k₀, by omega⟩
    have hden : 1 - kappa * finiteF1 (T.p k) (T.residSize k) kappa ≠ 0 := by
      subst k
      exact (hCenter.1 j).2.2.2.2
    have hp : 0 < (T.p k : ℝ) := by exact_mod_cast hk₀ k hk
    have hsqrt : Real.sqrt ((sampleSize k : ℝ) / (T.p k : ℝ)) * Real.sqrt (T.p k : ℝ) =
        Real.sqrt (sampleSize k : ℝ) := by
      rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hp.le), div_mul_cancel₀ _ hp.ne']
    have hb : T.biasFactor kappa k * (1 - kappa * finiteF1 (T.p k) (T.residSize k) kappa) = 1 :=
      inv_mul_cancel₀ hden
    have hlin : dotProduct (T.betaA k) (LR C *ᵥ T.thetaM k) =
        T.gamma k - kappa * dotProduct (T.betaA k) (Res C *ᵥ T.thetaM k) := by
      simp only [LR, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Mediation31.Array.gamma]
    unfold d₃ U₃ Δ₃
    rw [hlin]
    rw [show -kappa * T.biasFactor kappa k * √((sampleSize k : ℝ) / (T.p k : ℝ)) *
        (√(T.p k : ℝ) * (dotProduct (T.betaA k) (Res C *ᵥ T.thetaM k) -
          finiteF1 (T.p k) (T.residSize k) kappa * T.gamma k)) =
        -kappa * T.biasFactor kappa k *
          (√((sampleSize k : ℝ) / (T.p k : ℝ)) * √(T.p k : ℝ)) *
          (dotProduct (T.betaA k) (Res C *ᵥ T.thetaM k) -
            finiteF1 (T.p k) (T.residSize k) kappa * T.gamma k) by ring, hsqrt]
    linear_combination -(√(sampleSize k : ℝ) * T.gamma k) * hb
  have hΔ₃Lim : ConvergesInLaw μ (fun k ω => Δ₃ k (S k ω)) ⟨gaussianReal 0 V₃, inferInstance⟩ := by
    obtain ⟨hm, hl⟩ := hΔ₃Law
    refine ⟨fun k => ((hmΔ₃ k).comp (hmS k)).aemeasurable, hl.congr' ?_⟩
    filter_upwards [hΔ₃Exact] with k hk
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, hk]
  have hPairInd {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
      {X : Ω → U} {Y : Ω → V} {Z : Ω → W}
      (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
      (hXY : IndepFun X Y μ) (hXYZ : IndepFun (fun ω => (X ω, Y ω)) Z μ) :
      IndepFun X (fun ω => (Y ω, Z ω)) μ := by
    letI := Measure.isProbabilityMeasure_map (μ := μ) hX.aemeasurable
    letI := Measure.isProbabilityMeasure_map (μ := μ) hY.aemeasurable
    letI := Measure.isProbabilityMeasure_map (μ := μ) hZ.aemeasurable
    have hxy := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
    have hxyz := (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable).mp hXYZ
    have ht : Measure.map (fun ω => (X ω, Y ω, Z ω)) μ =
        (Measure.map X μ).prod ((Measure.map Y μ).prod (Measure.map Z μ)) := by
      let e : (U × V) × W ≃ᵐ U × V × W := MeasurableEquiv.prodAssoc
      calc
        _ = Measure.map e (Measure.map (fun ω => ((X ω, Y ω), Z ω)) μ) :=
          (Measure.map_map e.measurable ((hX.prodMk hY).prodMk hZ)).symm
        _ = _ := by
          rw [hxyz, hxy]
          exact (measurePreserving_prodAssoc (Measure.map X μ) (Measure.map Y μ) (Measure.map Z μ)).map_eq
    have hyz : Measure.map (fun ω => (Y ω, Z ω)) μ = (Measure.map Y μ).prod (Measure.map Z μ) := by
      calc
        _ = Measure.map Prod.snd (Measure.map (fun ω => (X ω, Y ω, Z ω)) μ) :=
          (Measure.map_map measurable_snd (hX.prodMk (hY.prodMk hZ))).symm
        _ = _ := by rw [ht, Measure.map_snd_prod]; simp
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable).mpr
      (by rw [hyz]; exact ht)
  have hEDB (k : ℕ) : IndepFun (T.D k) (fun ω => (T.E k ω, T.B k ω)) μ :=
    hPairInd (hmeas k).2.2.1 (hmeas k).2.1 (hmeas k).1 (hInd k).1.symm
      (((hInd k).2.symm).comp (measurable_snd.prodMk measurable_fst) measurable_id)
  have hEaEb (k : ℕ) : IndepFun (Eb k) (Ea k) μ := by
    let a : Fin (foldSize k) × Fin (T.p k) → Fin (sampleSize k) × Fin (T.p k) :=
      fun ij => (Fin.castAdd (foldSize k) ij.1, ij.2)
    let b' : Fin (foldSize k) × Fin (T.p k) → Fin (sampleSize k) × Fin (T.p k) :=
      fun ij => (Fin.natAdd (foldSize k) ij.1, ij.2)
    let sa := Finset.univ.image a
    let sb := Finset.univ.image b'
    have hdis : Disjoint sb sa := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
      have he := congrArg (fun ij : Fin (sampleSize k) × Fin (T.p k) => ij.1.val) (hi.trans hj.symm)
      change (Fin.natAdd (foldSize k) i.1).val = (Fin.castAdd (foldSize k) j.1).val at he
      rw [Fin.val_natAdd, Fin.val_castAdd] at he
      have hjlt := j.1.isLt
      omega
    have hab := (hE k).1.indepFun_finset sb sa hdis (fun ij =>
      measurable_pi_iff.mp (measurable_pi_iff.mp (hmeas k).2.1 ij.1) ij.2)
    let fa (v : (j : sa) → ℝ) (i : Fin (foldSize k)) (j : Fin (T.p k)) : ℝ :=
      v ⟨a (i,j), Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩⟩
    let fb (v : (j : sb) → ℝ) (i : Fin (foldSize k)) (j : Fin (T.p k)) : ℝ :=
      v ⟨b' (i,j), Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩⟩
    have hma : Measurable fa := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mp measurable_id _
    have hmb : Measurable fb := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mp measurable_id _
    exact hab.comp hmb hma
  have hEbEaB (k : ℕ) : IndepFun (Eb k) (fun ω => (Ea k ω, T.B k ω)) μ := by
    have hPair : Measurable (fun z : Matrix (Fin (sampleSize k)) (Fin (T.p k)) ℝ ×
        (Fin (sampleSize k) → ℝ) => (secondFold z.1, firstFold z.1)) :=
      (measurable_pi_iff.mpr (fun i => measurable_pi_iff.mp measurable_fst (Fin.natAdd _ i))).prodMk
        (measurable_pi_iff.mpr (fun i => measurable_pi_iff.mp measurable_fst (Fin.castAdd _ i)))
    exact hPairInd (hEb k) (hEa k) (hmeas k).1 (hEaEb k) (((hInd k).2.symm).comp hPair measurable_id)
  have hGaussianDot {ι : Type} [Fintype ι] (a : ι → ℝ) :
      Measure.map (fun x => dotProduct a x) (Measure.pi (fun _ : ι => gaussianReal 0 1)) =
        gaussianReal 0 (dotProduct a a).toNNReal := by
    let γ : ι → Measure ℝ := fun _ => gaussianReal 0 1
    let F (i : ι) (x : ι → ℝ) := a i * x i
    have hF (i : ι) : Measurable (F i) := (measurable_pi_iff.mp measurable_id i).const_mul _
    have higi : iIndepFun F (Measure.pi γ) := by
      have he : iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) (Measure.pi γ) :=
        iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
      exact he.comp (fun i x => a i * x) fun i => measurable_id.const_mul _
    let v (i : ι) : NNReal := ⟨a i ^ 2, sq_nonneg _⟩
    have hmap (i : ι) : Measure.map (F i) (Measure.pi γ) = gaussianReal 0 (v i) := by
      have he : Measurable (Function.eval i : (ι → ℝ) → ℝ) := measurable_pi_iff.mp measurable_id i
      have hc : Measurable (fun x : ℝ => a i * x) := measurable_id.const_mul _
      change Measure.map ((fun x : ℝ => a i * x) ∘ (Function.eval i : (ι → ℝ) → ℝ)) (Measure.pi γ) = _
      rw [← Measure.map_map hc he, (measurePreserving_eval γ i).map_eq]
      simpa [γ, v] using gaussianReal_map_const_mul (μ := 0) (v := 1) (a i)
    have hs (s : Finset ι) : Measure.map (∑ i ∈ s, F i) (Measure.pi γ) =
        gaussianReal 0 (∑ i ∈ s, v i) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        change Measure.map (fun _ : ι → ℝ => (0 : ℝ)) (Measure.pi γ) = _
        rw [Measure.map_const]
        simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
          (higi.indepFun_finset_sum_of_notMem hF hi).symm (hmap i) ih
    have hv : (∑ i, v i) = (dotProduct a a).toNNReal := by
      apply NNReal.eq
      have ha : 0 ≤ dotProduct a a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
      rw [NNReal.coe_sum, Real.coe_toNNReal _ ha]
      change (∑ i, a i ^ 2) = ∑ i, a i * a i
      simp only [pow_two]
    rw [← hv]
    have hf : (∑ i, F i) = (fun x => dotProduct a x) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [← hf]
    exact hs Finset.univ
  obtain ⟨φK, _, hφK, hKBound⟩ := wishart_k_spectral_bridge_050bc3c8 kappa hκ
  let e₀ (k : ℕ) : Fin (T.p (k + k₀)) → ℝ := Pi.single ⟨0, hposShift k⟩ 1
  have he₀ (k : ℕ) : dotProduct (e₀ k) (e₀ k) = 1 := by
    simp [e₀]
  have hD5e := hD5 e₀ e₀ ⟨1, fun k => (he₀ k).le⟩ ⟨1, fun k => (he₀ k).le⟩
  let KR {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) := Res C * C * Res C
  have hmKR {p : ℕ} : Measurable (fun C : Matrix (Fin p) (Fin p) ℝ => KR C) :=
    hmMul (hmMul hmRes measurable_id) hmRes
  have hmTrace {p : ℕ} : Measurable (fun C : Matrix (Fin p) (Fin p) ℝ => C.trace) := by
    change Measurable (fun C : Matrix (Fin p) (Fin p) ℝ => ∑ i, C i i)
    exact Finset.measurable_sum _ fun i _ => measurable_pi_iff.mp (measurable_pi_iff.mp measurable_id i) i
  have hKTrace : TendstoInMeasure μ
      (fun k ω => (K k ω).trace / (T.p k : ℝ) - f2 kappa c1) atTop (fun _ => 0) := by
    apply hWishProb (fun k X => (KR X).trace / (T.p k : ℝ) - f2 kappa c1)
      (fun k => ((hmTrace.comp hmKR).div measurable_const).sub measurable_const)
    let U (k : ℕ) (ω : Ω) := dotProduct (e₀ k) (KR (S₀ (k + k₀) ω) *ᵥ e₀ k)
    let Q (k : ℕ) (ω : Ω) := (KR (S₀ (k + k₀) ω)).trace / (T.p (k + k₀) : ℝ)
    have hmU (k : ℕ) : Measurable (U k) := (hmQuad hmKR _ _).comp (hmS₀ _)
    have hmQ (k : ℕ) : Measurable (Q k) := ((hmTrace.comp hmKR).comp (hmS₀ _)).div measurable_const
    have h₁ := (hD5e.1 φK).1
    dsimp only at h₁
    simp only [hφK, he₀, mul_one] at h₁
    have h₂ := (hD5e.2 kappa hκ).2.2
    dsimp only at h₂
    simp only [he₀, mul_one] at h₂
    unfold PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.f2 at h₂
    rw [hD5f1 kappa hκ, hD5deriv] at h₂
    have h := hProb₂ (fun k ω => U k ω - f2 kappa c1) (fun k ω => U k ω - Q k ω) 0 0
      (fun k => (hmU k).sub measurable_const) (fun k => (hmU k).sub (hmQ k)) h₂ h₁
      (fun z => z.1 - z.2) (continuous_fst.sub continuous_snd)
    refine h.congr (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => sub_self _)
    change U k ω - f2 kappa c1 - (U k ω - Q k ω) = Q k ω - f2 kappa c1
    ring
  let Z₁Space (k : ℕ) := Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ ×
    Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ
  let Z₁ (k : ℕ) (ω : Ω) : Z₁Space k := (S k ω, T.Bb k ω)
  have hmZ₁ (k : ℕ) : Measurable (Z₁ k) := (hmS k).prodMk (hBb k)
  let eb (k : ℕ) (ω : Ω) (ij : Fin (foldSize k) × Fin (T.p k)) := Eb k ω ij.1 ij.2
  have hmeb (k : ℕ) : Measurable (eb k) := measurable_pi_iff.mpr fun ij =>
    measurable_pi_iff.mp (measurable_pi_iff.mp (hEb k) ij.1) ij.2
  have hebLaw (k : ℕ) : Measure.map (eb k) μ = Measure.pi (fun _ => gaussianReal 0 1) := by
    let a : Fin (foldSize k) × Fin (T.p k) → Fin (sampleSize k) × Fin (T.p k) :=
      fun ij => (Fin.natAdd (foldSize k) ij.1, ij.2)
    have ha : Function.Injective a := by
      intro i j he
      have h₁ : Fin.natAdd (foldSize k) i.1 = Fin.natAdd (foldSize k) j.1 := congrArg Prod.fst he
      have h₂ : i.2 = j.2 := congrArg (fun x : Fin (sampleSize k) × Fin (T.p k) => x.2) he
      exact Prod.ext (Fin.natAdd_injective (foldSize k) (foldSize k) h₁) h₂
    have hi := (hE k).1.precomp (g := a) ha
    have hm (ij : Fin (foldSize k) × Fin (T.p k)) : AEMeasurable (fun ω => eb k ω ij) μ :=
      (measurable_pi_iff.mp (hmeb k) ij).aemeasurable
    change Measure.map (fun ω ij => eb k ω ij) μ = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hi]
    congr 1
    funext ij
    exact (hE k).2 (Fin.natAdd (foldSize k) ij.1) ij.2
  have hDaLaw (k : ℕ) : Measure.map (Da k) μ = Measure.pi (fun _ : Fin (foldSize k) => gaussianReal 0 1) := by
    have hi := (hD k).1.precomp (g := Fin.castAdd (foldSize k)) (Fin.castAdd_injective (foldSize k) (foldSize k))
    have hm (i : Fin (foldSize k)) : AEMeasurable (fun ω => Da k ω i) μ :=
      (measurable_pi_iff.mp (hDa k) i).aemeasurable
    change Measure.map (fun ω i => Da k ω i) μ = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hi]
    congr 1
    funext i
    exact (hD k).2 (Fin.castAdd (foldSize k) i)
  have hTestInd {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
      {Z : Ω → U} {W : Ω → V} (hZ : Measurable Z) (hW : Measurable W)
      (hi : IndepFun Z W μ) (φ : U × V → ℝ) (hmφ : Measurable φ)
      (hφ : ∃ C, ∀ z, ‖φ z‖ ≤ C) :
      (∫ ω, φ (Z ω, W ω) ∂μ) = ∫ ω, (∫ w, φ (Z ω, w) ∂Measure.map W μ) ∂μ := by
    letI := Measure.isProbabilityMeasure_map (μ := μ) hZ.aemeasurable
    letI := Measure.isProbabilityMeasure_map (μ := μ) hW.aemeasurable
    have hi' := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).mp hi
    obtain ⟨C, hC⟩ := hφ
    rw [← integral_map (hZ.prodMk hW).aemeasurable hmφ.aestronglyMeasurable, hi',
      integral_prod φ (Integrable.of_bound hmφ.aestronglyMeasurable C (Eventually.of_forall hC))]
    apply integral_map hZ.aemeasurable
    exact hmφ.aestronglyMeasurable.integral_prod_right'
  have hZ₁eb (k : ℕ) : IndepFun (Z₁ k) (eb k) μ := by
    have hF : Measurable (fun z : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ ×
        Matrix (Fin (sampleSize k)) (Fin (T.d k + 1)) ℝ =>
        (Cov (T.residSize k) (P k (firstFold z.2) * z.1), secondFold z.2)) := by
      have hma : Measurable (fun z : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ ×
          Matrix (Fin (sampleSize k)) (Fin (T.d k + 1)) ℝ => firstFold z.2) :=
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_snd (Fin.castAdd _ i)
      have hmb : Measurable (fun z : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ ×
          Matrix (Fin (sampleSize k)) (Fin (T.d k + 1)) ℝ => secondFold z.2) :=
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_snd (Fin.natAdd _ i)
      exact ((hmCov _).comp (hmMul ((hmP k).comp hma) measurable_fst)).prodMk hmb
    have hG : Measurable (fun (Z : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ)
        (ij : Fin (foldSize k) × Fin (T.p k)) => Z ij.1 ij.2) :=
      measurable_pi_iff.mpr fun ij => measurable_pi_iff.mp (measurable_pi_iff.mp measurable_id ij.1) ij.2
    exact (hEbEaB k).symm.comp hF hG
  have hKernelScalar {U ι : Type} [MeasurableSpace U] [Fintype ι]
      {Z : Ω → U} {W : Ω → ι → ℝ} (hZ : Measurable Z) (hW : Measurable W)
      (hi : IndepFun Z W μ) (hLaw : Measure.map W μ = Measure.pi (fun _ => gaussianReal 0 1))
      (a : U → ι → ℝ) (ha : Measurable a) (φ : U × ℝ → ℝ) (hφ : Measurable φ)
      (hBound : ∃ C, ∀ z, ‖φ z‖ ≤ C) :
      (∫ ω, φ (Z ω, dotProduct (a (Z ω)) (W ω)) ∂μ) =
        ∫ ω, (∫ x, φ (Z ω, x) ∂gaussianReal 0 (dotProduct (a (Z ω)) (a (Z ω))).toNNReal) ∂μ := by
    have hm : Measurable (fun z : U × (ι → ℝ) => dotProduct (a z.1) z.2) := by
      change Measurable (fun z : U × (ι → ℝ) => ∑ i, a z.1 i * z.2 i)
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_pi_iff.mp (ha.comp measurable_fst) i).mul
          (measurable_pi_iff.mp measurable_snd i)
    have he := hTestInd hZ hW hi (fun z : U × (ι → ℝ) => φ (z.1, dotProduct (a z.1) z.2))
      (hφ.comp (measurable_fst.prodMk hm)) (by obtain ⟨C, hC⟩ := hBound; exact ⟨C, fun z => hC _⟩)
    rw [hLaw] at he
    rw [he]
    congr 1
    funext ω
    have hm' : Measurable (fun x : ι → ℝ => dotProduct (a (Z ω)) x) := by
      change Measurable (fun x : ι → ℝ => ∑ i, a (Z ω) i * x i)
      exact Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp measurable_id i).const_mul _
    have hsec : Measurable (fun x : ℝ => φ (Z ω,x)) := hφ.comp (measurable_const.prodMk measurable_id)
    rw [← hGaussianDot (a (Z ω)), integral_map hm'.aemeasurable hsec.aestronglyMeasurable]
  let tL (k : ℕ) (C : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ) := LR C *ᵥ T.thetaM k
  have hmtL (k : ℕ) : Measurable (tL k) := hmVec hmLR measurable_const
  let a₂ (k : ℕ) (z : Z₁Space k) (ij : Fin (foldSize k) × Fin (T.p k)) :=
    wb k z.2 ij.1 * ((Real.sqrt (sampleSize k : ℝ) * T.biasFactor kappa k) * tL k z.1 ij.2)
  have hma₂ (k : ℕ) : Measurable (a₂ k) := measurable_pi_iff.mpr fun ij =>
    (measurable_pi_iff.mp ((hmWb k).comp measurable_snd) ij.1).mul
      ((measurable_pi_iff.mp ((hmtL k).comp measurable_fst) ij.2).const_mul _)
  let Δ₂ (k : ℕ) (ω : Ω) := dotProduct (a₂ k (Z₁ k ω)) (eb k ω)
  have hmΔ₂ (k : ℕ) : Measurable (Δ₂ k) := by
    exact (show Measurable (fun t : (Fin (foldSize k) × Fin (T.p k) → ℝ) ×
        (Fin (foldSize k) × Fin (T.p k) → ℝ) => dotProduct t.1 t.2) from
      Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp measurable_fst i).mul
        (measurable_pi_iff.mp measurable_snd i)).comp
      (((hma₂ k).comp (hmZ₁ k)).prodMk (hmeb k))
  let s₂ (k : ℕ) (z : Z₁Space k) := (dotProduct (a₂ k z) (a₂ k z)).toNNReal
  have hms₂ (k : ℕ) : Measurable (s₂ k) := by
    apply Measurable.real_toNNReal
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_iff.mp (hma₂ k) i).mul
      (measurable_pi_iff.mp (hma₂ k) i))
  have hVar₂Id (k : ℕ) (z : Z₁Space k) : (s₂ k z : ℝ) =
      (2 * (T.biasFactor kappa k)^2) * q k z.2 * dotProduct (tL k z.1) (tL k z.1) := by
    have h0 : 0 ≤ dotProduct (a₂ k z) (a₂ k z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    unfold s₂
    rw [Real.coe_toNNReal _ h0]
    have hs : (Real.sqrt (sampleSize k : ℝ) * T.biasFactor kappa k)^2 =
        (2 * (foldSize k : ℝ)) * (T.biasFactor kappa k)^2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sampleSize, Nat.cast_add]
      ring
    change (∑ ij, a₂ k z ij * a₂ k z ij) = _
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      enter [2, i, 2, j]
      change (wb k z.2 i * ((√(sampleSize k : ℝ) * T.biasFactor kappa k) * tL k z.1 j)) *
        (wb k z.2 i * ((√(sampleSize k : ℝ) * T.biasFactor kappa k) * tL k z.1 j))
      rw [show ∀ w s t : ℝ, w * (s * t) * (w * (s * t)) = w * w * (s ^ 2 * (t * t)) by intros; ring, hs]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    unfold q dotProduct
    ring
  let Df := deriv (fun x => f1 x c1) kappa
  let W := (1 - 2 * kappa * f1 kappa c1 - kappa ^ 2 * Df) * tM
  have hmtLS (k : ℕ) : Measurable (fun ω => dotProduct (tL k (S k ω)) (tL k (S k ω))) :=
    (hmDot (hmtL k) (hmtL k)).comp (hmS k)
  have hLExpansion (k : ℕ) (ω : Ω) : dotProduct (tL k (S k ω)) (tL k (S k ω)) =
      dotProduct (T.thetaM k) (T.thetaM k) -
      2 * kappa * dotProduct (T.thetaM k) (G k ω *ᵥ T.thetaM k) +
      kappa ^ 2 * dotProduct (T.thetaM k) ((G k ω)^2 *ᵥ T.thetaM k) := by
    let θ := T.thetaM k
    let B := G k ω
    have hb : Bᵀ = B := hGSymm k ω
    have hh : dotProduct (B *ᵥ θ) (B *ᵥ θ) = dotProduct θ (B^2 *ᵥ θ) := by
      rw [hDotTrans B (B *ᵥ θ) θ, hb, Matrix.mulVec_mulVec, pow_two]
      exact dotProduct_comm _ _
    change dotProduct (LR (S k ω) *ᵥ θ) (LR (S k ω) *ᵥ θ) = _
    change dotProduct ((1 - kappa • B) *ᵥ θ) ((1 - kappa • B) *ᵥ θ) =
      dotProduct θ θ - 2 * kappa * dotProduct θ (B *ᵥ θ) + kappa^2 * dotProduct θ (B^2 *ᵥ θ)
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, hh]
    rw [dotProduct_comm (B *ᵥ θ) θ]
    ring
  have hLProb : TendstoInMeasure μ (fun k ω => dotProduct (tL k (S k ω)) (tL k (S k ω)))
      atTop (fun _ => W) := by
    let q₁ k ω := dotProduct (T.thetaM k) (G k ω *ᵥ T.thetaM k) -
      f1 kappa c1 * dotProduct (T.thetaM k) (T.thetaM k)
    let q₂ k ω := dotProduct (T.thetaM k) ((G k ω)^2 *ᵥ T.thetaM k) -
      (-Df) * dotProduct (T.thetaM k) (T.thetaM k)
    have hm₁ (k : ℕ) : Measurable (q₁ k) := ((hmQuad hmRes _ _).sub measurable_const).comp (hmS k)
    have hmR₂ (k : ℕ) : Measurable (fun C : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ => (Res C) ^ 2) := by
      simp only [pow_two]
      exact hmMul hmRes hmRes
    have hm₂ (k : ℕ) : Measurable (q₂ k) :=
      ((hmQuad (hmR₂ k) (T.thetaM k) (T.thetaM k)).sub measurable_const).comp (hmS k)
    let F₂ : ℝ × ℝ → ℝ := fun z => -2 * kappa * z.1 + kappa^2 * z.2
    have hF₂ : Continuous F₂ := (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
    have h₁ := hProb₂ q₁ q₂ 0 0 hm₁ hm₂ hThetaG hThetaG2 F₂ hF₂
    let w := 1 - 2 * kappa * f1 kappa c1 - kappa ^ 2 * Df
    have ht := hProbConst _ W (hThetaLim.const_mul w)
    have h₂ := hProb₂ (fun k ω => F₂ (q₁ k ω, q₂ k ω))
      (fun k _ => w * dotProduct (T.thetaM k) (T.thetaM k)) (F₂ (0,0)) W
      (fun k => hF₂.measurable.comp ((hm₁ k).prodMk (hm₂ k))) (fun _ => measurable_const)
      h₁ ht (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    refine h₂.congr (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => ?_)
    · change F₂ (q₁ k ω, q₂ k ω) + w * dotProduct (T.thetaM k) (T.thetaM k) =
        dotProduct (tL k (S k ω)) (tL k (S k ω))
      rw [hLExpansion]
      dsimp only [F₂, q₁, q₂, w]
      ring
    · simp [F₂]
  let W₂ := 2 * ℓ ^ 2 * F * W
  have hW₂ : TendstoInMeasure μ (fun k ω => (s₂ k (Z₁ k ω) : ℝ)) atTop (fun _ => W₂) := by
    let d (k : ℕ) := 2 * (T.biasFactor kappa k)^2
    have hd : Tendsto d atTop (𝓝 (2 * ℓ ^ 2)) := (hBias.pow 2).const_mul 2
    have h₁ := hProb₂ (fun k _ => d k) (fun k ω => q k (T.Bb k ω)) (2 * ℓ^2) F
      (fun _ => measurable_const) (fun k => (hmq k).comp (hBb k)) (hProbConst _ _ hd) hqLim
      (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
    have h₂ := hProb₂ (fun k ω => d k * q k (T.Bb k ω))
      (fun k ω => dotProduct (tL k (S k ω)) (tL k (S k ω))) (2 * ℓ^2 * F) W
      (fun k => ((hmq k).comp (hBb k)).const_mul _) hmtLS h₁ hLProb
      (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
    refine h₂.congr (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    exact (hVar₂Id k (Z₁ k ω)).symm
  have hW₂Pos : 0 ≤ W₂ := hProbNonneg _ _ hW₂ (fun _ _ => NNReal.coe_nonneg _)
  let V₂ : NNReal := ⟨W₂, hW₂Pos⟩
  have hΔ₂₃Lim := conditional_gaussian_sum_c489ffe3 μ Z₁ Δ₂ s₂ (fun k z => Δ₃ k z.1)
    hmZ₁ hmΔ₂ hms₂ (fun k => (hmΔ₃ k).comp measurable_fst)
    (fun k φ hφ hC => hKernelScalar (hmZ₁ k) (hmeb k) (hZ₁eb k) (hebLaw k)
      (a₂ k) (hma₂ k) φ hφ hC) V₂ V₃ hW₂ hΔ₃Lim
  have hGaussianCols {n p : ℕ} (w : Fin n → ℝ) :
      Measure.map (fun (x : Fin n × Fin p → ℝ) j => dotProduct w (fun i => x (i,j)))
          (Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1)) =
        Measure.map (fun (x : Fin p → ℝ) j => Real.sqrt (dotProduct w w) * x j)
          (Measure.pi (fun _ : Fin p => gaussianReal 0 1)) := by
    let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let flat : (Fin p → Fin n → ℝ) → (Fin n × Fin p → ℝ) := fun x ij => x ij.2 ij.1
    have hmflat : Measurable flat := measurable_pi_iff.mpr fun ij =>
      measurable_pi_iff.mp (measurable_pi_iff.mp measurable_id ij.2) ij.1
    have hf : Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1) =
        Measure.map flat (Measure.pi (fun _ : Fin p => ν)) := by
      apply Measure.pi_eq
      intro s hs
      rw [Measure.map_apply hmflat (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
      have he : flat ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : Fin p =>
          Set.univ.pi (fun i : Fin n => s (i,j))) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun hx j i => hx (i,j), fun hx ij => hx ij.2 ij.1⟩
      rw [he, Measure.pi_pi]
      simp only [ν, Measure.pi_pi]
      rw [Fintype.prod_prod_type, Finset.prod_comm]
    have hm : Measurable (fun (x : Fin n × Fin p → ℝ) (j : Fin p) => dotProduct w (fun i => x (i,j))) :=
      measurable_pi_iff.mpr fun j => Finset.measurable_sum _ fun i _ =>
        (measurable_pi_iff.mp measurable_id (i,j)).const_mul _
    rw [hf, Measure.map_map hm hmflat]
    change Measure.map (fun (x : Fin p → Fin n → ℝ) j => dotProduct w (x j))
        (Measure.pi (fun _ : Fin p => ν)) = _
    have hmD : Measurable (fun x : Fin n → ℝ => dotProduct w x) := hmDot measurable_const measurable_id
    rw [Measure.pi_map_pi (fun _ => hmD.aemeasurable)]
    have hs : Measurable (fun x : ℝ => Real.sqrt (dotProduct w w) * x) := measurable_id.const_mul _
    rw [Measure.pi_map_pi (fun _ => hs.aemeasurable)]
    congr 1
    funext j
    rw [show Measure.map (fun x : Fin n → ℝ => dotProduct w x) ν =
      gaussianReal 0 (dotProduct w w).toNNReal from hGaussianDot w, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change ((dotProduct w w).toNNReal : ℝ) = Real.sqrt (dotProduct w w) ^ 2
    rw [Real.coe_toNNReal _ (hDotNonneg w), Real.sq_sqrt (hDotNonneg w)]
  let u (k : ℕ) (ω : Ω) := (Eb k ω)ᵀ *ᵥ wb k (T.Bb k ω)
  have hmu (k : ℕ) : Measurable (u k) := by
    have hm : Measurable (fun z : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ × (Fin (foldSize k) → ℝ) =>
      z.1ᵀ *ᵥ z.2) := hmVec (hmTr measurable_fst) measurable_snd
    exact hm.comp ((hEb k).prodMk ((hmWb k).comp (hBb k)))
  have hUCond (k : ℕ) (g : Z₁Space k → ℝ) (f : (Fin (T.p k) → ℝ) → ℝ)
      (hg : Measurable g) (hgB : ∃ C, ∀ z, |g z| ≤ C)
      (hf : Measurable f) (hfB : ∃ C, ∀ z, |f z| ≤ C) :
      (∫ ω, g (Z₁ k ω) * f (u k ω) ∂μ) =
        ∫ ω, g (Z₁ k ω) * (∫ x : Fin (T.p k) → ℝ,
          f (fun j => √(q k (T.Bb k ω) / (foldSize k : ℝ)) * x j)
            ∂Measure.pi (fun _ => gaussianReal 0 1)) ∂μ := by
    let F (z : Z₁Space k) (x : Fin (foldSize k) × Fin (T.p k) → ℝ) (j : Fin (T.p k)) :=
      dotProduct (wb k z.2) (fun i => x (i,j))
    have hm : Measurable (fun z : Z₁Space k × (Fin (foldSize k) × Fin (T.p k) → ℝ) => F z.1 z.2) := by
      refine measurable_pi_iff.mpr (fun j => ?_)
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_pi_iff.mp ((hmWb k).comp (measurable_snd.comp measurable_fst)) i).mul
          (measurable_pi_iff.mp measurable_snd (i,j))
    have hEq (ω : Ω) : F (Z₁ k ω) (eb k ω) = u k ω := by
      funext j
      exact dotProduct_comm _ _
    obtain ⟨Cg, hCg⟩ := hgB
    obtain ⟨Cf, hCf⟩ := hfB
    have he := hTestInd (hmZ₁ k) (hmeb k) (hZ₁eb k)
      (fun z : Z₁Space k × (Fin (foldSize k) × Fin (T.p k) → ℝ) => g z.1 * f (F z.1 z.2))
      ((hg.comp measurable_fst).mul (hf.comp hm)) (by
        refine ⟨Cg * Cf, fun z => ?_⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCg z.1) (hCf (F z.1 z.2)) (abs_nonneg _)
          ((abs_nonneg (g z.1)).trans (hCg z.1)))
    dsimp only at he
    rw [hebLaw k] at he
    simp only [hEq] at he
    rw [he]
    congr 1
    funext ω
    congr 1
    let w := wb k (T.Bb k ω)
    have hn : (foldSize k : ℝ) ≠ 0 := by exact_mod_cast (hnPos k).ne'
    have hq' : q k (T.Bb k ω) / (foldSize k : ℝ) = dotProduct w w := by
      change (foldSize k : ℝ) * dotProduct w w / (foldSize k : ℝ) = _
      field_simp
    rw [hq', integral_const_mul]
    congr 1
    have hm₁ : Measurable (F (Z₁ k ω)) := by
      refine measurable_pi_iff.mpr fun j => ?_
      change Measurable (fun x : Fin (foldSize k) × Fin (T.p k) → ℝ =>
        ∑ i, w i * x (i,j))
      exact Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp measurable_id (i,j)).const_mul _
    have hm₂ : Measurable (fun (x : Fin (T.p k) → ℝ) j => √(dotProduct w w) * x j) :=
      measurable_pi_iff.mpr fun j => (measurable_pi_iff.mp measurable_id j).const_mul _
    have hp := hGaussianCols w (p := T.p k)
    change Measure.map (F (Z₁ k ω)) (Measure.pi (fun _ => gaussianReal 0 1)) = _ at hp
    calc
      _ = ∫ y, f y ∂Measure.map (F (Z₁ k ω)) (Measure.pi (fun _ => gaussianReal 0 1)) :=
        (integral_map hm₁.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hp]; exact integral_map hm₂.aemeasurable hf.aestronglyMeasurable
  have hpBound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (T.p k : ℝ) / (foldSize k : ℝ) ≤ C := by
    refine ⟨c1 * (1 - c2) + 1, by linarith [mul_pos hc1.1 hscalePos], ?_⟩
    exact (hpNorm.eventually_lt_const (lt_add_one _)).mono fun _ hk => hk.le
  have hqTight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ k : ℕ in atTop, μ.real {ω | M < q k (T.Bb k ω)} < ε := by
    intro ε hε
    refine ⟨|F| + 1, by positivity, ?_⟩
    have hh := (tendstoInMeasure_iff_measureReal_norm.mp hqLim 1 zero_lt_one).eventually_lt_const hε
    filter_upwards [hh] with k hk
    refine lt_of_le_of_lt (measureReal_mono ?_) hk
    intro ω hω
    change |F| + 1 < q k (T.Bb k ω) at hω
    change 1 ≤ ‖q k (T.Bb k ω) - F‖
    rw [Real.norm_eq_abs]
    linarith [le_abs_self F, le_abs_self (q k (T.Bb k ω) - F)]
  let Vβ (k : ℕ) (ω : Ω) := dotProduct (T.betaA k) (K k ω *ᵥ T.betaA k)
  let Vβu (k : ℕ) (ω : Ω) := dotProduct (T.betaA k + u k ω) (K k ω *ᵥ (T.betaA k + u k ω))
  have hVConc : TendstoInMeasure μ
      (fun k ω => Vβu k ω - Vβ k ω - (q k (T.Bb k ω) / (foldSize k : ℝ)) * (K k ω).trace)
      atTop (fun _ => 0) := by
    exact outcome_quadratic_concentration_ef7b796f μ foldSize T.p Z₁
      (fun k z => q k z.2) (fun _ z => KR z.1) T.betaA u
      hnPos hnInf hpBound hmZ₁ (fun k => (hmq k).comp measurable_snd)
      (fun k => Eventually.of_forall fun ω => hqNonneg k (T.Bb k ω)) hqTight
      (fun _ => hmKR.comp measurable_fst) (fun k => Eventually.of_forall (hKSymm k))
      ⟨(4 * kappa)⁻¹, by positivity, fun k => Eventually.of_forall fun ω => hKBound (T.p k) (S k ω)
        (hCovPSD (T.residSize k) (P k (T.Ba k ω) * Ea k ω))⟩
      ⟨√(max Cβ 0), Real.sqrt_nonneg _, fun k => Real.sqrt_le_sqrt ((hβBound k).trans (le_max_left _ _))⟩
      hmu hUCond
  let Htrace (k : ℕ) (ω : Ω) := (K k ω).trace / (T.p k : ℝ)
  let hlimK := f2 kappa c1
  have hmHtrace (k : ℕ) : Measurable (Htrace k) :=
    ((hmTrace.comp hmKR).comp (hmS k)).div measurable_const
  have hTraceLim : TendstoInMeasure μ Htrace atTop (fun _ => hlimK) := by
    have hh := hProb₂ (fun k ω => Htrace k ω - hlimK) (fun _ _ => hlimK) 0 hlimK
      (fun k => (hmHtrace k).sub measurable_const) (fun _ => measurable_const)
      hKTrace (hProbConst _ _ tendsto_const_nhds) (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    simpa only [sub_add_cancel, zero_add] using hh
  have hmVβ (k : ℕ) : Measurable (Vβ k) := (hmQuad hmKR _ _).comp (hmS k)
  have hVβLim : TendstoInMeasure μ Vβ atTop (fun _ => hlimK * bA) := by
    let d (k : ℕ) := hlimK * dotProduct (T.betaA k) (T.betaA k)
    have hh := hProb₂ (fun k ω => Vβ k ω - d k) (fun k _ => d k) 0 (hlimK * bA)
      (fun k => (hmVβ k).sub measurable_const) (fun _ => measurable_const)
      hBetaK (hProbConst d _ (hBetaLim.const_mul hlimK)) (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    simpa only [sub_add_cancel, zero_add] using hh
  let Qtrace (k : ℕ) (ω : Ω) := (q k (T.Bb k ω) / (foldSize k : ℝ)) * (K k ω).trace
  have hmQtrace (k : ℕ) : Measurable (Qtrace k) :=
    (((hmq k).comp (hBb k)).div measurable_const).mul ((hmTrace.comp hmKR).comp (hmS k))
  let Hq := F * (c1 * (1 - c2)) * hlimK
  have hQtraceLim : TendstoInMeasure μ Qtrace atTop (fun _ => Hq) := by
    let ratio (k : ℕ) := (T.p k : ℝ) / (foldSize k : ℝ)
    have h₁ := hProb₂ (fun k ω => q k (T.Bb k ω)) (fun k _ => ratio k) F (c1 * (1 - c2))
      (fun k => (hmq k).comp (hBb k)) (fun _ => measurable_const) hqLim
      (hProbConst ratio _ hpNorm) (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
    have h₂ := hProb₂ (fun k ω => q k (T.Bb k ω) * ratio k) Htrace
      (F * (c1 * (1 - c2))) hlimK (fun k => ((hmq k).comp (hBb k)).mul measurable_const)
      hmHtrace h₁ hTraceLim (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    apply (tendstoInMeasure_iff_measureReal_norm.mp h₂ ε hε).congr'
    filter_upwards [hpEventually] with k hp
    congr 1
    ext ω
    have hp' : (T.p k : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have he : q k (T.Bb k ω) * ratio k * Htrace k ω = Qtrace k ω := by
      dsimp only [ratio, Htrace, Qtrace]
      field_simp [hp']
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, he]
  have hmVβu (k : ℕ) : Measurable (Vβu k) := by
    have hβu : Measurable (fun ω => T.betaA k + u k ω) := measurable_const.add (hmu k)
    let A (z : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ × (Fin (T.p k) → ℝ)) :=
      dotProduct z.2 (KR z.1 *ᵥ z.2)
    have hmA' : Measurable A := hmDot measurable_snd (hmVec (hmKR.comp measurable_fst) measurable_snd)
    exact hmA'.comp ((hmS k).prodMk hβu)
  have hVβuLim : TendstoInMeasure μ Vβu atTop (fun _ => hlimK * bA + Hq) := by
    have h₁ := hProb₂ Vβ Qtrace _ _ hmVβ hmQtrace hVβLim hQtraceLim
      (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    have h₂ := hProb₂ (fun k ω => Vβu k ω - Vβ k ω - Qtrace k ω) (fun k ω => Vβ k ω + Qtrace k ω)
      0 (hlimK * bA + Hq) (fun k => ((hmVβu k).sub (hmVβ k)).sub (hmQtrace k))
      (fun k => (hmVβ k).add (hmQtrace k)) hVConc h₁ (fun z => z.1 + z.2) (continuous_fst.add continuous_snd)
    refine h₂.congr (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => zero_add _)
    change Vβu k ω - Vβ k ω - Qtrace k ω + (Vβ k ω + Qtrace k ω) = Vβu k ω
    ring
  let Z₂Space (k : ℕ) := Matrix (Fin (sampleSize k)) (Fin (T.p k)) ℝ ×
    Matrix (Fin (sampleSize k)) (Fin (T.d k + 1)) ℝ
  let Z₂ (k : ℕ) (ω : Ω) : Z₂Space k := (T.E k ω, T.B k ω)
  have hmZ₂ (k : ℕ) : Measurable (Z₂ k) := (hmeas k).2.1.prodMk (hmeas k).1
  have hZ₂da (k : ℕ) : IndepFun (Z₂ k) (Da k) μ := by
    have hf : Measurable (fun x : Fin (sampleSize k) → ℝ => firstFold x) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_id (Fin.castAdd _ i)
    exact (hEDB k).symm.comp measurable_id hf
  let B₂a (k : ℕ) (z : Z₂Space k) : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ := firstFold z.2
  let B₂b (k : ℕ) (z : Z₂Space k) : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ := secondFold z.2
  let E₂a (k : ℕ) (z : Z₂Space k) : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ := firstFold z.1
  let E₂b (k : ℕ) (z : Z₂Space k) : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ := secondFold z.1
  have hmB₂a (k : ℕ) : Measurable (B₂a k) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_snd (Fin.castAdd _ i)
  have hmB₂b (k : ℕ) : Measurable (B₂b k) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_snd (Fin.natAdd _ i)
  have hmE₂a (k : ℕ) : Measurable (E₂a k) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_fst (Fin.castAdd _ i)
  have hmE₂b (k : ℕ) : Measurable (E₂b k) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mp measurable_fst (Fin.natAdd _ i)
  let X₂ (k : ℕ) (z : Z₂Space k) := P k (B₂a k z) * E₂a k z
  let C₂ (k : ℕ) (z : Z₂Space k) := Cov (T.residSize k) (X₂ k z)
  let β₂ (k : ℕ) (z : Z₂Space k) := T.betaA k + (E₂b k z)ᵀ *ᵥ wb k (B₂b k z)
  have hmX₂ (k : ℕ) : Measurable (X₂ k) := hmMul ((hmP k).comp (hmB₂a k)) (hmE₂a k)
  have hmC₂ (k : ℕ) : Measurable (C₂ k) := (hmCov _).comp (hmX₂ k)
  have hmβ₂ (k : ℕ) : Measurable (β₂ k) := measurable_const.add
    (hmVec (hmTr (hmE₂b k)) ((hmWb k).comp (hmB₂b k)))
  let R₂ (k : ℕ) := {z : Z₂Space k | (B₂a k z).rank = T.d k + 1 ∧ (B₂b k z).rank = T.d k + 1}
  have hmR₂ (k : ℕ) : MeasurableSet (R₂ k) :=
    ((hRankSet k).preimage (hmB₂a k)).inter ((hRankSet k).preimage (hmB₂b k))
  let d₁ (k : ℕ) := √(sampleSize k : ℝ) * T.biasFactor kappa k / (T.residSize k : ℝ)
  let a₁ (k : ℕ) (z : Z₂Space k) := if z ∈ R₂ k then
    d₁ k • (X₂ k z *ᵥ (Res (C₂ k z) *ᵥ β₂ k z)) else 0
  have hma₁ (k : ℕ) : Measurable (a₁ k) := Measurable.ite (hmR₂ k)
    ((hmVec (hmX₂ k) (hmVec (hmRes.comp (hmC₂ k)) (hmβ₂ k))).const_smul (d₁ k)) measurable_const
  let Δ₁ (k : ℕ) (ω : Ω) := dotProduct (a₁ k (Z₂ k ω)) (Da k ω)
  have hmΔ₁ (k : ℕ) : Measurable (Δ₁ k) := by
    have hm : Measurable (fun z : (Fin (foldSize k) → ℝ) × (Fin (foldSize k) → ℝ) => dotProduct z.1 z.2) :=
      hmDot measurable_fst measurable_snd
    exact hm.comp (((hma₁ k).comp (hmZ₂ k)).prodMk (hDa k))
  let s₁' (k : ℕ) (z : Z₂Space k) := (dotProduct (a₁ k z) (a₁ k z)).toNNReal
  have hms₁' (k : ℕ) : Measurable (s₁' k) := (hmDot (hma₁ k) (hma₁ k)).real_toNNReal
  let h₂₃ (k : ℕ) (z : Z₂Space k) :=
    dotProduct (a₂ k (C₂ k z, B₂b k z)) (fun ij => E₂b k z ij.1 ij.2) + Δ₃ k (C₂ k z)
  have hmh₂₃ (k : ℕ) : Measurable (h₂₃ k) := by
    have hme : Measurable (fun (z : Z₂Space k) (ij : Fin (foldSize k) × Fin (T.p k)) => E₂b k z ij.1 ij.2) :=
      measurable_pi_iff.mpr fun ij => measurable_pi_iff.mp (measurable_pi_iff.mp (hmE₂b k) ij.1) ij.2
    have hma := (hma₂ k).comp ((hmC₂ k).prodMk (hmB₂b k))
    have hmd : Measurable (fun (z : Z₂Space k) =>
        dotProduct (a₂ k (C₂ k z, B₂b k z)) (fun ij => E₂b k z ij.1 ij.2)) := by
      change Measurable (fun (z : Z₂Space k) => ∑ ij, a₂ k (C₂ k z, B₂b k z) ij * E₂b k z ij.1 ij.2)
      exact Finset.measurable_sum _ fun ij _ => (measurable_pi_iff.mp hma ij).mul (measurable_pi_iff.mp hme ij)
    exact hmd.add ((hmΔ₃ k).comp (hmC₂ k))
  have h₂₃Lim : ConvergesInLaw μ (fun k ω => h₂₃ k (Z₂ k ω)) ⟨gaussianReal 0 (V₂ + V₃), inferInstance⟩ :=
    hΔ₂₃Lim
  have hVar₁Aux (k : ℕ) (ω : Ω) :
      dotProduct (X₂ k (Z₂ k ω) *ᵥ (G k ω *ᵥ β₂ k (Z₂ k ω)))
        (X₂ k (Z₂ k ω) *ᵥ (G k ω *ᵥ β₂ k (Z₂ k ω))) = (T.residSize k : ℝ) * Vβu k ω := by
    let X := X₂ k (Z₂ k ω)
    let v := β₂ k (Z₂ k ω)
    let r : ℝ := T.residSize k
    have hr : r ≠ 0 := by
      dsimp only [r]
      exact_mod_cast (hrPos k).ne'
    have hX : Xᵀ * X = r • S k ω := by
      change Xᵀ * X = r • (r⁻¹ • (Xᵀ * X))
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    change dotProduct (X *ᵥ (G k ω *ᵥ v)) (X *ᵥ (G k ω *ᵥ v)) =
      r * dotProduct v (K k ω *ᵥ v)
    rw [hDotTrans X (X *ᵥ (G k ω *ᵥ v)) (G k ω *ᵥ v),
      dotProduct_comm (Xᵀ *ᵥ (X *ᵥ (G k ω *ᵥ v))) (G k ω *ᵥ v),
      ← hGSymm k ω, ← hDotTrans (G k ω), hGSymm,
      Matrix.mulVec_mulVec (G k ω *ᵥ v) Xᵀ X,
      hX, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp only [K, ← Matrix.mulVec_mulVec]
  let dV (k : ℕ) := (sampleSize k : ℝ) / (T.residSize k : ℝ) * (T.biasFactor kappa k)^2
  have hVar₁Id (k : ℕ) (ω : Ω) (h : ω ∈ R k) :
      (s₁' k (Z₂ k ω) : ℝ) = dV k * Vβu k ω := by
    have hh : Z₂ k ω ∈ R₂ k := h
    dsimp only [s₁', a₁]
    rw [if_pos hh, Real.coe_toNNReal _ (hDotNonneg _), smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    change d₁ k * (d₁ k * dotProduct (X₂ k (Z₂ k ω) *ᵥ (G k ω *ᵥ β₂ k (Z₂ k ω)))
      (X₂ k (Z₂ k ω) *ᵥ (G k ω *ᵥ β₂ k (Z₂ k ω)))) = _
    rw [hVar₁Aux]
    have hr : (T.residSize k : ℝ) ≠ 0 := by exact_mod_cast (hrPos k).ne'
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (sampleSize k))
    dsimp only [d₁, dV]
    field_simp [hr]
    linear_combination ((T.biasFactor kappa k)^2 * Vβu k ω) * hs
  let Vout := (2 * (1 - c2)⁻¹) * ℓ^2 * (hlimK * bA + Hq)
  have hdV : Tendsto dV atTop (𝓝 (2 * (1 - c2)⁻¹ * ℓ^2)) := by
    refine ((hinvRatio.const_mul 2).mul (hBias.pow 2)).congr' ?_
    filter_upwards [] with k
    simp only [dV, sampleSize, Nat.cast_add]
    ring
  have hVar₁ : TendstoInMeasure μ (fun k ω => (s₁' k (Z₂ k ω) : ℝ)) atTop (fun _ => Vout) := by
    have hh := hProb₂ (fun k _ => dV k) Vβu _ _ (fun _ => measurable_const) hmVβu
      (hProbConst dV _ hdV) hVβuLim (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using (tendstoInMeasure_iff_measureReal_norm.mp hh ε hε).add hRBad)
      (fun _ => measureReal_nonneg) ?_
    intro k
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases h : ω ∈ R k
    · exact Or.inl (by simpa only [Set.mem_setOf_eq, hVar₁Id k ω h] using hω)
    · exact Or.inr h
  have hVoutNonneg : 0 ≤ Vout := hProbNonneg _ _ hVar₁ (fun _ _ => NNReal.coe_nonneg _)
  let V₁ : NNReal := ⟨Vout, hVoutNonneg⟩
  have hSumLaw := conditional_gaussian_sum_c489ffe3 μ Z₂ Δ₁ s₁' h₂₃
    hmZ₂ hmΔ₁ hms₁' hmh₂₃ (fun k φ hφ hC =>
      hKernelScalar (hmZ₂ k) (hDa k) (hZ₂da k) (hDaLaw k) (a₁ k) (hma₁ k) φ hφ hC)
    V₁ (V₂ + V₃) hVar₁ h₂₃Lim
  have hVarSum : V₁ + (V₂ + V₃) = (2 * Mediation31.variance kappa c1 c2 F bA tM g).toNNReal := by
    have he : ((V₁ + (V₂ + V₃) : NNReal) : ℝ) = 2 * Mediation31.variance kappa c1 c2 F bA tM g := by
      change Vout + (W₂ + (V₃ : ℝ)) = _
      rw [hV₃]
      dsimp only [Vout, Hq, hlimK, W₂, W, Df, Mediation31.variance, v₀, ℓ]
      rw [inv_pow]
      field_simp [hc1.1.ne', hscalePos.ne', hCenter.2.2.1.2.2]
      ring
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (he ▸ NNReal.coe_nonneg _)]
    exact he
  rw [hVarSum] at hSumLaw
  have hΔ₂Id (k : ℕ) (ω : Ω) : Δ₂ k ω =
      (√(sampleSize k : ℝ) * T.biasFactor kappa k) * dotProduct (u k ω) (tL k (S k ω)) := by
    let c := √(sampleSize k : ℝ) * T.biasFactor kappa k
    let w := wb k (T.Bb k ω)
    let v := tL k (S k ω)
    let E := Eb k ω
    change (∑ ij : Fin (foldSize k) × Fin (T.p k), w ij.1 * (c * v ij.2) * E ij.1 ij.2) =
      c * ∑ j, (∑ i, E i j * w i) * v j
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let Est (k : ℕ) (ω : Ω) := √(sampleSize k : ℝ) * (T.hatGamma kappa k ω - T.gamma k)
  have hEstEq (k : ℕ) : ∀ᵐ ω ∂μ, ω ∈ R k → Est k ω = Δ₁ k ω + h₂₃ k (Z₂ k ω) := by
    filter_upwards [hmodel k] with ω hmod hgood
    have hfull : T.fullRank k ω := hgood
    let Ba := T.Ba k ω
    let Bb := T.Bb k ω
    let Ma : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ := firstFold (T.M k ω)
    let Mb : Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ := secondFold (T.M k ω)
    let Ya := firstFold (T.Y k ω)
    let P' := P k Ba
    let X := P' * Ea k ω
    let r : ℝ := T.residSize k
    let θ := T.thetaM k
    let C := S k ω
    let Iₚ : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ := 1
    have haM : Ma = Ba * (T.rho k)ᵀ + Ea k ω := congrArg (firstFold (k := k)) hmod.1
    have hbM : Mb = Bb * (T.rho k)ᵀ + Eb k ω := congrArg (secondFold (k := k)) hmod.1
    have haY : Ya = Ma *ᵥ θ + Ba *ᵥ T.thetaB k + Da k ω := congrArg (firstFold (k := k)) hmod.2
    have hr : r ≠ 0 := by
      dsimp only [r]
      exact_mod_cast (hrPos k).ne'
    have hPS : P'ᵀ = P' := hPSymm k Ba
    have hPB : P' * Ba = 0 := hPZero k Ba hfull.1
    have hPP : P' * P' = P' := hPIdem k Ba hfull.1
    have hPM : P' * Ma = X := by
      rw [haM, Matrix.mul_add, ← Matrix.mul_assoc, hPB, Matrix.zero_mul, zero_add]
    have hMP : Maᵀ * P' = Xᵀ := by
      simpa only [Matrix.transpose_mul, hPS] using congrArg Matrix.transpose hPM
    have hPX : P' * X = X := by
      change P' * (P' * Ea k ω) = _
      rw [← Matrix.mul_assoc, hPP]
    have hXX : Xᵀ * X = r • C := by
      change Xᵀ * X = r • (r⁻¹ • (Xᵀ * X))
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    have hGramA : Maᵀ * P' * Ma = r • C := by
      calc
        _ = (P' * Ma)ᵀ * (P' * Ma) := by
          rw [Matrix.transpose_mul, hPS, Matrix.mul_assoc Maᵀ P' (P' * Ma),
            ← Matrix.mul_assoc P' P' Ma, hPP, ← Matrix.mul_assoc]
        _ = _ := by rw [hPM, hXX]
    have hCross : (Maᵀ * P') * Ba = 0 := by rw [Matrix.mul_assoc, hPB, Matrix.mul_zero]
    have hScore : (Maᵀ * P') *ᵥ Ya = (r • C) *ᵥ θ + Xᵀ *ᵥ Da k ω := by
      rw [haY, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hGramA, hCross, Matrix.zero_mulVec, add_zero, hMP]
    have hInv : (Maᵀ * P' * Ma + T.lambda1 kappa k • Iₚ)⁻¹ = r⁻¹ • G k ω := by
      rw [hGramA]
      change (r • C + (kappa * r) • Iₚ)⁻¹ = r⁻¹ • (C + kappa • Iₚ)⁻¹
      rw [mul_comm kappa r, ← smul_smul, ← smul_add]
      exact hInvSmul (C + kappa • Iₚ) r hr (hResUnit C (hCovPSD _ X))
    have hGS : G k ω * C = LR C := by
      have hh := Matrix.nonsing_inv_mul (C + kappa • Iₚ) (hResUnit C (hCovPSD _ X))
      have hh' : G k ω * C + kappa • G k ω = Iₚ := calc
        _ = G k ω * (C + kappa • Iₚ) := by
          rw [Matrix.mul_add, Matrix.mul_smul (G k ω) kappa Iₚ]
          change _ = G k ω * C + kappa • (G k ω * 1)
          rw [mul_one]
        _ = _ := hh
      exact eq_sub_of_add_eq hh'
    let noise := r⁻¹ • (G k ω *ᵥ (Xᵀ *ᵥ Da k ω))
    have hTheta : T.hatThetaM kappa k ω = T.biasFactor kappa k • (tL k C + noise) := by
      unfold Mediation31.Array.hatThetaM
      rw [if_pos hfull]
      change T.biasFactor kappa k • ((Maᵀ * P' * Ma + T.lambda1 kappa k • Iₚ)⁻¹ *ᵥ
        ((Maᵀ * P') *ᵥ Ya)) = _
      have hsignal : (r⁻¹ • G k ω) *ᵥ ((r • C) *ᵥ θ) = tL k C := by
        rw [Matrix.smul_mulVec r⁻¹ (G k ω), Matrix.smul_mulVec r C,
          Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hr, one_smul, Matrix.mulVec_mulVec, hGS]
      have hnoise : (r⁻¹ • G k ω) *ᵥ (Xᵀ *ᵥ Da k ω) = noise := Matrix.smul_mulVec _ _ _
      rw [hInv, hScore, Matrix.mulVec_add, hsignal, hnoise]
    let Q := Bbᵀ * Bb
    have hQu : IsUnit Q.det := (hRectDet Bb).mp hfull.2
    have hQsym : (Q⁻¹)ᵀ = Q⁻¹ := by simp [Q, Matrix.transpose_nonsing_inv, Matrix.transpose_mul]
    have hOLS : Q⁻¹ * Bbᵀ * Mb = (T.rho k)ᵀ + Q⁻¹ * Bbᵀ * Eb k ω := by
      rw [hbM, Matrix.mul_add, ← Matrix.mul_assoc (Q⁻¹ * Bbᵀ) Bb,
        Matrix.mul_assoc Q⁻¹ Bbᵀ Bb]
      change Q⁻¹ * Q * (T.rho k)ᵀ + _ = _
      rw [Matrix.nonsing_inv_mul Q hQu, Matrix.one_mul]
    have huRow : u k ω = (Q⁻¹ * Bbᵀ * Eb k ω) 0 := by
      let e : Fin (T.d k + 1) → ℝ := Pi.single 0 1
      change (Eb k ω)ᵀ *ᵥ ((Bb * Q⁻¹) *ᵥ e) = _
      have ht : (Q⁻¹ * Bbᵀ * Eb k ω)ᵀ = (Eb k ω)ᵀ * (Bb * Q⁻¹) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQsym]
      rw [Matrix.mulVec_mulVec, ← ht, Matrix.mulVec_single_one]
      rfl
    have hBeta : T.hatBetaA k ω = T.betaA k + u k ω := by
      unfold Mediation31.Array.hatBetaA
      rw [if_pos hfull]
      change (Q⁻¹ * Bbᵀ * Mb) 0 = _
      rw [hOLS, huRow]
      rfl
    have hΔ₁Id : Δ₁ k ω = (√(sampleSize k : ℝ) * T.biasFactor kappa k) *
        dotProduct (T.betaA k + u k ω) noise := by
      have hh : Z₂ k ω ∈ R₂ k := hgood
      dsimp only [Δ₁, a₁]
      rw [if_pos hh]
      let v := T.betaA k + u k ω
      change dotProduct (d₁ k • (X *ᵥ (G k ω *ᵥ v))) (Da k ω) = _
      have ht : dotProduct (X *ᵥ (G k ω *ᵥ v)) (Da k ω) =
          dotProduct v (G k ω *ᵥ (Xᵀ *ᵥ Da k ω)) := by
        rw [dotProduct_comm _ (Da k ω), hDotTrans X, hDotTrans (G k ω), hGSymm, dotProduct_comm]
      rw [smul_dotProduct, smul_eq_mul, ht]
      dsimp only [noise, d₁]
      rw [dotProduct_smul, smul_eq_mul]
      ring
    change Est k ω = Δ₁ k ω + (Δ₂ k ω + Δ₃ k C)
    dsimp only [Est, Mediation31.Array.hatGamma, Δ₃]
    rw [hBeta, hTheta, hΔ₁Id, hΔ₂Id, dotProduct_smul, smul_eq_mul, dotProduct_add, add_dotProduct]
    change _ = _ + (_ + √(sampleSize k : ℝ) *
      (T.biasFactor kappa k * dotProduct (T.betaA k) (tL k C) - T.gamma k))
    ring
  have hmEst (k : ℕ) : Measurable (Est k) := by
    let βraw (z : Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ ×
        Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ) := ((z.1ᵀ * z.1)⁻¹ * z.1ᵀ * z.2) 0
    have hmβraw : Measurable βraw := measurable_pi_iff.mp
      (hmMul (hmMul (hmInv (hmMul (hmTr measurable_fst) measurable_fst))
        (hmTr measurable_fst)) measurable_snd) 0
    have hmBetaHat : Measurable (T.hatBetaA k) := by
      let f : Ω → Fin (T.p k) → ℝ := fun ω => βraw (T.Bb k ω, secondFold (T.M k ω))
      have hf : Measurable f := hmβraw.comp ((hBb k).prodMk (hMb k))
      have he : T.hatBetaA k = (fun ω => if T.fullRank k ω then f ω else 0) := by
        funext ω
        simp only [Mediation31.Array.hatBetaA, f, βraw]
      rw [he]
      exact Measurable.ite (hGoodMeas k) hf measurable_const
    let U := Matrix (Fin (foldSize k)) (Fin (T.d k + 1)) ℝ ×
      Matrix (Fin (foldSize k)) (Fin (T.p k)) ℝ × (Fin (foldSize k) → ℝ)
    let A (z : U) := z.2.1ᵀ * P k z.1
    have hmA : Measurable A := hmMul (hmTr (measurable_fst.comp measurable_snd)) ((hmP k).comp measurable_fst)
    let J (z : U) := (A z * z.2.1 + T.lambda1 kappa k • (1 : Matrix (Fin (T.p k)) (Fin (T.p k)) ℝ))⁻¹
    have hmJ : Measurable J := hmInv ((hmMul hmA (measurable_fst.comp measurable_snd)).add measurable_const)
    let θraw (z : U) := T.biasFactor kappa k • (J z *ᵥ (A z *ᵥ z.2.2))
    have hmθraw : Measurable θraw :=
      (hmVec hmJ (hmVec hmA (measurable_snd.comp measurable_snd))).const_smul (T.biasFactor kappa k)
    have hmThetaHat : Measurable (T.hatThetaM kappa k) := by
      let f : Ω → Fin (T.p k) → ℝ := fun ω => θraw (T.Ba k ω, firstFold (T.M k ω), firstFold (T.Y k ω))
      have hf : Measurable f := hmθraw.comp ((hBa k).prodMk ((hMa k).prodMk (hYa k)))
      have he : T.hatThetaM kappa k = (fun ω => if T.fullRank k ω then f ω else 0) := by
        funext ω
        simp only [Mediation31.Array.hatThetaM, f, θraw, J, A, P]
      rw [he]
      exact Measurable.ite (hGoodMeas k) hf measurable_const
    have hmDP : Measurable (fun z : (Fin (T.p k) → ℝ) × (Fin (T.p k) → ℝ) => dotProduct z.1 z.2) :=
      hmDot measurable_fst measurable_snd
    exact ((hmDP.comp (hmBetaHat.prodMk hmThetaHat)).sub measurable_const).const_mul _
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (2 * Mediation31.variance kappa c1 c2 F bA tM g).toNNReal, inferInstance⟩
  change ConvergesInLaw μ Est ν
  obtain ⟨hmY, hlY⟩ := hSumLaw
  let M : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  refine ⟨fun k => (hmEst k).aemeasurable, tendsto_of_forall_isClosed_limsup_le' (fun C hC => ?_)⟩
  have hBad' : Tendsto (fun k => μ (R k)ᶜ) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      using ENNReal.tendsto_ofReal hRBad
  let Y (k : ℕ) (ω : Ω) := Δ₁ k ω + h₂₃ k (Z₂ k ω)
  have hmY' (k : ℕ) : Measurable (Y k) := (hmΔ₁ k).add ((hmh₂₃ k).comp (hmZ₂ k))
  have hcomp (k : ℕ) : μ {ω | Est k ω ∈ C} ≤ μ {ω | Y k ω ∈ C} + μ (R k)ᶜ := by
    refine (measure_mono_ae (t := {ω | Y k ω ∈ C} ∪ (R k)ᶜ) ?_).trans (measure_union_le _ _)
    filter_upwards [hEstEq k] with ω hEq hω
    change Est k ω ∈ C at hω
    by_cases h : ω ∈ R k
    · left
      change Y k ω ∈ C
      rw [← (show Est k ω = Y k ω from hEq h)]
      exact hω
    · exact Or.inr h
  have hma (k : ℕ) : ((M.map (hmEst k).aemeasurable : ProbabilityMeasure ℝ) : Measure ℝ) C =
      μ {ω | Est k ω ∈ C} := Measure.map_apply (hmEst k) hC.measurableSet
  have hmb (k : ℕ) : ((M.map (hmY k) : ProbabilityMeasure ℝ) : Measure ℝ) C =
      μ {ω | Y k ω ∈ C} := Measure.map_apply (hmY' k) hC.measurableSet
  change limsup (fun k => ((M.map (hmEst k).aemeasurable : ProbabilityMeasure ℝ) : Measure ℝ) C) atTop ≤
    (ν : Measure ℝ) C
  simp only [hma]
  calc
    _ ≤ limsup ((fun k => μ {ω | Y k ω ∈ C}) + (fun k => μ (R k)ᶜ)) atTop :=
      limsup_le_limsup (Eventually.of_forall hcomp)
    _ = limsup (fun k => μ {ω | Y k ω ∈ C}) atTop := ENNReal.limsup_add_of_right_tendsto_zero hBad' _
    _ ≤ (ν : Measure ℝ) C := by
      have hl : Tendsto (fun k => M.map (hmY k)) atTop (𝓝 ν) := hlY
      have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hC
      change limsup (fun k => ((M.map (hmY k) : ProbabilityMeasure ℝ) : Measure ℝ) C) atTop ≤
        (ν : Measure ℝ) C at hh
      simpa only [hmb] using hh
  /- @proof-region region.root.49635500990f end -/

end Statlib.Imported

