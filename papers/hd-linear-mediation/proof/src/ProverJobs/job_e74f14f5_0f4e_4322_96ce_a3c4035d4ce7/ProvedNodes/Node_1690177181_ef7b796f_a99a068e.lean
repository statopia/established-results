import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_4672167_1d51c8d3_0d6c5c99
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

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

set_option autoImplicit false in
theorem outcome_quadratic_concentration_ef7b796f : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    {S : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (S k)]
    (Z : (k : ℕ) → Ω → S k)
    (q : (k : ℕ) → S k → ℝ)
    (K : (k : ℕ) → S k → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (beta : (k : ℕ) → Fin (p k) → ℝ)
    (u : (k : ℕ) → Ω → Fin (p k) → ℝ)
    (hnPos : ∀ k : ℕ, 1 ≤ n k)
    (hnInf : Tendsto n atTop atTop)
    (hpBound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (p k : ℝ) / (n k : ℝ) ≤ C)
    (hZMeas : ∀ k : ℕ, Measurable (Z k))
    (hqMeas : ∀ k : ℕ, Measurable (q k))
    (hqNonneg : ∀ k : ℕ, ∀ᵐ ω ∂μ, 0 ≤ q k (Z k ω))
    (hqTight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ k : ℕ in atTop, μ.real {ω : Ω | M < q k (Z k ω)} < ε)
    (hKMeas : ∀ k : ℕ, Measurable (K k))
    (hKSymm : ∀ k : ℕ, ∀ᵐ ω ∂μ, (K k (Z k ω)).IsSymm)
    (hKBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ,
      ‖Matrix.toEuclideanCLM (n := Fin (p k)) (𝕜 := ℝ) (K k (Z k ω))‖ ≤ C)
    (hBetaBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Real.sqrt (dotProduct (beta k) (beta k)) ≤ C)
    (huMeas : ∀ k : ℕ, Measurable (u k))
    (hCondLaw : ∀ (k : ℕ) (g : S k → ℝ) (f : (Fin (p k) → ℝ) → ℝ),
      Measurable g → (∃ C : ℝ, ∀ z : S k, |g z| ≤ C) →
      Measurable f → (∃ C : ℝ, ∀ v : Fin (p k) → ℝ, |f v| ≤ C) →
      (∫ ω, g (Z k ω) * f (u k ω) ∂μ) =
        ∫ ω, g (Z k ω) *
          (∫ x : Fin (p k) → ℝ,
            f (fun i : Fin (p k) => Real.sqrt (q k (Z k ω) / (n k : ℝ)) * x i)
              ∂(Measure.pi (fun _ : Fin (p k) => gaussianReal 0 1))) ∂μ),
    TendstoInMeasure μ
      (fun (k : ℕ) (ω : Ω) =>
        let A := K k (Z k ω)
        let v := beta k + u k ω
        dotProduct v (A *ᵥ v) - dotProduct (beta k) (A *ᵥ beta k) -
          (q k (Z k ω) / (n k : ℝ)) * A.trace)
      atTop (fun _ : Ω => (0 : ℝ)) := by
  /- @proof-region region.target-node.session.1dfcaee7b047edd3 begin -/
  classical
  intro Ω _ μ _ n p S _ Z q K beta u hnPos hnInf hpBound hZMeas hqMeas hqNonneg
    hqTight hKMeas hKSymm hKBound hBetaBound huMeas hCondLaw
  let γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let s (k : ℕ) (z : S k) := q k z / (n k : ℝ)
  let F (k : ℕ) (z : S k) (v : Fin (p k) → ℝ) :=
    dotProduct (beta k + v) (K k z *ᵥ (beta k + v)) -
      dotProduct (beta k) (K k z *ᵥ beta k) - s k z * (K k z).trace
  have hsMeas (k : ℕ) : Measurable (s k) := (hqMeas k).div_const _
  have hnReal (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast (hnPos k)
  let T (k : ℕ) (a : S k × (Fin (p k) → ℝ)) : Fin (p k) → ℝ :=
    fun i => Real.sqrt (s k a.1) * a.2 i
  have hT (k : ℕ) : Measurable (T k) := by
    apply measurable_pi_lambda
    intro i
    exact ((hsMeas k).comp measurable_fst).sqrt.mul ((measurable_pi_apply i).comp measurable_snd)
  have hF (k : ℕ) : Measurable (fun a : S k × (Fin (p k) → ℝ) => F k a.1 a.2) := by
    have hA (i j : Fin (p k)) : Measurable (fun a : S k × (Fin (p k) → ℝ) => K k a.1 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((hKMeas k).comp measurable_fst))
    have hpoly (v : (S k × (Fin (p k) → ℝ)) → Fin (p k) → ℝ)
        (hv : ∀ i, Measurable (fun a => v a i)) :
        Measurable (fun a => dotProduct (v a) (K k a.1 *ᵥ v a)) := by
      unfold dotProduct Matrix.mulVec
      exact Finset.measurable_sum _ (fun i _ => (hv i).mul
        (Finset.measurable_sum _ (fun j _ => (hA i j).mul (hv j))))
    exact ((hpoly _ (fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd))).sub
      (hpoly (fun _ => beta k) (fun _ => measurable_const))).sub
        (((hsMeas k).comp measurable_fst).mul
          (Finset.measurable_sum _ (fun i _ => hA i i)))
  have hJoint (k : ℕ) (M δ : ℝ) :
      μ {ω | q k (Z k ω) ≤ M ∧ δ ≤ |F k (Z k ω) (u k ω)|} =
        ∫⁻ ω, γ (p k) {x | q k (Z k ω) ≤ M ∧ δ ≤ |F k (Z k ω) (T k (Z k ω, x))|} ∂μ := by
    let B : Set (S k × (Fin (p k) → ℝ)) := {a | q k a.1 ≤ M ∧ δ ≤ |F k a.1 a.2|}
    have hB : MeasurableSet B :=
      (measurableSet_le ((hqMeas k).comp measurable_fst) measurable_const).inter
        (measurableSet_le measurable_const (hF k).abs)
    exact joint_law_of_separated_tests_1d51c8d3 μ (γ (p k)) (Z k) (u k) (T k)
      (hZMeas k) (huMeas k) (hT k) (fun g f hg hf bg bf => hCondLaw k g f hg bg hf bf) B hB
  obtain ⟨P, hP, hp⟩ := hpBound
  obtain ⟨A₀, hA₀, hAop⟩ := hKBound
  obtain ⟨B₀, hB₀, hBnorm⟩ := hBetaBound
  let Γ : Measure ((d : ℕ) → Fin d → ℝ) := Measure.infinitePi γ
  have hEval (d : ℕ) : MeasurePreserving (Function.eval d) Γ (γ d) :=
    measurePreserving_eval_infinitePi γ d
  have hCoord (d : ℕ) (i : Fin d) :
      MeasurePreserving (Function.eval i) (γ d) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have hMom (d : ℕ) (i : Fin d) (m : ℕ) (r : ENNReal) (hr : r ≠ ⊤) :
      MemLp (fun x : Fin d → ℝ => (x i) ^ m) r (γ d) :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal m r hr).comp_measurePreserving
      (hCoord d i)
  have hCoordInt (d : ℕ) (i : Fin d) (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f (x i) ∂γ d) = ∫ t, f t ∂gaussianReal 0 1 := by
    rw [← (hCoord d i).map_eq]
    exact (integral_map (hCoord d i).measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hMean (d : ℕ) (i : Fin d) : (∫ x, x i ∂γ d) = 0 := by
    simpa only using (hCoordInt d i id measurable_id).trans integral_id_gaussianReal
  have hVar (d : ℕ) (i : Fin d) : (∫ x, (x i) ^ 2 ∂γ d) = 1 := by
    rw [hCoordInt d i (fun t => t ^ 2) (measurable_id.pow_const 2)]
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (show AEMeasurable (fun t : ℝ => t) (gaussianReal 0 1) from
      measurable_id.aemeasurable), integral_id_gaussianReal] at h
    simpa using h
  have hIndep (d : ℕ) : iIndepFun (fun (i : Fin d) (x : Fin d → ℝ) => x i) (γ d) :=
    iIndepFun_pi (X := fun _ : Fin d => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)
  have hLinear (d : ℕ) (v : Fin d → ℝ) :
      Integrable (fun x => (dotProduct v x) ^ 2) (γ d) ∧
        (∫ x, (dotProduct v x) ^ 2 ∂γ d) = dotProduct v v := by
    have hL (i : Fin d) : MemLp (fun x : Fin d → ℝ => x i) 2 (γ d) := by
      simpa only [pow_one] using hMom d i 1 2 (by simp)
    have hProd (i j : Fin d) : Integrable (fun x : Fin d → ℝ => x i * x j) (γ d) :=
      (hL i).integrable_mul (hL j)
    have hIJ (i j : Fin d) : (∫ x, x i * x j ∂γ d) = if i = j then 1 else 0 := by
      split_ifs with hij
      · subst j
        simpa only [pow_two] using hVar d i
      · calc
          _ = (∫ x, x i ∂γ d) * (∫ x, x j ∂γ d) :=
            ((hIndep d).indepFun hij).integral_mul_eq_mul_integral
              (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
          _ = 0 := by rw [hMean, zero_mul]
    have hi (i j : Fin d) :
        Integrable (fun x : Fin d → ℝ => (v i * v j) * (x i * x j)) (γ d) :=
      (hProd i j).const_mul _
    have he : (fun x : Fin d → ℝ => (dotProduct v x) ^ 2) =
        fun x => ∑ i, ∑ j, (v i * v j) * (x i * x j) := by
      funext x
      simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    refine ⟨integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j)), ?_⟩
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp [integral_const_mul, hIJ, mul_ite]
  let Q (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :=
    dotProduct x (A *ᵥ x) - A.trace
  have hQInt (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (fun x => |Q d A x| ^ 4) (γ d) := by
    letI : (8 : ENNReal).HolderTriple 8 4 := by
      constructor
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_inv]
      norm_num
    have hx (i : Fin d) : MemLp (fun x : Fin d → ℝ => x i) 8 (γ d) := by
      simpa only [pow_one] using hMom d i 1 8 (by simp)
    have hh (i j : Fin d) : MemLp (fun x : Fin d → ℝ => x i * (A i j * x j)) 4 (γ d) :=
      ((hx j).const_mul (A i j)).mul (hx i)
    have hq : MemLp (Q d A) 4 (γ d) := by
      have hsum := memLp_finset_sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
        memLp_finset_sum Finset.univ (fun j (_ : j ∈ Finset.univ) => hh i j))
      simpa only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum] using
        hsum.sub (memLp_const A.trace)
    simpa only [Nat.cast_ofNat, Real.norm_eq_abs] using
      (MeasureTheory.MemLp.integrable_norm_pow' (p := 4) (by simpa using hq))
  let ν₈ : ℝ := ∫ t : ℝ, |t| ^ 8 ∂gaussianReal 0 1
  obtain ⟨D, hD, hD1⟩ :=
    (ext_lemma_d_1_adapting_bai_and_silverstein_spectral_6515c10a
      (Ω := (d : ℕ) → Fin d → ℝ)).2.1 ν₈
  have hQ4 (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
      (hA : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ≤ 1) :
      (∫ x, |Q d A x| ^ 4 ∂γ d) ≤ D * (d : ℝ) ^ 2 := by
    let X : ((d : ℕ) → Fin d → ℝ) → (Fin d → ℝ) := Function.eval d
    have hm := (hEval d).measurable
    have hmi (i : Fin d) := (measurable_pi_apply i).comp hm
    have hLift (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) :
        (∫ w, f (X w) ∂Γ) = ∫ x, f x ∂γ d := by
      rw [← (hEval d).map_eq]
      exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
    have hi : iIndepFun (fun (i : Fin d) w => X w i) Γ := by
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmi i).aemeasurable)).2
      change Measure.map X Γ = Measure.pi (fun i : Fin d => Measure.map ((Function.eval i) ∘ X) Γ)
      rw [(hEval d).map_eq]
      change Measure.pi (fun _ : Fin d => gaussianReal 0 1) = _
      apply congrArg Measure.pi
      funext i
      exact ((hCoord d i).comp (hEval d)).map_eq.symm
    have hstd (i : Fin d) :
        Integrable (fun w => X w i) Γ ∧ (∫ w, X w i ∂Γ) = 0 ∧
        Integrable (fun w => (X w i) ^ 2) Γ ∧ (∫ w, (X w i) ^ 2 ∂Γ) = 1 := by
      refine ⟨?_, (hLift _ (measurable_pi_apply i)).trans (hMean d i), ?_,
        (hLift _ ((measurable_pi_apply i).pow_const 2)).trans (hVar d i)⟩
      · simpa only [pow_one] using memLp_one_iff_integrable.mp
          ((hMom d i 1 1 (by simp)).comp_measurePreserving (hEval d))
      · exact memLp_one_iff_integrable.mp ((hMom d i 2 1 (by simp)).comp_measurePreserving (hEval d))
    have h8 (i : Fin d) :
        Integrable (fun w => |X w i| ^ 8) Γ ∧ (∫ w, |X w i| ^ 8 ∂Γ) ≤ ν₈ := by
      have hme : Measurable (fun x : Fin d → ℝ => |x i| ^ 8) :=
        (measurable_pi_apply i).abs.pow_const 8
      refine ⟨?_, le_of_eq ((hLift _ hme).trans (hCoordInt d i _ (measurable_id.abs.pow_const 8)))⟩
      have h1 := (hMom d i 8 1 (by simp)).comp_measurePreserving (hEval d)
      have h2 : Integrable (fun w => |(X w i) ^ 8|) Γ := memLp_one_iff_integrable.mp h1.abs
      simpa only [abs_pow] using h2
    have hme : Measurable (fun x => |Q d A x| ^ 4) := by
      apply Measurable.pow_const _ 4
      apply Measurable.abs
      unfold Q dotProduct Matrix.mulVec
      exact (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul
        (Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))))).sub_const _
    rw [← hLift _ hme]
    exact hD1 Γ (by dsimp [Γ]; infer_instance) d X A ⟨hm, hi, hstd⟩ h8 hA
  have hRate (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, (p k : ℝ) / (n k : ℝ) ≤ P →
        ∀ z : S k, 0 ≤ q k z → q k z ≤ M → (K k z).IsSymm →
          ‖Matrix.toEuclideanCLM (n := Fin (p k)) (𝕜 := ℝ) (K k z)‖ ≤ A₀ →
          γ (p k) {x | δ ≤ |F k z (T k (z, x))|} ≤ ENNReal.ofReal (C / (n k : ℝ)) := by
    let L := A₀ + 1
    have hL : 0 < L := by dsimp [L]; linarith
    let CL := 4 * M * (A₀ * B₀) ^ 2
    let CQ := D * (M * L) ^ 4 * P ^ 2
    have hCL : 0 ≤ CL := by dsimp [CL]; positivity
    have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
    let τ := δ / 2
    have hτ : 0 < τ := by dsimp [τ]; positivity
    refine ⟨CL / τ ^ 2 + CQ / τ ^ 4, by positivity, ?_⟩
    intro k hpk z hq hqM hsym hop
    let A := K k z
    let A' := L⁻¹ • A
    let b := beta k
    let r := s k z
    let N : ℝ := n k
    have hN : 0 < N := hnReal k
    have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast hnPos k
    have hr : 0 ≤ r := div_nonneg hq hN.le
    have hrM : r ≤ M / N := div_le_div_of_nonneg_right hqM hN.le
    let U (x : Fin (p k) → ℝ) := (2 * √r) * dotProduct (A *ᵥ b) x
    let V (x : Fin (p k) → ℝ) := (r * L) * Q (p k) A' x
    have hOp' : ‖Matrix.toEuclideanCLM (n := Fin (p k)) (𝕜 := ℝ) A'‖ ≤ 1 := by
      dsimp only [A']
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      calc
        _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left (by dsimp [A, L]; linarith) (inv_nonneg.mpr hL.le)
        _ = 1 := by field_simp
    have hB (v : Fin (p k) → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (p k)))‖ = √(dotProduct v v) := by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, dotProduct]
      simp only [pow_two]
    have hAb : dotProduct (A *ᵥ b) (A *ᵥ b) ≤ (A₀ * B₀) ^ 2 := by
      let y : EuclideanSpace ℝ (Fin (p k)) := WithLp.toLp 2 b
      let G := Matrix.toEuclideanCLM (n := Fin (p k)) (𝕜 := ℝ) A
      have hGy : G y = WithLp.toLp 2 (A *ᵥ b) := by
        have he := Matrix.ofLp_toEuclideanCLM A y
        exact congrArg (WithLp.toLp 2) he
      have hnorm : ‖G y‖ ≤ A₀ * B₀ :=
        (G.le_opNorm y).trans (mul_le_mul hop (by simpa only [y, hB] using hBnorm k) (norm_nonneg _) hA₀)
      rw [hGy, hB] at hnorm
      have hnn : 0 ≤ dotProduct (A *ᵥ b) (A *ᵥ b) := by
        unfold dotProduct
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
    have hExpand (x : Fin (p k) → ℝ) : F k z (T k (z, x)) = U x + V x := by
      have hsym' : A.transpose = A := hsym.eq
      have hcross : b ⬝ᵥ (A *ᵥ x) = (A *ᵥ b) ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec]
        have hv := Matrix.vecMul_transpose A b
        rw [hsym'] at hv
        rw [hv]
      have hcross' : x ⬝ᵥ (A *ᵥ b) = (A *ᵥ b) ⬝ᵥ x := dotProduct_comm _ _
      change (b + √r • x) ⬝ᵥ (A *ᵥ (b + √r • x)) - b ⬝ᵥ (A *ᵥ b) - r * A.trace = _
      have hv : V x = r * (x ⬝ᵥ (A *ᵥ x) - A.trace) := by
        simp only [V, Q, A', Matrix.smul_mulVec, Matrix.trace_smul, dotProduct_smul, smul_eq_mul]
        field_simp [hL.ne']
      rw [hv]
      simp only [U, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, hcross']
      linear_combination (x ⬝ᵥ (A *ᵥ x)) * Real.sq_sqrt hr
    have hUeq : (fun x => |U x| ^ 2) =
        fun x => (4 * r) * (dotProduct (A *ᵥ b) x) ^ 2 := by
      funext x
      simp only [sq_abs, U, mul_pow, Real.sq_sqrt hr]
      ring
    have hUint : Integrable (fun x => |U x| ^ 2) (γ (p k)) := by
      rw [hUeq]
      exact (hLinear (p k) (A *ᵥ b)).1.const_mul _
    have hUmom : (∫ x, |U x| ^ 2 ∂γ (p k)) ≤ CL / N := by
      rw [hUeq, integral_const_mul, (hLinear (p k) (A *ᵥ b)).2]
      calc
        _ ≤ (4 * r) * (A₀ * B₀) ^ 2 := mul_le_mul_of_nonneg_left hAb (by positivity)
        _ ≤ (4 * (M / N)) * (A₀ * B₀) ^ 2 := by gcongr
        _ = CL / N := by dsimp [CL]; ring
    have hVeq : (fun x => |V x| ^ 4) = fun x => (r * L) ^ 4 * |Q (p k) A' x| ^ 4 := by
      funext x
      simp only [V, abs_mul, abs_of_nonneg (mul_nonneg hr hL.le), mul_pow]
    have hVint : Integrable (fun x => |V x| ^ 4) (γ (p k)) := by
      rw [hVeq]
      exact (hQInt (p k) A').const_mul _
    have hVmom : (∫ x, |V x| ^ 4 ∂γ (p k)) ≤ CQ / N := by
      have hd : (p k : ℝ) ≤ P * N := (div_le_iff₀ hN).mp hpk
      have hrL : r * L ≤ M * L / N := by
        calc
          _ ≤ (M / N) * L := mul_le_mul_of_nonneg_right hrM hL.le
          _ = _ := by ring
      rw [hVeq, integral_const_mul]
      calc
        _ ≤ (r * L) ^ 4 * (D * (p k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hQ4 (p k) A' hOp') (by positivity)
        _ ≤ (M * L / N) ^ 4 * (D * (P * N) ^ 2) := by gcongr
        _ = CQ / N ^ 2 := by dsimp [CQ]; field_simp [hN.ne']
        _ ≤ CQ / N := div_le_div_of_nonneg_left hCQ hN (by nlinarith)
    have hMarkov (f : (Fin (p k) → ℝ) → ℝ) (j : ℕ) (B : ℝ)
        (hi : Integrable (fun x => |f x| ^ j) (γ (p k)))
        (hb : (∫ x, |f x| ^ j ∂γ (p k)) ≤ B) :
        (γ (p k)).real {x | τ ≤ |f x|} ≤ B / τ ^ j := by
      apply (le_div_iff₀ (pow_pos hτ j)).mpr
      rw [mul_comm]
      have hsub : {x | τ ≤ |f x|} ⊆ {x | τ ^ j ≤ |f x| ^ j} :=
        fun x hx => pow_le_pow_left₀ hτ.le hx j
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
        ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => by positivity) hi _).trans hb)
    apply Statlib.StatFoundation.BasicAnalysis.measure_le_ofReal_of_measureReal_le
    change (γ (p k)).real {x | δ ≤ |F k z (T k (z, x))|} ≤ (CL / τ ^ 2 + CQ / τ ^ 4) / N
    have hsub : {x | δ ≤ |F k z (T k (z, x))|} ⊆ {x | τ ≤ |U x|} ∪ {x | τ ≤ |V x|} := by
      intro x hx
      change δ ≤ |F k z (T k (z, x))| at hx
      rw [hExpand] at hx
      by_contra h
      have hu : |U x| < τ := lt_of_not_ge (fun a => h (Or.inl a))
      have hv : |V x| < τ := lt_of_not_ge (fun a => h (Or.inr a))
      have hh := hx.trans (abs_add_le (U x) (V x))
      dsimp [τ] at hu hv
      linarith
    calc
      _ ≤ (γ (p k)).real ({x | τ ≤ |U x|} ∪ {x | τ ≤ |V x|}) := measureReal_mono hsub
      _ ≤ (γ (p k)).real {x | τ ≤ |U x|} + (γ (p k)).real {x | τ ≤ |V x|} := measureReal_union_le _ _
      _ ≤ (CL / N) / τ ^ 2 + (CQ / N) / τ ^ 4 :=
        add_le_add (hMarkov U 2 _ hUint hUmom) (hMarkov V 4 _ hVint hVmom)
      _ = _ := by ring
  have hInv : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnInf)
  change TendstoInMeasure μ (fun k ω => F k (Z k ω) (u k ω)) atTop (fun _ => 0)
  apply MeasureTheory.tendstoInMeasure_iff_measureReal_dist.mpr
  intro δ hδ
  simp only [Real.dist_eq, sub_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM, ht⟩ := hqTight (ε / 2) (by positivity)
  obtain ⟨C, hC, hc⟩ := hRate M δ hM hδ
  have hSmall : ∀ᶠ k in atTop, C / (n k : ℝ) < ε / 2 := by
    have hlim : Tendsto (fun k => C / (n k : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul C
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity)).mono fun k hk => by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (hnReal k).le)] using hk
  filter_upwards [hp, ht, hSmall] with k hk ht' hsmall
  let E : Set Ω := {ω | q k (Z k ω) ≤ M ∧ δ ≤ |F k (Z k ω) (u k ω)|}
  let H : Set Ω := {ω | M < q k (Z k ω)}
  have hE : μ E ≤ ENNReal.ofReal (C / (n k : ℝ)) := by
    rw [show μ E = _ from hJoint k M δ]
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (C / (n k : ℝ)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hqNonneg k, hKSymm k, hAop k] with ω hn hs ha
        by_cases hq : q k (Z k ω) ≤ M
        · simpa only [hq, true_and] using hc k hk (Z k ω) hn hq hs ha
        · simp [hq]
      _ = _ := by simp [lintegral_const]
  have hEr : μ.real E ≤ C / (n k : ℝ) := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (div_nonneg hC (hnReal k).le)] using
      ENNReal.toReal_mono (by simp : ENNReal.ofReal (C / (n k : ℝ)) ≠ ⊤) hE
  have hsub : {ω | δ ≤ |F k (Z k ω) (u k ω)|} ⊆ E ∪ H := by
    intro ω hω
    by_cases hq : q k (Z k ω) ≤ M
    · exact Or.inl ⟨hq, hω⟩
    · exact Or.inr (lt_of_not_ge hq)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ μ.real (E ∪ H) := measureReal_mono hsub
    _ ≤ μ.real E + μ.real H := measureReal_union_le E H
    _ < ε := by change μ.real H < ε / 2 at ht'; linarith
  /- @proof-region region.target-node.session.1dfcaee7b047edd3 end -/

end Statlib.Imported

