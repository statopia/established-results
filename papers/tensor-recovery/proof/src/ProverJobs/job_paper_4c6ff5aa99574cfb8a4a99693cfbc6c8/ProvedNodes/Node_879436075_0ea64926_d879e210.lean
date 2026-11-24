import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2914098575_3a47d45b_6cfa7b73
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2990917526_80872300_a100e1b0
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3268098581_a2b34f35_9fd40807
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_4024384325_30aa46c5_4b7714eb
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_4241784576_5a735f9c_88ff370b

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8





open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_879436075_0ea64926 : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
    (Omega : Type*) [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (hc : c ≠ 0)
    (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
    (Z : Fin m → Omega → Fin d1 → Fin d2 → ℝ)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZindep : iIndepFun (fun i => Z i) mu)
    (hZint : ∀ i, Integrable (Z i) mu)
    (hZ2 : ∀ i, MemLp (Z i) 2 mu)
    (hZcenter : ∀ i, ∫ ω, Z i ω ∂mu = 0)
    (hZpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu ≤ ENNReal.ofReal K)
    (hZgramL : ∀ i, Integrable (fun ω => wobMatMulTranspose (Z i ω) (Z i ω)) mu)
    (hZgramR : ∀ i, Integrable (fun ω => wobMatTransposeMul (Z i ω) (Z i ω)) mu)
    (hZsecond : ∀ i,
      max (wobMatOpNorm (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu))
        (wobMatOpNorm (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu)) ≤ sigma ^ 2),
    let Xs : Fin m → Omega → Fin (d1 + d2) → Fin (d1 + d2) → ℝ :=
      fun i omega a b =>
        match (finSumFinEquiv (m := d1) (n := d2)).symm a,
            (finSumFinEquiv (m := d1) (n := d2)).symm b with
        | Sum.inl x, Sum.inr y => c i * Z i omega x y
        | Sum.inr y, Sum.inl x => c i * Z i omega x y
        | _, _ => 0
    (wobMatOpNorm
        (fun a b => ∑ i, ∫ ω, (∑ k : Fin (d1 + d2), Xs i ω a k * Xs i ω k b) ∂mu)
      ≤ (sigma * wobCoeffL2 c) ^ 2) ∧
    (∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Xs i ω)) mu
      ≤ ENNReal.ofReal (K * wobCoeffLinf c)) ∧
    (∀ omega, wobMatOpNorm (fun a b => ∑ i, c i * Z i omega a b)
      = ⨆ (w : Fin (d1 + d2) → ℝ), if (∑ a : Fin (d1 + d2), w a ^ 2) = 1 then ∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2), w a * (∑ i, Xs i omega a b) * w b else 0) := by
  /- @proof-region region.target-node.session.5ff37078fe33176c begin -/
  intro d1 d2 m hd1 hd2 hm Ω hΩ μ hμ c hc K σ hK hσ Z hZmeas hZindep hZint hZ2 hZcenter hZpsi
    hZgramL hZgramR hZsecond
  let Xs : Fin m → Ω → Fin (d1 + d2) → Fin (d1 + d2) → ℝ := fun i ω a b =>
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl x, Sum.inr y => c i * Z i ω x y
    | Sum.inr y, Sum.inl x => c i * Z i ω x y
    | _, _ => 0
  change
    wobMatOpNorm (fun a b => ∑ i, ∫ ω, ∑ k, Xs i ω a k * Xs i ω k b ∂μ)
        ≤ (σ * wobCoeffL2 c) ^ 2
      ∧ (∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Xs i ω)) μ
          ≤ ENNReal.ofReal (K * wobCoeffLinf c))
      ∧ (∀ ω, wobMatOpNorm (fun a b => ∑ i, c i * Z i ω a b)
          = ⨆ (w : Fin (d1 + d2) → ℝ),
              if (∑ a, w a ^ 2) = 1 then
                ∑ a, ∑ b, w a * (∑ i, Xs i ω a b) * w b
              else 0)
  refine ⟨?_, ?_, ?_⟩
  · have hAent : ∀ (i : Fin m) (x y : Fin d1),
        (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂μ) x y
          = ∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) x y ∂μ := by
      intro i x y
      exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (L := (ContinuousLinearMap.proj (φ := fun _ : Fin d1 => ℝ) y).comp
          (ContinuousLinearMap.proj (φ := fun _ : Fin d1 => Fin d1 → ℝ) x))
        (φ := fun ω => wobMatMulTranspose (Z i ω) (Z i ω)) (hZgramL i)).symm
    have hBent : ∀ (i : Fin m) (x y : Fin d2),
        (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂μ) x y
          = ∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) x y ∂μ := by
      intro i x y
      exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (L := (ContinuousLinearMap.proj (φ := fun _ : Fin d2 => ℝ) y).comp
          (ContinuousLinearMap.proj (φ := fun _ : Fin d2 => Fin d2 → ℝ) x))
        (φ := fun ω => wobMatTransposeMul (Z i ω) (Z i ω)) (hZgramR i)).symm
    have hpt : ∀ (i : Fin m) (ω : Ω) (s t : Sum (Fin d1) (Fin d2)),
        (∑ r : Sum (Fin d1) (Fin d2),
            Xs i ω (finSumFinEquiv s) (finSumFinEquiv r)
              * Xs i ω (finSumFinEquiv r) (finSumFinEquiv t))
          = (match s, t with
            | Sum.inl x, Sum.inl y => c i ^ 2 * wobMatMulTranspose (Z i ω) (Z i ω) x y
            | Sum.inr x, Sum.inr y => c i ^ 2 * wobMatTransposeMul (Z i ω) (Z i ω) x y
            | _, _ => 0) := by
      intro i ω s t
      rw [Fintype.sum_sum_type]
      rcases s with x | y <;> rcases t with x' | y' <;>
        simp only [Xs, Equiv.symm_apply_apply, wobMatMulTranspose, wobMatTransposeMul,
          Finset.mul_sum] <;>
        simp <;>
        refine Finset.sum_congr rfl (fun k _ => by ring)
    have hfunall : ∀ (i : Fin m) (a b : Fin (d1 + d2)),
        (fun ω => ∑ k : Fin (d1 + d2), Xs i ω a k * Xs i ω k b)
          = fun ω => (match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
            | Sum.inl x, Sum.inl y => c i ^ 2 * wobMatMulTranspose (Z i ω) (Z i ω) x y
            | Sum.inr x, Sum.inr y => c i ^ 2 * wobMatTransposeMul (Z i ω) (Z i ω) x y
            | _, _ => 0) := by
      intro i a b
      funext ω
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun r : Sum (Fin d1) (Fin d2) =>
          Xs i ω a (finSumFinEquiv r) * Xs i ω (finSumFinEquiv r) b)
        (fun k : Fin (d1 + d2) => Xs i ω a k * Xs i ω k b) (fun r => rfl)]
      simpa using hpt i ω (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
    have hint : ∀ (i : Fin m) (s t : Sum (Fin d1) (Fin d2)),
        (∫ ω, (match s, t with
            | Sum.inl x, Sum.inl y => c i ^ 2 * wobMatMulTranspose (Z i ω) (Z i ω) x y
            | Sum.inr x, Sum.inr y => c i ^ 2 * wobMatTransposeMul (Z i ω) (Z i ω) x y
            | _, _ => 0) ∂μ)
          = (match s, t with
            | Sum.inl x, Sum.inl y =>
                c i ^ 2 * ((∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂μ) x y)
            | Sum.inr x, Sum.inr y =>
                c i ^ 2 * ((∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂μ) x y)
            | _, _ => 0) := by
      intro i s t
      rcases s with x | y
      · rcases t with x' | y'
        · dsimp only
          rw [integral_const_mul, hAent i x x']
        · dsimp only
          simp
      · rcases t with x' | y'
        · dsimp only
          simp
        · dsimp only
          rw [integral_const_mul, hBent i y y']
    have hblock : (fun a b : Fin (d1 + d2) =>
          ∑ i, ∫ ω, ∑ k, Xs i ω a k * Xs i ω k b ∂μ)
        = fun a b : Fin (d1 + d2) =>
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inl x, Sum.inl y =>
              ∑ i, c i ^ 2 * ((∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂μ) x y)
          | Sum.inr x, Sum.inr y =>
              ∑ i, c i ^ 2 * ((∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂μ) x y)
          | _, _ => 0 := by
      funext a b
      rcases ha : finSumFinEquiv.symm a with x | y
      · rcases hb : finSumFinEquiv.symm b with x' | y'
        · dsimp only
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (congrArg (fun F : Ω → ℝ => ∫ ω, F ω ∂μ) (hfunall i a b)).trans ?_
          rw [ha, hb]
          exact hint i (Sum.inl x) (Sum.inl x')
        · dsimp only
          refine Eq.trans ?_ (show (∑ i : Fin m, (0 : ℝ)) = 0 by simp)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (congrArg (fun F : Ω → ℝ => ∫ ω, F ω ∂μ) (hfunall i a b)).trans ?_
          rw [ha, hb]
          exact hint i (Sum.inl x) (Sum.inr y')
      · rcases hb : finSumFinEquiv.symm b with x' | y'
        · dsimp only
          refine Eq.trans ?_ (show (∑ i : Fin m, (0 : ℝ)) = 0 by simp)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (congrArg (fun F : Ω → ℝ => ∫ ω, F ω ∂μ) (hfunall i a b)).trans ?_
          rw [ha, hb]
          exact hint i (Sum.inr y) (Sum.inl x')
        · dsimp only
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (congrArg (fun F : Ω → ℝ => ∫ ω, F ω ∂μ) (hfunall i a b)).trans ?_
          rw [ha, hb]
          exact hint i (Sum.inr y) (Sum.inr y')
    rw [hblock]
    exact statopia_math_node_3268098581_a2b34f35 d1 d2 m hd1 hd2 c σ
      (fun i => (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂μ))
      (fun i => (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂μ))
      (fun i => le_trans (le_max_left _ _) (hZsecond i))
      (fun i => le_trans (le_max_right _ _) (hZsecond i))
  · intro i
    have hdep := statopia_math_node_4024384325_30aa46c5 d1 d2 m hd1 hd2 hm Ω μ c hc K σ hK hσ Z
      hZmeas hZindep hZint hZ2 hZcenter hZpsi hZgramL hZgramR hZsecond
      (fun i ω s t =>
        match s, t with
        | Sum.inl a, Sum.inr b => c i * Z i ω a b
        | Sum.inr b, Sum.inl a => c i * Z i ω a b
        | _, _ => 0)
      (fun i ω s t => rfl)
    dsimp only at hdep
    obtain ⟨-, -, -, -, -, -, hpsi⟩ := hdep
    have hfun : (fun ω => wobMatOpNorm (Xs i ω)) =
        (fun ω => sSup {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
          r = (∑ s, (∑ t, (fun s t => match s, t with
            | Sum.inl a, Sum.inr b => c i * Z i ω a b
            | Sum.inr b, Sum.inl a => c i * Z i ω a b
            | _, _ => 0) s t * u t) * u s) / (∑ s, u s * u s)}) := by
      funext ω
      let Xf : Sum (Fin d1) (Fin d2) → Sum (Fin d1) (Fin d2) → ℝ := fun s t =>
        match s, t with
        | Sum.inl a, Sum.inr b => c i * Z i ω a b
        | Sum.inr b, Sum.inl a => c i * Z i ω a b
        | _, _ => 0
      let D : (Fin d1 → Fin d2 → ℝ) → (Sum (Fin d1) (Fin d2) → ℝ) →
          (Sum (Fin d1) (Fin d2) → ℝ) := fun B u =>
        Sum.elim (fun a => ∑ b, B a b * u (Sum.inr b))
          (fun b => ∑ a, B a b * u (Sum.inl a))
      have hpt : ∀ (u : Sum (Fin d1) (Fin d2) → ℝ) (s : Sum (Fin d1) (Fin d2)),
          D (fun x y => c i * Z i ω x y) u s = ∑ t, Xf s t * u t := by
        intro u s
        rcases s with a | b
        · show (∑ b, c i * Z i ω a b * u (Sum.inr b)) = ∑ t, Xf (Sum.inl a) t * u t
          rw [Fintype.sum_sum_type]
          simp [Xf]
        · show (∑ a, c i * Z i ω a b * u (Sum.inl a)) = ∑ t, Xf (Sum.inr b) t * u t
          rw [Fintype.sum_sum_type]
          simp [Xf]
      have hnum : ∀ u : Sum (Fin d1) (Fin d2) → ℝ,
          (∑ s, D (fun x y => c i * Z i ω x y) u s * u s)
            = ∑ s, (∑ t, Xf s t * u t) * u s := by
        intro u
        exact Finset.sum_congr rfl (fun s _ => by rw [hpt u s])
      have hstep1 : wobMatOpNorm (Xs i ω) = wobMatOpNorm (fun x y => c i * Z i ω x y) :=
        statopia_math_node_2990917526_80872300 d1 d2 (fun x y => c i * Z i ω x y)
      have hstep2 : wobMatOpNorm (fun x y => c i * Z i ω x y)
          = sSup {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
              r = (∑ s, (∑ t, Xf s t * u t) * u s) / (∑ s, u s * u s)} := by
        have hdil :=
          statopia_math_node_2914098575_3a47d45b d1 d2 hd1 hd2 (fun x y => c i * Z i ω x y)
        obtain ⟨-, -, -, -, h11⟩ := hdil
        have hset : {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
            r = (∑ s, D (fun x y => c i * Z i ω x y) u s * u s) / (∑ s, u s * u s)}
          = {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
            r = (∑ s, (∑ t, Xf s t * u t) * u s) / (∑ s, u s * u s)} := by
          ext r
          constructor
          · rintro ⟨u, hu, hru⟩
            exact ⟨u, hu, by rw [hru, hnum u]⟩
          · rintro ⟨u, hu, hru⟩
            exact ⟨u, hu, by rw [hru, ← hnum u]⟩
        exact h11.symm.trans (congrArg sSup hset)
      exact hstep1.trans hstep2
    rw [hfun]
    exact hpsi i
  · intro ω
    set A : Fin d1 → Fin d2 → ℝ := (fun a b => ∑ i, c i * Z i ω a b) with hA
    let D : (Fin d1 → Fin d2 → ℝ) → (Sum (Fin d1) (Fin d2) → ℝ) →
        (Sum (Fin d1) (Fin d2) → ℝ) := fun B u =>
      Sum.elim (fun a => ∑ b, B a b * u (Sum.inr b))
        (fun b => ∑ a, B a b * u (Sum.inl a))
    have hray : sSup {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
        r = (∑ s, D A u s * u s) / (∑ s, u s * u s)} = wobMatOpNorm A := by
      have hdil := statopia_math_node_2914098575_3a47d45b d1 d2 hd1 hd2 A
      obtain ⟨-, -, -, -, h11⟩ := hdil
      exact h11
    have hmain : wobMatOpNorm A = ⨆ (w : Fin (d1 + d2) → ℝ),
        if (∑ a, w a ^ 2) = 1 then ∑ a, ∑ b, w a * (∑ i, Xs i ω a b) * w b else 0 := by
      let M : Fin (d1 + d2) → Fin (d1 + d2) → ℝ := fun a b => ∑ i, Xs i ω a b
      have hMdef : M = fun a b : Fin (d1 + d2) =>
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inl x, Sum.inr y => A x y
          | Sum.inr y, Sum.inl x => A x y
          | _, _ => 0 := by
        funext a b
        simp only [M, Xs, hA]
        rcases ha : finSumFinEquiv.symm a with x | y <;>
          rcases hb : finSumFinEquiv.symm b with x' | y' <;>
          simp [ha, hb]
      have hMA : wobMatOpNorm M = wobMatOpNorm A := by
        rw [hMdef]
        exact statopia_math_node_2990917526_80872300 d1 d2 A
      have hMnn : 0 ≤ wobMatOpNorm M := by
        have h := Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
          (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ)
        simpa [wobMatOpNorm] using h
      let F : (Fin (d1 + d2) → ℝ) → ℝ := fun w =>
        if (∑ a, w a ^ 2) = 1 then ∑ a, ∑ b, w a * (∑ i, Xs i ω a b) * w b else 0
      have hpt : ∀ w : Fin (d1 + d2) → ℝ, F w ≤ wobMatOpNorm M := by
        intro w
        have hx : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))‖ ^ 2 = ∑ a, w a ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp
        have hmv : ∀ a, Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a
            = ∑ b, M a b * w b := fun a => rfl
        have hQ : (∑ a, ∑ b, w a * M a b * w b)
            = ∑ a, w a * (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hmv a, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by ring)
        have hS : ‖(Matrix.toEuclideanLin (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ))
              (WithLp.toLp 2 w)‖ ^ 2
            = ∑ a, (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Matrix.toEuclideanLin_apply_piLp_toLp]
        have hCS :
            (∑ a, w a * (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a)) ^ 2
              ≤ (∑ a, w a ^ 2)
                * ∑ a, (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d1 + d2))) w
            (fun a => Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a)
          simpa using h
        have hNnn : 0 ≤ ∑ a, w a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg (w a))
        have hop := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le
          (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ)
          (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))
        by_cases hw : (∑ a, w a ^ 2) = 1
        · have hFw : F w = ∑ a, ∑ b, w a * M a b * w b := by
            simp only [F, M]
            rw [if_pos hw]
          rw [hFw]
          have hx1 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))‖ = 1 := by
            have h2 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))‖ ^ 2 = 1 := by
              rw [hx, hw]
            nlinarith [norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))]
          have h1 : ‖(Matrix.toEuclideanLin (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ))
              (WithLp.toLp 2 w)‖ ≤ wobMatOpNorm M := by
            have h := hop
            rw [hx1, mul_one] at h
            exact h
          have hSle :
              (∑ a, (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a) ^ 2)
                ≤ wobMatOpNorm M ^ 2 := by
            rw [← hS]
            nlinarith [h1,
              norm_nonneg ((Matrix.toEuclideanLin (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ))
                (WithLp.toLp 2 w)), hMnn,
              sq_nonneg (‖(Matrix.toEuclideanLin (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ))
                (WithLp.toLp 2 w)‖ - wobMatOpNorm M)]
          rw [hQ]
          by_cases hneg :
              (∑ a, w a * (Matrix.mulVec (M : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ) w a)) ≤ 0
          · linarith
          · push_neg at hneg
            nlinarith [hCS, hSle, hw, hNnn, hneg, hMnn]
        · have hFw : F w = 0 := by
            simp only [F, M]
            rw [if_neg hw]
          rw [hFw]
          exact hMnn
      have hbd : BddAbove (Set.range F) :=
        ⟨wobMatOpNorm M, by rintro _ ⟨w, rfl⟩; exact hpt w⟩
      have hleF : ∀ w : Fin (d1 + d2) → ℝ, F w ≤ ⨆ v, F v :=
        fun w => le_csSup hbd ⟨w, rfl⟩
      have hup : (⨆ v : Fin (d1 + d2) → ℝ, F v) ≤ wobMatOpNorm A := by
        rw [← hMA]
        exact Real.iSup_le hpt hMnn
      have hF0 : F (fun _ : Fin (d1 + d2) => 0) = 0 := by
        simp [F, M]
      have hzero : 0 ≤ ⨆ v : Fin (d1 + d2) → ℝ, F v :=
        hF0 ▸ hleF (fun _ : Fin (d1 + d2) => 0)
      have hlow : wobMatOpNorm A ≤ ⨆ v : Fin (d1 + d2) → ℝ, F v := by
        rw [← hray]
        refine Real.sSup_le (fun x hx => ?_) hzero
        obtain ⟨u, hu, hru⟩ := hx
        rw [hru]
        by_cases hN : (∑ s, u s * u s) = 0
        · simpa [hN] using hzero
        · set w : Fin (d1 + d2) → ℝ := fun a => u (finSumFinEquiv.symm a) with hwdef
          have hNsum : (∑ s : Sum (Fin d1) (Fin d2), u s * u s) = ∑ a, w a ^ 2 := by
            rw [Fintype.sum_equiv finSumFinEquiv (fun s => u s * u s)
              (fun a => u (finSumFinEquiv.symm a) * u (finSumFinEquiv.symm a))
              (fun s => by simp)]
            exact Finset.sum_congr rfl (fun a _ => by simp only [hwdef]; ring)
          have hL : (∑ s : Sum (Fin d1) (Fin d2), D A u s * u s)
              = (∑ a : Fin d1, (∑ b, A a b * u (Sum.inr b)) * u (Sum.inl a))
                + ∑ b : Fin d2, (∑ a, A a b * u (Sum.inl a)) * u (Sum.inr b) := by
            rw [Fintype.sum_sum_type]
            simp only [D, Sum.elim]
          have hQsum : (∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2),
                w a * (∑ i, Xs i ω a b) * w b)
              = ∑ s : Sum (Fin d1) (Fin d2), D A u s * u s := by
            have hin : ∀ s : Sum (Fin d1) (Fin d2),
                (∑ t : Sum (Fin d1) (Fin d2),
                  w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                    * w (finSumFinEquiv t))
                = ∑ b : Fin (d1 + d2),
                    w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) b) * w b := by
              intro s
              exact Fintype.sum_equiv finSumFinEquiv
                (fun t : Sum (Fin d1) (Fin d2) =>
                  w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                    * w (finSumFinEquiv t))
                (fun b : Fin (d1 + d2) =>
                  w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) b) * w b)
                (fun t => rfl)
            have hout : (∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2),
                  w a * (∑ i, Xs i ω a b) * w b)
                = ∑ s : Sum (Fin d1) (Fin d2), ∑ t : Sum (Fin d1) (Fin d2),
                    w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                      * w (finSumFinEquiv t) :=
              (Fintype.sum_equiv finSumFinEquiv
                (fun s : Sum (Fin d1) (Fin d2) => ∑ t : Sum (Fin d1) (Fin d2),
                  w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                    * w (finSumFinEquiv t))
                (fun a : Fin (d1 + d2) => ∑ b : Fin (d1 + d2),
                  w a * (∑ i, Xs i ω a b) * w b)
                (fun s => hin s)).symm
            have hw2 : ∀ s : Sum (Fin d1) (Fin d2), w (finSumFinEquiv s) = u s := by
              intro s
              simp only [hwdef]
              simp
            have hX2 : ∀ (s t : Sum (Fin d1) (Fin d2)),
                (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                  = (match s, t with
                      | Sum.inl a, Sum.inr b => A a b
                      | Sum.inr b, Sum.inl a => A a b
                      | _, _ => 0) := by
              intro s t
              rcases s with a | b <;> rcases t with a' | b' <;> simp [Xs, hA]
            have hpt2 : ∀ s : Sum (Fin d1) (Fin d2),
                (∑ t : Sum (Fin d1) (Fin d2),
                  (match s, t with
                    | Sum.inl a, Sum.inr b => A a b
                    | Sum.inr b, Sum.inl a => A a b
                    | _, _ => 0) * u t) = D A u s := by
              intro s
              rcases s with a | b
              · rw [Fintype.sum_sum_type]
                simp [D]
              · rw [Fintype.sum_sum_type]
                simp [D]
            rw [hout]
            have hstep1 : (∑ s : Sum (Fin d1) (Fin d2), ∑ t : Sum (Fin d1) (Fin d2),
                  w (finSumFinEquiv s) * (∑ i, Xs i ω (finSumFinEquiv s) (finSumFinEquiv t))
                    * w (finSumFinEquiv t))
                = ∑ s : Sum (Fin d1) (Fin d2), ∑ t : Sum (Fin d1) (Fin d2),
                    u s * (match s, t with
                      | Sum.inl a, Sum.inr b => A a b
                      | Sum.inr b, Sum.inl a => A a b
                      | _, _ => 0) * u t := by
              refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
              simp only [hw2, hX2 s t]
            rw [hstep1]
            have hstep2 : (∑ s : Sum (Fin d1) (Fin d2), ∑ t : Sum (Fin d1) (Fin d2),
                    u s * (match s, t with
                      | Sum.inl a, Sum.inr b => A a b
                      | Sum.inr b, Sum.inl a => A a b
                      | _, _ => 0) * u t)
                = ∑ s : Sum (Fin d1) (Fin d2), u s * (∑ t : Sum (Fin d1) (Fin d2),
                    (match s, t with
                      | Sum.inl a, Sum.inr b => A a b
                      | Sum.inr b, Sum.inl a => A a b
                      | _, _ => 0) * u t) := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun t _ => by ring)
            rw [hstep2]
            have hstep3 : (∑ s : Sum (Fin d1) (Fin d2), u s * (∑ t : Sum (Fin d1) (Fin d2),
                    (match s, t with
                      | Sum.inl a, Sum.inr b => A a b
                      | Sum.inr b, Sum.inl a => A a b
                      | _, _ => 0) * u t))
                = ∑ s : Sum (Fin d1) (Fin d2), u s * D A u s := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [hpt2 s]
            rw [hstep3]
            refine Finset.sum_congr rfl (fun s _ => by ring)
          have hNnn : 0 ≤ ∑ s : Sum (Fin d1) (Fin d2), u s * u s :=
            Finset.sum_nonneg (fun s _ => by nlinarith [sq_nonneg (u s)])
          have hNpos : 0 < ∑ s : Sum (Fin d1) (Fin d2), u s * u s :=
            lt_of_le_of_ne hNnn (Ne.symm hN)
          set ρ : ℝ := Real.sqrt (∑ s : Sum (Fin d1) (Fin d2), u s * u s) with hρdef
          have hs2 : ρ ^ 2 = ∑ s : Sum (Fin d1) (Fin d2), u s * u s := by
            rw [hρdef]
            exact Real.sq_sqrt hNnn
          have hsne : ρ ≠ 0 := by
            intro h0
            exact hN (by rw [← hs2, h0]; ring)
          have hρ2 : ρ ^ 2 ≠ 0 := by
            rw [hs2]
            exact hN
          set v : Fin (d1 + d2) → ℝ := fun a => (1 / ρ) * w a with hvdef
          have hNv : ∑ a : Fin (d1 + d2), v a ^ 2 = 1 := by
            have h1 : (∑ a : Fin (d1 + d2), v a ^ 2)
                = (1 / ρ) ^ 2 * (∑ a : Fin (d1 + d2), w a ^ 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              simp only [v]
              ring
            have hρ1 : (1 / ρ) * ρ = 1 := by field_simp
            have hcoef : (1 / ρ) ^ 2 * ρ ^ 2 = 1 := by
              calc (1 / ρ) ^ 2 * ρ ^ 2 = ((1 / ρ) * ρ) ^ 2 := by ring
                _ = 1 := by rw [hρ1]; norm_num
            rw [h1, ← hNsum, ← hs2]
            exact hcoef
          have hQsl : (∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2),
                v a * (∑ i, Xs i ω a b) * v b)
              = (1 / ρ) ^ 2
                * (∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2),
                    w a * (∑ i, Xs i ω a b) * w b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            simp only [v]
            ring
          have hFv : F v = ∑ a : Fin (d1 + d2), ∑ b : Fin (d1 + d2),
              v a * (∑ i, Xs i ω a b) * v b := by
            simp only [F]
            rw [if_pos hNv]
          have hFvx : F v = (∑ s : Sum (Fin d1) (Fin d2), D A u s * u s)
              / (∑ s : Sum (Fin d1) (Fin d2), u s * u s) := by
            rw [hFv, hQsl, hQsum, ← hs2]
            field_simp
          rw [← hFvx]
          exact hleF v
      exact le_antisymm hlow hup
    exact hmain
  /- @proof-region region.target-node.session.5ff37078fe33176c end -/

end Statlib.Imported
end

