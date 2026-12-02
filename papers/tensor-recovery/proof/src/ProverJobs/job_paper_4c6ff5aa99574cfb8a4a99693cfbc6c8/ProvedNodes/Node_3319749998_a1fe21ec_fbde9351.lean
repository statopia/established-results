import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2914098575_3a47d45b_6cfa7b73
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_4024384325_30aa46c5_4b7714eb
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_879436075_0ea64926_d879e210
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8




open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported
universe w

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
theorem statopia_math_node_3319749998_a1fe21ec : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
    (Omega : Type w) [MeasurableSpace Omega] (mu : Measure Omega)
    [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (hc : c ≠ 0)
    (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
    (C1 C C1eng Ceng : ℝ)
    (hC1 : 0 < C1) (hC : 0 < C) (hC1eng : 0 < C1eng) (hCeng : 0 < Ceng)
    (Z : Fin m → Omega → Fin d1 → Fin d2 → ℝ)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZindep : iIndepFun (fun i => Z i) mu)
    (hZint : ∀ i, Integrable (Z i) mu)
    (hZ2 : ∀ i, MemLp (Z i) 2 mu)
    (hZcenter : ∀ i, ∫ omega, Z i omega ∂mu = 0)
    (hZpsi : ∀ i, wobPsi1Norm (fun omega => wobMatOpNorm (Z i omega)) mu
      ≤ ENNReal.ofReal K)
    (hZgramL : ∀ i, Integrable (fun omega =>
      wobMatMulTranspose (Z i omega) (Z i omega)) mu)
    (hZgramR : ∀ i, Integrable (fun omega =>
      wobMatTransposeMul (Z i omega) (Z i omega)) mu)
    (hZsecond : ∀ i,
      max (wobMatOpNorm (∫ omega, wobMatMulTranspose (Z i omega) (Z i omega) ∂mu))
        (wobMatOpNorm (∫ omega, wobMatTransposeMul (Z i omega) (Z i omega) ∂mu))
        ≤ sigma ^ 2)
    (heng : ∀ (D1 D2 Mm : ℕ), 0 < D1 → 0 < D2 → 0 < Mm →
      ∀ (Om : Type w) [MeasurableSpace Om] (nu : Measure Om) [IsProbabilityMeasure nu]
        (X : Fin Mm → Om → Fin (D1 + D2) → Fin (D1 + D2) → ℝ),
        (∀ i, Measurable (X i)) →
        iIndepFun (fun i => X i) nu →
        (∀ i, MemLp (X i) 2 nu) →
        (∀ i, ∀ᵐ omega ∂nu, ∀ a b : Fin (D1 + D2), X i omega a b = X i omega b a) →
        (∀ i, ∫ omega, X i omega ∂nu = 0) →
        (∀ i, Integrable (fun omega (a b : Fin (D1 + D2)) =>
          ∑ k : Fin (D1 + D2), X i omega a k * X i omega k b) nu) →
        ∀ (coeff : Fin Mm → ℝ) (K0 sigma0 : ℝ), 0 < K0 → 0 < sigma0 →
          (∀ i, wobMatOpNorm (fun (a b : Fin (D1 + D2)) =>
            ∫ omega, ∑ k : Fin (D1 + D2),
              X i omega a k * X i omega k b ∂nu) ≤ sigma0 ^ 2 * (coeff i) ^ 2) →
          (∀ i, wobPsi1Norm (fun omega =>
            wobMatOpNorm (X i omega)) nu ≤ ENNReal.ofReal (K0 * |coeff i|)) →
          ∀ (x theta : ℝ), 0 < x → 0 < theta →
            theta ≤ 1 / (Ceng * K0 * wobEll C1eng K0 sigma0 * wobCoeffLinf coeff) →
            nu {omega | x < ⨆ (w : Fin (D1 + D2) → ℝ),
                if (∑ a : Fin (D1 + D2), w a ^ 2) = 1
                  then ∑ a : Fin (D1 + D2), ∑ b : Fin (D1 + D2),
                    w a * (∑ i, X i omega a b) * w b
                  else 0}
              ≤ ENNReal.ofReal (((D1 : ℝ) + (D2 : ℝ)) *
                  Real.exp (-(theta * x) + Ceng * theta ^ 2 * (sigma0 * wobCoeffL2 coeff) ^ 2)))
    (hC1ge : C1eng ≤ C1) (hCsq : 4 * Ceng ≤ C ^ 2) (hCge : 4 * Ceng ≤ C),
    ∀ (uu : ℝ), 1 ≤ uu →
      mu {omega | C * (sigma * wobCoeffL2 c * Real.sqrt uu
                + K * wobEll C1 K sigma * wobCoeffLinf c * uu)
              < wobMatOpNorm (fun (a : Fin d1) (b : Fin d2) =>
                  ∑ i, c i * Z i omega a b)}
        ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) * Real.exp (-uu)) := by
  /- @proof-region region.target-node.session.867e8cef069ffc1b begin -/
  intro d1 d2 m hd1 hd2 hm Ω _ μ _ c hc K σ hK hσ C1 C C1eng Ceng hC1 hC hC1eng hCeng Z hZmeas hZindep hZint hZ2 hZcenter hZpsi hZgramL hZgramR hZsecond heng hC1ge hCsq hCge u hu
  let Xs : Fin m → Ω → Fin (d1 + d2) → Fin (d1 + d2) → ℝ :=
    fun i ω a b =>
      match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
      | Sum.inl x, Sum.inr y => c i * Z i ω x y
      | Sum.inr y, Sum.inl x => c i * Z i ω x y
      | _, _ => 0
  set v := σ * wobCoeffL2 c with hvdef
  let U : ℝ := K * wobCoeffLinf c
  have hXv : 0 < v := by
    rw [hvdef]
    have hsum_pos : 0 < ∑ i, c i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        exact hc (funext fun j => not_not.mp (not_exists.mp h j))
      exact Finset.sum_pos' (fun j _ => sq_nonneg (c j))
        ⟨i, Finset.mem_univ i, by rw [pow_two]; exact mul_self_pos.mpr hi⟩
    exact mul_pos hσ (Real.sqrt_pos.mpr hsum_pos)
  have hUpos : 0 < wobCoeffLinf c := by
    simp only [wobCoeffLinf]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      exact hc (funext fun j => not_not.mp (not_exists.mp h j))
    have hbdd : BddAbove (Set.range (fun j : Fin m => |c j|)) := by
      refine ⟨∑ j, |c j|, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ j)
    exact lt_of_lt_of_le (abs_pos.mpr hi) (le_ciSup hbdd i)
  have hXU : 0 < U := by
    show (0 : ℝ) < K * wobCoeffLinf c
    exact mul_pos hK hUpos
  have hXmeas : ∀ i, Measurable (Xs i) := by
    intro i
    rw [measurable_pi_iff]
    intro a
    rw [measurable_pi_iff]
    intro b
    have hZxy_gen : ∀ (x : Fin d1) (y : Fin d2), Measurable (fun ω : Ω => c i * Z i ω x y) := by
      intro x y
      exact measurable_const.mul (measurable_pi_iff.mp (measurable_pi_iff.mp (hZmeas i) x) y)
    dsimp only [Xs]
    cases ha : (finSumFinEquiv.symm a) <;> cases hb : (finSumFinEquiv.symm b) <;> dsimp
    all_goals first | exact measurable_const | exact hZxy_gen _ _
  have hXindep : iIndepFun (fun i => Xs i) μ := by
    let gfun : (i : Fin m) → (Fin d1 → Fin d2 → ℝ) → (Fin (d1 + d2) → Fin (d1 + d2) → ℝ) :=
      fun i M a b => match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
        | Sum.inl x, Sum.inr y => c i * M x y
        | Sum.inr y, Sum.inl x => c i * M x y
        | _, _ => 0
    have hgm : ∀ i, Measurable (gfun i) := by
      intro i
      rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
      have hMxy_gen : ∀ (x : Fin d1) (y : Fin d2),
          Measurable (fun M : Fin d1 → Fin d2 → ℝ => c i * M x y) := by
        intro x y
        exact measurable_const.mul (measurable_pi_iff.mp (measurable_pi_iff.mp measurable_id x) y)
      dsimp only [gfun]
      cases ha : (finSumFinEquiv.symm a) <;> cases hb : (finSumFinEquiv.symm b) <;> dsimp
      all_goals first | exact measurable_const | exact hMxy_gen _ _
    have h := iIndepFun.comp hZindep gfun hgm
    have heq : (fun i => gfun i ∘ Z i) = (fun i => Xs i) := by
      funext i ω a b
      rfl
    rw [heq] at h
    exact h
  have hX2 : ∀ i, MemLp (Xs i) 2 μ := by
    intro i
    rw [memLp_pi_iff]
    intro a
    rw [memLp_pi_iff]
    intro b
    dsimp only [Xs]
    cases ha : (finSumFinEquiv.symm a) <;> cases hb : (finSumFinEquiv.symm b) <;> dsimp
    all_goals first | exact MeasureTheory.MemLp.zero' | exact (memLp_pi_iff.mp (memLp_pi_iff.mp (hZ2 i) _) _).const_mul (c i)
  have hXself : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, Xs i ω a b = Xs i ω b a := by
    intro i
    apply Filter.Eventually.of_forall
    intro ω a b
    dsimp only [Xs]
    cases ha : (finSumFinEquiv.symm a) <;> cases hb : (finSumFinEquiv.symm b) <;> rfl
  have hXcenter : ∀ i, ∫ ω, Xs i ω ∂μ = 0 := by
    intro i
    have hint : Integrable (Xs i) μ := (hX2 i).integrable (by norm_num)
    have hterm : ∀ (a b : Fin (d1 + d2)),
        (∫ ω, Xs i ω ∂μ) a b = ∫ ω, Xs i ω a b ∂μ := by
      intro a b
      let L : (Fin (d1 + d2) → Fin (d1 + d2) → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj b : (Fin (d1 + d2) → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj a :
            (Fin (d1 + d2) → Fin (d1 + d2) → ℝ) →L[ℝ] (Fin (d1 + d2) → ℝ))
      have hcomm := ContinuousLinearMap.integral_comp_comm L hint
      have hL : ∀ M : Fin (d1 + d2) → Fin (d1 + d2) → ℝ, L M = M a b := by
        intro M
        rfl
      simpa only [hL] using hcomm.symm
    have htermZ : ∀ (x : Fin d1) (y : Fin d2), ∫ ω, Z i ω x y ∂μ = 0 := by
      intro x y
      let LZ : (Fin d1 → Fin d2 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj y : (Fin d2 → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj x : (Fin d1 → Fin d2 → ℝ) →L[ℝ] (Fin d2 → ℝ))
      have hcommZ : ∫ ω, Z i ω x y ∂μ = (∫ ω, Z i ω ∂μ) x y :=
        ContinuousLinearMap.integral_comp_comm LZ (hZint i)
      rw [hcommZ, hZcenter i]
      simp
    ext a b
    rw [hterm a b]
    dsimp only [Xs]
    cases ha : (finSumFinEquiv.symm a) <;> cases hb : (finSumFinEquiv.symm b) <;> dsimp
    · simp
    · simp only [integral_const_mul, htermZ, mul_zero]
    · simp only [integral_const_mul, htermZ, mul_zero]
    · simp
  have hXsq : ∀ i, Integrable (fun ω a b => ∑ k, Xs i ω a k * Xs i ω k b) μ := by
    intro i
    rw [integrable_pi_iff]
    intro a
    rw [integrable_pi_iff]
    intro b
    apply integrable_finset_sum
    intro k _
    have hf : MemLp (fun ω => Xs i ω a k) 2 μ :=
      memLp_pi_iff.mp (memLp_pi_iff.mp (hX2 i) a) k
    have hg : MemLp (fun ω => Xs i ω k b) 2 μ :=
      memLp_pi_iff.mp (memLp_pi_iff.mp (hX2 i) k) b
    have hI : Integrable (fun ω => ((Xs i ω a k + Xs i ω k b) ^ 2
        - (Xs i ω a k) ^ 2 - (Xs i ω k b) ^ 2) / 2) μ :=
      (((MeasureTheory.MemLp.integrable_sq (hf.add hg)).sub
        (MeasureTheory.MemLp.integrable_sq hf)).sub
        (MeasureTheory.MemLp.integrable_sq hg)).div_const 2
    refine hI.congr ?_
    filter_upwards with ω
    ring
  set xstar := C * (v * Real.sqrt u + K * wobEll C1 K σ * wobCoeffLinf c * u) with hxdef
  let W : ℝ := K * wobEll C1eng K σ * wobCoeffLinf c
  let θ : ℝ := min (xstar / (2 * Ceng * v ^ 2)) (1 / (2 * Ceng * W))
  have hxpos : 0 < xstar := by
    rw [hxdef]
    apply mul_pos hC
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos hXv (Real.sqrt_pos.mpr (by linarith))
    · have hcLinf_nonneg : 0 ≤ wobCoeffLinf c := by
        simp only [wobCoeffLinf]
        exact Real.iSup_nonneg (fun i => abs_nonneg (c i))
      have hell : 0 < wobEll C1 K σ := by
        classical
        have h : wobEll C1 K σ = 1 + wobLogPlus (C1 * K / σ) := by
          unfold wobEll
          rw [if_neg (ne_of_gt hσ)]
        rw [h]
        have h2 : 0 ≤ wobLogPlus (C1 * K / σ) := by
          unfold wobLogPlus
          exact le_max_right _ _
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK) (le_of_lt hell)) hcLinf_nonneg)
        (by linarith)
  have helleng : 0 < wobEll C1eng K σ := by
    classical
    have h : wobEll C1eng K σ = 1 + wobLogPlus (C1eng * K / σ) := by
      unfold wobEll
      rw [if_neg (ne_of_gt hσ)]
    rw [h]
    have h2 : 0 ≤ wobLogPlus (C1eng * K / σ) := by
      unfold wobLogPlus
      exact le_max_right _ _
    linarith
  have hWpos : 0 < W := by
    exact mul_pos (mul_pos hK helleng) hUpos
  have hθpos : 0 < θ := by
    have hden1 : 0 < 2 * Ceng * v ^ 2 :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCeng) (pow_pos hXv 2)
    have hden2 : 0 < 2 * Ceng * W :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCeng) hWpos
    exact lt_min (div_pos hxpos hden1) (one_div_pos.mpr hden2)
  have hθbound : θ ≤ 1 / (Ceng * K * wobEll C1eng K σ * wobCoeffLinf c) := by
    have hCW : 0 < Ceng * W := mul_pos hCeng hWpos
    have hCWU : Ceng * K * wobEll C1eng K σ * wobCoeffLinf c = Ceng * W := by
      rw [show W = K * wobEll C1eng K σ * wobCoeffLinf c from rfl]
      ring
    show min (xstar / (2 * Ceng * v ^ 2)) (1 / (2 * Ceng * W))
      ≤ 1 / (Ceng * K * wobEll C1eng K σ * wobCoeffLinf c)
    rw [hCWU]
    calc min (xstar / (2 * Ceng * v ^ 2)) (1 / (2 * Ceng * W))
        ≤ 1 / (2 * Ceng * W) := min_le_right _ _
      _ ≤ 1 / (Ceng * W) := one_div_le_one_div_of_le hCW (by nlinarith [hCW])
  have hcl2 : wobCoeffLinf c ≤ wobCoeffL2 c := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hle : ∀ i, |c i| ≤ wobCoeffL2 c := by
      intro i
      have h1 : (c i) ^ 2 ≤ ∑ j, c j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
      have h2 : Real.sqrt ((c i) ^ 2) ≤ Real.sqrt (∑ j, c j ^ 2) := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs] at h2
      exact h2
    simp only [wobCoeffLinf]
    exact ciSup_le hle
  have hexp : -(θ * xstar) + Ceng * θ ^ 2 * v ^ 2 ≤ -u := by
    have hσne : σ ≠ 0 := ne_of_gt hσ
    have hellpos : 0 < wobEll C1 K σ := by
      rw [show wobEll C1 K σ = 1 + wobLogPlus (C1 * K / σ) from by
            unfold wobEll; rw [if_neg hσne]]
      have h2 : 0 ≤ wobLogPlus (C1 * K / σ) := by
        unfold wobLogPlus; exact le_max_right _ _
      linarith
    have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → wobLogPlus x ≤ wobLogPlus y := by
      intro x y hx hxy
      unfold wobLogPlus
      by_cases hx1 : x ≤ 1
      · have hl : Real.log x ≤ 0 := by
          have h := Real.log_le_log hx hx1
          rwa [Real.log_one] at h
        rw [max_eq_right hl]; exact le_max_right _ _
      · push_neg at hx1
        have hl : 0 ≤ Real.log x := by
          have h := Real.log_le_log (by norm_num : (0:ℝ) < 1) (le_of_lt hx1)
          rwa [Real.log_one] at h
        rw [max_eq_left hl]
        exact le_trans (Real.log_le_log hx hxy) (le_max_left _ _)
    have hell_le : wobEll C1eng K σ ≤ wobEll C1 K σ := by
      have hApos : 0 < C1eng * K / σ := div_pos (mul_pos hC1eng hK) hσ
      have hAle : C1eng * K / σ ≤ C1 * K / σ := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC1ge hK.le) hσ.le
      have hlog := hmono hApos hAle
      simp only [wobEll, if_neg hσne] at *
      linarith
    have hWle : W ≤ K * wobEll C1 K σ * wobCoeffLinf c := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hell_le hK.le) hUpos.le
    have hx1 : C * (v * Real.sqrt u) ≤ xstar := by
      rw [hxdef]
      have hnn : 0 ≤ C * (K * wobEll C1 K σ * wobCoeffLinf c * u) :=
        mul_nonneg (le_of_lt hC)
          (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK) (le_of_lt hellpos))
            (le_of_lt hUpos)) (by linarith))
      nlinarith [hnn]
    have hx2 : C * (K * wobEll C1 K σ * wobCoeffLinf c * u) ≤ xstar := by
      rw [hxdef]
      have hnn : 0 ≤ C * (v * Real.sqrt u) :=
        mul_nonneg (le_of_lt hC) (mul_nonneg (le_of_lt hXv) (Real.sqrt_nonneg u))
      nlinarith [hnn]
    have hxstar_sq : 4 * Ceng * v ^ 2 * u ≤ xstar ^ 2 := by
      have hnn : 0 ≤ C * (v * Real.sqrt u) :=
        mul_nonneg (le_of_lt hC) (mul_nonneg (le_of_lt hXv) (Real.sqrt_nonneg u))
      have hsq := mul_self_le_mul_self hnn hx1
      have heq : (C * (v * Real.sqrt u)) * (C * (v * Real.sqrt u)) = C ^ 2 * v ^ 2 * u := by
        have hs : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ u)
        rw [show (C * (v * Real.sqrt u)) * (C * (v * Real.sqrt u))
              = C ^ 2 * v ^ 2 * (Real.sqrt u * Real.sqrt u) by ring, hs]
      have hvu : 0 ≤ v ^ 2 * u := mul_nonneg (sq_nonneg v) (by linarith)
      nlinarith [hsq, heq, hCsq, hvu]
    have hxstar_W : 4 * Ceng * W * u ≤ xstar := by
      have step1 : C * (W * u) ≤ xstar := by
        have hCu : C * (W * u) ≤ C * (K * wobEll C1 K σ * wobCoeffLinf c * u) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
          exact mul_le_mul_of_nonneg_right hWle (by linarith)
        exact le_trans hCu hx2
      have hWu : 0 ≤ W * u := mul_nonneg (le_of_lt hWpos) (by linarith)
      have hCW2 : 4 * Ceng * W * u ≤ C * (W * u) := by
        have h := mul_le_mul_of_nonneg_right hCge hWu
        calc 4 * Ceng * W * u = (4 * Ceng) * (W * u) := by ring
          _ ≤ C * (W * u) := h
      exact le_trans hCW2 step1
    have hxa : 2 * u ≤ (xstar / (2 * Ceng * v ^ 2)) * xstar := by
      rw [div_mul_eq_mul_div]
      have hden : (0:ℝ) < 2 * Ceng * v ^ 2 := mul_pos (mul_pos (by norm_num) hCeng) (pow_pos hXv 2)
      rw [le_div_iff₀ hden]
      have key : 2 * u * (2 * Ceng * v ^ 2) = 4 * Ceng * v ^ 2 * u := by ring
      rw [key, ← pow_two]
      exact hxstar_sq
    have hxb : 2 * u ≤ (1 / (2 * Ceng * W)) * xstar := by
      have hdenW : (0:ℝ) < 2 * Ceng * W := mul_pos (mul_pos (by norm_num) hCeng) hWpos
      have h1 : (1 / (2 * Ceng * W)) * xstar = xstar / (2 * Ceng * W) := by
        rw [one_div, div_eq_mul_inv]; exact mul_comm _ _
      rw [h1, le_div_iff₀ hdenW]
      have key : 2 * u * (2 * Ceng * W) = 4 * Ceng * W * u := by ring
      rw [key]
      exact hxstar_W
    have hA : Ceng * θ ^ 2 * v ^ 2 ≤ θ * xstar / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      have hθa : θ ≤ xstar / (2 * Ceng * v ^ 2) := min_le_left _ _
      have hden : (0:ℝ) < 2 * Ceng * v ^ 2 := mul_pos (mul_pos (by norm_num) hCeng) (pow_pos hXv 2)
      have hkey : θ * (2 * Ceng * v ^ 2) ≤ xstar := (le_div_iff₀ hden).mp hθa
      have hstep : θ * (θ * (2 * Ceng * v ^ 2)) ≤ θ * xstar :=
        mul_le_mul_of_nonneg_left hkey (le_of_lt hθpos)
      have key : Ceng * θ ^ 2 * v ^ 2 * 2 = θ * (θ * (2 * Ceng * v ^ 2)) := by ring
      rw [key]
      exact hstep
    have hB : 2 * u ≤ θ * xstar := by
      show 2 * u ≤ min (xstar / (2 * Ceng * v ^ 2)) (1 / (2 * Ceng * W)) * xstar
      rcases le_total (xstar / (2 * Ceng * v ^ 2)) (1 / (2 * Ceng * W)) with h | h
      · rw [min_eq_left h]; exact hxa
      · rw [min_eq_right h]; exact hxb
    calc -(θ * xstar) + Ceng * θ ^ 2 * v ^ 2 ≤ -(θ * xstar) + θ * xstar / 2 := by
          linarith [hA]
      _ = -(θ * xstar / 2) := by ring
      _ ≤ -u := by linarith [hB]
  obtain ⟨hXvar', hXpsi', hXexit'⟩ :=
    statopia_math_node_879436075_0ea64926 d1 d2 m hd1 hd2 hm Ω μ c hc K σ hK hσ Z hZmeas hZindep hZint hZ2 hZcenter hZpsi hZgramL hZgramR hZsecond
  -- Preserve the individual second-moment and Orlicz scales of the dilated
  -- summands. A total-variance bound alone does not justify the logarithm.
  have hsingle : ∀ i,
      wobMatOpNorm (fun a b => ∫ ω, ∑ k, Xs i ω a k * Xs i ω k b ∂μ)
          ≤ σ ^ 2 * (c i) ^ 2 ∧
      wobPsi1Norm (fun ω => wobMatOpNorm (Xs i ω)) μ
          ≤ ENNReal.ofReal (K * |c i|) := by
    intro i
    by_cases hci : c i = 0
    · have hzero : Xs i = fun _ => 0 := by
        funext ω a b
        dsimp only [Xs]
        cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [hci]
      have hop : wobMatOpNorm (0 : Fin (d1 + d2) → Fin (d1 + d2) → ℝ) = 0 := by
        rw [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
        exact norm_zero
      rw [hzero]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero, hci,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, abs_zero, ENNReal.ofReal_zero]
      constructor
      · exact le_of_eq hop
      · simp only [hop]
        simpa only [zero_mul, ENNReal.ofReal_zero] using
          (statopia_math_node_3919153483_19d29008 Ω μ 0 (by norm_num) (fun _ => (0 : ℝ)))
    · let cs : Fin 1 → ℝ := fun _ => c i
      have hcs : cs ≠ 0 := by
        intro heq
        have := congrFun heq (0 : Fin 1)
        exact hci this
      have hind : iIndepFun (fun _ : Fin 1 => Z i) μ := iIndepFun.of_subsingleton
      have h := statopia_math_node_879436075_0ea64926 d1 d2 1 hd1 hd2 (by norm_num)
        Ω μ cs hcs K σ hK hσ (fun _ => Z i) (fun _ => hZmeas i) hind
        (fun _ => hZint i) (fun _ => hZ2 i) (fun _ => hZcenter i)
        (fun _ => hZpsi i) (fun _ => hZgramL i) (fun _ => hZgramR i) (fun _ => hZsecond i)
      have hL2 : (σ * wobCoeffL2 cs) ^ 2 = σ ^ 2 * (c i) ^ 2 := by
        rw [mul_pow, wobCoeffL2, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (cs j)))]
        simp [cs]
      have hLinf : wobCoeffLinf cs = |c i| := by simp [wobCoeffLinf, cs]
      constructor
      · simpa only [cs, Fin.sum_univ_one, hL2] using h.1
      · simpa only [cs, hLinf] using h.2.1 (0 : Fin 1)
  have hXexit : ∀ ω, wobMatOpNorm (fun a b => ∑ i, c i * Z i ω a b) =
      ⨆ (w : Fin (d1 + d2) → ℝ),
        if (∑ a, w a ^ 2) = 1 then ∑ a, ∑ b, w a * (∑ i, Xs i ω a b) * w b else 0 :=
    hXexit'
  have hmain := heng d1 d2 m hd1 hd2 hm Ω μ Xs hXmeas hXindep hX2 hXself hXcenter hXsq
    c K σ hK hσ (fun i => (hsingle i).1) (fun i => (hsingle i).2)
    xstar θ hxpos hθpos hθbound
  have hset : {ω | xstar < wobMatOpNorm (fun a b => ∑ i, c i * Z i ω a b)}
      = {ω | xstar < ⨆ (w : Fin (d1 + d2) → ℝ),
              if (∑ a, w a ^ 2) = 1 then ∑ a, ∑ b, w a * (∑ i, Xs i ω a b) * w b else 0} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hXexit ω]
  rw [hset]
  refine le_trans hmain ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr hexp
  /- @proof-region region.target-node.session.867e8cef069ffc1b end -/

end Statlib.Imported
end

