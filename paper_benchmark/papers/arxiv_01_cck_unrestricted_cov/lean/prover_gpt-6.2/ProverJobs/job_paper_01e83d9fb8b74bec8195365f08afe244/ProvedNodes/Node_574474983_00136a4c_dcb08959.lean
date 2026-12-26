import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1307437949_9bc0cd2a_9b877d6b
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1780364074_a72177c1_fa09a53e
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_263990347_d47b94e5_1fc866e7
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_4185762474_79df7e26_8e5c65c4

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem gaussian_weighted_remainder_bound_00136a4c : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n m r : ℕ) (U : Fin m → g2Space r)
        (X : Fin n → Ω → g2Space r) (GA : Ω → g2Space r)
        (delta ell tauSq : ℝ),
        0 < m → 0 < r →
        (∀ j : Fin m, ‖U j‖ = 1) →
        (∀ i : Fin n, Measurable (X i)) →
        (∀ i : Fin n, MemLp (X i) 2 P) →
        (∀ i : Fin n, (∫ ω, X i ω ∂P) = 0) →
        Measurable GA → IsGaussian (Measure.map GA P) →
        (∫ ω, GA ω ∂P) = 0 →
        iIndepFun (Sum.elim X (fun _ : Unit => GA)) P →
        0 ≤ delta → 0 < ell → 8 * delta ≤ ell →
        (∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope U (X i ω) ≤ 2 * delta) →
        (1 : ℝ) / 2 ≤ tauSq → tauSq ≤ 5 / 4 →
        let V0 : Ω → g2Space r := fun ω => (∑ i : Fin n, X i ω) + GA ω
        (∀ a c : Fin r,
          covariance (fun ω => V0 ω a) (fun ω => V0 ω c) P =
            if a = c then tauSq else 0) →
        ∀ (sigma : ℝ) (hsigma : 0 < sigma) (b : Fin m → ℝ)
          (alpha : Sum (Fin m) {jk : Fin m × Fin m // 0 < g2Angle U jk.1 jk.2})
          (q : ℕ) (Z : Fin q → Ω → g2Space r) (C : Fin q → Ω → ℝ)
          (d : Fin q → Ω → g2Space r) (G1 : Ω → g2Space r),
          (∀ i : Fin q, Measurable (Z i) ∧ Measurable (C i) ∧ Measurable (d i)) →
          (∀ i : Fin q, ∀ᵐ ω ∂P, |C i ω| ≤ 4 * delta ^ (2 : ℕ)) →
          (∀ i : Fin q, ∀ᵐ ω ∂P, g2Envelope U (d i ω) ≤ 4 * delta) →
          (∀ i : Fin q, MemLp (Z i) 2 P) →
          IndepFun (fun ω (i : Fin q) => Z i ω) V0 P →
          (∀ a c : Fin r,
            (∑ i : Fin q, ∫ ω, Z i ω a * Z i ω c ∂P) = if a = c then 1 else 0) →
          Measurable G1 →
          Measure.map (fun (ω : Ω) (a : Fin r) => G1 ω a) P =
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r →
          IndepFun G1 (fun ω => (V0 ω, fun i : Fin q => (Z i ω, C i ω, d i ω))) P →
          let f := g2Smoother U b ell
          let pi := g2Pi U b ell
          let W : g2Space r → ℝ := match alpha with
            | .inl j => fun x => f x * pi j x
            | .inr jk => fun x => f x * pi jk.val.1 x * pi jk.val.2 x
          let T : g2Space r → (g2Space r → ℝ) → g2Space r → ℝ := fun z w =>
            match alpha with
            | .inl j => g2Directional z (g2Directional z (g2Directional (U j) w))
            | .inr _ => g2Directional z (g2Directional z w)
          let lam : ℝ := match alpha with
            | .inl _ => -1 / ell
            | .inr _ => 2 / ell ^ (2 : ℕ)
          let order : ℕ := match alpha with
            | .inl _ => 3
            | .inr _ => 2
          let M : ℝ := match alpha with
            | .inl _ => ell
            | .inr jk => ell ^ (2 : ℕ) / g2Angle U jk.val.1 jk.val.2
          let Y : Ω → g2Space r := fun ω => V0 ω + sigma • G1 ω
          |lam * (∑ i : Fin q, ∫ ω, C i ω * T (Z i ω) W (Y ω + d i ω) ∂P)| ≤
            K * |lam| * (sigma ^ order)⁻¹ * delta ^ (2 : ℕ) * (r : ℝ) * M := by
  /- @proof-region region.target-node.session.b1a464dcf80d67f0 begin -/
  classical
  obtain ⟨Kc, hKc, hconc⟩ := logistic_weight_concentration_d47b94e5.{u_1}
  refine ⟨4 * Real.exp (5 / 2) * Kc * 6, by positivity, ?_⟩
  intro Ω _ P _ n m r U X GA delta ell tauSq hm hr hU hX hXL hX0 hGA hGAL hGA0 hind
    hdelta hell hwidth henv ht0 ht1 V0 hcov sigma hsigma b alpha q Z C d G1 hZm hC hd hZL
    hZind hZcov hG1 hG1law hG1ind f pi W T lam order M Y
  have hv : Measurable V0 := by
    dsimp [V0]
    fun_prop
  have hY : Measurable Y := by
    dsimp [Y]
    fun_prop
  obtain ⟨hcs, hcp, ⟨B, hB⟩, hshift, _⟩ :=
    logistic_weight_differentials_a72177c1 U b ell hm hr hU hell
  have hW : ContDiff ℝ 3 W := by
    cases alpha with
    | inl j => exact hcs j
    | inr jk => exact hcp jk.val.1 jk.val.2
  have hWB : ∀ k : ℕ, k ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ k W x‖ ≤ B := by
    intro k hk x
    cases alpha with
    | inl j => exact (hB k hk x).1 j
    | inr jk => exact (hB k hk x).2 jk.val.1 jk.val.2
  have hW0 (x : g2Space r) : 0 ≤ W x := by
    have hf : 0 ≤ f x := by
      change 0 ≤ (1 + ∑ j : Fin m, g2FaceExp U b ell j x)⁻¹
      unfold g2FaceExp
      positivity
    have hp (j : Fin m) : 0 ≤ pi j x := by
      change 0 ≤ f x * g2FaceExp U b ell j x
      unfold g2FaceExp
      positivity
    cases alpha with
    | inl j => exact mul_nonneg hf (hp j)
    | inr jk => exact mul_nonneg (mul_nonneg hf (hp jk.val.1)) (hp jk.val.2)
  have hWs (x s : g2Space r) (hs : g2Envelope U s ≤ 4 * delta) :
      W (x + s) ≤ Real.exp (5 / 2) * W x := by
    have hs3 : 3 * g2Envelope U s / ell ≤ 5 / 2 := by
      apply (div_le_iff₀ hell).2
      linarith
    have hs5 : 5 * g2Envelope U s / ell ≤ 5 / 2 := by
      apply (div_le_iff₀ hell).2
      linarith
    cases alpha with
    | inl j =>
      exact ((hshift x s).1 j).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs3) (hW0 x))
    | inr jk =>
      exact ((hshift x s).2 jk.val.1 jk.val.2).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs5) (hW0 x))
  have hM : 0 ≤ M := by
    cases alpha with
    | inl j => exact hell.le
    | inr jk => exact div_nonneg (sq_nonneg ell) jk.property.le
  have hWconc (s : g2Space r) : (∫ ω, W (V0 ω + s) ∂P) ≤ Kc * M := by
    have hc := hconc P n m r U X GA delta ell tauSq hm hr hU hX hXL hX0 hGA hGAL
      hGA0 hind hdelta hell hwidth henv ht0 ht1 hcov b s
    cases alpha with
    | inl j => exact hc.1 j
    | inr jk =>
      simpa only [M, mul_div_assoc] using hc.2 jk.val.1 jk.val.2 jk.property
  let u : g2Space r := match alpha with
    | .inl j => U j
    | .inr _ => U ⟨0, hm⟩
  have hu : ‖u‖ = 1 := by
    cases alpha with
    | inl j => exact hU j
    | inr jk => exact hU ⟨0, hm⟩
  let H2 : g2Space r → Matrix (Fin r) (Fin r) ℝ := fun g =>
    Matrix.vecMulVec (fun a => g a) (fun a => g a) - 1
  let H3 : g2Space r → Matrix (Fin r) (Fin r) ℝ := fun g =>
    g2Dot u g • H2 g - Matrix.vecMulVec (fun a => u a) (fun a => g a) -
      Matrix.vecMulVec (fun a => g a) (fun a => u a)
  let H : g2Space r → Matrix (Fin r) (Fin r) ℝ := match alpha with
    | .inl _ => H3
    | .inr _ => H2
  let Q : g2Space r → g2Space r → ℝ := fun z g =>
    dotProduct (fun a => z a) ((H g).mulVec (fun a => z a))
  have htransfer (a z : g2Space r) :
      (∫ ω, T z W (a + sigma • G1 ω) ∂P) =
        (sigma ^ order)⁻¹ * (∫ ω, W (a + sigma • G1 ω) * Q z (G1 ω) ∂P) := by
    obtain ⟨Kg, hKg, hkernel⟩ := gaussian_derivative_kernels_9bc0cd2a
    have hk := hkernel P r hr G1 hG1 hG1law sigma hsigma a z u hu W hW ⟨B, hWB⟩
    cases alpha with
    | inl j => exact hk.2.1
    | inr jk => exact hk.1
  have hQ (z : g2Space r) : Integrable (fun ω => Q z (G1 ω)) P ∧
      (∫ ω, |Q z (G1 ω)| ∂P) ≤ 6 * ‖z‖ ^ (2 : ℕ) := by
    have hh := gaussian_kernel_absolute_quadratic_moment_79df7e26 P r hr G1 hG1 hG1law z u hu
    cases alpha with
    | inl j => exact hh.2
    | inr jk => exact hh.1
  have hWB0 (x : g2Space r) : ‖W x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hWB 0 (by decide) x
  have hB0 : 0 ≤ B := (norm_nonneg (W 0)).trans (hWB0 0)
  have hZint (i : Fin q) : Integrable (fun ω => ‖Z i ω‖ ^ (2 : ℕ)) P := by
    apply MemLp.integrable_norm_pow _ (by decide)
    simpa using hZL i
  have hZdiag (i : Fin q) (a : Fin r) : Integrable (fun ω => (Z i ω a)^2) P := by
    have hz := (hZm i).1
    apply (hZint i).mono' ((show Measurable (fun ω => (Z i ω a)^2) from by fun_prop).aestronglyMeasurable)
    filter_upwards with ω
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : Fin r => ℝ) (Z i ω)
    rw [he, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (‖Z i ω j‖))
        (Finset.mem_univ a))
  have hZsum : (∑ i : Fin q, ∫ ω, ‖Z i ω‖ ^ (2 : ℕ) ∂P) = (r : ℝ) := by
    calc
      _ = ∑ i : Fin q, ∑ a : Fin r, ∫ ω, (Z i ω a)^2 ∂P := by
        apply Finset.sum_congr rfl
        intro i hi
        simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin r => ℝ), Real.norm_eq_abs, sq_abs]
        exact integral_finset_sum _ (fun a _ => hZdiag i a)
      _ = ∑ a : Fin r, ∑ i : Fin q, ∫ ω, Z i ω a * Z i ω a ∂P := by
        simp only [pow_two]
        exact Finset.sum_comm
      _ = (r : ℝ) := by simp [hZcov]
  have hDstep (k : ℕ) (hk : k < 3) (v : Fin k → g2Space r) (z x : g2Space r) :
      g2Directional z (fun y => iteratedFDeriv ℝ k W y v) x =
        iteratedFDeriv ℝ (k+1) W x (Fin.cons z v) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => g2Space r) ℝ v
    have hk' : (k : WithTop ℕ∞) < 3 := by exact_mod_cast hk
    have hdif := (hW.differentiable_iteratedFDeriv hk' x).hasFDerivAt
    have hc := (L.hasFDerivAt.comp x hdif).fderiv
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    change fderiv ℝ (L ∘ fun y => iteratedFDeriv ℝ k W y) x z = _
    rw [hc]
    rfl
  have hT2 (z x : g2Space r) :
      g2Directional z (g2Directional z W) x =
        iteratedFDeriv ℝ 2 W x (Fin.cons z (fun _ : Fin 1 => z)) := by
    have h1 : g2Directional z W = fun x => iteratedFDeriv ℝ 1 W x (fun _ => z) := by
      funext x
      rw [iteratedFDeriv_one_apply]
      rfl
    conv_lhs => arg 2; rw [h1]
    exact hDstep 1 (by decide) _ z x
  have hT3 (z x : g2Space r) :
      g2Directional z (g2Directional z (g2Directional u W)) x =
        iteratedFDeriv ℝ 3 W x (Fin.cons z (Fin.cons z (fun _ : Fin 1 => u))) := by
    have h1 : g2Directional u W = fun x => iteratedFDeriv ℝ 1 W x (fun _ => u) := by
      funext x
      rw [iteratedFDeriv_one_apply]
      rfl
    have h2 : g2Directional z (g2Directional u W) =
        fun x => iteratedFDeriv ℝ 2 W x (Fin.cons z (fun _ => u)) := by
      rw [h1]
      funext x
      exact hDstep 1 (by decide) _ z x
    rw [h2]
    exact hDstep 2 (by decide) _ z x
  have hTbound (z x : g2Space r) : ‖T z W x‖ ≤ B * ‖z‖ ^ (2 : ℕ) := by
    cases alpha with
    | inl j =>
      change ‖g2Directional z (g2Directional z (g2Directional u W)) x‖ ≤ _
      rw [hT3]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp [hu, pow_two, ← mul_assoc]
      gcongr
      exact hWB 3 (by decide) x
    | inr jk =>
      change ‖g2Directional z (g2Directional z W) x‖ ≤ _
      rw [hT2]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_succ]
      simp [pow_two, ← mul_assoc]
      gcongr
      exact hWB 2 (by decide) x
  have hTm : Continuous (fun p : g2Space r × g2Space r => T p.1 W p.2) := by
    cases alpha with
    | inl j =>
      change Continuous (fun p : g2Space r × g2Space r =>
        g2Directional p.1 (g2Directional p.1 (g2Directional u W)) p.2)
      simp_rw [hT3]
      have hc := hW.continuous_iteratedFDeriv (m := 3) (by decide)
      have hd : Continuous (fun p : g2Space r × g2Space r =>
          (Fin.cons p.1 (Fin.cons p.1 (fun _ : Fin 1 => u)) : Fin 3 → g2Space r)) := by
        apply continuous_pi
        intro i
        fin_cases i
        · change Continuous (fun p : g2Space r × g2Space r => p.1)
          fun_prop
        · change Continuous (fun p : g2Space r × g2Space r => p.1)
          fun_prop
        · change Continuous (fun _ : g2Space r × g2Space r => u)
          fun_prop
      fun_prop
    | inr jk =>
      change Continuous (fun p : g2Space r × g2Space r =>
        g2Directional p.1 (g2Directional p.1 W) p.2)
      simp_rw [hT2]
      have hc := hW.continuous_iteratedFDeriv (m := 2) (by decide)
      have hd : Continuous (fun p : g2Space r × g2Space r =>
          (Fin.cons p.1 (fun _ : Fin 1 => p.1) : Fin 2 → g2Space r)) := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      fun_prop
  have hQm : Measurable (fun p : g2Space r × g2Space r => Q p.1 p.2) := by
    cases alpha <;>
      simp only [Q, H, H2, H3, g2Dot, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.smul_apply] <;> fun_prop
  have hlawprod {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
      {F : Ω → A} {L : Ω → D} (hF : Measurable F) (hL : Measurable L)
      (hi : IndepFun F L P) {φ : A × D → ℝ} (hφ : Measurable φ) :
      (∫ ω, φ (F ω, L ω) ∂P) =
        ∫ p : Ω × Ω, φ (F p.1, L p.2) ∂(P.prod P) := by
    rw [← integral_map (hF.prodMk hL).aemeasurable hφ.aestronglyMeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hL.aemeasurable).mp hi,
      Measure.map_prod_map P P hF hL,
      integral_map (hF.prodMap hL).aemeasurable hφ.aestronglyMeasurable]
    rfl
  have hprodInt {F : Ω × Ω → ℝ} (hF : Measurable F)
      (hFi : ∀ᵐ x ∂P, Integrable (fun y => F (x,y)) P)
      {g : Ω → ℝ} (hg : Integrable g P)
      (hb : ∀ᵐ x ∂P, (∫ y, ‖F (x,y)‖ ∂P) ≤ g x) : Integrable F (P.prod P) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨hFi, hg.mono' ?_ ?_⟩
    · exact hF.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [hb] with x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hbounded {F : Ω → ℝ} (hF : Measurable F) (c : ℝ)
      (hc : ∀ x, ‖F x‖ ≤ c) : Integrable F P :=
    (integrable_const c).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hc)
  let Qp (i : Fin q) (p : Ω × Ω) : ℝ := Q (Z i p.1) (G1 p.2)
  have hQpm (i : Fin q) : Measurable (Qp i) := by
    have hz := (hZm i).1
    exact hQm.comp ((hz.comp measurable_fst).prodMk (hG1.comp measurable_snd))
  have hQpi (i : Fin q) : Integrable (Qp i) (P.prod P) := by
    apply hprodInt (hQpm i) (Filter.Eventually.of_forall (fun x => (hQ (Z i x)).1))
      ((hZint i).const_mul 6)
    exact Filter.Eventually.of_forall (fun x => by
      simpa only [Qp, Real.norm_eq_abs] using (hQ (Z i x)).2)
  let Frozen (i : Fin q) (ω : Ω) := (V0 ω, Z i ω, C i ω, d i ω)
  have hFrozen (i : Fin q) : Measurable (Frozen i) := by
    obtain ⟨hz, hc, hd'⟩ := hZm i
    dsimp [Frozen]
    fun_prop
  have hFrozenInd (i : Fin q) : IndepFun (Frozen i) G1 P := by
    exact hG1ind.symm.comp
      (show Measurable (fun p : g2Space r × (Fin q → g2Space r × ℝ × g2Space r) =>
        (p.1, p.2 i)) from by fun_prop) measurable_id
  let Fx (i : Fin q) (p : Ω × Ω) := V0 p.1 + d i p.1 + sigma • G1 p.2
  have hFxm (i : Fin q) : Measurable (Fx i) := by
    have hd' := (hZm i).2.2
    dsimp [Fx]
    fun_prop
  let A (i : Fin q) (p : Ω × Ω) : ℝ := C i p.1 * T (Z i p.1) W (Fx i p)
  let J (i : Fin q) (p : Ω × Ω) : ℝ := C i p.1 * W (Fx i p) * Qp i p
  have hAm (i : Fin q) : Measurable (A i) := by
    obtain ⟨hz, hc, _⟩ := hZm i
    exact (hc.comp measurable_fst).mul
      (hTm.measurable.comp ((hz.comp measurable_fst).prodMk (hFxm i)))
  have hJm (i : Fin q) : Measurable (J i) := by
    have hc := (hZm i).2.1
    exact ((hc.comp measurable_fst).mul (hW.continuous.measurable.comp (hFxm i))).mul (hQpm i)
  have hAi (i : Fin q) : Integrable (A i) (P.prod P) := by
    have hAb (x y : Ω) : ‖A i (x,y)‖ ≤ |C i x| * (B * ‖Z i x‖ ^ (2 : ℕ)) := by
      dsimp only [A]
      rw [norm_mul, Real.norm_eq_abs (C i x)]
      exact mul_le_mul_of_nonneg_left (hTbound _ _) (abs_nonneg _)
    have hf (x : Ω) : Integrable (fun y => A i (x,y)) P := by
      apply hbounded ((hAm i).comp (by fun_prop)) _
      exact hAb x
    apply hprodInt (hAm i) (Filter.Eventually.of_forall hf)
      ((hZint i).const_mul (4 * delta ^ (2 : ℕ) * B))
    filter_upwards [hC i] with x hcx
    calc
      (∫ y, ‖A i (x,y)‖ ∂P) ≤ ∫ _ : Ω, |C i x| * (B * ‖Z i x‖ ^ (2 : ℕ)) ∂P :=
        integral_mono_ae (hf x).norm (integrable_const _) (Filter.Eventually.of_forall (hAb x))
      _ = |C i x| * (B * ‖Z i x‖ ^ (2 : ℕ)) := by simp
      _ ≤ 4 * delta ^ (2 : ℕ) * B * ‖Z i x‖ ^ (2 : ℕ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcx (by positivity)
  have hJi (i : Fin q) : Integrable (J i) (P.prod P) := by
    have hJb (x y : Ω) : ‖J i (x,y)‖ ≤ (|C i x| * B) * ‖Qp i (x,y)‖ := by
      dsimp only [J]
      rw [norm_mul, norm_mul, Real.norm_eq_abs (C i x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hWB0 _) (abs_nonneg _)) (norm_nonneg _)
    have hf (x : Ω) : Integrable (fun y => J i (x,y)) P :=
      ((hQ (Z i x)).1.norm.const_mul (|C i x| * B)).mono'
        ((hJm i).comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall (hJb x))
    apply hprodInt (hJm i) (Filter.Eventually.of_forall hf)
      ((hZint i).const_mul (4 * delta ^ (2 : ℕ) * B * 6))
    filter_upwards [hC i] with x hcx
    calc
      (∫ y, ‖J i (x,y)‖ ∂P) ≤ ∫ y, (|C i x| * B) * ‖Qp i (x,y)‖ ∂P :=
        integral_mono_ae (hf x).norm ((hQ (Z i x)).1.norm.const_mul _)
          (Filter.Eventually.of_forall (hJb x))
      _ = (|C i x| * B) * ∫ y, |Q (Z i x) (G1 y)| ∂P := by
        simp only [integral_const_mul, Qp, Real.norm_eq_abs]
      _ ≤ 4 * delta ^ (2 : ℕ) * B * 6 * ‖Z i x‖ ^ (2 : ℕ) := by
        rw [mul_assoc (4 * delta ^ (2 : ℕ) * B)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcx hB0) (hQ _).2
          (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)
  have hId (i : Fin q) :
      (∫ ω, C i ω * T (Z i ω) W (Y ω + d i ω) ∂P) =
        (sigma ^ order)⁻¹ * ∫ p, J i p ∂(P.prod P) := by
    let φ : (g2Space r × g2Space r × ℝ × g2Space r) × g2Space r → ℝ := fun p =>
      p.1.2.2.1 * T p.1.2.1 W (p.1.1 + p.1.2.2.2 + sigma • p.2)
    have hφ : Measurable φ := by
      have hm1 : Measurable (fun p : (g2Space r × g2Space r × ℝ × g2Space r) ×
          g2Space r => p.1.2.2.1) := by fun_prop
      have hm2 : Measurable (fun p : (g2Space r × g2Space r × ℝ × g2Space r) ×
          g2Space r => (p.1.2.1, p.1.1 + p.1.2.2.2 + sigma • p.2)) := by fun_prop
      exact hm1.mul (hTm.measurable.comp hm2)
    have hl := hlawprod (hFrozen i) hG1 (hFrozenInd i) hφ
    have hadd (ω : Ω) : Y ω + d i ω = V0 ω + d i ω + sigma • G1 ω := by
      dsimp [Y]
      abel
    simp_rw [hadd]
    change (∫ ω, φ (Frozen i ω, G1 ω) ∂P) = _
    rw [hl]
    change (∫ p, A i p ∂(P.prod P)) = _
    rw [integral_prod _ (hAi i), integral_prod _ (hJi i), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A, J, Fx, Qp]
    simp only [mul_assoc, integral_const_mul]
    rw [htransfer]
    ring
  let L (i : Fin q) (p : Ω × Ω) := W (V0 p.1 + sigma • G1 p.2) * |Qp i p|
  have hLm (i : Fin q) : Measurable (L i) := by
    have hm : Measurable (fun p : Ω × Ω => V0 p.1 + sigma • G1 p.2) := by fun_prop
    exact (hW.continuous.measurable.comp hm).mul (hQpm i).abs
  have hLi (i : Fin q) : Integrable (L i) (P.prod P) := by
    apply ((hQpi i).abs.const_mul B).mono' (hLm i).aestronglyMeasurable
    filter_upwards with p
    dsimp only [L]
    rw [norm_mul, Real.norm_eq_abs |Qp i p|, abs_abs]
    exact mul_le_mul_of_nonneg_right (hWB0 _) (abs_nonneg _)
  have hJL (i : Fin q) :
      |∫ p, J i p ∂(P.prod P)| ≤ (4 * delta ^ (2 : ℕ) * Real.exp (5 / 2)) *
        ∫ p, L i p ∂(P.prod P) := by
    rw [← integral_const_mul]
    have hab : |∫ p, J i p ∂(P.prod P)| ≤ ∫ p, ‖J i p‖ ∂(P.prod P) := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (J i) (μ := P.prod P))
    refine hab.trans ?_
    apply integral_mono_ae (hJi i).norm ((hLi i).const_mul _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hC i),
      Measure.quasiMeasurePreserving_fst.ae (hd i)] with p hcp hdp
    have hh : Fx i p = (V0 p.1 + sigma • G1 p.2) + d i p.1 := by
      dsimp [Fx]
      abel
    dsimp only [J, L]
    rw [hh, norm_mul, norm_mul, Real.norm_eq_abs (C i p.1), Real.norm_eq_abs (Qp i p),
      Real.norm_eq_abs (W _), abs_of_nonneg (hW0 _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by rw [mul_assoc]; exact mul_le_mul hcp (hWs _ _ hdp) (hW0 _) (by positivity))
      (abs_nonneg _)
  have hZVi (i : Fin q) : IndepFun V0 (Z i) P := by
    exact hZind.symm.comp measurable_id
      (show Measurable (fun g : Fin q → g2Space r => g i) from by fun_prop)
  have hLbd (i : Fin q) : (∫ p, L i p ∂(P.prod P)) ≤
      (Kc * M) * (6 * ∫ x, ‖Z i x‖ ^ (2 : ℕ) ∂P) := by
    have hf (y : Ω) : (∫ x, L i (x,y) ∂P) =
          (∫ x, W (V0 x + sigma • G1 y) ∂P) * (∫ x, |Qp i (x,y)| ∂P) := by
      let a (v : g2Space r) := W (v + sigma • G1 y)
      let b' (z : g2Space r) := |Q z (G1 y)|
      have ha : Measurable a := by
        dsimp only [a]
        exact hW.continuous.measurable.comp (by fun_prop)
      have hb : Measurable b' := by
        have hm : Measurable (fun z : g2Space r => (z, G1 y)) := by fun_prop
        exact (hQm.comp hm).abs
      have hi := (hZVi i).comp ha hb
      exact hi.integral_mul_eq_mul_integral (ha.comp hv).aestronglyMeasurable
        (hb.comp (hZm i).1).aestronglyMeasurable
    calc
      _ = ∫ y, ∫ x, L i (x,y) ∂P ∂P := integral_prod_symm _ (hLi i)
      _ ≤ ∫ y, (Kc * M) * (∫ x, |Qp i (x,y)| ∂P) ∂P := by
        apply integral_mono_ae (hLi i).integral_prod_right
          ((hQpi i).abs.integral_prod_right.const_mul _)
        filter_upwards with y
        rw [hf y]
        exact mul_le_mul_of_nonneg_right (hWconc _) (integral_nonneg (fun _ => abs_nonneg _))
      _ = (Kc * M) * (∫ x, ∫ y, |Qp i (x,y)| ∂P ∂P) := by
        rw [integral_const_mul, ← integral_prod_symm _ (hQpi i).abs,
          integral_prod _ (hQpi i).abs]
      _ ≤ (Kc * M) * (6 * ∫ x, ‖Z i x‖ ^ (2 : ℕ) ∂P) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hKc.le hM)
        rw [← integral_const_mul]
        exact integral_mono_ae (hQpi i).abs.integral_prod_left ((hZint i).const_mul 6)
          (Filter.Eventually.of_forall (fun x => (hQ (Z i x)).2))
  have hscale : 0 ≤ (sigma ^ order)⁻¹ := by positivity
  have hcoef : 0 ≤ 4 * delta ^ (2 : ℕ) * Real.exp (5 / 2) := by positivity
  rw [abs_mul]
  calc
    _ ≤ |lam| * ∑ i : Fin q, |∫ ω, C i ω * T (Z i ω) W (Y ω + d i ω) ∂P| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |lam| * ∑ i : Fin q,
        ((sigma ^ order)⁻¹ * ((4 * delta ^ (2 : ℕ) * Real.exp (5 / 2)) * (Kc * M) * 6)) *
          (∫ ω, ‖Z i ω‖ ^ (2 : ℕ) ∂P) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      rw [hId i, abs_mul, abs_of_nonneg hscale]
      apply (mul_le_mul_of_nonneg_left (hJL i) hscale).trans
      calc
        _ ≤ (sigma ^ order)⁻¹ * ((4 * delta ^ (2 : ℕ) * Real.exp (5 / 2)) *
            ((Kc * M) * (6 * ∫ ω, ‖Z i ω‖ ^ (2 : ℕ) ∂P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLbd i) hcoef) hscale
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, hZsum]; ring
  /- @proof-region region.target-node.session.b1a464dcf80d67f0 end -/

end Statlib.Imported

