import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_3126853463_c0260a94_af36d7d8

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
theorem logistic_weight_concentration_d47b94e5 : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n m r : ℕ) (U : Fin m → g2Space r)
        (X : Fin n → Ω → g2Space r) (G : Ω → g2Space r)
        (delta ell tauSq : ℝ),
        0 < m → 0 < r →
        (∀ j : Fin m, ‖U j‖ = 1) →
        (∀ i : Fin n, Measurable (X i)) →
        (∀ i : Fin n, MemLp (X i) 2 P) →
        (∀ i : Fin n, (∫ ω, X i ω ∂P) = 0) →
        Measurable G → IsGaussian (Measure.map G P) →
        (∫ ω, G ω ∂P) = 0 →
        iIndepFun (Sum.elim X (fun _ : Unit => G)) P →
        0 ≤ delta → 0 < ell → 8 * delta ≤ ell →
        (∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope U (X i ω) ≤ 2 * delta) →
        (1 : ℝ) / 2 ≤ tauSq → tauSq ≤ 5 / 4 →
        let V : Ω → g2Space r := fun ω => (∑ i : Fin n, X i ω) + G ω
        (∀ a c : Fin r,
          covariance (fun ω => V ω a) (fun ω => V ω c) P =
            if a = c then tauSq else 0) →
        ∀ (b : Fin m → ℝ) (x : g2Space r),
          let f := g2Smoother U b ell
          let pi := g2Pi U b ell
          let Wsingle := fun (j : Fin m) (y : g2Space r) => f y * pi j y
          let Wpair := fun (j k : Fin m) (y : g2Space r) => f y * pi j y * pi k y
          (∀ j : Fin m, (∫ ω, Wsingle j (V ω + x) ∂P) ≤ K * ell) ∧
          (∀ j k : Fin m,
            let nu := g2Angle U j k
            0 < nu → (∫ ω, Wpair j k (V ω + x) ∂P) ≤ K * ell ^ (2 : ℕ) / nu) := by
  /- @proof-region region.target-node.session.0e91465114142405 begin -/
  classical
  obtain ⟨C, hC, hbox⟩ := projected_small_boxes_c0260a94
  refine ⟨128 * C, by positivity, ?_⟩
  intro Ω _ P _ n m r U X G delta ell tauSq hm hr hU hXm hXlp hX0 hGm hGg hG0 hind hd he hde henv htL htR V hcov b x
  dsimp only
  have hVm : Measurable V := (Finset.measurable_sum _ fun i _ => hXm i).add hGm
  have hdotm (u : g2Space r) : Measurable (g2Dot u) := by
    unfold g2Dot
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) a).measurable
  have hdotadd (u v w : g2Space r) : g2Dot u (v + w) = g2Dot u v + g2Dot u w := by
    unfold g2Dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change u a * (v a + w a) = _
    ring
  have hdotcomm (u v : g2Space r) : g2Dot u v = g2Dot v u := by
    unfold g2Dot
    simp only [mul_comm]
  have hdotself (j : Fin m) : g2Dot (U j) (U j) = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin r => ℝ) (U j)
    simp only [hU j, one_pow, Real.norm_eq_abs, sq_abs] at h
    simpa only [g2Dot, pow_two] using h.symm
  let T (j : Fin m) (ω : Ω) := g2Dot (U j) (V ω) - (b j - g2Dot (U j) x)
  have hTm (j : Fin m) : Measurable (T j) := ((hdotm _).comp hVm).sub measurable_const
  let E (j : Fin m) (ω : Ω) := g2FaceExp U b ell j (V ω + x)
  have hE (j : Fin m) (ω : Ω) : E j ω = Real.exp (T j ω / ell) := by
    unfold E T g2FaceExp
    rw [hdotadd]
    congr 2
    ring
  have hEp (j : Fin m) (ω : Ω) : 0 < E j ω := by rw [hE]; positivity
  have hEm (j : Fin m) : Measurable (E j) := by
    simp only [funext (hE j)]
    exact Real.continuous_exp.measurable.comp ((hTm j).div_const ell)
  let D (ω : Ω) := 1 + ∑ j, E j ω
  have hDm : Measurable D := measurable_const.add (Finset.measurable_sum _ fun j _ => hEm j)
  have hD1 (ω : Ω) : 1 ≤ D ω := by
    dsimp [D]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hEp j ω).le)]
  have hDp (ω : Ω) : 0 < D ω := by linarith [hD1 ω]
  have hDE (j : Fin m) (ω : Ω) : E j ω ≤ D ω := by
    have h := Finset.single_le_sum (f := fun j => E j ω) (fun i _ => (hEp i ω).le) (Finset.mem_univ j)
    dsimp [D]
    linarith
  have decay (w : ℝ) (j : Fin m) (ω : Ω) (h₁ : w ≤ E j ω) (h₂ : w ≤ (E j ω)⁻¹) :
      w ≤ Real.exp (-(|T j ω| / ell)) := by
    by_cases h : 0 ≤ T j ω
    · rwa [abs_of_nonneg h, Real.exp_neg, ← hE]
    · rwa [abs_of_nonpos (le_of_not_ge h), neg_div, neg_neg, ← hE]
  let rows (d : ℕ) (row : Fin d → Fin m) : Matrix (Fin d) (Fin r) ℝ := fun a i => U (row a) i
  have hgram (d : ℕ) (row : Fin d → Fin m) (a c : Fin d) :
      (rows d row * (rows d row).transpose) a c = g2Dot (U (row a)) (U (row c)) := by
    rw [Matrix.mul_apply]
    rfl
  have shellBound (d : ℕ) (hdim : d = 1 ∨ d = 2) (row : Fin d → Fin m)
      (hrow : ∀ a c : Fin d, a ≠ c → |g2Dot (U (row a)) (U (row c))| < 1)
      (A : ℝ) (hA : 0 < A)
      (hdet : Real.sqrt (Matrix.det (rows d row * (rows d row).transpose)) = A)
      (W : Ω → ℝ) (hWm : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
      (hW : ∀ a ω, W ω ≤ Real.exp (-(|T (row a) ω| / ell))) :
      (∫ ω, W ω ∂P) ≤ 2 * (C * (8 * ell) ^ d / A) := by
    let R (k : ℕ) : ℝ := 8 * ell * ((k : ℝ) + 1)
    let B (k : ℕ) : Set Ω := {ω | ‖fun a : Fin d => T (row a) ω‖ ≤ R k}
    have hR (k : ℕ) : ell ≤ R k := by
      have hk : 0 ≤ (k : ℝ) := by positivity
      dsimp [R]
      nlinarith
    have hBP (k : ℕ) : P.real (B k) ≤ C * R k ^ d / A := by
      have h := hbox P n m r U X G delta (R k) tauSq hm hr hU hXm hXlp hX0 hGm hGg hG0
        hind hd (he.trans_le (hR k)) (hde.trans (hR k)) henv htL htR hcov d hdim row hrow
        (fun a => b (row a) - g2Dot (U (row a)) x)
      change P.real (B k) ≤ C * R k ^ d / Real.sqrt (Matrix.det (rows d row * (rows d row).transpose)) at h
      rwa [hdet] at h
    have hBm (k : ℕ) : MeasurableSet (B k) :=
      measurableSet_le (measurable_pi_lambda _ fun a => hTm (row a)).norm measurable_const
    let F (k : ℕ) : Ω → ENNReal := (B k).indicator (fun _ => ENNReal.ofReal ((1 / 8 : ℝ) ^ k))
    have hF (k : ℕ) : Measurable (F k) := measurable_const.indicator (hBm k)
    have hexp : Real.exp (-8) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      linarith [Real.add_one_le_exp 8]
    have hpoint (ω : Ω) : ENNReal.ofReal (W ω) ≤ ∑' k, F k ω := by
      have hex : ∃ k, ω ∈ B k := by
        obtain ⟨k, hk⟩ := exists_nat_ge (‖fun a : Fin d => T (row a) ω‖ / (8 * ell))
        have h := (div_le_iff₀ (by positivity : 0 < 8 * ell)).mp hk
        refine ⟨k, ?_⟩
        change ‖fun a : Fin d => T (row a) ω‖ ≤ 8 * ell * ((k : ℝ) + 1)
        linarith
      let k := Nat.find hex
      have hk : ω ∈ B k := Nat.find_spec hex
      have hwk : W ω ≤ (1 / 8 : ℝ) ^ k := by
        rcases hK : k with _ | l
        · obtain ⟨a⟩ : Nonempty (Fin d) := by rcases hdim with rfl | rfl <;> infer_instance
          have hh : Real.exp (-(|T (row a) ω| / ell)) ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr (by have := div_nonneg (abs_nonneg (T (row a) ω)) he.le; linarith)
          simpa only [pow_zero, Real.exp_zero] using (hW a ω).trans hh
        · have hlt : l < Nat.find hex := by change l < k; rw [hK]; omega
          have hn := Nat.find_min hex hlt
          have hrn : 0 ≤ R l := he.le.trans (hR l)
          change ¬ ‖fun a : Fin d => T (row a) ω‖ ≤ R l at hn
          rw [pi_norm_le_iff_of_nonneg hrn] at hn
          push_neg at hn
          obtain ⟨a, ha⟩ := hn
          rw [Real.norm_eq_abs] at ha
          have hh : (l.succ : ℝ) * 8 ≤ |T (row a) ω| / ell := by
            apply (le_div_iff₀ he).2
            dsimp [R] at ha
            push_cast
            linarith
          calc
            W ω ≤ Real.exp (-(|T (row a) ω| / ell)) := hW a ω
            _ ≤ Real.exp ((l.succ : ℝ) * (-8)) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (-8) ^ l.succ := Real.exp_nat_mul _ _
            _ ≤ (1 / 8 : ℝ) ^ l.succ := pow_le_pow_left₀ (by positivity) hexp _
      calc
        ENNReal.ofReal (W ω) ≤ F k ω := by simpa [F, hk] using ENNReal.ofReal_le_ofReal hwk
        _ ≤ ∑' k, F k ω := ENNReal.le_tsum k
    have hpoly (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have hnon : 0 ≤ (k : ℝ) := by positivity
        calc
          ((k : ℝ) + 1 + 1) ^ 2 ≤ (2 * ((k : ℝ) + 1)) ^ 2 := by
            apply pow_le_pow_left₀ <;> linarith
          _ = ((k : ℝ) + 1) ^ 2 * 4 := by ring
          _ ≤ (4 : ℝ) ^ k * 4 := by gcongr
    let L := C * (8 * ell) ^ d / A
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hcoef (k : ℕ) : (1 / 8 : ℝ) ^ k * (C * R k ^ d / A) ≤ L * (1 / 2 : ℝ) ^ k := by
      have hpoly' : ((k : ℝ) + 1) ^ d ≤ (4 : ℝ) ^ k := by
        rcases hdim with h | h
        · rw [h, pow_one]
          have hk : 0 ≤ (k : ℝ) := by positivity
          exact (by nlinarith [sq_nonneg (k : ℝ)] : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2).trans (hpoly k)
        · simpa only [h] using hpoly k
      calc
        (1 / 8 : ℝ) ^ k * (C * R k ^ d / A) = L * ((1 / 8 : ℝ) ^ k * ((k : ℝ) + 1) ^ d) := by
          dsimp [L, R]
          rw [mul_pow]
          ring
        _ ≤ L * ((1 / 8 : ℝ) ^ k * 4 ^ k) := by gcongr
        _ = L * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hterm (k : ℕ) : (∫⁻ ω, F k ω ∂P) ≤ ENNReal.ofReal (L * (1 / 2 : ℝ) ^ k) := by
      rw [show F k = (B k).indicator (fun _ => ENNReal.ofReal ((1 / 8 : ℝ) ^ k)) from rfl,
        lintegral_indicator (hBm k), lintegral_const, Measure.restrict_apply_univ,
        ← ofReal_measureReal (μ := P) (s := B k), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hBP k) (by positivity)).trans (hcoef k))
    have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
    have hs := summable_geometric_of_norm_lt_one hhalf
    have htotal : (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) ≤ ENNReal.ofReal (2 * L) := calc
      _ ≤ ∫⁻ ω, ∑' k, F k ω ∂P := lintegral_mono hpoint
      _ = ∑' k, ∫⁻ ω, F k ω ∂P := lintegral_tsum (fun k => (hF k).aemeasurable)
      _ ≤ ∑' k, ENNReal.ofReal (L * (1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * L) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left L),
          hs.tsum_mul_left L, tsum_geometric_of_norm_lt_one hhalf]
        congr 1
        ring
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hW0) hWm.aestronglyMeasurable]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * L)] at h
  let S (ω : Ω) := (D ω)⁻¹
  let Q (j : Fin m) (ω : Ω) := S ω * E j ω
  have hSm : Measurable S := hDm.inv
  have hQm (j : Fin m) : Measurable (Q j) := hSm.mul (hEm j)
  have hS0 (ω : Ω) : 0 ≤ S ω := inv_nonneg.mpr (hDp ω).le
  have hS1 (ω : Ω) : S ω ≤ 1 := by
    simpa [S] using (inv_le_inv₀ (hDp ω) (by norm_num : (0 : ℝ) < 1)).2 (hD1 ω)
  have hQ0 (j : Fin m) (ω : Ω) : 0 ≤ Q j ω := mul_nonneg (hS0 ω) (hEp j ω).le
  have hQ1 (j : Fin m) (ω : Ω) : Q j ω ≤ 1 := calc
    Q j ω ≤ S ω * D ω := mul_le_mul_of_nonneg_left (hDE j ω) (hS0 ω)
    _ = 1 := inv_mul_cancel₀ (hDp ω).ne'
  have hQE (j : Fin m) (ω : Ω) : Q j ω ≤ E j ω := calc
    Q j ω ≤ 1 * E j ω := mul_le_mul_of_nonneg_right (hS1 ω) (hEp j ω).le
    _ = E j ω := one_mul _
  have boundInv (w : ℝ) (j : Fin m) (ω : Ω) (hw : w * E j ω ≤ 1) : w ≤ (E j ω)⁻¹ := by
    simpa only [one_div] using (le_div_iff₀ (hEp j ω)).2 hw
  have hsingle (j : Fin m) (ω : Ω) : S ω * Q j ω ≤ Real.exp (-(|T j ω| / ell)) := by
    apply decay _ j ω
    · calc
        S ω * Q j ω ≤ 1 * Q j ω := mul_le_mul_of_nonneg_right (hS1 ω) (hQ0 j ω)
        _ ≤ E j ω := by simpa only [one_mul] using hQE j ω
    · apply boundInv _ j ω
      calc
        (S ω * Q j ω) * E j ω = Q j ω * Q j ω := by dsimp [Q]; ring
        _ ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hQ1 j ω) (hQ1 j ω) (hQ0 j ω) (by norm_num : (0 : ℝ) ≤ 1)
  have hpair (j k : Fin m) (ω : Ω) : S ω * Q j ω * Q k ω ≤ Real.exp (-(|T j ω| / ell)) := by
    have haux : S ω * Q j ω * Q k ω ≤ S ω * Q j ω := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hQ1 k ω) (mul_nonneg (hS0 ω) (hQ0 j ω))
    exact haux.trans (hsingle j ω)
  constructor
  · intro j
    let row : Fin 1 → Fin m := fun _ => j
    have hrow (a c : Fin 1) (hac : a ≠ c) : |g2Dot (U (row a)) (U (row c))| < 1 :=
      (hac (Subsingleton.elim a c)).elim
    have hsdet : Real.sqrt (Matrix.det (rows 1 row * (rows 1 row).transpose)) = 1 := by
      rw [Matrix.det_fin_one, hgram, hdotself, Real.sqrt_one]
    have h := shellBound 1 (Or.inl rfl) row hrow 1 (by norm_num) hsdet
      (fun ω => S ω * Q j ω) (hSm.mul (hQm j)) (fun ω => mul_nonneg (hS0 ω) (hQ0 j ω))
      (fun _ ω => hsingle j ω)
    change (∫ ω, S ω * Q j ω ∂P) ≤ 128 * C * ell
    refine h.trans ?_
    simp only [pow_one, div_one]
    nlinarith [mul_pos hC he]
  · intro j k hnu
    let row : Fin 2 → Fin m := Fin.cases j (fun _ => k)
    have hrow0 : row 0 = j := Fin.cases_zero
    have hrow1 : row 1 = k := Fin.cases_succ (0 : Fin 1)
    have hρ : |g2Dot (U j) (U k)| < 1 := by
      have hh : 0 < 1 - g2Dot (U j) (U k) ^ 2 := Real.sqrt_pos.mp hnu
      rw [abs_lt]
      constructor
      · by_contra! h
        nlinarith [mul_nonneg (show 0 ≤ -(g2Dot (U j) (U k) + 1) by linarith)
          (show 0 ≤ 1 - g2Dot (U j) (U k) by linarith)]
      · by_contra! h
        nlinarith [mul_nonneg (show 0 ≤ g2Dot (U j) (U k) - 1 by linarith)
          (show 0 ≤ g2Dot (U j) (U k) + 1 by linarith)]
    have hrow (a c : Fin 2) (hac : a ≠ c) : |g2Dot (U (row a)) (U (row c))| < 1 := by
      fin_cases a <;> fin_cases c
      · exact (hac rfl).elim
      · simpa only [hrow0, hrow1] using hρ
      · change |g2Dot (U k) (U j)| < 1
        rwa [hdotcomm]
      · exact (hac rfl).elim
    have hpdet : Real.sqrt (Matrix.det (rows 2 row * (rows 2 row).transpose)) = g2Angle U j k := by
      rw [Matrix.det_fin_two]
      simp only [hgram, hrow0, hrow1, hdotself, one_mul, g2Angle]
      rw [hdotcomm (U k) (U j), pow_two]
    have hwdec (a : Fin 2) (ω : Ω) : S ω * Q j ω * Q k ω ≤ Real.exp (-(|T (row a) ω| / ell)) := by
      fin_cases a
      · simpa only [hrow0] using hpair j k ω
      · change S ω * Q j ω * Q k ω ≤ Real.exp (-(|T k ω| / ell))
        rw [show S ω * Q j ω * Q k ω = S ω * Q k ω * Q j ω by ring]
        exact hpair k j ω
    have h := shellBound 2 (Or.inr rfl) row hrow (g2Angle U j k) hnu hpdet
      (fun ω => S ω * Q j ω * Q k ω) ((hSm.mul (hQm j)).mul (hQm k))
      (fun ω => mul_nonneg (mul_nonneg (hS0 ω) (hQ0 j ω)) (hQ0 k ω)) hwdec
    change (∫ ω, S ω * Q j ω * Q k ω ∂P) ≤ 128 * C * ell ^ 2 / g2Angle U j k
    convert h using 1 <;> ring
  /- @proof-region region.target-node.session.0e91465114142405 end -/

end Statlib.Imported

