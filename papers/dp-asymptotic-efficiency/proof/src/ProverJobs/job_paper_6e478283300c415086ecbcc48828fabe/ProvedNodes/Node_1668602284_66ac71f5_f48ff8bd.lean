import Lean
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Vocabulary
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Base

namespace PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk
open LimitingOutputRisk

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk

set_option autoImplicit false in
theorem recenter_quadratic_risk_66ac71f5 : ∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (nu : ℕ → ProbabilityMeasure (Vec m)) (centers : ℕ → Vec m) (b : Vec m)
    (hcenter : Tendsto centers atTop (𝓝 b))
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hrisk : limsup (fun j : ℕ =>
      ∫⁻ z : Vec m, loss W z (centers j) ∂(nu j : Measure (Vec m))) atTop ≤ L),
    limsup (fun j : ℕ =>
      ∫⁻ z : Vec m, loss W z b ∂(nu j : Measure (Vec m))) atTop ≤ L := by
  /- @proof-region region.target-node.session.1b9c57cfe313db63 begin -/
  intro m W hW nu centers b hcenter L hL hrisk
  let B (u v : Fin m → ℝ) : ℝ := ∑ i, u i * (∑ k, W i k * v k)
  let Q (u : Fin m → ℝ) : ℝ := B u u
  have hQnonneg (u : Fin m → ℝ) : 0 ≤ Q u := by
    simpa [Q, B, dotProduct, Matrix.mulVec] using hW.posSemidef.dotProduct_mulVec_nonneg u
  have hQlin (a c : ℝ) (u v : Fin m → ℝ) :
      Q (fun i => a * u i + c * v i) =
        a ^ 2 * Q u + a * c * B u v + c * a * B v u + c ^ 2 * Q v := by
    simp only [Q, B, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hYoung (e : ℝ) (he : 0 < e) (u v : Fin m → ℝ) :
      Q (fun i => u i + v i) ≤ (1 + e) * Q u + (1 + 1 / e) * Q v := by
    have haux : e * Q (fun i => u i + v i) + Q (fun i => e * u i + (-1) * v i) =
        e * ((1 + e) * Q u + (1 + 1 / e) * Q v) := by
      have hone := hQlin 1 1 u v
      simp only [one_mul] at hone
      rw [hone, hQlin e (-1) u v]
      field_simp
      <;> ring
    apply le_of_mul_le_mul_left _ he
    rw [← haux]
    linarith [hQnonneg (fun i => e * u i + (-1) * v i)]
  have hcoord (i : Fin m) : Continuous (fun z : Vec m => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i
  have hcont (c : Vec m) : Continuous (fun z : Vec m => Q (fun i => z i - c i)) := by
    dsimp [Q, B]
    fun_prop
  have hmeas (c : Vec m) : Measurable (fun z : Vec m => loss W z c) :=
    (ENNReal.continuous_ofReal.comp (hcont c)).measurable
  let A (j : ℕ) := ∫⁻ z : Vec m, loss W z (centers j) ∂(nu j : Measure (Vec m))
  let C (j : ℕ) := ∫⁻ z : Vec m, loss W z b ∂(nu j : Measure (Vec m))
  let D (j : ℕ) : ℝ := Q (fun i => centers j i - b i)
  have hD : Tendsto D atTop (𝓝 0) := by
    have hzero : Q (fun i => b i - b i) = 0 := by simp [Q, B]
    simpa only [hzero] using (hcont b).continuousAt.tendsto.comp hcenter
  have hbound (e : ℝ) (he : 0 < e) (j : ℕ) :
      C j ≤ ENNReal.ofReal (1 + e) * A j + ENNReal.ofReal ((1 + 1 / e) * D j) := by
    let a := ENNReal.ofReal (1 + e)
    let d := ENNReal.ofReal ((1 + 1 / e) * D j)
    have hpoint (z : Vec m) : loss W z b ≤ a * loss W z (centers j) + d := by
      let u : Fin m → ℝ := fun i => z i - centers j i
      let v : Fin m → ℝ := fun i => centers j i - b i
      have hsum : (fun i => z i - b i) = fun i => u i + v i := by
        funext i
        dsimp [u, v]
        ring
      change ENNReal.ofReal (Q (fun i => z i - b i)) ≤ a * ENNReal.ofReal (Q u) + d
      rw [hsum]
      have ha : 0 ≤ 1 + e := by positivity
      have hd : 0 ≤ (1 + 1 / e) * D j := by
        exact mul_nonneg (by positivity) (hQnonneg v)
      have h := ENNReal.ofReal_le_ofReal (hYoung e he u v)
      rw [ENNReal.ofReal_add (mul_nonneg ha (hQnonneg u)) hd, ENNReal.ofReal_mul ha] at h
      exact h
    have ham : Measurable (fun z : Vec m => a * loss W z (centers j)) :=
      measurable_const.mul (hmeas (centers j))
    calc
      C j ≤ ∫⁻ z : Vec m, a * loss W z (centers j) + d ∂(nu j : Measure (Vec m)) :=
        lintegral_mono hpoint
      _ = a * A j + d := by
        rw [lintegral_add_left ham, lintegral_const_mul a (hmeas (centers j)), lintegral_const,
          IsProbabilityMeasure.measure_univ, mul_one]
  change limsup A atTop ≤ L at hrisk
  change limsup C atTop ≤ L
  apply le_of_not_gt
  intro hlt
  obtain ⟨T, hLT, hTC⟩ := exists_between hlt
  obtain ⟨R, hLR, hRT⟩ := exists_between hLT
  have hTtop : T ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hTC le_top)
  have hRtop : R ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hRT le_top)
  have hRTreal := (ENNReal.toReal_lt_toReal hRtop hTtop).2 hRT
  let e : ℝ := (T.toReal - R.toReal) / (2 * (R.toReal + 1))
  have hR0 : 0 ≤ R.toReal := ENNReal.toReal_nonneg
  have he : 0 < e := div_pos (sub_pos.mpr hRTreal) (by positivity)
  have hed : e * (2 * (R.toReal + 1)) = T.toReal - R.toReal := by
    dsimp [e]
    field_simp
  have hgap : (1 + e) * R.toReal < T.toReal := by
    nlinarith [mul_nonneg he.le hR0]
  have hlim : Tendsto (fun j => (1 + e) * R.toReal + (1 + 1 / e) * D j)
      atTop (𝓝 ((1 + e) * R.toReal)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hD :
      Tendsto (fun j => (1 + 1 / e) * D j) atTop (𝓝 ((1 + 1 / e) * 0)))
  have hevtA : ∀ᶠ j in atTop, A j < R :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hrisk hLR)
  have hevtD : ∀ᶠ j in atTop, (1 + e) * R.toReal + (1 + 1 / e) * D j < T.toReal :=
    (tendsto_order.1 hlim).2 _ hgap
  have hevtC : ∀ᶠ j in atTop, C j ≤ T := by
    filter_upwards [hevtA, hevtD] with j hj hk
    have ha : 0 ≤ 1 + e := by positivity
    have hd : 0 ≤ (1 + 1 / e) * D j :=
      mul_nonneg (by positivity) (hQnonneg (fun i => centers j i - b i))
    calc
      C j ≤ ENNReal.ofReal (1 + e) * A j + ENNReal.ofReal ((1 + 1 / e) * D j) := hbound e he j
      _ ≤ ENNReal.ofReal (1 + e) * R + ENNReal.ofReal ((1 + 1 / e) * D j) := by
        gcongr
      _ = ENNReal.ofReal ((1 + e) * R.toReal + (1 + 1 / e) * D j) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha hR0) hd, ENNReal.ofReal_mul ha,
          ENNReal.ofReal_toReal hRtop]
      _ ≤ T := by
        rw [← ENNReal.ofReal_toReal hTtop]
        exact ENNReal.ofReal_le_ofReal hk.le
  exact (not_le_of_gt hTC) (limsup_le_of_le (by isBoundedDefault) hevtC)
  /- @proof-region region.target-node.session.1b9c57cfe313db63 end -/

end Statlib.Imported

