import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes.Node_2437159701_20c025c2_8d819ec5

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem compactified_moving_center_risk_0d22b34a : ∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (muSeq : ℕ → ProbabilityMeasure (Vec m))
    (mu : @ProbabilityMeasure (OnePoint (Vec m)) (borel (OnePoint (Vec m))))
    (hweak :
      letI : MeasurableSpace (OnePoint (Vec m)) := borel (OnePoint (Vec m))
      ∀ g : BoundedContinuousFunction (OnePoint (Vec m)) ℝ,
        Tendsto (fun j : ℕ =>
          ∫ z, g z ∂(Measure.map (OnePoint.some : Vec m → OnePoint (Vec m))
            (muSeq j : Measure (Vec m)))) atTop
          (𝓝 (∫ z, g z ∂(mu : Measure (OnePoint (Vec m))))))
    (wSeq : ℕ → Vec m) (w : Vec m) (hw : Tendsto wSeq atTop (𝓝 w))
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hrisk : Filter.limsup (fun j : ℕ =>
      ∫⁻ z, CategoricalLowerBound.loss W z (wSeq j) ∂(muSeq j : Measure (Vec m))) atTop ≤ L),
    letI : MeasurableSpace (OnePoint (Vec m)) := borel (OnePoint (Vec m))
    (∫⁻ z, OnePoint.rec (C := fun _ => ℝ≥0∞) ⊤
      (fun x : Vec m => CategoricalLowerBound.loss W x w) z
      ∂(mu : Measure (OnePoint (Vec m)))) ≤ L := by
  /- @proof-region region.target-node.session.faa7db392b90e3dd begin -/
  intro m W hW muSeq mu hweak wSeq w hw L hL hrisk
  classical
  letI : MeasurableSpace (OnePoint (Vec m)) := borel _
  let Q : Vec m → ℝ := fun x => ∑ i : Fin m, x i * (∑ j : Fin m, W i j * x j)
  have hQcont : Continuous Q := by
    unfold Q
    fun_prop
  have hQpos (x : Vec m) (hx : x ≠ 0) : 0 < Q x := by
    have hv : (fun i : Fin m => x i) ≠ 0 := by
      intro he
      apply hx
      ext i
      exact congrFun he i
    have hp := hW.dotProduct_mulVec_pos hv
    simpa [Q, dotProduct, Matrix.mulVec] using hp
  have hQzero : Q 0 = 0 := by simp [Q]
  have hQnonneg (x : Vec m) : 0 ≤ Q x := by
    by_cases hx : x = 0
    · simp [hx, hQzero]
    · exact (hQpos x hx).le
  have hQsmul (a : ℝ) (x : Vec m) : Q (a • x) = a ^ 2 * Q x := by
    simp only [Q]
    change (∑ i : Fin m, (a * x i) * (∑ j : Fin m, W i j * (a * x j))) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh : (∑ j : Fin m, W i j * (a * x j)) = a * ∑ j : Fin m, W i j * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hh]
    ring
  have hLoss (z v : Vec m) : loss W z v = ENNReal.ofReal (Q (z - v)) := rfl
  obtain ⟨c, hc, hcoercive⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x : Vec m, c * ‖x‖ ^ 2 ≤ Q x := by
    by_cases hs : (Metric.sphere (0 : Vec m) 1).Nonempty
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMinOn hs hQcont.continuousOn
      have hun : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      have hu0 : u ≠ 0 := by intro he; simp [he] at hun
      refine ⟨Q u, hQpos u hu0, ?_⟩
      intro x
      by_cases hx : x = 0
      · simp [hx, hQzero]
      have hn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_eq_zero.not.mpr hx))
      have hy : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
        field_simp
      have hm : Q u ≤ Q (‖x‖⁻¹ • x) := hmin (by simpa [Metric.mem_sphere] using hy)
      rw [hQsmul] at hm
      calc
        Q u * ‖x‖ ^ 2 ≤ ((‖x‖⁻¹) ^ 2 * Q x) * ‖x‖ ^ 2 := by gcongr
        _ = Q x := by field_simp
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x
      have hx : x = 0 := by
        by_contra hx
        have hn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_eq_zero.not.mpr hx))
        have hy : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
          field_simp
        exact hs ⟨‖x‖⁻¹ • x, by simpa [Metric.mem_sphere] using hy⟩
      simp [hx, hQzero]
  have hTail (N : ℝ) (hN : 0 ≤ N) (z v : Vec m)
      (hv : ‖v - w‖ ≤ 1) (hz : z ∉ Metric.closedBall w (N / c + 2)) : N ≤ Q (z - v) := by
    have hz' : N / c + 2 < ‖z - w‖ := by
      exact lt_of_not_ge (fun h => hz (by simpa [Metric.mem_closedBall, dist_eq_norm] using h))
    have ht : ‖z - w‖ ≤ ‖z - v‖ + ‖v - w‖ := by
      calc
        ‖z - w‖ = ‖(z - v) + (v - w)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
    have hdiv : 0 ≤ N / c := div_nonneg hN hc.le
    have ha : N / c ≤ ‖z - v‖ := by linarith
    have hb : 1 ≤ ‖z - v‖ := by linarith
    calc
      N = c * (N / c) := by field_simp
      _ ≤ c * ‖z - v‖ := mul_le_mul_of_nonneg_left ha hc.le
      _ ≤ c * ‖z - v‖ ^ 2 := by gcongr; nlinarith
      _ ≤ _ := hcoercive _
  let T (N : ℝ) : OnePoint (Vec m) → ℝ := fun p => p.elim N (fun z => min N (Q (z - w)))
  have hTcont (N : ℝ) (hN : 0 ≤ N) : Continuous (T N) := by
    refine (OnePoint.continuous_iff _).mpr ⟨?_, ?_⟩
    · have hat : ContinuousAt (T N) OnePoint.infty := by
        apply OnePoint.continuousAt_infty.mpr
        intro s hs
        refine ⟨Metric.closedBall w (N / c + 2), Metric.isClosed_closedBall,
          ProperSpace.isCompact_closedBall _ _, ?_⟩
        intro z hz
        have hh := hTail N hN z w (by simp) hz
        simpa [T, min_eq_left hh] using mem_of_mem_nhds hs
      exact OnePoint.continuousAt_infty'.mp hat
    · change Continuous (fun z : Vec m => min N (Q (z - w)))
      fun_prop
  have hCompare (N : ℝ) (hN : 0 ≤ N) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ z : Vec m, T N (OnePoint.some z) ≤ Q (z - wSeq j) + ε := by
    let K := Metric.closedBall w (N / c + 2)
    let A : Set (Vec m × Vec m) := {p | Q (p.1 - w) - Q (p.1 - p.2) < ε}
    have hAc : IsOpen A := by
      apply isOpen_lt (f := fun p : Vec m × Vec m => Q (p.1 - w) - Q (p.1 - p.2)) <;> fun_prop
    have hKA : A ∈ nhdsSet K ×ˢ 𝓝 w := by
      apply (ProperSpace.isCompact_closedBall w (N / c + 2)).mem_nhdsSet_prod_of_forall
      intro z hz
      rw [← nhds_prod_eq]
      apply hAc.mem_nhds
      change Q (z - w) - Q (z - w) < ε
      simpa using hε
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hKA
    have hVk : ∀ᶠ j in atTop, wSeq j ∈ V := hw.eventually hV
    have hVb : ∀ᶠ j in atTop, ‖wSeq j - w‖ < 1 := by
      have hb : Metric.ball w 1 ∈ 𝓝 w := Metric.ball_mem_nhds w zero_lt_one
      simpa [Metric.mem_ball, dist_eq_norm] using hw.eventually hb
    filter_upwards [hVk, hVb] with j hj hjb
    intro z
    change min N (Q (z - w)) ≤ Q (z - wSeq j) + ε
    by_cases hz : z ∈ K
    · have hu : z ∈ U := mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hU) z hz)
      have hp : (z, wSeq j) ∈ A := hUV ⟨hu, hj⟩
      have hlt : Q (z - w) - Q (z - wSeq j) < ε := hp
      exact (min_le_right _ _).trans (by linarith)
    · have ht := hTail N hN z (wSeq j) hjb.le hz
      exact (min_le_left _ _).trans (by linarith)
  letI : BorelSpace (OnePoint (Vec m)) := ⟨rfl⟩
  let M (j : ℕ) : Measure (OnePoint (Vec m)) := Measure.map OnePoint.some (muSeq j : Measure (Vec m))
  have hm : Measurable (OnePoint.some : Vec m → OnePoint (Vec m)) := OnePoint.continuous_coe.measurable
  letI (j : ℕ) : IsProbabilityMeasure (M j) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hTnonneg (N : ℝ) (hN : 0 ≤ N) (p : OnePoint (Vec m)) : 0 ≤ T N p := by
    cases p with
    | infty => exact hN
    | coe z => exact le_min hN (hQnonneg _)
  have hTrisk (N : ℝ) (hN : 0 ≤ N) :
      (∫⁻ z, ENNReal.ofReal (T N z) ∂(mu : Measure (OnePoint (Vec m)))) ≤ L := by
    let g : BoundedContinuousFunction (OnePoint (Vec m)) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨T N, hTcont N hN⟩
    have hconv := ENNReal.tendsto_ofReal (hweak g)
    have hEq (ν : Measure (OnePoint (Vec m))) [IsProbabilityMeasure ν] :
        ENNReal.ofReal (∫ z, g z ∂ν) = ∫⁻ z, ENNReal.ofReal (T N z) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (g.integrable ν) (Eventually.of_forall (hTnonneg N hN))
    have hlim : Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (T N z) ∂M j) atTop
        (𝓝 (∫⁻ z, ENNReal.ofReal (T N z) ∂(mu : Measure (OnePoint (Vec m))))) := by
      change Tendsto (fun j => ENNReal.ofReal (∫ z, g z ∂M j)) atTop
        (𝓝 (ENNReal.ofReal (∫ z, g z ∂(mu : Measure (OnePoint (Vec m)))))) at hconv
      simpa only [hEq] using hconv
    by_contra! hbad
    obtain ⟨B, hLB, hBI⟩ := exists_between hbad
    have hBtop : B ≠ ⊤ := ne_of_lt (hBI.trans_le le_top)
    have hreal : L.toReal < B.toReal := (ENNReal.toReal_lt_toReal hL.ne hBtop).2 hLB
    let ε := (B.toReal - L.toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hLε : 0 < L.toReal + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hthresh : L < ENNReal.ofReal (L.toReal + ε) := by
      calc
        L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL.ne).symm
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff hLε).2 (by linarith)
    have hEv := Filter.eventually_lt_of_limsup_lt (hrisk.trans_lt hthresh)
    have hbound : ∀ᶠ j in atTop, (∫⁻ z, ENNReal.ofReal (T N z) ∂M j) ≤ B := by
      filter_upwards [hEv, hCompare N hN ε hε] with j hj hcj
      change (∫⁻ z, ENNReal.ofReal (T N z) ∂Measure.map OnePoint.some (muSeq j : Measure (Vec m))) ≤ B
      rw [lintegral_map (f := fun z => ENNReal.ofReal (T N z))
        (ENNReal.continuous_ofReal.comp (hTcont N hN)).measurable hm]
      calc
        (∫⁻ z, ENNReal.ofReal (T N (OnePoint.some z)) ∂(muSeq j : Measure (Vec m))) ≤
            ∫⁻ z, loss W z (wSeq j) + ENNReal.ofReal ε ∂(muSeq j : Measure (Vec m)) := by
          apply lintegral_mono
          intro z
          change ENNReal.ofReal (T N (OnePoint.some z)) ≤ loss W z (wSeq j) + ENNReal.ofReal ε
          rw [hLoss, ← ENNReal.ofReal_add (hQnonneg _) hε.le]
          exact ENNReal.ofReal_le_ofReal (hcj z)
        _ = (∫⁻ z, loss W z (wSeq j) ∂(muSeq j : Measure (Vec m))) + ENNReal.ofReal ε := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
          simp
        _ ≤ ENNReal.ofReal (L.toReal + ε) + ENNReal.ofReal ε := by gcongr
        _ = B := by
          rw [← ENNReal.ofReal_add hLε.le hε.le, ← ENNReal.ofReal_toReal hBtop]
          congr 1
          dsimp [ε]
          ring
    exact (not_le_of_gt hBI) (le_of_tendsto hlim hbound)
  let F : OnePoint (Vec m) → ℝ≥0∞ := fun p =>
    OnePoint.rec (C := fun _ => ℝ≥0∞) ⊤ (fun x => loss W x w) p
  let G (n : ℕ) (p : OnePoint (Vec m)) : ℝ≥0∞ := ENNReal.ofReal (T (n : ℝ) p)
  have hGmeas (n : ℕ) : Measurable (G n) :=
    (ENNReal.continuous_ofReal.comp (hTcont _ (by positivity))).measurable
  have hGmono : Monotone G := by
    intro a b hab p
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    apply ENNReal.ofReal_le_ofReal
    cases p with
    | infty => exact hab'
    | coe x => exact min_le_min hab' le_rfl
  have hFG : F = fun p => ⨆ n, G n p := by
    funext p
    cases p with
    | infty =>
      change ⊤ = ⨆ n : ℕ, ENNReal.ofReal (n : ℝ)
      simpa only [ENNReal.ofReal_natCast] using ENNReal.iSup_natCast.symm
    | coe x =>
      change loss W x w = ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (Q (x - w)))
      rw [hLoss]
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_gt (Q (x - w))
        refine le_iSup_of_le n ?_
        rw [min_eq_right hn.le]
      · exact iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  change (∫⁻ p, F p ∂(mu : Measure (OnePoint (Vec m)))) ≤ L
  rw [hFG, lintegral_iSup hGmeas hGmono]
  exact iSup_le (fun n => hTrisk (n : ℝ) (by positivity))
  /- @proof-region region.target-node.session.faa7db392b90e3dd end -/

end Statlib.Imported

