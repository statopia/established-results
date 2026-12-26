import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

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

set_option autoImplicit false in
theorem lasso_deleted_residual_measurable_023f09fe : ∀ (n p : ℕ) (ell : ℝ) (hEll : 0 < ell) (H : Finset (Fin p)),
    ∃ R : LassoDesign n p × LassoVec n → LassoVec n,
      Measurable R ∧
      (∀ (X X' : LassoDesign n p) (y : LassoVec n),
        (∀ (j : Fin p), j ∉ H → ∀ (i : Fin n), X i j = X' i j) →
        R (X, y) = R (X', y)) ∧
      (∀ (X : LassoDesign n p) (y : LassoVec n) (b : LassoVec p),
        (∀ (a : LassoVec p), lassoObjective X y ell b ≤ lassoObjective X y ell a) →
        (∀ (j : Fin p), j ∈ H → b j = 0) →
        ∀ (i : Fin n), R (X, y) i = y i - ∑ j : Fin p, X i j * b j) := by
  /- @proof-region region.target-node.session.6fad05aa91cbe655 begin -/
  classical
  intro n p ell hEll H
  let I := LassoDesign n p × LassoVec n
  let B := LassoVec p
  let r (z : I) (a : B) : LassoVec n := fun i => z.2 i - ∑ j, z.1 i j * a j
  let F (z : I) (a : B) : ℝ := lassoObjective z.1 z.2 ell a
  let P (a : B) : ℝ := ∑ j, |a j|
  let Q (v : LassoVec n) : ℝ := ∑ i, v i ^ 2
  have hF (z : I) (a : B) : F z a = (1 / 2 : ℝ) * Q (r z a) + ell * P a := rfl
  have hrcont : Continuous (fun w : I × B => r w.1 w.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun w : I × B => w.1.2 i - ∑ j : Fin p, w.1.1 i j * w.2 j)
    have hy : Continuous (fun w : I × B => w.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : I × B → I)))
    have hX (j : Fin p) : Continuous (fun w : I × B => w.1.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp
        (continuous_fst : Continuous (Prod.fst : I × B → I))))
    have hb (j : Fin p) : Continuous (fun w : I × B => w.2 j) :=
      (continuous_apply j).comp continuous_snd
    have hs (s : Finset (Fin p)) : Continuous (fun w : I × B => ∑ j ∈ s, w.1.1 i j * w.2 j) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : I × B => (0 : ℝ)))
      | insert j s hj ih => simpa only [Finset.sum_insert hj] using ((hX j).mul (hb j)).add ih
    exact hy.sub (hs Finset.univ)
  have hFcont : Continuous (fun w : I × B => F w.1 w.2) := by
    simp only [hF]
    dsimp only [Q, P]
    fun_prop
  let box (c : ℝ) : Set B := {a | ∀ j, a j ∈ Set.Icc (-c) c}
  have hbox (c : ℝ) : IsCompact (box c) :=
    isCompact_pi_infinite (fun _ => CompactIccSpace.isCompact_Icc)
  let C (z : I) : ℝ := F z 0 / ell
  have hzero (z : I) : F z 0 = (1 / 2 : ℝ) * ∑ i, (z.2 i)^2 := by
    rw [hF]
    simp [P, Q, r, show ∀ j, (0 : B) j = 0 from fun _ => rfl]
  have hC (z : I) : 0 ≤ C z := by
    dsimp [C]
    rw [hzero]
    positivity
  have hbound (z : I) (a : B) (ha : F z a ≤ F z 0) : a ∈ box (C z) := by
    change ∀ j, a j ∈ Set.Icc (-(C z)) (C z)
    intro j
    have hj : |a j| ≤ P a := Finset.single_le_sum (fun k _ => abs_nonneg (a k)) (Finset.mem_univ j)
    have hq : 0 ≤ Q (r z a) := by dsimp [Q]; positivity
    have hmul : ell * |a j| ≤ F z a := by
      rw [hF]
      have := mul_le_mul_of_nonneg_left hj hEll.le
      linarith
    have habs : |a j| ≤ C z := by
      apply (le_div_iff₀ hEll).2
      simpa [mul_comm] using hmul.trans ha
    exact abs_le.mp habs
  have hex (z : I) : ∃ a : B, ∀ b : B, F z a ≤ F z b := by
    have h0 : (0 : B) ∈ box (C z) := by
      change ∀ j, (0 : B) j ∈ Set.Icc (-(C z)) (C z)
      intro j
      exact ⟨neg_nonpos.mpr (hC z), hC z⟩
    have hc : Continuous (fun a : B => F z a) :=
      hFcont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨a, ha, hm⟩ := (hbox (C z)).exists_isMinOn ⟨0, h0⟩ hc.continuousOn
    refine ⟨a, fun b => ?_⟩
    by_cases hb : F z b ≤ F z 0
    · exact hm (hbound z b hb)
    · exact (hm h0).trans (le_of_not_ge hb)
  have huniq (z : I) (a b : B)
      (ha : ∀ c : B, F z a ≤ F z c) (hb : ∀ c : B, F z b ≤ F z c) :
      r z a = r z b := by
    let m : B := fun j => (a j + b j) / 2
    have hrm (i : Fin n) : r z m i = (r z a i + r z b i) / 2 := by
      have ht (j : Fin p) : z.1 i j * m j = (z.1 i j * a j + z.1 i j * b j) / 2 := by
        dsimp [m]
        ring
      simp only [r, ht, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    have hpm : P m ≤ (P a + P b) / 2 := by
      calc
        P m ≤ ∑ j : Fin p, (|a j| + |b j|) / 2 := by
          apply Finset.sum_le_sum
          intro j hj
          change |(a j + b j) / 2| ≤ (|a j| + |b j|) / 2
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr
          exact abs_add_le _ _
        _ = (P a + P b) / 2 := by
          simp only [P, ← Finset.sum_div, Finset.sum_add_distrib]
    have hqm : Q (r z m) = (Q (r z a) + Q (r z b)) / 2 -
        (∑ i : Fin n, (r z a i - r z b i)^2) / 4 := by
      calc
        Q (r z m) = ∑ i : Fin n, (((r z a i)^2 + (r z b i)^2) / 2 -
            (r z a i - r z b i)^2 / 4) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hrm]
          ring
        _ = _ := by
          simp only [Q, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    have heq : F z a = F z b := le_antisymm (ha b) (hb a)
    have hn : (∑ i : Fin n, (r z a i - r z b i)^2) ≤ 0 := by
      have hl := ha m
      have hp := mul_le_mul_of_nonneg_left hpm hEll.le
      simp only [hF, hqm] at heq hl
      linarith only [heq, hl, hp]
    funext i
    have hi : (r z a i - r z b i)^2 ≤ ∑ k : Fin n, (r z a k - r z b k)^2 :=
      Finset.single_le_sum (f := fun k => (r z a k - r z b k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [hi.trans hn]
  choose A hA using hex
  let S (z : I) : LassoVec n := r z (A z)
  have hS (z : I) (a : B) (ha : ∀ b : B, F z a ≤ F z b) : S z = r z a :=
    huniq z (A z) a (hA z) ha
  have hFlim {v : ℕ → I} {c : ℕ → B} {z : I} {a : B}
      (hv : Tendsto v atTop (𝓝 z)) (hc : Tendsto c atTop (𝓝 a)) :
      Tendsto (fun k => F (v k) (c k)) atTop (𝓝 (F z a)) := by
    have hw := hv.prodMk_nhds hc
    have ht : Tendsto (fun w : I × B => F w.1 w.2) (𝓝 (z, a)) (𝓝 (F z a)) :=
      hFcont.continuousAt.tendsto
    have hcomp := ht.comp hw
    exact hcomp
  have hrlim {v : ℕ → I} {c : ℕ → B} {z : I} {a : B}
      (hv : Tendsto v atTop (𝓝 z)) (hc : Tendsto c atTop (𝓝 a)) (i : Fin n) :
      Tendsto (fun k => r (v k) (c k) i) atTop (𝓝 (r z a i)) := by
    have hw := hv.prodMk_nhds hc
    have ht : Tendsto (fun w : I × B => r w.1 w.2 i) (𝓝 (z, a)) (𝓝 (r z a i)) :=
      ((continuous_apply i).comp hrcont).continuousAt.tendsto
    have hcomp := ht.comp hw
    exact hcomp
  have hScont : Continuous S := by
    letI : FirstCountableTopology I := by
      change FirstCountableTopology ((Fin n → Fin p → ℝ) × (Fin n → ℝ))
      infer_instance
    letI : FirstCountableTopology B := by
      change FirstCountableTopology (Fin p → ℝ)
      infer_instance
    apply continuous_pi
    intro i
    apply continuous_iff_seqContinuous.mpr
    intro u z hu
    change Tendsto (fun k : ℕ => S (u k) i) atTop (𝓝 (S z i))
    by_contra hn
    rw [Metric.tendsto_atTop] at hn
    push_neg at hn
    obtain ⟨ε, hε, hbad⟩ := hn
    obtain ⟨φ, hφ, hφbad⟩ := Nat.exists_strictMono_subsequence (P := fun k => ε ≤ dist (S (u k) i) (S z i))
      (fun N => by
        obtain ⟨k, hk, hb⟩ := hbad (N + 1)
        exact ⟨k, by omega, hb⟩)
    have huφ : Tendsto (u ∘ φ) atTop (𝓝 z) := hu.comp hφ.tendsto_atTop
    have hCc : Continuous C :=
      (hFcont.comp (continuous_id.prodMk continuous_const)).div_const ell
    have hCu : Tendsto (fun k => C (u (φ k))) atTop (𝓝 (C z)) :=
      hCc.continuousAt.tendsto.comp huφ
    have htail : ∀ᶠ k in atTop, A (u (φ k)) ∈ box (C z + 1) := by
      filter_upwards [Metric.tendsto_nhds.mp hCu 1 (by norm_num)] with k hk
      have hle : C (u (φ k)) ≤ C z + 1 := by
        rw [Real.dist_eq, abs_sub_lt_iff] at hk
        linarith [hk.1]
      have hm := hbound (u (φ k)) (A (u (φ k))) (hA (u (φ k)) 0)
      change ∀ j, A (u (φ k)) j ∈ Set.Icc (-(C z + 1)) (C z + 1)
      intro j
      have hj := hm j
      exact ⟨(neg_le_neg hle).trans hj.1, hj.2.trans hle⟩
    obtain ⟨a, ha, ψ, hψ, hψa⟩ := (hbox (C z + 1)).isSeqCompact.subseq_of_frequently_in htail.frequently
    have hz' : Tendsto (fun k => u (φ (ψ k))) atTop (𝓝 z) := huφ.comp hψ.tendsto_atTop
    have ha' : Tendsto (fun k => A (u (φ (ψ k)))) atTop (𝓝 a) := hψa
    have hmin : ∀ b : B, F z a ≤ F z b := by
      intro b
      have hb' : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
      have hfa := hFlim hz' ha'
      have hfb := hFlim hz' hb'
      exact le_of_tendsto_of_tendsto hfa hfb
        (Eventually.of_forall (fun k => hA (u (φ (ψ k))) b))
    have hr := hrlim hz' ha' i
    change Tendsto (fun k => S (u (φ (ψ k))) i) atTop (𝓝 (r z a i)) at hr
    have he : S z i = r z a i := congrFun (hS z a hmin) i
    have hri : Tendsto (fun k => S (u (φ (ψ k))) i) atTop (𝓝 (S z i)) := he.symm ▸ hr
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hri ε hε
    exact (not_lt_of_ge (hφbad (ψ N))) (hN N le_rfl)
  let D (X : LassoDesign n p) : LassoDesign n p := fun i j => if j ∈ H then 0 else X i j
  have hD : Continuous D := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hj : j ∈ H
    · simpa [D, hj] using (continuous_const : Continuous (fun _ : LassoDesign n p => (0 : ℝ)))
    · simpa [D, hj] using (continuous_apply j).comp (continuous_apply i)
  refine ⟨fun z => S (D z.1, z.2), (hScont.comp ((hD.comp continuous_fst).prodMk continuous_snd)).measurable, ?_, ?_⟩
  · intro X X' y hXX'
    have he : D X = D X' := by
      funext i j
      by_cases hj : j ∈ H
      · simp [D, hj]
      · simp [D, hj, hXX' j hj i]
    simp only [he]
  · intro X y b hb hbH i
    let T (a : B) : B := fun j => if j ∈ H then 0 else a j
    have hR (a : B) (ha : ∀ j ∈ H, a j = 0) : r (D X, y) a = r (X, y) a := by
      funext k
      dsimp only [r]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjH : j ∈ H <;> simp [D, hjH, ha]
    have hRT (a : B) : r (D X, y) (T a) = r (D X, y) a := by
      funext k
      dsimp only [r]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjH : j ∈ H <;> simp [D, T, hjH]
    have hPT (a : B) : P (T a) ≤ P a := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hjH : j ∈ H
      · simp [T, hjH]
      · simp [T, hjH]
    have hmin (a : B) : F (D X, y) b ≤ F (D X, y) a := by
      calc
        F (D X, y) b = F (X, y) b := by rw [hF, hF, hR b hbH]
        _ ≤ F (X, y) (T a) := hb (T a)
        _ = F (D X, y) (T a) := by rw [hF, hF, hR (T a) (by intro j hj; simp [T, hj])]
        _ ≤ F (D X, y) a := by
          rw [hF, hF, hRT a]
          gcongr
          exact hPT a
    change S (D X, y) i = r (X, y) b i
    rw [hS _ _ hmin, hR b hbH]
  /- @proof-region region.target-node.session.6fad05aa91cbe655 end -/

end

end Statlib.Imported

