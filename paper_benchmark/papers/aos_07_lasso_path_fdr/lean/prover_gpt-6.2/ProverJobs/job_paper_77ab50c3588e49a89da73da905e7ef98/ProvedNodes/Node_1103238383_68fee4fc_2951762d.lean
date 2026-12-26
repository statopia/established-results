import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ExternalNodes.Node_e42fce5d232045a49a25

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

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
theorem lasso_critical_high_ratio_coercivity_68fee4fc : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p) (X : LassoDesign n p)
    (M : ℝ) (hM : 17000000 < M) (U : ℝ) (hU : 0 ≤ U)
    (hUpper : ∀ v : LassoVec p,
      lassoL2Norm (Matrix.mulVec X v) ≤ U * lassoL2Norm v)
    (hLower : ∀ (S : Finset (Fin p)), S.card = Nat.ceil ((p : ℝ) / 100) →
      ∀ v : LassoVec p, (∀ j : Fin p, j ∉ S → v j = 0) →
        (1 / 2 : ℝ) * lassoL2Norm v ≤ lassoL2Norm (Matrix.mulVec X v))
    (b : LassoVec p) (hb : b ≠ 0)
    (hRatio : M ≤ (p : ℝ) * (lassoL2Norm b) ^ 2 / (∑ j : Fin p, |b j|) ^ 2),
    let d : ℝ := 10 ^ 6 / M
    ((1 / 2 : ℝ) * Real.sqrt (1 - d) - U * Real.sqrt d) * lassoL2Norm b ≤
      lassoL2Norm (Matrix.mulVec X b) := by
  /- @proof-region region.target-node.session.193500cdc137c909 begin -/
  classical
  intro n p hn hp X M hM U hU hUpper hLower b hb hRatio d
  let s := Nat.ceil ((p : ℝ) / 100)
  let L : ℝ := ∑ j : Fin p, |b j|
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsfrac : (p : ℝ) / 100 ≤ (s : ℝ) := Nat.le_ceil _
  have hspos : (0 : ℝ) < s := by linarith
  have hsle : s ≤ p := Nat.ceil_le.mpr (by linarith)
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  change M ≤ (p : ℝ) * (lassoL2Norm b) ^ 2 / L ^ 2 at hRatio
  have hL : 0 < L := by
    by_contra! h
    have he : L = 0 := le_antisymm h hL0
    rw [he] at hRatio
    norm_num at hRatio
    linarith
  have hM0 : 0 < M := by linarith
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdM : d * M = 10 ^ 6 := by
    dsimp [d]
    field_simp
  have hd1 : d ≤ 1 := by
    dsimp [d]
    apply (div_le_iff₀ hM0).mpr
    norm_num
    linarith
  let k : ℝ := L / (s : ℝ)
  have hk : 0 < k := div_pos hL hspos
  have hks : (s : ℝ) * k = L := by
    dsimp [k]
    field_simp
  let T : Finset (Fin p) := Finset.univ.filter fun j => k < |b j|
  have hT : T.card ≤ s := by
    have hsum : (T.card : ℝ) * k ≤ L := calc
      (T.card : ℝ) * k = ∑ _j ∈ T, k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ T, |b j| := Finset.sum_le_sum fun j hj => ((Finset.mem_filter.mp hj).2).le
      _ ≤ L := Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intros; positivity)
    rw [← hks] at hsum
    have hcard : (T.card : ℝ) ≤ (s : ℝ) := le_of_mul_le_mul_right hsum hk
    exact_mod_cast hcard
  obtain ⟨S, hTS, hSc⟩ := Finset.exists_superset_card_eq hT (by simpa only [Fintype.card_fin] using hsle)
  let a : LassoVec p := fun j => if j ∈ S then b j else 0
  let c : LassoVec p := fun j => if j ∈ S then 0 else b j
  have hab : a + c = b := by
    funext j
    change a j + c j = b j
    by_cases hj : j ∈ S <;> simp [a, c, hj]
  have hsq {m : ℕ} (v : LassoVec m) : (lassoL2Norm v) ^ 2 = ∑ j, (v j) ^ 2 := by
    unfold lassoL2Norm
    exact Real.sq_sqrt (by positivity)
  have hnon {m : ℕ} (v : LassoVec m) : 0 ≤ lassoL2Norm v := by
    unfold lassoL2Norm
    positivity
  have hsplit : (lassoL2Norm a) ^ 2 + (lassoL2Norm c) ^ 2 = (lassoL2Norm b) ^ 2 := by
    rw [hsq a, hsq c, hsq b, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [a, c, hj]
  have htail : (lassoL2Norm c) ^ 2 ≤ d * (lassoL2Norm b) ^ 2 := by
    have hratio' : M * L ^ 2 ≤ (p : ℝ) * (lassoL2Norm b) ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < L ^ 2)).mp hRatio
    have hps : (p : ℝ) ≤ 10 ^ 6 * (s : ℝ) := by nlinarith
    have hLsq : L ^ 2 ≤ d * (lassoL2Norm b) ^ 2 * (s : ℝ) := by
      apply le_of_mul_le_mul_right _ hM0
      calc
        L ^ 2 * M = M * L ^ 2 := by ring
        _ ≤ (p : ℝ) * (lassoL2Norm b) ^ 2 := hratio'
        _ ≤ (10 ^ 6 * (s : ℝ)) * (lassoL2Norm b) ^ 2 := by gcongr
        _ = (d * (lassoL2Norm b) ^ 2 * (s : ℝ)) * M := by
          rw [show (d * (lassoL2Norm b) ^ 2 * (s : ℝ)) * M =
            (d * M) * (s : ℝ) * (lassoL2Norm b) ^ 2 by ring, hdM]
    calc
      (lassoL2Norm c) ^ 2 = ∑ j, (c j) ^ 2 := hsq c
      _ ≤ ∑ j, k * |b j| := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ S
        · simp only [c, if_pos hj, zero_pow (by decide : (2 : ℕ) ≠ 0)]
          positivity
        · have hnT : j ∉ T := fun h => hj (hTS h)
          have hjk : |b j| ≤ k := le_of_not_gt (fun h => hnT (Finset.mem_filter.mpr ⟨by simp, h⟩))
          rw [show c j = b j by simp [c, hj], ← sq_abs (b j), pow_two]
          exact mul_le_mul_of_nonneg_right hjk (by positivity)
      _ = k * L := by rw [Finset.mul_sum]
      _ ≤ d * (lassoL2Norm b) ^ 2 := by
        apply le_of_mul_le_mul_right _ hspos
        calc
          (k * L) * (s : ℝ) = ((s : ℝ) * k) * L := by ring
          _ = L ^ 2 := by rw [hks]; ring
          _ ≤ d * (lassoL2Norm b) ^ 2 * (s : ℝ) := hLsq
  have hhead : (1 - d) * (lassoL2Norm b) ^ 2 ≤ (lassoL2Norm a) ^ 2 := by linarith [show (1 - d) * (lassoL2Norm b) ^ 2 = (lassoL2Norm b) ^ 2 - d * (lassoL2Norm b) ^ 2 by ring]
  have hsqrtSq (e : ℝ) (he : 0 ≤ e) : (Real.sqrt e * lassoL2Norm b) ^ 2 = e * (lassoL2Norm b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt he]
  have hhead' : Real.sqrt (1 - d) * lassoL2Norm b ≤ lassoL2Norm a := by
    have h := hhead
    rw [← hsqrtSq (1 - d) (by linarith)] at h
    have h0 : 0 ≤ Real.sqrt (1 - d) * lassoL2Norm b := mul_nonneg (by positivity) (hnon b)
    nlinarith [hnon a]
  have htail' : lassoL2Norm c ≤ Real.sqrt d * lassoL2Norm b := by
    have h := htail
    rw [← hsqrtSq d hd0] at h
    have h0 : 0 ≤ Real.sqrt d * lassoL2Norm b := mul_nonneg (by positivity) (hnon b)
    nlinarith [hnon c]
  have htri {m : ℕ} (v w : LassoVec m) : lassoL2Norm (v + w) ≤ lassoL2Norm v + lassoL2Norm w := by
    let E (z : LassoVec m) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 z
    have hE (z : LassoVec m) : ‖E z‖ = lassoL2Norm z := by
      rw [EuclideanSpace.norm_eq]
      simp only [E, Real.norm_eq_abs, sq_abs, lassoL2Norm]
    rw [← hE (v + w), ← hE v, ← hE w]
    change ‖WithLp.toLp 2 (v + w)‖ ≤ ‖E v‖ + ‖E w‖
    rw [WithLp.toLp_add]
    exact norm_add_le (E v) (E w)
  have ha : (1 / 2 : ℝ) * lassoL2Norm a ≤ lassoL2Norm (X.mulVec a) :=
    hLower S hSc a (by intro j hj; simp [a, hj])
  have hX : X.mulVec b = X.mulVec a + X.mulVec c := by
    rw [← hab, Matrix.mulVec_add]
  have hrev : lassoL2Norm (X.mulVec a) ≤ lassoL2Norm (X.mulVec b) + lassoL2Norm (-X.mulVec c) := by
    rw [show X.mulVec a = X.mulVec b + -X.mulVec c by rw [hX]; abel]
    exact htri _ _
  have hneg {m : ℕ} (v : LassoVec m) : lassoL2Norm (-v) = lassoL2Norm v := by
    unfold lassoL2Norm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (-v j) ^ 2 = (v j) ^ 2
    ring
  rw [hneg] at hrev
  have hUtail := mul_le_mul_of_nonneg_left htail' hU
  linarith [hUpper c, show ((1 / 2 : ℝ) * Real.sqrt (1 - d) - U * Real.sqrt d) * lassoL2Norm b =
    (1 / 2 : ℝ) * (Real.sqrt (1 - d) * lassoL2Norm b) - U * (Real.sqrt d * lassoL2Norm b) by ring]
  /- @proof-region region.target-node.session.193500cdc137c909 end -/

end

end Statlib.Imported

