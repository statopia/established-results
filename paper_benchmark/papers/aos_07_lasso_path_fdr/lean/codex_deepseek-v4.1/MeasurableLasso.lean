import AppendixB3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### Measurable selection of a Lasso minimizer

The paper works with an arbitrary Lasso minimizer.  Since the canonical
Gaussian model is a standard Borel space, one can choose such a minimizer
measurably.  We construct one by minimizing a strictly convex perturbation
of the Lasso objective on an increasing finite dense grid and taking the
limit of the grid minimizers.  The limit is the unique minimum-norm Lasso
minimizer.
-/

lemma lassoObj_midpoint_le {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 ≤ lam) (b c : Vec p) :
    lassoObj X y lam ((1 / 2 : ℝ) • (b + c)) ≤
      (lassoObj X y lam b + lassoObj X y lam c) / 2 := by
  let rb : Vec n := y - matVec X b
  let rc : Vec n := y - matVec X c
  have hlin : matVec X ((1 / 2 : ℝ) • (b + c)) =
      (1 / 2 : ℝ) • (matVec X b + matVec X c) := by
    rw [matVec_smul, matVec_add]
  have hres : y - matVec X ((1 / 2 : ℝ) • (b + c)) =
      (1 / 2 : ℝ) • (rb + rc) := by
    dsimp [rb, rc]
    rw [hlin]
    module
  have hnorm : ‖y - matVec X ((1 / 2 : ℝ) • (b + c))‖ ≤
      (‖rb‖ + ‖rc‖) / 2 := by
    rw [hres, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * ‖rb + rc‖ ≤ (1 / 2 : ℝ) * (‖rb‖ + ‖rc‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (‖rb‖ + ‖rc‖) / 2 := by ring
  have hsq : (‖y - matVec X ((1 / 2 : ℝ) • (b + c))‖) ^ 2 ≤
      (‖rb‖ ^ 2 + ‖rc‖ ^ 2) / 2 := by
    have h1 : (‖y - matVec X ((1 / 2 : ℝ) • (b + c))‖) ^ 2 ≤
        ((‖rb‖ + ‖rc‖) / 2) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : ((‖rb‖ + ‖rc‖) / 2) ^ 2 ≤ (‖rb‖ ^ 2 + ‖rc‖ ^ 2) / 2 := by
      have hdiff : 0 ≤ (‖rb‖ - ‖rc‖) ^ 2 := sq_nonneg _
      nlinarith
    exact le_trans h1 h2
  have hl1 : l1Norm ((1 / 2 : ℝ) • (b + c)) ≤ (l1Norm b + l1Norm c) / 2 := by
    unfold l1Norm
    calc
      ∑ j : Fin p, |((1 / 2 : ℝ) • (b + c)) j|
          = ∑ j : Fin p, (1 / 2 : ℝ) * |b j + c j| := by
              apply Finset.sum_congr rfl
              intro j _
              have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
              have hcoord : ((1 / 2 : ℝ) • (b + c)) j = (1 / 2 : ℝ) * (b j + c j) := by
                simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
              calc
                |((1 / 2 : ℝ) • (b + c)) j| = |(1 / 2 : ℝ) * (b j + c j)| := by rw [hcoord]
                _ = (1 / 2 : ℝ) * |b j + c j| := by
                  rw [abs_mul, abs_of_nonneg hhalf]
      _ = (1 / 2 : ℝ) * ∑ j : Fin p, |b j + c j| := by
              rw [Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin p, (|b j| + |c j|) := by
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => abs_add_le _ _)
                (by norm_num)
      _ = ((∑ j : Fin p, |b j|) + ∑ j : Fin p, |c j|) / 2 := by
              rw [Finset.sum_add_distrib]
              ring
  unfold lassoObj
  dsimp [rb, rc] at hsq
  have hl1term : lam * l1Norm ((1 / 2 : ℝ) • (b + c)) ≤
      (lam * l1Norm b + lam * l1Norm c) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hl1 hlam
    nlinarith
  have hsqterm : (1 / 2 : ℝ) * ‖y - matVec X ((1 / 2 : ℝ) • (b + c))‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖y - matVec X b‖ ^ 2 +
        (1 / 2 : ℝ) * ‖y - matVec X c‖ ^ 2) / 2 := by
    nlinarith
  nlinarith

lemma continuous_matVec_left {n p : ℕ} (b : Vec p) :
    Continuous (fun X : Mat n p => matVec X b) := by
  let L : Mat n p →ₗ[ℝ] Vec n :=
    { toFun := fun X => matVec X b
      map_add' := by
        intro X Y
        simp [matVec]
      map_smul' := by
        intro c X
        simp [matVec] }
  simpa [L] using LinearMap.continuous_of_finiteDimensional L

lemma continuous_lassoObj_XY {n p : ℕ} (lam : ℝ) (b : Vec p) :
    Continuous (fun q : Mat n p × Vec n => lassoObj q.1 q.2 lam b) := by
  unfold lassoObj
  have hmat : Continuous (fun q : Mat n p × Vec n => matVec q.1 b) :=
    (continuous_matVec_left b).comp continuous_fst
  have hres : Continuous (fun q : Mat n p × Vec n => q.2 - matVec q.1 b) :=
    continuous_snd.sub hmat
  have hsq : Continuous (fun q : Mat n p × Vec n => ‖q.2 - matVec q.1 b‖ ^ 2) :=
    (continuous_norm.comp hres).pow 2
  exact (continuous_const.mul hsq).add continuous_const

/-- The `i`-th point of a fixed dense sequence, with index `0` reserved for the origin. -/
def gridPt (p i : ℕ) : Vec p :=
  if i = 0 then 0 else TopologicalSpace.denseSeq (Vec p) (i - 1)

lemma gridPt_dense_approx {p : ℕ} (b : Vec p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ i ≤ m, dist (gridPt p i) b < δ := by
  have hnonempty : (Metric.ball b δ).Nonempty := ⟨b, Metric.mem_ball_self hδ⟩
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Vec p)).exists_mem_open
    Metric.isOpen_ball hnonempty
  refine ⟨k + 1, fun m hm => ⟨k + 1, hm, ?_⟩⟩
  simpa [gridPt, Nat.succ_ne_zero, Metric.mem_ball] using hk

lemma measurable_matVec_Xof_const {n p : ℕ} (b : Vec p) :
    Measurable (fun ω : Sample n p => matVec (Xof ω) b) := by
  have hcoord : Measurable (fun ω : Sample n p => fun i : Fin n =>
      ∑ j : Fin p, ω.1 (i, j) * b j) := by
    refine measurable_pi_lambda _ ?_
    intro i
    refine Finset.measurable_fun_sum Finset.univ ?_
    intro j _
    have hXij : Measurable (fun ω : Sample n p => ω.1 (i, j)) :=
      (measurable_pi_apply (i, j) :
        Measurable (fun f : (Fin n × Fin p → ℝ) => f (i, j))).comp measurable_fst
    exact hXij.mul_const (b j)
  have hto : Measurable (fun ω : Sample n p => WithLp.toLp 2 (fun i : Fin n =>
      ∑ j : Fin p, ω.1 (i, j) * b j)) :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  simpa [matVec, Xof, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct] using hto

lemma measurable_lassoObj_sample {n p : ℕ} (lam : ℝ) (b : Vec p) :
    Measurable (fun ω : Sample n p => lassoObj (Xof ω) (yOf ω) lam b) := by
  unfold lassoObj
  have hmat := measurable_matVec_Xof_const (n := n) (p := p) b
  have hym : Measurable (fun ω : Sample n p => yOf ω) := continuous_yOf.measurable
  have hnorm : Measurable (fun ω : Sample n p => ‖yOf ω - matVec (Xof ω) b‖) :=
    continuous_norm.measurable.comp (hym.sub hmat)
  have hsq : Measurable (fun ω : Sample n p => ‖yOf ω - matVec (Xof ω) b‖ ^ 2) :=
    hnorm.pow_const 2
  exact (measurable_const.mul hsq).add measurable_const

/-! ### Strictly convex quadratic perturbations -/

def tiltObj {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (b : Vec p) : ℝ :=
  lassoObj X y lam b + eps * ‖b‖ ^ 2

lemma continuous_tiltObj {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) :
    Continuous (fun b : Vec p => tiltObj X y lam eps b) := by
  unfold tiltObj
  exact (continuous_lassoObj X y lam).add
    (continuous_const.mul (continuous_norm.pow 2))

lemma measurable_tiltObj_sample {n p : ℕ} (lam eps : ℝ) (b : Vec p) :
    Measurable (fun ω : Sample n p => tiltObj (Xof ω) (yOf ω) lam eps b) := by
  unfold tiltObj
  exact (measurable_lassoObj_sample lam b).add measurable_const

lemma norm_half_add_sq {p : ℕ} (b c : Vec p) :
    ‖(1 / 2 : ℝ) • (b + c)‖ ^ 2 =
      (‖b‖ ^ 2 + ‖c‖ ^ 2) / 2 - ‖b - c‖ ^ 2 / 4 := by
  have hpar : ‖b + c‖ ^ 2 + ‖b - c‖ ^ 2 = 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hnorm : ‖(1 / 2 : ℝ) • (b + c)‖ ^ 2 = ‖b + c‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [hnorm]
  nlinarith

lemma tiltObj_midpoint_le {n p : ℕ} (X : Mat n p) (y : Vec n) {lam eps : ℝ}
    (hlam : 0 ≤ lam) (_heps : 0 ≤ eps) (b c : Vec p) :
    tiltObj X y lam eps ((1 / 2 : ℝ) • (b + c)) ≤
      (tiltObj X y lam eps b + tiltObj X y lam eps c) / 2 -
        eps * ‖b - c‖ ^ 2 / 4 := by
  unfold tiltObj
  have h1 := lassoObj_midpoint_le X y hlam b c
  have h2 := norm_half_add_sq b c
  have h3 : eps * ‖(1 / 2 : ℝ) • (b + c)‖ ^ 2 =
      eps * ((‖b‖ ^ 2 + ‖c‖ ^ 2) / 2) - eps * ‖b - c‖ ^ 2 / 4 := by
    rw [h2]
    ring
  nlinarith

lemma exists_tilt_minimizer {n p : ℕ} (X : Mat n p) (y : Vec n) {lam eps : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) :
    ∃ b : Vec p, ∀ c : Vec p, tiltObj X y lam eps b ≤ tiltObj X y lam eps c := by
  let R : ℝ := lassoObj X y lam 0 / lam
  have hR : 0 ≤ R := by
    dsimp [R]
    rw [lassoObj_zero]
    positivity
  have hne : (Metric.closedBall (0 : Vec p) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  have hcomp : IsCompact (Metric.closedBall (0 : Vec p) R) :=
    ProperSpace.isCompact_closedBall (0 : Vec p) R
  obtain ⟨b, hbmem, hbmin⟩ := hcomp.exists_isMinOn hne (continuous_tiltObj X y lam eps).continuousOn
  refine ⟨b, fun c => ?_⟩
  by_cases hc : c ∈ Metric.closedBall (0 : Vec p) R
  · exact hbmin hc
  · have hcout : R < ‖c‖ := by
      have hnot : ¬ dist c 0 ≤ R := by simpa [Metric.mem_closedBall] using hc
      simpa [dist_zero_right] using lt_of_not_ge hnot
    have h0mem : (0 : Vec p) ∈ Metric.closedBall (0 : Vec p) R :=
      Metric.mem_closedBall_self hR
    have hb_le0 : tiltObj X y lam eps b ≤ tiltObj X y lam eps 0 := hbmin h0mem
    have h0val : tiltObj X y lam eps 0 = lassoObj X y lam 0 := by simp [tiltObj]
    have hlamR : lam * R = lassoObj X y lam 0 := by
      dsimp [R]
      field_simp [hlam.ne']
    have hc_ge : lam * R < lam * ‖c‖ := mul_lt_mul_of_pos_left hcout hlam
    have hlow := lassoObj_ge_lam_norm X y hlam.le c
    have hpert : 0 ≤ eps * ‖c‖ ^ 2 := mul_nonneg heps.le (sq_nonneg _)
    unfold tiltObj at hb_le0 h0val ⊢
    linarith

lemma tilt_minimizer_unique {n p : ℕ} (X : Mat n p) (y : Vec n) {lam eps : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) {b c : Vec p}
    (hb : ∀ d : Vec p, tiltObj X y lam eps b ≤ tiltObj X y lam eps d)
    (hc : ∀ d : Vec p, tiltObj X y lam eps c ≤ tiltObj X y lam eps d) : b = c := by
  have hbc : tiltObj X y lam eps b = tiltObj X y lam eps c := le_antisymm (hb c) (hc b)
  have hmid := tiltObj_midpoint_le X y hlam heps.le b c
  have hbmid : tiltObj X y lam eps b ≤
      tiltObj X y lam eps ((1 / 2 : ℝ) • (b + c)) := hb _
  have hm : tiltObj X y lam eps b ≤
      (tiltObj X y lam eps b + tiltObj X y lam eps c) / 2 - eps * ‖b - c‖ ^ 2 / 4 :=
    hbmid.trans hmid
  rw [hbc] at hm
  have hnonneg : 0 ≤ eps * ‖b - c‖ ^ 2 / 4 := by positivity
  have hsq_le : eps * ‖b - c‖ ^ 2 ≤ 0 := by linarith
  have hsq_nonneg : 0 ≤ ‖b - c‖ ^ 2 := sq_nonneg _
  have hsq : ‖b - c‖ ^ 2 = 0 := by nlinarith
  have hnorm : ‖b - c‖ = 0 := by exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Finite-grid selection for the fixed quadratic perturbation `eps`. -/
def gridTiltObj {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (i : ℕ) : ℝ :=
  tiltObj X y lam eps (gridPt p i)

lemma exists_isGridMinTilt {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (m : ℕ) :
    ∃ i ≤ m, ∀ j ≤ m, gridTiltObj X y lam eps i ≤ gridTiltObj X y lam eps j := by
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (m + 1))
    (fun i => gridTiltObj X y lam eps i) hne
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ⟨i, hi_le, fun j hj => hmin j ?_⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)

noncomputable def gridArgminIdxTilt {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ)
    (m : ℕ) : ℕ :=
  Nat.find (exists_isGridMinTilt X y lam eps m)

def gridArgminVecTilt {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (m : ℕ) : Vec p :=
  gridPt p (gridArgminIdxTilt X y lam eps m)

lemma gridArgminIdxTilt_le {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (m : ℕ) :
    gridArgminIdxTilt X y lam eps m ≤ m :=
  (Nat.find_spec (exists_isGridMinTilt X y lam eps m)).1

lemma gridArgminIdxTilt_min {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) (m : ℕ)
    {j : ℕ} (hj : j ≤ m) :
    gridTiltObj X y lam eps (gridArgminIdxTilt X y lam eps m) ≤ gridTiltObj X y lam eps j :=
  (Nat.find_spec (exists_isGridMinTilt X y lam eps m)).2 j hj

lemma measurable_gridTiltObj_sample {n p : ℕ} (lam eps : ℝ) (i : ℕ) :
    Measurable (fun ω : Sample n p => gridTiltObj (Xof ω) (yOf ω) lam eps i) :=
  measurable_tiltObj_sample lam eps (gridPt p i)

lemma measurable_gridArgminVecTilt_sample {n p : ℕ} (lam eps : ℝ) (m : ℕ) :
    Measurable (fun ω : Sample n p => gridArgminVecTilt (Xof ω) (yOf ω) lam eps m) := by
  classical
  let P : Sample n p → ℕ → Prop := fun ω i =>
    i ≤ m ∧ ∀ j ≤ m,
      gridTiltObj (Xof ω) (yOf ω) lam eps i ≤ gridTiltObj (Xof ω) (yOf ω) lam eps j
  have hp : ∀ ω, ∃ N, P ω N := fun ω => exists_isGridMinTilt (Xof ω) (yOf ω) lam eps m
  have hm : ∀ k : ℕ, MeasurableSet {ω : Sample n p | P ω k} := by
    intro k
    by_cases hk : k ≤ m
    · have hset : {ω : Sample n p | P ω k} =
          ⋂ j ∈ Finset.range (m + 1),
            {ω : Sample n p | gridTiltObj (Xof ω) (yOf ω) lam eps k ≤
              gridTiltObj (Xof ω) (yOf ω) lam eps j} := by
        ext ω
        simp only [P, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
        constructor
        · intro h j hj
          exact h.2 j (Nat.lt_succ_iff.mp hj)
        · intro h
          exact ⟨hk, fun j hj => h j (Nat.lt_succ_of_le hj)⟩
      rw [hset]
      refine Finset.measurableSet_biInter _ fun j _ => ?_
      exact measurableSet_le (measurable_gridTiltObj_sample lam eps k)
        (measurable_gridTiltObj_sample lam eps j)
    · have hset : {ω : Sample n p | P ω k} = ∅ := by
        ext ω
        simp [P, hk]
      rw [hset]
      exact MeasurableSet.empty
  have hidx : Measurable (fun ω : Sample n p => Nat.find (hp ω)) := measurable_find hp hm
  have hpt : Measurable (gridPt p) := measurable_of_countable _
  have hfun : (fun ω : Sample n p => gridArgminVecTilt (Xof ω) (yOf ω) lam eps m) =
      fun ω => gridPt p (Nat.find (hp ω)) := by
    funext ω
    rfl
  rw [hfun]
  exact hpt.comp hidx

/-! ### Minimum-norm Lasso minimizer -/

def lassoMinSet {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) : Set (Vec p) :=
  {b | ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c}

lemma isClosed_lassoMinSet {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) :
    IsClosed (lassoMinSet X y lam) := by
  have hset : lassoMinSet X y lam =
      ⋂ c : Vec p, {b : Vec p | lassoObj X y lam b ≤ lassoObj X y lam c} := by
    ext b
    simp [lassoMinSet]
  rw [hset]
  exact isClosed_iInter fun c =>
    isClosed_le (continuous_lassoObj X y lam) continuous_const

lemma lassoMinSet_nonempty {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} (hlam : 0 < lam) :
    (lassoMinSet X y lam).Nonempty :=
  exists_lasso_minimizer X y hlam

lemma lassoMinSet_subset_closedBall {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) :
    lassoMinSet X y lam ⊆ Metric.closedBall (0 : Vec p) (lassoObj X y lam 0 / lam) := by
  intro b hb
  have hle : lassoObj X y lam b ≤ lassoObj X y lam 0 := hb 0
  have hlow := lassoObj_ge_lam_norm X y hlam.le b
  have hnorm : ‖b‖ ≤ lassoObj X y lam 0 / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hnorm

lemma lassoMinSet_midpoint_mem {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 ≤ lam) {b c : Vec p} (hb : b ∈ lassoMinSet X y lam)
    (hc : c ∈ lassoMinSet X y lam) :
    (1 / 2 : ℝ) • (b + c) ∈ lassoMinSet X y lam := by
  intro d
  have hbc : lassoObj X y lam b = lassoObj X y lam c := le_antisymm (hb c) (hc b)
  have hmid := lassoObj_midpoint_le X y hlam b c
  calc
    lassoObj X y lam ((1 / 2 : ℝ) • (b + c))
        ≤ (lassoObj X y lam b + lassoObj X y lam c) / 2 := hmid
    _ = lassoObj X y lam b := by rw [hbc]; ring
    _ ≤ lassoObj X y lam d := hb d

lemma isCompact_lassoMinSet {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) : IsCompact (lassoMinSet X y lam) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Vec p) (lassoObj X y lam 0 / lam)) :=
    ProperSpace.isCompact_closedBall (0 : Vec p) _
  exact hcomp.of_isClosed_subset (isClosed_lassoMinSet X y lam)
    (lassoMinSet_subset_closedBall X y hlam)

/-- A Lasso minimizer of minimum Euclidean norm. -/
noncomputable def lassoMinNormVec {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) : Vec p :=
  if hlam : 0 < lam then
    Classical.choose
      ((isCompact_lassoMinSet X y hlam).exists_isMinOn
        (lassoMinSet_nonempty X y hlam) continuous_norm.continuousOn)
  else 0

lemma lassoMinNormVec_mem {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) :
    lassoMinNormVec X y lam ∈ lassoMinSet X y lam := by
  unfold lassoMinNormVec
  rw [dif_pos hlam]
  exact (Classical.choose_spec
    ((isCompact_lassoMinSet X y hlam).exists_isMinOn
      (lassoMinSet_nonempty X y hlam) continuous_norm.continuousOn)).1

lemma lassoMinNormVec_isMinNorm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) {b : Vec p} (hb : b ∈ lassoMinSet X y lam) :
    ‖lassoMinNormVec X y lam‖ ≤ ‖b‖ := by
  unfold lassoMinNormVec
  rw [dif_pos hlam]
  exact (Classical.choose_spec
    ((isCompact_lassoMinSet X y hlam).exists_isMinOn
      (lassoMinSet_nonempty X y hlam) continuous_norm.continuousOn)).2 hb

lemma eq_of_lassoMin_minNorm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 ≤ lam) {b c : Vec p}
    (hb : b ∈ lassoMinSet X y lam) (hc : c ∈ lassoMinSet X y lam)
    (hbmin : ∀ d ∈ lassoMinSet X y lam, ‖b‖ ≤ ‖d‖)
    (hcmin : ∀ d ∈ lassoMinSet X y lam, ‖c‖ ≤ ‖d‖) : b = c := by
  have hnorm_eq : ‖b‖ = ‖c‖ := le_antisymm (hbmin c hc) (hcmin b hb)
  by_contra hne
  let mid : Vec p := (1 / 2 : ℝ) • (b + c)
  have hmid_mem : mid ∈ lassoMinSet X y lam := lassoMinSet_midpoint_mem X y hlam hb hc
  have hb_le_mid : ‖b‖ ≤ ‖mid‖ := hbmin mid hmid_mem
  have hpos : 0 < ‖b - c‖ ^ 2 := by
    have hsub : b - c ≠ 0 := sub_ne_zero.mpr hne
    exact sq_pos_of_pos (norm_pos_iff.mpr hsub)
  have hmid_sq := norm_half_add_sq b c
  have hsq_lt : ‖mid‖ ^ 2 < ‖b‖ ^ 2 := by
    dsimp [mid]
    rw [hmid_sq, hnorm_eq]
    nlinarith
  have hsq_le : ‖b‖ ^ 2 ≤ ‖mid‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb_le_mid 2
  linarith

lemma eq_lassoMinNormVec_of_isMinNorm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) {b : Vec p} (hb : b ∈ lassoMinSet X y lam)
    (hmin : ∀ d ∈ lassoMinSet X y lam, ‖b‖ ≤ ‖d‖) :
    b = lassoMinNormVec X y lam := by
  exact eq_of_lassoMin_minNorm X y hlam.le hb (lassoMinNormVec_mem X y hlam)
    hmin (fun d hd => lassoMinNormVec_isMinNorm X y hlam hd)

/-! ### Strictly convex tilt selection and its limit as the tilt vanishes -/

/-- Pointwise limit of the finite-grid minimizers of the tilted objective. -/
noncomputable def tiltSelect {n p : ℕ} (X : Mat n p) (y : Vec n) (lam eps : ℝ) : Vec p :=
  limUnder atTop (fun m : ℕ => gridArgminVecTilt X y lam eps m)

lemma tiltObj_strong_gap {n p : ℕ} (X : Mat n p) (y : Vec n) {lam eps : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 ≤ eps) {b g : Vec p}
    (hb : ∀ c : Vec p, tiltObj X y lam eps b ≤ tiltObj X y lam eps c) :
    eps * ‖g - b‖ ^ 2 / 2 ≤ tiltObj X y lam eps g - tiltObj X y lam eps b := by
  let mid : Vec p := (1 / 2 : ℝ) • (g + b)
  have hmid := tiltObj_midpoint_le X y hlam heps g b
  have hbmid : tiltObj X y lam eps b ≤ tiltObj X y lam eps mid := hb mid
  have hmid_eq : tiltObj X y lam eps mid ≤
      (tiltObj X y lam eps g + tiltObj X y lam eps b) / 2 - eps * ‖g - b‖ ^ 2 / 4 := by
    simpa [mid, norm_sub_rev] using hmid
  nlinarith

lemma exists_tiltMin_and_tendsto {n p : ℕ} (X : Mat n p) (y : Vec n)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) :
    ∃ b : Vec p,
      (∀ c : Vec p, tiltObj X y lam eps b ≤ tiltObj X y lam eps c) ∧
      Tendsto (fun m : ℕ => gridArgminVecTilt X y lam eps m) atTop (𝓝 b) := by
  obtain ⟨b, hbmin⟩ := exists_tilt_minimizer X y hlam heps
  refine ⟨b, hbmin, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let gap : ℝ := eps * δ ^ 2 / 2
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hcont : Tendsto (fun z : Vec p => tiltObj X y lam eps z) (𝓝 b)
      (𝓝 (tiltObj X y lam eps b)) :=
    (continuous_tiltObj X y lam eps).tendsto b
  have hev : ∀ᶠ z in 𝓝 b, tiltObj X y lam eps z < tiltObj X y lam eps b + gap :=
    hcont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨N, hN⟩ := gridPt_dense_approx (p := p) b (lt_min hδ hrpos)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨i, hi, hdist⟩ := hN m hm
  have hdist_r : dist (gridPt p i) b < r := lt_of_lt_of_le hdist (min_le_right _ _)
  have hvalue_i : tiltObj X y lam eps (gridPt p i) < tiltObj X y lam eps b + gap :=
    hr hdist_r
  have hmin_i := gridArgminIdxTilt_min X y lam eps m hi
  have hle_grid : tiltObj X y lam eps (gridArgminVecTilt X y lam eps m) ≤
      tiltObj X y lam eps (gridPt p i) := hmin_i
  have hstrong := tiltObj_strong_gap X y hlam.le heps.le hbmin
    (g := gridArgminVecTilt X y lam eps m)
  have hdiff : tiltObj X y lam eps (gridArgminVecTilt X y lam eps m) -
      tiltObj X y lam eps b < gap := by linarith
  have hsq_lt : eps * ‖gridArgminVecTilt X y lam eps m - b‖ ^ 2 / 2 < gap :=
    lt_of_le_of_lt hstrong hdiff
  have hsq_lt' : ‖gridArgminVecTilt X y lam eps m - b‖ ^ 2 < δ ^ 2 := by
    dsimp [gap] at hsq_lt
    have hepspos : 0 < eps / 2 := by positivity
    have h1 : (eps / 2) * ‖gridArgminVecTilt X y lam eps m - b‖ ^ 2 <
        (eps / 2) * δ ^ 2 := by nlinarith
    exact (mul_lt_mul_iff_of_pos_left hepspos).mp h1
  have hnorm_lt : ‖gridArgminVecTilt X y lam eps m - b‖ < δ :=
    (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsq_lt'
  simpa [dist_eq_norm] using hnorm_lt

lemma gridArgminVecTilt_tendsto_tiltSelect {n p : ℕ} (X : Mat n p) (y : Vec n)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) :
    Tendsto (fun m : ℕ => gridArgminVecTilt X y lam eps m) atTop
      (𝓝 (tiltSelect X y lam eps)) := by
  obtain ⟨b, _, hb_tendsto⟩ := exists_tiltMin_and_tendsto X y hlam heps
  unfold tiltSelect
  rw [hb_tendsto.limUnder_eq]
  exact hb_tendsto

lemma tiltSelect_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) {lam eps : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) :
    ∀ c : Vec p, tiltObj X y lam eps (tiltSelect X y lam eps) ≤ tiltObj X y lam eps c := by
  obtain ⟨b, hbmin, hb_tendsto⟩ := exists_tiltMin_and_tendsto X y hlam heps
  have hlim := gridArgminVecTilt_tendsto_tiltSelect X y hlam heps
  have hEq : tiltSelect X y lam eps = b := tendsto_nhds_unique hlim hb_tendsto
  rw [hEq]
  exact hbmin

lemma measurable_tiltSelect_sample {n p : ℕ} (lam eps : ℝ) :
    Measurable (fun ω : Sample n p => tiltSelect (Xof ω) (yOf ω) lam eps) := by
  have hstrong : StronglyMeasurable
      (fun ω : Sample n p => limUnder atTop
        (fun m : ℕ => gridArgminVecTilt (Xof ω) (yOf ω) lam eps m)) := by
    apply StronglyMeasurable.limUnder
    intro m
    exact (measurable_gridArgminVecTilt_sample (n := n) (p := p) lam eps m).stronglyMeasurable
  exact stronglyMeasurable_iff_measurable.mp hstrong

/-- Measurable selection of the minimum-norm Lasso minimizer for fixed `λ > 0`. -/
noncomputable def lassoSelect {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) : Vec p :=
  if hlam : 0 < lam then
    limUnder atTop (fun k : ℕ => tiltSelect X y lam ((k : ℝ) + 1)⁻¹)
  else 0

lemma eps_tendsto_zero : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [one_div] using tendsto_inv_atTop_zero.comp h

lemma lassoSelect_tendsto_minNorm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun k : ℕ => tiltSelect X y lam ((k : ℝ) + 1)⁻¹) atTop
      (𝓝 (lassoMinNormVec X y lam)) := by
  let bstar : Vec p := lassoMinNormVec X y lam
  let K : Set (Vec p) := lassoMinSet X y lam
  let R : ℝ := lassoObj X y lam 0 / lam
  have hR : 0 ≤ R := by
    dsimp [R]
    rw [lassoObj_zero]
    positivity
  have hballcomp : IsCompact (Metric.closedBall (0 : Vec p) R) :=
    ProperSpace.isCompact_closedBall (0 : Vec p) R
  refine hballcomp.tendsto_nhds_of_unique_mapClusterPt (f := fun k : ℕ =>
    tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ?_ ?_
  · filter_upwards with k
    have heps : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hmin := tiltSelect_isMin X y hlam heps
    have hle0 : tiltObj X y lam ((k : ℝ) + 1)⁻¹
        (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ≤
        tiltObj X y lam ((k : ℝ) + 1)⁻¹ 0 := hmin 0
    have hlasso : lassoObj X y lam (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ≤
        lassoObj X y lam 0 := by
      have hsq : 0 ≤ ((k : ℝ) + 1)⁻¹ *
          ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ^ 2 := by positivity
      unfold tiltObj at hle0
      have h0norm : ‖(0 : Vec p)‖ = 0 := norm_zero
      rw [h0norm] at hle0
      linarith
    have hnorm : ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ≤ R := by
      have hlow := lassoObj_ge_lam_norm X y hlam.le
        (tiltSelect X y lam ((k : ℝ) + 1)⁻¹)
      have hdiv : lassoObj X y lam 0 / lam = R := rfl
      rw [← hdiv]
      rw [le_div_iff₀ hlam]
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm
  · intro x _ hcl
    have hfreq := mapClusterPt_iff_frequently.mp hcl
    -- Show `x` is a Lasso minimizer.
    have hxK : x ∈ K := by
      intro c
      by_contra hnot
      push_neg at hnot
      have hgap : 0 < lassoObj X y lam x - lassoObj X y lam c := sub_pos.mpr hnot
      let δl : ℝ := (lassoObj X y lam x - lassoObj X y lam c) / 4
      have hδl : 0 < δl := by dsimp [δl]; positivity
      have hcont : Tendsto (fun z : Vec p => lassoObj X y lam z) (𝓝 x)
          (𝓝 (lassoObj X y lam x)) := (continuous_lassoObj X y lam).tendsto x
      have hev : ∀ᶠ z in 𝓝 x, lassoObj X y lam x - δl < lassoObj X y lam z :=
        hcont.eventually (Ioi_mem_nhds (by linarith : lassoObj X y lam x - δl <
          lassoObj X y lam x))
      obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      have hfreq_ball : ∃ᶠ k : ℕ in atTop,
          dist (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) x < r :=
        hfreq (Metric.ball x r) (Metric.ball_mem_nhds x hrpos)
      have heps_ev : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) + 1)⁻¹ * ‖c‖ ^ 2 < δl := by
        have hepsT := eps_tendsto_zero.eventually
          (Iio_mem_nhds (show 0 < δl / (‖c‖ ^ 2 + 1) by positivity))
        filter_upwards [hepsT] with k hk
        have hden : 0 < ‖c‖ ^ 2 + 1 := by positivity
        have hlt : ((k : ℝ) + 1)⁻¹ < δl / (‖c‖ ^ 2 + 1) := hk
        have hmul := mul_lt_mul_of_pos_right hlt hden
        rw [div_mul_cancel₀ _ hden.ne'] at hmul
        have hle : ‖c‖ ^ 2 ≤ ‖c‖ ^ 2 + 1 := by linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hmul
      have hboth := Filter.Frequently.and_eventually hfreq_ball heps_ev
      obtain ⟨k, hdist, hepsc⟩ := hboth.exists
      have hdist' : dist (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) x < r := hdist
      have hclose_obj : lassoObj X y lam x - δl <
          lassoObj X y lam (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) := by
        apply hr
        exact Metric.mem_ball.mpr hdist'
      have hmin := tiltSelect_isMin X y hlam (by positivity : 0 < ((k : ℝ) + 1)⁻¹)
      have htilt_le : tiltObj X y lam ((k : ℝ) + 1)⁻¹
          (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ≤
          tiltObj X y lam ((k : ℝ) + 1)⁻¹ c := hmin c
      have hpert_nonneg : 0 ≤ ((k : ℝ) + 1)⁻¹ *
          ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ^ 2 := by positivity
      have hlasso_le : lassoObj X y lam (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ≤
          lassoObj X y lam c + ((k : ℝ) + 1)⁻¹ * ‖c‖ ^ 2 := by
        unfold tiltObj at htilt_le
        linarith
      have hcontra : lassoObj X y lam x < lassoObj X y lam c + 2 * δl := by
        linarith
      have h2δ : 2 * δl = (lassoObj X y lam x - lassoObj X y lam c) / 2 := by
        dsimp [δl]; ring
      rw [h2δ] at hcontra
      have hhalf_lt : lassoObj X y lam c + (lassoObj X y lam x - lassoObj X y lam c) / 2 <
          lassoObj X y lam x := by
        linarith
      linarith
    -- Show `x` has minimum norm in `K`.
    have hxmin : ∀ c ∈ K, ‖x‖ ≤ ‖c‖ := by
      intro c hc
      let S : Set (Vec p) := {z | ‖z‖ ≤ ‖c‖}
      have hclosed : IsClosed S := isClosed_le continuous_norm continuous_const
      have hmemS : ∀ᶠ k : ℕ in atTop,
          tiltSelect X y lam ((k : ℝ) + 1)⁻¹ ∈ S := by
        filter_upwards with k
        have hmin := tiltSelect_isMin X y hlam (by positivity : 0 < ((k : ℝ) + 1)⁻¹)
        have htilt_le : tiltObj X y lam ((k : ℝ) + 1)⁻¹
            (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) ≤
            tiltObj X y lam ((k : ℝ) + 1)⁻¹ c := hmin c
        have hlasso_c : lassoObj X y lam c ≤
            lassoObj X y lam (tiltSelect X y lam ((k : ℝ) + 1)⁻¹) := hc _
        have hsq_le : (((k : ℝ) + 1)⁻¹) *
            ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ^ 2 ≤
            ((k : ℝ) + 1)⁻¹ * ‖c‖ ^ 2 := by
          unfold tiltObj at htilt_le
          linarith
        have hepspos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
        have hsq := (mul_le_mul_iff_of_pos_left hepspos).mp hsq_le
        have hnorm_sq : ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ^ 2 ≤ ‖c‖ ^ 2 := hsq
        have hnorm : ‖tiltSelect X y lam ((k : ℝ) + 1)⁻¹‖ ≤ ‖c‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
        simpa [S] using hnorm
      have hSmap : S ∈ Filter.map (fun k : ℕ =>
          tiltSelect X y lam ((k : ℝ) + 1)⁻¹) atTop := hmemS
      have hxS : x ∈ S := by
        have hclos := hcl.clusterPt.mem_closure_of_mem S hSmap
        simpa [hclosed.closure_eq] using hclos
      simpa [S] using hxS
    exact eq_lassoMinNormVec_of_isMinNorm X y hlam hxK hxmin

lemma lassoSelect_eq_minNorm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) :
    lassoSelect X y lam = lassoMinNormVec X y lam := by
  unfold lassoSelect
  rw [dif_pos hlam]
  exact (lassoSelect_tendsto_minNorm X y hlam).limUnder_eq

lemma lassoSelect_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ}
    (hlam : 0 < lam) :
    ∀ b : Vec p, lassoObj X y lam (lassoSelect X y lam) ≤ lassoObj X y lam b := by
  rw [lassoSelect_eq_minNorm X y hlam]
  exact lassoMinNormVec_mem X y hlam

lemma measurable_lassoSelect_sample {n p : ℕ} (lam : ℝ) :
    Measurable (fun ω : Sample n p => lassoSelect (Xof ω) (yOf ω) lam) := by
  by_cases hlam : 0 < lam
  · have hstrong : StronglyMeasurable
        (fun ω : Sample n p => limUnder atTop
          (fun k : ℕ => tiltSelect (Xof ω) (yOf ω) lam ((k : ℝ) + 1)⁻¹)) := by
      apply StronglyMeasurable.limUnder
      intro k
      exact (measurable_tiltSelect_sample (n := n) (p := p)
        (lam := lam) (eps := ((k : ℝ) + 1)⁻¹)).stronglyMeasurable
    have hmeas : Measurable
        (fun ω : Sample n p => limUnder atTop
          (fun k : ℕ => tiltSelect (Xof ω) (yOf ω) lam ((k : ℝ) + 1)⁻¹)) :=
      stronglyMeasurable_iff_measurable.mp hstrong
    simpa [lassoSelect, dif_pos hlam] using hmeas
  · simp [lassoSelect, dif_neg hlam]

/-- A measurable Lasso estimator family exists for every noise level and prior law. -/
noncomputable def lassoFamily (n p : ℕ → ℕ) (σ : ℝ) (ν : Measure ℝ) :
    LassoFamily n p σ ν where
  betaHat := fun _ ω lam => lassoSelect (Xof ω) (yOf ω) lam
  measurable_betaHat := fun _ lam => measurable_lassoSelect_sample lam
  isMin_betaHat := by
    intro _ ω lam hlam
    exact lassoSelect_isMin (Xof ω) (yOf ω) hlam

end
end LassoFDR
