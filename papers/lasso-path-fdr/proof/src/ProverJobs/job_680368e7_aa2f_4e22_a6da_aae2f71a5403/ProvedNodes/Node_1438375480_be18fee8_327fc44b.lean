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
open scoped Matrix.Norms.L2Operator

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
theorem lasso_one_sided_support_stability_be18fee8 : ∀ (l K b₀ C ρ c ν η a : ℝ)
    (hl : 0 < l) (hK : 0 < K) (hb₀ : 0 < b₀) (hC : 0 < C)
    (hρ : 0 < ρ) (hc : 0 < c) (hν : 0 < ν) (hη : 0 < η)
    (ha : 0 < a) (haOne : a < 1),
    ∃ h : ℝ, 0 < h ∧
      ∀ (n p : ℕ), 0 < (p : ℝ) →
        ∀ (X : LassoDesign n p) (y : LassoVec n) (fit : LassoPath n p)
          (ell lam : ℝ),
          l ≤ ell → ell ≤ lam → lam - ell ≤ h →
          let b := fit.fit X y ell
          let b' := fit.fit X y lam
          let g : LassoVec p := fun j =>
            (X.transpose.mulVec (y - X.mulVec b)) j / ell
          let g' : LassoVec p := fun j =>
            (X.transpose.mulVec (y - X.mulVec b')) j / lam
          let S := lassoSupport b
          let S' := lassoSupport b'
          let A := @Finset.filter (Fin p) (fun j => 1 - a ≤ |g j|)
            (Classical.decPred _) Finset.univ
          let B := @Finset.filter (Fin p) (fun j => 0 < |b j| ∧ |b j| < ν)
            (Classical.decPred _) Finset.univ
          (∀ j : Fin p, |g j| ≤ 1) →
          (∀ j : Fin p, |g' j| ≤ 1) →
          (∀ j : Fin p, j ∈ S → g j = Real.sign (b j)) →
          (∀ j : Fin p, j ∈ S' → g' j = Real.sign (b' j)) →
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p))‖ ≤ C * Real.sqrt (p : ℝ) →
          ‖(WithLp.toLp 2 b' : EuclideanSpace ℝ (Fin p))‖ ≤ C * Real.sqrt (p : ℝ) →
          ‖X‖ ≤ K →
          (∀ w : LassoVec p, ((lassoSupport w).card : ℝ) ≤ ρ * (p : ℝ) →
            b₀ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin p))‖ ≤
              ‖(WithLp.toLp 2 (X.mulVec w) : EuclideanSpace ℝ (Fin n))‖) →
          (A.card : ℝ) + c * (p : ℝ) ≤ ρ * (p : ℝ) →
          ((S' \ S).card : ℝ) / (p : ℝ) ≤ ((A \ S).card : ℝ) / (p : ℝ) + η ∧
          ((S \ S').card : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / (p : ℝ) + η := by
  /- @proof-region region.target-node.session.33743a3100707fc0 begin -/
  classical
  intro l K b₀ C ρ c ν η a hl hK hb₀ hC hρ hc hν hη ha haOne
  let t := min (a * l * Real.sqrt η / K) (ν * Real.sqrt η * b₀ / (1 + K + b₀))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htK : K * t ≤ a * l * Real.sqrt η := by
    have hh := (le_div_iff₀ hK).mp (min_le_left (a * l * Real.sqrt η / K)
      (ν * Real.sqrt η * b₀ / (1 + K + b₀)))
    simpa [t, mul_comm] using hh
  have htb : t * (1 + K + b₀) ≤ ν * Real.sqrt η * b₀ :=
    (le_div_iff₀ (by positivity : 0 < 1 + K + b₀)).mp (min_le_right _ _)
  let h := min (t ^ 2 / (2 * C)) (t * (a * l) * Real.sqrt c / (2 * C))
  refine ⟨h, lt_min (by positivity) (by positivity), ?_⟩
  intro n p hp X y fit ell lam hell hlam he b b' g g' S S' A B hg hg' hs hs' hb hb' hX hSparse hA
  let e := lam - ell
  let v : LassoVec p := b' - b
  let N (d : ℕ) (w : LassoVec d) := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖
  have hNsq (d : ℕ) (w : LassoVec d) : N d w ^ 2 = ∑ j, w j ^ 2 := by
    simpa [N, Real.norm_eq_abs, sq_abs] using
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)))
  have hNnonneg (d : ℕ) (w : LassoVec d) : 0 ≤ N d w := norm_nonneg _
  have hNsub (d : ℕ) (w z : LassoVec d) : N d (w - z) ≤ N d w + N d z := by
    exact norm_sub_le (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z)
  have hNadd (d : ℕ) (w z : LassoVec d) : N d (w + z) ≤ N d w + N d z := by
    exact norm_add_le (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z)
  have hOp (m d : ℕ) (Y : LassoDesign m d) (w : LassoVec d) :
      N m (Y.mulVec w) ≤ ‖Y‖ * N d w :=
    Matrix.l2_opNorm_mulVec Y (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))
  have hEll : 0 < ell := hl.trans_le hell
  have hLam : 0 < lam := hEll.trans_le hlam
  have he₀ : 0 ≤ e := sub_nonneg.mpr hlam
  have he₁ : 2 * C * e ≤ t ^ 2 := by
    have hh : e ≤ t ^ 2 / (2 * C) := he.trans (min_le_left _ _)
    simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
  have he₂ : 2 * C * e ≤ t * (a * l) * Real.sqrt c := by
    have hh : e ≤ t * (a * l) * Real.sqrt c / (2 * C) := he.trans (min_le_right _ _)
    simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hh
  have hmem (w : LassoVec p) (j : Fin p) : j ∈ lassoSupport w ↔ w j ≠ 0 := by
    simp [lassoSupport]
  have hmemA (j : Fin p) : j ∈ A ↔ 1 - a ≤ |g j| := by simp [A]
  have hmemB (j : Fin p) : j ∈ B ↔ 0 < |b j| ∧ |b j| < ν := by simp [B]
  have hsign (w z : LassoVec p) (hz : ∀ j, j ∈ lassoSupport w → z j = Real.sign (w j))
      (j : Fin p) : z j * w j = |w j| := by
    rcases lt_trichotomy (w j) 0 with hj | hj | hj
    · rw [hz j ((hmem w j).2 hj.ne), Real.sign_of_neg hj, abs_of_neg hj]
      ring
    · simp [hj]
    · rw [hz j ((hmem w j).2 hj.ne'), Real.sign_of_pos hj, abs_of_pos hj, one_mul]
  have hunit (w z : LassoVec p) (hz : ∀ j, j ∈ lassoSupport w → z j = Real.sign (w j))
      (j : Fin p) (hj : j ∈ lassoSupport w) : |z j| = 1 := by
    rcases lt_or_gt_of_ne ((hmem w j).1 hj) with hh | hh
    · rw [hz j hj, Real.sign_of_neg hh]; norm_num
    · rw [hz j hj, Real.sign_of_pos hh]; norm_num
  have hSA : S ⊆ A := by
    intro j hj
    exact (hmemA j).2 (by rw [hunit b g hs j hj]; linarith)
  have hraw : X.transpose.mulVec (X.mulVec v) = fun j => ell * g j - lam * g' j := by
    have hd : X.mulVec v = (y - X.mulVec b) - (y - X.mulVec b') := by
      rw [show v = b' - b from rfl, Matrix.mulVec_sub]
      abel
    rw [hd, Matrix.mulVec_sub]
    funext j
    change (X.transpose.mulVec (y - X.mulVec b)) j -
      (X.transpose.mulVec (y - X.mulVec b')) j = _
    have h₁ : g j * ell = (X.transpose.mulVec (y - X.mulVec b)) j :=
      div_mul_cancel₀ _ hEll.ne'
    have h₂ : g' j * lam = (X.transpose.mulVec (y - X.mulVec b')) j :=
      div_mul_cancel₀ _ hLam.ne'
    rw [← h₁, ← h₂]
    ring
  let U : Finset (Fin p) := Finset.univ \ A
  let M : ℝ := ∑ j ∈ U, |v j|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have habsprod (x z : ℝ) (hx : |x| ≤ 1) : x * z ≤ |z| :=
    calc
      x * z ≤ |x * z| := le_abs_self _
      _ = |x| * |z| := abs_mul _ _
      _ ≤ |z| := by simpa using mul_le_mul_of_nonneg_right hx (abs_nonneg z)
  have hGap (j : Fin p) :
      (if j ∉ A then a * |v j| else 0) ≤ (g' j - g j) * v j := by
    by_cases hj : j ∈ A
    · have h₁ := hsign b g hs j
      have h₂ := hsign b' g' hs' j
      have h₃ := habsprod (g j) (b' j) (hg j)
      have h₄ := habsprod (g' j) (b j) (hg' j)
      rw [if_neg (not_not_intro hj)]
      change 0 ≤ (g' j - g j) * (b' j - b j)
      nlinarith only [h₁, h₂, h₃, h₄]
    · have hz : b j = 0 := by
        by_contra hne
        exact hj (hSA ((hmem b j).2 hne))
      have hv : v j = b' j := by change b' j - b j = _; rw [hz, sub_zero]
      have hglt : |g j| ≤ 1 - a := (lt_of_not_ge (fun hh => hj ((hmemA j).2 hh))).le
      have hle : g j * b' j ≤ (1 - a) * |b' j| := calc
        _ ≤ |g j * b' j| := le_abs_self _
        _ = |g j| * |b' j| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hglt (abs_nonneg _)
      rw [if_pos hj, hv]
      nlinarith only [hle, hsign b' g' hs' j]
  have hGapSum : a * M ≤ ∑ j, (g' j - g j) * v j := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun j _ => hGap j)
    unfold M U
    rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    exact hh
  have hEnergyId : N n (X.mulVec v) ^ 2 = ∑ j, (ell * g j - lam * g' j) * v j := by
    calc
      _ = X.mulVec v ⬝ᵥ X.mulVec v := by
        rw [hNsq, dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = X.transpose.mulVec (X.mulVec v) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = _ := by rw [hraw]; rfl
  have hEnergyEq : N n (X.mulVec v) ^ 2 + lam * (∑ j, (g' j - g j) * v j) =
      -e * (∑ j, g j * v j) := by
    rw [hEnergyId, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e]
    ring
  have hSqrtP : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hSqrtPsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp.le
  have hNg : N p g ≤ Real.sqrt (p : ℝ) := by
    apply (sq_le_sq₀ (hNnonneg _ _) hSqrtP).mp
    rw [hNsq, hSqrtPsq]
    calc
      ∑ j, g j ^ 2 ≤ ∑ _j : Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (g j)) zero_le_one).mpr (hg j)
      _ = _ := by simp
  have hNv₀ : N p v ≤ (2 * C) * Real.sqrt (p : ℝ) := by
    have hh := hNsub p b' b
    change N p b' ≤ _ at hb'
    change N p b ≤ _ at hb
    linarith only [hh, hb, hb']
  have hCS : |∑ j, g j * v j| ≤ N p v * N p g := by
    have hh := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))
      (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin p))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hh
    exact hh
  have hEnergy : N n (X.mulVec v) ^ 2 + (a * l) * M ≤ 2 * C * e * (p : ℝ) := by
    have hcoeff : (a * l) * M ≤ lam * (∑ j, (g' j - g j) * v j) := calc
      _ = l * (a * M) := by ring
      _ ≤ lam * (a * M) := mul_le_mul_of_nonneg_right (hell.trans hlam) (mul_nonneg ha.le hM)
      _ ≤ _ := mul_le_mul_of_nonneg_left hGapSum hLam.le
    have hbound : |∑ j, g j * v j| ≤ 2 * C * (p : ℝ) := calc
      _ ≤ N p v * N p g := hCS
      _ ≤ ((2 * C) * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) :=
        mul_le_mul hNv₀ hNg (hNnonneg _ _) (by positivity)
      _ = 2 * C * (Real.sqrt (p : ℝ)) ^ 2 := by ring
      _ = _ := by rw [hSqrtPsq]
    calc
      _ ≤ N n (X.mulVec v) ^ 2 + lam * (∑ j, (g' j - g j) * v j) := add_le_add_right hcoeff _
      _ = e * (-(∑ j, g j * v j)) := by rw [hEnergyEq]; ring
      _ ≤ e * (2 * C * (p : ℝ)) :=
        mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hbound) he₀
      _ = _ := by ring
  have hPred : N n (X.mulVec v) ≤ t * Real.sqrt (p : ℝ) := by
    apply (sq_le_sq₀ (hNnonneg _ _) (mul_nonneg ht.le hSqrtP)).mp
    calc
      _ ≤ 2 * C * e * (p : ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) hEnergy
      _ ≤ t ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_right he₁ hp.le
      _ = _ := by rw [mul_pow, hSqrtPsq]
  have hMass : M ≤ t * Real.sqrt c * (p : ℝ) := by
    have hh : (a * l) * M ≤ 2 * C * e * (p : ℝ) :=
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) hEnergy
    apply le_of_mul_le_mul_left ?_ (mul_pos ha hl)
    calc
      _ ≤ 2 * C * e * (p : ℝ) := hh
      _ ≤ (t * (a * l) * Real.sqrt c) * (p : ℝ) := mul_le_mul_of_nonneg_right he₂ hp.le
      _ = _ := by ring
  let q := t / Real.sqrt c
  have hSc : 0 < Real.sqrt c := by positivity
  have hq : 0 < q := div_pos ht hSc
  have hqSc : q * Real.sqrt c = t := div_mul_cancel₀ _ hSc.ne'
  have hqcp : q * (c * (p : ℝ)) = t * Real.sqrt c * (p : ℝ) := by
    calc
      _ = q * ((Real.sqrt c * Real.sqrt c) * (p : ℝ)) := by rw [Real.mul_self_sqrt hc.le]
      _ = (q * Real.sqrt c) * Real.sqrt c * (p : ℝ) := by ring
      _ = _ := by rw [hqSc]
  let H := U.filter (fun j => q < |v j|)
  let T := A ∪ H
  let r : LassoVec p := fun j => if j ∈ T then 0 else v j
  let w := v - r
  have hH : (H.card : ℝ) ≤ c * (p : ℝ) := by
    apply le_of_mul_le_mul_left ?_ hq
    calc
      q * (H.card : ℝ) = ∑ _j ∈ H, q := by simp [mul_comm]
      _ ≤ ∑ j ∈ H, |v j| := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.le)
      _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ q * (c * (p : ℝ)) := hqcp ▸ hMass
  have hTw : lassoSupport w ⊆ T := by
    intro j hj
    by_contra hnot
    have hz : w j = 0 := by change v j - r j = 0; simp [r, hnot]
    exact (hmem w j).1 hj hz
  have hWcard : ((lassoSupport w).card : ℝ) ≤ ρ * (p : ℝ) := by
    calc
      _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hTw
      _ ≤ (A.card : ℝ) + (H.card : ℝ) := by exact_mod_cast Finset.card_union_le A H
      _ ≤ (A.card : ℝ) + c * (p : ℝ) := add_le_add_right hH _
      _ ≤ _ := hA
  have hRpoint (j : Fin p) : r j ^ 2 ≤ if j ∈ U then q * |v j| else 0 := by
    by_cases hj : j ∈ T
    · have hr : r j = 0 := if_pos hj
      rw [hr, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      split_ifs
      · exact mul_nonneg hq.le (abs_nonneg _)
      · exact le_rfl
    · have hu : j ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hh => hj (Finset.mem_union.mpr (Or.inl hh))⟩
      have hv : |v j| ≤ q := le_of_not_gt (fun hh => hj (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hu, hh⟩))))
      have hr : r j = v j := if_neg hj
      rw [hr, if_pos hu, ← sq_abs]
      simpa [pow_two] using mul_le_mul_of_nonneg_right hv (abs_nonneg (v j))
  have hR : N p r ≤ t * Real.sqrt (p : ℝ) := by
    apply (sq_le_sq₀ (hNnonneg _ _) (mul_nonneg ht.le hSqrtP)).mp
    rw [hNsq, mul_pow, hSqrtPsq]
    calc
      _ ≤ ∑ j, if j ∈ U then q * |v j| else 0 := Finset.sum_le_sum (fun j _ => hRpoint j)
      _ = q * M := by
        unfold M
        rw [Finset.mul_sum]
        have hUf : Finset.univ.filter (fun j => j ∈ U) = U := by ext j; simp
        rw [← Finset.sum_filter, hUf]
      _ ≤ q * (t * Real.sqrt c * (p : ℝ)) := mul_le_mul_of_nonneg_left hMass hq.le
      _ = (q * Real.sqrt c) * t * (p : ℝ) := by ring
      _ = _ := by rw [hqSc]; ring
  have hXop (z : LassoVec p) : N n (X.mulVec z) ≤ K * N p z :=
    (hOp n p X z).trans (mul_le_mul_of_nonneg_right hX (hNnonneg _ _))
  have hW : b₀ * N p w ≤ (t * Real.sqrt (p : ℝ)) + K * (t * Real.sqrt (p : ℝ)) := by
    calc
      _ ≤ N n (X.mulVec w) := hSparse w hWcard
      _ ≤ N n (X.mulVec v) + N n (X.mulVec r) := by
        rw [show w = v - r from rfl, Matrix.mulVec_sub]
        exact hNsub _ _ _
      _ ≤ _ := add_le_add hPred ((hXop r).trans (mul_le_mul_of_nonneg_left hR hK.le))
  have hNv : N p v ≤ (ν * Real.sqrt η) * Real.sqrt (p : ℝ) := by
    have hv : v = w + r := by dsimp [w]; abel
    have hvwr : N p v ≤ N p w + N p r := by rw [hv]; exact hNadd _ _ _
    apply le_of_mul_le_mul_left ?_ hb₀
    calc
      _ ≤ b₀ * (N p w + N p r) := mul_le_mul_of_nonneg_left hvwr hb₀.le
      _ = b₀ * N p w + b₀ * N p r := by ring
      _ ≤ (t * Real.sqrt (p : ℝ) + K * (t * Real.sqrt (p : ℝ))) + b₀ * (t * Real.sqrt (p : ℝ)) :=
        add_le_add hW (mul_le_mul_of_nonneg_left hR hb₀.le)
      _ = (t * (1 + K + b₀)) * Real.sqrt (p : ℝ) := by ring
      _ ≤ (ν * Real.sqrt η * b₀) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right htb hSqrtP
      _ = _ := by ring
  have hCount (E : Finset (Fin p)) (z : LassoVec p) (d : ℝ) (hd : 0 < d)
      (hcoord : ∀ j ∈ E, d ≤ |z j|)
      (hn : N p z ≤ (d * Real.sqrt η) * Real.sqrt (p : ℝ)) :
      (E.card : ℝ) ≤ η * (p : ℝ) := by
    apply le_of_mul_le_mul_right ?_ (pow_pos hd 2)
    calc
      (E.card : ℝ) * d ^ 2 = ∑ _j ∈ E, d ^ 2 := by simp
      _ ≤ ∑ j ∈ E, z j ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← sq_abs (z j)]
        exact (sq_le_sq₀ hd.le (abs_nonneg _)).mpr (hcoord j hj)
      _ ≤ ∑ j, z j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j _ => Finset.mem_univ j) (fun _ _ _ => sq_nonneg _)
      _ = N p z ^ 2 := (hNsq _ _).symm
      _ ≤ ((d * Real.sqrt η) * Real.sqrt (p : ℝ)) ^ 2 :=
        (sq_le_sq₀ (hNnonneg _ _) (by positivity)).mpr hn
      _ = (η * (p : ℝ)) * d ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hη.le, hSqrtPsq]
        ring
  let z : LassoVec p := X.transpose.mulVec (X.mulVec v)
  have hXT : ‖X.transpose‖ = ‖X‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hzN : N p z ≤ ((a * l) * Real.sqrt η) * Real.sqrt (p : ℝ) := by
    calc
      _ ≤ ‖X.transpose‖ * N n (X.mulVec v) := hOp p n X.transpose _
      _ ≤ K * N n (X.mulVec v) := by
        rw [hXT]
        exact mul_le_mul_of_nonneg_right hX (hNnonneg _ _)
      _ ≤ K * (t * Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hPred hK.le
      _ = (K * t) * Real.sqrt (p : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htK hSqrtP
  have hzCoord (j : Fin p) (hj : j ∈ S' \ A) : a * l ≤ |z j| := by
    obtain ⟨hjS, hjA⟩ := Finset.mem_sdiff.mp hj
    have hglt : |g j| ≤ 1 - a := (lt_of_not_ge (fun hh => hjA ((hmemA j).2 hh))).le
    have hgunit : |g' j| = 1 := hunit b' g' hs' j hjS
    have hzj : z j = ell * g j - lam * g' j := congrFun hraw j
    calc
      a * l ≤ a * ell := mul_le_mul_of_nonneg_left hell ha.le
      _ ≤ lam - ell * (1 - a) := by linarith only [hlam]
      _ ≤ |lam * g' j| - |ell * g j| := by
        rw [abs_mul, abs_mul, abs_of_pos hLam, abs_of_pos hEll, hgunit, mul_one]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hglt hEll.le) _
      _ ≤ |lam * g' j - ell * g j| := abs_sub_abs_le_abs_sub _ _
      _ = |z j| := by rw [hzj, abs_sub_comm]
  have hAdded := hCount (S' \ A) z (a * l) (mul_pos ha hl) hzCoord hzN
  have hvCoord (j : Fin p) (hj : j ∈ (S \ S') \ B) : ν ≤ |v j| := by
    obtain ⟨hjDiff, hjB⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjS, hjS'⟩ := Finset.mem_sdiff.mp hjDiff
    have hbpos : 0 < |b j| := abs_pos.mpr ((hmem b j).1 hjS)
    have hb'zero : b' j = 0 := by
      by_contra hn
      exact hjS' ((hmem b' j).2 hn)
    have hjν : ν ≤ |b j| := le_of_not_gt (fun hh => hjB ((hmemB j).2 ⟨hbpos, hh⟩))
    change ν ≤ |b' j - b j|
    simpa [hb'zero] using hjν
  have hLost := hCount ((S \ S') \ B) v ν hν hvCoord hNv
  have hSplit (E F G : Finset (Fin p)) (hsub : E ∩ F ⊆ G)
      (hcard : ((E \ F).card : ℝ) ≤ η * (p : ℝ)) :
      (E.card : ℝ) / (p : ℝ) ≤ (G.card : ℝ) / (p : ℝ) + η := by
    have hpart : ((E ∩ F).card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have htotal : ((E \ F).card : ℝ) + ((E ∩ F).card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter E F
    apply (div_le_iff₀ hp).2
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hpart, htotal, hcard]
  constructor
  · apply hSplit (S' \ S) A (A \ S)
    · intro j hj
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hj ⊢
      exact ⟨hj.2, hj.1.2⟩
    · apply le_trans _ hAdded
      have hsub : (S' \ S) \ A ⊆ S' \ A := by
        intro j hj
        simp only [Finset.mem_sdiff] at hj ⊢
        exact ⟨hj.1.1, hj.2⟩
      exact_mod_cast Finset.card_le_card hsub
  · exact hSplit (S \ S') B B Finset.inter_subset_right hLost
  /- @proof-region region.target-node.session.33743a3100707fc0 end -/

end

end Statlib.Imported

