import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.ProvedNodes.Node_609664760_23ecfea0_436ecfb0
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem lasso_top_s_error_28c275d5 : ∀ (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (M : Matrix (Fin n) (Fin L) ℝ)
    (y eps : Fin n → ℝ)
    (alphaStar alphaHat : Fin L → ℝ)
    (lam r : ℝ) (hlam : 0 < lam) (hr : 1 < r)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ L)
    (h_model : y = M.mulVec alphaStar + eps)
    (h_sparse : supportCard alphaStar ≤ s)
    (h_noise : r * ‖(M.transpose).mulVec eps‖ ≤ lam)
    (h_min : ∀ alpha : Fin L → ℝ,
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alphaHat) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alpha) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alpha)
    (S : Finset (Fin L))
    (hS_card : S.card = s)
    (hS_top : ∀ j : Fin L, j ∉ S → ∀ i : Fin L, i ∈ S →
      |(alphaHat - alphaStar) j| ≤ |(alphaHat - alphaStar) i|)
    (hRIP : (r + 1) * ripUpper M (2 * s) < (3 * r - 1) * ripLower M (2 * s)),
    Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq
        (fun j : Fin L => if j ∈ S then (alphaHat - alphaStar) j else 0)) ≤
      (2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1)) /
        (r * ((3 * r - 1) * ripLower M (2 * s) - (r + 1) * ripUpper M (2 * s)))
    ∧ (r = 3 →
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq
          (fun j : Fin L => if j ∈ S then (alphaHat - alphaStar) j else 0)) ≤
        ((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ) /
          (2 * ripLower M (2 * s) - ripUpper M (2 * s))) := by
  /- @proof-region region.target-node.session.6943fa7bd64348b7 begin -/
  intro n L hn hL M y eps alphaStar alphaHat lam r hlam hr s hs_pos hs_le h_model h_sparse h_noise h_min S hS_card hS_top hRIP
  classical
  let h : Fin L → ℝ := alphaHat - alphaStar
  let hplus : Fin L → ℝ := fun j : Fin L => if j ∈ S then h j else 0
  let hminus : Fin L → ℝ := fun j : Fin L => if j ∈ S then 0 else h j
  have hl2_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ), 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq]
    positivity
  have hl2_zero : Statlib.HighDim.Vocabulary.l2NormSq (0 : Fin L → ℝ) = 0 := by
    simp [Statlib.HighDim.Vocabulary.l2NormSq]
  have hl1_nonneg : ∀ v : Fin L → ℝ, 0 ≤ Statlib.HighDim.Vocabulary.l1Norm v := by
    intro v
    simp only [Statlib.HighDim.Vocabulary.l1Norm]
    positivity
  have hl2_pos_of_ne_zero : ∀ v : Fin L → ℝ, v ≠ 0 → 0 < Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro v hv
    have hnn := hl2_nonneg v
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      apply hv
      funext j
      have hsum := heq
      simp only [Statlib.HighDim.Vocabulary.l2NormSq] at hsum
      have hterm : v j ^ 2 = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin L)))
          (fun i _ => sq_nonneg (v i))).mp hsum.symm j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hterm
  have hsupportCard_le_of_subset : ∀ (v : Fin L → ℝ) (T : Finset (Fin L)),
      (∀ j : Fin L, j ∉ T → v j = 0) → supportCard v ≤ T.card := by
    intro v T hv
    unfold supportCard
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjt
    exact hj (hv j hjt)
  have hplus_supp : supportCard hplus ≤ s := by
    have hle := hsupportCard_le_of_subset hplus S (by
      intro j hj
      simp [hplus, hj])
    rwa [hS_card] at hle
  have hplus_supp_2s : supportCard hplus ≤ 2 * s := by omega
  let j0 : Fin L := ⟨0, hL⟩
  let e0 : Fin L → ℝ := fun j : Fin L => if j = j0 then 1 else 0
  have he0_ne_zero : e0 ≠ 0 := by
    intro hz
    have hcoord := congrFun hz j0
    simp [e0] at hcoord
  have he0_supp_one : supportCard e0 ≤ 1 := by
    have hle := hsupportCard_le_of_subset e0 {j0} (by
      intro j hj
      by_cases hjeq : j = j0
      · exact (hj (by simpa [hjeq])).elim
      · simp [e0, hjeq])
    simpa using hle
  have hripSet_nonempty : (ripSet M (2 * s)).Nonempty := by
    refine ⟨Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec e0) /
        Statlib.HighDim.Vocabulary.l2NormSq e0, e0, he0_ne_zero, ?_, rfl⟩
    omega
  have hbddBelow : BddBelow (ripSet M (2 * s)) := by
    refine ⟨0, ?_⟩
    rintro q ⟨a, ha_ne, ha_supp, rfl⟩
    exact div_nonneg (hl2_nonneg (M.mulVec a))
      (le_of_lt (hl2_pos_of_ne_zero a ha_ne))
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin L, (M i j) ^ 2
  have hM_bound : ∀ a : Fin L → ℝ,
      Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec a) ≤
        C * Statlib.HighDim.Vocabulary.l2NormSq a := by
    intro a
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Matrix.mulVec, dotProduct]
    calc
      (∑ i : Fin n, (∑ j : Fin L, M i j * a j) ^ 2)
          ≤ ∑ i : Fin n, (∑ j : Fin L, (M i j) ^ 2) *
              (∑ j : Fin L, a j ^ 2) := by
            exact Finset.sum_le_sum (fun i _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => a j))
      _ = C * (∑ j : Fin L, a j ^ 2) := by
            simp [C, Finset.sum_mul]
  have hbddAbove : BddAbove (ripSet M (2 * s)) := by
    refine ⟨C, ?_⟩
    rintro q ⟨a, ha_ne, ha_supp, rfl⟩
    have hden_pos := hl2_pos_of_ne_zero a ha_ne
    rw [div_le_iff₀ hden_pos]
    exact hM_bound a
  let dLow : ℝ := ripLower M (2 * s)
  let dUp : ℝ := ripUpper M (2 * s)
  have hrip_bound : ∀ x : Fin L → ℝ, supportCard x ≤ 2 * s →
      dLow * Statlib.HighDim.Vocabulary.l2NormSq x ≤
          Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec x) ∧
        Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec x) ≤
          dUp * Statlib.HighDim.Vocabulary.l2NormSq x := by
    intro x hx
    by_cases hxzero : x = 0
    · subst x
      have hm0 : M.mulVec (0 : Fin L → ℝ) = 0 := by simp
      simp [hm0, Statlib.HighDim.Vocabulary.l2NormSq, dLow, dUp]
    · have hpos := hl2_pos_of_ne_zero x hxzero
      have hmem : Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec x) /
          Statlib.HighDim.Vocabulary.l2NormSq x ∈ ripSet M (2 * s) :=
        ⟨x, hxzero, hx, rfl⟩
      have hlow : dLow ≤ Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec x) /
          Statlib.HighDim.Vocabulary.l2NormSq x := by
        exact csInf_le hbddBelow hmem
      have hup : Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec x) /
          Statlib.HighDim.Vocabulary.l2NormSq x ≤ dUp := by
        exact le_csSup hbddAbove hmem
      constructor
      · have hh := mul_le_mul_of_nonneg_right hlow (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hh
        exact hh
      · have hh := mul_le_mul_of_nonneg_right hup (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hh
        exact hh
  have hden_inner_pos : 0 < (3 * r - 1) * dLow - (r + 1) * dUp := by
    have hh := hRIP
    simp only [dLow, dUp] at hh ⊢
    linarith
  have hden_pos : 0 < r * ((3 * r - 1) * dLow - (r + 1) * dUp) := by
    have hrpos : 0 < r := by linarith
    positivity
  have hsupportCard_add_le : ∀ v w : Fin L → ℝ,
      supportCard (v + w) ≤ supportCard v + supportCard w := by
    intro v w
    let Tv : Finset (Fin L) := Finset.univ.filter (fun j => v j ≠ 0)
    let Tw : Finset (Fin L) := Finset.univ.filter (fun j => w j ≠ 0)
    have hsub := hsupportCard_le_of_subset (v + w) (Tv ∪ Tw) (by
      intro j hj
      simp only [Finset.mem_union, Tv, Tw, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hj
      have hv : v j = 0 := not_not.mp hj.1
      have hw : w j = 0 := not_not.mp hj.2
      simp [hv, hw])
    calc
      supportCard (v + w) ≤ (Tv ∪ Tw).card := hsub
      _ ≤ Tv.card + Tw.card := Finset.card_union_le Tv Tw
      _ = supportCard v + supportCard w := rfl
  have hsupportCard_sub_le : ∀ v w : Fin L → ℝ,
      supportCard (v - w) ≤ supportCard v + supportCard w := by
    intro v w
    let Tv : Finset (Fin L) := Finset.univ.filter (fun j => v j ≠ 0)
    let Tw : Finset (Fin L) := Finset.univ.filter (fun j => w j ≠ 0)
    have hsub := hsupportCard_le_of_subset (v - w) (Tv ∪ Tw) (by
      intro j hj
      simp only [Finset.mem_union, Tv, Tw, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hj
      have hv : v j = 0 := not_not.mp hj.1
      have hw : w j = 0 := not_not.mp hj.2
      simp [hv, hw])
    calc
      supportCard (v - w) ≤ (Tv ∪ Tw).card := hsub
      _ ≤ Tv.card + Tw.card := Finset.card_union_le Tv Tw
      _ = supportCard v + supportCard w := rfl
  have hl2_smul : ∀ (c : ℝ) (v : Fin L → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq (c • v) =
        c ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro c v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hl2_add_formula : ∀ u v : Fin L → ℝ,
      Statlib.HighDim.Vocabulary.l2NormSq (u + v) =
        Statlib.HighDim.Vocabulary.l2NormSq u +
          Statlib.HighDim.Vocabulary.l2NormSq v +
            2 * ∑ j : Fin L, u j * v j := by
    intro u v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.add_apply]
    calc
      (∑ j : Fin L, (u j + v j) ^ 2)
          = ∑ j : Fin L, (u j ^ 2 + v j ^ 2 + 2 * (u j * v j)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = (∑ j : Fin L, u j ^ 2) + (∑ j : Fin L, v j ^ 2) +
            2 * ∑ j : Fin L, u j * v j := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hl2_sub_formula : ∀ u v : Fin L → ℝ,
      Statlib.HighDim.Vocabulary.l2NormSq (u - v) =
        Statlib.HighDim.Vocabulary.l2NormSq u +
          Statlib.HighDim.Vocabulary.l2NormSq v -
            2 * ∑ j : Fin L, u j * v j := by
    intro u v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.sub_apply]
    calc
      (∑ j : Fin L, (u j - v j) ^ 2)
          = ∑ j : Fin L, (u j ^ 2 + v j ^ 2 - 2 * (u j * v j)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = (∑ j : Fin L, u j ^ 2) + (∑ j : Fin L, v j ^ 2) -
            2 * ∑ j : Fin L, u j * v j := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hl2_polarization : ∀ a b : Fin n → ℝ,
      4 * ∑ i : Fin n, a i * b i =
        Statlib.HighDim.Vocabulary.l2NormSq (a + b) -
          Statlib.HighDim.Vocabulary.l2NormSq (a - b) := by
    intro a b
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.add_apply, Pi.sub_apply]
    have hsum : (∑ i : Fin n, (a i + b i) ^ 2) -
        (∑ i : Fin n, (a i - b i) ^ 2) =
        ∑ i : Fin n, ((a i + b i) ^ 2 - (a i - b i) ^ 2) := by
      rw [Finset.sum_sub_distrib]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    ring
  have hdLow_le_dUp : dLow ≤ dUp := by
    obtain ⟨q, hq⟩ := hripSet_nonempty
    exact le_trans (csInf_le hbddBelow hq) (le_csSup hbddAbove hq)
  let thetaBound : ℝ := (dUp - dLow) / 2
  have hthetaBound_nonneg : 0 ≤ thetaBound := by
    simp only [thetaBound]
    linarith
  have hpolar_raw : ∀ x y : Fin L → ℝ,
      supportCard x ≤ s → supportCard y ≤ s →
      (∀ j : Fin L, x j * y j = 0) →
      4 * |∑ i : Fin n, M.mulVec x i * M.mulVec y i| ≤
        (dUp - dLow) *
          (Statlib.HighDim.Vocabulary.l2NormSq x +
            Statlib.HighDim.Vocabulary.l2NormSq y) := by
    intro x y hx hy hdisj
    have horth : ∑ j : Fin L, x j * y j = 0 :=
      Finset.sum_eq_zero (fun j _ => hdisj j)
    have hqplus : Statlib.HighDim.Vocabulary.l2NormSq (x + y) =
        Statlib.HighDim.Vocabulary.l2NormSq x +
          Statlib.HighDim.Vocabulary.l2NormSq y := by
      rw [hl2_add_formula, horth]
      ring
    have hqminus : Statlib.HighDim.Vocabulary.l2NormSq (x - y) =
        Statlib.HighDim.Vocabulary.l2NormSq x +
          Statlib.HighDim.Vocabulary.l2NormSq y := by
      rw [hl2_sub_formula, horth]
      ring
    have hxysupp : supportCard (x + y) ≤ 2 * s := by
      have := hsupportCard_add_le x y
      omega
    have hxymsupp : supportCard (x - y) ≤ 2 * s := by
      have := hsupportCard_sub_le x y
      omega
    have hp_low := (hrip_bound (x + y) hxysupp).1
    have hp_up := (hrip_bound (x + y) hxysupp).2
    have hm_low := (hrip_bound (x - y) hxymsupp).1
    have hm_up := (hrip_bound (x - y) hxymsupp).2
    rw [hqplus] at hp_low hp_up
    rw [hqminus] at hm_low hm_up
    have hpol := hl2_polarization (M.mulVec x) (M.mulVec y)
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub] at hpol
    have hupper :
        4 * ∑ i : Fin n, M.mulVec x i * M.mulVec y i ≤
          (dUp - dLow) *
            (Statlib.HighDim.Vocabulary.l2NormSq x +
              Statlib.HighDim.Vocabulary.l2NormSq y) := by
      linarith
    have hlower :
        -((dUp - dLow) *
            (Statlib.HighDim.Vocabulary.l2NormSq x +
              Statlib.HighDim.Vocabulary.l2NormSq y)) ≤
          4 * ∑ i : Fin n, M.mulVec x i * M.mulVec y i := by
      linarith
    have habs := abs_le.mpr ⟨hlower, hupper⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
    exact habs
  have hpolar_bound : ∀ x y : Fin L → ℝ,
      supportCard x ≤ s → supportCard y ≤ s →
      (∀ j : Fin L, x j * y j = 0) →
      |∑ i : Fin n, M.mulVec x i * M.mulVec y i| ≤
        thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq x) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq y) := by
    intro x y hx hy hdisj
    let qx := Statlib.HighDim.Vocabulary.l2NormSq x
    let qy := Statlib.HighDim.Vocabulary.l2NormSq y
    by_cases hqx0 : qx = 0
    · have hxzero : x = 0 := by
        by_contra hxn
        have hpos := hl2_pos_of_ne_zero x hxn
        simp only [qx] at hqx0
        linarith
      simp [hxzero, Statlib.HighDim.Vocabulary.l2NormSq]
    · by_cases hqy0 : qy = 0
      · have hyzero : y = 0 := by
          by_contra hyn
          have hpos := hl2_pos_of_ne_zero y hyn
          simp only [qy] at hqy0
          linarith
        simp [hyzero, Statlib.HighDim.Vocabulary.l2NormSq]
      · have hqxpos : 0 < qx := lt_of_le_of_ne (hl2_nonneg x) (Ne.symm hqx0)
        have hqypos : 0 < qy := lt_of_le_of_ne (hl2_nonneg y) (Ne.symm hqy0)
        let nx := Real.sqrt qx
        let ny := Real.sqrt qy
        have hnxpos : 0 < nx := Real.sqrt_pos.mpr hqxpos
        have hnypos : 0 < ny := Real.sqrt_pos.mpr hqypos
        let cx := nx⁻¹
        let cy := ny⁻¹
        let x' : Fin L → ℝ := cx • x
        let y' : Fin L → ℝ := cy • y
        have hx'_supp : supportCard x' ≤ s := by
          have hle := hsupportCard_le_of_subset x' (Finset.univ.filter (fun j => x j ≠ 0)) (by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            simp [x', cx, hj])
          exact le_trans hle hx
        have hy'_supp : supportCard y' ≤ s := by
          have hle := hsupportCard_le_of_subset y' (Finset.univ.filter (fun j => y j ≠ 0)) (by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            simp [y', cy, hj])
          exact le_trans hle hy
        have hx'y'_disj : ∀ j : Fin L, x' j * y' j = 0 := by
          intro j
          simp only [x', y', Pi.smul_apply, smul_eq_mul]
          have := hdisj j
          calc
            (cx * x j) * (cy * y j) = (cx * cy) * (x j * y j) := by ring
            _ = 0 := by simp [this]
        have hx'_sq : Statlib.HighDim.Vocabulary.l2NormSq x' = 1 := by
          rw [show x' = cx • x from rfl, hl2_smul]
          simp only [qx, cx, nx]
          have hsq : (Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq x)) ^ 2 =
              Statlib.HighDim.Vocabulary.l2NormSq x :=
            Real.sq_sqrt (le_of_lt hqxpos)
          rw [inv_pow, hsq]
          simpa [qx] using inv_mul_cancel₀ hqx0
        have hy'_sq : Statlib.HighDim.Vocabulary.l2NormSq y' = 1 := by
          rw [show y' = cy • y from rfl, hl2_smul]
          simp only [qy, cy, ny]
          have hsq : (Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq y)) ^ 2 =
              Statlib.HighDim.Vocabulary.l2NormSq y :=
            Real.sq_sqrt (le_of_lt hqypos)
          rw [inv_pow, hsq]
          simpa [qy] using inv_mul_cancel₀ hqy0
        have hraw := hpolar_raw x' y' hx'_supp hy'_supp hx'y'_disj
        rw [hx'_sq, hy'_sq] at hraw
        have hnorm' : |∑ i : Fin n, M.mulVec x' i * M.mulVec y' i| ≤ thetaBound := by
          simp only [thetaBound]
          linarith
        have hSval' : ∑ i : Fin n, M.mulVec x' i * M.mulVec y' i =
            (cx * cy) * ∑ i : Fin n, M.mulVec x i * M.mulVec y i := by
          simp only [x', y', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        rw [hSval', abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hnxpos) (inv_pos.mpr hnypos))]
          at hnorm'
        have hcxcy_pos : 0 < cx * cy := mul_pos (inv_pos.mpr hnxpos) (inv_pos.mpr hnypos)
        have hscaled : |∑ i : Fin n, M.mulVec x i * M.mulVec y i| ≤
            ny * nx * thetaBound := by
          have hmul := mul_le_mul_of_nonneg_left hnorm' (le_of_lt (mul_pos hnxpos hnypos))
          have hleft : nx * ny * ((cx * cy) *
              |∑ i : Fin n, M.mulVec x i * M.mulVec y i|) =
              |∑ i : Fin n, M.mulVec x i * M.mulVec y i| := by
            simp only [cx, cy]
            field_simp [ne_of_gt hnxpos, ne_of_gt hnypos]
          rw [hleft] at hmul
          simpa [nx, ny, mul_assoc, mul_left_comm, mul_comm] using hmul
        simpa [qx, qy, nx, ny, mul_comm, mul_left_comm, mul_assoc] using hscaled
  let thetaSet : Set ℝ := {c : ℝ | 0 ≤ c ∧
    ∀ v w : Fin L → ℝ,
      supportCard v ≤ s → supportCard w ≤ s →
      (∀ j : Fin L, v j * w j = 0) →
      |∑ i : Fin n, M.mulVec v i * M.mulVec w i| ≤
        c * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w)}
  have hthetaBound_mem : thetaBound ∈ thetaSet := by
    refine ⟨hthetaBound_nonneg, ?_⟩
    intro v w hv hw hdisj
    exact hpolar_bound v w hv hw hdisj
  have hthetaSet_bddBelow : BddBelow thetaSet := by
    refine ⟨0, ?_⟩
    intro c hc
    exact hc.1
  have hthetaSet_nonempty : thetaSet.Nonempty := ⟨thetaBound, hthetaBound_mem⟩
  let thetaA : ℝ := sInf thetaSet
  have hthetaA_nonneg : 0 ≤ thetaA := by
    exact le_csInf hthetaSet_nonempty (fun c hc => hc.1)
  have hthetaA_le_bound : thetaA ≤ thetaBound := by
    exact csInf_le hthetaSet_bddBelow hthetaBound_mem
  have hthetaA_least : ∀ c : ℝ, 0 ≤ c →
      (∀ v w : Fin L → ℝ,
        supportCard v ≤ s → supportCard w ≤ s →
        (∀ j : Fin L, v j * w j = 0) →
        |∑ i : Fin n, M.mulVec v i * M.mulVec w i| ≤
          c * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
            Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w)) →
      thetaA ≤ c := by
    intro c hc hbound
    exact csInf_le hthetaSet_bddBelow ⟨hc, hbound⟩
  have hthetaA_ub : ∀ v w : Fin L → ℝ,
      supportCard v ≤ s → supportCard w ≤ s →
      (∀ j : Fin L, v j * w j = 0) →
      |∑ i : Fin n, M.mulVec v i * M.mulVec w i| ≤
        thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) := by
    intro v w hv hw hdisj
    let N : ℝ := Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
      Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w)
    have hNnon : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hNform : thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) = thetaA * N := by
      simp only [N]
      ring
    rw [hNform]
    by_cases hN0 : N = 0
    · have hB := hthetaBound_mem.2 v w hv hw hdisj
      have hBform : thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) = thetaBound * N := by
        simp only [N]
        ring
      rw [hBform, hN0, mul_zero] at hB
      have habs0 : |∑ i : Fin n, M.mulVec v i * M.mulVec w i| = 0 :=
        le_antisymm hB (abs_nonneg _)
      have hsum0 : ∑ i : Fin n, M.mulVec v i * M.mulVec w i = 0 :=
        abs_eq_zero.mp habs0
      simp [hsum0, hN0]
    · have hNpos : 0 < N := lt_of_le_of_ne hNnon (Ne.symm hN0)
      by_contra hnot
      have hltProd :
          thetaA * N < |∑ i : Fin n, M.mulVec v i * M.mulVec w i| :=
        lt_of_not_ge hnot
      have hlt : thetaA <
          |∑ i : Fin n, M.mulVec v i * M.mulVec w i| / N := by
        rw [lt_div_iff₀ hNpos]
        exact hltProd
      have hlt_sInf : sInf thetaSet <
          |∑ i : Fin n, M.mulVec v i * M.mulVec w i| / N := by
        simpa [thetaA] using hlt
      obtain ⟨c, hc_mem, hc_lt⟩ :=
        exists_lt_of_csInf_lt hthetaSet_nonempty hlt_sInf
      have hBc := hc_mem.2 v w hv hw hdisj
      have hcform : c * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) *
          Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) = c * N := by
        simp only [N]
        ring
      rw [hcform] at hBc
      have hcN_lt : c * N <
          |∑ i : Fin n, M.mulVec v i * M.mulVec w i| := by
        have hmul := mul_lt_mul_of_pos_right hc_lt hNpos
        rwa [div_mul_cancel₀ _ (ne_of_gt hNpos)] at hmul
      linarith
  have hcone : Statlib.HighDim.Vocabulary.l1Norm hminus ≤
      (r + 1) / (r - 1) * Statlib.HighDim.Vocabulary.l1Norm hplus := by
    have hb := lasso_cone_bound_23ecfea0 n L hn hL M y eps alphaStar alphaHat lam r hlam hr
      s hs_pos hs_le h_model h_sparse h_noise h_min S hS_card hS_top
    simpa [h, hplus, hminus] using hb
  have hl1_hplus_eq : Statlib.HighDim.Vocabulary.l1Norm hplus =
      ∑ j ∈ S, |h j| := by
    simp only [Statlib.HighDim.Vocabulary.l1Norm, hplus]
    calc
      (∑ j : Fin L, |if j ∈ S then h j else 0|)
          = ∑ j ∈ S, |if j ∈ S then h j else 0| := by
            exact (Finset.sum_subset (Finset.subset_univ S)
              (by intro x hx hxnot; simp [hxnot])).symm
      _ = ∑ j ∈ S, |h j| := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            simp [hx]
  have hl2_hplus_eq : Statlib.HighDim.Vocabulary.l2NormSq hplus =
      ∑ j ∈ S, (h j) ^ 2 := by
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, hplus]
    calc
      (∑ j : Fin L, (if j ∈ S then h j else 0) ^ 2)
          = ∑ j ∈ S, (if j ∈ S then h j else 0) ^ 2 := by
            exact (Finset.sum_subset (Finset.subset_univ S)
              (by intro x hx hxnot; simp [hxnot])).symm
      _ = ∑ j ∈ S, (h j) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            simp [hx]
  have hl1_hplus_sq_le : (Statlib.HighDim.Vocabulary.l1Norm hplus) ^ 2 ≤
      (s : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq hplus := by
    rw [hl1_hplus_eq, hl2_hplus_eq]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : Fin L => (1 : ℝ))
      (fun j : Fin L => |h j|)
    have hc' : (∑ j ∈ S, |h j|) ^ 2 ≤
        (S.card : ℝ) * ∑ j ∈ S, (h j) ^ 2 := by
      simpa using hc
    simpa [hS_card] using hc'
  have hl1_hplus_le : Statlib.HighDim.Vocabulary.l1Norm hplus ≤
      Real.sqrt (s : ℝ) * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) := by
    have hsqrt := Real.sqrt_le_sqrt hl1_hplus_sq_le
    have hnon := hl1_nonneg hplus
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnon, Real.sqrt_mul (by positivity)] at hsqrt
    exact hsqrt
  have hsreal : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hminus_coord_le : ∀ j : Fin L,
      |hminus j| ≤ Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hminus, if_pos hj, abs_zero]
      exact div_nonneg (hl1_nonneg hplus) (le_of_lt hsreal)
    · have hminus_j : |hminus j| = |h j| := by simp [hminus, hj]
      rw [hminus_j, le_div_iff₀ hsreal]
      have hsum : ∑ i ∈ S, |h j| ≤ ∑ i ∈ S, |h i| := by
        refine Finset.sum_le_sum ?_
        intro i hi
        simpa [h] using hS_top j hj i hi
      have hconst : ∑ i ∈ S, |h j| = (S.card : ℝ) * |h j| := by simp
      have hScardR : (S.card : ℝ) = (s : ℝ) := by exact_mod_cast hS_card
      have hineq : (s : ℝ) * |h j| ≤ ∑ i ∈ S, |h i| := by
        rw [← hScardR, ← hconst]
        exact hsum
      have hineq' : |h j| * (s : ℝ) ≤
          Statlib.HighDim.Vocabulary.l1Norm hplus := by
        calc
          |h j| * (s : ℝ) = (s : ℝ) * |h j| := by ring
          _ ≤ ∑ i ∈ S, |h i| := hineq
          _ = Statlib.HighDim.Vocabulary.l1Norm hplus := hl1_hplus_eq.symm
      exact hineq'
  let k : ℝ := (r + 1) / (r - 1)
  have hr_minus_pos : 0 < r - 1 := by linarith
  have hk_nonneg : 0 ≤ k := by
    simp only [k]
    positivity
  have hk_ge_one : 1 ≤ k := by
    simp only [k]
    rw [le_div_iff₀ hr_minus_pos]
    linarith
  let lam0 : ℝ := k * (Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ))
  have hlam0_nonneg : 0 ≤ lam0 :=
    mul_nonneg hk_nonneg (div_nonneg (hl1_nonneg hplus) (le_of_lt hsreal))
  have hminus_l1 : Statlib.HighDim.Vocabulary.l1Norm hminus ≤ lam0 * (s : ℝ) := by
    have hcone' : Statlib.HighDim.Vocabulary.l1Norm hminus ≤
        k * Statlib.HighDim.Vocabulary.l1Norm hplus := by
      simpa [k] using hcone
    have heq : lam0 * (s : ℝ) = k * Statlib.HighDim.Vocabulary.l1Norm hplus := by
      simp only [lam0]
      field_simp [ne_of_gt hsreal]
    rwa [heq]
  have hminus_linf : ∀ j : Fin L, |hminus j| ≤ lam0 := by
    intro j
    have hcoord := hminus_coord_le j
    have hnon : 0 ≤ Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ) :=
      div_nonneg (hl1_nonneg hplus) (le_of_lt hsreal)
    have hmul := mul_le_mul_of_nonneg_right hk_ge_one hnon
    have hge : Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ) ≤ lam0 := by
      simpa [lam0] using hmul
    exact le_trans hcoord hge
  have hplus_minus_disj : ∀ j : Fin L, hplus j * hminus j = 0 := by
    intro j
    by_cases hj : j ∈ S <;> simp [hplus, hminus, hj]
  have hext := ext_cai_t_t_and_zhang_a_2013_compressed_sensing_and_6515c10a
    n L s s hs_pos hs_pos hs_le hs_le M thetaA hthetaA_nonneg hthetaA_ub hthetaA_least
    lam0 hlam0_nonneg hplus hminus hplus_minus_disj hplus_supp hminus_l1 hminus_linf
  have hlam0_sqrt_le : lam0 * Real.sqrt (s : ℝ) ≤
      k * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) := by
    have hs_sqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsreal
    have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hsreal)
    have h1 : Statlib.HighDim.Vocabulary.l1Norm hplus / Real.sqrt (s : ℝ) ≤
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) := by
      rw [div_le_iff₀ hs_sqrt_pos]
      simpa [mul_comm] using hl1_hplus_le
    have heq : lam0 * Real.sqrt (s : ℝ) =
        k * (Statlib.HighDim.Vocabulary.l1Norm hplus / Real.sqrt (s : ℝ)) := by
      simp only [lam0]
      calc
        k * (Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ)) * Real.sqrt (s : ℝ)
            = k * ((Statlib.HighDim.Vocabulary.l1Norm hplus / (s : ℝ)) *
                Real.sqrt (s : ℝ)) := by ring
        _ = k * (Statlib.HighDim.Vocabulary.l1Norm hplus / Real.sqrt (s : ℝ)) := by
              congr 1
              rw [div_mul_eq_mul_div]
              have hden : (Statlib.HighDim.Vocabulary.l1Norm hplus * Real.sqrt (s : ℝ)) /
                  (s : ℝ) =
                  (Statlib.HighDim.Vocabulary.l1Norm hplus * Real.sqrt (s : ℝ)) /
                    (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) := by
                exact congrArg
                  (fun x : ℝ => (Statlib.HighDim.Vocabulary.l1Norm hplus *
                    Real.sqrt (s : ℝ)) / x) hsq.symm
              rw [hden]
              exact mul_div_mul_right _ _ (ne_of_gt hs_sqrt_pos)
    rw [heq]
    exact mul_le_mul_of_nonneg_left h1 hk_nonneg
  have hcross : |∑ i : Fin n, M.mulVec hplus i * M.mulVec hminus i| ≤
      thetaBound * k * Statlib.HighDim.Vocabulary.l2NormSq hplus := by
    have hsqrtQ_nonneg : 0 ≤ Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) :=
      Real.sqrt_nonneg _
    have hlam_sqrt_nonneg : 0 ≤ lam0 * Real.sqrt (s : ℝ) :=
      mul_nonneg hlam0_nonneg (Real.sqrt_nonneg _)
    have htheta_sqrt_nonneg :
        0 ≤ thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) :=
      mul_nonneg hthetaBound_nonneg hsqrtQ_nonneg
    have hstep1 :
        thetaA * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (lam0 * Real.sqrt (s : ℝ)) ≤
          thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (lam0 * Real.sqrt (s : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hthetaA_le_bound hsqrtQ_nonneg)
        hlam_sqrt_nonneg
    have hstep2 :
        thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (lam0 * Real.sqrt (s : ℝ)) ≤
          thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (k * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus)) :=
      mul_le_mul_of_nonneg_left hlam0_sqrt_le htheta_sqrt_nonneg
    have hsqQ : Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) =
        Statlib.HighDim.Vocabulary.l2NormSq hplus :=
      Real.mul_self_sqrt (hl2_nonneg hplus)
    have heq :
        thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (k * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus)) =
          thetaBound * k * Statlib.HighDim.Vocabulary.l2NormSq hplus := by
      calc
        thetaBound * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
            (k * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus))
            = thetaBound * k *
                (Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus) *
                  Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hplus)) := by ring
        _ = thetaBound * k * Statlib.HighDim.Vocabulary.l2NormSq hplus := by rw [hsqQ]
    exact le_trans hext.1 (le_trans hstep1 (le_trans hstep2 (le_of_eq heq)))
  have hl1_add_le : ∀ u v : Fin L → ℝ,
      Statlib.HighDim.Vocabulary.l1Norm (u + v) ≤
        Statlib.HighDim.Vocabulary.l1Norm u + Statlib.HighDim.Vocabulary.l1Norm v := by
    intro u v
    simp only [Statlib.HighDim.Vocabulary.l1Norm, Pi.add_apply]
    calc
      (∑ j : Fin L, |u j + v j|) ≤ ∑ j : Fin L, (|u j| + |v j|) := by
        exact Finset.sum_le_sum (fun j _ => abs_add_le (u j) (v j))
      _ = (∑ j : Fin L, |u j|) + ∑ j : Fin L, |v j| := by
        rw [Finset.sum_add_distrib]
  have hl1_onehot_smul : ∀ (j : Fin L) (τ : ℝ),
      Statlib.HighDim.Vocabulary.l1Norm
          (τ • (fun k : Fin L => if k = j then (1 : ℝ) else 0)) = |τ| := by
    intro j τ
    simp only [Statlib.HighDim.Vocabulary.l1Norm, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ k : Fin L, |τ * (if k = j then (1 : ℝ) else 0)|)
          = ∑ k : Fin L, if k = j then |τ| else 0 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            by_cases hkj : k = j <;> simp [hkj]
      _ = |τ| := by simp
  have hl2_sub_smul_n : ∀ (a b : Fin n → ℝ) (τ : ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq (a - τ • b) =
        Statlib.HighDim.Vocabulary.l2NormSq a -
            2 * τ * (∑ i : Fin n, a i * b i) +
          τ ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq b := by
    intro a b τ
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      (∑ i : Fin n, (a i - τ * b i) ^ 2)
          = ∑ i : Fin n, (a i ^ 2 - 2 * τ * (a i * b i) + τ ^ 2 * b i ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = (∑ i : Fin n, a i ^ 2) -
            2 * τ * (∑ i : Fin n, a i * b i) +
          τ ^ 2 * ∑ i : Fin n, b i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            · congr 1
              rw [Finset.mul_sum]
            · rw [Finset.mul_sum]
  let rvec : Fin n → ℝ := y - M.mulVec alphaHat
  let vtrans : Fin L → ℝ := (M.transpose).mulVec rvec
  have hkkt : ∀ j : Fin L, |vtrans j| ≤ lam := by
    intro j
    let ej : Fin L → ℝ := fun k : Fin L => if k = j then 1 else 0
    let col : Fin n → ℝ := M.mulVec ej
    let q : ℝ := Statlib.HighDim.Vocabulary.l2NormSq col
    have hqnon : 0 ≤ q := hl2_nonneg col
    have hdir : ∀ τ : ℝ,
        0 ≤ -τ * vtrans j + (τ ^ 2 / 2) * q + lam * |τ| := by
      intro τ
      let alpha' : Fin L → ℝ := alphaHat + τ • ej
      have hcomp := h_min alpha'
      have hmul' : M.mulVec alpha' = M.mulVec alphaHat + τ • col := by
        simp only [alpha', col, ej, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hsubvec : y - M.mulVec alpha' = rvec - τ • col := by
        simp only [rvec, hmul']
        abel
      have hl2diff : Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alpha') =
          Statlib.HighDim.Vocabulary.l2NormSq rvec -
            2 * τ * (∑ i : Fin n, rvec i * col i) + τ ^ 2 * q := by
        rw [hsubvec]
        exact hl2_sub_smul_n rvec col τ
      have hcol_coord : ∀ i : Fin n, col i = M i j := by
        intro i
        simp [col, ej, Matrix.mulVec, dotProduct]
      have hvcoord : ∑ i : Fin n, rvec i * col i = vtrans j := by
        calc
          ∑ i : Fin n, rvec i * col i = ∑ i : Fin n, rvec i * M i j := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hcol_coord i]
          _ = ∑ i : Fin n, M i j * rvec i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
          _ = vtrans j := by
            simp [vtrans, Matrix.mulVec, Matrix.transpose, dotProduct]
      have hl1diff : Statlib.HighDim.Vocabulary.l1Norm alpha' ≤
          Statlib.HighDim.Vocabulary.l1Norm alphaHat + |τ| := by
        have ht := hl1_add_le alphaHat (τ • ej)
        have hone := hl1_onehot_smul j τ
        simpa [alpha', ej, hone] using ht
      have hdiff_nonneg : 0 ≤
          ((1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alpha') +
              lam * Statlib.HighDim.Vocabulary.l1Norm alpha') -
            ((1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alphaHat) +
              lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat) := by
        linarith
      have hdiff_bound :
          ((1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alpha') +
              lam * Statlib.HighDim.Vocabulary.l1Norm alpha') -
            ((1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alphaHat) +
              lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat) ≤
          -τ * vtrans j + (τ ^ 2 / 2) * q + lam * |τ| := by
        rw [hl2diff, hvcoord]
        have hlaml1 : lam * Statlib.HighDim.Vocabulary.l1Norm alpha' ≤
            lam * (Statlib.HighDim.Vocabulary.l1Norm alphaHat + |τ|) :=
          mul_le_mul_of_nonneg_left hl1diff (le_of_lt hlam)
        linarith
      exact le_trans hdiff_nonneg hdiff_bound
    have hv_upper : vtrans j ≤ lam := by
      by_contra hnot
      have hgt : lam < vtrans j := lt_of_not_ge hnot
      let d : ℝ := vtrans j - lam
      have hdpos : 0 < d := by simp only [d]; linarith
      have hq1pos : 0 < q + 1 := by linarith
      let t : ℝ := d / (q + 1)
      have htpos : 0 < t := div_pos hdpos hq1pos
      have hdirp := hdir t
      rw [abs_of_pos htpos] at hdirp
      have hprod : 0 ≤ t * (-vtrans j + (t / 2) * q + lam) := by
        have heq : -t * vtrans j + (t ^ 2 / 2) * q + lam * t =
            t * (-vtrans j + (t / 2) * q + lam) := by ring
        rwa [heq] at hdirp
      have hdiv : 0 ≤ -vtrans j + (t / 2) * q + lam := by
        by_contra hneg
        have hlt := lt_of_not_ge hneg
        have hm := mul_neg_of_pos_of_neg htpos hlt
        linarith
      have hfrac_eq : (t / 2) * q = d * (q / (2 * (q + 1))) := by
        simp only [t]
        field_simp [ne_of_gt hq1pos]
      have hfrac_lt : q / (2 * (q + 1)) < 1 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * (q + 1))]
        linarith
      have hmul_lt : d * (q / (2 * (q + 1))) < d := by
        calc
          d * (q / (2 * (q + 1))) < d * 1 :=
            mul_lt_mul_of_pos_left hfrac_lt hdpos
          _ = d := mul_one d
      have hterm_lt : (t / 2) * q < d := by
        rwa [hfrac_eq]
      have hd_expr : -vtrans j + (t / 2) * q + lam = -d + (t / 2) * q := by
        simp only [d]
        ring
      linarith
    have hv_lower : -lam ≤ vtrans j := by
      by_contra hnot
      have hgt : lam < -vtrans j := by linarith
      let d : ℝ := -vtrans j - lam
      have hdpos : 0 < d := by simp only [d]; linarith
      have hq1pos : 0 < q + 1 := by linarith
      let t : ℝ := d / (q + 1)
      have htpos : 0 < t := div_pos hdpos hq1pos
      have hdirp := hdir (-t)
      have habs : |-t| = t := by simp [abs_of_pos htpos]
      rw [habs] at hdirp
      have hprod : 0 ≤ t * (vtrans j + (t / 2) * q + lam) := by
        have heq : -(-t) * vtrans j + ((-t) ^ 2 / 2) * q + lam * t =
            t * (vtrans j + (t / 2) * q + lam) := by ring
        rwa [heq] at hdirp
      have hdiv : 0 ≤ vtrans j + (t / 2) * q + lam := by
        by_contra hneg
        have hlt := lt_of_not_ge hneg
        have hm := mul_neg_of_pos_of_neg htpos hlt
        linarith
      have hfrac_eq : (t / 2) * q = d * (q / (2 * (q + 1))) := by
        simp only [t]
        field_simp [ne_of_gt hq1pos]
      have hfrac_lt : q / (2 * (q + 1)) < 1 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * (q + 1))]
        linarith
      have hmul_lt : d * (q / (2 * (q + 1))) < d := by
        calc
          d * (q / (2 * (q + 1))) < d * 1 :=
            mul_lt_mul_of_pos_left hfrac_lt hdpos
          _ = d := mul_one d
      have hterm_lt : (t / 2) * q < d := by
        rwa [hfrac_eq]
      have hd_expr : vtrans j + (t / 2) * q + lam = -d + (t / 2) * q := by
        simp only [d]
        ring
      linarith
    exact abs_le.mpr ⟨hv_lower, hv_upper⟩
  let qeps : Fin L → ℝ := (M.transpose).mulVec eps
  let w : Fin L → ℝ := (M.transpose).mulVec (M.mulVec h)
  have hrpos : 0 < r := by linarith
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hqeps_coord : ∀ j : Fin L, |qeps j| ≤ ‖qeps‖ := by
    intro j
    simpa using norm_le_pi_norm qeps j
  have hqeps_norm_le : ‖qeps‖ ≤ lam / r := by
    rw [le_div_iff₀ hrpos]
    linarith [h_noise]
  let B : ℝ := lam * (r + 1) / r
  have hBnonneg : 0 ≤ B := by
    simp only [B]
    positivity
  have hw_coord : ∀ j : Fin L, |w j| ≤ B := by
    intro j
    have hrvec_eq : rvec = eps - M.mulVec h := by
      simp only [rvec, h, h_model, Matrix.mulVec_sub]
      abel
    have hvtrans_eq : vtrans = qeps - w := by
      simp only [vtrans, qeps, w, hrvec_eq, Matrix.mulVec_sub]
    have hw_eq : w j = qeps j - vtrans j := by
      have := congrFun hvtrans_eq j
      simp only [Pi.sub_apply] at this
      linarith
    have hw_abs : |w j| ≤ |qeps j| + |vtrans j| := by
      rw [hw_eq]
      exact abs_sub _ _
    have hBsum : lam + ‖qeps‖ ≤ B := by
      simp only [B]
      calc
        lam + ‖qeps‖ ≤ lam + lam / r := add_le_add (le_refl lam) hqeps_norm_le
        _ = lam * (r + 1) / r := by
              field_simp [hrne]
    calc
      |w j| ≤ |qeps j| + |vtrans j| := hw_abs
      _ ≤ ‖qeps‖ + lam := add_le_add (hqeps_coord j) (hkkt j)
      _ = lam + ‖qeps‖ := by ring
      _ ≤ B := hBsum
  let Q : ℝ := Statlib.HighDim.Vocabulary.l2NormSq hplus
  have hQnonneg : 0 ≤ Q := hl2_nonneg hplus
  have hupper_scalar : ∑ j : Fin L, w j * hplus j ≤
      B * (Real.sqrt (s : ℝ) * Real.sqrt Q) := by
    have habs := Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
      hplus w B hBnonneg hw_coord
    have hsum_comm : ∑ j : Fin L, w j * hplus j =
        ∑ j : Fin L, hplus j * w j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
    calc
      ∑ j : Fin L, w j * hplus j ≤ |∑ j : Fin L, w j * hplus j| :=
        le_abs_self _
      _ = |∑ j : Fin L, hplus j * w j| := by rw [hsum_comm]
      _ ≤ Statlib.HighDim.Vocabulary.l1Norm hplus * B := habs
      _ = B * Statlib.HighDim.Vocabulary.l1Norm hplus := by ring
      _ ≤ B * (Real.sqrt (s : ℝ) * Real.sqrt Q) := by
        exact mul_le_mul_of_nonneg_left (by simpa [Q] using hl1_hplus_le) hBnonneg
  have htranspose_inner : ∀ a b : Fin L → ℝ,
      ∑ j : Fin L, ((M.transpose).mulVec (M.mulVec a)) j * b j =
        ∑ i : Fin n, (M.mulVec a) i * (M.mulVec b) i := by
    intro a b
    calc
      ∑ j : Fin L, ((M.transpose).mulVec (M.mulVec a)) j * b j
          = ∑ j : Fin L, (∑ i : Fin n, M i j * (M.mulVec a) i) * b j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Matrix.mulVec, dotProduct, Matrix.transpose]
      _ = ∑ j : Fin L, ∑ i : Fin n, (M i j * (M.mulVec a) i) * b j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin L, (M i j * (M.mulVec a) i) * b j := by
            exact Finset.sum_comm
      _ = ∑ i : Fin n, (M.mulVec a) i * ∑ j : Fin L, M i j * b j := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = ∑ i : Fin n, (M.mulVec a) i * (M.mulVec b) i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [Matrix.mulVec, dotProduct]
  have hsplit_h : h = hplus + hminus := by
    ext j
    by_cases hj : j ∈ S <;> simp [hplus, hminus, hj]
  have hMh_split : M.mulVec h = M.mulVec hplus + M.mulVec hminus := by
    rw [hsplit_h, Matrix.mulVec_add]
  have hinner_eq : ∑ j : Fin L, w j * hplus j =
      Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec hplus) +
        ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i := by
    have h1 := htranspose_inner h hplus
    change ∑ j : Fin L, ((M.transpose).mulVec (M.mulVec h)) j * hplus j =
      Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec hplus) +
        ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i
    rw [h1]
    calc
      ∑ i : Fin n, (M.mulVec h) i * (M.mulVec hplus) i
          = ∑ i : Fin n,
              ((M.mulVec hplus) i + (M.mulVec hminus) i) * (M.mulVec hplus) i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [congrFun hMh_split i, Pi.add_apply]
      _ = (∑ i : Fin n, (M.mulVec hplus) i * (M.mulVec hplus) i) +
            ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i := by
            simp only [add_mul, Finset.sum_add_distrib]
      _ = Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec hplus) +
            ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i := by
            congr 1
            simp only [Statlib.HighDim.Vocabulary.l2NormSq]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
  let Acoef : ℝ :=
    ((3 * r - 1) * dLow - (r + 1) * dUp) / (2 * (r - 1))
  have hA_pos : 0 < Acoef := by
    simp only [Acoef]
    exact div_pos hden_inner_pos (by positivity)
  have hA_eq : dLow - thetaBound * k = Acoef := by
    simp only [thetaBound, k, Acoef]
    field_simp [ne_of_gt hr_minus_pos]
    ring
  have hscalar_lower : Acoef * Q ≤ ∑ j : Fin L, w j * hplus j := by
    have hMhp_low := (hrip_bound hplus hplus_supp_2s).1
    have hcross_swapped :
        |∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i| ≤
          thetaBound * k * Q := by
      have hswap : ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i =
          ∑ i : Fin n, M.mulVec hplus i * M.mulVec hminus i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      rw [hswap]
      simpa [Q] using hcross
    have hcross_ge :
        -(thetaBound * k * Q) ≤
          ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i :=
      (abs_le.mp hcross_swapped).1
    calc
      Acoef * Q = (dLow - thetaBound * k) * Q := by rw [hA_eq]
      _ = dLow * Q - thetaBound * k * Q := by ring
      _ ≤ Statlib.HighDim.Vocabulary.l2NormSq (M.mulVec hplus) +
            ∑ i : Fin n, M.mulVec hminus i * M.mulVec hplus i := by
            linarith
      _ = ∑ j : Fin L, w j * hplus j := hinner_eq.symm
  have hcombined : Acoef * Q ≤
      B * (Real.sqrt (s : ℝ) * Real.sqrt Q) :=
    le_trans hscalar_lower hupper_scalar
  let rq : ℝ := Real.sqrt Q
  have hrq_nonneg : 0 ≤ rq := Real.sqrt_nonneg Q
  have hsqQ : rq * rq = Q := Real.mul_self_sqrt hQnonneg
  have hratio_eq : (B * Real.sqrt (s : ℝ)) / Acoef =
      (2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1)) /
        (r * ((3 * r - 1) * dLow - (r + 1) * dUp)) := by
    simp only [B, Acoef]
    have hrm1ne : r - 1 ≠ 0 := ne_of_gt hr_minus_pos
    have hinnerne : (3 * r - 1) * dLow - (r + 1) * dUp ≠ 0 :=
      ne_of_gt hden_inner_pos
    field_simp [hrne, hrm1ne, hinnerne]
  have hsqrt_bound : rq ≤
      (2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1)) /
        (r * ((3 * r - 1) * dLow - (r + 1) * dUp)) := by
    by_cases hrq0 : rq = 0
    · rw [hrq0]
      apply div_nonneg
      · have hrmpos : 0 < r - 1 := hr_minus_pos
        have hr1pos : 0 < r + 1 := by linarith
        positivity
      · exact le_of_lt hden_pos
    · have hrqpos : 0 < rq := lt_of_le_of_ne hrq_nonneg (Ne.symm hrq0)
      have hstep : (Acoef * rq) * rq ≤ (B * Real.sqrt (s : ℝ)) * rq := by
        calc
          (Acoef * rq) * rq = Acoef * (rq * rq) := by ring
          _ = Acoef * Q := by rw [hsqQ]
          _ ≤ B * (Real.sqrt (s : ℝ) * rq) := hcombined
          _ = (B * Real.sqrt (s : ℝ)) * rq := by ring
      have hArq : Acoef * rq ≤ B * Real.sqrt (s : ℝ) :=
        le_of_mul_le_mul_right hstep hrqpos
      have hrq_ratio : rq ≤ (B * Real.sqrt (s : ℝ)) / Acoef := by
        rw [le_div_iff₀ hA_pos]
        linarith
      calc
        rq ≤ (B * Real.sqrt (s : ℝ)) / Acoef := hrq_ratio
        _ = (2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1)) /
              (r * ((3 * r - 1) * dLow - (r + 1) * dUp)) := hratio_eq
  constructor
  · simpa [rq, Q, hplus, h, dLow, dUp] using hsqrt_bound
  · intro hr3
    have hsb := hsqrt_bound
    rw [hr3] at hsb
    have hEq :
        (2 * lam * Real.sqrt (s : ℝ) * (3 - 1) * (3 + 1)) /
            (3 * ((3 * 3 - 1) * dLow - (3 + 1) * dUp)) =
          ((4 : ℝ) / 3) * lam * Real.sqrt (s : ℝ) /
            (2 * dLow - dUp) := by
      have hden3 : 2 * dLow - dUp ≠ 0 := by
        have hh := hden_inner_pos
        rw [hr3] at hh
        norm_num at hh ⊢
        linarith
      have hnumrewrite :
          2 * lam * Real.sqrt (s : ℝ) * (3 - 1) * (3 + 1) =
            16 * (lam * Real.sqrt (s : ℝ)) := by ring
      have hdenrewrite :
          3 * ((3 * 3 - 1) * dLow - (3 + 1) * dUp) =
            12 * (2 * dLow - dUp) := by ring
      rw [hnumrewrite, hdenrewrite]
      field_simp [hden3]
      ring
    rw [hEq] at hsb
    simpa [rq, Q, hplus, h, dLow, dUp] using hsb
  /- @proof-region region.target-node.session.6943fa7bd64348b7 end -/

end Statlib.Imported

