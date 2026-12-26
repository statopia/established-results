import Lean
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.Vocabulary
import ProverJobs.job_paper_32324b2e00644b5f89465cc668130070.Base

namespace PaperProofTasks.job_paper_32324b2e00644b5f89465cc668130070

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32324b2e00644b5f89465cc668130070.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem trimmed_mean_mutual_exclusion_bbf8e170 : ∀ (p : ℕ) (chi : Set (Fin p → ℝ))
    (μ : Measure (Covariate p chi))
    (f g : Func p chi)
    (L sigma a eps delta : ℝ)
    (n : ℕ) (hn_pos : 1 ≤ n) (hn_even : Even n)
    (data : ObsSample p chi n)
    (hz_pos : 0 < pairZeta L sigma a eps n delta)
    (hz_lt : pairZeta L sigma a eps n delta < (1 : ℝ) / 4)
    (hdist : 0 < l2Dist μ f g),
    ¬ (0 < trimmedMean μ L sigma a eps n delta data f g ∧
        0 < trimmedMean μ L sigma a eps n delta data g f) := by
  /- @proof-region region.target-node.session.68e03b100ff5bdfc begin -/
  intro p chi μ f g L sigma a eps delta n hn_pos hn_even data hz_pos hz_lt hdist hcon
  rcases hcon with ⟨hfpos, hgpos⟩
  have hl2_symm : l2Dist μ g f = l2Dist μ f g := by
    unfold l2Dist
    have hfun : (fun x : Covariate p chi => ENNReal.ofReal ((g x - f x) ^ 2)) =
        (fun x : Covariate p chi => ENNReal.ofReal ((f x - g x) ^ 2)) := by
      funext x
      rw [show (g x - f x) ^ 2 = (f x - g x) ^ 2 by ring]
    rw [hfun]
  have hloss_neg : ∀ obs : Covariate p chi × ℝ,
      normalizedLossDiff μ g f obs = - normalizedLossDiff μ f g obs := by
    intro obs
    unfold normalizedLossDiff
    rw [hl2_symm]
    have hden : l2Dist μ f g ≠ 0 := ne_of_gt hdist
    field_simp [hden]
    ring
  let vals : List ℝ := List.ofFn (fun i : Fin n => normalizedLossDiff μ f g (data i))
  let vals' : List ℝ := List.ofFn (fun i : Fin n => normalizedLossDiff μ g f (data i))
  have hvals' : vals' = vals.map (fun x => -x) := by
    dsimp only [vals, vals']
    rw [List.map_ofFn]
    congr 1
    funext i
    exact hloss_neg (data i)
  let leR : ℝ → ℝ → Bool := fun x y => decide (x ≤ y)
  have hleR_trans : ∀ a b c : ℝ,
      leR a b = true → leR b c = true → leR a c = true := by
    intro a b c hab hbc
    dsimp only [leR] at hab hbc ⊢
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have hleR_total : ∀ a b : ℝ, (leR a b || leR b a) = true := by
    intro a b
    dsimp only [leR]
    rcases le_total a b with hab | hba
    · simp [hab]
    · simp [hba]
  have hmerge_neg : ∀ l : List ℝ,
      ((l.mergeSort leR).reverse.map (fun x : ℝ => -x)) =
        (l.map (fun x : ℝ => -x)).mergeSort leR := by
    intro l
    let s : List ℝ := l.mergeSort leR
    have hs_bool : List.Pairwise (fun a b : ℝ => leR a b = true) s :=
      List.sorted_mergeSort (le := leR) hleR_trans hleR_total l
    have hs : List.Pairwise (fun a b : ℝ => a ≤ b) s := by
      simpa only [leR, decide_eq_true_eq] using hs_bool
    have hs_rev : List.Pairwise (fun a b : ℝ => b ≤ a) s.reverse := by
      rw [List.pairwise_reverse]
      exact hs
    have ht_sorted : List.Pairwise (fun a b : ℝ => a ≤ b)
        (s.reverse.map (fun x : ℝ => -x)) := by
      rw [List.pairwise_map]
      simpa only [neg_le_neg_iff] using hs_rev
    have htarget_bool : List.Pairwise (fun a b : ℝ => leR a b = true)
        ((l.map (fun x : ℝ => -x)).mergeSort leR) :=
      List.sorted_mergeSort (le := leR) hleR_trans hleR_total (l.map (fun x : ℝ => -x))
    have htarget_sorted : List.Pairwise (fun a b : ℝ => a ≤ b)
        ((l.map (fun x : ℝ => -x)).mergeSort leR) := by
      simpa only [leR, decide_eq_true_eq] using htarget_bool
    have h1 : (s.reverse.map (fun x : ℝ => -x)).Perm
        (l.reverse.map (fun x : ℝ => -x)) :=
      ((List.reverse_perm s).trans
        ((List.mergeSort_perm l leR).trans (List.reverse_perm l).symm)).map
          (fun x : ℝ => -x)
    have h2 : (l.reverse.map (fun x : ℝ => -x)).Perm
        (l.map (fun x : ℝ => -x)) :=
      (List.reverse_perm l).map (fun x : ℝ => -x)
    have ht_perm : (s.reverse.map (fun x : ℝ => -x)).Perm
        ((l.map (fun x : ℝ => -x)).mergeSort leR) :=
      h1.trans (h2.trans (List.mergeSort_perm (l.map (fun x : ℝ => -x)) leR).symm)
    exact List.Perm.eq_of_sorted (le := fun a b : ℝ => a ≤ b)
      (fun a b _ _ hab hba => le_antisymm hab hba) ht_sorted htarget_sorted ht_perm
  let m : ℕ := n / 2
  have hn_two_m : n = 2 * m := by
    rcases hn_even with ⟨q, hq⟩
    dsimp only [m]
    omega
  have hm_pos : 1 ≤ m := by omega
  let first : List ℝ := vals.take m
  let second : List ℝ := (vals.drop m).take m
  let zeta : ℝ := pairZeta L sigma a eps n delta
  let sorted : List ℝ := first.mergeSort leR
  let k : ℕ := Nat.ceil (zeta * (n : ℝ) / 2)
  let r : ℕ := Nat.floor ((1 - zeta) * (n : ℝ) / 2)
  let alpha : ℝ := nthOrderStat sorted k
  let beta : ℝ := nthOrderStat sorted r
  let first' : List ℝ := vals'.take m
  let second' : List ℝ := (vals'.drop m).take m
  let sorted' : List ℝ := first'.mergeSort leR
  let alpha' : ℝ := nthOrderStat sorted' k
  let beta' : ℝ := nthOrderStat sorted' r
  have htm_fg : trimmedMean μ L sigma a eps n delta data f g =
      (2 / (n : ℝ)) * ((second.map (fun x => truncateAB alpha beta x)).sum) := by
    rfl
  have htm_gf : trimmedMean μ L sigma a eps n delta data g f =
      (2 / (n : ℝ)) * ((second'.map (fun x => truncateAB alpha' beta' x)).sum) := by
    rfl
  have hfirst' : first' = first.map (fun x : ℝ => -x) := by
    dsimp only [first', first]
    rw [hvals']
    exact (List.map_take).symm
  have hsecond' : second' = second.map (fun x : ℝ => -x) := by
    dsimp only [second', second]
    rw [hvals']
    rw [← List.map_drop, ← List.map_take]
  have hsort_swap : sorted' = sorted.reverse.map (fun x : ℝ => -x) := by
    dsimp only [sorted', sorted]
    rw [hfirst']
    exact (hmerge_neg first).symm
  have hmain : trimmedMean μ L sigma a eps n delta data g f ≤
      - trimmedMean μ L sigma a eps n delta data f g := by
    by_cases hm1 : m = 1
    · have hn_eq_two : n = 2 := by omega
      have hzeta_pos : 0 < zeta := by simpa only [zeta] using hz_pos
      have hzeta_lt : zeta < (1 : ℝ) / 4 := by simpa only [zeta] using hz_lt
      have hzarg : zeta * (n : ℝ) / 2 = zeta := by
        rw [hn_eq_two]
        norm_num
      have h1zarg : (1 - zeta) * (n : ℝ) / 2 = 1 - zeta := by
        rw [hn_eq_two]
        norm_num
      have hk : k = 1 := by
        have hk_le : k ≤ 1 := by
          dsimp only [k]
          rw [hzarg]
          exact Nat.ceil_le.mpr (by
            norm_num
            linarith)
        have hk_pos : 0 < k := by
          dsimp only [k]
          rw [hzarg]
          by_contra hnot
          have hle0 : Nat.ceil zeta ≤ 0 := by omega
          have hzle : zeta ≤ (0 : ℝ) := by
            simpa using (Nat.ceil_le.mp hle0)
          linarith
        omega
      have hr : r = 0 := by
        have hr_le : (r : ℝ) ≤ 1 - zeta := by
          dsimp only [r]
          rw [h1zarg]
          exact Nat.floor_le (by linarith)
        by_contra hr0
        have hr1 : 1 ≤ r := by omega
        have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have halpha_beta_eq : alpha = beta := by
        dsimp only [alpha, beta, nthOrderStat]
        rw [hk, hr]
      have halpha'_beta'_eq : alpha' = beta' := by
        dsimp only [alpha', beta', nthOrderStat]
        rw [hk, hr]
      have hvals_len : vals.length = n := by simp [vals]
      have hfirst_len : first.length = 1 := by
        dsimp only [first]
        rw [List.length_take, hvals_len, hm1, hn_eq_two]
        norm_num
      have hsecond_len : second.length = 1 := by
        dsimp only [second]
        rw [List.length_take, List.length_drop, hvals_len, hm1, hn_eq_two]
        norm_num
      have hsorted_len1 : sorted.length = 1 := by
        dsimp only [sorted]
        rw [List.length_mergeSort, hfirst_len]
      have hsum_const : ∀ (l : List ℝ) (c : ℝ),
          (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
        intro l c
        induction l with
        | nil => simp
        | cons a t ih => simp [ih]; ring
      have htrunc_same : ∀ c x : ℝ, truncateAB c c x = c := by
        intro c x
        unfold truncateAB
        by_cases hx : x ≤ c <;> simp [hx]
      have hfg_val : trimmedMean μ L sigma a eps n delta data f g = alpha := by
        rw [htm_fg, halpha_beta_eq]
        simp only [htrunc_same]
        rw [hsum_const second beta, hsecond_len, hn_eq_two]
        norm_num
      have halpha_get : alpha = sorted.getD 0 0 := by
        dsimp only [alpha, nthOrderStat]
        rw [hk]
      have halpha'_get : alpha' = sorted'.getD 0 0 := by
        dsimp only [alpha', nthOrderStat]
        rw [hk]
      have hsorted'_get : sorted'.getD 0 0 = -sorted.getD 0 0 := by
        rw [hsort_swap]
        have hlen_t : 0 < (sorted.reverse.map (fun x : ℝ => -x)).length := by
          simp [hsorted_len1]
        have hlen_s : 0 < sorted.length := by omega
        rw [List.getD_eq_getElem _ 0 hlen_t, List.getD_eq_getElem sorted 0 hlen_s]
        rw [List.getElem_map, List.getElem_reverse]
        simp [hsorted_len1]
      have halpha'_neg : alpha' = -alpha := by
        rw [halpha'_get, hsorted'_get, halpha_get]
      have hsecond'_len : second'.length = 1 := by
        rw [hsecond']
        simp [hsecond_len]
      have hgf_val : trimmedMean μ L sigma a eps n delta data g f = -alpha := by
        rw [htm_gf, ← halpha'_beta'_eq, halpha'_neg]
        simp only [htrunc_same]
        rw [hsum_const second' (-alpha), hsecond'_len, hn_eq_two]
        norm_num
      rw [hfg_val, hgf_val]
    · have hm2 : 2 ≤ m := by omega
      have hn_real : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn_two_m
      have hzeta_pos : 0 < zeta := by simpa only [zeta] using hz_pos
      have hzeta_lt : zeta < (1 : ℝ) / 4 := by simpa only [zeta] using hz_lt
      have hm_real_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_real_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hzarg_m : zeta * (n : ℝ) / 2 = zeta * (m : ℝ) := by
        rw [hn_real]
        ring
      have h1zarg_m : (1 - zeta) * (n : ℝ) / 2 = (1 - zeta) * (m : ℝ) := by
        rw [hn_real]
        ring
      have hx_pos : 0 < zeta * (m : ℝ) := mul_pos hzeta_pos hm_real_pos
      have hk_lt : (k : ℝ) < zeta * (m : ℝ) + 1 := by
        dsimp only [k]
        rw [hzarg_m]
        exact Nat.ceil_lt_add_one hx_pos.le
      have hr_le : (r : ℝ) ≤ (1 - zeta) * (m : ℝ) := by
        dsimp only [r]
        rw [h1zarg_m]
        exact Nat.floor_le (mul_nonneg (by linarith [hzeta_lt]) (Nat.cast_nonneg m))
      have hr_gt : (1 - zeta) * (m : ℝ) - 1 < (r : ℝ) := by
        dsimp only [r]
        rw [h1zarg_m]
        have h := Nat.lt_floor_add_one ((1 - zeta) * (m : ℝ))
        linarith
      have hk_pos : 0 < k := by
        dsimp only [k]
        rw [hzarg_m]
        by_contra hnot
        have hle0 : Nat.ceil (zeta * (m : ℝ)) ≤ 0 := by omega
        have hxle : zeta * (m : ℝ) ≤ (0 : ℝ) := by
          simpa using (Nat.ceil_le.mp hle0)
        linarith
      have hy_gt_one : 1 < (1 - zeta) * (m : ℝ) := by
        have hzm_lt : zeta * (m : ℝ) < (1 / 4 : ℝ) * (m : ℝ) :=
          mul_lt_mul_of_pos_right hzeta_lt hm_real_pos
        nlinarith
      have hr_gt0 : 0 < (r : ℝ) := by linarith
      have hr_pos : 0 < r := by
        by_contra hnot
        have hr0 : r = 0 := by omega
        rw [hr0] at hr_gt0
        norm_num at hr_gt0
      have hcoef : 2 * zeta - 1 < -(1 / 2 : ℝ) := by linarith
      have hprod : (2 * zeta - 1) * (m : ℝ) < (-(1 / 2 : ℝ)) * (m : ℝ) :=
        mul_lt_mul_of_pos_right hcoef hm_real_pos
      have hprod_neg : (2 * zeta - 1) * (m : ℝ) < -1 := by
        nlinarith
      have hk_lt_r1_real : (k : ℝ) < (r : ℝ) + 1 := by
        have hxy : zeta * (m : ℝ) - (1 - zeta) * (m : ℝ) =
            (2 * zeta - 1) * (m : ℝ) := by ring
        linarith [hk_lt, hr_gt, hprod_neg, hxy]
      have hk_lt_r1 : k < r + 1 := by exact_mod_cast hk_lt_r1_real
      have hk_le_r : k ≤ r := by omega
      have hkr_sum_real : ((k + r : ℕ) : ℝ) < (m : ℝ) + 1 := by
        rw [Nat.cast_add]
        have hxy_sum : zeta * (m : ℝ) + (1 - zeta) * (m : ℝ) = (m : ℝ) := by ring
        linarith [hk_lt, hr_le, hxy_sum]
      have hkr_sum_le : k + r ≤ m := by
        have : k + r < m + 1 := by exact_mod_cast hkr_sum_real
        omega
      have hk_lt_m : k < m := by omega
      have hr_lt_m : r < m := by omega
      have hvals_len : vals.length = n := by simp [vals]
      have hfirst_len : first.length = m := by
        dsimp only [first]
        rw [List.length_take, hvals_len, hn_two_m]
        exact Nat.min_eq_left (by omega : m ≤ 2 * m)
      have hsorted_len : sorted.length = m := by
        dsimp only [sorted]
        rw [List.length_mergeSort, hfirst_len]
      have hsorted : List.Pairwise (fun a b : ℝ => a ≤ b) sorted := by
        have h := List.sorted_mergeSort (le := leR) hleR_trans hleR_total first
        simpa only [sorted, leR, decide_eq_true_eq] using h
      have hpw := List.pairwise_iff_getElem.mp hsorted
      have hk0 : k - 1 < sorted.length := by omega
      have hr0 : r - 1 < sorted.length := by omega
      have hmk0 : m - k < sorted.length := by omega
      have hmr0 : m - r < sorted.length := by omega
      have halpha_eq : alpha = sorted[k - 1]'hk0 := by
        dsimp only [alpha, nthOrderStat]
        exact List.getD_eq_getElem sorted 0 hk0
      have hbeta_eq : beta = sorted[r - 1]'hr0 := by
        dsimp only [beta, nthOrderStat]
        exact List.getD_eq_getElem sorted 0 hr0
      have hsorted'_len : sorted'.length = m := by
        rw [hsort_swap]
        simp [hsorted_len]
      have hswap_get : ∀ (i : ℕ) (hi : i < sorted'.length),
          sorted'[i]'hi = -sorted[m - 1 - i]'(by omega) := by
        intro i hi
        simp only [hsort_swap, List.getElem_map, List.getElem_reverse, hsorted_len]
      have hki' : k - 1 < sorted'.length := by omega
      have hri' : r - 1 < sorted'.length := by omega
      have hget_congr : ∀ {a b : ℕ} (ha : a < sorted.length) (hb : b < sorted.length),
          a = b → sorted[a]'ha = sorted[b]'hb := by
        intro a b ha hb hab
        subst hab
        rfl
      have halpha'_eq : alpha' = -sorted[m - k]'(by omega) := by
        dsimp only [alpha', nthOrderStat]
        rw [List.getD_eq_getElem sorted' 0 hki']
        rw [hswap_get (k - 1) hki']
        congr 1
        exact hget_congr _ _ (by omega : m - 1 - (k - 1) = m - k)
      have hbeta'_eq : beta' = -sorted[m - r]'(by omega) := by
        dsimp only [beta', nthOrderStat]
        rw [List.getD_eq_getElem sorted' 0 hri']
        rw [hswap_get (r - 1) hri']
        congr 1
        exact hget_congr _ _ (by omega : m - 1 - (r - 1) = m - r)
      have halpha_le_beta : alpha ≤ beta := by
        rw [halpha_eq, hbeta_eq]
        rcases lt_or_eq_of_le hk_le_r with hlt | heq
        · have hi : k - 1 < r - 1 := by omega
          exact hpw (k - 1) (r - 1) hk0 hr0 hi
        · have hidx : k - 1 = r - 1 := by omega
          exact le_of_eq (hget_congr hk0 hr0 hidx)
      have hcmp1 : sorted[r - 1]'hr0 ≤ sorted[m - k]'hmk0 :=
        hpw (r - 1) (m - k) hr0 hmk0 (by omega)
      have hcmp2 : sorted[k - 1]'hk0 ≤ sorted[m - r]'hmr0 :=
        hpw (k - 1) (m - r) hk0 hmr0 (by omega)
      have horder : sorted[m - r]'hmr0 ≤ sorted[m - k]'hmk0 := by
        rcases lt_or_eq_of_le hk_le_r with hlt | heq
        · have hi : m - r < m - k := by omega
          exact hpw (m - r) (m - k) hmr0 hmk0 hi
        · have hidx : m - r = m - k := by omega
          exact le_of_eq (hget_congr hmr0 hmk0 hidx)
      have halpha'_le_beta' : alpha' ≤ beta' := by
        rw [halpha'_eq, hbeta'_eq]
        linarith
      have halpha'_le_neg_beta : alpha' ≤ -beta := by
        rw [halpha'_eq, hbeta_eq]
        linarith
      have hbeta'_le_neg_alpha : beta' ≤ -alpha := by
        rw [hbeta'_eq, halpha_eq]
        linarith
      have hneg_beta_le_neg_alpha : -beta ≤ -alpha := by linarith
      have htrunc_mono : ∀ {A B C D x : ℝ}, A ≤ B → C ≤ D → A ≤ C → B ≤ D →
          truncateAB A B x ≤ truncateAB C D x := by
        intro A B C D x hAB hCD hAC hBD
        unfold truncateAB
        split_ifs <;> linarith
      have htrunc_neg : ∀ {A B x : ℝ}, A ≤ B →
          truncateAB (-B) (-A) (-x) = -truncateAB A B x := by
        intro A B x hAB
        unfold truncateAB
        split_ifs <;> linarith
      have hpoint : ∀ v : ℝ,
          truncateAB alpha' beta' (-v) ≤ -truncateAB alpha beta v := by
        intro v
        calc
          truncateAB alpha' beta' (-v)
              ≤ truncateAB (-beta) (-alpha) (-v) :=
                htrunc_mono halpha'_le_beta' hneg_beta_le_neg_alpha
                  halpha'_le_neg_beta hbeta'_le_neg_alpha
          _ = -truncateAB alpha beta v := htrunc_neg halpha_le_beta
      have hsum_point : ∀ l : List ℝ,
          (l.map (fun v => truncateAB alpha' beta' (-v))).sum ≤
            (l.map (fun v => -truncateAB alpha beta v)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons v t ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hpoint v) ih
      have hsum_map_neg : ∀ l : List ℝ,
          (l.map (fun x : ℝ => -x)).sum = -l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
      have hswapped_sum_le :
          (second'.map (fun x => truncateAB alpha' beta' x)).sum ≤
            (second.map (fun v => -truncateAB alpha beta v)).sum := by
        rw [hsecond', List.map_map]
        simpa only [Function.comp_apply] using hsum_point second
      have hneg_sum :
          (second.map (fun v => -truncateAB alpha beta v)).sum =
            -(second.map (fun v => truncateAB alpha beta v)).sum := by
        have h := hsum_map_neg (second.map (fun v => truncateAB alpha beta v))
        simpa only [List.map_map, Function.comp_apply] using h
      have hsum_le_neg :
          (second'.map (fun x => truncateAB alpha' beta' x)).sum ≤
            -(second.map (fun x => truncateAB alpha beta x)).sum := by
        simpa only [hneg_sum] using hswapped_sum_le
      have hcoef_nonneg : 0 ≤ (2 : ℝ) / (n : ℝ) := by
        have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        exact div_nonneg (by norm_num) hn_pos_real.le
      rw [htm_gf, htm_fg]
      calc
        (2 / (n : ℝ)) * (second'.map (fun x => truncateAB alpha' beta' x)).sum
            ≤ (2 / (n : ℝ)) *
                (-(second.map (fun x => truncateAB alpha beta x)).sum) :=
              mul_le_mul_of_nonneg_left hsum_le_neg hcoef_nonneg
        _ = -((2 / (n : ℝ)) *
                (second.map (fun x => truncateAB alpha beta x)).sum) := by ring
  have hneg : -trimmedMean μ L sigma a eps n delta data f g < 0 := by linarith
  have hlt : trimmedMean μ L sigma a eps n delta data g f < 0 :=
    lt_of_le_of_lt hmain hneg
  linarith
  /- @proof-region region.target-node.session.68e03b100ff5bdfc end -/

end
end Statlib.Imported

