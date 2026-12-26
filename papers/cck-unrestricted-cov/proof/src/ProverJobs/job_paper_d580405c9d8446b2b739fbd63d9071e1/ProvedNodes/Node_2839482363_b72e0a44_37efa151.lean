import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_1053059843_7f8586a8_a4fb9b42

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem logistic_partition_weights_b72e0a44 : ∀ (r m : ℕ) (hm : 0 < m)
    (u : Fin m → Support r) (hu : ∀ j : Fin m, ‖u j‖ = 1)
    (a : Fin m → ℝ) (h : ℝ) (hh : 0 < h),
    let proj : Fin m → Support r → ℝ := fun j x =>
      ∑ i : Fin r, EuclideanSpace.equiv (Fin r) ℝ (u j) i *
        EuclideanSpace.equiv (Fin r) ℝ x i
    let E : Fin m → Support r → ℝ := fun j x => Real.exp ((proj j x - a j) / h)
    let F : Support r → ℝ := fun x => (1 + ∑ j : Fin m, E j x)⁻¹
    let prob : Fin m → Support r → ℝ := fun j x => F x * E j x
    let W : (k : ℕ) → (Fin k → Fin m) → Support r → ℝ := fun k labels x =>
      F x * ∏ b : Fin k, prob (labels b) x
    (∀ q : ℕ, 1 ≤ q → q ≤ 4 →
      (∀ (x : Support r) (z : Fin q → Support r),
        iteratedFDeriv ℝ q F x z =
          (h ^ q)⁻¹ * ∑ P : OrderedFinpartition q,
            (-1 : ℝ) ^ P.length * (Nat.factorial P.length : ℝ) *
              (∑ labels : Fin P.length → Fin m, W P.length labels x *
                (∏ b : Fin P.length, ∏ d : Fin (P.partSize b),
                  proj (labels b) (z (P.emb b d))))) ∧
      (∀ (P : OrderedFinpartition q) (x : Support r),
        (∑ labels : Fin P.length → Fin m, W P.length labels x) =
          F x * (1 - F x) ^ P.length ∧
        (∀ labels : Fin P.length → Fin m,
          0 ≤ W P.length labels x ∧
          (∀ (w : Support r) (rho : ℝ), 0 ≤ rho →
            (∀ j : Fin m, |proj j w| ≤ rho) →
            W P.length labels (x + w) ≤
              Real.exp ((2 * (P.length : ℝ) + 1) * rho / h) * W P.length labels x)))) ∧
    ContDiff ℝ 4 F ∧
    (∀ q : ℕ, q ≤ 4 → ∃ C : ℝ, ∀ x : Support r, ‖iteratedFDeriv ℝ q F x‖ ≤ C) := by
  /- @proof-region region.target-node.session.9aa9ff048880dfd8 begin -/
  classical
  intro r m hm u hu a h hh proj E F prob W
  let T : Support r → ℝ := fun x => 1 + ∑ j, E j x
  let L : Fin m → Support r →L[ℝ] ℝ := fun j => (innerSL ℝ) (u j)
  have hL (j : Fin m) (x : Support r) : L j x = proj j x := by
    change (innerSL ℝ (u j)) x = _
    rw [coe_innerSL_apply]
    change inner ℝ (u j) x = _
    rw [PiLp.inner_apply]
    simp [proj, mul_comm]
  have hproj (j : Fin m) (x : Support r) : |proj j x| ≤ ‖x‖ := by
    rw [← hL]
    change |(innerSL ℝ (u j)) x| ≤ _
    rw [coe_innerSL_apply]
    simpa [hu] using abs_real_inner_le_norm (u j) x
  have hE (j : Fin m) (x : Support r) : 0 < E j x := Real.exp_pos _
  have hT1 (x : Support r) : 1 ≤ T x := by
    change 1 ≤ 1 + ∑ j, E j x
    have hs : 0 ≤ ∑ j, E j x := Finset.sum_nonneg (fun j _ => (hE j x).le)
    linarith
  have hT (x : Support r) : 0 < T x := lt_of_lt_of_le zero_lt_one (hT1 x)
  have hF (x : Support r) : 0 < F x := inv_pos.mpr (hT x)
  have hF1 (x : Support r) : F x ≤ 1 := by
    simpa [one_div] using one_div_le_one_div_of_le zero_lt_one (hT1 x)
  have hp (j : Fin m) (x : Support r) : 0 ≤ prob j x := mul_nonneg (hF x).le (hE j x).le
  have hW (k : ℕ) (labels : Fin k → Fin m) (x : Support r) : 0 ≤ W k labels x :=
    mul_nonneg (hF x).le (Finset.prod_nonneg (fun b _ => hp (labels b) x))
  have hpsum (x : Support r) : ∑ j, prob j x = 1 - F x := by
    change ∑ j, F x * E j x = _
    rw [← Finset.mul_sum]
    have ht : F x * T x = 1 := inv_mul_cancel₀ (hT x).ne'
    change F x * (1 + ∑ j, E j x) = 1 at ht
    linarith only [show F x * (1 + ∑ j, E j x) = F x + F x * ∑ j, E j x by ring, ht]
  have hWsum (k : ℕ) (x : Support r) : ∑ labels, W k labels x = F x * (1 - F x) ^ k := by
    change ∑ labels : Fin k → Fin m, F x * ∏ b, prob (labels b) x = _
    rw [← Finset.mul_sum, ← hpsum]
    congr 1
    calc
      _ = ∏ b : Fin k, ∑ j, prob j x := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := by simp
  have hTrans (k : ℕ) (labels : Fin k → Fin m) (x w : Support r) (rho : ℝ)
      (hr : 0 ≤ rho) (hw : ∀ j, |proj j w| ≤ rho) :
      W k labels (x + w) ≤ Real.exp ((2 * (k : ℝ) + 1) * rho / h) * W k labels x := by
    let t : ℝ := rho / h
    have ht : 0 ≤ t := div_nonneg hr hh.le
    have hadd (j : Fin m) : E j (x + w) = Real.exp (proj j w / h) * E j x := by
      change Real.exp ((proj j (x + w) - a j) / h) = _
      rw [← hL, map_add, hL, hL, ← Real.exp_add]
      congr 1
      ring
    have hlo (j : Fin m) : Real.exp (-t) * E j x ≤ E j (x + w) := by
      rw [hadd]
      apply mul_le_mul_of_nonneg_right _ (hE j x).le
      apply Real.exp_le_exp.mpr
      change -(rho / h) ≤ proj j w / h
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp (hw j)).1 hh.le
    have hhi (j : Fin m) : E j (x + w) ≤ Real.exp t * E j x := by
      rw [hadd]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (abs_le.mp (hw j)).2 hh.le)) (hE j x).le
    have hden : Real.exp (-t) * T x ≤ T (x + w) := by
      change Real.exp (-t) * (1 + ∑ j, E j x) ≤ 1 + ∑ j, E j (x + w)
      rw [mul_add, mul_one, Finset.mul_sum]
      have hconst : Real.exp (-t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      exact add_le_add hconst (Finset.sum_le_sum fun j _ => hlo j)
    have hratio : F (x + w) ≤ Real.exp t * F x := by
      change (T (x + w))⁻¹ ≤ Real.exp t * (T x)⁻¹
      have hv := one_div_le_one_div_of_le (mul_pos (Real.exp_pos (-t)) (hT x)) hden
      simpa [one_div, mul_inv, Real.exp_neg, mul_comm] using hv
    have hpr (j : Fin m) : prob j (x + w) ≤ Real.exp (2 * t) * prob j x := by
      calc
        _ ≤ (Real.exp t * F x) * (Real.exp t * E j x) :=
          mul_le_mul hratio (hhi j) (hE j (x + w)).le (mul_nonneg (Real.exp_pos t).le (hF x).le)
        _ = _ := by
          change _ = Real.exp (2 * t) * (F x * E j x)
          rw [two_mul, Real.exp_add]
          ring
    calc
      W k labels (x + w) ≤ (Real.exp t * F x) * ∏ b : Fin k, (Real.exp (2 * t) * prob (labels b) x) :=
        mul_le_mul hratio (Finset.prod_le_prod (fun b _ => hp (labels b) (x + w)) (fun b _ => hpr (labels b)))
          (Finset.prod_nonneg fun b _ => hp (labels b) (x + w)) (mul_nonneg (Real.exp_pos t).le (hF x).le)
      _ = _ := by
        change _ = Real.exp ((2 * (k : ℝ) + 1) * rho / h) * (F x * ∏ b : Fin k, prob (labels b) x)
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        have he : (2 * (k : ℝ) + 1) * rho / h = t + (k : ℝ) * (2 * t) := by
          dsimp [t]
          ring
        rw [he, Real.exp_add]
        ring
  have hEc (n : WithTop ℕ∞) (j : Fin m) : ContDiff ℝ n (E j) := by
    have hl : ContDiff ℝ n (proj j) := by
      convert (L j).contDiff using 1
      exact (funext (hL j)).symm
    exact ((hl.sub contDiff_const).div_const h).exp
  have hSc (n : WithTop ℕ∞) : ContDiff ℝ n (fun x => ∑ j, E j x) :=
    ContDiff.sum (fun j _ => hEc n j)
  have hTc (n : WithTop ℕ∞) : ContDiff ℝ n T := contDiff_const.add (hSc n)
  have hSize (q : ℕ) (P : OrderedFinpartition q) : ∑ b, P.partSize b = q := by
    simpa [Fintype.card_sigma] using Fintype.card_congr P.equivSigma
  let g : ℝ → ℝ := fun y => y⁻¹
  have hgc (n : WithTop ℕ∞) : ContDiffOn ℝ n g (Set.Ioi 0) := by
    apply ContDiffOn.inv
    · fun_prop
    · intro y hy
      exact (show 0 < y from hy).ne'
  have hgD (n : ℕ) : iteratedDeriv n g =
      fun y : ℝ => (-1 : ℝ) ^ n * (n.factorial : ℝ) * y ^ (-(↑(n + 1) : ℤ)) := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      rw [deriv_const_mul_field, deriv_zpow]
      have hint : -(↑(n + 1) : ℤ) - 1 = -(↑(n + 1 + 1) : ℤ) := by push_cast; ring
      rw [hint, Nat.factorial_succ, pow_succ]
      push_cast
      ring
  have hED (j : Fin m) (n : ℕ) (x : Support r) (z : Fin n → Support r) :
      iteratedFDeriv ℝ n (E j) x z = E j x * ∏ i, (proj j (z i) / h) := by
    have he (y : Support r) : HasFDerivAt (E j) (E j y • (h⁻¹ • L j)) y := by
      simpa only [E, div_eq_mul_inv, hL] using
        ((((L j).hasFDerivAt (x := y)).sub_const (a j)).mul_const h⁻¹).exp
    induction n generalizing x with
    | zero => rw [iteratedFDeriv_zero_apply]; simp
    | succ n ih =>
      rw [iteratedFDeriv_succ_apply_left]
      have hc : Differentiable ℝ (fun y => iteratedFDeriv ℝ n (E j) y) :=
        ContDiff.differentiable_iteratedFDeriv (n := ⊤) (by simp) (hEc ⊤ j)
      have hd := (hc x).hasFDerivAt.continuousMultilinear_apply_const (Fin.tail z)
      have heq : (fun y => iteratedFDeriv ℝ n (E j) y (Fin.tail z)) =
          fun y => E j y * ∏ i, (proj j (Fin.tail z i) / h) := funext fun y => ih y (Fin.tail z)
      rw [heq] at hd
      have hd' := (he x).mul_const (∏ i, (proj j (Fin.tail z i) / h))
      have hlin := hd.fderiv.symm.trans hd'.fderiv
      have hval := congrArg (fun v : Support r →L[ℝ] ℝ => v (z 0)) hlin
      change ((fderiv ℝ (iteratedFDeriv ℝ n (E j)) x) (z 0)) (Fin.tail z) = _ at hval
      rw [hval, Fin.prod_univ_succ]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hL, Fin.tail, div_eq_mul_inv]
      ring
  have hTD (n : ℕ) (hn : 0 < n) (x : Support r) (z : Fin n → Support r) :
      iteratedFDeriv ℝ n T x z = (h ^ n)⁻¹ * ∑ j, E j x * ∏ i, proj j (z i) := by
    cases n with
    | zero => omega
    | succ n =>
      have heq : T = (fun _ => (1 : ℝ)) + (fun x => ∑ j, E j x) := rfl
      rw [heq, iteratedFDeriv_add contDiff_const (hSc _), iteratedFDeriv_succ_const, zero_add,
        iteratedFDeriv_sum (fun j _ => hEc _ j), Finset.sum_apply, ContinuousMultilinearMap.sum_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hED, Finset.prod_div_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]
      ring
  have hchain (q : ℕ) (hq : 1 ≤ q) (x : Support r) (z : Fin q → Support r) :
      iteratedFDeriv ℝ q F x z = ∑ P : OrderedFinpartition q,
        iteratedDeriv P.length g (T x) * ∏ b : Fin P.length,
          iteratedFDeriv ℝ (P.partSize b) T x (fun j => z (P.emb b j)) :=
    statopia_math_node_1053059843_7f8586a8 r q hq Set.univ (Set.Ioi 0) T g
      isOpen_univ isOpen_Ioi Set.ordConnected_Ioi (fun y _ => hT y)
      (hTc q).contDiffOn (hgc q) x (Set.mem_univ x) z
  have hExpand (q : ℕ) (hq : 1 ≤ q) (x : Support r) (z : Fin q → Support r) :
      iteratedFDeriv ℝ q F x z =
        (h ^ q)⁻¹ * ∑ P : OrderedFinpartition q,
          (-1 : ℝ) ^ P.length * (Nat.factorial P.length : ℝ) *
            (∑ labels : Fin P.length → Fin m, W P.length labels x *
              (∏ b : Fin P.length, ∏ d : Fin (P.partSize b),
                proj (labels b) (z (P.emb b d)))) := by
    rw [hchain q hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    let A : Fin P.length → Fin m → ℝ := fun b j => ∏ d, proj j (z (P.emb b d))
    have hb (b : Fin P.length) :
        iteratedFDeriv ℝ (P.partSize b) T x (fun d => z (P.emb b d)) =
          h⁻¹ ^ P.partSize b * ∑ j, E j x * A b j := by
      rw [hTD _ (P.partSize_pos b), inv_pow]
    simp only [hb, hgD, zpow_neg, zpow_natCast]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSize, inv_pow,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    have hwprod (labels : Fin P.length → Fin m) :
        W P.length labels x * (∏ b, A b (labels b)) =
          (T x ^ (P.length + 1))⁻¹ * ∏ b, (E (labels b) x * A b (labels b)) := by
      change (F x * ∏ b : Fin P.length, (F x * E (labels b) x)) * _ = _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← inv_pow]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
      change ((T x)⁻¹ * ((T x)⁻¹ ^ P.length * ∏ b : Fin P.length, E (labels b) x)) * _ = _
      ring
    simp_rw [← show ∀ (b : Fin P.length) (j : Fin m), A b j = ∏ d, proj j (z (P.emb b d)) from fun _ _ => rfl,
      hwprod, ← Finset.mul_sum]
    ring
  refine ⟨?_, (hTc 4).inv (fun x => (hT x).ne'), ?_⟩
  · intro q hq hq4
    exact ⟨hExpand q hq, fun P x => ⟨hWsum P.length x, fun labels => ⟨hW _ labels x, hTrans _ labels x⟩⟩⟩
  · intro q _
    cases q with
    | zero =>
      refine ⟨1, fun x => ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun z => ?_)⟩
      simpa [iteratedFDeriv_zero_apply, Real.norm_eq_abs, abs_of_nonneg (hF x).le] using hF1 x
    | succ n =>
      let q := n + 1
      change ∃ C : ℝ, ∀ x : Support r, ‖iteratedFDeriv ℝ q F x‖ ≤ C
      have hscale : 0 ≤ (h ^ q)⁻¹ := by positivity
      refine ⟨(h ^ q)⁻¹ * ∑ P : OrderedFinpartition q, (P.length.factorial : ℝ), fun x => ?_⟩
      apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hscale (Finset.sum_nonneg fun _ _ => by positivity))
      intro z
      let B : ℝ := ∏ i, ‖z i‖
      have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ => norm_nonneg _
      let A (P : OrderedFinpartition q) (labels : Fin P.length → Fin m) : ℝ :=
        ∏ b : Fin P.length, ∏ d : Fin (P.partSize b), proj (labels b) (z (P.emb b d))
      have hA (P : OrderedFinpartition q) (labels : Fin P.length → Fin m) : |A P labels| ≤ B := by
        have he : (∏ b : Fin P.length, ∏ d : Fin (P.partSize b), ‖z (P.emb b d)‖) = B := by
          rw [← Fintype.prod_sigma (fun bd : Σ b : Fin P.length, Fin (P.partSize b) =>
            ‖z (P.emb bd.1 bd.2)‖)]
          exact Fintype.prod_equiv P.equivSigma _ _ (fun ⟨b, d⟩ => rfl)
        dsimp only [A]
        rw [← he]
        simp only [Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (fun b _ => Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun d _ => hproj (labels b) (z (P.emb b d))))
      have hS (P : OrderedFinpartition q) : |∑ labels, W P.length labels x * A P labels| ≤ B := by
        calc
          _ ≤ ∑ labels, |W P.length labels x * A P labels| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ labels, W P.length labels x * B := by
            apply Finset.sum_le_sum
            intro labels _
            rw [abs_mul, abs_of_nonneg (hW _ labels x)]
            exact mul_le_mul_of_nonneg_left (hA P labels) (hW _ labels x)
          _ = (F x * (1 - F x) ^ P.length) * B := by rw [← Finset.sum_mul, hWsum]
          _ ≤ B := by
            have hv : (1 - F x) ^ P.length ≤ 1 :=
              pow_le_one₀ (by linarith [hF1 x]) (by linarith [(hF x).le])
            calc
              _ ≤ (F x * 1) * B := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv (hF x).le) hB
              _ ≤ B := by simpa using mul_le_mul_of_nonneg_right (hF1 x) hB
      rw [Real.norm_eq_abs, hExpand q (by dsimp [q]; omega), abs_mul, abs_of_nonneg hscale]
      change (h ^ q)⁻¹ * |∑ P : OrderedFinpartition q,
        (-1 : ℝ) ^ P.length * (P.length.factorial : ℝ) *
          ∑ labels, W P.length labels x * A P labels| ≤
        ((h ^ q)⁻¹ * ∑ P : OrderedFinpartition q, (P.length.factorial : ℝ)) * B
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hscale
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      have hc : 0 ≤ (P.length.factorial : ℝ) := by positivity
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc] using
        mul_le_mul_of_nonneg_left (hS P) hc
  /- @proof-region region.target-node.session.9aa9ff048880dfd8 end -/

end

end Statlib.Imported

