import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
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
universe u v

set_option autoImplicit false in
theorem logistic_face_iterated_deriv_bounded_3a6a63c0 : ∀ (m : ℕ) (ell : ℝ) (hell : 0 < ell),
    let F : (Fin m → ℝ) → ℝ :=
      fun x => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    ContDiff ℝ (↑(⊤ : ENat)) F ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : Fin m → ℝ, ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  /- @proof-region region.target-node.session.158b93467244ef23 begin -/
  intro m ell hell
  classical
  let E := Fin m → ℝ
  let G : Fin m → E → ℝ := fun j x => Real.exp (x j / ell)
  let D : E → ℝ := fun x => 1 + ∑ j, G j x
  let F : E → ℝ := fun x => (D x)⁻¹
  let P : Fin m → E → ℝ := fun j x => F x * G j x
  show ContDiff ℝ (↑(⊤ : ENat)) F ∧ _
  have hGpos (j : Fin m) (x : E) : 0 < G j x := Real.exp_pos _
  have hD (x : E) : 1 ≤ D x := by
    dsimp [D]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
      (hGpos j x).le)]
  have hDpos (x : E) : 0 < D x := lt_of_lt_of_le zero_lt_one (hD x)
  have hGs (j : Fin m) : ContDiff ℝ ⊤ (G j) :=
    Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ j).div_const ell)
  have hDs : ContDiff ℝ ⊤ D :=
    contDiff_const.add (ContDiff.sum (fun j _ => hGs j))
  have hFs : ContDiff ℝ ⊤ F := hDs.inv (fun x => (hDpos x).ne')
  have hPs (j : Fin m) : ContDiff ℝ ⊤ (P j) := hFs.mul (hGs j)
  have hFp (x : E) : 0 < F x := inv_pos.mpr (hDpos x)
  have hF1 (x : E) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hFp x)]
    exact (inv_le_one₀ (hDpos x)).mpr (hD x)
  have hP1 (j : Fin m) (x : E) : ‖P j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hFp x).le (hGpos j x).le)]
    change F x * G j x ≤ 1
    have hj : G j x ≤ D x := by
      have hs : G j x ≤ ∑ i, G i x := Finset.single_le_sum
        (fun i _ => (hGpos i x).le) (Finset.mem_univ j)
      dsimp [D]
      linarith
    calc
      F x * G j x ≤ F x * D x := mul_le_mul_of_nonneg_left hj (hFp x).le
      _ = 1 := inv_mul_cancel₀ (hDpos x).ne'
  let L : Fin m → E →L[ℝ] ℝ := fun j =>
    ell⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j
  have hL (j : Fin m) (v : E) : L j v = v j / ell := by
    change ell⁻¹ * v j = v j / ell
    rw [div_eq_mul_inv, mul_comm]
  have hGd (j : Fin m) (x : E) : HasFDerivAt (G j) (G j x • L j) x := by
    have h := (L j).hasFDerivAt (x := x)
    simpa only [hL] using h.exp
  let DL : E → E →L[ℝ] ℝ := fun x => ∑ j, G j x • L j
  have hDd (x : E) : HasFDerivAt D (DL x) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hGd j x)).const_add 1
  let FL : E → E →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.toSpanSingleton ℝ (-(D x ^ 2)⁻¹)).comp (DL x)
  have hFd (x : E) : HasFDerivAt F (FL x) x :=
    (hasFDerivAt_inv (hDpos x).ne').comp x (hDd x)
  let H : E → E → ℝ := fun x v => ∑ i, P i x * (v i / ell)
  have hFL (x v : E) : FL x v = -(F x * H x v) := by
    change ContinuousLinearMap.toSpanSingleton ℝ (-(D x ^ 2)⁻¹) (DL x v) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, ← inv_pow]
    change DL x v * -(F x ^ 2) = _
    have hDL : DL x v = ∑ j, G j x * (v j / ell) := by
      simp only [DL, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hL,
        smul_eq_mul]
    have hH : H x v = F x * DL x v := by
      rw [hDL, Finset.mul_sum]
      simp only [H, P, mul_assoc]
    rw [hH]
    ring
  have hF' (x v : E) : fderiv ℝ F x v = -(F x * H x v) := by
    rw [(hFd x).fderiv, hFL]
  have hP' (j : Fin m) (x v : E) : fderiv ℝ (P j) x v =
      P j x * (v j / ell - H x v) := by
    have hp := (hFd x).mul (hGd j x)
    change HasFDerivAt (P j) _ x at hp
    rw [hp.fderiv]
    change F x * (G j x * L j v) + G j x * FL x v = _
    rw [hL, hFL]
    dsimp only [P]
    ring
  let B (n : ℕ) (f : E → E → ℝ) : Prop :=
    (∀ v, ContDiff ℝ ⊤ (f v)) ∧
      ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
        ∀ v, ‖v‖ ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ k (f v) x‖ ≤ C
  have hBconst (n : ℕ) (c : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ v, ‖v‖ ≤ 1 → ‖c v‖ ≤ C) : B n (fun v _ => c v) := by
    refine ⟨fun _ => contDiff_const, fun k _ => ⟨C, hC, ?_⟩⟩
    intro v hv x
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hc v hv
    | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hC
  have hBsmul (n : ℕ) (f : E → E → ℝ) (hf : B n f) (c : E → ℝ) (C : ℝ)
      (hC : 0 ≤ C) (hc : ∀ v, ‖v‖ ≤ 1 → ‖c v‖ ≤ C) :
      B n (fun v x => c v * f v x) := by
    refine ⟨fun v => by simpa only [smul_eq_mul] using (hf.1 v).const_smul (c v), ?_⟩
    intro k hk
    obtain ⟨A, hA, hb⟩ := hf.2 k hk
    refine ⟨C * A, mul_nonneg hC hA, fun v hv x => ?_⟩
    change ‖iteratedFDeriv ℝ k (fun y => c v • f v y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hf.1 v).of_le le_top).contDiffAt, norm_smul]
    exact mul_le_mul (hc v hv) (hb v hv x) (norm_nonneg _) hC
  have hBcoeff (n : ℕ) (f : E → E → ℝ) (hf : B n f) (k : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ 1 → ∀ x, k ≤ n →
        ‖iteratedFDeriv ℝ k (f v) x‖ ≤ C := by
    by_cases hk : k ≤ n
    · obtain ⟨C, hC, hb⟩ := hf.2 k hk
      exact ⟨C, hC, fun v hv x _ => hb v hv x⟩
    · exact ⟨0, le_rfl, fun _ _ _ h => (hk h).elim⟩
  have hBmul (n : ℕ) (f g : E → E → ℝ) (hf : B n f) (hg : B n g) :
      B n (fun v x => f v x * g v x) := by
    choose A hA ha using hBcoeff n f hf
    choose C hC hc using hBcoeff n g hg
    refine ⟨fun v => (hf.1 v).mul (hg.1 v), fun k hk => ?_⟩
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * C (k - i),
      Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hC _)), ?_⟩
    intro v hv x
    refine (norm_iteratedFDeriv_mul_le (hf.1 v) (hg.1 v) x le_top).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have hin : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    have hkn : k - i ≤ n := by omega
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i v hv x hin) (by positivity))
      (hc (k - i) v hv x hkn) (norm_nonneg _) (mul_nonneg (by positivity) (hA i))
  have hBadd (n : ℕ) (f g : E → E → ℝ) (hf : B n f) (hg : B n g) :
      B n (fun v x => f v x + g v x) := by
    refine ⟨fun v => (hf.1 v).add (hg.1 v), fun k hk => ?_⟩
    obtain ⟨A, hA, ha⟩ := hf.2 k hk
    obtain ⟨C, hC, hc⟩ := hg.2 k hk
    refine ⟨A + C, add_nonneg hA hC, fun v hv x => ?_⟩
    change ‖iteratedFDeriv ℝ k (f v + g v) x‖ ≤ _
    rw [iteratedFDeriv_add ((hf.1 v).of_le le_top) ((hg.1 v).of_le le_top)]
    exact (norm_add_le _ _).trans (add_le_add (ha v hv x) (hc v hv x))
  have hBneg (n : ℕ) (f : E → E → ℝ) (hf : B n f) : B n (fun v x => -f v x) := by
    simpa using hBsmul n f hf (fun _ => -1) 1 zero_le_one (fun _ _ => by norm_num)
  have hBsum (n : ℕ) (f : Fin m → E → E → ℝ) (hf : ∀ j, B n (f j)) :
      B n (fun v x => ∑ j, f j v x) := by
    refine ⟨fun v => ContDiff.sum (fun j _ => (hf j).1 v), fun k hk => ?_⟩
    choose C hC hc using fun j => (hf j).2 k hk
    refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun v hv x => ?_⟩
    have he := iteratedFDeriv_sum (𝕜 := ℝ) (i := k) (u := Finset.univ)
      (f := fun j => f j v) (fun j _ => ((hf j).1 v).of_le le_top)
    rw [he, Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hc j v hv x))
  have hEval (f : E → ℝ) (hf : ContDiff ℝ ⊤ f) (k : ℕ) (x v : E)
      (z : Fin k → E) :
      (iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x) z =
        (iteratedFDeriv ℝ k (fderiv ℝ f) x z) v := by
    let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hs : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right le_top
    change (iteratedFDeriv ℝ k (A ∘ fderiv ℝ f) x) z = _
    rw [A.iteratedFDeriv_comp_left hs.contDiffAt le_top]
    rfl
  have hBstep (n : ℕ) (f : E → ℝ) (hf : B n (fun _ => f))
      (hd : B n (fun v x => fderiv ℝ f x v)) : B (n + 1) (fun _ => f) := by
    refine ⟨hf.1, fun k hk => ?_⟩
    by_cases hkn : k ≤ n
    · exact hf.2 k hkn
    have he : k = n + 1 := by omega
    subst k
    obtain ⟨C, hC, hc⟩ := hd.2 n le_rfl
    refine ⟨C, hC, fun _ _ x => ContinuousMultilinearMap.opNorm_le_bound hC (fun z => ?_)⟩
    rw [iteratedFDeriv_succ_apply_right, Fin.prod_univ_castSucc]
    let v : E := z (Fin.last n)
    let M : E →L[ℝ] ℝ := iteratedFDeriv ℝ n (fderiv ℝ f) x (Fin.init z)
    change ‖M v‖ ≤ C * ((∏ i : Fin n, ‖Fin.init z i‖) * ‖v‖)
    by_cases hv : v = 0
    · simp [hv]
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
    have huv : ‖v‖ • u = v := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
    have hMu : ‖M u‖ ≤ C * ∏ i : Fin n, ‖Fin.init z i‖ := by
      rw [show M u = (iteratedFDeriv ℝ n (fun y => fderiv ℝ f y u) x) (Fin.init z) from
        (hEval f (hf.1 0) n x u (Fin.init z)).symm]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hc u hu x) (Finset.prod_nonneg (fun i _ => norm_nonneg _)))
    calc
      ‖M v‖ = ‖M (‖v‖ • u)‖ := congrArg (fun a => ‖M a‖) huv.symm
      _ = ‖v‖ * ‖M u‖ := by
        rw [ContinuousLinearMap.map_smul, norm_smul, Real.norm_of_nonneg hvp.le]
      _ ≤ ‖v‖ * (C * ∏ i : Fin n, ‖Fin.init z i‖) := mul_le_mul_of_nonneg_left hMu hvp.le
      _ = _ := by ring
  refine ⟨hFs.of_le le_top, ?_⟩
  intro n
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ n F x‖ ≤ C
  have hcoef (j : Fin m) (v : E) (hv : ‖v‖ ≤ 1) : ‖v j / ell‖ ≤ 1 / ‖ell‖ := by
    rw [norm_div]
    gcongr
    exact (norm_le_pi_norm v j).trans hv
  have hAll (k : ℕ) : B k (fun _ => F) ∧ ∀ j, B k (fun _ => P j) := by
    induction k with
    | zero =>
        constructor
        · refine ⟨fun _ => hFs, fun k hk => ?_⟩
          obtain rfl : k = 0 := by omega
          exact ⟨1, zero_le_one, fun _ _ x => by simpa only [norm_iteratedFDeriv_zero] using hF1 x⟩
        · intro j
          refine ⟨fun _ => hPs j, fun k hk => ?_⟩
          obtain rfl : k = 0 := by omega
          exact ⟨1, zero_le_one, fun _ _ x => by simpa only [norm_iteratedFDeriv_zero] using hP1 j x⟩
    | succ k ih =>
        obtain ⟨hBF, hBP⟩ := ih
        have hBH : B k (fun v x => H x v) := by
          apply hBsum k (fun j v x => P j x * (v j / ell))
          intro j
          simpa only [mul_comm] using
            hBsmul k (fun _ => P j) (hBP j) (fun v => v j / ell) (1 / ‖ell‖)
              (by positivity) (hcoef j)
        constructor
        · apply hBstep k F hBF
          have he : (fun v x => fderiv ℝ F x v) = fun v x => -(F x * H x v) := by
            funext v x
            exact hF' x v
          rw [he]
          exact hBneg k _ (hBmul k _ _ hBF hBH)
        · intro j
          apply hBstep k (P j) (hBP j)
          have he : (fun v x => fderiv ℝ (P j) x v) =
              fun v x => P j x * (v j / ell - H x v) := by
            funext v x
            exact hP' j x v
          rw [he]
          apply hBmul k _ _ (hBP j)
          simpa only [sub_eq_add_neg] using
            hBadd k _ _ (hBconst k (fun v => v j / ell) (1 / ‖ell‖) (by positivity) (hcoef j))
              (hBneg k _ hBH)
  obtain ⟨C, hC, hbound⟩ := (hAll n).1.2 n le_rfl
  exact ⟨C, hC, fun x => hbound 0 (by simp) x⟩
  /- @proof-region region.target-node.session.158b93467244ef23 end -/

end Statlib.Imported

