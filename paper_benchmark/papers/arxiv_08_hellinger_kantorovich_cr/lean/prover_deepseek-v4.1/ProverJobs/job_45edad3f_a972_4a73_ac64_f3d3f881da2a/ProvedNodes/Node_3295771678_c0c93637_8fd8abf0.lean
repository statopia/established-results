import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem smooth_radial_cutoff_sequence_c0c93637 : ∀ (d : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ χ : ℕ → DataSpace d → ℝ,
      (∀ R : ℕ, 1 ≤ R →
        SmoothCompactSupport (χ R) ∧
        (∀ x : DataSpace d, 0 ≤ χ R x ∧ χ R x ≤ 1) ∧
        ∀ x : DataSpace d, ∀ a : Fin d,
          |pderiv (χ R) x a| ≤ C / (R : ℝ)) ∧
      ∀ x : DataSpace d,
        Tendsto (fun R : ℕ => χ R x) atTop (𝓝 (1 : ℝ)) := by
  /- @proof-region region.target-node.session.ec1fa42f8d7d109f begin -/
  intro d
  let beta : ℝ → ℝ := fun t =>
    Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)
  have hbeta_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) beta := by
    dsimp [beta]
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 2 - t) :=
      contDiff_const.sub contDiff_id
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 2 + t) :=
      contDiff_const.add contDiff_id
    exact ((Real.smoothTransition.contDiff (n := ⊤)).comp h1).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp h2)
  have hbeta_nonneg : ∀ t : ℝ, 0 ≤ beta t := by
    intro t
    dsimp [beta]
    exact mul_nonneg (Real.smoothTransition.nonneg (2 - t))
      (Real.smoothTransition.nonneg (2 + t))
  have hbeta_le_one : ∀ t : ℝ, beta t ≤ 1 := by
    intro t
    dsimp [beta]
    have h1 : 0 ≤ Real.smoothTransition (2 - t) := Real.smoothTransition.nonneg (2 - t)
    have h2 : Real.smoothTransition (2 - t) ≤ 1 := Real.smoothTransition.le_one (2 - t)
    have h3 : 0 ≤ Real.smoothTransition (2 + t) := Real.smoothTransition.nonneg (2 + t)
    have h4 : Real.smoothTransition (2 + t) ≤ 1 := Real.smoothTransition.le_one (2 + t)
    calc
      Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)
          ≤ 1 * Real.smoothTransition (2 + t) := mul_le_mul_of_nonneg_right h2 h3
      _ = Real.smoothTransition (2 + t) := by rw [one_mul]
      _ ≤ 1 := h4
  have hbeta_one : ∀ t : ℝ, |t| ≤ 1 → beta t = 1 := by
    intro t ht
    rcases abs_le.mp ht with ⟨ht1, ht2⟩
    have h1 : 1 ≤ 2 - t := by linarith
    have h2 : 1 ≤ 2 + t := by linarith
    dsimp [beta]
    rw [Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2, mul_one]
  have hbeta_zero_ge : ∀ t : ℝ, 2 ≤ t → beta t = 0 := by
    intro t ht
    have h : 2 - t ≤ 0 := by linarith
    dsimp [beta]
    rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
  have hbeta_zero_le : ∀ t : ℝ, t ≤ -2 → beta t = 0 := by
    intro t ht
    have h : 2 + t ≤ 0 := by linarith
    dsimp [beta]
    rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]
  have hbeta_cs : HasCompactSupport beta := by
    rw [HasCompactSupport]
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      isClosed_closure ?_
    refine closure_minimal ?_ isClosed_Icc
    intro t ht
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra hlt
      exact ht (hbeta_zero_le t (le_of_not_ge hlt))
    · by_contra hgt
      exact ht (hbeta_zero_ge t (le_of_not_ge hgt))
  have hbeta_deriv_cont : Continuous (deriv beta) := by
    exact hbeta_cont.continuous_deriv (by simp)
  have hbeta_deriv_cs : HasCompactSupport (deriv beta) := hbeta_cs.deriv
  obtain ⟨M, hM⟩ := hbeta_deriv_cs.exists_bound_of_continuous hbeta_deriv_cont
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (deriv beta 0)) (hM 0)
  let C : ℝ := max 1 ((d : ℝ) * M)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 ((d : ℝ) * M))
  let χ : ℕ → DataSpace d → ℝ := fun R x =>
    ∏ i : Fin d, beta (x i / (R : ℝ))
  have hχ_nonneg : ∀ (R : ℕ) (x : DataSpace d), 0 ≤ χ R x := by
    intro R x
    dsimp [χ]
    exact Finset.prod_nonneg (fun i _ => hbeta_nonneg (x i / (R : ℝ)))
  have hχ_le_one : ∀ (R : ℕ) (x : DataSpace d), χ R x ≤ 1 := by
    intro R x
    dsimp [χ]
    have hprod : ∀ s : Finset (Fin d),
        Finset.prod s (fun j => beta (x j / (R : ℝ))) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi]
          have hs0 : 0 ≤ Finset.prod s (fun j => beta (x j / (R : ℝ))) :=
            Finset.prod_nonneg (fun j _ => hbeta_nonneg (x j / (R : ℝ)))
          calc
            beta (x i / (R : ℝ)) * Finset.prod s (fun j => beta (x j / (R : ℝ)))
                ≤ 1 * Finset.prod s (fun j => beta (x j / (R : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hbeta_le_one (x i / (R : ℝ))) hs0
            _ = Finset.prod s (fun j => beta (x j / (R : ℝ))) := by rw [one_mul]
            _ ≤ 1 := ih
    exact hprod Finset.univ
  refine ⟨C, hCpos, χ, ?_, ?_⟩
  · intro R hR
    have hRpos : 0 < (R : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)
    let L : Fin d → DataSpace d →L[ℝ] ℝ := fun i =>
      (R : ℝ)⁻¹ • ContinuousLinearMap.proj i
    have hL_apply : ∀ (i : Fin d) (x : DataSpace d),
        L i x = x i / (R : ℝ) := by
      intro i x
      dsimp [L]
      simp [div_eq_mul_inv, mul_comm]
    have hg_cont : ∀ i : Fin d,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x : DataSpace d => beta (x i / (R : ℝ))) := by
      intro i
      have hcomp := hbeta_cont.comp (L i).contDiff
      have heqfun : (fun x : DataSpace d => beta (x i / (R : ℝ))) =
          beta ∘ ⇑(L i) := by
        funext x
        rw [Function.comp_apply, hL_apply]
      rw [heqfun]
      exact hcomp
    have hχ_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ R) := by
      dsimp [χ]
      have hprod : ∀ s : Finset (Fin d),
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun x : DataSpace d =>
              Finset.prod s (fun j => beta (x j / (R : ℝ)))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using (contDiff_const :
              ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                (fun _ : DataSpace d => (1 : ℝ)))
        | insert i s hi ih =>
            simpa [Finset.prod_insert hi] using (hg_cont i).mul ih
      exact hprod Finset.univ
    let T : Set (DataSpace d) := Set.univ.pi
      (fun _ : Fin d => Set.Icc (-(2 * (R : ℝ))) (2 * (R : ℝ)))
    have hT_compact : IsCompact T := by
      dsimp [T]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hT_closed : IsClosed T := by
      dsimp [T]
      exact isClosed_set_pi (fun _ _ => isClosed_Icc)
    have hχ_supp : Function.support (χ R) ⊆ T := by
      intro x hx
      rw [Set.mem_univ_pi]
      intro i
      have hxi_le : |x i| ≤ 2 * (R : ℝ) := by
        by_contra hle
        have hgt : 2 * (R : ℝ) < |x i| := lt_of_not_ge hle
        have habs : 2 < |x i / (R : ℝ)| := by
          have hRabs : |(R : ℝ)| = (R : ℝ) := abs_of_nonneg (Nat.cast_nonneg R)
          rw [abs_div, hRabs]
          rw [lt_div_iff₀ hRpos]
          linarith
        have hnot : ¬ |x i / (R : ℝ)| ≤ 2 := not_le.mpr habs
        have hcases : 2 < x i / (R : ℝ) ∨ x i / (R : ℝ) < -2 := by
          by_cases hz : x i / (R : ℝ) ≤ 2
          · right
            have hnotlow : ¬ -2 ≤ x i / (R : ℝ) := by
              intro hlow
              exact hnot (abs_le.mpr ⟨hlow, hz⟩)
            exact lt_of_not_ge hnotlow
          · left
            exact lt_of_not_ge hz
        have hzero : beta (x i / (R : ℝ)) = 0 := by
          rcases hcases with h | h
          · exact hbeta_zero_ge _ (le_of_lt h)
          · exact hbeta_zero_le _ (le_of_lt h)
        have hprodzero : χ R x = 0 := by
          dsimp [χ]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
        exact hx hprodzero
      exact Set.mem_Icc.mpr (abs_le.mp hxi_le)
    have hχ_cs : HasCompactSupport (χ R) := by
      rw [HasCompactSupport]
      exact IsCompact.of_isClosed_subset hT_compact isClosed_closure
        (closure_minimal hχ_supp hT_closed)
    refine ⟨⟨hχ_cont, hχ_cs⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨hχ_nonneg R x, hχ_le_one R x⟩
    · intro x a
      let v : DataSpace d := Pi.single a (1 : ℝ)
      have hbeta_diff : Differentiable ℝ beta :=
        hbeta_cont.differentiable (by simp)
      have hg_deriv : ∀ i : Fin d, HasFDerivAt
          (fun y : DataSpace d => beta (y i / (R : ℝ)))
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv beta (L i x))).comp (L i)) x := by
        intro i
        have hb_at : DifferentiableAt ℝ beta (L i x) := hbeta_diff (L i x)
        have hcomp := (hb_at.hasDerivAt.hasFDerivAt).comp x
          (ContinuousLinearMap.hasFDerivAt (L i))
        have heqfun : (beta ∘ ⇑(L i)) =
            (fun y : DataSpace d => beta (y i / (R : ℝ))) := by
          funext y
          rw [Function.comp_apply, hL_apply]
        rw [heqfun] at hcomp
        exact hcomp
      let D : DataSpace d →L[ℝ] ℝ :=
        ∑ i : Fin d,
          (Finset.prod (Finset.univ.erase i)
            (fun j => beta (x j / (R : ℝ)))) •
            ((ContinuousLinearMap.toSpanSingleton ℝ (deriv beta (L i x))).comp (L i))
      have hprod_deriv : HasFDerivAt (χ R) D x := by
        have hd := HasFDerivAt.finset_prod (u := Finset.univ)
          (g := fun i (y : DataSpace d) => beta (y i / (R : ℝ)))
          (g' := fun i =>
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv beta (L i x))).comp (L i))
          (x := x) (fun i _ => hg_deriv i)
        simpa [D, χ] using hd
      have hfderiv : fderiv ℝ (χ R) x = D := hprod_deriv.fderiv
      rw [pderiv, hfderiv]
      have hvcoord : ∀ i : Fin d, |v i| ≤ 1 := by
        intro i
        by_cases h : i = a
        · subst h
          simp [v]
        · simp [v, h]
      have hLi_v : ∀ i : Fin d, |L i v| ≤ (R : ℝ)⁻¹ := by
        intro i
        rw [hL_apply i v, abs_div]
        have hRabs : |(R : ℝ)| = (R : ℝ) := abs_of_nonneg (Nat.cast_nonneg R)
        rw [hRabs, div_le_iff₀ hRpos]
        rw [inv_mul_cancel₀ (ne_of_gt hRpos)]
        exact hvcoord i
      have hderiv_bound : ∀ i : Fin d, |deriv beta (L i x)| ≤ M := by
        intro i
        simpa [Real.norm_eq_abs] using hM (L i x)
      have hgi_bound : ∀ i : Fin d,
          |((ContinuousLinearMap.toSpanSingleton ℝ (deriv beta (L i x))).comp (L i)) v|
            ≤ M / (R : ℝ) := by
        intro i
        rw [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, abs_mul]
        have hineg : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hRpos)
        calc
          |L i v| * |deriv beta (L i x)|
              ≤ (R : ℝ)⁻¹ * |deriv beta (L i x)| :=
                mul_le_mul_of_nonneg_right (hLi_v i) (abs_nonneg _)
          _ ≤ (R : ℝ)⁻¹ * M :=
                mul_le_mul_of_nonneg_left (hderiv_bound i) hineg
          _ = M / (R : ℝ) := by rw [div_eq_mul_inv, mul_comm]
      have hgeneric_le : ∀ s : Finset (Fin d),
          Finset.prod s (fun j => beta (x j / (R : ℝ))) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
            rw [Finset.prod_insert hi]
            have hs0 : 0 ≤ Finset.prod s (fun j => beta (x j / (R : ℝ))) :=
              Finset.prod_nonneg (fun j _ => hbeta_nonneg (x j / (R : ℝ)))
            calc
              beta (x i / (R : ℝ)) * Finset.prod s (fun j => beta (x j / (R : ℝ)))
                  ≤ 1 * Finset.prod s (fun j => beta (x j / (R : ℝ))) :=
                    mul_le_mul_of_nonneg_right (hbeta_le_one (x i / (R : ℝ))) hs0
              _ = Finset.prod s (fun j => beta (x j / (R : ℝ))) := by rw [one_mul]
              _ ≤ 1 := ih
      have herase_abs : ∀ i : Fin d,
          |Finset.prod (Finset.univ.erase i)
            (fun j => beta (x j / (R : ℝ)))| ≤ 1 := by
        intro i
        have h0 : 0 ≤ Finset.prod (Finset.univ.erase i)
            (fun j => beta (x j / (R : ℝ))) :=
          Finset.prod_nonneg (fun j _ => hbeta_nonneg (x j / (R : ℝ)))
        rw [abs_of_nonneg h0]
        exact hgeneric_le _
      have hDapply : D v =
          ∑ i : Fin d,
            Finset.prod (Finset.univ.erase i)
              (fun j => beta (x j / (R : ℝ))) *
              (((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v) := by
        simp [D, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hterm_bound : ∀ i : Fin d,
          |(Finset.prod (Finset.univ.erase i)
              (fun j => beta (x j / (R : ℝ)))) *
              (((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v)| ≤ M / (R : ℝ) := by
        intro i
        rw [abs_mul]
        calc
          |Finset.prod (Finset.univ.erase i)
              (fun j => beta (x j / (R : ℝ)))| *
              |((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v|
              ≤ 1 * |((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v| :=
                mul_le_mul_of_nonneg_right (herase_abs i) (abs_nonneg _)
          _ = |((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v| := by rw [one_mul]
          _ ≤ M / (R : ℝ) := hgi_bound i
      calc
        |D v| = |∑ i : Fin d,
            (Finset.prod (Finset.univ.erase i)
              (fun j => beta (x j / (R : ℝ)))) *
              (((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v)| := by rw [hDapply]
        _ ≤ ∑ i : Fin d,
            |(Finset.prod (Finset.univ.erase i)
              (fun j => beta (x j / (R : ℝ)))) *
              (((ContinuousLinearMap.toSpanSingleton ℝ
                (deriv beta (L i x))).comp (L i)) v)| :=
              Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ _i : Fin d, M / (R : ℝ) :=
              Finset.sum_le_sum (fun i _ => hterm_bound i)
        _ = (d : ℝ) * (M / (R : ℝ)) := by
              rw [Finset.sum_const]
              simp [nsmul_eq_mul, Fintype.card_fin]
        _ ≤ C / (R : ℝ) := by
              have hdM_C : (d : ℝ) * M ≤ C := le_max_right 1 ((d : ℝ) * M)
              have heq : (d : ℝ) * (M / (R : ℝ)) =
                  ((d : ℝ) * M) / (R : ℝ) := by ring
              rw [heq]
              exact div_le_div_of_nonneg_right hdM_C (le_of_lt hRpos)
  · intro x
    let A : ℝ := ∑ i : Fin d, |x i|
    obtain ⟨n, hn⟩ := exists_nat_gt A
    have hev : ∀ᶠ R : ℕ in atTop, χ R x = 1 := by
      filter_upwards [eventually_ge_atTop (max n 1)] with R hR
      have hRposN : 1 ≤ R := le_trans (le_max_right n 1) hR
      have hRpos : 0 < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hRposN)
      have hRn : (n : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (le_trans (le_max_left n 1) hR)
      have hA : A ≤ (R : ℝ) := le_trans (le_of_lt hn) hRn
      have hcoord : ∀ i : Fin d, |x i / (R : ℝ)| ≤ 1 := by
        intro i
        have hxi : |x i| ≤ A := by
          exact Finset.single_le_sum (fun j _ => abs_nonneg (x j))
            (Finset.mem_univ i)
        have hxiR : |x i| ≤ (R : ℝ) := le_trans hxi hA
        have hRabs : |(R : ℝ)| = (R : ℝ) := abs_of_nonneg (Nat.cast_nonneg R)
        rw [abs_div, hRabs]
        exact (div_le_one hRpos).2 hxiR
      dsimp [χ]
      apply Finset.prod_eq_one
      intro i _
      exact hbeta_one (x i / (R : ℝ)) (hcoord i)
    have heq : (fun R : ℕ => χ R x) =ᶠ[atTop] (fun _ : ℕ => (1 : ℝ)) := hev
    exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  /- @proof-region region.target-node.session.ec1fa42f8d7d109f end -/

end Statlib.Imported

