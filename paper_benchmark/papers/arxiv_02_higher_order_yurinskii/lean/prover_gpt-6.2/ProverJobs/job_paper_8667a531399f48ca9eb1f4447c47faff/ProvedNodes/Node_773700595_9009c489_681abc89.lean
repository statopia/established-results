import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_773700595_9009c489 : ∀ {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (a b : ℝ) (n : ℕ) (hn : 0 < n)
    (h : ℝ → ℝ) (hh : ContDiffOn ℝ n h (Set.Icc a b))
    (c : ℝ) (hc : c ∈ Set.Icc a b)
    (r : S → ℝ) (hr : Measurable r)
    (hrange : ∀ s : S, c + r s ∈ Set.Icc a b),
    ∃ xi : S → ℝ, Measurable xi ∧
      ∀ s : S, xi s ∈ Set.uIcc (0 : ℝ) (r s) ∧
        h (c + r s) = h c +
          (∑ k ∈ Finset.Icc 1 (n - 1),
            (1 / (k.factorial : ℝ)) * iteratedDerivWithin k h (Set.Icc a b) c * (r s) ^ k) +
          (1 / (n.factorial : ℝ)) * iteratedDerivWithin n h (Set.Icc a b) (c + xi s) * (r s) ^ n := by
  /- @proof-region region.external.173598ce2b9728c2aef4a47a598e187e begin -/
  classical
  intro S _ P _ a b n hn h hh c hc r hr hrange
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one]
    let T (u : ℝ) := ∑ k ∈ Finset.Icc 1 m,
      (1 / (k.factorial : ℝ)) * iteratedDerivWithin k h (Set.Icc a b) c * u ^ k
    change ∃ xi : S → ℝ, Measurable xi ∧ ∀ s : S,
      xi s ∈ Set.uIcc (0 : ℝ) (r s) ∧
      h (c + r s) = h c + T (r s) +
        (1 / ((m+1).factorial : ℝ)) * iteratedDerivWithin (m+1) h (Set.Icc a b)
          (c + xi s) * (r s) ^ (m+1)
    have hTzero : T 0 = 0 := by
      unfold T
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : k ≠ 0 := by omega
      simp [zero_pow hne]
    by_cases hab : a < b
    · have hu := uniqueDiffOn_Icc hab
      have hm : (↑m : WithTop ℕ∞) < ↑(m+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self m
      have hhm : ContDiffOn ℝ (↑m) h (Set.Icc a b) := hh.of_le hm.le
      have hd := hh.differentiableOn_iteratedDerivWithin hm hu
      have hexpand (x : ℝ) : taylorWithinEval h m (Set.Icc a b) c x = h c + T (x-c) := by
        have h0 : 0 ∈ Finset.range (m+1) := by simp
        have hs : Finset.range (m+1) \ {0} = Finset.Icc 1 m := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
          omega
        unfold taylorWithinEval taylorWithin
        rw [map_sum]
        rw [Finset.sum_eq_add_sum_diff_singleton h0, hs]
        simp only [PolynomialModule.comp_eval, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, PolynomialModule.eval_single, taylorCoeffWithin, smul_eq_mul,
          pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDerivWithin_zero]
        unfold T
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        ring
      have hpoint (x : ℝ) (hx : x ∈ Set.Icc a b) : ∃ y ∈ Set.uIcc c x,
          h x = h c + T (x-c) + (1 / ((m+1).factorial : ℝ)) *
            iteratedDerivWithin (m+1) h (Set.Icc a b) y * (x-c)^(m+1) := by
        by_cases he : x = c
        · subst x
          exact ⟨c, by simp, by simp [hTzero]⟩
        let F := fun t => taylorWithinEval h m (Set.Icc a b) t x
        let F' := fun t => (((m.factorial : ℝ)⁻¹ * (x-t)^m) •
          iteratedDerivWithin (m+1) h (Set.Icc a b) t)
        let G := fun t : ℝ => (x-t)^(m+1)
        let G' := fun t : ℝ => (↑(m+1 : ℕ) : ℝ) * (x-t)^m * (-1)
        have hlt : min c x < max c x := by
          rcases lt_or_gt_of_ne he with hlt | hlt
          · simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hlt
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
        have hmin : a ≤ min c x := le_min hc.1 hx.1
        have hmax : max c x ≤ b := max_le hc.2 hx.2
        have hsub : Set.Icc (min c x) (max c x) ⊆ Set.Icc a b :=
          fun _ ht => ⟨hmin.trans ht.1, ht.2.trans hmax⟩
        have hF : ContinuousOn F (Set.Icc (min c x) (max c x)) :=
          (continuousOn_taylorWithinEval hu hhm).mono hsub
        have hF' (t : ℝ) (ht : t ∈ Set.Ioo (min c x) (max c x)) : HasDerivAt F (F' t) t := by
          have hat := hasDerivWithinAt_taylorWithinEval_at_Icc x hab
            (hsub ⟨ht.1.le, ht.2.le⟩) hhm hd
          exact hat.hasDerivAt (Icc_mem_nhds (hmin.trans_lt ht.1) (ht.2.trans_le hmax))
        have hG : ContinuousOn G (Set.Icc (min c x) (max c x)) := by
          apply Continuous.continuousOn
          dsimp [G]
          fun_prop
        have hG' (t : ℝ) (_ : t ∈ Set.Ioo (min c x) (max c x)) : HasDerivAt G (G' t) t := by
          have ht : HasDerivAt (fun z : ℝ => x-z) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub x
          simpa [G, G'] using ht.pow (m+1)
        obtain ⟨y, hy, hy'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hlt hF hF' G G' hG hG'
        refine ⟨y, ⟨hy.1.le, hy.2.le⟩, ?_⟩
        have hyx : x ≠ y := by
          rcases lt_or_gt_of_ne he with hlt | hlt
          · exact ne_of_lt ((min_eq_right hlt.le).symm ▸ hy.1)
          · exact ne_of_gt ((max_eq_right hlt.le).symm ▸ hy.2)
        have heq : (G x-G c) * F' y = (F x-F c) * G' y := by
          rcases lt_or_gt_of_ne he with hlt | hlt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hy'
            linarith only [hy']
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hy'
        have hFx : F x = h x := taylorWithinEval_self h m (Set.Icc a b) x
        have hFc : F c = h c + T (x-c) := hexpand x
        rw [hFx, hFc] at heq
        have heq' : -((x-c)^(m+1)) * (((m.factorial : ℝ)⁻¹ * (x-y)^m) *
            iteratedDerivWithin (m+1) h (Set.Icc a b) y) =
            (h x - (h c + T (x-c))) * ((↑(m+1 : ℕ) : ℝ) * (x-y)^m * (-1)) := by
          simpa only [G, F', G', sub_self, zero_pow (Nat.succ_ne_zero m), zero_sub,
            smul_eq_mul] using heq
        have hmfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have hnum : (↑(m+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hpow : (x-y)^m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hyx)
        have hcancel : (h x - (h c + T (x-c))) * (↑(m+1 : ℕ) : ℝ) =
            (m.factorial : ℝ)⁻¹ * iteratedDerivWithin (m+1) h (Set.Icc a b) y * (x-c)^(m+1) := by
          apply mul_right_cancel₀ hpow
          linear_combination heq'
        have hrem : (1 / ((m+1).factorial : ℝ)) *
            iteratedDerivWithin (m+1) h (Set.Icc a b) y * (x-c)^(m+1) =
            h x - (h c + T (x-c)) := by
          apply mul_right_cancel₀ hnum
          rw [hcancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp
        linarith only [hrem]
      let I := Set.Icc a b
      let A : Set (ℝ × ℝ) := (I ×ˢ I) ∩
        ({p : ℝ × ℝ | min c p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ max c p.1})
      let R (p : ℝ × ℝ) := h c + T (p.1-c) + (1 / ((m+1).factorial : ℝ)) *
        iteratedDerivWithin (m+1) h (Set.Icc a b) p.2 * (p.1-c)^(m+1)
      let K : Set (ℝ × ℝ) := {p | p ∈ A ∧ h p.1 = R p}
      have hI : IsCompact I := CompactIccSpace.isCompact_Icc
      have hA : IsClosed A := by
        unfold A
        apply (hI.prod hI).isClosed.inter
        exact (isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))
      have hTc : Continuous T := by
        unfold T
        fun_prop
      have hL : ContinuousOn (fun p : ℝ × ℝ => h p.1) A :=
        hh.continuousOn.comp continuousOn_fst (fun _ hp => hp.1.1)
      have hder : ContinuousOn (fun p : ℝ × ℝ =>
          iteratedDerivWithin (m+1) h (Set.Icc a b) p.2) A :=
        (hh.continuousOn_iteratedDerivWithin le_rfl hu).comp
          continuous_snd.continuousOn (fun _ hp => hp.1.2)
      have hR : ContinuousOn R A := by
        unfold R
        fun_prop
      have hKclosed : IsClosed K := hA.isClosed_eq hL hR
      have hK : IsCompact K := (hI.prod hI).of_isClosed_subset hKclosed (fun _ hp => hp.1.1)
      let J (x : ℝ) : Set ℝ := {y | (x,y) ∈ K}
      have hJ (x : ℝ) : IsCompact (J x) := by
        have hclosed : IsClosed (J x) :=
          hKclosed.preimage (show Continuous (fun y : ℝ => (x,y)) by fun_prop)
        exact hI.of_isClosed_subset hclosed (fun _ hy => hy.1.1.2)
      have hleast (s : S) : ∃ y, IsLeast (J (c+r s)) y := by
        obtain ⟨y, hy, hey⟩ := hpoint (c+r s) (hrange s)
        have hyI : y ∈ I := Set.uIcc_subset_Icc hc (hrange s) hy
        exact (hJ _).exists_isLeast ⟨y, ⟨⟨⟨hrange s, hyI⟩, hy⟩, hey⟩⟩
      choose z hz using hleast
      have hzmeas : Measurable z := by
        apply measurable_of_Iic
        intro q
        let Kq : Set (ℝ × ℝ) := K ∩ {p | p.2 ≤ q}
        have hKq : IsCompact Kq := hK.inter_right (isClosed_le continuous_snd (by fun_prop))
        have hproj : IsClosed (Prod.fst '' Kq) := (hKq.image continuous_fst).isClosed
        have heq : z ⁻¹' Set.Iic q = (fun s => c+r s) ⁻¹' (Prod.fst '' Kq) := by
          ext s
          constructor
          · intro hs
            exact ⟨(c+r s, z s), ⟨(hz s).1, hs⟩, rfl⟩
          · rintro ⟨⟨x,y⟩, ⟨hxy, hyq⟩, hxs⟩
            change x = c + r s at hxs
            subst x
            exact ((hz s).2 hxy).trans hyq
        rw [heq]
        exact hproj.measurableSet.preimage (measurable_const.add hr)
      refine ⟨fun s => z s-c, hzmeas.sub measurable_const, fun s => ?_⟩
      have hseg : z s ∈ Set.uIcc c (c+r s) := (hz s).1.1.2
      have hid : h (c+r s) = R (c+r s,z s) := (hz s).1.2
      constructor
      · rw [Set.mem_uIcc] at hseg ⊢
        rcases hseg with hs | hs
        · exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · exact Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · have h₁ : c + r s - c = r s := by ring
        have h₂ : c + (z s - c) = z s := by ring
        simpa only [R, h₁, h₂] using hid
    · have hab' : a = b := le_antisymm (hc.1.trans hc.2) (le_of_not_gt hab)
      refine ⟨fun _ => 0, measurable_const, fun s => ?_⟩
      have hs := hrange s
      have hrs : r s = 0 := by
        have h1 := hs.1
        have h2 := hs.2
        linarith [hc.1, hc.2]
      simp [hrs, hTzero]
  /- @proof-region region.external.173598ce2b9728c2aef4a47a598e187e end -/

end Statlib.Imported

