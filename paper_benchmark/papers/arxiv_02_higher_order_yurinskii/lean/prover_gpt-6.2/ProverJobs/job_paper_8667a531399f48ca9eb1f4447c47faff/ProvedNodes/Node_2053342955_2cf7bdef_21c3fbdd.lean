import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_773700595_9009c489_681abc89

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
theorem shared_taylor_segment_2cf7bdef : ∀ (d : ℕ) (hd : 0 < d)
    (D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ)
    (hD : ∀ a : Fin d → ℕ, ContDiff ℝ 1 (D a))
    (hCoord : ∀ (a : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
      fderiv ℝ (D a) x (Pi.single j (1 : ℝ) : Fin d → ℝ) =
        D (a + (Pi.single j (1 : ℕ) : Fin d → ℕ)) x)
    (ell b : ℕ) (c : ↥(yurinskiiMultiIndices d ell) → ℝ),
    let L (v : ℕ) (x q : Fin d → ℝ) : ℝ :=
      ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d v,
        c a * yurinskiiMonomial u q * D (a.val + u) x /
          ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))
    ∃ s : ((Fin d → ℝ) × (Fin d → ℝ)) → ↥(Set.Icc (0 : ℝ) 1),
      Measurable s ∧ ∀ x q : Fin d → ℝ,
        L 0 (x + q) q - L 0 x q =
          (∑ v ∈ Finset.Icc 1 b, L v x q) + (L b (x + (s (x, q)).val • q) q - L b x q) := by
  /- @proof-region region.target-node.session.76e18efffdba292b begin -/
  classical
  intro d hd D hD hCoord ell b c L
  let E := Fin d → ℝ
  let P := E × E
  let T := Set.Icc (0 : ℝ) 1
  have hpath : ∀ x q : E, ∃ t : ℝ, t ∈ T ∧
      L 0 (x + q) q - L 0 x q = (∑ v ∈ Finset.Icc 1 b, L v x q) +
        (L b (x + t • q) q - L b x q) := by
    intro x q
    rcases b with _ | b
    · exact ⟨1, by norm_num [T], by simp⟩
    let H (v : ℕ) (t : ℝ) := (v.factorial : ℝ) * L v (x + t • q) q
    let e (j : Fin d) : Fin d → ℕ := Pi.single j 1
    have hline (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • q) q t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const q).const_add x
    have hjet (a : Fin d → ℕ) (t : ℝ) : HasDerivAt (fun z : ℝ => D a (x + z • q))
        (∑ j : Fin d, q j * D (a + e j) (x + t • q)) t := by
      have hq : (∑ j : Fin d, (Pi.single j (q j) : E)) = q := by
        funext k
        rw [Finset.sum_apply, Fintype.sum_pi_single]
      have he : fderiv ℝ (D a) (x + t • q) q = ∑ j : Fin d, q j * D (a + e j) (x + t • q) := by
        conv_lhs => arg 2; rw [← hq]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hsingle : (Pi.single j (q j) : E) = q j • (Pi.single j (1 : ℝ) : E) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hsingle, map_smul, hCoord, smul_eq_mul]
      rw [← he]
      change HasDerivAt (D a ∘ (fun z : ℝ => x + z • q)) _ _
      exact (((hD a).differentiable (by norm_num)) (x + t • q)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hcomb (v : ℕ) (q : E) (f : (Fin d → ℕ) → ℝ) :
        (∑ u ∈ yurinskiiMultiIndices d v,
          yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ) * (∑ j : Fin d, q j * f (u + e j))) =
        (v + 1 : ℝ) * (∑ w ∈ yurinskiiMultiIndices d (v + 1),
          yurinskiiMonomial w q / (yurinskiiMultiFactorial w : ℝ) * f w) := by
      have hmem (n : ℕ) (w : Fin d → ℕ) : w ∈ yurinskiiMultiIndices d n ↔ yurinskiiDegree w = n := by
        unfold yurinskiiMultiIndices
        rw [Finset.mem_filter]
        refine ⟨And.right, fun hw => ⟨?_, hw⟩⟩
        apply Finset.mem_image.mpr
        have hle (j : Fin d) : w j ≤ n := by
          rw [← hw]
          exact Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ j)
        exact ⟨fun j => ⟨w j, Nat.lt_succ_of_le (hle j)⟩, Finset.mem_univ _, rfl⟩
      have hdeg (u : Fin d → ℕ) (j : Fin d) : yurinskiiDegree (u + e j) = yurinskiiDegree u + 1 := by
        unfold yurinskiiDegree
        change (∑ k : Fin d, (u k + e j k)) = _
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ j)]
      have hmon (u : Fin d → ℕ) (j : Fin d) : yurinskiiMonomial (u + e j) q = yurinskiiMonomial u q * q j := by
        unfold yurinskiiMonomial
        change (∏ k : Fin d, q k ^ (u k + e j k)) = _
        simp only [pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        have hh : (∏ k ∈ (Finset.univ : Finset (Fin d)).erase j, q k ^ e j k) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          simp [e, (Finset.mem_erase.mp hk).1]
        rw [hh]
        simp [e]
      have hfac (u : Fin d → ℕ) (j : Fin d) : yurinskiiMultiFactorial (u + e j) =
          yurinskiiMultiFactorial u * (u j + 1) := by
        unfold yurinskiiMultiFactorial
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
          ← Finset.prod_erase_mul _ (fun k : Fin d => (u k).factorial) (Finset.mem_univ j)]
        have hh : (∏ k ∈ (Finset.univ : Finset (Fin d)).erase j, ((u + e j) k).factorial) =
            ∏ k ∈ (Finset.univ : Finset (Fin d)).erase j, (u k).factorial := by
          apply Finset.prod_congr rfl
          intro k hk
          have hne := (Finset.mem_erase.mp hk).1
          change (u k + e j k).factorial = _
          simp [e, hne]
        rw [hh]
        change _ * (u j + e j j).factorial = _
        simp only [show e j j = 1 by simp [e], Nat.factorial_succ]
        ring
      let B (w : Fin d → ℕ) : ℝ := yurinskiiMonomial w q / (yurinskiiMultiFactorial w : ℝ) * f w
      have hweight (u : Fin d → ℕ) (j : Fin d) :
          yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ) * (q j * f (u + e j)) =
            ((u + e j) j : ℝ) * B (u + e j) := by
        dsimp only [B]
        rw [hmon, hfac, Nat.cast_mul]
        have hc : (u + e j) j = u j + 1 := by change u j + e j j = _; simp [e]
        rw [hc]
        have hp : 0 < yurinskiiMultiFactorial u := by
          unfold yurinskiiMultiFactorial
          exact Finset.prod_pos (fun k _ => by positivity)
        have hp' : (yurinskiiMultiFactorial u : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        have hpos : ((u j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hshift (j : Fin d) :
          (∑ u ∈ yurinskiiMultiIndices d v, ((u + e j) j : ℝ) * B (u + e j)) =
          ∑ w ∈ yurinskiiMultiIndices d (v + 1), (w j : ℝ) * B w := by
        calc
          _ = ∑ w ∈ (yurinskiiMultiIndices d (v + 1)).filter (fun w => 0 < w j), (w j : ℝ) * B w := by
            apply Finset.sum_bij (fun u _ => u + e j)
            · intro u hu
              refine Finset.mem_filter.mpr ⟨(hmem _ _).mpr ?_, ?_⟩
              · rw [hdeg, (hmem _ _).mp hu]
              · change 0 < u j + e j j
                simp [e]
            · intro u hu u' hu' hh
              exact add_right_cancel hh
            · intro w hw
              obtain ⟨hw, hj⟩ := Finset.mem_filter.mp hw
              let u : Fin d → ℕ := w - e j
              have hu : u + e j = w := by
                funext k
                change w k - e j k + e j k = w k
                by_cases hk : k = j
                · subst k
                  have h : e j j = 1 := by simp [e]
                  rw [h]
                  omega
                · simp [e, hk]
              have hdw := (hmem _ _).mp hw
              have hdu := hdeg u j
              rw [hu, hdw] at hdu
              exact ⟨u, (hmem _ _).mpr (by omega), hu⟩
            · intros
              rfl
          _ = _ := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro w hw
            by_cases hj : 0 < w j
            · rw [if_pos hj]
            · have hz : w j = 0 := by omega
              simp [hj, hz]
      calc
        _ = ∑ u ∈ yurinskiiMultiIndices d v, ∑ j : Fin d, ((u + e j) j : ℝ) * B (u + e j) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => hweight u j)
        _ = ∑ j : Fin d, ∑ u ∈ yurinskiiMultiIndices d v, ((u + e j) j : ℝ) * B (u + e j) := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ w ∈ yurinskiiMultiIndices d (v + 1), (w j : ℝ) * B w :=
          Finset.sum_congr rfl (fun j _ => hshift j)
        _ = ∑ w ∈ yurinskiiMultiIndices d (v + 1), ∑ j : Fin d, (w j : ℝ) * B w := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [← Finset.sum_mul, ← Nat.cast_sum]
          change (yurinskiiDegree w : ℝ) * B w = (v + 1 : ℝ) * B w
          rw [(hmem _ _).mp hw, Nat.cast_add, Nat.cast_one]
    have hder (v : ℕ) (t : ℝ) : HasDerivAt (H v) (H (v + 1) t) t := by
      let A := (yurinskiiMultiIndices d ell).attach
      let C (a : ↥(yurinskiiMultiIndices d ell)) := c a / (yurinskiiMultiFactorial a.val : ℝ)
      have hH (n : ℕ) (z : ℝ) : H n z = (n.factorial : ℝ) * (∑ a ∈ A, C a *
          ∑ u ∈ yurinskiiMultiIndices d n, (yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ)) *
            D (a.val + u) (x + z • q)) := by
        dsimp only [H, L, A, C]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        ring
      have hfun : H v = fun z => (v.factorial : ℝ) * (∑ a ∈ A, C a *
          ∑ u ∈ yurinskiiMultiIndices d v, (yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ)) *
            D (a.val + u) (x + z • q)) := funext (hH v)
      have hinner (a : ↥(yurinskiiMultiIndices d ell)) : HasDerivAt
          (fun z => ∑ u ∈ yurinskiiMultiIndices d v, (yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ)) *
            D (a.val + u) (x + z • q))
          ((v + 1 : ℝ) * ∑ u ∈ yurinskiiMultiIndices d (v + 1),
            (yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ)) * D (a.val + u) (x + t • q)) t := by
        rw [← hcomb v q (fun u => D (a.val + u) (x + t • q))]
        apply HasDerivAt.fun_sum
        intro u hu
        simpa only [add_assoc] using (hjet (a.val + u) t).const_mul
          (yurinskiiMonomial u q / (yurinskiiMultiFactorial u : ℝ))
      have houter := (HasDerivAt.fun_sum (u := A) (fun a _ => (hinner a).const_mul (C a))).const_mul
        (v.factorial : ℝ)
      rw [hfun, hH (v + 1)]
      convert houter using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (v + 1 : ℝ), mul_assoc,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      ring
    have hdiff (v : ℕ) : deriv (H v) = H (v + 1) := funext (fun t => (hder v t).deriv)
    have hiter (v : ℕ) : iteratedDeriv v (H 0) = H v := by
      induction v with
      | zero => exact iteratedDeriv_zero
      | succ v ih => rw [iteratedDeriv_succ, ih, hdiff]
    have hsmooth (n v : ℕ) : ContDiff ℝ n (H v) := by
      induction n generalizing v with
      | zero =>
        apply contDiff_zero.mpr
        exact continuous_iff_continuousAt.mpr (fun t => (hder v t).continuousAt)
      | succ n ih =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv, hdiff]
        refine ⟨fun t => (hder v t).differentiableAt, ?_, ih (v + 1)⟩
        intro h
        norm_cast at h
    have hw (n : ℕ) (t : ℝ) (ht : t ∈ T) :
        (1 / (n.factorial : ℝ)) * iteratedDerivWithin n (H 0) T t = L n (x + t • q) q := by
      rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one (hsmooth n 0).contDiffAt ht,
        hiter]
      dsimp only [H]
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    have h0 : (0 : ℝ) ∈ T := by norm_num [T]
    have h1 : (1 : ℝ) ∈ T := by norm_num [T]
    obtain ⟨ξ, _, hξ⟩ := statopia_math_node_773700595_9009c489 μ 0 1 (b + 1)
      (Nat.succ_pos b) (H 0) (hsmooth (b + 1) 0).contDiffOn 0 h0
      (fun _ => 1) measurable_const (fun _ => by simpa only [zero_add] using h1)
    obtain ⟨ht, he⟩ := hξ ()
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [zero_add, one_pow, mul_one, Nat.add_sub_cancel] at he
    rw [hw (b + 1) (ξ ()) ht] at he
    have hsum : (∑ k ∈ Finset.Icc 1 b,
         (1 / (k.factorial : ℝ)) * iteratedDerivWithin k (H 0) T 0) =
         ∑ k ∈ Finset.Icc 1 b, L k x q := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hw k 0 h0, zero_smul, add_zero]
    rw [hsum] at he
    simp only [H, Nat.factorial_zero, Nat.cast_one, one_mul, one_smul, zero_smul, add_zero] at he
    refine ⟨ξ (), ht, ?_⟩
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le b))]
    linarith
  let F (p : P) (t : ℝ) := L 0 (p.1 + p.2) p.2 - L 0 p.1 p.2 -
    ((∑ v ∈ Finset.Icc 1 b, L v p.1 p.2) + (L b (p.1 + t • p.2) p.2 - L b p.1 p.2))
  have hF : Continuous (fun z : P × ℝ => F z.1 z.2) := by
    have hsum {ι : Type} (S : Finset ι) (f : ι → P × ℝ → ℝ)
        (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun z => ∑ i ∈ S, f i z) := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : P × ℝ => (0 : ℝ)))
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hf i (Finset.mem_insert_self i S)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    have hx : Continuous (fun z : P × ℝ => z.1.1) := continuous_fst.comp continuous_fst
    have hq : Continuous (fun z : P × ℝ => z.1.2) := continuous_snd.comp continuous_fst
    have hL (v : ℕ) (f : P × ℝ → E) (hf : Continuous f) :
        Continuous (fun z : P × ℝ => L v (f z) z.1.2) := by
      dsimp only [L]
      apply hsum
      intro a ha
      apply hsum
      intro u hu
      have hmon : Continuous (fun z : P × ℝ => yurinskiiMonomial u z.1.2) := by
        unfold yurinskiiMonomial
        apply continuous_finset_prod
        intro j hj
        have hjc : Continuous (fun z : P × ℝ => z.1.2 j) := by
          change Continuous ((fun q : E => q j) ∘ (fun z : P × ℝ => z.1.2))
          exact (continuous_apply j).comp hq
        exact hjc.pow _
      have hda : Continuous (fun z : P × ℝ => D (a.val + u) (f z)) := by
        change Continuous (D (a.val + u) ∘ f)
        exact (hD _).continuous.comp hf
      exact ((continuous_const.mul hmon).mul hda).div_const _
    have hleft := (hL 0 _ (hx.add hq)).sub (hL 0 _ hx)
    have hright := (hL b _ (hx.add (continuous_snd.smul hq))).sub (hL b _ hx)
    have hmid : Continuous (fun z : P × ℝ => ∑ v ∈ Finset.Icc 1 b, L v z.1.1 z.1.2) :=
      hsum _ _ (fun v _ => hL v _ hx)
    exact hleft.sub (hmid.add hright)
  let Z (p : P) := T ∩ {t | F p t = 0}
  have hZne (p : P) : (Z p).Nonempty := by
    obtain ⟨t, ht, he⟩ := hpath p.1 p.2
    exact ⟨t, ht, sub_eq_zero.mpr he⟩
  have hZc (p : P) : IsCompact (Z p) := by
    have hpair : Continuous (fun t : ℝ => (p, t)) := continuous_const.prodMk continuous_id
    have hc : Continuous (fun t : ℝ => F p t) := by
      change Continuous ((fun z : P × ℝ => F z.1 z.2) ∘ (fun t : ℝ => (p, t)))
      exact hF.comp hpair
    exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_eq hc continuous_const))
      (fun _ ht => ht.1)
  choose s hs using fun p => (hZc p).exists_isLeast (hZne p)
  have hm : Measurable s := by
    apply measurable_of_Iic
    intro r
    let A : Set (P × T) := {z | F z.1 z.2.val = 0} ∩ {z | z.2.val ≤ r}
    have hA : IsClosed A := by
      have hc : Continuous (fun z : P × T => z.2.val) := continuous_subtype_val.comp continuous_snd
      have hpair : Continuous (fun z : P × T => (z.1, z.2.val)) := continuous_fst.prodMk hc
      have hzero : Continuous (fun z : P × T => F z.1 z.2.val) := by
        change Continuous ((fun z : P × ℝ => F z.1 z.2) ∘ (fun z : P × T => (z.1, z.2.val)))
        exact hF.comp hpair
      exact (isClosed_eq hzero continuous_const).inter (isClosed_le hc continuous_const)
    letI : CompactSpace T := by
      exact isCompact_iff_compactSpace.mp isCompact_Icc
    have he : s ⁻¹' Set.Iic r = Prod.fst '' A := by
      ext p
      constructor
      · intro hp
        exact ⟨(p, ⟨s p, (hs p).1.1⟩), ⟨(hs p).1.2, hp⟩, rfl⟩
      · rintro ⟨⟨p', t⟩, ⟨hz, ht⟩, rfl⟩
        exact le_trans ((hs p').2 ⟨t.property, hz⟩) ht
    rw [he]
    exact (isClosedMap_fst_of_compactSpace A hA).measurableSet
  refine ⟨fun p => ⟨s p, (hs p).1.1⟩, hm.subtype_mk, ?_⟩
  intro x q
  exact sub_eq_zero.mp (hs (x, q)).1.2
  /- @proof-region region.target-node.session.76e18efffdba292b end -/

end Statlib.Imported

