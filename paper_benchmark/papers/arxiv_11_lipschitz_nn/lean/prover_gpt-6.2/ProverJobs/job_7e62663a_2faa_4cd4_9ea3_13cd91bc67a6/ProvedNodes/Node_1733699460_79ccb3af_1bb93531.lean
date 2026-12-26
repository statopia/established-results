import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_1242857417_b6b06718_6883bd90
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_2904860602_1aeff1e4_88aaf3fe
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem holder_cube_regularity_79ccb3af : ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℝ) (hB : 0 ≤ B) (f : UnitCube d → ℝ) (hf : f ∈ HolderClass d s B),
    let u : ℕ := Nat.ceil s - 1
    let beta : ℝ := s - (u : ℝ)
    let Q : Set (Fin d → ℝ) := {z | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1}
    let embed : UnitCube d → (Fin d → ℝ) := fun x j => (x j : ℝ)
    let F : (Fin d → ℝ) → ℝ := fun z =>
      letI : Decidable (∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1) :=
        Classical.propDecidable _
      if hz : ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1 then
        f (fun j => ⟨z j, hz j⟩)
      else 0
    let e : Fin d → (Fin d → ℝ) := fun j k => if k = j then 1 else 0
    let degree : (Fin d → ℕ) → ℕ := fun alpha => ∑ j : Fin d, alpha j
    1 ≤ u ∧ 0 < beta ∧ beta ≤ 1 ∧
      ContDiffOn ℝ (↑u) F Q ∧
      (∀ alpha : Fin d → ℕ, degree alpha ≤ u →
        Continuous (multiPartial alpha f) ∧
          ∀ is : Fin (degree alpha) → Fin d,
            (∀ j : Fin d, (Finset.univ.filter (fun l => is l = j)).card = alpha j) →
            ∀ x : UnitCube d,
              iteratedFDerivWithin ℝ (degree alpha) F Q (embed x) (fun l => e (is l)) =
                  multiPartial alpha f x ∧
                (embed x ∈ interior Q →
                  iteratedFDeriv ℝ (degree alpha) F (embed x) (fun l => e (is l)) =
                    multiPartial alpha f x)) ∧
      (∀ alpha : Fin d → ℕ, degree alpha = u → ∀ x y : UnitCube d,
        |multiPartial alpha f x - multiPartial alpha f y| ≤
          B * Real.rpow (cubeDist x y) beta) := by
  /- @proof-region region.target-node.session.9d484d5163c04c3d begin -/
  classical
  intro d hd s hs B hB f hf u beta Q embed F e degree
  change (∀ w : Fin d → ℕ, degree w ≤ u →
      iteratedPartialExists (partialIndices w) f ∧ ∀ x, |multiPartial w f x| ≤ B) ∧
    (∀ w : Fin d → ℕ, degree w = u → ∀ x y : UnitCube d, x ≠ y →
      |multiPartial w f x - multiPartial w f y| / Real.rpow (cubeDist x y) beta ≤ B) at hf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs1 : 1 < s := by linarith
  have hc := Nat.le_ceil s
  have hc2 : 2 ≤ Nat.ceil s := by
    by_contra hn
    have hle : Nat.ceil s ≤ 1 := by omega
    have hleR : (Nat.ceil s : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  have hu : 1 ≤ u := by dsimp [u]; omega
  have huR : (u : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    dsimp [u]
    have hc1 : 1 ≤ Nat.ceil s := by omega
    rw [Nat.cast_sub hc1]
    norm_num
  have hbeta : 0 < beta := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ s by linarith)
    dsimp [beta]
    linarith
  have hbeta1 : beta ≤ 1 := by
    dsimp [beta]
    linarith
  have htop : ∀ w : Fin d → ℕ, degree w = u → ∀ x y : UnitCube d,
      |multiPartial w f x - multiPartial w f y| ≤ B * Real.rpow (cubeDist x y) beta := by
    intro w hw x y
    by_cases hxy : x = y
    · subst y
      simp [cubeDist, Real.zero_rpow (ne_of_gt hbeta)]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      have hj' : (x j : ℝ) ≠ (y j : ℝ) := fun h => hj (Subtype.ext h)
      have hdist : 0 < cubeDist x y := by
        unfold cubeDist
        apply Real.sqrt_pos.mpr
        exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hj')).trans_le
          (Finset.single_le_sum (fun k _ => sq_nonneg ((x k : ℝ) - (y k : ℝ))) (Finset.mem_univ j))
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hdist beta)).mp (hf.2 w hw x y hxy)
  let inc (i : Fin d) (w : Fin d → ℕ) : Fin d → ℕ := fun k => w k + if k = i then 1 else 0
  have hdeg (i : Fin d) (w : Fin d → ℕ) : degree (inc i w) = degree w + 1 := by
    dsimp [degree, inc]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hfin (n : ℕ) : (List.finRange n).Pairwise (fun a b => a ≤ b) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.finRange_succ, List.pairwise_cons, List.pairwise_map]
      exact ⟨fun a _ => by change (0 : ℕ) ≤ a.val; omega, ih.imp (fun h => Fin.succ_le_succ_iff.mpr h)⟩
  have hprefix (i : Fin d) (w : Fin d → ℕ) (hw : ∀ k, k < i → w k = 0) :
      partialIndices (inc i w) = i :: partialIndices w := by
    unfold partialIndices
    suffices H : ∀ l : List (Fin d), l.Nodup → l.Pairwise (fun a b => a ≤ b) → i ∈ l →
        l.flatMap (fun k => List.replicate (inc i w k) k) =
          i :: l.flatMap (fun k => List.replicate (w k) k) by
      exact H _ (List.nodup_finRange _) (hfin _) (List.mem_finRange _)
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hn hs hi
      obtain ⟨han, hn'⟩ := List.nodup_cons.mp hn
      obtain ⟨has, hs'⟩ := List.pairwise_cons.mp hs
      by_cases hai : a = i
      · subst a
        have heq : l.flatMap (fun k => List.replicate (inc i w k) k) =
            l.flatMap (fun k => List.replicate (w k) k) := by
          apply List.flatMap_congr
          intro k hk
          have hki : k ≠ i := fun h => han (h ▸ hk)
          simp [inc, hki]
        simp [List.flatMap_cons, inc, List.replicate_succ, heq]
      · have hil : i ∈ l := by simpa [Ne.symm hai] using hi
        have hwi := hw a (lt_of_le_of_ne (has i hil) hai)
        simp [List.flatMap_cons, inc, hai, hwi, ih hn' hs' hil]
  have hpred (w : Fin d → ℕ) (hw : w ≠ 0) :
      ∃ i v, w = inc i v ∧ ∀ k, k < i → v k = 0 := by
    let S := Finset.univ.filter (fun k : Fin d => w k ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
      exact ⟨k, by simpa [S] using hk⟩
    let i := S.min' hS
    have hi : w i ≠ 0 := by simpa [S] using Finset.min'_mem S hS
    let v : Fin d → ℕ := fun k => w k - if k = i then 1 else 0
    refine ⟨i, v, ?_, ?_⟩
    · funext k
      by_cases hk : k = i
      · subst k
        have hh : w i = w i - 1 + 1 := by omega
        simpa [inc, v] using hh
      · simp [inc, v, hk]
    · intro k hk
      have hki : k ≠ i := ne_of_lt hk
      have hvk : w k = 0 := by
        by_contra hn
        have hmem : k ∈ S := by simp [S, hn]
        exact (not_le_of_gt hk) (Finset.min'_le S k hmem)
      simp [v, hki, hvk]
  have hzero : multiPartial (0 : Fin d → ℕ) f = f := by
    have hn : partialIndices (0 : Fin d → ℕ) = [] := by
      unfold partialIndices
      exact List.flatMap_eq_nil_iff.mpr (by simp)
    unfold multiPartial
    rw [hn]
    rfl
  let I := Set.Icc (0 : ℝ) 1
  have hslice (g : UnitCube d → ℝ) (i : Fin d) (x : UnitCube d) (t : I) :
      coordSlice g i (Function.update x i t) = coordSlice g i x := by
    funext z
    by_cases hz : z ∈ I
    · simp [coordSlice, I]
    · have hz' : z ∉ Set.Icc (0 : ℝ) 1 := hz
      simp [coordSlice, hz']
  have hord (i : Fin d) (w : Fin d → ℕ) (hw : ∀ k, k < i → w k = 0)
      (hwu : degree (inc i w) ≤ u) (x : UnitCube d) (t : I) :
      HasDerivWithinAt (coordSlice (multiPartial w f) i x)
        (multiPartial (inc i w) f (Function.update x i t)) I (t : ℝ) := by
    have hlist := hprefix i w hw
    have h := (hf.1 (inc i w) hwu).1
    rw [hlist] at h
    have he := h.2 (Function.update x i t)
    change DifferentiableWithinAt ℝ (coordSlice (multiPartial w f) i (Function.update x i t))
      I ((Function.update x i t i : I) : ℝ) at he
    have hh := he.hasDerivWithinAt
    have hval : multiPartial (inc i w) f (Function.update x i t) =
        derivWithin (coordSlice (multiPartial w f) i (Function.update x i t)) I
          ((Function.update x i t i : I) : ℝ) := by
      unfold multiPartial
      rw [hlist]
      rfl
    rw [← hval, hslice, Function.update_self] at hh
    exact hh
  have hmvt (g g' : ℝ → ℝ) (hg : ∀ t ∈ I, HasDerivWithinAt g (g' t) I t)
      (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
      ∃ c ∈ Set.Ioo a b, g b - g a = g' c * (b - a) := by
    have hsub : Set.Icc a b ⊆ I := Set.Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun t ht => ((hg t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht => ((hg t (hsub (Set.Ioo_subset_Icc_self ht))).mono
        (Set.Ioo_subset_Icc_self.trans hsub)).hasDerivAt (Ioo_mem_nhds ht.1 ht.2))
    exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr hab.ne.symm)).mp heq).symm⟩
  have hline (g g' : UnitCube d → ℝ) (i : Fin d) (x : UnitCube d)
      (hg : ∀ t : I, HasDerivWithinAt (coordSlice g i x) (g' (Function.update x i t)) I (t : ℝ))
      (a b : I) (hab : (a : ℝ) < b) :
      ∃ c : I, (a : ℝ) < c ∧ (c : ℝ) < b ∧
        g (Function.update x i b) - g (Function.update x i a) =
          g' (Function.update x i c) * ((b : ℝ) - a) := by
    have hslope : ∀ t ∈ I, HasDerivWithinAt (coordSlice g i x) (coordSlice g' i x t) I t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
      simpa [coordSlice, ht'] using hg ⟨t, ht⟩
    obtain ⟨c, hc, heq⟩ := hmvt _ _ hslope a b a.property b.property hab
    have hci : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨a.property.1.trans hc.1.le, hc.2.le.trans b.property.2⟩
    exact ⟨⟨c, hci⟩, hc.1, hc.2, by
      simpa [coordSlice, a.property, b.property, hci] using heq⟩
  have hlip (g g' : UnitCube d → ℝ) (i : Fin d) (x : UnitCube d)
      (hg : ∀ t : I, HasDerivWithinAt (coordSlice g i x) (g' (Function.update x i t)) I (t : ℝ))
      (hg' : ∀ y, |g' y| ≤ B) (a b : I) :
      |g (Function.update x i b) - g (Function.update x i a)| ≤ B * |(b : ℝ) - a| := by
    have H : ∀ p q : I, (p : ℝ) < q →
        |g (Function.update x i q) - g (Function.update x i p)| ≤ B * |(q : ℝ) - p| := by
      intro p q hpq
      obtain ⟨c, _, _, heq⟩ := hline g g' i x hg p q hpq
      rw [heq, abs_mul]
      gcongr
      exact hg' _
    rcases lt_trichotomy (a : ℝ) (b : ℝ) with h | h | h
    · exact H a b h
    · have he : a = b := Subtype.ext h
      subst b
      simp
    · rw [abs_sub_comm (g (Function.update x i b)), abs_sub_comm (b : ℝ)]
      exact H b a h
  have hcoord (i : Fin d) : Continuous (fun x : UnitCube d => (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hdom (g : UnitCube d → ℝ)
      (H : UnitCube d → UnitCube d → ℝ) (hH : ∀ x, Continuous (H x))
      (hH0 : ∀ x, H x x = 0) (hg : ∀ x y, |g y - g x| ≤ H x y) : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff.mpr
    intro eps heps
    obtain ⟨δ, hδ, hlim⟩ := Metric.continuousAt_iff.mp (hH x).continuousAt eps heps
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h := hlim hy
    rw [Real.dist_eq, hH0, sub_zero] at h
    rw [Real.dist_eq]
    exact (hg x y).trans_lt ((le_abs_self _).trans_lt h)
  have htopcont (w : Fin d → ℕ) (hw : degree w = u) : Continuous (multiPartial w f) := by
    apply hdom _ (fun x y => B * Real.rpow (cubeDist y x) beta)
    · intro x
      have hcub : Continuous (fun y => cubeDist y x) := by
        unfold cubeDist
        apply Continuous.sqrt
        have hh (j : Fin d) : Continuous (fun y : UnitCube d => ((y j : ℝ) - (x j : ℝ)) ^ (2 : ℕ)) :=
          ((hcoord j).sub continuous_const).pow _
        fun_prop
      exact continuous_const.mul (hcub.rpow_const (fun _ => Or.inr hbeta.le))
    · intro x
      simp [cubeDist, Real.zero_rpow (ne_of_gt hbeta)]
    · intro x y
      exact htop w hw y x
  have hbase : Continuous f := by
    have hstep (i : Fin d) (x : UnitCube d) (b : I) :
        |f (Function.update x i b) - f x| ≤ B * |(b : ℝ) - (x i : ℝ)| := by
      have hdu : degree (inc i 0) ≤ u := by simpa [hdeg, degree] using hu
      have h := hlip f (multiPartial (inc i 0) f) i x
        (fun t => by simpa only [hzero] using hord i 0 (by simp) hdu x t)
        (hf.1 _ hdu).2 (x i) b
      simpa [Function.update_eq_self] using h
    apply hdom f (fun x y => ∑ j : Fin d, B * |(y j : ℝ) - (x j : ℝ)|)
    · intro x
      have hh (j : Fin d) : Continuous (fun y : UnitCube d => B * |(y j : ℝ) - (x j : ℝ)|) :=
        continuous_const.mul (((hcoord j).sub continuous_const).abs)
      fun_prop
    · intro x
      simp
    · intro x y
      let z (S : Finset (Fin d)) : UnitCube d := fun j => if j ∈ S then y j else x j
      have H (S : Finset (Fin d)) :
          |f (z S) - f x| ≤ ∑ j ∈ S, B * |(y j : ℝ) - (x j : ℝ)| := by
        induction S using Finset.induction_on with
        | empty => simp [z]
        | insert i S hi ih =>
          have hz : z (insert i S) = Function.update (z S) i (y i) := by
            funext j
            by_cases hj : j = i
            · subst j
              simp [z]
            · simp [z, hj, Function.update_of_ne, Finset.mem_insert]
          have h := hstep i (z S) (y i)
          have hzi : z S i = x i := by simp [z, hi]
          rw [hzi, ← hz] at h
          rw [Finset.sum_insert hi]
          calc
            |f (z (insert i S)) - f x| = |(f (z (insert i S)) - f (z S)) + (f (z S) - f x)| := by ring_nf
            _ ≤ |f (z (insert i S)) - f (z S)| + |f (z S) - f x| := abs_add_le _ _
            _ ≤ _ := add_le_add h ih
      simpa [z] using H Finset.univ
  have hup (i : Fin d) (a : UnitCube d → I) (ha : Continuous a) :
      Continuous (fun x : UnitCube d => Function.update x i (a x)) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using ha
    · simpa only [Function.update_of_ne h] using (continuous_apply j : Continuous (fun x : UnitCube d => x j))
  have hcontinuous (w : Fin d → ℕ) (hw : degree w ≤ u) : Continuous (multiPartial w f) := by
    induction hn : degree w using Nat.strong_induction_on generalizing w with
    | h n ih =>
      by_cases hwu : degree w = u
      · exact htopcont w hwu
      by_cases hw0 : w = 0
      · subst w
        simpa only [hzero] using hbase
      obtain ⟨i, v, rfl, hv⟩ := hpred w hw0
      have hvlt : degree v < n := by rw [← hn, hdeg]; omega
      have hvu : degree v ≤ u := by have he := hdeg i v; omega
      have hvc := ih (degree v) hvlt v hvu rfl
      have hwlow : degree (inc i v) < u := by omega
      have hnext : degree (inc i (inc i v)) ≤ u := by rw [hdeg]; omega
      have hv' : ∀ k, k < i → inc i v k = 0 := by
        intro k hk
        simp [inc, ne_of_lt hk, hv k hk]
      apply continuous_of_uniform_approx_of_continuous
      intro S hS
      obtain ⟨eps, heps, hS⟩ := Metric.mem_uniformity_dist.mp hS
      let h := eps / (2 * (1 + B + eps))
      have hden : 0 < 2 * (1 + B + eps) := by linarith
      have hh : 0 < h := div_pos heps hden
      have hh1 : h ≤ 1 := by
        dsimp [h]
        apply (div_le_iff₀ hden).mpr
        linarith
      have hBh : B * h < eps := by
        dsimp [h]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ hden).mpr
        nlinarith [mul_nonneg hB heps.le, sq_nonneg eps]
      let a (x : UnitCube d) : I := ⟨(1-h) * (x i : ℝ), by
        have hx := (x i).property
        exact ⟨mul_nonneg (by linarith) hx.1,
          (mul_le_mul_of_nonneg_left hx.2 (by linarith)).trans (by nlinarith)⟩⟩
      let b (x : UnitCube d) : I := ⟨(1-h) * (x i : ℝ) + h, by
        have hx := (x i).property
        have hl := mul_nonneg (show 0 ≤ 1-h by linarith) hx.1
        have hr := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 1-h by linarith)
        exact ⟨by linarith, by linarith⟩⟩
      have ha : Continuous a := by
        exact ((continuous_const.sub continuous_const).mul (hcoord i)).subtype_mk _
      have hb : Continuous b := by
        exact (((continuous_const.sub continuous_const).mul (hcoord i)).add continuous_const).subtype_mk _
      let G (x : UnitCube d) :=
        (multiPartial v f (Function.update x i (b x)) - multiPartial v f (Function.update x i (a x))) / h
      refine ⟨G, (((hvc.comp (hup i b hb)).sub (hvc.comp (hup i a ha))).div_const h), fun x => hS ?_⟩
      have hab : (a x : ℝ) < b x := by dsimp [a, b]; linarith
      obtain ⟨c, hca, hcb, heq⟩ := hline (multiPartial v f) (multiPartial (inc i v) f) i x
        (hord i v hv hw x) (a x) (b x) hab
      have hdist : (b x : ℝ) - a x = h := by dsimp [a,b]; ring
      have hGeq : G x = multiPartial (inc i v) f (Function.update x i c) := by
        dsimp [G]
        rw [heq, hdist]
        field_simp
      have hc : |(c : ℝ) - (x i : ℝ)| ≤ h := by
        have hx := (x i).property
        have hn := mul_nonneg hh.le hx.1
        have hm := mul_le_mul_of_nonneg_left hx.2 hh.le
        dsimp [a,b] at hca hcb
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hl := hlip (multiPartial (inc i v) f) (multiPartial (inc i (inc i v)) f) i x
        (hord i (inc i v) hv' hnext x) (hf.1 _ hnext).2 (x i) c
      rw [Function.update_eq_self] at hl
      rw [Real.dist_eq, hGeq, abs_sub_comm]
      exact (hl.trans (mul_le_mul_of_nonneg_left hc hB)).trans_lt hBh
  have hall (w : Fin d → ℕ) (hw : degree w < u) (j : Fin d) (x : UnitCube d) (t : I) :
      HasDerivWithinAt (coordSlice (multiPartial w f) j x)
        (multiPartial (inc j w) f (Function.update x j t)) I (t : ℝ) := by
    induction hn : degree w using Nat.strong_induction_on generalizing w j x t with
    | h n ih =>
      have hjw : degree (inc j w) ≤ u := by rw [hdeg]; omega
      by_cases hw0 : w = 0
      · subst w
        exact hord j 0 (by simp) hjw x t
      obtain ⟨i, v, rfl, hv⟩ := hpred w hw0
      by_cases hji : j ≤ i
      · exact hord j (inc i v) (fun k hk => by
          have hki : k < i := hk.trans_le hji
          simp [inc, ne_of_lt hki, hv k hki]) hjw x t
      have hij : i < j := lt_of_not_ge hji
      have hsiv : ∀ k, k < i → inc j v k = 0 := by
        intro k hk
        simp [inc, ne_of_lt (hk.trans hij), hv k hk]
      have hcomm : inc i (inc j v) = inc j (inc i v) := by
        funext k
        simp only [inc]
        omega
      have hnv : degree v < n := by rw [← hn, hdeg]; omega
      have hvu : degree v < u := by have he := hdeg i v; omega
      have hwi : degree (inc i v) ≤ u := hw.le
      have hwij : degree (inc i (inc j v)) ≤ u := hcomm ▸ hjw
      let box (a b : I) := Function.update (Function.update x j b) i a
      let R (w : Fin d → ℕ) (p : ℝ × ℝ) :=
        if hp : p ∈ Set.prod I I then multiPartial w f (box ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩) else 0
      have hR (w : Fin d → ℕ) (a b : I) : R w (a,b) = multiPartial w f (box a b) := by
        have hb : ((a : ℝ), (b : ℝ)) ∈ Set.prod I I := ⟨a.property, b.property⟩
        simp [R, hb]
      have hfirst (w : Fin d → ℕ) (a b : I)
          (H : HasDerivWithinAt (coordSlice (multiPartial w f) i (Function.update x j b))
            (multiPartial (inc i w) f (box a b)) I (a : ℝ)) :
          HasDerivWithinAt (fun z => R w (z,b)) (R (inc i w) (a,b)) I (a : ℝ) := by
        rw [hR]
        apply H.congr_of_mem _ a.property
        intro z hz
        have h := hR w ⟨z,hz⟩ b
        simpa [coordSlice, box, show z ∈ Set.Icc (0 : ℝ) 1 from hz] using h
      have hsecond (w : Fin d → ℕ) (a b : I)
          (H : HasDerivWithinAt (coordSlice (multiPartial w f) j (Function.update x i a))
            (multiPartial (inc j w) f (Function.update (Function.update x i a) j b)) I (b : ℝ)) :
          HasDerivWithinAt (fun z => R w (a,z)) (R (inc j w) (a,b)) I (b : ℝ) := by
        rw [hR, show box a b = Function.update (Function.update x i a) j b from
          Function.update_comm (ne_of_gt hij) _ _ _]
        apply H.congr_of_mem _ b.property
        intro z hz
        have h := hR w a ⟨z,hz⟩
        simpa [coordSlice, box, Function.update_comm (ne_of_gt hij),
          show z ∈ Set.Icc (0 : ℝ) 1 from hz] using h
      have hRC : ContinuousOn (R (inc j (inc i v))) (Set.prod I I) := by
        apply continuousOn_iff_continuous_restrict.mpr
        let M (p : Set.prod I I) : UnitCube d := box ⟨p.val.1,p.property.1⟩ ⟨p.val.2,p.property.2⟩
        have hM : Continuous M := by
          apply continuous_pi
          intro k
          by_cases hki : k = i
          · subst k
            simpa [M, box] using (continuous_fst.comp continuous_subtype_val).subtype_mk
              (fun p : Set.prod I I => p.property.1)
          by_cases hkj : k = j
          · subst k
            simpa [M, box, Function.update_of_ne hki] using
              (continuous_snd.comp continuous_subtype_val).subtype_mk
                (fun p : Set.prod I I => p.property.2)
          · simpa [M, box, Function.update_of_ne hki, Function.update_of_ne hkj] using
              (continuous_const : Continuous (fun _ : Set.prod I I => x k))
        apply ((hcontinuous _ hjw).comp hM).congr
        intro p
        exact (hR _ ⟨p.val.1,p.property.1⟩ ⟨p.val.2,p.property.2⟩).symm
      have H := interval_rectangle_derivative_transfer_b6b06718
        (R v) (R (inc i v)) (R (inc j v)) (R (inc j (inc i v)))
        (fun a b ha hb => hfirst v ⟨a,ha⟩ ⟨b,hb⟩ (hord i v hv hwi _ _))
        (fun a b ha hb => hsecond v ⟨a,ha⟩ ⟨b,hb⟩ (ih (degree v) hnv v hvu j _ _ rfl))
        (fun a b ha hb => by
          rw [← hcomm]
          exact hfirst (inc j v) ⟨a,ha⟩ ⟨b,hb⟩ (hord i (inc j v) hsiv hwij _ _))
        hRC (x i) t (x i).property t.property
      have hbox (b : I) : box (x i) b = Function.update x j b := by
        dsimp [box]
        rw [Function.update_comm (ne_of_gt hij), Function.update_eq_self]
      change HasDerivWithinAt (fun z => R (inc i v) (x i,z))
        (R (inc j (inc i v)) ((x i : ℝ), (t : ℝ))) I (t : ℝ) at H
      rw [hR, hbox] at H
      apply H.congr_of_mem _ t.property
      intro z hz
      have h := hR (inc i v) (x i) ⟨z,hz⟩
      simpa [hbox, coordSlice, show z ∈ Set.Icc (0 : ℝ) 1 from hz] using h.symm
  let E := Fin d → ℝ
  let lift (w : Fin d → ℕ) (z : E) : ℝ :=
    if hz : z ∈ Q then multiPartial w f (fun j => ⟨z j, hz j⟩) else 0
  have hlift (w : Fin d → ℕ) (z : E) (hz : z ∈ Q) :
      lift w z = multiPartial w f (fun j => ⟨z j, hz j⟩) := by simp [lift, hz]
  have hemb (x : UnitCube d) : embed x ∈ Q := fun j => (x j).property
  have hlift0 : lift 0 = F := by
    funext z
    change (if hz : z ∈ Q then multiPartial 0 f (fun j => ⟨z j, hz j⟩) else 0) = F z
    rw [hzero]
    by_cases hz : z ∈ Q
    · have hz' : ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1 := hz
      dsimp only [F]
      rw [dif_pos hz, dif_pos hz']
    · have hz' : ¬ ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1 := hz
      dsimp only [F]
      rw [dif_neg hz, dif_neg hz']
  have hliftC (w : Fin d → ℕ) (hw : degree w ≤ u) : ContinuousOn (lift w) Q := by
    apply continuousOn_iff_continuous_restrict.mpr
    let unembed (z : Q) : UnitCube d := fun j => ⟨z.val j, z.property j⟩
    have hc : Continuous unembed := continuous_pi (fun j =>
      ((continuous_apply j).comp continuous_subtype_val).subtype_mk (fun z : Q => z.property j))
    exact ((hcontinuous w hw).comp hc).congr (fun z => (hlift w z.val z.property).symm)
  let L (w : Fin d → ℕ) (z : E) : E →L[ℝ] ℝ :=
    ∑ j : Fin d, lift (inc j w) z • (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
  have hliftD (w : Fin d → ℕ) (hw : degree w < u) (z : E) (hz : z ∈ Q) :
      HasFDerivWithinAt (lift w) (L w z) Q z ∧ ∀ j, L w z (e j) = lift (inc j w) z := by
    have H := cube_frechet_from_coordinate_slopes_1aeff1e4 d (lift w) (fun j => lift (inc j w))
      (fun j => hliftC _ (by rw [hdeg]; omega))
      (fun y hy j => by
        let x : UnitCube d := fun k => ⟨y k, hy k⟩
        have hh := hall w hw j x (x j)
        rw [Function.update_eq_self] at hh
        change HasDerivWithinAt (fun t => lift w (Function.update y j t)) (lift (inc j w) y) I (y j)
        rw [hlift _ y hy]
        apply hh.congr_of_mem _ (hy j)
        intro t ht
        have Ht : Function.update y j t ∈ Q := by
          intro k
          by_cases hk : k = j
          · subst k; simpa using ht
          · simpa [Function.update_of_ne hk] using hy k
        rw [hlift _ _ Ht]
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
        simp only [coordSlice, dif_pos ht']
        congr 1
        funext k
        apply Subtype.ext
        by_cases hk : k = j
        · subst k; simp
        · simp [Function.update_of_ne hk, x]) z hz
    refine ⟨H.1, fun j => ?_⟩
    have he : e j = Pi.single j (1 : ℝ) := by
      funext k
      by_cases hk : k = j <;> simp [e, hk, Pi.single, Function.update]
    rw [he]
    exact H.2 j
  have hQpi : Q = (Set.univ : Set (Fin d)).pi (fun _ => I) := by
    ext z
    rw [Set.mem_pi]
    exact ⟨fun h j _ => h j, fun h j => h j (Set.mem_univ _)⟩
  have hQdiff : UniqueDiffOn ℝ Q := by
    rw [hQpi]
    apply uniqueDiffOn_convex (convex_pi (fun _ _ => convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
    rw [interior_pi_set Set.finite_univ]
    refine ⟨fun _ => (1/2 : ℝ), Set.mem_pi.mpr (fun _ _ => ?_)⟩
    dsimp [I]
    rw [interior_Icc]
    constructor <;> norm_num
  let count (n : ℕ) (a : Fin n → Fin d) : Fin d → ℕ :=
    fun j => (Finset.univ.filter (fun l => a l = j)).card
  have hcountsum (n : ℕ) (a : Fin n → Fin d) (j : Fin d) :
      count n a j = ∑ l : Fin n, if a l = j then 1 else 0 := by
    dsimp [count]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcount0 (a : Fin 0 → Fin d) : count 0 a = 0 := by
    funext j
    simp [hcountsum]
  have hcountS (n : ℕ) (a : Fin (n+1) → Fin d) : count (n+1) a = inc (a 0) (count n (Fin.tail a)) := by
    funext j
    rw [hcountsum, Fin.sum_univ_succ]
    have H := hcountsum n (Fin.tail a) j
    change count n (Fin.tail a) j = ∑ l : Fin n, if a l.succ = j then 1 else 0 at H
    rw [← H]
    by_cases hj : j = a 0 <;> simp [inc, hj, eq_comm, Nat.add_comm]
  have hcountdeg (n : ℕ) (a : Fin n → Fin d) : degree (count n a) = n := by
    induction n with
    | zero => simp [hcount0, degree]
    | succ n ih => rw [hcountS, hdeg, ih]
  let M (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
  let basisM (n : ℕ) (a : Fin n → Fin d) : M n :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      (fun l => ContinuousLinearMap.proj (a l))
  have hbasis (n : ℕ) (a : Fin n → Fin d) (m : Fin n → E) :
      basisM n a m = ∏ l : Fin n, m l (a l) := by
    dsimp only [basisM]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply]
    rfl
  have hbasisE (n : ℕ) (a b : Fin n → Fin d) :
      basisM n a (fun l => e (b l)) = if a = b then 1 else 0 := by
    rw [hbasis]
    by_cases h : a = b
    · subst b; simp [e]
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp [e, hl]
  let D (n : ℕ) (z : E) : M n := ∑ a : Fin n → Fin d, lift (count n a) z • basisM n a
  have hDE (n : ℕ) (z : E) (a : Fin n → Fin d) :
      D n z (fun l => e (a l)) = lift (count n a) z := by
    dsimp [D]
    rw [ContinuousMultilinearMap.sum_apply]
    rw [Finset.sum_eq_single a]
    · rw [ContinuousMultilinearMap.smul_apply, hbasisE, if_pos rfl]
      exact mul_one _
    · intro b _ hb
      rw [ContinuousMultilinearMap.smul_apply, hbasisE, if_neg hb]
      exact mul_zero _
    · simp
  have hMext (n : ℕ) (A C : M n) (h : ∀ a : Fin n → Fin d,
      A (fun l => e (a l)) = C (fun l => e (a l))) : A = C := by
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : (fun l => ∑ j : Fin d, m l j • e j) = m := by
      funext l k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · change m l k * e k k = m l k
        simp [e]
      · intro j _ hj
        change m l j * e j k = 0
        simp [e, Ne.symm hj]
      · simp
    rw [← hm, A.map_sum, C.map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [A.map_smul_univ, C.map_smul_univ, h]
  have hDC (n : ℕ) (hn : n ≤ u) : ContinuousOn (D n) Q := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h (a : Fin n → Fin d) : Continuous (fun z : Q => lift (count n a) z.val) :=
      continuousOn_iff_continuous_restrict.mp (hliftC _ (by rwa [hcountdeg]))
    have hc (a : Fin n → Fin d) : Continuous (fun z : Q => lift (count n a) z.val • basisM n a) :=
      (h a).smul continuous_const
    change Continuous (fun z : Q => ∑ a : Fin n → Fin d, lift (count n a) z.val • basisM n a)
    fun_prop
  let DL (n : ℕ) (z : E) : E →L[ℝ] M n :=
    ∑ a : Fin n → Fin d, (L (count n a) z).smulRight (basisM n a)
  have hDD (n : ℕ) (hn : n < u) (z : E) (hz : z ∈ Q) : HasFDerivWithinAt (D n) (DL n z) Q z := by
    have H (a : Fin n → Fin d) : HasFDerivWithinAt (fun y => lift (count n a) y • basisM n a)
        ((L (count n a) z).smulRight (basisM n a)) Q z :=
      ((hliftD (count n a) (by rwa [hcountdeg]) z hz).1).smul_const (basisM n a)
    have Hsum := HasFDerivWithinAt.sum (u := Finset.univ) (fun a _ => H a)
    have heq : D n = ∑ a : Fin n → Fin d, (fun y => lift (count n a) y • basisM n a) := by
      funext y
      rw [Finset.sum_apply]
    rw [heq]
    exact Hsum
  have hDLE (n : ℕ) (hn : n < u) (z : E) (hz : z ∈ Q) (j : Fin d) (a : Fin n → Fin d) :
      (DL n z (e j)) (fun l => e (a l)) = lift (inc j (count n a)) z := by
    dsimp only [DL]
    rw [ContinuousLinearMap.sum_apply, ContinuousMultilinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [ContinuousLinearMap.smulRight_apply, ContinuousMultilinearMap.smul_apply, hbasisE, if_pos rfl,
        (hliftD _ (by rwa [hcountdeg]) z hz).2]
      exact mul_one _
    · intro b _ hb
      rw [ContinuousLinearMap.smulRight_apply, ContinuousMultilinearMap.smul_apply, hbasisE, if_neg hb]
      exact mul_zero _
    · simp
  have hiter (n : ℕ) (hn : n ≤ u) (z : E) (hz : z ∈ Q) :
      iteratedFDerivWithin ℝ n F Q z = D n z := by
    induction n generalizing z with
    | zero =>
      apply hMext 0
      intro a
      rw [iteratedFDerivWithin_zero_apply, hDE, hcount0, hlift0]
    | succ n ih =>
      have hnu : n < u := by omega
      have H := (hDD n hnu z hz).congr (fun y hy => ih hnu.le y hy) (ih hnu.le z hz)
      have hfder := H.fderivWithin (hQdiff.uniqueDiffWithinAt hz)
      apply hMext (n+1)
      intro a
      rw [iteratedFDerivWithin_succ_apply_left, hfder, hDE, hcountS]
      change (DL n z (e (a 0))) (fun l => e (Fin.tail a l)) = _
      exact hDLE n hnu z hz (a 0) (Fin.tail a)
  have hCD : ContDiffOn ℝ (↑u) F Q := by
    apply (contDiffOn_iff_continuousOn_differentiableOn hQdiff).mpr
    constructor
    · intro n hn
      have hnu : n ≤ u := by exact_mod_cast hn
      exact (hDC n hnu).congr (hiter n hnu)
    · intro n hn
      have hnu : n < u := by exact_mod_cast hn
      have H : DifferentiableOn ℝ (D n) Q := fun z hz => (hDD n hnu z hz).differentiableWithinAt
      exact H.congr (hiter n hnu.le)
  refine ⟨hu, hbeta, hbeta1, hCD, ?_, htop⟩
  intro w hw
  refine ⟨hcontinuous w hw, ?_⟩
  intro a ha x
  have hwa : count (degree w) a = w := funext ha
  have hwithin : iteratedFDerivWithin ℝ (degree w) F Q (embed x) (fun l => e (a l)) = multiPartial w f x := by
    rw [hiter _ hw _ (hemb x), hDE, hwa, hlift _ _ (hemb x)]
  refine ⟨hwithin, fun hx => ?_⟩
  have H := (hCD.contDiffAt (mem_interior_iff_mem_nhds.mp hx)).of_le
    (show (↑(degree w) : WithTop ℕ∞) ≤ ↑u by exact_mod_cast hw)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hQdiff H (hemb x)]
  exact hwithin
  /- @proof-region region.target-node.session.9d484d5163c04c3d end -/

end Statlib.Imported
