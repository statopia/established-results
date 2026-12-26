import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_compact_convex_minimax_c672a638 : ∀ (d : ℕ) (m : ℕ) (hm : 0 < m)
    (C : Set (Fin m → Vec d))
    (hC_nonempty : C.Nonempty)
    (hC_compact : IsCompact C)
    (hC_convex : Convex ℝ C)
    (z : Fin m → Vec d) (c : Fin m → ℝ),
    (sInf { y : ℝ | ∃ a ∈ C, y = ⨆ i : Fin m, (c i - eucDot (a i) (z i)) } =
      sSup { r : ℝ |
        ∃ lam : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ lam i) ∧
          (∑ i : Fin m, lam i) = 1 ∧
          r = sInf { t : ℝ |
            ∃ a ∈ C,
              t = ∑ i : Fin m, lam i * (c i - eucDot (a i) (z i)) } }) ∧
    (∃ a0 ∈ C,
      ∀ a ∈ C,
        (⨆ i : Fin m, (c i - eucDot (a0 i) (z i))) ≤
          ⨆ i : Fin m, (c i - eucDot (a i) (z i))) ∧
    (∃ lam0 : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam0 i) ∧
      (∑ i : Fin m, lam0 i) = 1 ∧
      ∀ lam : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ lam i) →
        (∑ i : Fin m, lam i) = 1 →
          sInf { t : ℝ |
            ∃ a ∈ C,
              t = ∑ i : Fin m, lam i * (c i - eucDot (a i) (z i)) } ≤
          sInf { t : ℝ |
            ∃ a ∈ C,
              t = ∑ i : Fin m, lam0 i * (c i - eucDot (a i) (z i)) }) := by
  /- @proof-region region.target-node.session.99c5533ede0167c0 begin -/
  intro d m hm C hC_nonempty hC_compact hC_convex z c
  let F : Fin m → (Fin m → Vec d) → ℝ := fun i a => c i - eucDot (a i) (z i)
  let g : (Fin m → Vec d) → ℝ := fun a => ⨆ i : Fin m, F i a
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hF_cont : ∀ i : Fin m, Continuous (F i) := by
    intro i
    dsimp [F, eucDot]
    fun_prop
  have hg_cont : Continuous g := by
    have h := Continuous.finset_sup' (s := (Finset.univ : Finset (Fin m)))
      (f := fun i (a : Fin m → Vec d) => F i a) hm_ne (fun i _ => hF_cont i)
    convert h using 1
    ext a
    simp only [g, Finset.sup'_apply]
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hbdd : BddAbove (Set.range fun i : Fin m => F i a) :=
      (Set.finite_range (fun i : Fin m => F i a)).bddAbove
    apply le_antisymm
    · exact ciSup_le (fun i => Finset.le_sup' (fun i => F i a) (Finset.mem_univ i))
    · exact Finset.sup'_le hm_ne (fun i => F i a)
        (fun i _ => le_ciSup hbdd i)
  let w : (Fin m → ℝ) → (Fin m → Vec d) → ℝ := fun lam a => ∑ i : Fin m, lam i * F i a
  let val : (Fin m → ℝ) → Set ℝ := fun lam => {t : ℝ | ∃ a ∈ C, t = w lam a}
  let phi : (Fin m → ℝ) → ℝ := fun lam => sInf (val lam)
  have hw_cont_a : ∀ lam : Fin m → ℝ, Continuous (fun a : Fin m → Vec d => w lam a) := by
    intro lam
    dsimp [w]
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hF_cont i))
  have hval_nonempty : ∀ lam : Fin m → ℝ, (val lam).Nonempty := by
    intro lam
    rcases hC_nonempty with ⟨a, ha⟩
    exact ⟨w lam a, a, ha, rfl⟩
  have hval_bddBelow : ∀ lam : Fin m → ℝ, BddBelow (val lam) := by
    intro lam
    obtain ⟨amin, haminC, hamin⟩ :=
      hC_compact.exists_isMinOn hC_nonempty (hw_cont_a lam).continuousOn
    refine ⟨w lam amin, ?_⟩
    rintro t ⟨a, haC, rfl⟩
    exact hamin haC
  have hphi_le : ∀ (lam : Fin m → ℝ) (a : Fin m → Vec d), a ∈ C → phi lam ≤ w lam a := by
    intro lam a haC
    exact csInf_le (hval_bddBelow lam) ⟨a, haC, rfl⟩
  have hphi_usc : UpperSemicontinuousOn phi (stdSimplex ℝ (Fin m)) := by
    rw [upperSemicontinuousOn_iff]
    intro lam0 hlam0
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    have hex : ∃ u ∈ val lam0, u < y := by
      by_contra hnone
      push_neg at hnone
      have hlb : y ≤ sInf (val lam0) :=
        le_csInf (hval_nonempty lam0) (fun u hu => hnone u hu)
      exact (not_le_of_gt hy) hlb
    rcases hex with ⟨u, hu, huly⟩
    rcases hu with ⟨a, haC, rfl⟩
    have hcont_lam : Continuous (fun lam : Fin m → ℝ => w lam a) := by
      dsimp [w]
      exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
    have hev : ∀ᶠ lam in nhds lam0, phi lam < y :=
      (hcont_lam.continuousAt.eventually (isOpen_Iio.mem_nhds huly)).mono (by
        intro lam hlam
        exact lt_of_le_of_lt (hphi_le lam a haC) hlam)
    exact hev.filter_mono nhdsWithin_le_nhds
  have hS_nonempty : (stdSimplex ℝ (Fin m)).Nonempty := by
    classical
    refine ⟨fun i => if i = ⟨0, hm⟩ then (1 : ℝ) else 0, ?_, ?_⟩
    · intro i
      dsimp
      by_cases hi : i = (⟨0, hm⟩ : Fin m)
      · simp [hi]
      · simp [hi]
    · rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact (h (Finset.mem_univ _)).elim
  obtain ⟨amin, haminC, hamin⟩ :=
    hC_compact.exists_isMinOn hC_nonempty hg_cont.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · let Y : Set ℝ := {y : ℝ | ∃ a ∈ C, y = g a}
    let R : Set ℝ := {r : ℝ | ∃ lam : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧ (∑ i : Fin m, lam i) = 1 ∧ r = phi lam}
    change sInf Y = sSup R
    let alpha : ℝ := sInf Y
    let beta : ℝ := sSup R
    change alpha = beta
    have hY_ne : Y.Nonempty := by
      rcases hC_nonempty with ⟨a, haC⟩
      exact ⟨g a, a, haC, rfl⟩
    have hY_bddBelow : BddBelow Y := by
      refine ⟨g amin, ?_⟩
      rintro y ⟨a, haC, rfl⟩
      exact hamin haC
    have hR_ne : R.Nonempty := by
      rcases hS_nonempty with ⟨lam, hlamS⟩
      exact ⟨phi lam, lam, hlamS.1, hlamS.2, rfl⟩
    have hweak : ∀ r ∈ R, r ≤ alpha := by
      intro r hr
      rcases hr with ⟨lam, hlam_nonneg, hlam_sum, rfl⟩
      apply le_csInf hY_ne
      rintro y ⟨a, haC, rfl⟩
      have hbdd : BddAbove (Set.range fun i : Fin m => F i a) :=
        (Set.finite_range (fun i : Fin m => F i a)).bddAbove
      have hFi : ∀ i : Fin m, F i a ≤ g a := fun i => le_ciSup hbdd i
      have hw_le_g : w lam a ≤ g a := by
        calc
          w lam a = ∑ i : Fin m, lam i * F i a := rfl
          _ ≤ ∑ i : Fin m, lam i * g a :=
            Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hFi i) (hlam_nonneg i))
          _ = (∑ i : Fin m, lam i) * g a := by rw [Finset.sum_mul]
          _ = g a := by rw [hlam_sum, one_mul]
      exact le_trans (hphi_le lam a haC) hw_le_g
    have hbeta_le_alpha : beta ≤ alpha := csSup_le hR_ne hweak
    have hR_bddAbove : BddAbove R := ⟨alpha, fun r hr => hweak r hr⟩
    apply le_antisymm ?_ hbeta_le_alpha
    by_contra hle
    have hlt : beta < alpha := lt_of_not_ge hle
    obtain ⟨t, hbeta_t, ht_alpha⟩ := exists_between hlt
    let Fmap : (Fin m → Vec d) → (Fin m → ℝ) := fun a i => F i a
    let D : Set (Fin m → ℝ) := Fmap '' C
    let K : Set (Fin m → ℝ) := {v : Fin m → ℝ | ∀ i : Fin m, v i ≤ t}
    have hFmap_cont : Continuous Fmap := by
      rw [continuous_pi_iff]
      intro i
      exact hF_cont i
    have hD_compact : IsCompact D := hC_compact.image hFmap_cont
    have hD_convex : Convex ℝ D := by
      intro x hx y hy r s hrs hr hs
      rcases hx with ⟨ax, hax, rfl⟩
      rcases hy with ⟨ay, hay, rfl⟩
      refine ⟨r • ax + s • ay, hC_convex hax hay hrs hr hs, ?_⟩
      ext i
      simp only [Fmap, F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdotlin : eucDot (r • (ax i) + s • (ay i)) (z i) =
          r * eucDot (ax i) (z i) + s * eucDot (ay i) (z i) := by
        dsimp [eucDot]
        calc
          ∑ j : Fin d, (r • (ax i) + s • (ay i)) j * z i j
              = ∑ j : Fin d,
                  (r * ((ax i) j * z i j) + s * ((ay i) j * z i j)) := by
                apply Finset.sum_congr rfl
                intro j _
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
          _ = ∑ j : Fin d, r * ((ax i) j * z i j) +
                ∑ j : Fin d, s * ((ay i) j * z i j) := Finset.sum_add_distrib
          _ = r * ∑ j : Fin d, (ax i) j * z i j +
                s * ∑ j : Fin d, (ay i) j * z i j := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hdotlin]
      have hs' : s = 1 - r := by linarith
      rw [hs']
      ring
    have hK_closed : IsClosed K := by
      have hKset : K = ⋂ i : Fin m, {v : Fin m → ℝ | v i ≤ t} := by
        ext v
        simp [K]
      rw [hKset]
      exact isClosed_iInter (fun i => isClosed_Iic.preimage (continuous_apply i))
    have hK_convex : Convex ℝ K := by
      intro x hx y hy r s hrs hr hs i
      have hxle : x i ≤ t := hx i
      have hyle : y i ≤ t := hy i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : r * x i ≤ r * t := mul_le_mul_of_nonneg_left hxle hrs
      have h2 : s * y i ≤ s * t := mul_le_mul_of_nonneg_left hyle hr
      have hsum : r * t + s * t = t := by rw [← add_mul, hs, one_mul]
      linarith
    have hD_disj_K : Disjoint D K := by
      rw [Set.disjoint_left]
      intro v hvD hvK
      rcases hvD with ⟨a, haC, rfl⟩
      have hg_le_t : g a ≤ t := ciSup_le (fun i => hvK i)
      have ht_lt_g : t < g a :=
        lt_of_lt_of_le ht_alpha
          (csInf_le hY_bddBelow ⟨a, haC, rfl⟩)
      exact (not_lt_of_ge hg_le_t) ht_lt_g
    obtain ⟨ell, u, v, hsepD, huv, hsepK⟩ :=
      geometric_hahn_banach_compact_closed hD_convex hD_compact hK_convex hK_closed hD_disj_K
    let eb : Fin m → ℝ := fun i => ell (Pi.single i (1 : ℝ))
    have hell_apply : ∀ q : Fin m → ℝ, ell q = ∑ i : Fin m, q i * eb i := by
      intro q
      have hdecomp : q = ∑ i : Fin m, q i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
        ext j
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [Pi.single_apply, hi, Ne.symm hi]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      calc
        ell q = ell (∑ i : Fin m, q i • (Pi.single i (1 : ℝ) : Fin m → ℝ)) :=
          congrArg ell hdecomp
        _ = ∑ i : Fin m,
              ell (q i • (Pi.single i (1 : ℝ) : Fin m → ℝ)) := by
          rw [map_sum]
        _ = ∑ i : Fin m, q i * eb i := by
          apply Finset.sum_congr rfl
          intro i _
          simpa [eb, smul_eq_mul] using
            map_smul ell (q i) (Pi.single i (1 : ℝ) : Fin m → ℝ)
    let lam : Fin m → ℝ := fun i => - eb i
    have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := by
      intro j
      by_contra hjnot
      have hlj : lam j < 0 := lt_of_not_ge hjnot
      have hebj : 0 < eb j := by
        dsimp [lam] at hlj
        linarith
      let ellConst : ℝ := ell (fun _ : Fin m => t)
      let q : ℝ := max 0 ((ellConst - v) / eb j) + 1
      let k : Fin m → ℝ := fun i => if i = j then t - q else t
      have hkK : k ∈ K := by
        intro i
        dsimp [k]
        by_cases hi : i = j
        · simp only [hi, if_true]
          have hq0 : 0 ≤ q := by
            dsimp [q]
            have hmax : 0 ≤ max 0 ((ellConst - v) / eb j) := le_max_left _ _
            linarith
          linarith
        · simp [hi]
      have hk_eq : k =
          (fun _ : Fin m => t) - q • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
        ext i
        by_cases hi : i = j
        · simp [k, hi, Pi.single_apply]
        · simp [k, hi, Pi.single_apply]
      have hellk : ell k = ellConst - q * eb j := by
        rw [hk_eq, map_sub, map_smul]
        simp [ellConst, eb, smul_eq_mul]
      have hqgt : (ellConst - v) / eb j < q := by
        dsimp [q]
        have hmax : (ellConst - v) / eb j ≤ max 0 ((ellConst - v) / eb j) :=
          le_max_right _ _
        linarith
      have hmul : ellConst - v < q * eb j := by
        have h1 := mul_lt_mul_of_pos_right hqgt hebj
        have h2 : ((ellConst - v) / eb j) * eb j = ellConst - v := by
          field_simp [ne_of_gt hebj]
        linarith
      have hk_lt_v : ell k < v := by linarith
      have hcontra : v < ell k := hsepK k hkK
      linarith
    have hex_pos : ∃ i : Fin m, 0 < lam i := by
      by_contra hall
      push_neg at hall
      have hzero : ∀ i : Fin m, lam i = 0 :=
        fun i => le_antisymm (hall i) (hlam_nonneg i)
      have hell_zero : ∀ r : Fin m → ℝ, ell r = 0 := by
        intro r
        rw [hell_apply r]
        apply Finset.sum_eq_zero
        intro i _
        have hebi : eb i = 0 := by
          have hi0 := hzero i
          dsimp [lam] at hi0
          linarith
        rw [hebi, mul_zero]
      rcases hC_nonempty with ⟨a, haC⟩
      have hDa : ell (Fmap a) < u := hsepD (Fmap a) ⟨a, haC, rfl⟩
      have hk0 : (fun _ : Fin m => t) ∈ K := by intro i; exact le_rfl
      have hK0 : v < ell (fun _ : Fin m => t) := hsepK _ hk0
      have hz1 : ell (Fmap a) = 0 := hell_zero _
      have hz2 : ell (fun _ : Fin m => t) = 0 := hell_zero _
      linarith
    let s : ℝ := ∑ i : Fin m, lam i
    have hs_pos : 0 < s := by
      rcases hex_pos with ⟨j, hj⟩
      exact Finset.sum_pos' (fun i _ => hlam_nonneg i) ⟨j, Finset.mem_univ j, hj⟩
    have hweighted_gt : ∀ a ∈ C, t * s < ∑ i : Fin m, lam i * F i a := by
      intro a haC
      have hDa : ell (Fmap a) < u := hsepD (Fmap a) ⟨a, haC, rfl⟩
      have hk0 : (fun _ : Fin m => t) ∈ K := by intro i; exact le_rfl
      have hK0 : v < ell (fun _ : Fin m => t) := hsepK _ hk0
      have hFa : ell (Fmap a) = ∑ i : Fin m, F i a * eb i := by
        rw [hell_apply (Fmap a)]
      have hConst : ell (fun _ : Fin m => t) = ∑ i : Fin m, t * eb i :=
        hell_apply _
      have hw_eq : ∑ i : Fin m, lam i * F i a = - ell (Fmap a) := by
        rw [hFa]
        calc
          ∑ i : Fin m, lam i * F i a = ∑ i : Fin m, (-eb i) * F i a := rfl
          _ = - ∑ i : Fin m, F i a * eb i := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
      have htstar : t * s = - ell (fun _ : Fin m => t) := by
        rw [hConst]
        dsimp [s, lam]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hw_eq, htstar]
      linarith
    let lam' : Fin m → ℝ := fun i => lam i / s
    have hlam'_nonneg : ∀ i : Fin m, 0 ≤ lam' i := by
      intro i
      exact div_nonneg (hlam_nonneg i) (le_of_lt hs_pos)
    have hlam'_sum : (∑ i : Fin m, lam' i) = 1 := by
      dsimp [lam']
      rw [← Finset.sum_div]
      change s / s = 1
      exact div_self (ne_of_gt hs_pos)
    have ht_le_phi' : t ≤ phi lam' := by
      apply le_csInf (hval_nonempty lam')
      rintro u ⟨a, haC, rfl⟩
      have hgt := hweighted_gt a haC
      have hw' : w lam' a = (∑ i : Fin m, lam i * F i a) / s := by
        dsimp [w, lam']
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hgt_div : t < w lam' a := by
        rw [hw']
        exact (lt_div_iff₀ hs_pos).mpr hgt
      exact le_of_lt hgt_div
    have hphi'_le_beta : phi lam' ≤ beta := by
      apply le_csSup hR_bddAbove
      exact ⟨lam', hlam'_nonneg, hlam'_sum, rfl⟩
    have ht_le_beta : t ≤ beta := le_trans ht_le_phi' hphi'_le_beta
    linarith
  · refine ⟨amin, haminC, ?_⟩
    intro a haC
    exact hamin haC
  · obtain ⟨lam0, hlam0S, hlam0max⟩ :=
      UpperSemicontinuousOn.exists_isMaxOn (f := phi) hS_nonempty
        (isCompact_stdSimplex (Fin m)) hphi_usc
    refine ⟨lam0, ?_, ?_, ?_⟩
    · exact hlam0S.1
    · exact hlam0S.2
    · intro lam hlam_nonneg hlam_sum
      exact hlam0max ⟨hlam_nonneg, hlam_sum⟩
  /- @proof-region region.target-node.session.99c5533ede0167c0 end -/

end Statlib.Imported

