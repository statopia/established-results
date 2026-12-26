import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2647086060_ad366c61_ec75ce0f

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ac_interval_eq_of_deriv_ae_zero_da050300 : ∀ (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval g a b)
    (hdiff : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ g x)
    (hzero : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), deriv g x = 0),
    g b = g a := by
  /- @proof-region region.target-node.session.8d878baffdacfaee begin -/
  intro g a b hab hac hdiff hzero
  by_cases hab_eq : a = b
  · subst b
    rfl
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hsub_pos : 0 < b - a := sub_pos.mpr hab_lt
  let E : Set ℝ := {x | x ∈ Set.Icc a b ∧ DifferentiableAt ℝ g x ∧ deriv g x = 0}
  have hE_sub : E ⊆ Set.Icc a b := fun x hx => hx.1
  have hE_null : (volume : Measure ℝ) (Set.Icc a b \ E) = 0 := by
    have h1 : (volume : Measure ℝ)
        {x : ℝ | x ∈ Set.Icc a b ∧ ¬ DifferentiableAt ℝ g x} = 0 := by
      have h := (MeasureTheory.ae_iff.mp hdiff)
      rw [MeasureTheory.Measure.restrict_apply' measurableSet_Icc] at h
      simpa [Set.Icc, Set.inter_def, and_left_comm, and_assoc, and_comm] using h
    have h2 : (volume : Measure ℝ)
        {x : ℝ | x ∈ Set.Icc a b ∧ deriv g x ≠ 0} = 0 := by
      have h := (MeasureTheory.ae_iff.mp hzero)
      rw [MeasureTheory.Measure.restrict_apply' measurableSet_Icc] at h
      simpa [Set.Icc, Set.inter_def, and_left_comm, and_assoc, and_comm] using h
    have hunion : (volume : Measure ℝ)
        ({x : ℝ | x ∈ Set.Icc a b ∧ ¬ DifferentiableAt ℝ g x} ∪
          {x : ℝ | x ∈ Set.Icc a b ∧ deriv g x ≠ 0}) = 0 :=
      measure_union_null h1 h2
    refine measure_mono_null ?_ hunion
    rintro x ⟨hxIcc, hxnotE⟩
    have hnE : ¬ (DifferentiableAt ℝ g x ∧ deriv g x = 0) := by
      intro h
      exact hxnotE ⟨hxIcc, h.1, h.2⟩
    by_cases hd : DifferentiableAt ℝ g x
    · right
      refine ⟨hxIcc, ?_⟩
      intro hz
      exact hnE ⟨hd, hz⟩
    · left
      exact ⟨hxIcc, hd⟩
  have hmain : ∀ ε > 0, ∀ η > 0, |g b - g a| ≤ ε + η * (b - a) := by
    intro ε hε η hη
    have hradius : ∃ r : ℝ → ℝ,
        (∀ x ∈ E, 0 < r x) ∧
        (∀ x ∈ E, ∀ y : ℝ, |y - x| < r x → |g y - g x| ≤ η * |y - x|) := by
      classical
      have hrad_each : ∀ x ∈ E, ∃ ρ : ℝ, 0 < ρ ∧
          ∀ y : ℝ, |y - x| < ρ → |g y - g x| ≤ η * |y - x| := by
        intro x hx
        have hder : HasDerivAt g 0 x := by
          simpa [hx.2.2] using hx.2.1.hasDerivAt
        have ht := hasDerivAt_iff_tendsto_slope_zero.mp hder
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ),
            t⁻¹ • (g (x + t) - g x) ∈ Metric.ball (0 : ℝ) η :=
          ht.eventually (Metric.ball_mem_nhds 0 hη)
        rw [eventually_nhdsWithin_iff] at hev
        rw [Metric.eventually_nhds_iff_ball] at hev
        rcases hev with ⟨ρ, hρpos, hρprop⟩
        refine ⟨ρ, hρpos, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · subst y
          simp
        have htdist : y - x ∈ Metric.ball (0 : ℝ) ρ := by
          rw [Metric.mem_ball, Real.dist_eq]
          simpa [sub_eq_add_neg, abs_neg, abs_sub_comm] using hy
        have htne : y - x ∈ ({0}ᶜ : Set ℝ) := by
          simpa [sub_ne_zero] using hyx
        have hball := hρprop (y - x) htdist htne
        have hplus : x + (y - x) = y := by ring
        rw [hplus] at hball
        have hball' : |(y - x)⁻¹ * (g y - g x)| < η := by
          simpa [smul_eq_mul] using hball
        have hpos_t : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
        rw [abs_mul, abs_inv] at hball'
        have hmul := mul_lt_mul_of_pos_right hball' hpos_t
        have hleft : (|y - x|⁻¹ * |g y - g x|) * |y - x| = |g y - g x| := by
          field_simp [ne_of_gt hpos_t]
        rw [hleft] at hmul
        exact le_of_lt hmul
      let r : ℝ → ℝ := fun x =>
        if hx : x ∈ E then Classical.choose (hrad_each x hx) else 1
      refine ⟨r, ?_, ?_⟩
      · intro x hx
        dsimp [r]
        rw [dif_pos hx]
        exact (Classical.choose_spec (hrad_each x hx)).1
      · intro x hx y hy
        dsimp [r] at hy
        rw [dif_pos hx] at hy
        exact (Classical.choose_spec (hrad_each x hx)).2 y hy
    rcases hradius with ⟨r, hrpos, hrbound⟩
    have hδ_ex : ∃ δ > 0, ∀ (n : ℕ) (I : ℕ → ℝ × ℝ),
        (n, I) ∈ AbsolutelyContinuousOnInterval.disjWithin a b →
        (∑ i ∈ Finset.range n, |(I i).2 - (I i).1| < δ) →
        (∑ i ∈ Finset.range n, |g (I i).2 - g (I i).1| < ε) := by
      classical
      have hbasis :=
        (AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter (X := ℝ)).inf_principal
          (AbsolutelyContinuousOnInterval.disjWithin a b)
      have hev := hac.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      rw [hbasis.eventually_iff] at hev
      rcases hev with ⟨δ, hδpos, hδball⟩
      refine ⟨δ, hδpos, ?_⟩
      intro n I hID hlength
      have hlen' :
          (∑ i ∈ Finset.range n, dist (I i).1 (I i).2) < δ := by
        simpa [Real.dist_eq, abs_sub_comm] using hlength
      have hmem : (n, I) ∈
          {E : ℕ × (ℕ → ℝ × ℝ) |
              (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < δ} ∩
            AbsolutelyContinuousOnInterval.disjWithin a b :=
        ⟨hlen', hID⟩
      have hball := hδball hmem
      have hVnonneg :
          0 ≤ ∑ i ∈ Finset.range n, |g (I i).1 - g (I i).2| :=
        Finset.sum_nonneg (fun i _ => abs_nonneg _)
      have hVlt :
          (∑ i ∈ Finset.range n, |g (I i).1 - g (I i).2|) < ε := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg hVnonneg] using hball
      simpa [Real.dist_eq, abs_sub_comm] using hVlt
    rcases hδ_ex with ⟨δ, hδpos, hδ⟩
    rcases finite_disjoint_interval_cover_complement_small_ad366c61
        a b hab E hE_sub hE_null r hrpos δ hδpos with
      ⟨N, u, v, c, hbasic, hrad, hdisj, hcomp⟩
    have hsel : (∑ i : Fin N, |g (v i) - g (u i)|) ≤ η * (b - a) := by
      have hpoint : ∀ i : Fin N, |g (v i) - g (u i)| ≤ η * (v i - u i) := by
        intro i
        rcases hbasic i with ⟨hcE, haui, huic, hciv, hivb⟩
        have hvdist : |v i - c i| < r (c i) := by
          have hnonneg : 0 ≤ v i - c i := sub_nonneg.mpr hciv
          simpa [abs_of_nonneg hnonneg] using (hrad i).2
        have hudist : |u i - c i| < r (c i) := by
          have hnonneg : 0 ≤ c i - u i := sub_nonneg.mpr huic
          rw [abs_sub_comm]
          simpa [abs_of_nonneg hnonneg] using (hrad i).1
        have h1 : |g (v i) - g (c i)| ≤ η * |v i - c i| :=
          hrbound (c i) hcE (v i) hvdist
        have h2' : |g (u i) - g (c i)| ≤ η * |u i - c i| :=
          hrbound (c i) hcE (u i) hudist
        have h2 : |g (c i) - g (u i)| ≤ η * |u i - c i| := by
          simpa [abs_sub_comm] using h2'
        have habs := abs_add_le (g (v i) - g (c i)) (g (c i) - g (u i))
        have hid : (g (v i) - g (c i)) + (g (c i) - g (u i)) =
            g (v i) - g (u i) := by ring
        rw [hid] at habs
        calc
          |g (v i) - g (u i)| ≤
              |g (v i) - g (c i)| + |g (c i) - g (u i)| := habs
          _ ≤ η * |v i - c i| + η * |u i - c i| := add_le_add h1 h2
          _ = η * (v i - u i) := by
            have hvabs : |v i - c i| = v i - c i :=
              abs_of_nonneg (sub_nonneg.mpr hciv)
            have huabs : |u i - c i| = c i - u i := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huic)]
            rw [hvabs, huabs]
            ring
      have hsum_len : (∑ i : Fin N, (v i - u i)) ≤ b - a := by
        let J : Fin N → Set ℝ := fun i => Set.Icc (u i) (v i)
        have hpw : Set.Pairwise ((Finset.univ : Finset (Fin N)) : Set (Fin N))
            (Function.onFun (AEDisjoint (volume : Measure ℝ)) J) := by
          intro i _ j _ hij
          dsimp [Function.onFun]
          change (volume : Measure ℝ) (J i ∩ J j) = 0
          rcases hdisj i j hij with hle | hle
          · refine measure_mono_null ?_ (by simp : (volume : Measure ℝ) {u j} = 0)
            intro x hx
            rcases hx with ⟨hxi, hxj⟩
            simp only [Set.mem_singleton_iff]
            linarith [hxi.1, hxi.2, hxj.1, hxj.2, hle]
          · refine measure_mono_null ?_ (by simp : (volume : Measure ℝ) {u i} = 0)
            intro x hx
            rcases hx with ⟨hxi, hxj⟩
            simp only [Set.mem_singleton_iff]
            linarith [hxi.1, hxi.2, hxj.1, hxj.2, hle]
        have hnull : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            NullMeasurableSet (J i) (volume : Measure ℝ) := by
          intro i _
          exact measurableSet_Icc.nullMeasurableSet
        have hvolunion : (volume : Measure ℝ)
            (⋃ i ∈ (Finset.univ : Finset (Fin N)), J i) =
            ∑ i ∈ Finset.univ, (volume : Measure ℝ) (J i) :=
          measure_biUnion_finset₀ hpw hnull
        have hsubU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), J i) ⊆
            Set.Icc a b := by
          intro x hx
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨i, hx⟩
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨_hi, hx⟩
          dsimp [J] at hx
          rcases hx with ⟨hux, hvx⟩
          rcases hbasic i with ⟨hcE, haui, huic, hciv, hivb⟩
          exact ⟨le_trans haui hux, le_trans hvx hivb⟩
        have hmono : (volume : Measure ℝ)
            (⋃ i ∈ (Finset.univ : Finset (Fin N)), J i) ≤
            (volume : Measure ℝ) (Set.Icc a b) := measure_mono hsubU
        have hallnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ v i - u i := by
          intro i _
          rcases hbasic i with ⟨hcE, haui, huic, hciv, hivb⟩
          exact sub_nonneg.mpr (le_trans huic hciv)
        have hsumvol :
            (∑ i ∈ (Finset.univ : Finset (Fin N)), (volume : Measure ℝ) (J i)) =
              ENNReal.ofReal (∑ i ∈ (Finset.univ : Finset (Fin N)), (v i - u i)) := by
          calc
            ∑ i ∈ (Finset.univ : Finset (Fin N)), (volume : Measure ℝ) (J i)
                = ∑ i ∈ (Finset.univ : Finset (Fin N)),
                    ENNReal.ofReal (v i - u i) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  exact Real.volume_Icc
            _ = ENNReal.ofReal (∑ i ∈ (Finset.univ : Finset (Fin N)), (v i - u i)) :=
                  (ENNReal.ofReal_sum_of_nonneg hallnonneg).symm
        have hmono' : (volume : Measure ℝ)
            (⋃ i ∈ (Finset.univ : Finset (Fin N)), J i) ≤
            ENNReal.ofReal (b - a) := by
          simpa [Real.volume_Icc] using hmono
        have hofle : ENNReal.ofReal
            (∑ i ∈ (Finset.univ : Finset (Fin N)), (v i - u i)) ≤
            ENNReal.ofReal (b - a) := by
          rw [← hsumvol, ← hvolunion]
          exact hmono'
        exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hofle
      calc
        (∑ i : Fin N, |g (v i) - g (u i)|) ≤
            ∑ i : Fin N, η * (v i - u i) :=
          Finset.sum_le_sum (fun i _ => hpoint i)
        _ = η * ∑ i : Fin N, (v i - u i) := by
          rw [Finset.mul_sum]
        _ ≤ η * (b - a) :=
          mul_le_mul_of_nonneg_left hsum_len (le_of_lt hη)
    have hgap_ex : ∃ (M : ℕ) (p q : Fin M → ℝ),
        (∀ j : Fin M, a ≤ p j ∧ p j ≤ q j ∧ q j ≤ b) ∧
        (∀ j k : Fin M, j ≠ k → q j ≤ p k ∨ q k ≤ p j) ∧
        ((∑ i : Fin N, (g (v i) - g (u i))) +
          ∑ j : Fin M, (g (q j) - g (p j)) = g b - g a) ∧
        (∑ j : Fin M, |g (q j) - g (p j)| < ε) := by
      classical
      let Key := Lex (ℝ × Lex (ℝ × ℕ))
      let key : Fin N → Key := fun i => (u i, (v i, i.val))
      let S : Finset Key := Finset.univ.image key
      let R := S.card
      let e := S.orderIsoOfFin (rfl : S.card = R)
      have hkey_inj : Function.Injective key := by
        intro i j hij
        have hval : i.val = j.val := congrArg (fun x : Key => x.2.2) hij
        exact Fin.ext hval
      have hidx : ∀ k : Fin R, ∃ i : Fin N, key i = (e k).1 := by
        intro k
        have hmem : (e k).1 ∈ S := (e k).2
        rcases Finset.mem_image.mp hmem with ⟨i, _hi, hi⟩
        exact ⟨i, hi⟩
      let idx : Fin R → Fin N := fun k => Classical.choose (hidx k)
      have hkey_idx : ∀ k : Fin R, key (idx k) = (e k).1 :=
        fun k => Classical.choose_spec (hidx k)
      let Uord : Fin R → ℝ := fun k => u (idx k)
      let Vord : Fin R → ℝ := fun k => v (idx k)
      have hidx_inj : Function.Injective idx := by
        intro k l hkl
        apply e.injective
        apply Subtype.ext
        rw [← hkey_idx k, ← hkey_idx l, hkl]
      have hidx_surj : Function.Surjective idx := by
        intro i
        have hmem : key i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        let x : S := ⟨key i, hmem⟩
        let k : Fin R := e.symm x
        refine ⟨k, ?_⟩
        have hk : e k = x := e.apply_symm_apply x
        have hkk : key (idx k) = key i := by
          rw [hkey_idx k]
          exact congrArg Subtype.val hk
        exact hkey_inj hkk
      let idxEquiv : Fin R ≃ Fin N :=
        Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
      have hord_basic : ∀ k : Fin R,
          a ≤ Uord k ∧ Uord k ≤ Vord k ∧ Vord k ≤ b := by
        intro k
        rcases hbasic (idx k) with ⟨_hcE, haui, huic, hciv, hivb⟩
        exact ⟨haui, le_trans huic hciv, hivb⟩
      have hord_disj : ∀ k l : Fin R, k.1 < l.1 → Vord k ≤ Uord l := by
        intro k l hkl
        have hkl_ne : k ≠ l := by
          intro h
          rw [h] at hkl
          exact Nat.lt_irrefl _ hkl
        have hidx_ne : idx k ≠ idx l := fun h => hkl_ne (hidx_inj h)
        have hlex0 : key (idx k) < key (idx l) := by
          rw [hkey_idx k, hkey_idx l]
          exact e.strictMono hkl
        have hlex := hlex0
        rw [Prod.Lex.lt_iff] at hlex
        have hu_le : u (idx k) ≤ u (idx l) := by
          rcases hlex with hltu | ⟨hequ, _⟩
          · exact le_of_lt hltu
          · exact le_of_eq hequ
        rcases hdisj (idx k) (idx l) hidx_ne with hle | hle
        · simpa [Uord, Vord] using hle
        · rcases hbasic (idx l) with ⟨_hcE, _haui, huic, hciv, _hivb⟩
          have h_ul_vl : u (idx l) ≤ v (idx l) := le_trans huic hciv
          have h_vl_ul : v (idx l) ≤ u (idx l) := le_trans hle hu_le
          have h_eq_uv : u (idx l) = v (idx l) := le_antisymm h_ul_vl h_vl_ul
          have h_vk_le_vl : v (idx k) ≤ v (idx l) := by
            rcases hlex with hltu | ⟨hequ, hinner⟩
            · exfalso
              have hltu' : u (idx k) < u (idx l) := by
                simpa [key] using hltu
              have hul_uk : u (idx l) ≤ u (idx k) := by
                simpa [h_eq_uv] using hle
              linarith
            · have hinner' := hinner
              rw [Prod.Lex.lt_iff] at hinner'
              rcases hinner' with hltv | ⟨heqv, _⟩
              · exact le_of_lt (by simpa [key] using hltv)
              · exact le_of_eq (by simpa [key] using heqv)
          have : v (idx k) ≤ u (idx l) := by
            simpa [h_eq_uv] using h_vk_le_vl
          simpa [Uord, Vord] using this
      have hsum_ord :
          (∑ i : Fin N, (g (v i) - g (u i))) =
            ∑ k : Fin R, (g (Vord k) - g (Uord k)) := by
        have h := (Equiv.sum_comp idxEquiv
          (fun i : Fin N => g (v i) - g (u i))).symm
        simpa [idxEquiv, Uord, Vord] using h
      have hgap_ord : ∀ (K : ℕ) (c : ℝ) (U V : Fin K → ℝ),
          a ≤ c →
          (∀ i : Fin K, a ≤ U i ∧ U i ≤ V i ∧ V i ≤ c) →
          (∀ i j : Fin K, i.1 < j.1 → V i ≤ U j) →
          ∃ (p q : Fin (K + 1) → ℝ),
            (∀ j : Fin (K + 1), a ≤ p j ∧ p j ≤ q j ∧ q j ≤ c) ∧
            (∀ j k : Fin (K + 1), j ≠ k → q j ≤ p k ∨ q k ≤ p j) ∧
            (∀ f : ℝ → ℝ, (∑ i : Fin K, (f (V i) - f (U i))) +
              ∑ j : Fin (K + 1), (f (q j) - f (p j)) = f c - f a) := by
        intro K
        induction K with
        | zero =>
            intro c U V hac hUV hord
            refine ⟨fun _ => a, fun _ => c, ?_, ?_, ?_⟩
            · intro j
              fin_cases j
              exact ⟨le_rfl, hac, le_rfl⟩
            · intro j k hjk
              fin_cases j
              fin_cases k
              exact False.elim (hjk rfl)
            · intro f
              simp
        | succ K ih =>
            intro c U V hac hUV hord
            let last : Fin (K + 1) := Fin.last K
            let Uprev : Fin K → ℝ := fun i => U i.castSucc
            let Vprev : Fin K → ℝ := fun i => V i.castSucc
            have ha_ulast : a ≤ U last := (hUV last).1
            have hUVprev : ∀ i : Fin K,
                a ≤ Uprev i ∧ Uprev i ≤ Vprev i ∧ Vprev i ≤ U last := by
              intro i
              rcases hUV i.castSucc with ⟨hau, huv, hvc⟩
              refine ⟨hau, huv, ?_⟩
              exact hord i.castSucc last i.isLt
            have hordprev : ∀ i j : Fin K, i.1 < j.1 → Vprev i ≤ Uprev j := by
              intro i j hij
              exact hord i.castSucc j.castSucc hij
            rcases ih (U last) Uprev Vprev ha_ulast hUVprev hordprev with
              ⟨p0, q0, hb0, hd0, ht0⟩
            let p : Fin (K + 2) → ℝ := fun j =>
              if h : j.val < K + 1 then p0 ⟨j.val, h⟩ else V last
            let q : Fin (K + 2) → ℝ := fun j =>
              if h : j.val < K + 1 then q0 ⟨j.val, h⟩ else c
            have h_ul_vl : U last ≤ V last := (hUV last).2.1
            have h_vl_c : V last ≤ c := (hUV last).2.2
            refine ⟨p, q, ?_, ?_, ?_⟩
            · intro j
              by_cases hj : j.val < K + 1
              · have hbj := hb0 ⟨j.val, hj⟩
                simp only [p, q, dif_pos hj]
                refine ⟨hbj.1, hbj.2.1, ?_⟩
                exact le_trans hbj.2.2 (le_trans h_ul_vl h_vl_c)
              · simp only [p, q, dif_neg hj]
                exact ⟨le_trans (hUV last).1 h_ul_vl, h_vl_c, le_rfl⟩
            · intro j k hjk
              by_cases hj : j.val < K + 1
              · by_cases hk : k.val < K + 1
                · have hne : (⟨j.val, hj⟩ : Fin (K + 1)) ≠ ⟨k.val, hk⟩ := by
                    intro hsub
                    have hval : j.val = k.val :=
                      congrArg (fun x : Fin (K + 1) => x.val) hsub
                    exact hjk (Fin.ext hval)
                  have hd := hd0 ⟨j.val, hj⟩ ⟨k.val, hk⟩ hne
                  simp only [p, q]
                  rw [dif_pos hj, dif_pos hk, dif_pos hj, dif_pos hk]
                  exact hd
                · left
                  have hqj := (hb0 ⟨j.val, hj⟩).2.2
                  simp only [p, q, dif_pos hj, dif_neg hk]
                  exact le_trans hqj h_ul_vl
              · right
                have hjlast : j.val = K + 1 := by
                  have : j.val < K + 2 := j.isLt
                  omega
                have hk : k.val < K + 1 := by
                  have hklt : k.val < K + 2 := k.isLt
                  have hneval : k.val ≠ j.val := by
                    intro hv
                    apply hjk
                    exact Fin.ext (by omega)
                  omega
                have hqk := (hb0 ⟨k.val, hk⟩).2.2
                simp only [p, q, dif_neg hj, dif_pos hk]
                exact le_trans hqk h_ul_vl
            · intro f
              have hsel_split :
                  (∑ i : Fin (K + 1), (f (V i) - f (U i))) =
                    (∑ i : Fin K, (f (Vprev i) - f (Uprev i))) +
                      (f (V last) - f (U last)) := by
                rw [Fin.sum_univ_castSucc]
              have hgap_split :
                  (∑ j : Fin (K + 2), (f (q j) - f (p j))) =
                    (∑ j : Fin (K + 1), (f (q0 j) - f (p0 j))) +
                      (f c - f (V last)) := by
                rw [Fin.sum_univ_castSucc]
                have hcast : ∀ j : Fin (K + 1), p j.castSucc = p0 j ∧ q j.castSucc = q0 j := by
                  intro j
                  have hj : j.val < K + 1 := j.isLt
                  dsimp [p, q]
                  rw [if_pos hj, if_pos hj]
                  exact ⟨rfl, rfl⟩
                have hcast_sum :
                    (∑ j : Fin (K + 1), (f (q j.castSucc) - f (p j.castSucc))) =
                      ∑ j : Fin (K + 1), (f (q0 j) - f (p0 j)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  rw [(hcast j).1, (hcast j).2]
                have hlast : p (Fin.last (K + 1)) = V last ∧
                    q (Fin.last (K + 1)) = c := by
                  have hnot : ¬ K + 1 < K + 1 := by omega
                  dsimp [p, q]
                  rw [dif_neg hnot, dif_neg hnot]
                  exact ⟨rfl, rfl⟩
                rw [hcast_sum, hlast.1, hlast.2]
              rw [hsel_split, hgap_split]
              calc
                ((∑ i : Fin K, (f (Vprev i) - f (Uprev i))) +
                    (f (V last) - f (U last))) +
                  ((∑ j : Fin (K + 1), (f (q0 j) - f (p0 j))) +
                    (f c - f (V last))) =
                    ((∑ i : Fin K, (f (Vprev i) - f (Uprev i))) +
                      ∑ j : Fin (K + 1), (f (q0 j) - f (p0 j))) +
                    ((f (V last) - f (U last)) + (f c - f (V last))) := by
                    ring
                _ = (f (U last) - f a) +
                    ((f (V last) - f (U last)) + (f c - f (V last))) := by
                    rw [ht0 f]
                _ = f c - f a := by ring
      have hR_nonempty : a ≤ b := hab
      rcases hgap_ord R b Uord Vord hR_nonempty hord_basic hord_disj with
        ⟨p, q, hgap_basic, hgap_disj, htel_ord⟩
      have htel : (∑ i : Fin N, (g (v i) - g (u i))) +
          ∑ j : Fin (R + 1), (g (q j) - g (p j)) = g b - g a := by
        rw [hsum_ord]
        exact htel_ord g
      have hlen_ord := htel_ord (fun x : ℝ => x)
      have hgap_abs : (∑ j : Fin (R + 1), |g (q j) - g (p j)|) < ε := by
        let J : Fin N → Set ℝ := fun i => Set.Icc (u i) (v i)
        have hpw : Set.Pairwise ((Finset.univ : Finset (Fin N)) : Set (Fin N))
            (Function.onFun (AEDisjoint (volume : Measure ℝ)) J) := by
          intro i _ j _ hij
          dsimp [Function.onFun]
          change (volume : Measure ℝ) (J i ∩ J j) = 0
          rcases hdisj i j hij with hle | hle
          · refine measure_mono_null ?_ (by simp : (volume : Measure ℝ) {u j} = 0)
            intro x hx
            rcases hx with ⟨hxi, hxj⟩
            simp only [Set.mem_singleton_iff]
            linarith [hxi.1, hxi.2, hxj.1, hxj.2, hle]
          · refine measure_mono_null ?_ (by simp : (volume : Measure ℝ) {u i} = 0)
            intro x hx
            rcases hx with ⟨hxi, hxj⟩
            simp only [Set.mem_singleton_iff]
            linarith [hxi.1, hxi.2, hxj.1, hxj.2, hle]
        have hnull : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            NullMeasurableSet (J i) (volume : Measure ℝ) := by
          intro i _
          exact measurableSet_Icc.nullMeasurableSet
        have hvolunion : (volume : Measure ℝ)
            (⋃ i ∈ (Finset.univ : Finset (Fin N)), J i) =
            ∑ i ∈ Finset.univ, (volume : Measure ℝ) (J i) :=
          measure_biUnion_finset₀ hpw hnull
        have hallnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ v i - u i := by
          intro i _
          rcases hbasic i with ⟨_hcE, _haui, huic, hciv, _hivb⟩
          exact sub_nonneg.mpr (le_trans huic hciv)
        have hsumvol :
            (∑ i ∈ (Finset.univ : Finset (Fin N)), (volume : Measure ℝ) (J i)) =
              ENNReal.ofReal (∑ i : Fin N, (v i - u i)) := by
          calc
            ∑ i ∈ (Finset.univ : Finset (Fin N)), (volume : Measure ℝ) (J i)
                = ∑ i ∈ (Finset.univ : Finset (Fin N)),
                    ENNReal.ofReal (v i - u i) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  exact Real.volume_Icc
            _ = ENNReal.ofReal (∑ i ∈ (Finset.univ : Finset (Fin N)), (v i - u i)) :=
                  (ENNReal.ofReal_sum_of_nonneg hallnonneg).symm
            _ = ENNReal.ofReal (∑ i : Fin N, (v i - u i)) := by rfl
        have hvol_sel_enn : (volume : Measure ℝ)
            (⋃ i : Fin N, Set.Icc (u i) (v i)) =
              ENNReal.ofReal (∑ i : Fin N, (v i - u i)) := by
          have hunion' : (volume : Measure ℝ) (⋃ i : Fin N, J i) =
              ∑ i ∈ Finset.univ, (volume : Measure ℝ) (J i) := by
            simpa using hvolunion
          rw [hunion', hsumvol]
        have hsub_union : (⋃ i : Fin N, J i) ⊆ Set.Icc a b := by
          intro x hx
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨i, hxi⟩
          dsimp [J] at hxi
          rcases hxi with ⟨hux, hvx⟩
          rcases hbasic i with ⟨_hcE, haui, huic, hciv, hivb⟩
          exact ⟨le_trans haui hux, le_trans hvx hivb⟩
        have hmeas_union : MeasurableSet (⋃ i : Fin N, J i) := by
          simpa [J] using
            (MeasurableSet.iUnion (fun i : Fin N =>
              (measurableSet_Icc : MeasurableSet (Set.Icc (u i) (v i)))))
        have hIcc_ne_top : (volume : Measure ℝ) (Set.Icc a b) ≠ ⊤ := by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_ne_top
        have hreal_Icc : (volume : Measure ℝ).real (Set.Icc a b) = b - a := by
          simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        have hsel_nonneg : 0 ≤ ∑ i : Fin N, (v i - u i) := by
          refine Finset.sum_nonneg ?_
          intro i _
          rcases hbasic i with ⟨_hcE, _haui, huic, hciv, _hivb⟩
          exact sub_nonneg.mpr (le_trans huic hciv)
        have hreal_sel : (volume : Measure ℝ).real (⋃ i : Fin N, J i) =
            ∑ i : Fin N, (v i - u i) := by
          dsimp [J]
          change (volume (⋃ i : Fin N, Set.Icc (u i) (v i))).toReal = _
          rw [hvol_sel_enn, ENNReal.toReal_ofReal hsel_nonneg]
        have hdiff_real : (volume : Measure ℝ).real
            (Set.Icc a b \ ⋃ i : Fin N, J i) =
              (b - a) - ∑ i : Fin N, (v i - u i) := by
          have hdiff := MeasureTheory.measureReal_diff (μ := (volume : Measure ℝ))
            (s₁ := Set.Icc a b) (s₂ := ⋃ i : Fin N, J i) hsub_union hmeas_union hIcc_ne_top
          rw [hreal_Icc, hreal_sel] at hdiff
          exact hdiff
        have hcomp_le : (volume : Measure ℝ)
            (Set.Icc a b \ ⋃ i : Fin N, J i) ≤ (volume : Measure ℝ) (Set.Icc a b) :=
          measure_mono Set.diff_subset
        have hcomp_ne_top : (volume : Measure ℝ)
            (Set.Icc a b \ ⋃ i : Fin N, J i) ≠ ⊤ :=
          ne_top_of_le_ne_top hIcc_ne_top hcomp_le
        have hcomp_real : (volume : Measure ℝ).real
            (Set.Icc a b \ ⋃ i : Fin N, J i) < δ := by
          have hlt := (ENNReal.toReal_lt_toReal hcomp_ne_top ENNReal.ofReal_ne_top).mpr hcomp
          simpa [Measure.real, ENNReal.toReal_ofReal (le_of_lt hδpos)] using hlt
        have hlen_sel_ord :
            (∑ i : Fin N, (v i - u i)) =
              ∑ k : Fin R, (Vord k - Uord k) := by
          have h := (Equiv.sum_comp idxEquiv
            (fun i : Fin N => v i - u i)).symm
          simpa [idxEquiv, Uord, Vord] using h
        have hgap_len_lt : (∑ j : Fin (R + 1), (q j - p j)) < δ := by
          have htmp : (b - a) - ∑ i : Fin N, (v i - u i) < δ := by
            simpa [J] using (by simpa [hdiff_real] using hcomp_real)
          linarith
        let Iseq : ℕ → ℝ × ℝ := fun i =>
          if h : i < R + 1 then (p ⟨i, h⟩, q ⟨i, h⟩) else (a, a)
        have hlen_seq :
            (∑ i ∈ Finset.range (R + 1), |(Iseq i).2 - (Iseq i).1|) =
              ∑ j : Fin (R + 1), (q j - p j) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl ?_
          intro j _
          have hjle : j.val ≤ R := Nat.le_of_lt_succ j.isLt
          simp [Iseq, hjle, abs_of_nonneg
            (sub_nonneg.mpr (hgap_basic j).2.1)]
        have hlen_seq_lt :
            (∑ i ∈ Finset.range (R + 1), |(Iseq i).2 - (Iseq i).1|) < δ := by
          rwa [hlen_seq]
        have hdisjWithin : (R + 1, Iseq) ∈
            AbsolutelyContinuousOnInterval.disjWithin a b := by
          unfold AbsolutelyContinuousOnInterval.disjWithin
          constructor
          · intro i hi
            have hi' : i < R + 1 := Finset.mem_range.mp hi
            have hile : i ≤ R := Nat.le_of_lt_succ hi'
            have hb := hgap_basic ⟨i, hi'⟩
            have hp_u : p ⟨i, hi'⟩ ∈ Set.uIcc a b := by
              rw [Set.uIcc_of_le hab]
              exact ⟨hb.1, le_trans hb.2.1 hb.2.2⟩
            have hq_u : q ⟨i, hi'⟩ ∈ Set.uIcc a b := by
              rw [Set.uIcc_of_le hab]
              exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
            dsimp [Iseq]
            rw [dif_pos hi']
            exact ⟨hp_u, hq_u⟩
          · intro i hi j hj hij
            have hi' : i < R + 1 := Finset.mem_range.mp hi
            have hj' : j < R + 1 := Finset.mem_range.mp hj
            have hbi := hgap_basic ⟨i, hi'⟩
            have hbj := hgap_basic ⟨j, hj'⟩
            have hne : (⟨i, hi'⟩ : Fin (R + 1)) ≠ ⟨j, hj'⟩ := by
              intro hsub
              exact hij (congrArg Fin.val hsub)
            have hdisj' := hgap_disj ⟨i, hi'⟩ ⟨j, hj'⟩ hne
            change Disjoint (Set.uIoc (Iseq i).1 (Iseq i).2)
              (Set.uIoc (Iseq j).1 (Iseq j).2)
            simp only [Iseq, dif_pos hi', dif_pos hj']
            rw [Set.disjoint_left]
            intro x hx1 hx2
            rw [Set.uIoc_of_le hbi.2.1, Set.mem_Ioc] at hx1
            rw [Set.uIoc_of_le hbj.2.1, Set.mem_Ioc] at hx2
            rcases hdisj' with hle | hle <;> linarith
        have hgap_ac := hδ (R + 1) Iseq hdisjWithin hlen_seq_lt
        have hseq_fin :
            (∑ j : Fin (R + 1), |g (q j) - g (p j)|) =
              ∑ i ∈ Finset.range (R + 1),
                |g ((Iseq i).2) - g ((Iseq i).1)| := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl ?_
          intro j _
          have hjle : j.val ≤ R := Nat.le_of_lt_succ j.isLt
          simp [Iseq, hjle]
        rw [hseq_fin]
        exact hgap_ac
      refine ⟨R + 1, p, q, ?_, ?_, htel, hgap_abs⟩
      · exact hgap_basic
      · exact hgap_disj
    rcases hgap_ex with ⟨M, p, q, hgap_basic, hgap_disj, htel, hgap_abs⟩
    calc
      |g b - g a| = |(∑ i : Fin N, (g (v i) - g (u i))) +
          ∑ j : Fin M, (g (q j) - g (p j))| := by rw [htel]
      _ ≤ |∑ i : Fin N, (g (v i) - g (u i))| +
          |∑ j : Fin M, (g (q j) - g (p j))| := abs_add_le _ _
      _ ≤ (∑ i : Fin N, |g (v i) - g (u i)|) +
          (∑ j : Fin M, |g (q j) - g (p j)|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ η * (b - a) + ε := add_le_add hsel (le_of_lt hgap_abs)
      _ = ε + η * (b - a) := by ring
  have habs_zero : |g b - g a| = 0 := by
    apply le_antisymm ?_ (abs_nonneg _)
    by_contra hnotle
    have hpos : 0 < |g b - g a| := lt_of_not_ge hnotle
    have hbound := hmain (|g b - g a| / 3) (by linarith)
      (|g b - g a| / (3 * (b - a))) (by positivity)
    have hcoef : (|g b - g a| / (3 * (b - a))) * (b - a) = |g b - g a| / 3 := by
      field_simp [ne_of_gt hsub_pos]
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  /- @proof-region region.target-node.session.8d878baffdacfaee end -/

end Statlib.Imported

