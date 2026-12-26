import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem finite_variation_cover_of_ae_deriv_zero_bc18f179 : ∀ (c d : ℝ) (H : ℝ → ℝ) (η δ : ℝ)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hη : 0 < η) (hδ : 0 < δ)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc c d)), HasDerivAt H 0 x),
    ∃ (n : ℕ) (u v : Fin n → ℝ),
      (∀ i : Fin n, c ≤ u i ∧ u i ≤ v i ∧ v i ≤ d) ∧
      (∀ i j : Fin n, i < j → v i ≤ u j) ∧
      (d - c - ∑ i : Fin n, (v i - u i) < δ) ∧
      (∑ i : Fin n, |H (v i) - H (u i)| ≤ η * ∑ i : Fin n, (v i - u i)) ∧
      (η * ∑ i : Fin n, (v i - u i) ≤ η * (d - c)) := by
  /- @proof-region region.target-node.session.b6341cf1ba98786b begin -/
  intro c d H η δ hc hcd hd hη hδ hderiv
  classical
  let μ : Measure ℝ := volume.restrict (Set.Icc c d)
  haveI : IsFiniteMeasure μ := by simpa [μ] using Real.isFiniteMeasure_restrict_Icc c d
  let s : Set ℝ := {x | HasDerivAt H 0 x} ∩ Set.Ioo c d
  have hs_null : μ (Set.Icc c d \ s) = 0 := by
    have hbad : μ {x : ℝ | ¬ HasDerivAt H 0 x} = 0 :=
      (MeasureTheory.ae_iff).mp hderiv
    have hcd0 : μ ({c, d} : Set ℝ) = 0 := by
      have hmeas : MeasurableSet ({c, d} : Set ℝ) := by simp
      dsimp only [μ]
      rw [MeasureTheory.Measure.restrict_apply hmeas]
      have hvol : volume ({c, d} : Set ℝ) = 0 :=
        (show ({c, d} : Set ℝ).Finite by simp).measure_zero volume
      exact measure_mono_null Set.inter_subset_left hvol
    have hsub : Set.Icc c d \ s ⊆
        {x : ℝ | ¬ HasDerivAt H 0 x} ∪ ({c, d} : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxIcc, hxnot⟩
      by_cases hp : HasDerivAt H 0 x
      · right
        have hxnotIoo : ¬ x ∈ Set.Ioo c d := by
          intro hxi
          exact hxnot ⟨hp, hxi⟩
        have hxIcc' := hxIcc
        rcases hxIcc' with ⟨hxc, hxd⟩
        by_cases hcx : c < x
        · have hxd' : x = d := by
            have hnot : ¬ x < d := fun h => hxnotIoo ⟨hcx, h⟩
            exact le_antisymm hxd (le_of_not_gt hnot)
          simp [hxd']
        · have hxc' : x = c := by
            have hnot : ¬ c < x := hcx
            exact le_antisymm (le_of_not_gt hnot) hxc
          simp [hxc']
      · left
        exact hp
    have hzero : μ ({x : ℝ | ¬ HasDerivAt H 0 x} ∪ ({c, d} : Set ℝ)) = 0 :=
      MeasureTheory.measure_union_null hbad hcd0
    exact measure_mono_null hsub hzero
  have hrad : ∀ x ∈ s, ∃ R > 0,
      Metric.closedBall x R ⊆ Set.Icc c d ∧
      ∀ y ∈ Metric.closedBall x R, |H y - H x| ≤ η * |y - x| := by
    intro x hx
    rcases hx with ⟨hdiff, hxIoo⟩
    have hlittle : (fun h : ℝ => H (x + h) - H x - h • (0 : ℝ)) =o[nhds (0 : ℝ)] fun h : ℝ => h :=
      (hasDerivAt_iff_isLittleO_nhds_zero).mp hdiff
    have hev : ∀ᶠ h : ℝ in nhds (0 : ℝ), |H (x + h) - H x| ≤ η * |h| := by
      simpa using hlittle.bound hη
    have hmem : {h : ℝ | |H (x + h) - H x| ≤ η * |h|} ∈ nhds (0 : ℝ) := hev
    obtain ⟨ε, hε, hεprop⟩ := Metric.mem_nhds_iff.mp hmem
    rcases hxIoo with ⟨hcx, hxd⟩
    let m : ℝ := min (x - c) (d - x)
    have hm : 0 < m := lt_min (sub_pos.mpr hcx) (sub_pos.mpr hxd)
    let R : ℝ := min (ε / 2) (m / 2)
    have hRpos : 0 < R := lt_min (half_pos hε) (half_pos hm)
    refine ⟨R, hRpos, ?_, ?_⟩
    · intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq] at hy
      have hRltm : R < m := by
        have h1 : R ≤ m / 2 := min_le_right _ _
        have h2 : m / 2 < m := half_lt_self hm
        exact lt_of_le_of_lt h1 h2
      have hlt : |y - x| < m := lt_of_le_of_lt hy hRltm
      have hbounds := abs_lt.mp hlt
      have hm1 : m ≤ x - c := min_le_left _ _
      have hm2 : m ≤ d - x := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq] at hy
      have hRltε : R < ε := by
        have h1 : R ≤ ε / 2 := min_le_left _ _
        have h2 : ε / 2 < ε := half_lt_self hε
        exact lt_of_le_of_lt h1 h2
      have hlt : |y - x| < ε := lt_of_le_of_lt hy hRltε
      have hmem_ball : y - x ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        simpa using hlt
      have h := hεprop hmem_ball
      have hxy : x + (y - x) = y := by ring
      simpa [hxy] using h
  let Rf : ℝ → ℝ := fun x => if hx : x ∈ s then Classical.choose (hrad x hx) else 1
  have hRf_pos : ∀ x ∈ s, 0 < Rf x := by
    intro x hx
    have hspec := Classical.choose_spec (hrad x hx)
    simpa [Rf, dif_pos hx] using hspec.1
  have hRf_ball : ∀ x ∈ s, Metric.closedBall x (Rf x) ⊆ Set.Icc c d := by
    intro x hx
    have hspec := Classical.choose_spec (hrad x hx)
    simpa [Rf, dif_pos hx] using hspec.2.1
  have hRf_lip : ∀ x ∈ s, ∀ y ∈ Metric.closedBall x (Rf x),
      |H y - H x| ≤ η * |y - x| := by
    intro x hx
    have hspec := Classical.choose_spec (hrad x hx)
    simpa [Rf, dif_pos hx] using hspec.2.2
  let f : ℝ → Set ℝ := fun x => if x ∈ s then Set.Ioo 0 (Rf x) else ∅
  have hfine : ∀ x ∈ s, ∀ ε > 0, (f x ∩ Set.Ioo 0 ε).Nonempty := by
    intro x hx ε hε
    have hR := hRf_pos x hx
    refine ⟨min (Rf x / 2) (ε / 2), ?_, ?_⟩
    · have hmemR : min (Rf x / 2) (ε / 2) ∈ Set.Ioo 0 (Rf x) := by
        refine ⟨?_, ?_⟩
        · exact lt_min (half_pos hR) (half_pos hε)
        · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
      have hfx : f x = Set.Ioo 0 (Rf x) := by simp [f, hx]
      rw [hfx]
      exact hmemR
    · refine ⟨?_, ?_⟩
      · exact lt_min (half_pos hR) (half_pos hε)
      · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  by_cases hbig : d - c < δ
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hdcpos : 0 < d - c := sub_pos.mpr hcd
    simp [hbig]
    nlinarith [mul_nonneg (le_of_lt hη) (le_of_lt hdcpos)]
  · have hth_nonneg : 0 ≤ d - c - δ := by linarith
    obtain ⟨t, htc, hts, htf, hcover, hdisj⟩ :=
      Besicovitch.exists_disjoint_closedBall_covering_ae_of_finiteMeasure_aux μ f s hfine
    have htp_pos : ∀ p : ℝ × ℝ, p ∈ t → 0 < p.2 := by
      intro p hp
      have hps := hts p hp
      have hmem : p.2 ∈ f p.1 := htf p hp
      have hfx : f p.1 = Set.Ioo 0 (Rf p.1) := by simp [f, hps]
      rw [hfx] at hmem
      exact hmem.1
    have htp_lt : ∀ p : ℝ × ℝ, p ∈ t → p.2 < Rf p.1 := by
      intro p hp
      have hps := hts p hp
      have hmem : p.2 ∈ f p.1 := htf p hp
      have hfx : f p.1 = Set.Ioo 0 (Rf p.1) := by simp [f, hps]
      rw [hfx] at hmem
      exact hmem.2
    have htp_ball_sub : ∀ p : ℝ × ℝ, p ∈ t → Metric.closedBall p.1 p.2 ⊆ Set.Icc c d := by
      intro p hp
      exact subset_trans (Metric.closedBall_subset_closedBall (le_of_lt (htp_lt p hp)))
        (hRf_ball p.1 (hts p hp))
    have htp_lip : ∀ p : ℝ × ℝ, p ∈ t → ∀ y ∈ Metric.closedBall p.1 p.2,
        |H y - H p.1| ≤ η * |y - p.1| := by
      intro p hp y hy
      exact hRf_lip p.1 (hts p hp) y
        (Metric.closedBall_subset_closedBall (le_of_lt (htp_lt p hp)) hy)
    let U : Set ℝ := ⋃ p ∈ t, Metric.closedBall p.1 p.2
    have hU_sub : U ⊆ Set.Icc c d := by
      intro y hy
      simp only [U, Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨p, hp, hyb⟩
      exact htp_ball_sub p hp hyb
    have hcomp_null : μ (Set.Icc c d \ U) = 0 := by
      have hsub2 : Set.Icc c d \ U ⊆ (Set.Icc c d \ s) ∪ (s \ U) := by
        intro x hx
        rcases hx with ⟨hxI, hxnotU⟩
        by_cases hxs : x ∈ s
        · exact Or.inr ⟨hxs, hxnotU⟩
        · exact Or.inl ⟨hxI, hxs⟩
      have hcover2 : μ (s \ U) = 0 := by simpa [U] using hcover
      exact measure_mono_null hsub2 (MeasureTheory.measure_union_null hs_null hcover2)
    have hU_measure : μ U = ∑' p : ↥t, μ (Metric.closedBall p.1.1 p.1.2) := by
      have h := MeasureTheory.measure_biUnion (μ := μ) htc hdisj
        (fun p _ => Metric.isClosed_closedBall.measurableSet)
      simpa [U] using h
    have hU_eq_iUnion : U = ⋃ p : ↥t, Metric.closedBall p.1.1 p.1.2 := by
      ext y
      simp only [U, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p, hp, hy⟩
        exact ⟨⟨p, hp⟩, hy⟩
      · rintro ⟨p, hy⟩
        exact ⟨p.1, p.2, hy⟩
    have hU_meas : MeasurableSet U := by
      haveI : Countable ↥t := htc.to_subtype
      rw [hU_eq_iUnion]
      exact MeasurableSet.iUnion fun p => Metric.isClosed_closedBall.measurableSet
    have hIcc_meas : MeasurableSet (Set.Icc c d) := isClosed_Icc.measurableSet
    have hU_eq_Icc : μ U = μ (Set.Icc c d) := by
      have hunion : U ∪ (Set.Icc c d \ U) = Set.Icc c d := by
        ext x
        constructor
        · intro hx
          rcases hx with hxU | hxd
          · exact hU_sub hxU
          · exact hxd.1
        · intro hx
          by_cases hxU : x ∈ U
          · exact Or.inl hxU
          · exact Or.inr ⟨hx, hxU⟩
      have hdis : Disjoint U (Set.Icc c d \ U) := by
        rw [Set.disjoint_left]
        intro x hxU hxd
        exact hxd.2 hxU
      have hdiff_meas : MeasurableSet (Set.Icc c d \ U) := hIcc_meas.diff hU_meas
      calc μ U = μ U + 0 := by simp
        _ = μ U + μ (Set.Icc c d \ U) := by rw [hcomp_null]
        _ = μ (U ∪ (Set.Icc c d \ U)) := by rw [MeasureTheory.measure_union hdis hdiff_meas]
        _ = μ (Set.Icc c d) := by rw [hunion]
    have hμIcc : μ (Set.Icc c d) = ENNReal.ofReal (d - c) := by
      dsimp only [μ]
      rw [MeasureTheory.Measure.restrict_apply hIcc_meas, Set.inter_self, Real.volume_Icc]
    have hμball : ∀ p : ↥t,
        μ (Metric.closedBall p.1.1 p.1.2) = ENNReal.ofReal (2 * p.1.2) := by
      intro p
      have hsub := htp_ball_sub p.1 p.2
      have hmeasb : MeasurableSet (Metric.closedBall p.1.1 p.1.2) :=
        Metric.isClosed_closedBall.measurableSet
      dsimp only [μ]
      rw [MeasureTheory.Measure.restrict_apply hmeasb]
      have hinter : Metric.closedBall p.1.1 p.1.2 ∩ Set.Icc c d =
          Metric.closedBall p.1.1 p.1.2 := Set.inter_eq_left.mpr hsub
      rw [hinter, Real.volume_closedBall]
    have htsum : ∑' p : ↥t, ENNReal.ofReal (2 * p.1.2) = ENNReal.ofReal (d - c) := by
      calc ∑' p : ↥t, ENNReal.ofReal (2 * p.1.2)
          = ∑' p : ↥t, μ (Metric.closedBall p.1.1 p.1.2) := by
              apply tsum_congr
              intro p
              rw [hμball p]
        _ = μ U := hU_measure.symm
        _ = μ (Set.Icc c d) := hU_eq_Icc
        _ = ENNReal.ofReal (d - c) := hμIcc
    have hthreshold_lt : ENNReal.ofReal (d - c - δ) < ENNReal.ofReal (d - c) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hcd)).2 ?_
      linarith
    have hlt : ENNReal.ofReal (d - c - δ) <
        ∑' p : ↥t, ENNReal.ofReal (2 * p.1.2) := by
      rw [htsum]
      exact hthreshold_lt
    rw [ENNReal.tsum_eq_iSup_sum] at hlt
    obtain ⟨F, hFgt0⟩ := lt_iSup_iff.mp hlt
    have hFgt_sum : ENNReal.ofReal (d - c - δ) <
        ∑ p ∈ F, μ (Metric.closedBall p.1.1 p.1.2) := by
      simpa [hμball] using hFgt0
    let Sreal : ℝ := ∑ p ∈ F, 2 * p.1.2
    have hsum_ofReal : ∑ p ∈ F, μ (Metric.closedBall p.1.1 p.1.2) =
        ENNReal.ofReal Sreal := by
      have hnonneg : ∀ p ∈ F, 0 ≤ 2 * p.1.2 := by
        intro p hp
        have hp0 : 0 < p.1.2 := htp_pos p.1 p.2
        nlinarith
      rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
      apply Finset.sum_congr rfl
      intro p hp
      exact hμball p
    rw [hsum_ofReal] at hFgt_sum
    have hofpos : 0 < ENNReal.ofReal Sreal :=
      lt_of_le_of_lt (zero_le _) hFgt_sum
    have hSreal_pos : 0 < Sreal := ENNReal.ofReal_pos.mp hofpos
    have hFgt : d - c - δ < Sreal :=
      (ENNReal.ofReal_lt_ofReal_iff hSreal_pos).mp hFgt_sum
    have hend_left : ∀ p : ↥t,
        p.1.1 - p.1.2 ∈ Metric.closedBall p.1.1 p.1.2 := by
      intro p
      rw [Metric.mem_closedBall, Real.dist_eq]
      have h1 : (p.1.1 - p.1.2) - p.1.1 = -p.1.2 := by ring
      rw [h1, abs_neg, abs_of_pos (htp_pos p.1 p.2)]
    have hend_right : ∀ p : ↥t,
        p.1.1 + p.1.2 ∈ Metric.closedBall p.1.1 p.1.2 := by
      intro p
      rw [Metric.mem_closedBall, Real.dist_eq]
      have h1 : (p.1.1 + p.1.2) - p.1.1 = p.1.2 := by ring
      rw [h1, abs_of_pos (htp_pos p.1 p.2)]
    let C : Finset ℝ := F.image (fun p : ↥t => p.1.1)
    have hcenter_inj : Set.InjOn (fun p : ↥t => p.1.1) (↑F : Set ↥t) := by
      intro p hp q hq hcent
      change p.1.1 = q.1.1 at hcent
      by_contra hpq
      have hp_ball : p.1.1 ∈ Metric.closedBall p.1.1 p.1.2 := by
        rw [Metric.mem_closedBall]
        simpa using le_of_lt (htp_pos p.1 p.2)
      have hq_ball : p.1.1 ∈ Metric.closedBall q.1.1 q.1.2 := by
        rw [Metric.mem_closedBall, hcent]
        simpa using le_of_lt (htp_pos q.1 q.2)
      have hne_val : p.1 ≠ q.1 := by
        intro hval
        exact hpq (Subtype.ext hval)
      have hdis := hdisj p.2 q.2 hne_val
      exact (Set.disjoint_left.mp hdis) hp_ball hq_ball
    have hCcard : C.card = F.card := by
      dsimp only [C]
      exact Finset.card_image_of_injOn hcenter_inj
    let e := C.orderEmbOfFin hCcard
    have hex : ∀ i : Fin F.card, ∃ p ∈ F, p.1.1 = e i := by
      intro i
      have hmem : e i ∈ C := Finset.orderEmbOfFin_mem C hCcard i
      exact Finset.mem_image.mp hmem
    let pfun : Fin F.card → ↥t := fun i => Classical.choose (hex i)
    have hpfun_mem : ∀ i : Fin F.card, pfun i ∈ F := by
      intro i
      exact (Classical.choose_spec (hex i)).1
    have hpfun_center : ∀ i : Fin F.card, (pfun i).1.1 = e i := by
      intro i
      exact (Classical.choose_spec (hex i)).2
    let u : Fin F.card → ℝ := fun i => (pfun i).1.1 - (pfun i).1.2
    let v : Fin F.card → ℝ := fun i => (pfun i).1.1 + (pfun i).1.2
    have hpfun_inj : Function.Injective pfun := by
      intro i j hij
      apply e.injective
      rw [← hpfun_center i, ← hpfun_center j, hij]
    have hsum_len_F : (∑ i : Fin F.card, (v i - u i)) = Sreal := by
      have hsum_bij : (∑ i : Fin F.card, 2 * (pfun i).1.2) =
          ∑ p ∈ F, 2 * p.1.2 := by
        refine Finset.sum_bij (fun (i : Fin F.card) _ => pfun i) ?_ ?_ ?_ ?_
        · intro i hi
          exact hpfun_mem i
        · intro i hi j hj hij
          exact hpfun_inj hij
        · intro b hb
          have hbC : b.1.1 ∈ C := by
            dsimp only [C]
            exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
          have hbRange : b.1.1 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin C hCcard]
            simpa using hbC
          rcases hbRange with ⟨i, hi⟩
          have hcent : (pfun i).1.1 = b.1.1 := by
            rw [hpfun_center i, hi]
          have hpi_set : pfun i ∈ (↑F : Set ↥t) := by simpa using hpfun_mem i
          have hb_set : b ∈ (↑F : Set ↥t) := by simpa using hb
          have hpfun_eq : pfun i = b := hcenter_inj hpi_set hb_set hcent
          exact ⟨i, by simp, hpfun_eq⟩
        · intro i hi
          rfl
      calc (∑ i : Fin F.card, (v i - u i))
          = ∑ i : Fin F.card, 2 * (pfun i).1.2 := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp only [u, v]
              ring
        _ = ∑ p ∈ F, 2 * p.1.2 := hsum_bij
        _ = Sreal := rfl
    have hbounds : ∀ i : Fin F.card, c ≤ u i ∧ u i ≤ v i ∧ v i ≤ d := by
      intro i
      have hp_pos := htp_pos (pfun i).1 (pfun i).2
      have hsub := htp_ball_sub (pfun i).1 (pfun i).2
      have hleft_mem := hsub (hend_left (pfun i))
      have hright_mem := hsub (hend_right (pfun i))
      refine ⟨?_, ?_, ?_⟩
      · simpa [u] using hleft_mem.1
      · dsimp only [u, v]
        linarith
      · simpa [v] using hright_mem.2
    have hordered : ∀ i j : Fin F.card, i < j → v i ≤ u j := by
      intro i j hij
      have hcij : (pfun i).1.1 < (pfun j).1.1 := by
        rw [hpfun_center i, hpfun_center j]
        exact e.strictMono hij
      have hne : (pfun i).1 ≠ (pfun j).1 := by
        intro hval
        have hc_eq : (pfun i).1.1 = (pfun j).1.1 := by rw [hval]
        linarith
      have hdis := hdisj (pfun i).2 (pfun j).2 hne
      have hdisI : Disjoint
          (Set.Icc ((pfun i).1.1 - (pfun i).1.2) ((pfun i).1.1 + (pfun i).1.2))
          (Set.Icc ((pfun j).1.1 - (pfun j).1.2) ((pfun j).1.1 + (pfun j).1.2)) := by
        simpa only [Real.closedBall_eq_Icc] using hdis
      by_contra hnot
      have hle : (pfun j).1.1 - (pfun j).1.2 ≤
          (pfun i).1.1 + (pfun i).1.2 := by
        dsimp only [u, v] at hnot
        exact le_of_lt (not_le.mp hnot)
      let z : ℝ := max ((pfun i).1.1 - (pfun i).1.2)
        ((pfun j).1.1 - (pfun j).1.2)
      have hz1 : z ∈ Set.Icc ((pfun i).1.1 - (pfun i).1.2)
          ((pfun i).1.1 + (pfun i).1.2) := by
        refine ⟨le_max_left _ _, ?_⟩
        apply max_le
        · linarith [htp_pos (pfun i).1 (pfun i).2]
        · exact hle
      have hz2 : z ∈ Set.Icc ((pfun j).1.1 - (pfun j).1.2)
          ((pfun j).1.1 + (pfun j).1.2) := by
        refine ⟨le_max_right _ _, ?_⟩
        apply max_le
        · have hpi0 := htp_pos (pfun i).1 (pfun i).2
          have hpj0 := htp_pos (pfun j).1 (pfun j).2
          linarith
        · linarith [htp_pos (pfun j).1 (pfun j).2]
      exact (Set.disjoint_left.mp hdisI) hz1 hz2
    have hdeficit : d - c - ∑ i : Fin F.card, (v i - u i) < δ := by
      rw [hsum_len_F]
      linarith
    have hpoint : ∀ i : Fin F.card,
        |H (v i) - H (u i)| ≤ η * (v i - u i) := by
      intro i
      have hp_pos := htp_pos (pfun i).1 (pfun i).2
      have hright : |H (v i) - H (pfun i).1.1| ≤ η * |v i - (pfun i).1.1| := by
        apply htp_lip (pfun i).1 (pfun i).2
        simpa [v] using hend_right (pfun i)
      have hleft : |H (u i) - H (pfun i).1.1| ≤ η * |u i - (pfun i).1.1| := by
        apply htp_lip (pfun i).1 (pfun i).2
        simpa [u] using hend_left (pfun i)
      calc |H (v i) - H (u i)|
          = |(H (v i) - H (pfun i).1.1) + (H (pfun i).1.1 - H (u i))| := by
              congr 1
              ring
        _ ≤ |H (v i) - H (pfun i).1.1| + |H (pfun i).1.1 - H (u i)| := abs_add_le _ _
        _ = |H (v i) - H (pfun i).1.1| + |H (u i) - H (pfun i).1.1| := by
              rw [abs_sub_comm (H (pfun i).1.1) (H (u i))]
        _ ≤ η * |v i - (pfun i).1.1| + η * |u i - (pfun i).1.1| := add_le_add hright hleft
        _ = η * (v i - u i) := by
              dsimp only [u, v]
              have hvabs : |((pfun i).1.1 + (pfun i).1.2) - (pfun i).1.1| =
                  (pfun i).1.2 := by
                rw [show ((pfun i).1.1 + (pfun i).1.2) - (pfun i).1.1 =
                    (pfun i).1.2 by ring, abs_of_pos hp_pos]
              have huabs : |((pfun i).1.1 - (pfun i).1.2) - (pfun i).1.1| =
                  (pfun i).1.2 := by
                rw [show ((pfun i).1.1 - (pfun i).1.2) - (pfun i).1.1 =
                    -(pfun i).1.2 by ring, abs_neg, abs_of_pos hp_pos]
              rw [hvabs, huabs]
              ring
    have hvar : (∑ i : Fin F.card, |H (v i) - H (u i)|) ≤
        η * ∑ i : Fin F.card, (v i - u i) := by
      calc (∑ i : Fin F.card, |H (v i) - H (u i)|)
          ≤ ∑ i : Fin F.card, η * (v i - u i) :=
              Finset.sum_le_sum (fun i _ => hpoint i)
        _ = η * ∑ i : Fin F.card, (v i - u i) := by
              rw [Finset.mul_sum]
    have hsum_enn : (∑ p ∈ F, ENNReal.ofReal (2 * p.1.2)) =
        ENNReal.ofReal Sreal := by
      rw [← hsum_ofReal]
      apply Finset.sum_congr rfl
      intro p hp
      exact (hμball p).symm
    have hF_le_tsum : ENNReal.ofReal Sreal ≤ ENNReal.ofReal (d - c) := by
      rw [← hsum_enn]
      calc (∑ p ∈ F, ENNReal.ofReal (2 * p.1.2))
          ≤ ∑' p : ↥t, ENNReal.ofReal (2 * p.1.2) := by
              rw [ENNReal.tsum_eq_iSup_sum]
              exact le_iSup (fun G : Finset ↥t =>
                ∑ p ∈ G, ENNReal.ofReal (2 * p.1.2)) F
        _ = ENNReal.ofReal (d - c) := htsum
    have hSreal_le : Sreal ≤ d - c :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hcd.le)).mp hF_le_tsum
    have hmul_le : η * ∑ i : Fin F.card, (v i - u i) ≤ η * (d - c) := by
      rw [hsum_len_F]
      exact mul_le_mul_of_nonneg_left hSreal_le (le_of_lt hη)
    refine ⟨F.card, u, v, hbounds, hordered, hdeficit, hvar, hmul_le⟩
  /- @proof-region region.target-node.session.b6341cf1ba98786b end -/

end Statlib.Imported

