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
theorem vitali_cover_finite_gaps_measure_8365608e : ∀ (a b : ℝ) (hab : a < b)
    (Z : Set ℝ) (hZ : volume Z = 0)
    (l r : ℕ → ℝ)
    (hl_sub : ∀ n : ℕ, Set.Icc (l n) (r n) ⊆ Set.Icc a b)
    (hlr : ∀ n : ℕ, l n ≤ r n)
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (Set.Icc (l i) (r i)) (Set.Icc (l j) (r j)))
    (hcover : Set.Ioo a b ⊆ (⋃ n : ℕ, Set.Icc (l n) (r n)) ∪ Z)
    (η : ℝ) (hη : 0 < η),
    ∃ (F : Finset ℕ) (m : ℕ) (u v : Fin m → ℝ),
      (∀ i : Fin m, a ≤ u i ∧ u i < v i ∧ v i ≤ b) ∧
      (∀ i j : Fin m, i ≠ j → v i ≤ u j ∨ v j ≤ u i) ∧
      (∑ i : Fin m, (v i - u i) < η) ∧
      (∀ x : ℝ, a < x → x < b →
        (∃ n ∈ F, x ∈ Set.Icc (l n) (r n)) ∨
          (∃ i : Fin m, x ∈ Set.Ioo (u i) (v i))) := by
  /- @proof-region region.target-node.session.9d7e6ced81885966 begin -/
  intro a b hab Z hZ l r hl_sub hlr hdisj hcover η hη
  let I : ℕ → Set ℝ := fun n => Set.Icc (l n) (r n)
  let U : ℕ → Set ℝ := fun N => ⋃ k : {k : ℕ // N ≤ k}, I k.1
  have hImeas : ∀ n : ℕ, MeasurableSet (I n) := fun n => measurableSet_Icc
  have hUmeas : ∀ N : ℕ, MeasurableSet (U N) := by
    intro N
    exact MeasurableSet.iUnion (fun k => hImeas k.1)
  have hUanti : Antitone U := by
    intro M N hMN x hx
    simp only [U, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨⟨k, hk⟩, hxk⟩
    exact ⟨⟨k, le_trans hMN hk⟩, hxk⟩
  have hUfinite : ∃ N : ℕ, volume (U N) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    have hsub : U 0 ⊆ Set.Icc a b := by
      intro x hx
      simp only [U, Set.mem_iUnion] at hx
      rcases hx with ⟨⟨k, _⟩, hxk⟩
      exact hl_sub k hxk
    have hle : volume (U 0) ≤ ENNReal.ofReal (b - a) := by
      simpa [Real.volume_Icc] using (measure_mono (μ := volume) hsub)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hInterEmpty : (⋂ N : ℕ, U N) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Set.mem_iInter] at hx
    have h0 := hx 0
    simp only [U, Set.mem_iUnion] at h0
    rcases h0 with ⟨⟨k, _⟩, hxk⟩
    have h1 := hx (k + 1)
    simp only [U, Set.mem_iUnion] at h1
    rcases h1 with ⟨⟨j, hj⟩, hxj⟩
    have hne : k ≠ j := by omega
    exact (Set.disjoint_left.mp (hdisj k j hne)) hxk hxj
  have hlim : Tendsto (fun N : ℕ => volume (U N)) atTop
      (nhds (volume (⋂ N : ℕ, U N))) := by
    refine MeasureTheory.tendsto_measure_iInter_atTop ?_ hUanti hUfinite
    intro N
    exact (hUmeas N).nullMeasurableSet
  simp only [hInterEmpty, measure_empty] at hlim
  have hev : ∀ᶠ N in atTop, volume (U N) < ENNReal.ofReal η :=
    hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have htail : volume (U N) < ENNReal.ofReal η := hN N le_rfl
  classical
  let F : Finset ℕ := Finset.range N
  let C : Set ℝ := ⋃ n ∈ F, I n
  let R : Set ℝ := ⋃ n : {n : ℕ // n ∉ F}, I n.1
  have hR_eq_U : R = U N := by
    ext x
    constructor
    · intro hx
      simp only [R, U, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨⟨n, hn⟩, hxn⟩
      have hNn : N ≤ n := by
        simp only [F, Finset.mem_range, not_lt] at hn
        exact hn
      exact ⟨⟨n, hNn⟩, hxn⟩
    · intro hx
      simp only [R, U, Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨⟨n, hNn⟩, hxn⟩
      refine ⟨⟨n, ?_⟩, hxn⟩
      simp only [F, Finset.mem_range, not_lt]
      exact hNn
  have hRvol : volume R < ENNReal.ofReal η := by
    rw [hR_eq_U]
    exact htail
  let S : Finset ℝ := ({a, b} : Finset ℝ) ∪
    F.biUnion (fun n => ({l n, r n} : Finset ℝ))
  have hS_sub : ∀ z ∈ S, a ≤ z ∧ z ≤ b := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion] at hz
    rcases hz with (hz | ⟨n, _, hzn⟩)
    · rcases hz with rfl | rfl
      · exact ⟨le_rfl, le_of_lt hab⟩
      · exact ⟨le_of_lt hab, le_rfl⟩
    · rcases hzn with rfl | rfl
      · exact hl_sub n ⟨le_rfl, hlr n⟩
      · exact hl_sub n ⟨hlr n, le_rfl⟩
  have hpair_sub : ({a, b} : Finset ℝ) ⊆ S := by
    intro z hz
    exact Finset.mem_union_left _ hz
  have hcard : 2 ≤ S.card := by
    calc (2 : ℕ) = ({a, b} : Finset ℝ).card := by
          simp [hab.ne]
      _ ≤ S.card := Finset.card_le_card hpair_sub
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let eIso : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have heIso_eq : ∀ i : Fin S.card, (eIso i : ℝ) = e i :=
    fun i => Finset.coe_orderIsoOfFin_apply S rfl i
  have he_mem : ∀ i : Fin S.card, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have he_ab : ∀ i : Fin S.card, a ≤ e i ∧ e i ≤ b := fun i => hS_sub (e i) (he_mem i)
  let G : Type := {p : Fin S.card × Fin S.card //
    p.1.val + 1 = p.2.val ∧
      ∃ x : ℝ, e p.1 < x ∧ x < e p.2 ∧ x ∉ C}
  let m : ℕ := Fintype.card G
  let eqG : G ≃ Fin m := Fintype.equivFin G
  let pAt : Fin m → G := fun i => eqG.symm i
  let u : Fin m → ℝ := fun i => e (pAt i).1.1
  let v : Fin m → ℝ := fun i => e (pAt i).1.2
  have hno_between : ∀ (p : G) (z : S),
      ¬ (e p.1.1 < (z : ℝ) ∧ (z : ℝ) < e p.1.2) := by
    intro p z hz
    let zi : Fin S.card := eIso.symm z
    have hzi : (eIso zi : ℝ) = (z : ℝ) := by
      rw [show eIso zi = z from eIso.apply_symm_apply z]
    have hz_eq : e zi = (z : ℝ) := by rw [← heIso_eq zi, hzi]
    have hz1 : e p.1.1 < e zi := by simpa [hz_eq] using hz.1
    have hz2 : e zi < e p.1.2 := by simpa [hz_eq] using hz.2
    have hlt1 : p.1.1 < zi := (e.lt_iff_lt).mp hz1
    have hlt2 : zi < p.1.2 := (e.lt_iff_lt).mp hz2
    have hp : p.1.1.val + 1 = p.1.2.val := p.2.1
    have hval1 : p.1.1.val < zi.val := Fin.lt_def.mp hlt1
    have hval2 : zi.val < p.1.2.val := Fin.lt_def.mp hlt2
    omega
  have hgap_disjoint_C : ∀ p : G,
      Disjoint (Set.Ioo (e p.1.1) (e p.1.2)) C := by
    intro p
    rw [Set.disjoint_left]
    intro y hy hyC
    rcases p.2.2 with ⟨x, hx1, hx2, hxC⟩
    simp only [C, Set.mem_iUnion] at hyC
    rcases hyC with ⟨n, hn, hyI⟩
    have hy_left : e p.1.1 < y := hy.1
    have hy_right : y < e p.1.2 := hy.2
    have hlS : l n ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion]
      exact Or.inr ⟨n, hn, Or.inl rfl⟩
    have hrS : r n ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion]
      exact Or.inr ⟨n, hn, Or.inr rfl⟩
    have hl_le : l n ≤ e p.1.1 := by
      by_contra h
      have hlt : e p.1.1 < l n := lt_of_not_ge h
      have hlt2 : l n < e p.1.2 := lt_of_le_of_lt hyI.1 hy_right
      exact hno_between p ⟨l n, hlS⟩ ⟨hlt, hlt2⟩
    have hr_ge : e p.1.2 ≤ r n := by
      by_contra h
      have hlt : r n < e p.1.2 := lt_of_not_ge h
      have hlt1 : e p.1.1 < r n := lt_of_lt_of_le hy_left hyI.2
      exact hno_between p ⟨r n, hrS⟩ ⟨hlt1, hlt⟩
    have hxI : x ∈ I n :=
      ⟨le_trans hl_le (le_of_lt hx1), le_trans (le_of_lt hx2) hr_ge⟩
    exact hxC (by
      simp only [C, Set.mem_iUnion]
      exact ⟨n, hn, hxI⟩)
  refine ⟨F, m, u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp : (pAt i).1.1.val + 1 = (pAt i).1.2.val := (pAt i).2.1
    have huv : e (pAt i).1.1 < e (pAt i).1.2 := by
      rw [e.lt_iff_lt]
      rw [Fin.lt_def]
      omega
    have hpa := he_ab (pAt i).1.1
    have hpb := he_ab (pAt i).1.2
    exact ⟨hpa.1, huv, hpb.2⟩
  · intro i j hij
    have hpi : (pAt i).1.1.val + 1 = (pAt i).1.2.val := (pAt i).2.1
    have hpj : (pAt j).1.1.val + 1 = (pAt j).1.2.val := (pAt j).2.1
    have hne_first : (pAt i).1.1.val ≠ (pAt j).1.1.val := by
      intro h
      have hsecond : (pAt i).1.2.val = (pAt j).1.2.val := by omega
      have hpair : (pAt i).1 = (pAt j).1 :=
        Prod.ext (Fin.ext h) (Fin.ext hsecond)
      have hp_eq : pAt i = pAt j := Subtype.ext hpair
      exact hij (eqG.symm.injective hp_eq)
    rcases lt_or_gt_of_ne hne_first with hlt | hgt
    · left
      have hval : (pAt i).1.2.val ≤ (pAt j).1.1.val := by omega
      have hfin : (pAt i).1.2 ≤ (pAt j).1.1 := Fin.le_def.mpr hval
      exact e.le_iff_le.mpr hfin
    · right
      have hval : (pAt j).1.2.val ≤ (pAt i).1.1.val := by omega
      have hfin : (pAt j).1.2 ≤ (pAt i).1.1 := Fin.le_def.mpr hval
      exact e.le_iff_le.mpr hfin
  · let gaps : Set ℝ := ⋃ p : G, Set.Ioo (e p.1.1) (e p.1.2)
    have hpos_p : ∀ p : G, e p.1.1 < e p.1.2 := by
      intro p
      rw [e.lt_iff_lt, Fin.lt_def]
      have hp : p.1.1.val + 1 = p.1.2.val := p.2.1
      omega
    have hpairG : ∀ p q : G, p ≠ q →
        Disjoint (Set.Ioo (e p.1.1) (e p.1.2))
          (Set.Ioo (e q.1.1) (e q.1.2)) := by
      intro p q hpq
      rw [Set.disjoint_left]
      intro y hyp hyq
      have hne_val : p.1.1.val ≠ q.1.1.val := by
        intro h
        have hp2 : p.1.2.val = q.1.2.val := by
          have hp : p.1.1.val + 1 = p.1.2.val := p.2.1
          have hq : q.1.1.val + 1 = q.1.2.val := q.2.1
          omega
        have hpair : p.1 = q.1 := Prod.ext (Fin.ext h) (Fin.ext hp2)
        exact hpq (Subtype.ext hpair)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hleval : p.1.2.val ≤ q.1.1.val := by
          have hp : p.1.1.val + 1 = p.1.2.val := p.2.1
          omega
        have hfin : p.1.2 ≤ q.1.1 := Fin.le_def.mpr hleval
        have hle : e p.1.2 ≤ e q.1.1 := e.le_iff_le.mpr hfin
        linarith [hyp.2, hyq.1]
      · have hleval : q.1.2.val ≤ p.1.1.val := by
          have hq : q.1.1.val + 1 = q.1.2.val := q.2.1
          omega
        have hfin : q.1.2 ≤ p.1.1 := Fin.le_def.mpr hleval
        have hle : e q.1.2 ≤ e p.1.1 := e.le_iff_le.mpr hfin
        linarith [hyq.2, hyp.1]
    have hgaps_sub : gaps ⊆ R ∪ Z := by
      intro y hy
      simp only [gaps, Set.mem_iUnion] at hy
      rcases hy with ⟨p, hyp⟩
      have h_notC : y ∉ C := fun hyC =>
        (Set.disjoint_left.mp (hgap_disjoint_C p)) hyp hyC
      have hay : a < y := lt_of_le_of_lt (he_ab p.1.1).1 hyp.1
      have hyb : y < b := lt_of_lt_of_le hyp.2 (he_ab p.1.2).2
      rcases hcover ⟨hay, hyb⟩ with hyUnion | hyZ
      · left
        simp only [R, Set.mem_iUnion] at hyUnion ⊢
        rcases hyUnion with ⟨n, hyn⟩
        by_cases hnF : n ∈ F
        · exact False.elim (h_notC (by
            simp only [C, Set.mem_iUnion]
            exact ⟨n, hnF, hyn⟩))
        · exact ⟨⟨n, hnF⟩, hyn⟩
      · exact Or.inr hyZ
    have hmeasIoo : ∀ p : G,
        MeasurableSet (Set.Ioo (e p.1.1) (e p.1.2)) := fun p => measurableSet_Ioo
    have hvol_gaps : volume gaps =
        ∑ p : G, ENNReal.ofReal (e p.1.2 - e p.1.1) := by
      simp only [gaps]
      rw [measure_iUnion hpairG hmeasIoo]
      rw [tsum_fintype]
      simp only [Real.volume_Ioo]
    have hgaps_le : volume gaps ≤ volume (R ∪ Z) := measure_mono hgaps_sub
    have hunion_le : volume (R ∪ Z) ≤ volume R + volume Z :=
      MeasureTheory.measure_union_le (μ := volume) R Z
    have hgaps_lt : volume gaps < ENNReal.ofReal η := by
      calc volume gaps ≤ volume (R ∪ Z) := hgaps_le
        _ ≤ volume R + volume Z := hunion_le
        _ = volume R := by rw [hZ, add_zero]
        _ < ENNReal.ofReal η := hRvol
    have hnonneg : ∀ i : Fin m, 0 ≤ v i - u i := by
      intro i
      have hp : u i < v i := hpos_p (pAt i)
      exact le_of_lt (sub_pos.mpr hp)
    have hsum_equiv : (∑ i : Fin m, ENNReal.ofReal (v i - u i))
        = ∑ p : G, ENNReal.ofReal (e p.1.2 - e p.1.1) := by
      refine Finset.sum_equiv (eqG.symm) ?_ ?_
      · intro i
        simp
      · intro i _
        simp [u, v, pAt]
    have hvol_gaps_sum : volume gaps =
        ∑ i : Fin m, ENNReal.ofReal (v i - u i) := by
      rw [hvol_gaps, ← hsum_equiv]
    have hsum_lt : (∑ i : Fin m, ENNReal.ofReal (v i - u i)) <
        ENNReal.ofReal η := by
      rw [← hvol_gaps_sum]
      exact hgaps_lt
    have hofReal_sum : ENNReal.ofReal (∑ i : Fin m, (v i - u i))
        = ∑ i : Fin m, ENNReal.ofReal (v i - u i) :=
      ENNReal.ofReal_sum_of_nonneg (by intro i _; exact hnonneg i)
    have hOfRealLt : ENNReal.ofReal (∑ i : Fin m, (v i - u i)) <
        ENNReal.ofReal η := by
      rw [hofReal_sum]
      exact hsum_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mp hOfRealLt
  · intro x hax hxb
    by_cases hxC : x ∈ C
    · left
      simp only [C, Set.mem_iUnion] at hxC
      rcases hxC with ⟨n, hn, hxI⟩
      exact ⟨n, hn, hxI⟩
    · right
      have hxS : x ∉ S := by
        intro hxmem
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion] at hxmem
        rcases hxmem with hxab | ⟨n, hn, hxn⟩
        · rcases hxab with rfl | rfl <;> linarith
        · rcases hxn with rfl | rfl
          · apply hxC
            simp only [C, Set.mem_iUnion]
            refine ⟨n, hn, ?_⟩
            exact ⟨le_rfl, hlr n⟩
          · apply hxC
            simp only [C, Set.mem_iUnion]
            refine ⟨n, hn, ?_⟩
            exact ⟨hlr n, le_rfl⟩
      have hex_index : ∀ z ∈ S, ∃ i : Fin S.card, e i = z := by
        intro z hz
        let zi : Fin S.card := eIso.symm ⟨z, hz⟩
        refine ⟨zi, ?_⟩
        have hzi : (eIso zi : ℝ) = z := by
          rw [show eIso zi = (⟨z, hz⟩ : S) from eIso.apply_symm_apply _]
        rw [← heIso_eq zi, hzi]
      have haS : a ∈ S := by simp [S]
      have hbS : b ∈ S := by simp [S]
      rcases hex_index a haS with ⟨ia, hia⟩
      rcases hex_index b hbS with ⟨ib, hib⟩
      let Pset : Finset (Fin S.card) :=
        Finset.univ.filter (fun i => e i < x)
      have hPne : Pset.Nonempty := by
        refine ⟨ia, ?_⟩
        simp [Pset, hia, hax]
      let j : Fin S.card := Pset.max' hPne
      have hjmem : j ∈ Pset := Finset.max'_mem Pset hPne
      have hjx : e j < x := by simpa [Pset] using hjmem
      have hjnextlt : j.val + 1 < S.card := by
        have hjlt : j.val < S.card := j.isLt
        by_contra h
        have heq : j.val + 1 = S.card := by omega
        have hib_le_j : ib ≤ j := by
          rw [Fin.le_def]
          omega
        have hb_le_ej : b ≤ e j := by
          have := e.le_iff_le.mpr hib_le_j
          simpa [hib] using this
        linarith
      let jnext : Fin S.card := ⟨j.val + 1, hjnextlt⟩
      have hxjnext : x < e jnext := by
        by_contra h
        have hle : e jnext ≤ x := le_of_not_gt h
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hjnextmem : jnext ∈ Pset := by simp [Pset, hlt]
          have hle_max : jnext ≤ j := Finset.le_max' Pset jnext hjnextmem
          have hval : jnext.val ≤ j.val := Fin.le_def.mp hle_max
          have hjnextval : jnext.val = j.val + 1 := rfl
          omega
        · exact hxS (by simpa [heq] using he_mem jnext)
      let p : G := ⟨(j, jnext), by
        refine ⟨rfl, ?_⟩
        exact ⟨x, hjx, hxjnext, hxC⟩⟩
      refine ⟨eqG p, ?_⟩
      change u (eqG p) < x ∧ x < v (eqG p)
      constructor
      · simpa [u, pAt] using hjx
      · simpa [v, pAt] using hxjnext
  /- @proof-region region.target-node.session.9d7e6ced81885966 end -/

end Statlib.Imported

