import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_616727769_bd4a7776_55682a83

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
theorem absolutely_continuous_deriv_zero_ae_constant_48b4b932 : ∀ (h : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval h a b)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      DifferentiableAt ℝ h x ∧ deriv h x = 0),
    h b = h a := by
  /- @proof-region region.target-node.session.95e6c12bf87a17b7 begin -/
  intro h a b hab hac hderiv
  rcases eq_or_lt_of_le hab with hEq | hlt
  · subst hEq
    rfl
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hab' : a ≤ b := hlt.le
    have hderiv_int : IntervalIntegrable (deriv h) volume a b :=
      hac.intervalIntegrable_deriv
    have hzero : deriv h =ᵐ[volume.restrict (Set.Icc a b)] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hderiv] with x hx
      exact hx.2
    have hzero_uIoc : deriv h =ᵐ[volume.restrict (Set.uIoc a b)] (fun _ : ℝ => (0 : ℝ)) := by
      refine hzero.filter_mono (ae_mono (Measure.restrict_mono ?_ le_rfl))
      rw [Set.uIoc_of_le hlt.le]
      exact Set.Ioc_subset_Icc_self
    have hint_zero : ∫ x in a..b, deriv h x = 0 := by
      rw [intervalIntegral.integral_congr_ae_restrict hzero_uIoc]
      simp
    rw [absolutelyContinuousOnInterval_iff] at hac
    have hbound : ∀ ε > (0 : ℝ), |h b - h a| ≤ ε * (b - a + 1) := by
      intro ε hε
      obtain ⟨δ, hδ, hAC⟩ := hac ε hε
      obtain ⟨n, l, r, hin, hdisj, hcomp, hsel⟩ :=
        finite_disjoint_covering_of_ae_zero_derivative_bd4a7776 h a b hlt hderiv ε δ hε hδ
      classical
      have partition_aux :
          ∀ (S : Finset (ℝ × ℝ)) (x : ℝ), x ≤ b →
            (∀ p ∈ S, x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) →
            (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
              Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2)) →
            ∃ G : Finset (ℝ × ℝ),
              (∀ p ∈ G, x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ∧
              (∀ p ∈ G, ∀ q ∈ G, p ≠ q →
                Disjoint (Set.Ioc p.1 p.2) (Set.Ioc q.1 q.2)) ∧
              ((∑ p ∈ G, (p.2 - p.1)) = (b - x) - ∑ p ∈ S, (p.2 - p.1)) ∧
              (|h b - h x| ≤
                (∑ p ∈ S, |h p.2 - h p.1|) + (∑ p ∈ G, |h p.2 - h p.1|)) := by
        intro S
        refine Finset.strongInductionOn S ?_
        intro S ih x hx0 hSbounds hSdisj
        by_cases hSe : S = ∅
        · subst S
          refine ⟨{(x, b)}, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rw [Finset.mem_singleton] at hp
            subst p
            exact ⟨le_rfl, hx0, le_rfl⟩
          · intro p hp q hq hpq
            rw [Finset.mem_singleton] at hp hq
            subst p
            subst q
            exact (hpq rfl).elim
          · simp [Finset.sum_singleton]
          · simp [Finset.sum_singleton]
        · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
          obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image S Prod.fst hne
          set T : Finset (ℝ × ℝ) := S.erase p with hTdef
          have hpT : p ∉ T := by simp [hTdef]
          have hTsub : T ⊆ S := by
            intro q hq
            rw [hTdef] at hq
            exact Finset.mem_of_mem_erase hq
          have hTssub : T ⊂ S := by
            simpa [hTdef] using Finset.erase_ssubset hpS
          have hp_bounds := hSbounds p hpS
          have hp_len : p.1 ≤ p.2 := hp_bounds.2.1
          have hp_rb : p.2 ≤ b := hp_bounds.2.2
          have hx_p1 : x ≤ p.1 := hp_bounds.1
          have hTbounds_x : ∀ q ∈ T, x ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b :=
            fun q hq => hSbounds q (hTsub hq)
          have hTdisj : ∀ q ∈ T, ∀ s ∈ T, q ≠ s →
              Disjoint (Set.Icc q.1 q.2) (Set.Icc s.1 s.2) :=
            fun q hq s hs hqs => hSdisj q (hTsub hq) s (hTsub hs) hqs
          by_cases hpdeg : p.1 = p.2
          · obtain ⟨G, hGb, hGd, hGsum, hGineq⟩ :=
              ih T hTssub x hx0 hTbounds_x hTdisj
            refine ⟨G, hGb, hGd, ?_, ?_⟩
            · have hSins : insert p T = S := by
                simpa [hTdef] using Finset.insert_erase hpS
              have hsumSlen : (∑ q ∈ S, (q.2 - q.1)) =
                  (p.2 - p.1) + ∑ q ∈ T, (q.2 - q.1) := by
                rw [← hSins]
                exact Finset.sum_insert hpT
              have hpzero : p.2 - p.1 = 0 := by linarith
              rw [hsumSlen, hpzero, zero_add]
              exact hGsum
            · have hSins : insert p T = S := by
                simpa [hTdef] using Finset.insert_erase hpS
              have hsumSabs : (∑ q ∈ S, |h q.2 - h q.1|) =
                  |h p.2 - h p.1| + ∑ q ∈ T, |h q.2 - h q.1| := by
                rw [← hSins]
                exact Finset.sum_insert hpT
              have hpabs : |h p.2 - h p.1| = 0 := by
                rw [← hpdeg]
                simp
              rw [hsumSabs, hpabs, zero_add]
              exact hGineq
          · have hpLt : p.1 < p.2 := lt_of_le_of_ne hp_len hpdeg
            have hp2_le_q1 : ∀ q ∈ T, p.2 ≤ q.1 := by
              intro q hq
              have hqS : q ∈ S := hTsub hq
              have hpqne : p ≠ q := by
                intro hpq
                apply hpT
                simpa [hpq] using hq
              have hd := hSdisj p hpS q hqS hpqne
              have hminq : p.1 ≤ q.1 := hpmin q hqS
              have hq12 : q.1 ≤ q.2 := (hSbounds q hqS).2.1
              have hp1_lt_q1 : p.1 < q.1 := by
                refine lt_of_le_of_ne hminq ?_
                intro heq
                have hp_mem : p.1 ∈ Set.Icc p.1 p.2 := ⟨le_rfl, hp_len⟩
                have hq_mem : p.1 ∈ Set.Icc q.1 q.2 := by
                  rw [heq]
                  exact ⟨le_rfl, hq12⟩
                exact Set.disjoint_left.mp hd hp_mem hq_mem
              have hnot : ¬ q.1 ≤ p.2 := by
                intro hle2
                have hp_mem : q.1 ∈ Set.Icc p.1 p.2 := ⟨hp1_lt_q1.le, hle2⟩
                have hq_mem : q.1 ∈ Set.Icc q.1 q.2 := ⟨le_rfl, hq12⟩
                exact Set.disjoint_left.mp hd hp_mem hq_mem
              exact le_of_lt (lt_of_not_ge hnot)
            have hTbounds_p2 : ∀ q ∈ T, p.2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b := by
              intro q hq
              exact ⟨hp2_le_q1 q hq, (hSbounds q (hTsub hq)).2.1,
                (hSbounds q (hTsub hq)).2.2⟩
            obtain ⟨G', hG'b, hG'd, hG'sum, hG'ineq⟩ :=
              ih T hTssub p.2 hp_rb hTbounds_p2 hTdisj
            have hq0_not : (x, p.1) ∉ G' := by
              intro hmem
              have hle := (hG'b (x, p.1) hmem).1
              linarith
            refine ⟨insert (x, p.1) G', ?_, ?_, ?_, ?_⟩
            · intro q hq
              rw [Finset.mem_insert] at hq
              rcases hq with rfl | hq'
              · exact ⟨le_rfl, hx_p1, le_trans hp_len hp_rb⟩
              · have hb' := hG'b q hq'
                exact ⟨le_trans hx_p1 (le_trans hpLt.le hb'.1), hb'.2.1, hb'.2.2⟩
            · intro q hq s hs hqs
              rw [Finset.mem_insert] at hq hs
              rcases hq with rfl | hq'
              · rcases hs with rfl | hs'
                · exact (hqs rfl).elim
                · apply Set.disjoint_left.mpr
                  intro y hyq hys
                  have hy_le : y ≤ p.1 := hyq.2
                  have hs_ge : p.2 ≤ s.1 := (hG'b s hs').1
                  have hs_lt : s.1 < y := hys.1
                  linarith
              · rcases hs with rfl | hs'
                · apply Set.disjoint_left.mpr
                  intro y hyq hy0
                  have hq_ge : p.2 ≤ q.1 := (hG'b q hq').1
                  have hq_lt : q.1 < y := hyq.1
                  have hy_le : y ≤ p.1 := hy0.2
                  linarith
                · exact hG'd q hq' s hs' hqs
            · have hSins : insert p T = S := by
                simpa [hTdef] using Finset.insert_erase hpS
              have hsumSlen : (∑ q ∈ S, (q.2 - q.1)) =
                  (p.2 - p.1) + ∑ q ∈ T, (q.2 - q.1) := by
                rw [← hSins]
                exact Finset.sum_insert hpT
              rw [Finset.sum_insert hq0_not, hsumSlen, hG'sum]
              ring
            · have hSins : insert p T = S := by
                simpa [hTdef] using Finset.insert_erase hpS
              have hsumSabs : (∑ q ∈ S, |h q.2 - h q.1|) =
                  |h p.2 - h p.1| + ∑ q ∈ T, |h q.2 - h q.1| := by
                rw [← hSins]
                exact Finset.sum_insert hpT
              rw [Finset.sum_insert hq0_not, hsumSabs]
              have htri : |h b - h x| ≤
                  |h b - h p.2| + |h p.2 - h p.1| + |h p.1 - h x| := by
                calc
                  |h b - h x| =
                      |(h b - h p.2) + (h p.2 - h p.1) + (h p.1 - h x)| := by
                        congr 1
                        ring
                  _ ≤ |(h b - h p.2) + (h p.2 - h p.1)| + |h p.1 - h x| :=
                      abs_add_le _ _
                  _ ≤ (|h b - h p.2| + |h p.2 - h p.1|) + |h p.1 - h x| := by
                      linarith [abs_add_le (h b - h p.2) (h p.2 - h p.1)]
              linarith
      let S : Finset (ℝ × ℝ) := Finset.univ.image (fun i : Fin n => (l i, r i))
      have hSboundsS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨i, -, rfl⟩ := hp
        exact hin i
      have hSdisjS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2) := by
        intro p hp q hq hpq
        rw [Finset.mem_image] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        exact hdisj i j (by intro hij; apply hpq; rw [hij])
      obtain ⟨G, hGb, hGd, hGsum, hGineq⟩ :=
        partition_aux S a hab' hSboundsS hSdisjS
      have hinj : Function.Injective (fun i : Fin n => (l i, r i)) := by
        intro i j hij
        by_contra hne
        have hd := hdisj i j hne
        have hp : l i ∈ Set.Icc (l i) (r i) := ⟨le_rfl, (hin i).2.1⟩
        have hq : l i ∈ Set.Icc (l j) (r j) := by
          have hl : l i = l j := congrArg Prod.fst hij
          have hr : r i = r j := congrArg Prod.snd hij
          rw [← hl, ← hr]
          exact hp
        exact Set.disjoint_left.mp hd hp hq
      have hsumSlen : (∑ p ∈ S, (p.2 - p.1)) = ∑ i : Fin n, (r i - l i) := by
        dsimp [S]
        rw [Finset.sum_image]
        intro i _ j _ hij
        exact hinj hij
      have hsumSabs : (∑ p ∈ S, |h p.2 - h p.1|) =
          ∑ i : Fin n, |h (r i) - h (l i)| := by
        dsimp [S]
        rw [Finset.sum_image]
        intro i _ j _ hij
        exact hinj hij
      let U : Set ℝ := ⋃ i : Fin n, Set.Icc (l i) (r i)
      have hUsub : U ⊆ Set.Icc a b := by
        intro x hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨i, hxi⟩ := hx
        exact ⟨le_trans (hin i).1 hxi.1, le_trans hxi.2 (hin i).2.2⟩
      have hUmeas : MeasurableSet U := by
        dsimp [U]
        exact MeasurableSet.iUnion (fun i : Fin n => measurableSet_Icc)
      have hsum_nonneg_fin : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ r i - l i := by
        intro i _
        exact sub_nonneg.mpr (hin i).2.1
      have hUvol : volume U = ENNReal.ofReal (∑ i : Fin n, (r i - l i)) := by
        have hpw : Pairwise (Function.onFun Disjoint (fun i : Fin n => Set.Icc (l i) (r i))) := by
          intro i j hij
          exact hdisj i j hij
        have hmeasU : volume U =
            ∑' i : Fin n, volume (Set.Icc (l i) (r i)) := by
          dsimp [U]
          exact MeasureTheory.measure_iUnion hpw (fun i : Fin n => measurableSet_Icc)
        rw [hmeasU]
        have htsum : (∑' i : Fin n, volume (Set.Icc (l i) (r i))) =
            ∑ i : Fin n, ENNReal.ofReal (r i - l i) := by
          simp [Real.volume_Icc]
        rw [htsum]
        rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg_fin]
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, (r i - l i) :=
        Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hin i).2.1)
      let C : Set ℝ := Set.Icc a b \ U
      have hcompC : volume C < ENNReal.ofReal δ := by
        simpa [C, U] using hcomp
      have hCmeas : MeasurableSet C := measurableSet_Icc.diff hUmeas
      have hIcc_eq : U ∪ C = Set.Icc a b := by
        ext x
        constructor
        · rintro (hx | ⟨hx, -⟩)
          · exact hUsub hx
          · exact hx
        · intro hx
          by_cases hxU : x ∈ U
          · exact Or.inl hxU
          · exact Or.inr ⟨hx, hxU⟩
      have hU_C_disj : Disjoint U C := by
        apply Set.disjoint_left.mpr
        intro x hxU hxC
        exact hxC.2 hxU
      have hmeas_add : volume U + volume C = volume (Set.Icc a b) := by
        rw [← MeasureTheory.measure_union hU_C_disj hCmeas, hIcc_eq]
      have hIcc_ne_top : volume (Set.Icc a b) ≠ ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      have hU_ne_top : volume U ≠ ⊤ := by
        rw [hUvol]
        exact ENNReal.ofReal_ne_top
      have hC_ne_top : volume C ≠ ⊤ :=
        ne_top_of_le_ne_top hIcc_ne_top (MeasureTheory.measure_mono Set.diff_subset)
      have htoReal_eq : (volume (Set.Icc a b)).toReal =
          (volume U).toReal + (volume C).toReal := by
        rw [← hmeas_add]
        rw [ENNReal.toReal_add hU_ne_top hC_ne_top]
      have hIcc_toReal : (volume (Set.Icc a b)).toReal = b - a := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (le_of_lt hpos)]
      have hU_toReal : (volume U).toReal = ∑ i : Fin n, (r i - l i) := by
        rw [hUvol, ENNReal.toReal_ofReal hsum_nonneg]
      have hC_toReal : (volume C).toReal =
          (b - a) - ∑ i : Fin n, (r i - l i) := by
        linarith
      have hcomp_real : (volume C).toReal < δ :=
        ENNReal.toReal_lt_of_lt_ofReal hcompC
      have hGapLt : (∑ p ∈ G, (p.2 - p.1)) < δ := by
        rw [hGsum, hsumSlen]
        linarith
      have htrue : True := trivial
      have htrue2 : True := trivial
      let m : ℕ := G.card
      let seq : ℕ → ℝ × ℝ := fun i =>
        if h : i < m then ((G.equivFin.symm ⟨i, h⟩ : ↥G) : ℝ × ℝ) else (a, b)
      let E : ℕ × (ℕ → ℝ × ℝ) := (m, seq)
      have hseq_eq : ∀ (i : ℕ) (hi : i < m),
          seq i = ((G.equivFin.symm ⟨i, hi⟩ : ↥G) : ℝ × ℝ) := by
        intro i hi
        simp [seq, hi]
      have hseq_mem : ∀ (i : ℕ) (hi : i < m), seq i ∈ G := by
        intro i hi
        rw [hseq_eq i hi]
        exact (G.equivFin.symm ⟨i, hi⟩ : ↥G).2
      have hEdisj : E ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
        refine ⟨?_, ?_⟩
        · intro i hi
          have hi' : i < m := Finset.mem_range.mp hi
          have hmem := hseq_mem i hi'
          have hb := hGb (seq i) hmem
          rw [Set.uIcc_of_le hab']
          exact ⟨⟨hb.1, le_trans hb.2.1 hb.2.2⟩,
            ⟨le_trans hb.1 hb.2.1, hb.2.2⟩⟩
        · intro i hi j hj hij
          have hi' : i < m := Finset.mem_range.mp hi
          have hj' : j < m := Finset.mem_range.mp hj
          have hmem_i := hseq_mem i hi'
          have hmem_j := hseq_mem j hj'
          have hseq_ne : seq i ≠ seq j := by
            intro heq
            have hval : (G.equivFin.symm ⟨i, hi'⟩ : ↥G) =
                G.equivFin.symm ⟨j, hj'⟩ := by
              apply Subtype.ext
              simpa [hseq_eq i hi', hseq_eq j hj'] using heq
            have hfin : (⟨i, hi'⟩ : Fin m) = ⟨j, hj'⟩ :=
              (G.equivFin.symm).injective hval
            exact hij (congrArg Fin.val hfin)
          have hdIoc := hGd (seq i) hmem_i (seq j) hmem_j hseq_ne
          have hui : Set.uIoc (seq i).1 (seq i).2 = Set.Ioc (seq i).1 (seq i).2 :=
            Set.uIoc_of_le (hGb (seq i) hmem_i).2.1
          have huj : Set.uIoc (seq j).1 (seq j).2 = Set.Ioc (seq j).1 (seq j).2 :=
            Set.uIoc_of_le (hGb (seq j) hmem_j).2.1
          change Disjoint (Set.uIoc (seq i).1 (seq i).2)
            (Set.uIoc (seq j).1 (seq j).2)
          rw [hui, huj]
          exact hdIoc
      have hsum_range_G : ∀ (f : ℝ × ℝ → ℝ),
          (∑ i ∈ Finset.range m, f (seq i)) = ∑ p ∈ G, f p := by
        intro f
        rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f (seq i)) m]
        have hstep : (∑ i : Fin m, f (seq (i : ℕ))) =
            ∑ x : ↥G, f (x : ℝ × ℝ) := by
          refine Fintype.sum_equiv G.equivFin.symm _ _ ?_
          intro i
          have hi : (i : ℕ) < m := i.isLt
          rw [hseq_eq (i : ℕ) hi]
        rw [hstep]
        rw [← Finset.sum_attach G f]
        simp
      have hlenE : (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < δ := by
        change (∑ i ∈ Finset.range m, dist (seq i).1 (seq i).2) < δ
        have hdist_sum : (∑ i ∈ Finset.range m, dist (seq i).1 (seq i).2) =
            ∑ i ∈ Finset.range m, ((seq i).2 - (seq i).1) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi' : i < m := Finset.mem_range.mp hi
          have hmem := hseq_mem i hi'
          have hle : (seq i).1 ≤ (seq i).2 := (hGb (seq i) hmem).2.1
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        rw [hdist_sum]
        rw [hsum_range_G (fun p : ℝ × ℝ => p.2 - p.1)]
        exact hGapLt
      have hvarE := hAC E hEdisj hlenE
      have hvar_gap : (∑ p ∈ G, |h p.2 - h p.1|) < ε := by
        rw [← hsum_range_G (fun p : ℝ × ℝ => |h p.2 - h p.1|)]
        have heq : (∑ i ∈ Finset.range m, |h (seq i).2 - h (seq i).1|) =
            ∑ i ∈ Finset.range m, dist (h (seq i).1) (h (seq i).2) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Real.dist_eq, abs_sub_comm]
        rw [heq]
        simpa [E] using hvarE
      have hfinal : |h b - h a| ≤ ε * (b - a) + ε := by
        rw [hsumSabs] at hGineq
        linarith
      have htarget : |h b - h a| ≤ ε * (b - a + 1) := by
        have hring : ε * (b - a + 1) = ε * (b - a) + ε := by ring
        linarith
      exact htarget
    have hC : 0 < b - a + 1 := by linarith
    have habs_le : |h b - h a| ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro η hη
      have hε : 0 < η / (b - a + 1) := div_pos hη hC
      have hb := hbound (η / (b - a + 1)) hε
      have hmul : η / (b - a + 1) * (b - a + 1) = η := by
        field_simp [ne_of_gt hC]
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _)))
  /- @proof-region region.target-node.session.95e6c12bf87a17b7 end -/

end Statlib.Imported

