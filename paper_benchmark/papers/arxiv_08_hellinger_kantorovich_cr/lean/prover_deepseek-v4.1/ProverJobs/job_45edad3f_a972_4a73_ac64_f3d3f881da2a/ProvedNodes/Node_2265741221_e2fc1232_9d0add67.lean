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
theorem absolutely_continuous_on_interval_image_null_e2fc1232 : ∀ (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (N : Set ℝ) (hN : volume N = 0),
    volume (f '' (N ∩ Set.Icc a b)) = 0 := by
  /- @proof-region region.target-node.session.be664b9dc8467fed begin -/
  classical
  intro f a b hab hac N hN
  by_cases h_eq : a = b
  · subst b
    refine measure_mono_null (μ := volume) ?_ (by simp : volume ({f a} : Set ℝ) = 0)
    rintro y ⟨x, hx, rfl⟩
    have hx' : x = a := by simpa [Set.mem_Icc] using hx.2
    subst x
    simp
  · have hab_lt : a < b := lt_of_le_of_ne hab h_eq
    have hcont : ContinuousOn f (Set.Icc a b) := by
      simpa [Set.uIcc_of_le hab] using hac.continuousOn
    have hbound : ∀ η : ℝ, 0 < η → volume (f '' (N ∩ Set.Icc a b)) ≤ ENNReal.ofReal η := by
      intro η hη
      let ε : ℝ := η / 2
      have hε : 0 < ε := by positivity
      obtain ⟨δ, hδ, hAC⟩ := (absolutelyContinuousOnInterval_iff f a b).mp hac ε hε
      have hU_exists : ∃ U : Set ℝ, N ∩ Set.Ioo a b ⊆ U ∧ IsOpen U ∧ U ⊆ Set.Ioo a b ∧ volume U < ENNReal.ofReal δ := by
        let M : Set ℝ := toMeasurable volume (N ∩ Set.Ioo a b)
        have hMmeas : MeasurableSet M := measurableSet_toMeasurable volume (N ∩ Set.Ioo a b)
        have hMzero : volume M = 0 := by
          rw [show M = toMeasurable volume (N ∩ Set.Ioo a b) from rfl, measure_toMeasurable]
          exact measure_mono_null Set.inter_subset_left hN
        have hMr : volume M < ENNReal.ofReal δ := by
          rw [hMzero]
          exact ENNReal.ofReal_pos.mpr hδ
        obtain ⟨U₀, hMU₀, hU₀open, hU₀vol⟩ :=
          MeasureTheory.Measure.OuterRegular.outerRegular hMmeas (ENNReal.ofReal δ) hMr
        refine ⟨U₀ ∩ Set.Ioo a b, ?_, hU₀open.inter isOpen_Ioo, Set.inter_subset_right, ?_⟩
        · intro x hx
          exact ⟨hMU₀ (subset_toMeasurable volume (N ∩ Set.Ioo a b) hx), hx.2⟩
        · exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU₀vol
      obtain ⟨U, hNU, hUopen, hUsub, hUvol⟩ := hU_exists
      let ι := {C : Set ℝ // ∃ x ∈ U, C = connectedComponentIn U x}
      let Cs : ι → Set ℝ := fun C => C.1
      have hCs_open : ∀ i : ι, IsOpen (Cs i) := by
        intro i
        rcases i.2 with ⟨x, hx, hi⟩
        simpa [Cs, hi] using hUopen.connectedComponentIn (F := U) (x := x)
      have hCs_nonempty : ∀ i : ι, (Cs i).Nonempty := by
        intro i
        rcases i.2 with ⟨x, hx, hi⟩
        simpa [Cs, hi] using connectedComponentIn_nonempty_iff.mpr hx
      have hCs_disj : Pairwise (Function.onFun Disjoint Cs) := by
        intro i j hij
        change Disjoint (Cs i) (Cs j)
        have hne : i.1 ≠ j.1 := fun heq => hij (Subtype.ext heq)
        rw [Set.disjoint_left]
        intro z hzi hzj
        rcases i.2 with ⟨xi, hxi, hi⟩
        rcases j.2 with ⟨xj, hxj, hj⟩
        have hzi' : z ∈ connectedComponentIn U xi := by simpa [Cs, hi] using hzi
        have hzj' : z ∈ connectedComponentIn U xj := by simpa [Cs, hj] using hzj
        have h1 : connectedComponentIn U xi = connectedComponentIn U z := connectedComponentIn_eq hzi'
        have h2 : connectedComponentIn U xj = connectedComponentIn U z := connectedComponentIn_eq hzj'
        apply hne
        exact hi.trans (h1.trans h2.symm) |>.trans hj.symm
      haveI : Countable ι :=
        Pairwise.countable_of_isOpen_disjoint hCs_disj hCs_open hCs_nonempty
      have hCs_union : (⋃ i : ι, Cs i) = U := by
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
          rcases i.2 with ⟨xi, hxi, hieq⟩
          rw [show Cs i = connectedComponentIn U xi from hieq] at hi
          exact connectedComponentIn_subset U xi hi
        · intro hx
          refine Set.mem_iUnion.mpr ⟨⟨connectedComponentIn U x, x, hx, rfl⟩, ?_⟩
          exact mem_connectedComponentIn hx
      let α : ι → ℝ := fun i => sInf (Cs i)
      let β : ι → ℝ := fun i => sSup (Cs i)
      have hCs_eq_Ioo : ∀ i : ι, Cs i = Set.Ioo (α i) (β i) := by
        intro i
        let C := Cs i
        rcases i.2 with ⟨x, hx, hi⟩
        have hCeq : C = connectedComponentIn U x := hi
        have hCsub : C ⊆ U := by
          rw [hCeq]
          exact connectedComponentIn_subset U x
        have hCopen : IsOpen C := hCs_open i
        have hCne : C.Nonempty := hCs_nonempty i
        have hbddBelow : BddBelow C :=
          ⟨a, fun y hy => le_of_lt (hUsub (hCsub hy)).1⟩
        have hbddAbove : BddAbove C :=
          ⟨b, fun y hy => le_of_lt (hUsub (hCsub hy)).2⟩
        have hCpre : IsPreconnected C := by
          rw [hCeq]
          exact isPreconnected_connectedComponentIn
        have hCord : C.OrdConnected := hCpre.ordConnected
        have hsub : C ⊆ Set.Ioo (sInf C) (sSup C) := by
          intro y hy
          have hy_le_inf : sInf C ≤ y := csInf_le hbddBelow hy
          have hsup_le : y ≤ sSup C := le_csSup hbddAbove hy
          have hleft : sInf C < y := by
            refine lt_of_le_of_ne hy_le_inf ?_
            intro hEq
            obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hCopen) y hy
            have hzmem : y - r / 2 ∈ C := by
              apply hball
              rw [Metric.mem_ball, Real.dist_eq]
              have hr2 : 0 < r / 2 := by linarith
              have hsub' : y - r / 2 - y = -(r / 2) := by ring
              rw [hsub', abs_neg, abs_of_pos hr2]
              linarith
            have := csInf_le hbddBelow hzmem
            linarith
          have hright : y < sSup C := by
            refine lt_of_le_of_ne hsup_le ?_
            intro hEq
            obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hCopen) y hy
            have hzmem : y + r / 2 ∈ C := by
              apply hball
              rw [Metric.mem_ball, Real.dist_eq]
              have hr2 : 0 < r / 2 := by linarith
              have hsub' : y + r / 2 - y = r / 2 := by ring
              rw [hsub', abs_of_pos hr2]
              linarith
            have := le_csSup hbddAbove hzmem
            linarith
          exact ⟨hleft, hright⟩
        have hsup : Set.Ioo (sInf C) (sSup C) ⊆ C := by
          intro y hy
          obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt hCne hy.1
          obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup hCne hy.2
          exact (Set.ordConnected_iff.mp hCord u huC v hvC (le_of_lt (lt_trans huy hyv)))
            ⟨le_of_lt huy, le_of_lt hyv⟩
        exact Set.Subset.antisymm hsub hsup
      have hCs_meas : ∀ i : ι, MeasurableSet (Cs i) := by
        intro i
        rw [hCs_eq_Ioo i]
        exact measurableSet_Ioo
      have hCs_vol : ∀ i : ι, volume (Cs i) = ENNReal.ofReal (β i - α i) := by
        intro i
        rw [hCs_eq_Ioo i, Real.volume_Ioo]
      have hU_tsum : volume U = ∑' i : ι, ENNReal.ofReal (β i - α i) := by
        have h := MeasureTheory.measure_iUnion (μ := volume) hCs_disj hCs_meas
        rw [hCs_union] at h
        simpa [hCs_vol] using h
      have hF_length : ∀ F : Finset ι, ∑ i ∈ F, (β i - α i) < δ := by
        intro F
        have hnonneg : ∀ i ∈ F, 0 ≤ β i - α i := by
          intro i hi
          rcases hCs_nonempty i with ⟨y, hy⟩
          rw [hCs_eq_Ioo i] at hy
          linarith [hy.1, hy.2]
        have hsum_le_tsum : ∑ i ∈ F, ENNReal.ofReal (β i - α i) ≤
            ∑' i : ι, ENNReal.ofReal (β i - α i) := ENNReal.sum_le_tsum F
        have hsum_lt : ∑ i ∈ F, ENNReal.ofReal (β i - α i) < ENNReal.ofReal δ :=
          lt_of_le_of_lt (hsum_le_tsum.trans_eq hU_tsum.symm) hUvol
        have hsum_eq : ∑ i ∈ F, ENNReal.ofReal (β i - α i) =
            ENNReal.ofReal (∑ i ∈ F, (β i - α i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
        rw [hsum_eq] at hsum_lt
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ])).mp hsum_lt
      have hCs_subset_U : ∀ i : ι, Cs i ⊆ U := by
        intro i y hy
        have hyU : y ∈ (⋃ j : ι, Cs j) := Set.mem_iUnion.mpr ⟨i, hy⟩
        rwa [hCs_union] at hyU
      have hCs_subset_Ioo : ∀ i : ι, Cs i ⊆ Set.Ioo a b :=
        fun i => subset_trans (hCs_subset_U i) hUsub
      have hα_ge_a : ∀ i : ι, a ≤ α i := by
        intro i
        refine le_csInf (hCs_nonempty i) ?_
        intro y hy
        exact le_of_lt (hCs_subset_Ioo i hy).1
      have hβ_le_b : ∀ i : ι, b ≥ β i := by
        intro i
        refine csSup_le (hCs_nonempty i) ?_
        intro y hy
        exact le_of_lt (hCs_subset_Ioo i hy).2
      have hα_lt_β : ∀ i : ι, α i < β i := by
        intro i
        rcases hCs_nonempty i with ⟨y, hy⟩
        rw [hCs_eq_Ioo i] at hy
        exact lt_trans hy.1 hy.2
      have hcont_i : ∀ i : ι, ContinuousOn f (Set.Icc (α i) (β i)) := by
        intro i
        refine hcont.mono ?_
        intro x hx
        exact ⟨le_trans (hα_ge_a i) hx.1, le_trans hx.2 (hβ_le_b i)⟩
      have h_extrema : ∀ i : ι, ∃ p ∈ Set.Icc (α i) (β i),
          ∃ q ∈ Set.Icc (α i) (β i),
            IsMinOn f (Set.Icc (α i) (β i)) p ∧ IsMaxOn f (Set.Icc (α i) (β i)) q := by
        intro i
        have hne : (Set.Icc (α i) (β i)).Nonempty :=
          ⟨α i, le_rfl, le_of_lt (hα_lt_β i)⟩
        obtain ⟨p, hp, hpmin⟩ :=
          (CompactIccSpace.isCompact_Icc (a := α i) (b := β i)).exists_isMinOn hne (hcont_i i)
        obtain ⟨q, hq, hqmax⟩ :=
          (CompactIccSpace.isCompact_Icc (a := α i) (b := β i)).exists_isMaxOn hne (hcont_i i)
        exact ⟨p, hp, q, hq, hpmin, hqmax⟩
      choose p hp q hq hpmin hqmax using h_extrema
      have hp_ab : ∀ i : ι, p i ∈ Set.uIcc a b := by
        intro i
        rw [Set.uIcc_of_le hab]
        exact ⟨le_trans (hα_ge_a i) (hp i).1, le_trans (hp i).2 (hβ_le_b i)⟩
      have hq_ab : ∀ i : ι, q i ∈ Set.uIcc a b := by
        intro i
        rw [Set.uIcc_of_le hab]
        exact ⟨le_trans (hα_ge_a i) (hq i).1, le_trans (hq i).2 (hβ_le_b i)⟩
      have hcomp_order : ∀ i j : ι, i ≠ j → β i ≤ α j ∨ β j ≤ α i := by
        intro i j hij
        by_cases h1 : β i ≤ α j
        · exact Or.inl h1
        · right
          have hαj_lt_βi : α j < β i := lt_of_not_ge h1
          by_contra h2
          have hαi_lt_βj : α i < β j := lt_of_not_ge h2
          have hmax : max (α i) (α j) < min (β i) (β j) := by
            exact max_lt_iff.mpr
              ⟨lt_min_iff.mpr ⟨hα_lt_β i, hαi_lt_βj⟩,
                lt_min_iff.mpr ⟨hαj_lt_βi, hα_lt_β j⟩⟩
          let z : ℝ := (max (α i) (α j) + min (β i) (β j)) / 2
          have hz_gt : max (α i) (α j) < z := by
            dsimp [z]
            linarith
          have hz_lt : z < min (β i) (β j) := by
            dsimp [z]
            linarith
          have hzi : z ∈ Cs i := by
            rw [hCs_eq_Ioo i]
            exact ⟨lt_of_le_of_lt (le_max_left _ _) hz_gt,
              lt_of_lt_of_le hz_lt (min_le_left _ _)⟩
          have hzj : z ∈ Cs j := by
            rw [hCs_eq_Ioo j]
            exact ⟨lt_of_le_of_lt (le_max_right _ _) hz_gt,
              lt_of_lt_of_le hz_lt (min_le_right _ _)⟩
          have hdisj := hCs_disj hij
          change Disjoint (Cs i) (Cs j) at hdisj
          exact (Set.disjoint_left.mp hdisj) hzi hzj
      have hIoc_disj : Pairwise (Function.onFun Disjoint fun i : ι => Set.Ioc (α i) (β i)) := by
        intro i j hij
        change Disjoint (Set.Ioc (α i) (β i)) (Set.Ioc (α j) (β j))
        rcases hcomp_order i j hij with h | h
        · rw [Set.disjoint_left]
          intro z hzi hzj
          linarith [hzi.2, hzj.1, h]
        · rw [Set.disjoint_left]
          intro z hzi hzj
          linarith [hzj.2, hzi.1, h]
      have huIoc_subset : ∀ i : ι, Set.uIoc (p i) (q i) ⊆ Set.Ioc (α i) (β i) := by
        intro i
        by_cases hpq : p i ≤ q i
        · rw [Set.uIoc_of_le hpq]
          intro z hz
          exact ⟨lt_of_le_of_lt (hp i).1 hz.1, le_trans hz.2 (hq i).2⟩
        · have hqp : q i ≤ p i := le_of_not_ge hpq
          rw [Set.uIoc_comm, Set.uIoc_of_le hqp]
          intro z hz
          exact ⟨lt_of_le_of_lt (hq i).1 hz.1, le_trans hz.2 (hp i).2⟩
      have hpqu_disj : Pairwise (Function.onFun Disjoint fun i : ι => Set.uIoc (p i) (q i)) := by
        intro i j hij
        exact (hIoc_disj hij).mono (huIoc_subset i) (huIoc_subset j)
      have hdist_pq_le : ∀ i : ι, dist (p i) (q i) ≤ β i - α i := by
        intro i
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hp i).1, (hp i).2, (hq i).1, (hq i).2]
      have hF_diam : ∀ F : Finset ι, ∑ i ∈ F, (f (q i) - f (p i)) < ε := by
        intro F
        let J : ℕ → ℝ × ℝ := fun k =>
          if hk : k < F.card then
            let i : ι := (F.equivFin.symm ⟨k, hk⟩).1
            (p i, q i)
          else (a, b)
        have hJ_mem : (F.card, J) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
          dsimp [AbsolutelyContinuousOnInterval.disjWithin]
          constructor
          · intro k hk
            rw [Finset.mem_range] at hk
            simp only [J, dif_pos hk]
            exact ⟨hp_ab _, hq_ab _⟩
          · intro k hk l hl hkl
            rw [Finset.mem_coe, Finset.mem_range] at hk hl
            change Disjoint (Set.uIoc (J k).1 (J k).2) (Set.uIoc (J l).1 (J l).2)
            have hJk : J k = (p (F.equivFin.symm ⟨k, hk⟩).1, q (F.equivFin.symm ⟨k, hk⟩).1) := by
              dsimp [J]
              rw [dif_pos hk]
            have hJl : J l = (p (F.equivFin.symm ⟨l, hl⟩).1, q (F.equivFin.symm ⟨l, hl⟩).1) := by
              dsimp [J]
              rw [dif_pos hl]
            rw [hJk, hJl]
            have hidx : (F.equivFin.symm ⟨k, hk⟩).1 ≠ (F.equivFin.symm ⟨l, hl⟩).1 := by
              intro hval
              have hsub : F.equivFin.symm ⟨k, hk⟩ = F.equivFin.symm ⟨l, hl⟩ := Subtype.ext hval
              have hfin : (⟨k, hk⟩ : Fin F.card) = ⟨l, hl⟩ := F.equivFin.symm.injective hsub
              exact hkl (congrArg Fin.val hfin)
            exact hpqu_disj hidx
        have hdist_range_lt : ∑ k ∈ Finset.range F.card, dist (J k).1 (J k).2 < δ := by
          have hreindex : ∑ k ∈ Finset.range F.card, dist (J k).1 (J k).2 =
              ∑ i ∈ F, dist (p i) (q i) := by
            calc
              ∑ k ∈ Finset.range F.card, dist (J k).1 (J k).2
                  = ∑ k : Fin F.card, dist (J k.1).1 (J k.1).2 := by
                      rw [Finset.sum_range]
              _ = ∑ k : Fin F.card,
                    dist (p (F.equivFin.symm k).1) (q (F.equivFin.symm k).1) := by
                      refine Finset.sum_congr rfl ?_
                      intro k hk
                      simp only [J, dif_pos k.2]
              _ = ∑ i : ↥F, dist (p i.1) (q i.1) := by
                      exact Equiv.sum_comp F.equivFin.symm (fun i : ↥F => dist (p i.1) (q i.1))
              _ = ∑ i ∈ F, dist (p i) (q i) := by
                      simpa using Finset.sum_attach F (fun i : ι => dist (p i) (q i))
          rw [hreindex]
          exact lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => hdist_pq_le i)) (hF_length F)
        have hACF := hAC (F.card, J) hJ_mem hdist_range_lt
        have hdiam_sum_lt : ∑ i ∈ F, (f (q i) - f (p i)) < ε := by
          have hreindex : ∑ k ∈ Finset.range F.card, dist (f (J k).1) (f (J k).2) =
              ∑ i ∈ F, (f (q i) - f (p i)) := by
            calc
              ∑ k ∈ Finset.range F.card, dist (f (J k).1) (f (J k).2)
                  = ∑ k : Fin F.card, dist (f (J k.1).1) (f (J k.1).2) := by
                      rw [Finset.sum_range]
              _ = ∑ k : Fin F.card,
                    dist (f (p (F.equivFin.symm k).1)) (f (q (F.equivFin.symm k).1)) := by
                      refine Finset.sum_congr rfl ?_
                      intro k hk
                      simp only [J, dif_pos k.2]
              _ = ∑ i : ↥F, dist (f (p i.1)) (f (q i.1)) := by
                      exact Equiv.sum_comp F.equivFin.symm
                        (fun i : ↥F => dist (f (p i.1)) (f (q i.1)))
              _ = ∑ i : ↥F, (f (q i.1) - f (p i.1)) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      have hfpq : f (p i.1) ≤ f (q i.1) := hpmin i.1 (hq i.1)
                      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
                      ring
              _ = ∑ i ∈ F, (f (q i) - f (p i)) := by
                      simpa using Finset.sum_attach F (fun i : ι => f (q i) - f (p i))
          rwa [hreindex] at hACF
        exact hdiam_sum_lt
      have hfpq_nonneg : ∀ i : ι, 0 ≤ f (q i) - f (p i) := by
        intro i
        have hfpq : f (p i) ≤ f (q i) := hpmin i (hq i)
        linarith
      have hF_tsum_le : ∀ F : Finset ι,
          ∑ i ∈ F, ENNReal.ofReal (f (q i) - f (p i)) ≤ ENNReal.ofReal ε := by
        intro F
        have hnonneg : ∀ i ∈ F, 0 ≤ f (q i) - f (p i) := fun i hi => hfpq_nonneg i
        have hsum_eq : ∑ i ∈ F, ENNReal.ofReal (f (q i) - f (p i)) =
            ENNReal.ofReal (∑ i ∈ F, (f (q i) - f (p i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
        have hlt : ∑ i ∈ F, ENNReal.ofReal (f (q i) - f (p i)) < ENNReal.ofReal ε := by
          rw [hsum_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hF_diam F)
        exact le_of_lt hlt
      have htsum_le : ∑' i : ι, ENNReal.ofReal (f (q i) - f (p i)) ≤ ENNReal.ofReal ε := by
        exact tsum_le_of_sum_le' (le_of_lt (ENNReal.ofReal_pos.mpr hε)) hF_tsum_le
      let S : Set ℝ := ⋃ i : ι, Set.Icc (f (p i)) (f (q i))
      have hvol_S : volume S ≤ ∑' i : ι, ENNReal.ofReal (f (q i) - f (p i)) := by
        calc
          volume S ≤ ∑' i : ι, volume (Set.Icc (f (p i)) (f (q i))) :=
            MeasureTheory.measure_iUnion_le (fun i : ι => Set.Icc (f (p i)) (f (q i)))
          _ = ∑' i : ι, ENNReal.ofReal (f (q i) - f (p i)) := by
                refine tsum_congr ?_
                intro i
                rw [Real.volume_Icc]
      have himg_subset_S : f '' (N ∩ Set.Ioo a b) ⊆ S := by
        rintro y ⟨x, hx, rfl⟩
        have hxU : x ∈ U := hNU ⟨hx.1, hx.2⟩
        have hxun : x ∈ ⋃ i : ι, Cs i := by
          rw [hCs_union]
          exact hxU
        rcases Set.mem_iUnion.mp hxun with ⟨i, hxi⟩
        rw [hCs_eq_Ioo i] at hxi
        have hxIcc : x ∈ Set.Icc (α i) (β i) := ⟨le_of_lt hxi.1, le_of_lt hxi.2⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        exact ⟨hpmin i hxIcc, hqmax i hxIcc⟩
      have hvol_mid : volume (f '' (N ∩ Set.Ioo a b)) ≤ ENNReal.ofReal ε := by
        exact (measure_mono himg_subset_S).trans (hvol_S.trans htsum_le)
      let P : Set ℝ := {f a, f b}
      have hfull_subset : f '' (N ∩ Set.Icc a b) ⊆
          f '' (N ∩ Set.Ioo a b) ∪ P := by
        rintro y ⟨x, hx, rfl⟩
        by_cases hxpoint : x = a ∨ x = b
        · right
          rcases hxpoint with rfl | rfl <;> simp [P]
        · left
          refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
          have hxIcc := hx.2
          exact ⟨lt_of_le_of_ne hxIcc.1 (fun h => hxpoint (Or.inl h.symm)),
            lt_of_le_of_ne hxIcc.2 (fun h => hxpoint (Or.inr h))⟩
      have hPvol : volume P = 0 := by
        have hP' : P = ({f a} : Set ℝ) ∪ {f b} := by
          ext x
          simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        rw [hP']
        exact MeasureTheory.measure_union_null (by simp) (by simp)
      have hvol_full : volume (f '' (N ∩ Set.Icc a b)) ≤ ENNReal.ofReal ε := by
        have h1 : volume (f '' (N ∩ Set.Icc a b)) ≤
            volume (f '' (N ∩ Set.Ioo a b) ∪ P) :=
          measure_mono (μ := volume) hfull_subset
        have h2 := h1.trans (MeasureTheory.measure_union_le (μ := volume)
          (f '' (N ∩ Set.Ioo a b)) P)
        calc
          volume (f '' (N ∩ Set.Icc a b))
              ≤ volume (f '' (N ∩ Set.Ioo a b)) + volume P := h2
          _ = volume (f '' (N ∩ Set.Ioo a b)) := by rw [hPvol, add_zero]
          _ ≤ ENNReal.ofReal ε := hvol_mid
      have hεη : ε < η := by
        dsimp [ε]
        linarith [hη]
      exact le_of_lt (hvol_full.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hεη))
    apply le_antisymm ?_ (zero_le _)
    apply ENNReal.le_of_forall_pos_le_add (b := 0)
    intro ε hε _
    have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hηpos : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    have hle1 : volume (f '' (N ∩ Set.Icc a b)) ≤ ENNReal.ofReal ((ε : ℝ) / 2) :=
      hbound ((ε : ℝ) / 2) hηpos
    have hle2 : ENNReal.ofReal ((ε : ℝ) / 2) ≤ (ε : ENNReal) := by
      have hle : (ε : ℝ) / 2 ≤ (ε : ℝ) := by linarith
      simpa using ENNReal.ofReal_le_ofReal hle
    simpa using hle1.trans hle2
  /- @proof-region region.target-node.session.be664b9dc8467fed end -/

end Statlib.Imported

