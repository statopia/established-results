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
theorem finite_disjoint_interval_cover_complement_small_ad366c61 : ∀ (a b : ℝ) (hab : a ≤ b)
    (E : Set ℝ) (hE_sub : E ⊆ Set.Icc a b)
    (hE_null : (volume : Measure ℝ) (Set.Icc a b \ E) = 0)
    (r : ℝ → ℝ) (hr : ∀ x ∈ E, 0 < r x)
    (delta : ℝ) (hdelta : 0 < delta),
    ∃ (N : ℕ) (u v c : Fin N → ℝ),
      (∀ i : Fin N, c i ∈ E ∧ a ≤ u i ∧ u i ≤ c i ∧ c i ≤ v i ∧ v i ≤ b) ∧
      (∀ i : Fin N, c i - u i < r (c i) ∧ v i - c i < r (c i)) ∧
      (∀ i j : Fin N, i ≠ j → v i ≤ u j ∨ v j ≤ u i) ∧
      (volume : Measure ℝ) (Set.Icc a b \ ⋃ i : Fin N, Set.Icc (u i) (v i))
        < ENNReal.ofReal delta := by
  /- @proof-region region.target-node.session.9e5e88542df715ff begin -/
  intro a b hab E hE_sub hE_null r hr delta hdelta
  by_cases hab_eq : a = b
  · subst b
    refine ⟨0, (fun i : Fin 0 => i.elim0), (fun i : Fin 0 => i.elim0),
      (fun i : Fin 0 => i.elim0), ?_, ?_, ?_, ?_⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · simp [ENNReal.ofReal_pos.mpr hdelta]
  · classical
    have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    let I : Set ℝ := Set.Icc a b
    have hI_fin : (volume : Measure ℝ) I < ⊤ := by
      dsimp [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    let μ : Measure ℝ := (volume : Measure ℝ).restrict I
    haveI : IsFiniteMeasure μ :=
      MeasureTheory.isFiniteMeasure_restrict.mpr (ne_of_lt hI_fin)
    let f : ℝ → Set ℝ := fun x => Set.Ioo 0 (r x)
    have hfine : ∀ x ∈ E, ∀ ε > 0, (f x ∩ Set.Ioo 0 ε).Nonempty := by
      intro x hx ε hε
      refine ⟨min (r x / 2) (ε / 2), ?_, ?_⟩
      · exact ⟨lt_min (by linarith [hr x hx]) (by linarith [hε]),
          by linarith [min_le_left (r x / 2) (ε / 2), hr x hx]⟩
      · exact ⟨lt_min (by linarith [hr x hx]) (by linarith [hε]),
          by linarith [min_le_right (r x / 2) (ε / 2), hε]⟩
    obtain ⟨t, ht_count, ht_sub, ht_mem, ht_cov, ht_disj⟩ :=
      Besicovitch.exists_disjoint_closedBall_covering_ae_of_finiteMeasure_aux
        (α := ℝ) μ f E hfine
    let T := {p : ℝ × ℝ // p ∈ t}
    haveI hT_count : Countable T := ht_count.to_subtype
    obtain ⟨inj, hinj⟩ := Countable.exists_injective_nat T
    let A : ℕ → Set ℝ := fun n =>
      if h : ∃ p : T, inj p = n then
        Metric.closedBall (Classical.choose h).1.1 (Classical.choose h).1.2
      else ∅
    have hA_inj : ∀ p : T, A (inj p) = Metric.closedBall p.1.1 p.1.2 := by
      intro p
      let h : ∃ q : T, inj q = inj p := ⟨p, rfl⟩
      dsimp [A]
      rw [dif_pos h]
      have hqp : Classical.choose h = p := hinj (Classical.choose_spec h)
      rw [hqp]
    have hA_disj : Pairwise (fun n m : ℕ => Disjoint (A n) (A m)) := by
      intro n m hnm
      by_cases hn : ∃ p : T, inj p = n
      · by_cases hm : ∃ p : T, inj p = m
        · dsimp [A]
          rw [dif_pos hn, dif_pos hm]
          have hpne : (Classical.choose hn).1 ≠ (Classical.choose hm).1 := by
            intro h
            apply hnm
            rw [← Classical.choose_spec hn, ← Classical.choose_spec hm]
            exact congrArg inj (Subtype.ext h)
          exact ht_disj (Classical.choose hn).2 (Classical.choose hm).2 hpne
        · simp [A, hn, hm]
      · simp [A, hn]
    have hA_null : ∀ n : ℕ, NullMeasurableSet (A n) μ := by
      intro n
      apply MeasurableSet.nullMeasurableSet
      dsimp [A]
      split_ifs with h
      · exact Metric.isClosed_closedBall.measurableSet
      · exact MeasurableSet.empty
    have hlim :=
      MeasureTheory.tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
        (μ := μ) (Es := A) hA_null hA_disj
    have hpos : (0 : ENNReal) < ENNReal.ofReal delta := ENNReal.ofReal_pos.mpr hdelta
    have hev : ∀ᶠ n in Filter.atTop,
        μ (⋃ i : ℕ, ⋃ (_ : i ≥ n), A i) < ENNReal.ofReal delta :=
      hlim.eventually (Iio_mem_nhds hpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨n0, hn0⟩ := hev
    let P := {p : T // inj p < n0}
    haveI hP_fin : Fintype P :=
      Fintype.ofInjective (fun p : P => (⟨inj p.1, p.2⟩ : Fin n0)) (by
        intro p q hpq
        apply Subtype.ext
        exact hinj (congrArg Fin.val hpq))
    let N := Fintype.card P
    let e : P ≃ Fin N := Fintype.equivFin P
    let center : P → ℝ := fun p => p.1.1.1
    let radius : P → ℝ := fun p => p.1.1.2
    let u : Fin N → ℝ := fun i => max a (center (e.symm i) - radius (e.symm i))
    let v : Fin N → ℝ := fun i => min b (center (e.symm i) + radius (e.symm i))
    let c : Fin N → ℝ := fun i => center (e.symm i)
    have hrad : ∀ p : P, 0 < radius p ∧ radius p < r (center p) := by
      intro p
      have hp := ht_mem p.1.1 p.1.2
      simpa [f, center, radius] using hp
    have hcent_mem : ∀ p : P, center p ∈ E := by
      intro p
      exact ht_sub p.1.1 p.1.2
    have hcent_bound : ∀ p : P, a ≤ center p ∧ center p ≤ b := by
      intro p
      exact hE_sub (hcent_mem p)
    have hprop1 : ∀ i : Fin N,
        c i ∈ E ∧ a ≤ u i ∧ u i ≤ c i ∧ c i ≤ v i ∧ v i ≤ b := by
      intro i
      let p : P := e.symm i
      have hcmem := hcent_mem p
      have hcb := hcent_bound p
      have hprad := hrad p
      have huci : u i ≤ c i := by
        dsimp [u, c]
        exact max_le hcb.1 (by linarith [hprad.1])
      have hcvi : c i ≤ v i := by
        dsimp [v, c]
        exact le_min hcb.2 (by linarith [hprad.1])
      exact ⟨hcmem, le_max_left _ _, huci, hcvi, min_le_left _ _⟩
    have hprop2 : ∀ i : Fin N,
        c i - u i < r (c i) ∧ v i - c i < r (c i) := by
      intro i
      let p : P := e.symm i
      have hprad := hrad p
      have h1 : c i - u i ≤ radius p := by
        dsimp [u, c]
        linarith [le_max_right a (center (e.symm i) - radius (e.symm i))]
      have h2 : v i - c i ≤ radius p := by
        dsimp [v, c]
        linarith [min_le_right b (center (e.symm i) + radius (e.symm i))]
      exact ⟨lt_of_le_of_lt h1 hprad.2, lt_of_le_of_lt h2 hprad.2⟩
    have htrunc_sub_ball : ∀ p : P,
        Set.Icc (max a (center p - radius p)) (min b (center p + radius p)) ⊆
          Metric.closedBall (center p) (radius p) := by
      intro p x hx
      rw [Set.mem_Icc] at hx
      rw [Metric.mem_closedBall, Real.dist_eq]
      have h_upper : x - center p ≤ radius p := by
        have := min_le_right b (center p + radius p)
        linarith [hx.2]
      have h_lower : center p - x ≤ radius p := by
        have := le_max_right a (center p - radius p)
        linarith [hx.1]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmem_trunc_iff : ∀ (p : P) (x : ℝ), x ∈ I →
        (x ∈ Set.Icc (max a (center p - radius p)) (min b (center p + radius p))
          ↔ x ∈ Metric.closedBall (center p) (radius p)) := by
      intro p x hxI
      dsimp [I] at hxI
      constructor
      · intro hxtr
        exact htrunc_sub_ball p hxtr
      · intro hxball
        rw [Metric.mem_closedBall, Real.dist_eq] at hxball
        have habs := abs_le.mp hxball
        rw [Set.mem_Icc]
        constructor
        · exact max_le hxI.1 (by linarith [habs.1])
        · exact le_min hxI.2 (by linarith [habs.2])
    have hprop3 : ∀ i j : Fin N, i ≠ j → v i ≤ u j ∨ v j ≤ u i := by
      intro i j hij
      by_contra h
      rw [not_or] at h
      have huj_vi : u j < v i := lt_of_not_ge h.1
      have hui_vj : u i < v j := lt_of_not_ge h.2
      have hpq : (e.symm i).1 ≠ (e.symm j).1 := by
        intro hsub
        apply hij
        apply e.symm.injective
        apply Subtype.ext
        exact hsub
      have hpairne : (e.symm i).1.1 ≠ (e.symm j).1.1 := by
        intro hpair
        exact hpq (Subtype.ext hpair)
      have hdisj : Disjoint
          (Metric.closedBall (center (e.symm i)) (radius (e.symm i)))
          (Metric.closedBall (center (e.symm j)) (radius (e.symm j))) :=
        ht_disj (e.symm i).1.2 (e.symm j).1.2 hpairne
      have hui_vi : u i ≤ v i :=
        le_trans (hprop1 i).2.2.1 (hprop1 i).2.2.2.1
      have huj_vj : u j ≤ v j :=
        le_trans (hprop1 j).2.2.1 (hprop1 j).2.2.2.1
      let x : ℝ := max (u i) (u j)
      have hx_i : x ∈ Set.Icc (u i) (v i) := by
        refine ⟨le_max_left _ _, ?_⟩
        exact max_le hui_vi (le_of_lt huj_vi)
      have hx_j : x ∈ Set.Icc (u j) (v j) := by
        refine ⟨le_max_right _ _, ?_⟩
        exact max_le (le_of_lt hui_vj) huj_vj
      have hxI : x ∈ I := by
        dsimp [I]
        rw [Set.mem_Icc]
        exact ⟨le_trans (hprop1 i).2.1 hx_i.1,
          le_trans hx_i.2 (hprop1 i).2.2.2.2⟩
      have hxball_i : x ∈ Metric.closedBall
          (center (e.symm i)) (radius (e.symm i)) :=
        (hmem_trunc_iff (e.symm i) x hxI).mp (by simpa [u, v] using hx_i)
      have hxball_j : x ∈ Metric.closedBall
          (center (e.symm j)) (radius (e.symm j)) :=
        (hmem_trunc_iff (e.symm j) x hxI).mp (by simpa [u, v] using hx_j)
      exact (Set.disjoint_left.mp hdisj) hxball_i hxball_j
    let Uall : Set ℝ := ⋃ p ∈ t, Metric.closedBall p.1 p.2
    have hcov : μ (E \ Uall) = 0 := by
      simpa [Uall] using ht_cov
    have hIE : μ (I \ E) = 0 := by
      have hsub : I \ E ⊆ I := fun x hx => hx.1
      dsimp [μ]
      rw [Measure.restrict_eq_self (volume : Measure ℝ) hsub]
      simpa [I] using hE_null
    have hI_Uall0 : μ (I \ Uall) = 0 := by
      have hsub : I \ Uall ⊆ (I \ E) ∪ (E \ Uall) := by
        intro x hx
        by_cases hxE : x ∈ E
        · exact Or.inr ⟨hxE, hx.2⟩
        · exact Or.inl ⟨hx.1, hxE⟩
      have hle1 : μ (I \ Uall) ≤ μ ((I \ E) ∪ (E \ Uall)) :=
        MeasureTheory.measure_mono hsub
      have hle2 : μ ((I \ E) ∪ (E \ Uall)) ≤ μ (I \ E) + μ (E \ Uall) :=
        MeasureTheory.measure_union_le _ _
      have hzero : μ (I \ Uall) ≤ 0 := by
        calc μ (I \ Uall) ≤ μ ((I \ E) ∪ (E \ Uall)) := hle1
          _ ≤ μ (I \ E) + μ (E \ Uall) := hle2
          _ = 0 := by rw [hIE, hcov]; simp
      exact le_antisymm hzero (zero_le _)
    let tail : Set ℝ := ⋃ n : ℕ, ⋃ (_ : n ≥ n0), A n
    have htail : μ tail < ENNReal.ofReal delta := by
      simpa [tail] using hn0 n0 le_rfl
    let Ufin : Set ℝ := ⋃ i : Fin N, Set.Icc (u i) (v i)
    have hsub_measure : I \ Ufin ⊆ (I \ Uall) ∪ tail := by
      intro x hx
      by_cases hxUall : x ∈ Uall
      · right
        have hxdata : ∃ p ∈ t, x ∈ Metric.closedBall p.1 p.2 := by
          simpa [Uall] using hxUall
        obtain ⟨p, hp, hxb⟩ := hxdata
        let q : T := ⟨p, hp⟩
        have hnge : n0 ≤ inj q := by
          by_contra hnot
          have hlt : inj q < n0 := lt_of_not_ge hnot
          let qP : P := ⟨q, hlt⟩
          let i : Fin N := e qP
          have hxball : x ∈ Metric.closedBall (center qP) (radius qP) := by
            simpa [center, radius, q, qP] using hxb
          have hxtrunc : x ∈ Set.Icc
              (max a (center qP - radius qP))
              (min b (center qP + radius qP)) :=
            (hmem_trunc_iff qP x hx.1).mpr hxball
          have hxUfin : x ∈ Ufin := by
            dsimp [Ufin]
            refine Set.mem_iUnion.mpr ⟨i, ?_⟩
            simpa [i, u, v] using hxtrunc
          exact hx.2 hxUfin
        have hmemA : x ∈ A (inj q) := by
          rw [hA_inj q]
          simpa [q] using hxb
        dsimp [tail]
        exact Set.mem_iUnion.mpr
          ⟨inj q, Set.mem_iUnion.mpr ⟨hnge, hmemA⟩⟩
      · exact Or.inl ⟨hx.1, hxUall⟩
    have hI_fin_le : μ (I \ Ufin) ≤ μ (I \ Uall) + μ tail := by
      exact le_trans (MeasureTheory.measure_mono hsub_measure)
        (MeasureTheory.measure_union_le _ _)
    have hI_fin_lt : μ (I \ Ufin) < ENNReal.ofReal delta := by
      refine lt_of_le_of_lt ?_ htail
      simpa [hI_Uall0] using hI_fin_le
    refine ⟨N, u, v, c, hprop1, hprop2, hprop3, ?_⟩
    have hsubI : I \ Ufin ⊆ I := fun x hx => hx.1
    have hconv : μ (I \ Ufin) = (volume : Measure ℝ) (I \ Ufin) :=
      Measure.restrict_eq_self (volume : Measure ℝ) hsubI
    rw [hconv] at hI_fin_lt
    simpa [I, Ufin] using hI_fin_lt
  /- @proof-region region.target-node.session.9e5e88542df715ff end -/

end Statlib.Imported

