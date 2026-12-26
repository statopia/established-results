import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Statlib.Imported
open MeasureTheory
open Filter

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

set_option autoImplicit false in
theorem label_cdf_basic_properties_78756444 : ∀ {X : Type*} [MeasurableSpace X] {K : ℕ}
    (hK : 0 < K)
    (π : Fin K → ℝ) (hπ_pos : ∀ y : Fin K, 0 < π y)
    (hπ_sum : ∑ y : Fin K, π y = 1)
    (P_y : Fin K → Measure X) (hP_y : ∀ y : Fin K, IsProbabilityMeasure (P_y y))
    (p : Fin K → X → ℝ) (hp_meas : ∀ y : Fin K, Measurable (p y)),
    (∀ y : Fin K,
      Monotone (fun t : ℝ => labelCDFY P_y p y t) ∧
      (∀ t : ℝ, 0 ≤ labelCDFY P_y p y t ∧ labelCDFY P_y p y t ≤ 1) ∧
      (∀ t : ℝ,
        ContinuousWithinAt (fun u : ℝ => labelCDFY P_y p y u) (Set.Ici t) t) ∧
      Filter.Tendsto (fun t : ℝ => labelCDFY P_y p y t) Filter.atBot (nhds (0 : ℝ)) ∧
      Filter.Tendsto (fun t : ℝ => labelCDFY P_y p y t) Filter.atTop (nhds (1 : ℝ))) ∧
    (Monotone (fun t : ℝ => labelCDF π P_y p t) ∧
      (∀ t : ℝ, 0 ≤ labelCDF π P_y p t ∧ labelCDF π P_y p t ≤ 1) ∧
      (∀ t : ℝ,
        ContinuousWithinAt (fun u : ℝ => labelCDF π P_y p u) (Set.Ici t) t) ∧
      Filter.Tendsto (fun t : ℝ => labelCDF π P_y p t) Filter.atBot (nhds (0 : ℝ)) ∧
      Filter.Tendsto (fun t : ℝ => labelCDF π P_y p t) Filter.atTop (nhds (1 : ℝ))) := by
  /- @proof-region region.target-node.session.a5017ada742ce3bb begin -/
  intro X _ K hK π hπ_pos hπ_sum P_y hP_y p hp_meas
  have hGY : ∀ y : Fin K,
      Monotone (fun t : ℝ => labelCDFY P_y p y t) ∧
      (∀ t : ℝ, 0 ≤ labelCDFY P_y p y t ∧ labelCDFY P_y p y t ≤ 1) ∧
      (∀ t : ℝ,
        ContinuousWithinAt (fun u : ℝ => labelCDFY P_y p y u) (Set.Ici t) t) ∧
      Filter.Tendsto (fun t : ℝ => labelCDFY P_y p y t) Filter.atBot (nhds (0 : ℝ)) ∧
      Filter.Tendsto (fun t : ℝ => labelCDFY P_y p y t) Filter.atTop (nhds (1 : ℝ)) := by
    intro y
    haveI : IsProbabilityMeasure (P_y y) := hP_y y
    let G : ℝ → ℝ := fun t => labelCDFY P_y p y t
    have hmono : Monotone G := by
      intro t₁ t₂ h
      dsimp [G, labelCDFY]
      exact measureReal_mono (fun x hx => le_trans hx h) (measure_ne_top (P_y y) _)
    have hrange : ∀ t : ℝ, 0 ≤ G t ∧ G t ≤ 1 := by
      intro t
      dsimp [G, labelCDFY]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have hright : ∀ t : ℝ, ContinuousWithinAt G (Set.Ici t) t := by
      intro t
      rw [Metric.continuousWithinAt_iff]
      have hanti : Antitone (fun n : ℕ => {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}) := by
        intro n m hnm x hx
        have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          exact one_div_le_one_div_of_le (by positivity) hnm'
        have hx' : p y x ≤ t + 1 / ((m : ℝ) + 1) := hx
        have hle' : t + 1 / ((m : ℝ) + 1) ≤ t + 1 / ((n : ℝ) + 1) := by linarith
        exact le_trans hx' hle'
      have hs_meas : ∀ n : ℕ, MeasurableSet {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)} :=
        fun _ => hp_meas y measurableSet_Iic
      have hinter : (⋂ n : ℕ, {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}) = {x : X | p y x ≤ t} := by
        ext x
        constructor
        · intro hx
          by_contra hnot
          rw [Set.mem_iInter] at hx
          have hgt : t < p y x := not_le.mp hnot
          have hc : 0 < p y x - t := by linarith
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p y x - t))
          have hNpos : 0 < (N : ℝ) + 1 := by positivity
          have hmul : 1 < (p y x - t) * ((N : ℝ) + 1) := by
            have hN' : 1 / (p y x - t) < (N : ℝ) + 1 := by linarith
            have h := (div_lt_iff₀ hc).mp hN'
            linarith
          have hlt : 1 / ((N : ℝ) + 1) < p y x - t := by
            rw [div_lt_iff₀ hNpos]
            linarith
          have hmem : p y x ≤ t + 1 / ((N : ℝ) + 1) := hx N
          linarith
        · intro hx
          rw [Set.mem_iInter]
          intro n
          have hx' : p y x ≤ t := hx
          have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          exact le_trans hx' (le_add_of_nonneg_right hpos)
      have hlim_enn : Tendsto (fun n : ℕ => (P_y y) {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}) atTop
          (nhds ((P_y y) (⋂ n : ℕ, {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}))) := by
        apply tendsto_measure_iInter_atTop
        · intro n
          exact (hs_meas n).nullMeasurableSet
        · exact hanti
        · exact ⟨0, measure_ne_top (P_y y) _⟩
      have hlim_enn' : Tendsto (fun n : ℕ => (P_y y) {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}) atTop
          (nhds ((P_y y) {x : X | p y x ≤ t})) := by
        simpa only [hinter] using hlim_enn
      have hlim_real : Tendsto (fun n : ℕ => (P_y y).real {x : X | p y x ≤ t + 1 / ((n : ℝ) + 1)}) atTop
          (nhds ((P_y y).real {x : X | p y x ≤ t})) := by
        apply (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P_y y) _)
          (measure_ne_top (P_y y) _)).mpr hlim_enn'
      have hlimG : Tendsto (fun n : ℕ => G (t + 1 / ((n : ℝ) + 1))) atTop (nhds (G t)) := by
        simpa [G, labelCDFY] using hlim_real
      intro ε hε
      have hev : ∀ᶠ n : ℕ in atTop, dist (G (t + 1 / ((n : ℝ) + 1))) (G t) < ε :=
        hlimG (Metric.ball_mem_nhds (G t) hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
      intro u hu hdist
      have htu : t ≤ u := hu
      rw [Real.dist_eq] at hdist
      have hdist' : u - t < 1 / ((N : ℝ) + 1) := by
        rwa [abs_of_nonneg (sub_nonneg.mpr htu)] at hdist
      have hGtupper : G u ≤ G (t + 1 / ((N : ℝ) + 1)) := hmono (by linarith)
      have hGtlower : G t ≤ G u := hmono htu
      have hNdist := hN N le_rfl
      rw [Real.dist_eq] at hNdist ⊢
      have hnonnegN : 0 ≤ G (t + 1 / ((N : ℝ) + 1)) - G t := by linarith
      have hnonnegU : 0 ≤ G u - G t := by linarith
      rw [abs_of_nonneg hnonnegN] at hNdist
      rw [abs_of_nonneg hnonnegU]
      linarith
    have hbot_seq : Tendsto (fun n : ℕ => G (-(n : ℝ))) atTop (nhds 0) := by
      let s : ℕ → Set X := fun n => {x : X | p y x ≤ -(n : ℝ)}
      have hanti : Antitone s := by
        intro n m hnm x hx
        have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
        have hle : -(m : ℝ) ≤ -(n : ℝ) := by linarith
        exact le_trans hx hle
      have hs_meas : ∀ n : ℕ, MeasurableSet (s n) := fun _ => hp_meas y measurableSet_Iic
      have hinter : (⋂ n : ℕ, s n) = (∅ : Set X) := by
        ext x
        constructor
        · intro hx
          exfalso
          rw [Set.mem_iInter] at hx
          obtain ⟨N, hN⟩ := exists_nat_gt (-p y x)
          have hle : p y x ≤ -(N : ℝ) := hx N
          linarith
        · intro hx
          simp at hx
      have hlim_enn : Tendsto (fun n : ℕ => (P_y y) (s n)) atTop
          (nhds ((P_y y) (⋂ n : ℕ, s n))) := by
        apply tendsto_measure_iInter_atTop
        · intro n
          exact (hs_meas n).nullMeasurableSet
        · exact hanti
        · exact ⟨0, measure_ne_top (P_y y) _⟩
      have hlim_enn' : Tendsto (fun n : ℕ => (P_y y) (s n)) atTop
          (nhds ((P_y y) (∅ : Set X))) := by
        simpa only [hinter] using hlim_enn
      have hlim_real : Tendsto (fun n : ℕ => (P_y y).real (s n)) atTop
          (nhds ((P_y y).real (∅ : Set X))) := by
        apply (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P_y y) _)
          (measure_ne_top (P_y y) _)).mpr hlim_enn'
      have hempty : (P_y y).real (∅ : Set X) = 0 := by
        simp [measureReal_def]
      have hlim_real' : Tendsto (fun n : ℕ => (P_y y).real (s n)) atTop (nhds 0) := by
        simpa only [hempty] using hlim_real
      simpa [G, s, labelCDFY] using hlim_real'
    have hbot : Tendsto G atBot (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ n : ℕ in atTop, dist (G (-(n : ℝ))) 0 < ε :=
        hbot_seq (Metric.ball_mem_nhds 0 hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      rw [Filter.eventually_atBot]
      refine ⟨-(N : ℝ), ?_⟩
      intro t ht
      have hle : G t ≤ G (-(N : ℝ)) := hmono ht
      have hNdist := hN N le_rfl
      rw [Real.dist_eq] at hNdist ⊢
      have hNnonneg : 0 ≤ G (-(N : ℝ)) - 0 := by
        have := (hrange (-(N : ℝ))).1
        linarith
      have ht_nonneg : 0 ≤ G t - 0 := by
        have := (hrange t).1
        linarith
      rw [abs_of_nonneg hNnonneg] at hNdist
      rw [abs_of_nonneg ht_nonneg]
      linarith
    have htop_seq : Tendsto (fun n : ℕ => G (n : ℝ)) atTop (nhds 1) := by
      let s : ℕ → Set X := fun n => {x : X | p y x ≤ (n : ℝ)}
      have hmono_s : Monotone s := by
        intro n m hnm x hx
        have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
        exact le_trans hx hnm'
      have hunion : (⋃ n : ℕ, s n) = (Set.univ : Set X) := by
        ext x
        constructor
        · intro _
          exact Set.mem_univ x
        · intro _
          obtain ⟨N, hN⟩ := exists_nat_gt (p y x)
          exact Set.mem_iUnion.mpr ⟨N, le_of_lt hN⟩
      have hlim_enn : Tendsto (fun n : ℕ => (P_y y) (s n)) atTop
          (nhds ((P_y y) (⋃ n : ℕ, s n))) :=
        tendsto_measure_iUnion_atTop hmono_s
      have hlim_enn' : Tendsto (fun n : ℕ => (P_y y) (s n)) atTop
          (nhds ((P_y y) (Set.univ : Set X))) := by
        simpa only [hunion] using hlim_enn
      have hlim_real : Tendsto (fun n : ℕ => (P_y y).real (s n)) atTop
          (nhds ((P_y y).real (Set.univ : Set X))) := by
        apply (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P_y y) _)
          (measure_ne_top (P_y y) _)).mpr hlim_enn'
      have huniv : (P_y y).real (Set.univ : Set X) = 1 := probReal_univ
      have hlim_real' : Tendsto (fun n : ℕ => (P_y y).real (s n)) atTop (nhds 1) := by
        simpa only [huniv] using hlim_real
      simpa [G, s, labelCDFY] using hlim_real'
    have htop : Tendsto G atTop (nhds 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ n : ℕ in atTop, dist (G (n : ℝ)) 1 < ε :=
        htop_seq (Metric.ball_mem_nhds 1 hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      rw [Filter.eventually_atTop]
      refine ⟨(N : ℝ), ?_⟩
      intro t ht
      have hle : G (N : ℝ) ≤ G t := hmono ht
      have hNdist := hN N le_rfl
      rw [Real.dist_eq] at hNdist ⊢
      have hNle : G (N : ℝ) - 1 ≤ 0 := by linarith [(hrange (N : ℝ)).2]
      have htle : G t - 1 ≤ 0 := by linarith [(hrange t).2]
      rw [abs_of_nonpos hNle] at hNdist
      rw [abs_of_nonpos htle]
      linarith
    exact ⟨hmono, hrange, hright, hbot, htop⟩
  constructor
  · exact hGY
  · let H : ℝ → ℝ := fun t => labelCDF π P_y p t
    have hHmono : Monotone H := by
      intro t₁ t₂ h
      dsimp [H, labelCDF]
      exact Finset.sum_le_sum (fun y _ =>
        mul_le_mul_of_nonneg_left ((hGY y).1 h) (le_of_lt (hπ_pos y)))
    have hHrange : ∀ t : ℝ, 0 ≤ H t ∧ H t ≤ 1 := by
      intro t
      dsimp [H, labelCDF]
      constructor
      · exact Finset.sum_nonneg (fun y _ =>
          mul_nonneg (le_of_lt (hπ_pos y)) ((hGY y).2.1 t).1)
      · calc
          (∑ y : Fin K, π y * labelCDFY P_y p y t)
              ≤ ∑ y : Fin K, π y * 1 := by
                exact Finset.sum_le_sum (fun y _ =>
                  mul_le_mul_of_nonneg_left ((hGY y).2.1 t).2 (le_of_lt (hπ_pos y)))
          _ = ∑ y : Fin K, π y := by simp
          _ = 1 := hπ_sum
    have hHright : ∀ t : ℝ, ContinuousWithinAt H (Set.Ici t) t := by
      intro t
      have hsum : ∀ s : Finset (Fin K),
          ContinuousWithinAt (fun u => ∑ y ∈ s, π y * labelCDFY P_y p y u) (Set.Ici t) t := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using continuousWithinAt_const (b := (0 : ℝ)) (s := Set.Ici t) (x := t)
        | insert y s hy ih =>
            have hterm : ContinuousWithinAt (fun u => π y * labelCDFY P_y p y u) (Set.Ici t) t := by
              exact (continuousWithinAt_const (b := π y) (s := Set.Ici t) (x := t)).mul
                ((hGY y).2.2.1 t)
            have hsum' := hterm.add ih
            simpa [Finset.sum_insert hy] using hsum'
      have hfin := hsum (Finset.univ : Finset (Fin K))
      simpa [H, labelCDF] using hfin
    have hHbot : Tendsto H atBot (nhds (0 : ℝ)) := by
      have hsum : ∀ s : Finset (Fin K),
          Tendsto (fun u => ∑ y ∈ s, π y * labelCDFY P_y p y u) atBot
            (nhds (∑ y ∈ s, π y * (0 : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using tendsto_const_nhds (f := atBot) (x := (0 : ℝ))
        | insert y s hy ih =>
            have hterm : Tendsto (fun u => π y * labelCDFY P_y p y u) atBot (nhds (π y * 0)) :=
              Filter.Tendsto.const_mul (π y) ((hGY y).2.2.2.1)
            have hsum' := hterm.add ih
            simpa [Finset.sum_insert hy] using hsum'
      have hfin := hsum (Finset.univ : Finset (Fin K))
      simpa [H, labelCDF] using hfin
    have hHtop : Tendsto H atTop (nhds (1 : ℝ)) := by
      have hsum : ∀ s : Finset (Fin K),
          Tendsto (fun u => ∑ y ∈ s, π y * labelCDFY P_y p y u) atTop
            (nhds (∑ y ∈ s, π y * (1 : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using tendsto_const_nhds (f := atTop) (x := (0 : ℝ))
        | insert y s hy ih =>
            have hterm : Tendsto (fun u => π y * labelCDFY P_y p y u) atTop (nhds (π y * 1)) :=
              Filter.Tendsto.const_mul (π y) ((hGY y).2.2.2.2)
            have hsum' := hterm.add ih
            simpa [Finset.sum_insert hy] using hsum'
      have hfin := hsum (Finset.univ : Finset (Fin K))
      simpa [H, labelCDF, hπ_sum] using hfin
    exact ⟨hHmono, hHrange, hHright, hHbot, hHtop⟩
  /- @proof-region region.target-node.session.a5017ada742ce3bb end -/

end Statlib.Imported

