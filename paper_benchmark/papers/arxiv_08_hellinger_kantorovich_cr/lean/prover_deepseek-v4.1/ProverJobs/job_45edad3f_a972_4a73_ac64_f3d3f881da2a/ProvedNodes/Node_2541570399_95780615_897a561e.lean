import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3795066209_a629b902_65ad1220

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
theorem ac_ftc_interval_95780615 : ∀ (f g : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f (0 : ℝ) 1)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg_int : Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hfg : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt f (g t) t),
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x - f 0 = ∫ s in (0 : ℝ)..x, g s) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        f b - f a = ∫ s in a..b, g s) := by
  /- @proof-region region.target-node.session.51bbd57dd5bab6db begin -/
  intro f g hf hg_meas hg_int hfg
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s with hF
  let h : ℝ → ℝ := fun x => f x - F x
  have hint : IntervalIntegrable g volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simpa [IntegrableOn] using hg_int
  have hF_ac : AbsolutelyContinuousOnInterval F (0 : ℝ) 1 := by
    simpa [hF] using hint.absolutelyContinuousOnInterval_intervalIntegral (c := (0 : ℝ)) (by simp)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using hF_ac.continuousOn
  have hh_ac : AbsolutelyContinuousOnInterval h (0 : ℝ) 1 := by
    simpa [h] using hf.sub hF_ac
  have hF_hasDeriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt F (g t) t := by
    have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), t ∈ Set.uIcc (0 : ℝ) 1 := by
      refine (ae_restrict_mem measurableSet_Ioo).mono ?_
      intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      simpa [Set.uIcc_of_le zero_le_one] using htIcc
    have hbase : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        t ∈ Set.uIcc (0 : ℝ) 1 →
          ∀ c ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x => ∫ s in c..x, g s) (g t) t :=
      ae_restrict_of_ae hint.ae_hasDerivAt_integral
    refine (hbase.and hmem).mono ?_
    intro t ht
    have hderiv := ht.1 ht.2 (0 : ℝ) (by simp)
    simpa [hF] using hderiv
  have hh_deriv_zero : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt h 0 t := by
    refine (hfg.and hF_hasDeriv).mono ?_
    intro t ht
    have hsub : HasDerivAt (fun x => f x - F x) (g t - g t) t := ht.1.sub ht.2
    simpa [h, sub_self] using hsub
  have hh_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x = h 0 := by
    have hac_expanded : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (a b : Fin m → ℝ),
          (∀ i : Fin m, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) →
          (∀ i j : Fin m, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
          (∑ i : Fin m, (b i - a i)) < δ →
          (∑ i : Fin m, |h (b i) - h (a i)|) < ε := by
      have hiff := (absolutelyContinuousOnInterval_iff h (0 : ℝ) 1).mp hh_ac
      intro ε hε
      obtain ⟨δ, hδ, hE⟩ := hiff ε hε
      refine ⟨δ, hδ, ?_⟩
      intro m a b hbound hdisj hlen
      let I : ℕ → ℝ × ℝ := fun i => if hi : i < m then (a ⟨i, hi⟩, b ⟨i, hi⟩) else (0, 0)
      have hmem : (m, I) ∈ AbsolutelyContinuousOnInterval.disjWithin (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · intro i hi
          have hi' : i < m := by simpa using hi
          have hbi := hbound ⟨i, hi'⟩
          simp only [I, dif_pos hi']
          exact ⟨⟨le_trans (min_le_left (0 : ℝ) 1) hbi.1,
              le_trans (le_of_lt hbi.2.1) (le_trans hbi.2.2 (le_max_right (0 : ℝ) 1))⟩,
            ⟨le_trans (min_le_left (0 : ℝ) 1) (le_trans hbi.1 (le_of_lt hbi.2.1)),
              le_trans hbi.2.2 (le_max_right (0 : ℝ) 1)⟩⟩
        · intro i hi j hj hij
          have hi' : i < m := by simpa using hi
          have hj' : j < m := by simpa using hj
          have hbi := hbound ⟨i, hi'⟩
          have hbj := hbound ⟨j, hj'⟩
          have hfin_ne : (⟨i, hi'⟩ : Fin m) ≠ ⟨j, hj'⟩ := by
            intro heq
            exact hij (congrArg Fin.val heq)
          rcases hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ hfin_ne with hle | hle
          · change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
            rw [Set.disjoint_left]
            intro x hx1 hx2
            simp only [I, dif_pos hi', dif_pos hj',
              Set.uIoc_of_le (le_of_lt hbi.2.1),
              Set.uIoc_of_le (le_of_lt hbj.2.1), Set.mem_Ioc] at hx1 hx2
            linarith
          · change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
            rw [Set.disjoint_left]
            intro x hx1 hx2
            simp only [I, dif_pos hi', dif_pos hj',
              Set.uIoc_of_le (le_of_lt hbi.2.1),
              Set.uIoc_of_le (le_of_lt hbj.2.1), Set.mem_Ioc] at hx1 hx2
            linarith
      have hlen' : (∑ i ∈ Finset.range m, dist (I i).1 (I i).2) < δ := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => dist (I i).1 (I i).2) m]
        have hsumlen : (∑ i : Fin m, dist (I (i : ℕ)).1 (I (i : ℕ)).2) =
            ∑ i : Fin m, (b i - a i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hi : (i : ℕ) < m := i.isLt
          simp only [I, dif_pos hi, Real.dist_eq]
          rw [abs_of_neg (sub_neg.mpr (hbound i).2.1)]
          ring
        rw [hsumlen]
        exact hlen
      have hdist_lt := hE (m, I) hmem hlen'
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => dist (h (I i).1) (h (I i).2)) m] at hdist_lt
      have hsum : (∑ i : Fin m, |h (b i) - h (a i)|) =
          ∑ i : Fin m, dist (h (I (i : ℕ)).1) (h (I (i : ℕ)).2) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hi : (i : ℕ) < m := i.isLt
        simp only [I, dif_pos hi, Real.dist_eq]
        rw [abs_sub_comm (h (a i)) (h (b i))]
      rw [hsum]
      exact hdist_lt
    exact (ac_const_of_ae_deriv_zero_a629b902 h hac_expanded hh_deriv_zero).1
  constructor
  · intro x hx
    have hxconst : h x = h 0 := hh_const x hx
    have hx_eq : f x - F x = f 0 - F 0 := by
      simpa [h] using hxconst
    have hF0 : F 0 = 0 := by
      rw [hF]
      simp
    have hres : f x - f 0 = F x := by
      linarith
    simpa [hF] using hres
  · intro a b ha hab hb
    have hab0 : 0 ≤ b := le_trans ha hab
    have ha1 : a ≤ 1 := le_trans hab hb
    have hIa : IntervalIntegrable g volume (0 : ℝ) a := by
      refine hint.mono_set ?_
      intro x hx
      rw [Set.uIcc_of_le ha] at hx
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hx.1, le_trans hx.2 ha1⟩
    have hIb : IntervalIntegrable g volume (0 : ℝ) b := by
      refine hint.mono_set ?_
      intro x hx
      rw [Set.uIcc_of_le hab0] at hx
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hx.1, le_trans hx.2 hb⟩
    have hba : h b = h a :=
      (hh_const b ⟨hab0, hb⟩).trans (hh_const a ⟨ha, ha1⟩).symm
    have hFba : f b - F b = f a - F a := by
      simpa [h] using hba
    have hdiff : f b - f a = F b - F a := by
      linarith
    have hsplit : F b - F a = ∫ s in a..b, g s := by
      have hsub := intervalIntegral.integral_interval_sub_left
        (f := g) (μ := volume) (a := (0 : ℝ)) (b := b) (c := a) hIb hIa
      simpa [hF] using hsub
    exact hdiff.trans hsplit
  /- @proof-region region.target-node.session.51bbd57dd5bab6db end -/

end Statlib.Imported

