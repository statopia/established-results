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
theorem finite_tensor_product_weak_derivative_a09bee4e : ∀ {d n : ℕ} (hn : 0 < n) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (h_ac : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ x, f x ∂(mu t)) 0 1)
    (h_deriv : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace d => gradInner f (psiTilde t) x) (mu t) ∧
        Integrable (fun x : DataSpace d => f x * psi t x) (mu t) ∧
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(mu s))
          ((1 - lam) * (∫ x, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x, f x * psi t x ∂(mu t))) t)
    (m : ℕ) (coef : Fin m → ℝ)
    (fac : Fin m → Fin n → DataSpace d → ℝ)
    (hfac : ∀ k : Fin m, ∀ i : Fin n, SmoothCompactSupport (fac k i)),
    let H : (Fin n → DataSpace d) → ℝ :=
      fun z => ∑ k : Fin m, coef k * ∏ i : Fin n, fac k i (z i)
    AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z, H z ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ z, H z ∂(Measure.pi (fun _ : Fin n => mu s)))
          ((1 - lam) *
              (∫ z, (∑ i : Fin n,
                 gradInner (fun y : DataSpace d => H (Function.update z i y))
                   (psiTilde t) (z i)) ∂(Measure.pi (fun _ : Fin n => mu t))) +
           lam *
              (∫ z, H z * (∑ i : Fin n, psi t (z i))
                 ∂(Measure.pi (fun _ : Fin n => mu t)))) t := by
  /- @proof-region region.target-node.session.e33ff0b91ca7683a begin -/
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde h_ac h_deriv m coef fac hfac
  dsimp only
  have hfac_cont : ∀ (k : Fin m) (i : Fin n), Continuous (fac k i) :=
    fun k i => (hfac k i).1.continuous
  have hfac_bound : ∀ (k : Fin m) (i : Fin n), ∃ C : ℝ, ∀ x : DataSpace d, ‖fac k i x‖ ≤ C :=
    fun k i => (hfac k i).2.exists_bound_of_continuous (hfac_cont k i)
  have hfac_int : ∀ (k : Fin m) (i : Fin n) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      Integrable (fac k i) (mu t) := by
    intro k i t ht
    haveI : IsProbabilityMeasure (mu t) := hmu t ht
    obtain ⟨C, hC⟩ := hfac_bound k i
    exact Integrable.of_bound (hfac_cont k i).aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  let g : Fin m → Fin n → ℝ → ℝ := fun k i t => ∫ x, fac k i x ∂(mu t)
  have hprod_ac : ∀ k : Fin m,
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∏ i : Fin n, g k i t) 0 1 := by
    intro k
    let i0 : Fin n := ⟨0, hn⟩
    have hbase : AbsolutelyContinuousOnInterval (fun t : ℝ => g k i0 t) 0 1 :=
      h_ac (fac k i0) (hfac k i0)
    have hrest : ∀ s : Finset (Fin n), i0 ∉ s →
        AbsolutelyContinuousOnInterval (fun t : ℝ => g k i0 t * ∏ i ∈ s, g k i t) 0 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simpa using hbase
      | insert a s ha ih =>
          intro hnot
          have hsa : i0 ∉ s := by
            simp only [Finset.mem_insert, not_or] at hnot
            exact hnot.2
          have hmul : AbsolutelyContinuousOnInterval
              (fun t : ℝ => (g k i0 t * ∏ i ∈ s, g k i t) * g k a t) 0 1 :=
            (ih hsa).mul (h_ac (fac k a) (hfac k a))
          have heq : (fun t : ℝ => (g k i0 t * ∏ i ∈ s, g k i t) * g k a t) =
              (fun t : ℝ => g k i0 t * ∏ i ∈ insert a s, g k i t) := by
            funext t
            rw [Finset.prod_insert ha]
            ring
          rw [heq] at hmul
          exact hmul
    have hnot : i0 ∉ (Finset.univ : Finset (Fin n)).erase i0 := by simp
    have hmain := hrest ((Finset.univ : Finset (Fin n)).erase i0) hnot
    have huniv : (fun t : ℝ => g k i0 t *
          ∏ i ∈ (Finset.univ : Finset (Fin n)).erase i0, g k i t) =
        (fun t : ℝ => ∏ i : Fin n, g k i t) := by
      funext t
      conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ i0)]
      rw [Finset.prod_insert (by simp)]
    rwa [huniv] at hmain
  have hH_integral : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ z : Fin n → DataSpace d,
          (∑ k : Fin m, coef k * ∏ i : Fin n, fac k i (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        = ∑ k : Fin m, coef k * ∏ i : Fin n, g k i t := by
    intro t ht
    haveI : IsProbabilityMeasure (mu t) := hmu t ht
    have hterm_int : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun z : Fin n → DataSpace d => coef k * ∏ i : Fin n, fac k i (z i))
          (Measure.pi (fun _ : Fin n => mu t)) := by
      intro k _
      exact (MeasureTheory.Integrable.fintype_prod
        (f := fun i x => fac k i x) (μ := fun _ : Fin n => mu t)
        (fun i => hfac_int k i ht)).const_mul (coef k)
    rw [MeasureTheory.integral_finset_sum _ hterm_int]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun i x => fac k i x) (μ := fun _ : Fin n => mu t)]
  have ac_const : ∀ c : ℝ,
      AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 := by
    intro c
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    intro x _ y _
    simp
  have hterm_ac : ∀ k : Fin m,
      AbsolutelyContinuousOnInterval (fun t : ℝ => coef k * ∏ i : Fin n, g k i t) 0 1 :=
    fun k => (hprod_ac k).const_mul (coef k)
  have hsumfactor_ac : AbsolutelyContinuousOnInterval
      (fun t : ℝ => ∑ k : Fin m, coef k * ∏ i : Fin n, g k i t) 0 1 := by
    have hsum : ∀ s : Finset (Fin m),
        AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∑ k ∈ s, coef k * ∏ i : Fin n, g k i t) 0 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using ac_const 0
      | insert a s ha ih =>
          have hh := (hterm_ac a).add ih
          simpa [Finset.sum_insert ha] using hh
    exact hsum Finset.univ
  have ac_congr : ∀ {f g : ℝ → ℝ}, (∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t) →
      AbsolutelyContinuousOnInterval f 0 1 → AbsolutelyContinuousOnInterval g 0 1 := by
    intro f g hfg hf
    rw [absolutelyContinuousOnInterval_iff] at hf ⊢
    intro ε hε
    obtain ⟨δ, hδ, hfin⟩ := hf ε hε
    refine ⟨δ, hδ, ?_⟩
    intro E hE hlen
    have hsum_eq : (∑ i ∈ Finset.range E.1,
          dist (g (E.2 i).1) (g (E.2 i).2)) =
        ∑ i ∈ Finset.range E.1,
          dist (f (E.2 i).1) (f (E.2 i).2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_lt : i < E.1 := Finset.mem_range.mp hi
      have hsub : Set.uIoc (E.2 i).1 (E.2 i).2 ⊆ Set.Ioc (0 : ℝ) 1 := by
        simpa [Set.uIoc] using
          AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hE hi_lt
      by_cases hne : (E.2 i).1 = (E.2 i).2
      · simp [hne]
      · have hne' : (E.2 i).1 ≠ (E.2 i).2 := hne
        have hends : (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hne' with hab | hba
          · have hb_mem : (E.2 i).2 ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
              rw [Set.uIoc, min_eq_left hab.le, max_eq_right hab.le]
              exact ⟨hab, le_rfl⟩
            have hb01 := hsub hb_mem
            have hb0 : (0 : ℝ) < (E.2 i).2 := hb01.1
            have hb1 : (E.2 i).2 ≤ 1 := hb01.2
            have ha0 : (0 : ℝ) ≤ (E.2 i).1 := by
              by_contra hnot
              have haneg : (E.2 i).1 < 0 := lt_of_not_ge hnot
              have h0_mem : (0 : ℝ) ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
                rw [Set.uIoc, min_eq_left hab.le, max_eq_right hab.le]
                exact ⟨haneg, hb0.le⟩
              have h0pos := (hsub h0_mem).1
              exact (lt_irrefl (0 : ℝ) h0pos)
            exact ⟨⟨ha0, le_trans hab.le hb1⟩, ⟨hb0.le, hb1⟩⟩
          · have ha_mem : (E.2 i).1 ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
              rw [Set.uIoc, min_eq_right hba.le, max_eq_left hba.le]
              exact ⟨hba, le_rfl⟩
            have ha01 := hsub ha_mem
            have ha0 : (0 : ℝ) < (E.2 i).1 := ha01.1
            have ha1 : (E.2 i).1 ≤ 1 := ha01.2
            have hb0 : (0 : ℝ) ≤ (E.2 i).2 := by
              by_contra hnot
              have hbneg : (E.2 i).2 < 0 := lt_of_not_ge hnot
              have h0_mem : (0 : ℝ) ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
                rw [Set.uIoc, min_eq_right hba.le, max_eq_left hba.le]
                exact ⟨hbneg, ha0.le⟩
              have h0pos := (hsub h0_mem).1
              exact (lt_irrefl (0 : ℝ) h0pos)
            exact ⟨⟨ha0.le, ha1⟩, ⟨hb0, le_trans hba.le ha1⟩⟩
        have h1 := hfg (E.2 i).1 hends.1
        have h2 := hfg (E.2 i).2 hends.2
        simp [h1, h2]
    rw [hsum_eq]
    exact hfin E hE hlen
  have hac_actual : AbsolutelyContinuousOnInterval
      (fun t : ℝ => ∫ z : Fin n → DataSpace d,
        (∑ k : Fin m, coef k * ∏ i : Fin n, fac k i (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 := by
    refine ac_congr (f := fun t : ℝ => ∑ k : Fin m, coef k * ∏ i : Fin n, g k i t)
      (g := fun t : ℝ => ∫ z : Fin n → DataSpace d,
        (∑ k : Fin m, coef k * ∏ i : Fin n, fac k i (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t))) ?_ hsumfactor_ac
    intro t ht
    exact (hH_integral t ht).symm
  have hfac_diff : ∀ (k : Fin m) (i : Fin n), Differentiable ℝ (fac k i) :=
    fun k i => (hfac k i).1.differentiable (by simp)
  have hpderiv_const_mul : ∀ (c : ℝ) (f : DataSpace d → ℝ) (x : DataSpace d) (a : Fin d),
      DifferentiableAt ℝ f x → pderiv (fun y => c * f y) x a = c * pderiv f x a := by
    intro c f x a hd
    simp [pderiv, fderiv_const_mul hd c]
  have hsection_prod : ∀ (k : Fin m) (i : Fin n) (z : Fin n → DataSpace d),
      (fun y : DataSpace d => ∏ j : Fin n, fac k j (Function.update z i y j)) =
        (fun y : DataSpace d =>
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) * fac k i y) := by
    intro k i z
    funext y
    conv_lhs =>
      rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.prod_insert (by simp)]
    have hi : (Function.update z i y) i = y := by simp [Function.update]
    have hrest : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          fac k j ((Function.update z i y) j)) =
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hji]
    rw [hi, hrest, mul_comm]
  have hsection_term_pderiv : ∀ (k : Fin m) (i : Fin n) (z : Fin n → DataSpace d) (a : Fin d),
      pderiv (fun y : DataSpace d => coef k * ∏ j : Fin n, fac k j (Function.update z i y j))
          (z i) a =
        (coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
          pderiv (fac k i) (z i) a := by
    intro k i z a
    have hfun : (fun y : DataSpace d =>
          coef k * ∏ j : Fin n, fac k j (Function.update z i y j)) =
        (fun y : DataSpace d =>
          (coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) * fac k i y) := by
      funext y
      rw [show (∏ j : Fin n, fac k j (Function.update z i y j)) =
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) * fac k i y from
        congrFun (hsection_prod k i z) y]
      ring
    rw [hfun]
    exact hpderiv_const_mul _ (fac k i) (z i) a ((hfac_diff k i) (z i))
  have hsection_term_diff : ∀ (k : Fin m) (i : Fin n) (z : Fin n → DataSpace d),
      DifferentiableAt ℝ (fun y : DataSpace d =>
          coef k * ∏ j : Fin n, fac k j (Function.update z i y j)) (z i) := by
    intro k i z
    have hfun : (fun y : DataSpace d =>
          coef k * ∏ j : Fin n, fac k j (Function.update z i y j)) =
        (fun y : DataSpace d =>
          (coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) * fac k i y) := by
      funext y
      rw [show (∏ j : Fin n, fac k j (Function.update z i y j)) =
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) * fac k i y from
        congrFun (hsection_prod k i z) y]
      ring
    rw [hfun]
    exact ((hfac_diff k i).differentiableAt).const_mul _
  have hsection_sum_pderiv : ∀ (i : Fin n) (z : Fin n → DataSpace d) (a : Fin d),
      pderiv (fun y : DataSpace d => ∑ k : Fin m, coef k *
          ∏ j : Fin n, fac k j (Function.update z i y j)) (z i) a =
        ∑ k : Fin m, pderiv (fun y : DataSpace d => coef k *
          ∏ j : Fin n, fac k j (Function.update z i y j)) (z i) a := by
    intro i z a
    have hfun : (fun y : DataSpace d => ∑ k : Fin m, coef k *
          ∏ j : Fin n, fac k j (Function.update z i y j)) =
        ∑ k : Fin m, (fun y : DataSpace d => coef k *
          ∏ j : Fin n, fac k j (Function.update z i y j)) := by
      funext y
      simp [Finset.sum_apply]
    simp only [pderiv]
    rw [hfun, fderiv_sum]
    · simp
    · intro k _
      exact hsection_term_diff k i z
  have hgrad_section : ∀ (i : Fin n) (z : Fin n → DataSpace d) (t : ℝ),
      gradInner (fun y : DataSpace d => ∑ k : Fin m, coef k *
          ∏ j : Fin n, fac k j (Function.update z i y j))
        (psiTilde t) (z i) =
      ∑ k : Fin m,
        (coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
          gradInner (fac k i) (psiTilde t) (z i) := by
    intro i z t
    simp only [gradInner]
    simp_rw [hsection_sum_pderiv i z]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp_rw [hsection_term_pderiv k i z]
    have hcoeval : (∑ a : Fin d,
          ((coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
            pderiv (fac k i) (z i) a) * pderiv (psiTilde t) (z i) a) =
        ∑ a : Fin d, (coef k * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
          (pderiv (fac k i) (z i) a * pderiv (psiTilde t) (z i) a) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      ring
    rw [hcoeval, Finset.mul_sum]
  have h_deriv_all : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : DataSpace d => gradInner (fac k i) (psiTilde t) x) (mu t) ∧
        Integrable (fun x : DataSpace d => fac k i x * psi t x) (mu t) ∧
        HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, fac k i x ∂(mu s))
          ((1 - lam) * (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)) +
           lam * (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t))) t := by
    rw [Filter.eventually_all_finset]
    intro k _
    rw [Filter.eventually_all_finset]
    intro i _
    exact h_deriv (fac k i) (hfac k i)
  have hne0_vol : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using (measure_singleton (0 : ℝ))
  have hne1_vol : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
    rw [MeasureTheory.ae_iff]
    simpa using (measure_singleton (1 : ℝ))
  have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 0 :=
    MeasureTheory.ae_mono Measure.restrict_le_self hne0_vol
  have hne1 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 1 :=
    MeasureTheory.ae_mono Measure.restrict_le_self hne1_vol
  have h_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne0, hne1] with t ht h0 h1
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
  constructor
  · exact hac_actual
  · filter_upwards [h_Ioo, h_deriv_all] with t ht hd
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    haveI : IsProbabilityMeasure (mu t) := hmu t htIcc
    have hIntGrad : ∀ (k : Fin m) (i : Fin n),
        Integrable (fun x : DataSpace d => gradInner (fac k i) (psiTilde t) x) (mu t) :=
      fun k i => (hd k (by simp) i (by simp)).1
    have hIntScore : ∀ (k : Fin m) (i : Fin n),
        Integrable (fun x : DataSpace d => fac k i x * psi t x) (mu t) :=
      fun k i => (hd k (by simp) i (by simp)).2.1
    let ap : Fin m → Fin n → ℝ := fun k i =>
      (1 - lam) * (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)) +
      lam * (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t))
    have hg_deriv : ∀ (k : Fin m) (i : Fin n), HasDerivAt (g k i) (ap k i) t := by
      intro k i
      exact (hd k (by simp) i (by simp)).2.2
    have hprod_deriv : ∀ k : Fin m,
        HasDerivAt (fun s : ℝ => ∏ i : Fin n, g k i s)
          (∑ i : Fin n, (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i) t := by
      intro k
      have hp := HasDerivAt.finset_prod
        (u := (Finset.univ : Finset (Fin n)))
        (f := g k) (f' := ap k) (x := t) (fun i _ => hg_deriv k i)
      have hfun : (∏ i : Fin n, g k i) = (fun s : ℝ => ∏ i : Fin n, g k i s) := by
        funext s
        simp
      simpa [hfun, smul_eq_mul] using hp
    have hterm_deriv : ∀ k : Fin m,
        HasDerivAt (fun s : ℝ => coef k * ∏ i : Fin n, g k i s)
          (coef k * ∑ i : Fin n,
            (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i) t :=
      fun k => (hprod_deriv k).const_mul (coef k)
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => ∑ k : Fin m, coef k * ∏ i : Fin n, g k i s)
        (∑ k : Fin m, coef k * ∑ i : Fin n,
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i) t := by
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin m)))
        (fun k _ => hterm_deriv k)
      have hfun : (∑ k : Fin m, (fun s : ℝ => coef k * ∏ i : Fin n, g k i s)) =
          (fun s : ℝ => ∑ k : Fin m, coef k * ∏ i : Fin n, g k i s) := by
        funext s
        simp [Finset.sum_apply]
      simpa [hfun] using hs
    have heq_nhds : (fun s : ℝ => ∫ z : Fin n → DataSpace d,
          (∑ k : Fin m, coef k * ∏ i : Fin n, fac k i (z i))
          ∂(Measure.pi (fun _ : Fin n => mu s))) =ᶠ[nhds t]
        (fun s : ℝ => ∑ k : Fin m, coef k * ∏ i : Fin n, g k i s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hH_integral s ⟨hs.1.le, hs.2.le⟩
    have hactual_deriv := hsum_deriv.congr_of_eventuallyEq heq_nhds
    convert hactual_deriv using 1
    have hGradKI : ∀ (k : Fin m) (i : Fin n),
        Integrable (fun z : Fin n → DataSpace d =>
          coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
            gradInner (fac k i) (psiTilde t) (z i))
          (Measure.pi (fun _ : Fin n => mu t)) ∧
        (∫ z : Fin n → DataSpace d,
          coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
            gradInner (fac k i) (psiTilde t) (z i)
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        = coef k * ((∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) := by
      intro k i
      let F : Fin n → DataSpace d → ℝ := fun j x =>
        if j = i then gradInner (fac k i) (psiTilde t) x else fac k j x
      have hF_apply : ∀ z : Fin n → DataSpace d,
          (∏ j : Fin n, F j (z j)) =
            gradInner (fac k i) (psiTilde t) (z i) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j) := by
        intro z
        conv_lhs =>
          rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.prod_insert (by simp)]
        have hFi : F i (z i) = gradInner (fac k i) (psiTilde t) (z i) := by simp [F]
        rw [hFi]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [F, hji]
      have hFint : ∀ j : Fin n, Integrable (F j) (mu t) := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [F] using hIntGrad k i
        · have hFj : F j = fac k j := by
            funext x
            simp [F, hji]
          rw [hFj]
          exact hfac_int k j htIcc
      have hprodIntble : Integrable (fun z : Fin n → DataSpace d =>
            ∏ j : Fin n, F j (z j)) (Measure.pi (fun _ : Fin n => mu t)) :=
        MeasureTheory.Integrable.fintype_prod (f := F) (μ := fun _ : Fin n => mu t) hFint
      have hprodIntegral :
          (∏ j : Fin n, ∫ x : DataSpace d, F j x ∂(mu t)) =
            (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t := by
        conv_lhs =>
          rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.prod_insert (by simp)]
        have hFi : (∫ x : DataSpace d, F i x ∂(mu t)) =
            ∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t) := by simp [F]
        rw [hFi]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [F, hji, g]
      have hfun : (fun z : Fin n → DataSpace d =>
            coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
              gradInner (fac k i) (psiTilde t) (z i)) =
          (fun z : Fin n → DataSpace d => coef k * ∏ j : Fin n, F j (z j)) := by
        funext z
        rw [hF_apply z]
        ring
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact hprodIntble.const_mul (coef k)
      · rw [hfun, MeasureTheory.integral_const_mul]
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (f := F) (μ := fun _ : Fin n => mu t)]
        rw [hprodIntegral]
    have hGradIntegrand : ∀ z : Fin n → DataSpace d,
        (∑ i : Fin n, gradInner (fun y : DataSpace d =>
            ∑ k : Fin m, coef k * ∏ j : Fin n, fac k j (Function.update z i y j))
          (psiTilde t) (z i)) =
        ∑ k : Fin m, ∑ i : Fin n,
          coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
            gradInner (fac k i) (psiTilde t) (z i) := by
      intro z
      simp_rw [hgrad_section]
      rw [Finset.sum_comm]
    have hGradInt :
        (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n, gradInner (fun y : DataSpace d =>
            ∑ k : Fin m, coef k * ∏ j : Fin n, fac k j (Function.update z i y j))
            (psiTilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        = ∑ k : Fin m, coef k * ∑ i : Fin n,
            (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
              (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)) := by
      simp_rw [hGradIntegrand]
      let R : Fin m → (Fin n → DataSpace d) → ℝ := fun k z => ∑ i : Fin n,
        coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
          gradInner (fac k i) (psiTilde t) (z i)
      have hRint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          Integrable (R k) (Measure.pi (fun _ : Fin n => mu t)) := by
        intro k _
        exact MeasureTheory.integrable_finset_sum
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun (i : Fin n) (z : Fin n → DataSpace d) =>
            coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
              gradInner (fac k i) (psiTilde t) (z i))
          (fun i _ => (hGradKI k i).1)
      have hstep := MeasureTheory.integral_finset_sum
        (s := (Finset.univ : Finset (Fin m))) (f := R) hRint
      refine hstep.trans ?_
      refine Finset.sum_congr rfl ?_
      intro k _
      let Rk : Fin n → (Fin n → DataSpace d) → ℝ := fun (i : Fin n)
          (z : Fin n → DataSpace d) =>
        coef k * (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) *
          gradInner (fac k i) (psiTilde t) (z i)
      have hRkint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (Rk i) (Measure.pi (fun _ : Fin n => mu t)) :=
        fun i _ => (hGradKI k i).1
      have hstepk := MeasureTheory.integral_finset_sum
        (s := (Finset.univ : Finset (Fin n))) (f := Rk) hRkint
      refine hstepk.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [(hGradKI k i).2]
      ring
    have hScoreKI : ∀ (k : Fin m) (i : Fin n),
        Integrable (fun z : Fin n → DataSpace d =>
          coef k * ((fac k i (z i) * psi t (z i)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)))
          (Measure.pi (fun _ : Fin n => mu t)) ∧
        (∫ z : Fin n → DataSpace d,
          coef k * ((fac k i (z i) * psi t (z i)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        = coef k * ((∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) := by
      intro k i
      let Q : Fin n → DataSpace d → ℝ := fun j x =>
        if j = i then fac k i x * psi t x else fac k j x
      have hQ_apply : ∀ z : Fin n → DataSpace d,
          (∏ j : Fin n, Q j (z j)) =
            (fac k i (z i) * psi t (z i)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j) := by
        intro z
        conv_lhs =>
          rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.prod_insert (by simp)]
        have hQi : Q i (z i) = fac k i (z i) * psi t (z i) := by simp [Q]
        rw [hQi]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Q, hji]
      have hQint : ∀ j : Fin n, Integrable (Q j) (mu t) := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [Q] using hIntScore k i
        · have hQj : Q j = fac k j := by
            funext x
            simp [Q, hji]
          rw [hQj]
          exact hfac_int k j htIcc
      have hprodIntble : Integrable (fun z : Fin n → DataSpace d =>
            ∏ j : Fin n, Q j (z j)) (Measure.pi (fun _ : Fin n => mu t)) :=
        MeasureTheory.Integrable.fintype_prod (f := Q) (μ := fun _ : Fin n => mu t) hQint
      have hprodIntegral :
          (∏ j : Fin n, ∫ x : DataSpace d, Q j x ∂(mu t)) =
            (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t := by
        conv_lhs =>
          rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.prod_insert (by simp)]
        have hQi : (∫ x : DataSpace d, Q i x ∂(mu t)) =
            ∫ x : DataSpace d, fac k i x * psi t x ∂(mu t) := by simp [Q]
        rw [hQi]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Q, hji, g]
      have hfun : (fun z : Fin n → DataSpace d =>
            coef k * ((fac k i (z i) * psi t (z i)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j))) =
          (fun z : Fin n → DataSpace d => coef k * ∏ j : Fin n, Q j (z j)) := by
        funext z
        rw [hQ_apply z]
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact hprodIntble.const_mul (coef k)
      · rw [hfun, MeasureTheory.integral_const_mul]
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (f := Q) (μ := fun _ : Fin n => mu t)]
        rw [hprodIntegral]
    have hScoreIntegrand : ∀ z : Fin n → DataSpace d,
        ((∑ k : Fin m, coef k * ∏ j : Fin n, fac k j (z j)) *
          (∑ i : Fin n, psi t (z i))) =
        ∑ k : Fin m, ∑ i : Fin n,
          coef k * ((fac k i (z i) * psi t (z i)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)) := by
      intro z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hsplit : (∏ j : Fin n, fac k j (z j)) =
          fac k i (z i) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j) := by
        conv_lhs =>
          rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [Finset.prod_insert (by simp)]
      rw [hsplit]
      ring
    have hScoreInt :
        (∫ z : Fin n → DataSpace d,
          ((∑ k : Fin m, coef k * ∏ j : Fin n, fac k j (z j)) *
            (∑ i : Fin n, psi t (z i)))
          ∂(Measure.pi (fun _ : Fin n => mu t)))
        = ∑ k : Fin m, coef k * ∑ i : Fin n,
            (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t := by
      simp_rw [hScoreIntegrand]
      let R : Fin m → (Fin n → DataSpace d) → ℝ := fun k z => ∑ i : Fin n,
        coef k * ((fac k i (z i) * psi t (z i)) *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j))
      have hRint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          Integrable (R k) (Measure.pi (fun _ : Fin n => mu t)) := by
        intro k _
        exact MeasureTheory.integrable_finset_sum
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun (i : Fin n) (z : Fin n → DataSpace d) =>
            coef k * ((fac k i (z i) * psi t (z i)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j)))
          (fun i _ => (hScoreKI k i).1)
      have hstep := MeasureTheory.integral_finset_sum
        (s := (Finset.univ : Finset (Fin m))) (f := R) hRint
      refine hstep.trans ?_
      refine Finset.sum_congr rfl ?_
      intro k _
      let Rk : Fin n → (Fin n → DataSpace d) → ℝ := fun (i : Fin n)
          (z : Fin n → DataSpace d) =>
        coef k * ((fac k i (z i) * psi t (z i)) *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, fac k j (z j))
      have hRkint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (Rk i) (Measure.pi (fun _ : Fin n => mu t)) :=
        fun i _ => (hScoreKI k i).1
      have hstepk := MeasureTheory.integral_finset_sum
        (s := (Finset.univ : Finset (Fin n))) (f := Rk) hRkint
      refine hstepk.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [(hScoreKI k i).2]
    rw [hGradInt, hScoreInt]
    symm
    have hterm_decomp : ∀ k : Fin m,
        coef k * (∑ i : Fin n,
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i) =
        (1 - lam) * (coef k * (∑ i : Fin n,
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
            (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)))) +
        lam * (coef k * (∑ i : Fin n,
          (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t)) := by
      intro k
      have hsum_point : (∑ i : Fin n,
            (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i) =
          ∑ i : Fin n,
            ((1 - lam) * ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
                (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t))) +
             lam * ((∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
                ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [ap]
        ring
      rw [hsum_point, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    calc
      (∑ k : Fin m, coef k * (∑ i : Fin n,
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) * ap k i)) =
          ∑ k : Fin m,
            ((1 - lam) * (coef k * (∑ i : Fin n,
              (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
                (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)))) +
             lam * (coef k * (∑ i : Fin n,
              (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
                ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t))) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        exact hterm_decomp k
      _ = (∑ k : Fin m,
            (1 - lam) * (coef k * (∑ i : Fin n,
              (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
                (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t))))) +
          (∑ k : Fin m,
            lam * (coef k * (∑ i : Fin n,
              (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
                ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t))) := by
        rw [Finset.sum_add_distrib]
      _ = (1 - lam) * (∑ k : Fin m, coef k * (∑ i : Fin n,
              (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t) *
                (∫ x : DataSpace d, gradInner (fac k i) (psiTilde t) x ∂(mu t)))) +
          lam * (∑ k : Fin m, coef k * (∑ i : Fin n,
              (∫ x : DataSpace d, fac k i x * psi t x ∂(mu t)) *
                ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g k j t)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
  /- @proof-region region.target-node.session.e33ff0b91ca7683a end -/

end Statlib.Imported

