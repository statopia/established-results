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
theorem finite_tensor_sum_product_weak_solution_a845262b : ∀ {d n : ℕ} (hn : 0 < n) (lam : ℝ)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hscalar : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(mu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(mu s))
          ((1 - lam) * (∫ x, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x, f x * psi t x ∂(mu t))) t)
    (m : ℕ) (c : Fin m → ℝ) (fj : Fin m → Fin n → DataSpace d → ℝ)
    (hfj : ∀ j : Fin m, ∀ i : Fin n, SmoothCompactSupport (fj j i))
    (hint : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ j : Fin m, ∀ i : Fin n,
        Integrable (fun x : DataSpace d => gradInner (fj j i) (psiTilde t) x) (mu t) ∧
        Integrable (fun x : DataSpace d => fj j i x * psi t x) (mu t)),
    let G : (Fin n → DataSpace d) → ℝ :=
      fun z => ∑ j : Fin m, c j * ∏ i : Fin n, fj j i (z i)
    let nu : ℝ → Measure (Fin n → DataSpace d) :=
      fun t => Measure.pi (fun _ : Fin n => mu t)
    let M : ℝ → ℝ := fun t => ∫ z, G z ∂(nu t)
    AbsolutelyContinuousOnInterval M 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt M
          ((1 - lam) * (∫ z, (∑ i : Fin n,
              gradInner (fun y : DataSpace d => G (Function.update z i y)) (psiTilde t) (z i)) ∂(nu t)) +
           lam * (∫ z, G z * (∑ i : Fin n, psi t (z i)) ∂(nu t))) t := by
  /- @proof-region region.target-node.session.e766a7ac83facc26 begin -/
  intro d n hn lam μ hμ psi psiT hscalar m c fji hfji hint
  dsimp only
  classical
  let mji : Fin m → Fin n → ℝ → ℝ := fun j i t => ∫ x : DataSpace d, fji j i x ∂(μ t)
  let pj : Fin m → ℝ → ℝ := fun j t => ∏ i : Fin n, mji j i t
  have hInt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j i, Integrable (fji j i) (μ t) := by
    intro t ht j i
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    exact (hfji j i).1.continuous.integrable_of_hasCompactSupport (hfji j i).2
  have hprodInt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin m,
      ∫ z : Fin n → DataSpace d, (∏ i : Fin n, fji j i (z i)) ∂(Measure.pi fun _ : Fin n => μ t)
        = pj j t := by
    intro t ht j
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => μ t) (fun (i : Fin n) (x : DataSpace d) => fji j i x)
  have hACm : ∀ j i, AbsolutelyContinuousOnInterval (mji j i) 0 1 := by
    intro j i
    exact (hscalar (fji j i) (hfji j i)).1
  have hAC_const : ∀ (κ a b : ℝ),
      AbsolutelyContinuousOnInterval (fun _ : ℝ => κ) a b := by
    intro κ a b
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) ?_
    intro x hx y hy
    simp
  have hprodAC_aux : ∀ (j : Fin m) (s : Finset (Fin n)),
      AbsolutelyContinuousOnInterval (fun t => ∏ i ∈ s, mji j i t) 0 1 := by
    intro j s
    induction s using Finset.induction_on with
    | empty =>
        simpa using hAC_const (1 : ℝ) 0 1
    | insert a s ha ih =>
        have hmul : AbsolutelyContinuousOnInterval
            ((fun t => ∏ i ∈ s, mji j i t) * (mji j a)) 0 1 :=
          ih.mul (hACm j a)
        simpa [Finset.prod_insert ha, mul_comm] using hmul
  have hpjAC : ∀ j, AbsolutelyContinuousOnInterval (pj j) 0 1 := by
    intro j
    simpa [pj] using hprodAC_aux j Finset.univ
  have hsumAC_aux : ∀ s : Finset (Fin m),
      AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, c j * pj j t) 0 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using hAC_const (0 : ℝ) 0 1
    | insert a s ha ih =>
        have hca : AbsolutelyContinuousOnInterval (fun t => c a * pj a t) 0 1 :=
          AbsolutelyContinuousOnInterval.const_mul (c a) (hpjAC a)
        have hsum : AbsolutelyContinuousOnInterval
            ((fun t => c a * pj a t) + (fun t => ∑ j ∈ s, c j * pj j t)) 0 1 :=
          hca.add ih
        simpa [Finset.sum_insert ha, Pi.add_apply] using hsum
  have hMsumAC : AbsolutelyContinuousOnInterval
      (fun t => ∑ j : Fin m, c j * pj j t) 0 1 := by
    simpa using hsumAC_aux Finset.univ
  have hbound : ∀ j i, ∃ C : ℝ, ∀ x : DataSpace d, ‖fji j i x‖ ≤ C := by
    intro j i
    exact (hfji j i).2.exists_bound_of_continuous (hfji j i).1.continuous
  choose C hC using hbound
  have hIntProd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin m,
      Integrable (fun z : Fin n → DataSpace d => ∏ i : Fin n, fji j i (z i))
        (Measure.pi fun _ : Fin n => μ t) := by
    intro t ht j
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hcont : Continuous (fun z : Fin n → DataSpace d =>
        ∏ i : Fin n, fji j i (z i)) := by
      exact continuous_finset_prod Finset.univ
        (fun i _ => (hfji j i).1.continuous.comp (continuous_apply i))
    refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
      (∏ i : Fin n, C j i) ?_
    filter_upwards with z
    rw [norm_prod]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hC j i (z i))
  have hM_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ z : Fin n → DataSpace d,
          (∑ j : Fin m, c j * ∏ i : Fin n, fji j i (z i))
          ∂(Measure.pi fun _ : Fin n => μ t)
        = ∑ j : Fin m, c j * pj j t := by
    intro t ht
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hIntTerms : ∀ j : Fin m,
        Integrable (fun z : Fin n → DataSpace d =>
          c j * ∏ i : Fin n, fji j i (z i))
          (Measure.pi fun _ : Fin n => μ t) :=
      fun j => (hIntProd t ht j).const_mul (c j)
    calc
      ∫ z : Fin n → DataSpace d,
          (∑ j : Fin m, c j * ∏ i : Fin n, fji j i (z i))
          ∂(Measure.pi fun _ : Fin n => μ t)
          = ∑ j : Fin m,
              ∫ z : Fin n → DataSpace d,
                c j * ∏ i : Fin n, fji j i (z i)
                ∂(Measure.pi fun _ : Fin n => μ t) := by
              rw [MeasureTheory.integral_finset_sum]
              intro j hj
              exact hIntTerms j
      _ = ∑ j : Fin m, c j * (∫ z : Fin n → DataSpace d,
                ∏ i : Fin n, fji j i (z i)
                ∂(Measure.pi fun _ : Fin n => μ t)) := by
              simp_rw [MeasureTheory.integral_const_mul]
      _ = ∑ j : Fin m, c j * pj j t := by
              congr 1
              ext j
              rw [hprodInt t ht j]
  have hIoc_bounds : ∀ {a b : ℝ}, a < b → Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) 1 →
      0 ≤ a ∧ b ≤ 1 := by
    intro a b hab hsub
    constructor
    · by_contra h
      have ha0 : a < 0 := lt_of_not_ge h
      let y : ℝ := (a + min b 0) / 2
      have hay : a < y := by
        have : a < min b 0 := lt_min hab ha0
        dsimp [y]
        linarith
      have hyb : y ≤ b := by
        dsimp [y]
        have : min b 0 ≤ b := min_le_left _ _
        linarith
      have hy0 : y < 0 := by
        dsimp [y]
        have : min b 0 ≤ 0 := min_le_right _ _
        linarith
      have hy := hsub ⟨hay, hyb⟩
      linarith [hy.1]
    · by_contra h
      have h1b : 1 < b := lt_of_not_ge h
      let y : ℝ := (max a 1 + b) / 2
      have hay : a < y := by
        have : a ≤ max a 1 := le_max_left _ _
        dsimp [y]
        linarith
      have hyb : y ≤ b := by
        have : max a 1 < b := max_lt hab h1b
        dsimp [y]
        linarith
      have hy1 : 1 < y := by
        have : 1 ≤ max a 1 := le_max_right _ _
        dsimp [y]
        linarith
      have hy := hsub ⟨hay, hyb⟩
      linarith [hy.2]
  let dji : Fin m → Fin n → ℝ → ℝ := fun j i t =>
    (1 - lam) * (∫ x : DataSpace d, gradInner (fji j i) (psiT t) x ∂(μ t)) +
    lam * (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t))
  let pjderiv : Fin m → ℝ → ℝ := fun j t =>
    ∑ i : Fin n,
      (∏ k ∈ (Finset.univ.erase i), mji j k t) * dji j i t
  have hae_scalar : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ p : Fin m × Fin n, HasDerivAt (mji p.1 p.2) (dji p.1 p.2 t) t := by
    rw [MeasureTheory.ae_all_iff]
    intro p
    exact (hscalar (fji p.1 p.2) (hfji p.1 p.2)).2
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    rw [MeasureTheory.ae_iff]
    have hzero : volume ({0, 1} : Set ℝ) = 0 := by
      have hsub : ({0, 1} : Set ℝ) ⊆ ({0} ∪ {1} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp
      exact measure_mono_null hsub
        (measure_union_null (measure_singleton 0) (measure_singleton 1))
    refine measure_mono_null ?_ hzero
    intro x hx
    have hx' : ¬ (x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Ioo (0 : ℝ) 1) := hx
    have hc : x ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra h
      exact hx' (fun hc => (h hc).elim)
    have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := by
      intro hi
      exact hx' (fun _ => hi)
    have hend : x = 0 ∨ x = 1 := by
      rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc hc with h0 | h1 | hmid
      · exact Or.inl h0
      · exact Or.inr h1
      · exact (hnot hmid).elim
    simpa using hend
  constructor
  · rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      (absolutelyContinuousOnInterval_iff (fun t => ∑ j : Fin m, c j * pj j t) 0 1).mp
        hMsumAC ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro E hE hlen
    have hsum_eq : (∑ i ∈ Finset.range E.1,
          dist ((fun t : ℝ => ∫ z : Fin n → DataSpace d,
              (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k))
              ∂(Measure.pi fun _ : Fin n => μ t)) (E.2 i).1)
            ((fun t : ℝ => ∫ z : Fin n → DataSpace d,
              (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k))
              ∂(Measure.pi fun _ : Fin n => μ t)) (E.2 i).2))
        = ∑ i ∈ Finset.range E.1,
          dist ((fun t => ∑ j : Fin m, c j * pj j t) (E.2 i).1)
            ((fun t => ∑ j : Fin m, c j * pj j t) (E.2 i).2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      let t₁ : ℝ := (E.2 i).1
      let t₂ : ℝ := (E.2 i).2
      have hsub := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hE
        (Finset.mem_range.mp hi)
      rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hsub
      change Set.uIoc t₁ t₂ ⊆ Set.Ioc (0 : ℝ) 1 at hsub
      change dist
        (∫ z : Fin n → DataSpace d,
            (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k))
            ∂(Measure.pi fun _ : Fin n => μ t₁))
        (∫ z : Fin n → DataSpace d,
            (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k))
            ∂(Measure.pi fun _ : Fin n => μ t₂))
        = dist (∑ j : Fin m, c j * pj j t₁) (∑ j : Fin m, c j * pj j t₂)
      rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · rw [Set.uIoc_of_le (le_of_lt hlt)] at hsub
        rcases hIoc_bounds hlt hsub with ⟨h0, h2⟩
        have ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, le_trans (le_of_lt hlt) h2⟩
        have ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans h0 (le_of_lt hlt), h2⟩
        rw [hM_eq t₁ ht1, hM_eq t₂ ht2]
      · rw [← heq]
        rw [dist_self, dist_self]
      · rw [dist_comm (∫ z : Fin n → DataSpace d,
            (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k))
            ∂(Measure.pi fun _ : Fin n => μ t₁)),
          dist_comm (∑ j : Fin m, c j * pj j t₁)]
        rw [Set.uIoc_comm, Set.uIoc_of_le (le_of_lt hgt)] at hsub
        rcases hIoc_bounds hgt hsub with ⟨h0, h1⟩
        have ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, le_trans (le_of_lt hgt) h1⟩
        have ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans h0 (le_of_lt hgt), h1⟩
        rw [hM_eq t₂ ht2, hM_eq t₁ ht1]
    rw [hsum_eq]
    exact hδ E hE hlen
  · filter_upwards [hae_scalar, hae_Ioo, hint] with t hsc htIoo hintt
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htIoo.1, le_of_lt htIoo.2⟩
    haveI : IsProbabilityMeasure (μ t) := (hμ t htIcc).1
    let ν : Measure (Fin n → DataSpace d) := Measure.pi fun _ : Fin n => μ t
    let gTrans : Fin m → Fin n → Fin n → DataSpace d → ℝ :=
      fun j i k x => if k = i then gradInner (fji j i) (psiT t) x else fji j k x
    let gSource : Fin m → Fin n → Fin n → DataSpace d → ℝ :=
      fun j i k x => if k = i then fji j i x * psi t x else fji j k x
    have hTransInt : ∀ j i, Integrable (fun z : Fin n → DataSpace d =>
        ∏ k : Fin n, gTrans j i k (z k)) ν := by
      intro j i
      refine MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin n => μ t) ?_
      intro k
      by_cases hk : k = i
      · subst k
        simpa [gTrans] using (hintt j i).1
      · simpa [gTrans, hk] using hInt t htIcc j k
    have hSourceInt : ∀ j i, Integrable (fun z : Fin n → DataSpace d =>
        ∏ k : Fin n, gSource j i k (z k)) ν := by
      intro j i
      refine MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin n => μ t) ?_
      intro k
      by_cases hk : k = i
      · subst k
        simpa [gSource] using (hintt j i).2
      · simpa [gSource, hk] using hInt t htIcc j k
    have hTrans_eq : ∀ (j : Fin m) (i : Fin n) (z : Fin n → DataSpace d),
        (∏ k : Fin n, gTrans j i k (z k))
          = (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
              gradInner (fji j i) (psiT t) (z i) := by
      intro j i z
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => gTrans j i k (z k)) (Finset.mem_univ i)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [gTrans, hki]
      · simp [gTrans]
    have hSource_eq : ∀ (j : Fin m) (i : Fin n) (z : Fin n → DataSpace d),
        (∏ k : Fin n, gSource j i k (z k))
          = (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
              (fji j i (z i) * psi t (z i)) := by
      intro j i z
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => gSource j i k (z k)) (Finset.mem_univ i)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [gSource, hki]
      · simp [gSource]
    have hKgradInt : ∀ j i, Integrable (fun z : Fin n → DataSpace d =>
        (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
          gradInner (fji j i) (psiT t) (z i)) ν := by
      intro j i
      have hEq : (fun z : Fin n → DataSpace d => ∏ k : Fin n, gTrans j i k (z k))
          = fun z => (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
              gradInner (fji j i) (psiT t) (z i) := by
        funext z
        exact hTrans_eq j i z
      have h' := hTransInt j i
      rw [hEq] at h'
      exact h'
    have hSourceTermInt : ∀ j i, Integrable (fun z : Fin n → DataSpace d =>
        (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
          (fji j i (z i) * psi t (z i))) ν := by
      intro j i
      have hEq : (fun z : Fin n → DataSpace d => ∏ k : Fin n, gSource j i k (z k))
          = fun z => (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
              (fji j i (z i) * psi t (z i)) := by
        funext z
        exact hSource_eq j i z
      have h' := hSourceInt j i
      rw [hEq] at h'
      exact h'
    have hdiff_fji : ∀ j i, Differentiable ℝ (fji j i) := by
      intro j i
      exact (hfji j i).1.differentiable (by simp)
    have hslice_prod : ∀ (j : Fin m) (i : Fin n) (z : Fin n → DataSpace d),
        (fun y : DataSpace d =>
            ∏ k : Fin n, fji j k (Function.update z i y k))
          = fun y : DataSpace d =>
              (∏ k ∈ Finset.univ.erase i, fji j k (z k)) * fji j i y := by
      intro j i z
      funext y
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => fji j k (Function.update z i y k)) (Finset.mem_univ i)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki]
      · simp
    have hpderiv_slice : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d =>
          ∑ j : Fin m, c j *
            ∏ k : Fin n, fji j k (Function.update z i y k)) (z i) a
          = ∑ j : Fin m,
              c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                pderiv (fji j i) (z i) a := by
      intro z i a
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          HasFDerivAt (fun y : DataSpace d =>
              c j * ∏ k : Fin n, fji j k (Function.update z i y k))
            ((c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k))) •
              fderiv ℝ (fji j i) (z i)) (z i) := by
        intro j hj
        have hEq : (fun y : DataSpace d =>
            c j * ∏ k : Fin n, fji j k (Function.update z i y k))
            = fun y : DataSpace d =>
              (c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k))) *
                fji j i y := by
          funext y
          have hy := congrFun (hslice_prod j i z) y
          rw [hy]
          ring
        rw [hEq]
        exact ((hdiff_fji j i) (z i)).hasFDerivAt.const_mul
          (c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k)))
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) hterm
      rw [pderiv, hsum.fderiv]
      simp [pderiv, ContinuousLinearMap.sum_apply, mul_assoc]
    have hgrad_slice : ∀ (z : Fin n → DataSpace d) (i : Fin n),
        gradInner (fun y : DataSpace d =>
          ∑ j : Fin m, c j *
            ∏ k : Fin n, fji j k (Function.update z i y k))
          (psiT t) (z i)
          = ∑ j : Fin m,
              c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                gradInner (fji j i) (psiT t) (z i) := by
      intro z i
      simp only [gradInner]
      simp_rw [hpderiv_slice, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j hj
      calc
        (∑ a : Fin d,
            (c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
              pderiv (fji j i) (z i) a) *
              pderiv (psiT t) (z i) a)
            = ∑ a : Fin d,
                (c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k))) *
                  (pderiv (fji j i) (z i) a *
                    pderiv (psiT t) (z i) a) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              ring
        _ = (c j * (∏ k ∈ Finset.univ.erase i, fji j k (z k))) *
              ∑ a : Fin d,
                pderiv (fji j i) (z i) a *
                  pderiv (psiT t) (z i) a := by
              rw [Finset.mul_sum]
    have hTrans_factor : ∀ j i,
        ∫ z : Fin n → DataSpace d,
          (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
            gradInner (fji j i) (psiT t) (z i) ∂ν
          = (∏ k ∈ Finset.univ.erase i, mji j k t) *
              (∫ x : DataSpace d, gradInner (fji j i) (psiT t) x ∂(μ t)) := by
      intro j i
      have hEqFun : (fun z : Fin n → DataSpace d =>
          (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
            gradInner (fji j i) (psiT t) (z i))
          = fun z => ∏ k : Fin n, gTrans j i k (z k) := by
        funext z
        rw [← hTrans_eq j i z]
      rw [hEqFun, MeasureTheory.integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => ∫ x : DataSpace d, gTrans j i k x ∂(μ t)) (Finset.mem_univ i)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [gTrans, hki, mji]
      · simp [gTrans]
    have hSource_factor : ∀ j i,
        ∫ z : Fin n → DataSpace d,
          (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
            (fji j i (z i) * psi t (z i)) ∂ν
          = (∏ k ∈ Finset.univ.erase i, mji j k t) *
              (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t)) := by
      intro j i
      have hEqFun : (fun z : Fin n → DataSpace d =>
          (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
            (fji j i (z i) * psi t (z i)))
          = fun z => ∏ k : Fin n, gSource j i k (z k) := by
        funext z
        rw [← hSource_eq j i z]
      rw [hEqFun, MeasureTheory.integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k => ∫ x : DataSpace d, gSource j i k x ∂(μ t)) (Finset.mem_univ i)]
      rw [mul_comm]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [gSource, hki, mji]
      · simp [gSource]
    have hder_pj : ∀ j : Fin m, HasDerivAt (pj j) (pjderiv j t) t := by
      intro j
      have hprod := HasDerivAt.finset_prod (u := Finset.univ)
        (f := fun i s => mji j i s) (f' := fun i => dji j i t)
        (by intro i hi; exact hsc (j, i))
      have hfun : pj j =ᶠ[nhds t]
          (∏ i : Fin n, fun s : ℝ => mji j i s) := by
        filter_upwards with s
        simp [pj, Finset.prod_apply]
      have hprod' := hprod.congr_of_eventuallyEq hfun
      simpa [pjderiv] using hprod'
    have hder_sum : HasDerivAt (fun s : ℝ => ∑ j : Fin m, c j * pj j s)
        (∑ j : Fin m, c j * pjderiv j t) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ) ?_
      intro j hj
      exact (hder_pj j).const_mul (c j)
    have hEq_near :
        (fun s : ℝ => ∫ z : Fin n → DataSpace d,
            (∑ j : Fin m, c j * ∏ i : Fin n, fji j i (z i))
            ∂(Measure.pi fun _ : Fin n => μ s))
          =ᶠ[nhds t] (fun s : ℝ => ∑ j : Fin m, c j * pj j s) := by
      filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
      exact hM_eq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hder_F : HasDerivAt
        (fun s : ℝ => ∫ z : Fin n → DataSpace d,
            (∑ j : Fin m, c j * ∏ i : Fin n, fji j i (z i))
            ∂(Measure.pi fun _ : Fin n => μ s))
        (∑ j : Fin m, c j * pjderiv j t) t :=
      hder_sum.congr_of_eventuallyEq hEq_near
    have hInt_grad_i : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d =>
          gradInner (fun y : DataSpace d =>
            ∑ j : Fin m, c j *
              ∏ k : Fin n, fji j k (Function.update z i y k))
            (psiT t) (z i)) ν := by
      intro i
      have hEq : (fun z : Fin n → DataSpace d =>
          gradInner (fun y : DataSpace d =>
            ∑ j : Fin m, c j *
              ∏ k : Fin n, fji j k (Function.update z i y k))
            (psiT t) (z i))
          = fun z => ∑ j : Fin m,
              c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                gradInner (fji j i) (psiT t) (z i)) := by
        funext z
        rw [hgrad_slice z i]
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      rw [hEq]
      exact MeasureTheory.integrable_finset_sum Finset.univ
        (fun j hj => (hKgradInt j i).const_mul (c j))
    have hItrans_eval :
        (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d =>
              ∑ j : Fin m, c j *
                ∏ k : Fin n, fji j k (Function.update z i y k))
              (psiT t) (z i)) ∂ν)
          = ∑ j : Fin m, c j * ∑ i : Fin n,
              (∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d,
                  gradInner (fji j i) (psiT t) x ∂(μ t)) := by
      calc
        (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d =>
              ∑ j : Fin m, c j *
                ∏ k : Fin n, fji j k (Function.update z i y k))
              (psiT t) (z i)) ∂ν)
            = ∑ i : Fin n, ∫ z : Fin n → DataSpace d,
                gradInner (fun y : DataSpace d =>
                  ∑ j : Fin m, c j *
                    ∏ k : Fin n, fji j k (Function.update z i y k))
                  (psiT t) (z i) ∂ν := by
              exact MeasureTheory.integral_finset_sum Finset.univ
                (fun i hi => hInt_grad_i i)
        _ = ∑ i : Fin n, ∫ z : Fin n → DataSpace d,
              (∑ j : Fin m,
                c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                  gradInner (fji j i) (psiT t) (z i))) ∂ν := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              congr 1
              funext z
              rw [hgrad_slice z i]
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
        _ = ∑ i : Fin n, ∑ j : Fin m, ∫ z : Fin n → DataSpace d,
              c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                gradInner (fji j i) (psiT t) (z i)) ∂ν := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact MeasureTheory.integral_finset_sum Finset.univ
                (fun j hj => (hKgradInt j i).const_mul (c j))
        _ = ∑ i : Fin n, ∑ j : Fin m,
              c j * (∫ z : Fin n → DataSpace d,
                (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                  gradInner (fji j i) (psiT t) (z i) ∂ν) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [MeasureTheory.integral_const_mul]
        _ = ∑ i : Fin n, ∑ j : Fin m,
              c j * ((∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d,
                  gradInner (fji j i) (psiT t) x ∂(μ t))) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hTrans_factor j i]
        _ = ∑ j : Fin m, c j * ∑ i : Fin n,
              (∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d,
                  gradInner (fji j i) (psiT t) x ∂(μ t)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [← Finset.mul_sum]
    have hsource_point : ∀ z : Fin n → DataSpace d,
        (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k)) *
          (∑ i : Fin n, psi t (z i))
          = ∑ i : Fin n, ∑ j : Fin m,
              c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                (fji j i (z i) * psi t (z i))) := by
      intro z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : Fin n => fji j k (z k)) (Finset.mem_univ i)]
      ring
    have hInt_source_i : ∀ i : Fin n,
        Integrable (fun z : Fin n → DataSpace d => ∑ j : Fin m,
          c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
            (fji j i (z i) * psi t (z i)))) ν := by
      intro i
      exact MeasureTheory.integrable_finset_sum Finset.univ
        (fun j hj => (hSourceTermInt j i).const_mul (c j))
    have hIsource_eval :
        (∫ z : Fin n → DataSpace d,
          (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k)) *
            (∑ i : Fin n, psi t (z i)) ∂ν)
          = ∑ j : Fin m, c j * ∑ i : Fin n,
              (∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t)) := by
      calc
        (∫ z : Fin n → DataSpace d,
          (∑ j : Fin m, c j * ∏ k : Fin n, fji j k (z k)) *
            (∑ i : Fin n, psi t (z i)) ∂ν)
            = ∫ z : Fin n → DataSpace d,
                (∑ i : Fin n, ∑ j : Fin m,
                  c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                    (fji j i (z i) * psi t (z i)))) ∂ν := by
              congr 1
              funext z
              exact hsource_point z
        _ = ∑ i : Fin n, ∫ z : Fin n → DataSpace d,
              (∑ j : Fin m,
                c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                  (fji j i (z i) * psi t (z i)))) ∂ν := by
              exact MeasureTheory.integral_finset_sum Finset.univ
                (fun i hi => hInt_source_i i)
        _ = ∑ i : Fin n, ∑ j : Fin m, ∫ z : Fin n → DataSpace d,
              c j * ((∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                (fji j i (z i) * psi t (z i))) ∂ν := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact MeasureTheory.integral_finset_sum Finset.univ
                (fun j hj => (hSourceTermInt j i).const_mul (c j))
        _ = ∑ i : Fin n, ∑ j : Fin m,
              c j * (∫ z : Fin n → DataSpace d,
                (∏ k ∈ Finset.univ.erase i, fji j k (z k)) *
                  (fji j i (z i) * psi t (z i)) ∂ν) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [MeasureTheory.integral_const_mul]
        _ = ∑ i : Fin n, ∑ j : Fin m,
              c j * ((∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t))) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hSource_factor j i]
        _ = ∑ j : Fin m, c j * ∑ i : Fin n,
              (∏ k ∈ Finset.univ.erase i, mji j k t) *
                (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [← Finset.mul_sum]
    have hR : (∑ j : Fin m, c j * pjderiv j t) =
        ((1 - lam) *
            (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner
                  (fun y : DataSpace d =>
                    (∑ j : Fin m, c j *
                      ∏ k : Fin n, fji j k (Function.update z i y k)))
                  (psiT t) (z i))
              ∂(Measure.pi fun _ : Fin n => μ t)) +
          lam *
            (∫ z : Fin n → DataSpace d,
              (∑ j : Fin m, c j * ∏ i : Fin n, fji j i (z i)) *
                (∑ i : Fin n, psi t (z i))
              ∂(Measure.pi fun _ : Fin n => μ t))) := by
      have hItrans_eval' := hItrans_eval
      dsimp only [ν] at hItrans_eval'
      have hIsource_eval' := hIsource_eval
      dsimp only [ν] at hIsource_eval'
      rw [hItrans_eval', hIsource_eval']
      let Tj : Fin m → ℝ := fun j => ∑ i : Fin n,
        (∏ k ∈ Finset.univ.erase i, mji j k t) *
          (∫ x : DataSpace d, gradInner (fji j i) (psiT t) x ∂(μ t))
      let Sj : Fin m → ℝ := fun j => ∑ i : Fin n,
        (∏ k ∈ Finset.univ.erase i, mji j k t) *
          (∫ x : DataSpace d, fji j i x * psi t x ∂(μ t))
      have hpj_expand : ∀ j : Fin m, pjderiv j t =
          (1 - lam) * Tj j + lam * Sj j := by
        intro j
        simp only [pjderiv, Tj, Sj, dji, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
      calc
        (∑ j : Fin m, c j * pjderiv j t)
            = ∑ j : Fin m, c j * ((1 - lam) * Tj j + lam * Sj j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hpj_expand j]
        _ = ∑ j : Fin m,
              ((1 - lam) * (c j * Tj j) + lam * (c j * Sj j)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
        _ = (∑ j : Fin m, (1 - lam) * (c j * Tj j)) +
              ∑ j : Fin m, lam * (c j * Sj j) := by
              rw [Finset.sum_add_distrib]
        _ = (1 - lam) * (∑ j : Fin m, c j * Tj j) +
              lam * (∑ j : Fin m, c j * Sj j) := by
              congr 1
              · rw [Finset.mul_sum]
              · rw [Finset.mul_sum]
    rw [hR] at hder_F
    exact hder_F
  /- @proof-region region.target-node.session.e766a7ac83facc26 end -/

end Statlib.Imported

