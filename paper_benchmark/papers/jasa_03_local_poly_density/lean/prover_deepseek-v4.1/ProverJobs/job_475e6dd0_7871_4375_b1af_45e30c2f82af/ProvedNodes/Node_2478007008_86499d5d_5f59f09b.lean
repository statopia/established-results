import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1511581871_308699db_702965b9

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem degenerate_u_statistic_remainder_l2_86499d5d : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ)
    (h : ℕ → ℝ)
    (ψ : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin (p + 1)))
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hpsi_meas : ∀ n : ℕ, Measurable (ψ n))
    (hpsi_sq : ∀ n : ℕ,
      Integrable (fun ω : Ω => ‖ψ n (X 0 ω, X 1 ω)‖ ^ (2 : ℕ)) μ)
    (hpsi_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ (2 : ℕ) ∂μ)
      h)
    (hslice_left : ∀ (n : ℕ) (z : ℝ),
      Integrable (fun w : ℝ => ψ n (w, z)) ν ∧
      (∫ w : ℝ, ψ n (w, z) ∂ν) = 0)
    (hslice_right : ∀ (n : ℕ) (y : ℝ),
      Integrable (fun w : ℝ => ψ n (y, w)) ν ∧
      (∫ w : ℝ, ψ n (y, w) ∂ν) = 0),
    let R : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n ω => if n = 0 then 0 else
        ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            ψ n (X (i : ℕ) ω, X (j : ℕ) ω)
          else 0
    (∀ n : ℕ, Integrable (fun ω : Ω => ‖R n ω‖ ^ (2 : ℕ)) μ) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ)
        h := by
  /- @proof-region region.target-node.session.2caff457b9b84469 begin -/
  intro Ω _ μ _ ν _ X p h ψ hX_meas hX_indep hX_law hpsi_meas hpsi_sq hpsi_rate hslice_left hslice_right
  have hψ_meas := hpsi_meas
  have hψ_mem := hpsi_sq
  have hψ_bigO := hpsi_rate
  have hψ_marg : ∀ (n : ℕ) (y z : ℝ),
      (Integrable (fun w : ℝ => ψ n (y, w)) ν ∧ (∫ w : ℝ, ψ n (y, w) ∂ν = 0)) ∧
      (Integrable (fun w : ℝ => ψ n (w, z)) ν ∧ (∫ w : ℝ, ψ n (w, z) ∂ν = 0)) := by
    intro n y z
    exact ⟨hslice_right n y, hslice_left n z⟩
  have hR_eq : ∀ (n : ℕ) (ω : Ω),
      (if n = 0 then (0 : EuclideanSpace ℝ (Fin (p + 1))) else
        ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then ψ n (X (i : ℕ) ω, X (j : ℕ) ω) else 0) =
      ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i < j then ψ n (X i ω, X j ω) else
          (0 : EuclideanSpace ℝ (Fin (p + 1))) := by
    intro n ω
    by_cases hn : n = 0
    · subst n
      simp
    · simp only [if_neg hn]
      congr 1
      rw [Fin.sum_univ_eq_sum_range
        (fun i => ∑ j : Fin n,
          if i < (j : ℕ) then ψ n (X i ω, X (j : ℕ) ω) else 0) n]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_eq_sum_range
        (fun j => if i < j then ψ n (X i ω, X j ω) else 0) n]
  dsimp only
  simp_rw [hR_eq]
  have h_pair_law : ∀ {i j : ℕ}, i ≠ j →
      Measure.map (fun ω : Ω => (X i ω, X j ω)) μ = ν.prod ν := by
    intro i j hij
    have hind : ProbabilityTheory.IndepFun (X i) (X j) μ := hX_indep.indepFun hij
    have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hX_meas i).aemeasurable (hX_meas j).aemeasurable).mp hind
    rw [show Measure.map (X i) μ = ν from (hX_law i).map_eq,
        show Measure.map (X j) μ = ν from (hX_law j).map_eq] at hmap
    exact hmap
  have h_pair_mem : ∀ (n i j : ℕ), i ≠ j →
      Integrable (fun ω : Ω => ‖ψ n (X i ω, X j ω)‖ ^ 2) μ := by
    intro n i j hij
    let g : ℝ × ℝ → ℝ := fun q => ‖ψ n q‖ ^ 2
    have hg_meas : Measurable g := by
      dsimp [g]
      exact (continuous_norm.pow 2).measurable.comp (hψ_meas n)
    have hf01_meas : Measurable (fun ω : Ω => (X 0 ω, X 1 ω)) := by
      apply Measurable.prod
      · simpa using hX_meas 0
      · simpa using hX_meas 1
    have hmem01_map : Integrable g (Measure.map (fun ω : Ω => (X 0 ω, X 1 ω)) μ) := by
      refine (integrable_map_measure (hg_meas.aestronglyMeasurable)
        (hf01_meas.aemeasurable)).mpr ?_
      simpa [g] using hψ_mem n
    have hmem_prod : Integrable g (ν.prod ν) := by
      have hmap01 := h_pair_law (i := 0) (j := 1) (by norm_num)
      rw [hmap01] at hmem01_map
      exact hmem01_map
    have hfij_meas : Measurable (fun ω : Ω => (X i ω, X j ω)) := by
      apply Measurable.prod
      · simpa using hX_meas i
      · simpa using hX_meas j
    have hmemij_map : Integrable g (Measure.map (fun ω : Ω => (X i ω, X j ω)) μ) := by
      rw [h_pair_law hij]
      exact hmem_prod
    have hmemij_comp : Integrable (fun ω : Ω => g (X i ω, X j ω)) μ :=
      (integrable_map_measure (hg_meas.aestronglyMeasurable)
        (hfij_meas.aemeasurable)).mp hmemij_map
    simpa [g] using hmemij_comp
  have h_term_memlp : ∀ (n i j : ℕ), i ≠ j →
      MemLp (fun ω : Ω => ψ n (X i ω, X j ω)) 2 μ := by
    intro n i j hij
    have hpair_meas : Measurable (fun ω : Ω => (X i ω, X j ω)) := by
      apply Measurable.prod
      · simpa using hX_meas i
      · simpa using hX_meas j
    have hψcomp_meas : Measurable (fun ω : Ω => ψ n (X i ω, X j ω)) :=
      Measurable.comp (hψ_meas n) hpair_meas
    exact (memLp_two_iff_integrable_sq_norm hψcomp_meas.aestronglyMeasurable).mpr
      (h_pair_mem n i j hij)
  have hS_memlp : ∀ n : ℕ, MemLp (fun ω : Ω =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i < j then ψ n (X i ω, X j ω) else
          (0 : EuclideanSpace ℝ (Fin (p + 1)))) 2 μ := by
    intro n
    have hinner : ∀ i ∈ Finset.range n,
        MemLp (fun ω : Ω => ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))) 2 μ := by
      intro i _
      refine memLp_finset_sum (Finset.range n) ?_
      intro j _
      by_cases hij : i < j
      · simpa [hij] using h_term_memlp n i j (Nat.ne_of_lt hij)
      · have hzero : MemLp (fun _ : Ω =>
            (0 : EuclideanSpace ℝ (Fin (p + 1)))) 2 μ := MemLp.zero
        simpa [hij] using hzero
    exact memLp_finset_sum (Finset.range n) hinner
  have h_pair_sq_integral : ∀ (n i j : ℕ), i ≠ j →
      ∫ ω : Ω, ‖ψ n (X i ω, X j ω)‖ ^ 2 ∂μ =
        ∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ := by
    intro n i j hij
    let g : ℝ × ℝ → ℝ := fun q => ‖ψ n q‖ ^ 2
    have hg_meas : Measurable g := by
      dsimp [g]
      exact (continuous_norm.pow 2).measurable.comp (hψ_meas n)
    have hfij_meas : Measurable (fun ω : Ω => (X i ω, X j ω)) := by
      apply Measurable.prod
      · simpa using hX_meas i
      · simpa using hX_meas j
    have hf01_meas : Measurable (fun ω : Ω => (X 0 ω, X 1 ω)) := by
      apply Measurable.prod
      · simpa using hX_meas 0
      · simpa using hX_meas 1
    calc
      ∫ ω : Ω, ‖ψ n (X i ω, X j ω)‖ ^ 2 ∂μ
          = ∫ ω : Ω, g (X i ω, X j ω) ∂μ := rfl
      _ = ∫ q : ℝ × ℝ, g q ∂(Measure.map (fun ω : Ω => (X i ω, X j ω)) μ) :=
            (integral_map hfij_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ q : ℝ × ℝ, g q ∂(ν.prod ν) := by rw [h_pair_law hij]
      _ = ∫ q : ℝ × ℝ, g q ∂(Measure.map (fun ω : Ω => (X 0 ω, X 1 ω)) μ) := by
            rw [h_pair_law (i := 0) (j := 1) (by norm_num)]
      _ = ∫ ω : Ω, g (X 0 ω, X 1 ω) ∂μ :=
            integral_map hf01_meas.aemeasurable hg_meas.aestronglyMeasurable
      _ = ∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ := rfl
  constructor
  · intro n
    have hscaled : MemLp (fun ω : Ω =>
        ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))) 2 μ :=
      MemLp.const_smul (hS_memlp n) ((n : ℝ)⁻¹)
    exact (memLp_two_iff_integrable_sq_norm hscaled.aestronglyMeasurable).mp hscaled
  ·
    have h_inner_term_int : ∀ (n i j k l : ℕ),
        Integrable (fun ω : Ω =>
          inner ℝ
            (if i < j then ψ n (X i ω, X j ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1))))
            (if k < l then ψ n (X k ω, X l ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1))))) μ := by
      intro n i j k l
      by_cases hij : i < j
      · by_cases hkl : k < l
        · by_cases hpair : (i, j) = (k, l)
          · have hi : i = k := congrArg Prod.fst hpair
            have hj : j = l := congrArg Prod.snd hpair
            subst hi
            subst hj
            simpa [hij, real_inner_self_eq_norm_sq] using
              (h_pair_mem n i j (Nat.ne_of_lt hij))
          · have hres := u_statistic_pair_cross_integral_zero_308699db
              (μ := μ) (ν := ν) (X := X) (p := p)
              (ψ n) hX_meas hX_indep hX_law (hψ_meas n) (hψ_mem n)
              (fun z => (hψ_marg n 0 z).2)
              (fun y => (hψ_marg n y 0).1)
              i j k l hij hkl hpair
            simpa [hij, hkl] using hres.1
        · have hzero : (fun ω : Ω =>
              inner ℝ
                (if i < j then ψ n (X i ω, X j ω) else
                  (0 : EuclideanSpace ℝ (Fin (p + 1))))
                (if k < l then ψ n (X k ω, X l ω) else
                  (0 : EuclideanSpace ℝ (Fin (p + 1))))) = fun _ => (0 : ℝ) := by
            funext ω
            simp [hij, hkl]
          rw [hzero]
          exact integrable_zero Ω ℝ μ
      · have hzero : (fun ω : Ω =>
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))) = fun _ => (0 : ℝ) := by
          funext ω
          simp [hij]
        rw [hzero]
        exact integrable_zero Ω ℝ μ
    have h_inner_term_value : ∀ (n i j k l : ℕ),
        (∫ ω : Ω,
          inner ℝ
            (if i < j then ψ n (X i ω, X j ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1))))
            (if k < l then ψ n (X k ω, X l ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) =
          if (i, j) = (k, l) ∧ i < j then
            (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0 := by
      intro n i j k l
      by_cases hij : i < j
      · by_cases hkl : k < l
        · by_cases hpair : (i, j) = (k, l)
          · have hi : i = k := congrArg Prod.fst hpair
            have hj : j = l := congrArg Prod.snd hpair
            subst hi
            subst hj
            rw [if_pos ⟨rfl, hij⟩]
            simp only [hij, if_true]
            rw [show (fun ω : Ω => inner ℝ
                (ψ n (X i ω, X j ω)) (ψ n (X i ω, X j ω))) =
                (fun ω : Ω => ‖ψ n (X i ω, X j ω)‖ ^ 2) by
              funext ω
              exact real_inner_self_eq_norm_sq _]
            exact h_pair_sq_integral n i j (Nat.ne_of_lt hij)
          · have hres := u_statistic_pair_cross_integral_zero_308699db
              (μ := μ) (ν := ν) (X := X) (p := p)
              (ψ n) hX_meas hX_indep hX_law (hψ_meas n) (hψ_mem n)
              (fun z => (hψ_marg n 0 z).2)
              (fun y => (hψ_marg n y 0).1)
              i j k l hij hkl hpair
            rw [if_neg (by simp [hpair])]
            simpa [hij, hkl] using hres.2
        · have hzero : (fun ω : Ω =>
              inner ℝ
                (if i < j then ψ n (X i ω, X j ω) else
                  (0 : EuclideanSpace ℝ (Fin (p + 1))))
                (if k < l then ψ n (X k ω, X l ω) else
                  (0 : EuclideanSpace ℝ (Fin (p + 1))))) = fun _ => (0 : ℝ) := by
            funext ω
            simp [hij, hkl]
          have hcond : ¬ ((i, j) = (k, l) ∧ i < j) := by
            rintro ⟨hpair, _⟩
            have hkl' : k < l := by
              have hi : i = k := congrArg Prod.fst hpair
              have hj : j = l := congrArg Prod.snd hpair
              omega
            exact hkl hkl'
          rw [hzero, integral_zero, if_neg hcond]
      · have hzero : (fun ω : Ω =>
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))) = fun _ => (0 : ℝ) := by
          funext ω
          simp [hij]
        have hcond : ¬ ((i, j) = (k, l) ∧ i < j) := by
          simp [hij]
        rw [hzero, integral_zero, if_neg hcond]
    have hS_sq_integral : ∀ n : ℕ,
        (∫ ω : Ω, ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0 := by
      intro n
      let I := Finset.range n
      have hpoint : ∀ ω : Ω,
          ‖∑ i ∈ I, ∑ j ∈ I,
            (if i < j then ψ n (X i ω, X j ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1))))‖ ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
        intro ω
        rw [← real_inner_self_eq_norm_sq]
        simp_rw [sum_inner, inner_sum]
      have hstep1 :
          (∫ ω : Ω, ‖∑ i ∈ I, ∑ j ∈ I,
            (if i < j then ψ n (X i ω, X j ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1))))‖ ^ 2 ∂μ) =
          ∫ ω : Ω, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ := by
        congr 1
        funext ω
        exact hpoint ω
      have houter_int : ∀ i ∈ I,
          Integrable (fun ω : Ω => ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))) μ := by
        intro i _
        refine integrable_finset_sum I ?_
        intro j _
        refine integrable_finset_sum I ?_
        intro k _
        refine integrable_finset_sum I ?_
        intro l _
        exact h_inner_term_int n i j k l
      have hstep2 :
          (∫ ω : Ω, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) =
          ∑ i ∈ I, (∫ ω : Ω, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) :=
        integral_finset_sum I houter_int
      have hstep3 :
          (∑ i ∈ I, (∫ ω : Ω, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) =
          ∑ i ∈ I, ∑ j ∈ I, (∫ ω : Ω, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        refine integral_finset_sum I ?_
        intro j _
        refine integrable_finset_sum I ?_
        intro k _
        refine integrable_finset_sum I ?_
        intro l _
        exact h_inner_term_int n i j k l
      have hstep4 :
          (∑ i ∈ I, ∑ j ∈ I, (∫ ω : Ω, ∑ k ∈ I, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) =
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (∫ ω : Ω, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        refine integral_finset_sum I ?_
        intro k _
        refine integrable_finset_sum I ?_
        intro l _
        exact h_inner_term_int n i j k l
      have hstep5 :
          (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (∫ ω : Ω, ∑ l ∈ I,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) =
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, (∫ ω : Ω,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        exact integral_finset_sum I (fun l _ => h_inner_term_int n i j k l)
      have hstep6 :
          (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, (∫ ω : Ω,
            inner ℝ
              (if i < j then ψ n (X i ω, X j ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1))))
              (if k < l then ψ n (X k ω, X l ω) else
                (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) =
          ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            (if (i, j) = (k, l) ∧ i < j then
              (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        exact h_inner_term_value n i j k l
      have hcollapse :
          (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
            (if (i, j) = (k, l) ∧ i < j then
              (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0)) =
          ∑ i ∈ I, ∑ j ∈ I,
            if i < j then (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i < j
        · rw [if_pos hij]
          have hsumji :
              (∑ k ∈ I, ∑ l ∈ I,
                if (i, j) = (k, l) ∧ i < j then
                  (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0) =
              (∑ k ∈ I, ∑ l ∈ I,
                if (i, j) = (k, l) then
                  (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro l _
            simp [hij]
          rw [hsumji]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj
              have hne : (i, j) ≠ (i, l) := by
                intro h
                exact hlj (congrArg Prod.snd h).symm
              simp [hne]
            · intro hjn
              exact False.elim (hjn hj)
          · intro k _ hki
            apply Finset.sum_eq_zero
            intro l _
            have hne : (i, j) ≠ (k, l) := by
              intro h
              exact hki (congrArg Prod.fst h).symm
            simp [hne]
          · intro hin
            exact False.elim (hin hi)
        · rw [if_neg hij]
          apply Finset.sum_eq_zero
          intro k _
          apply Finset.sum_eq_zero
          intro l _
          simp [hij]
      calc
        (∫ ω : Ω, ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ)
            = (∫ ω : Ω, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
                inner ℝ
                  (if i < j then ψ n (X i ω, X j ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1))))
                  (if k < l then ψ n (X k ω, X l ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ) := hstep1
        _ = (∑ i ∈ I, (∫ ω : Ω, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
                inner ℝ
                  (if i < j then ψ n (X i ω, X j ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1))))
                  (if k < l then ψ n (X k ω, X l ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) := hstep2
        _ = (∑ i ∈ I, ∑ j ∈ I, (∫ ω : Ω, ∑ k ∈ I, ∑ l ∈ I,
                inner ℝ
                  (if i < j then ψ n (X i ω, X j ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1))))
                  (if k < l then ψ n (X k ω, X l ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) := hstep3
        _ = (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (∫ ω : Ω, ∑ l ∈ I,
                inner ℝ
                  (if i < j then ψ n (X i ω, X j ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1))))
                  (if k < l then ψ n (X k ω, X l ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) := hstep4
        _ = (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, (∫ ω : Ω,
                inner ℝ
                  (if i < j then ψ n (X i ω, X j ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1))))
                  (if k < l then ψ n (X k ω, X l ω) else
                    (0 : EuclideanSpace ℝ (Fin (p + 1)))) ∂μ)) := hstep5
        _ = (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I,
                (if (i, j) = (k, l) ∧ i < j then
                  (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0)) := hstep6
        _ = (∑ i ∈ I, ∑ j ∈ I,
                if i < j then (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) else 0) :=
                  hcollapse
    have hT_nonneg : ∀ n : ℕ,
        0 ≤ ∫ ω : Ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ := by
      intro n
      exact integral_nonneg (fun ω => sq_nonneg _)
    have hT_le_M : ∀ n : ℕ,
        (∫ ω : Ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ) ≤
        (∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) := by
      intro n
      let c : ℝ := (n : ℝ)⁻¹
      let S : Ω → EuclideanSpace ℝ (Fin (p + 1)) := fun ω =>
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))
      let M : ℝ := ∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ
      have hM_nonneg : 0 ≤ M :=
        integral_nonneg (fun ω => sq_nonneg _)
      have hscaled : (∫ ω : Ω, ‖c • S ω‖ ^ 2 ∂μ) =
          c ^ 2 * (∫ ω : Ω, ‖S ω‖ ^ 2 ∂μ) := by
        have hnorm_eq : (fun ω : Ω => ‖c • S ω‖ ^ 2) =
            fun ω : Ω => c ^ 2 * ‖S ω‖ ^ 2 := by
          funext ω
          rw [norm_smul, mul_pow]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm_eq, integral_const_mul]
      have hsum_le :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            if i < j then M else 0) ≤ (n : ℝ) ^ 2 * M := by
        have hinner_le : ∀ i ∈ Finset.range n,
            (∑ j ∈ Finset.range n, if i < j then M else 0) ≤ (n : ℝ) * M := by
          intro i _
          calc
            (∑ j ∈ Finset.range n, if i < j then M else 0) ≤
                ∑ j ∈ Finset.range n, M := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hij : i < j
              · simp [hij]
              · simp [hij, hM_nonneg]
            _ = (n : ℝ) * M := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              if i < j then M else 0) ≤
            ∑ i ∈ Finset.range n, (n : ℝ) * M :=
              Finset.sum_le_sum hinner_le
          _ = (n : ℝ) * ((n : ℝ) * M) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (n : ℝ) ^ 2 * M := by ring
      have hcn_le : c ^ 2 * (n : ℝ) ^ 2 ≤ 1 := by
        by_cases hn : n = 0
        · subst n
          simp [c]
        · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          have hc_mul : c * (n : ℝ) = 1 := by
            dsimp [c]
            field_simp [hn']
          have hsquare : c ^ 2 * (n : ℝ) ^ 2 = 1 := by
            calc
              c ^ 2 * (n : ℝ) ^ 2 = (c * (n : ℝ)) ^ 2 := by ring
              _ = 1 := by rw [hc_mul]; norm_num
          rw [hsquare]
      calc
        (∫ ω : Ω, ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ψ n (X i ω, X j ω) else
            (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ)
            = c ^ 2 * (∫ ω : Ω, ‖S ω‖ ^ 2 ∂μ) := hscaled
        _ = c ^ 2 * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              if i < j then M else 0) := by
              rw [show (∫ ω : Ω, ‖S ω‖ ^ 2 ∂μ) =
                ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
                  if i < j then M else 0 from hS_sq_integral n]
        _ ≤ c ^ 2 * ((n : ℝ) ^ 2 * M) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg c)
        _ = (c ^ 2 * (n : ℝ) ^ 2) * M := by ring
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hcn_le hM_nonneg
        _ = M := by ring
    have hTM :
        (fun n : ℕ => ∫ ω : Ω,
          ‖((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            if i < j then ψ n (X i ω, X j ω) else
              (0 : EuclideanSpace ℝ (Fin (p + 1)))‖ ^ 2 ∂μ) =O[Filter.atTop]
        (fun n : ℕ => ∫ ω : Ω, ‖ψ n (X 0 ω, X 1 ω)‖ ^ 2 ∂μ) := by
      refine Asymptotics.IsBigO.of_norm_le ?_
      intro n
      rw [Real.norm_eq_abs, abs_of_nonneg (hT_nonneg n)]
      exact hT_le_M n
    exact hTM.trans hψ_bigO
  /- @proof-region region.target-node.session.2caff457b9b84469 end -/

end Statlib.Imported

