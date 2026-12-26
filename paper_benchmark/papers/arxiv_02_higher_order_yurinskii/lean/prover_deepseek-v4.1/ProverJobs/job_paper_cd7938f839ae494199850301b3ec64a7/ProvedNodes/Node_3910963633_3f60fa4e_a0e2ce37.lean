import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hermite_smoothed_combination_bound_3f60fa4e : ∀ (d : ℕ) (hd : 1 ≤ d)
    (σ : ℝ) (hσ : 0 < σ)
    (x : Fin d → ℝ)
    (k : ℕ)
    (c : (Fin d → ℕ) → ℝ)
    (g : (Fin d → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg_bounds : ∀ y : Fin d → ℝ, 0 ≤ g y ∧ g y ≤ 1)
    (a : (Fin d → ℕ) → ℝ)
    (ha : ∀ α : Fin d → ℕ,
      a α = (σ ^ (∑ j : Fin d, α j))⁻¹ *
        ∫ z : Fin d → ℝ,
          g (x + σ • z) *
            (∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j))
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)),
    |∑ ell ∈ Finset.Icc (1 : ℕ) k,
        multiSum ell (fun α => (c α / multiFact α) * a α)|
      ≤ (1 / 2) * Real.sqrt
        (∑ ell ∈ Finset.Icc (1 : ℕ) k,
          multiSum ell (fun α =>
            (c α) ^ 2 / (multiFact α * σ ^ (2 * (∑ j : Fin d, α j))))) := by
  /- @proof-region region.target-node.session.d57a394359a21f49 begin -/
  intro d hd σ hσ x k c g hg_meas hg_bounds a ha
  let μ : Measure (Fin d → ℝ) := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
  haveI hμ_prob : IsProbabilityMeasure μ :=
    Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_integralIneq d
  let H : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun γ z =>
    ∏ j : Fin d, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (z j)
  let ψ : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun γ z =>
    H γ z / Real.sqrt (multiFact γ)
  let gshift : (Fin d → ℝ) → ℝ := fun z => g (x + σ • z)
  let A : (ell : ℕ) → (Fin d → Fin (ell + 1)) → ℝ := fun ell α =>
    if (∑ j : Fin d, (α j : ℕ)) = ell then
      c (fun j : Fin d => (α j : ℕ)) /
        (Real.sqrt (multiFact (fun j : Fin d => (α j : ℕ))) * σ ^ ell)
    else 0
  let R : ℕ → (Fin d → ℝ) → ℝ := fun ell z =>
    ∑ α : Fin d → Fin (ell + 1), A ell α * ψ (fun j : Fin d => (α j : ℕ)) z
  let Q : (Fin d → ℝ) → ℝ := fun z =>
    ∑ ell ∈ Finset.Icc (1 : ℕ) k, R ell z
  have hmf_pos : ∀ γ : Fin d → ℕ, 0 < multiFact γ := by
    intro γ
    unfold multiFact
    exact Finset.prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos (γ j))
  have hψ_mem : ∀ γ : Fin d → ℕ, MemLp (ψ γ) 2 μ := by
    intro γ
    exact (statopia_math_node_3390535027_2e30a56a d hd γ γ).2.1 γ
  have hψ_orth : ∀ γ δ : Fin d → ℕ,
      (∫ z : Fin d → ℝ, ψ γ z * ψ δ z ∂μ) = if γ = δ then 1 else 0 := by
    intro γ δ
    exact (statopia_math_node_3390535027_2e30a56a d hd γ δ).2.2.1 γ δ
  have hH_mean : ∀ γ : Fin d → ℕ, 0 < (∑ j : Fin d, γ j) →
      (∫ z : Fin d → ℝ, H γ z ∂μ) = 0 := by
    intro γ hγ
    exact (statopia_math_node_3390535027_2e30a56a d hd γ γ).2.2.2.1 γ hγ
  have hψ_mean : ∀ γ : Fin d → ℕ, 0 < (∑ j : Fin d, γ j) →
      (∫ z : Fin d → ℝ, ψ γ z ∂μ) = 0 := by
    intro γ hγ
    simp_rw [ψ, div_eq_mul_inv]
    rw [MeasureTheory.integral_mul_const, hH_mean γ hγ, zero_mul]
  have hψ_integrable : ∀ γ : Fin d → ℕ, Integrable (ψ γ) μ := by
    intro γ
    exact (hψ_mem γ).integrable (by norm_num)
  have hψ_mul_mem : ∀ γ δ : Fin d → ℕ,
      MemLp (fun z : Fin d → ℝ => ψ γ z * ψ δ z) 1 μ := by
    intro γ δ
    simpa [mul_comm] using (hψ_mem γ).mul (hψ_mem δ)
  have hψ_mul_integrable : ∀ γ δ : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ => ψ γ z * ψ δ z) μ := by
    intro γ δ
    exact (hψ_mul_mem γ δ).integrable (by norm_num)
  have hgshift_meas : Measurable gshift := by
    dsimp [gshift]
    exact hg_meas.comp (measurable_const.add (measurable_const.smul measurable_id))
  have hgshift_norm_le : ∀ z : Fin d → ℝ, ‖gshift z‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_bounds (x + σ • z)).1]
    exact (hg_bounds (x + σ • z)).2
  have hgshift_mul_ψ_integrable : ∀ γ : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ => gshift z * ψ γ z) μ := by
    intro γ
    exact (hψ_integrable γ).bdd_mul hgshift_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hgshift_norm_le)
  have hAψ_mem : ∀ (ell : ℕ) (α : Fin d → Fin (ell + 1)),
      MemLp (fun z : Fin d → ℝ =>
        A ell α * ψ (fun j : Fin d => (α j : ℕ)) z) 2 μ := by
    intro ell α
    exact (hψ_mem (fun j : Fin d => (α j : ℕ))).const_mul (A ell α)
  have hR_mem : ∀ ell : ℕ, MemLp (R ell) 2 μ := by
    intro ell
    have h := memLp_finset_sum
      (Finset.univ : Finset (Fin d → Fin (ell + 1)))
      (f := fun α z => A ell α * ψ (fun j : Fin d => (α j : ℕ)) z)
      (fun α _ => hAψ_mem ell α)
    simpa [R] using h
  have hR_integrable : ∀ ell : ℕ, Integrable (R ell) μ := by
    intro ell
    exact (hR_mem ell).integrable (by norm_num)
  have hQ_mem : MemLp Q 2 μ := by
    have h := memLp_finset_sum (Finset.Icc (1 : ℕ) k)
      (f := fun ell z => R ell z) (fun ell _ => hR_mem ell)
    simpa [Q] using h
  have hQ_integrable : Integrable Q μ := hQ_mem.integrable (by norm_num)
  have hR_zero : ∀ ell ∈ Finset.Icc (1 : ℕ) k,
      (∫ z : Fin d → ℝ, R ell z ∂μ) = 0 := by
    intro ell hell
    have hell_pos : 0 < ell := by
      have := (Finset.mem_Icc.mp hell).1
      omega
    simp_rw [R]
    rw [MeasureTheory.integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro α _
      by_cases hsum : (∑ j : Fin d, (α j : ℕ)) = ell
      · have hpos : 0 < (∑ j : Fin d, (fun j : Fin d => (α j : ℕ)) j) := by
          simpa [hsum] using hell_pos
        rw [MeasureTheory.integral_const_mul,
          hψ_mean (fun j : Fin d => (α j : ℕ)) hpos, mul_zero]
      · have hA0 : A ell α = 0 := by simp [A, hsum]
        simp [hA0]
    · intro α _
      exact (hψ_integrable (fun j : Fin d => (α j : ℕ))).const_mul (A ell α)
  have hQ_zero : (∫ z : Fin d → ℝ, Q z ∂μ) = 0 := by
    simp_rw [Q]
    rw [MeasureTheory.integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro ell hell
      exact hR_zero ell hell
    · intro ell _
      exact hR_integrable ell
  have hR_g_integral : ∀ ell : ℕ,
      (∫ z : Fin d → ℝ, gshift z * R ell z ∂μ)
        = ∑ α : Fin d → Fin (ell + 1),
            A ell α * ∫ z : Fin d → ℝ,
              gshift z * ψ (fun j : Fin d => (α j : ℕ)) z ∂μ := by
    intro ell
    have hpoint : (fun z : Fin d → ℝ => gshift z * R ell z)
        = fun z => ∑ α : Fin d → Fin (ell + 1),
            A ell α * (gshift z * ψ (fun j : Fin d => (α j : ℕ)) z) := by
      funext z
      simp only [R, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      ring
    rw [hpoint, MeasureTheory.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro α _
      rw [MeasureTheory.integral_const_mul]
    · intro α _
      exact (hgshift_mul_ψ_integrable (fun j : Fin d => (α j : ℕ))).const_mul (A ell α)
  have hQ_g_integral :
      (∫ z : Fin d → ℝ, gshift z * Q z ∂μ)
        = ∑ ell ∈ Finset.Icc (1 : ℕ) k,
            ∫ z : Fin d → ℝ, gshift z * R ell z ∂μ := by
    have hpoint : (fun z : Fin d → ℝ => gshift z * Q z)
        = fun z => ∑ ell ∈ Finset.Icc (1 : ℕ) k, gshift z * R ell z := by
      funext z
      simp only [Q, Finset.mul_sum]
    rw [hpoint, MeasureTheory.integral_finset_sum]
    intro ell _
    exact (hR_integrable ell).bdd_mul hgshift_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hgshift_norm_le)
  have hmulti_eq_ell : ∀ ell : ℕ,
      multiSum ell (fun γ => (c γ / multiFact γ) * a γ)
        = ∑ α : Fin d → Fin (ell + 1),
            A ell α * ∫ z : Fin d → ℝ,
              gshift z * ψ (fun j : Fin d => (α j : ℕ)) z ∂μ := by
    intro ell
    rw [multiSum]
    apply Finset.sum_congr rfl
    intro α _
    let γ : Fin d → ℕ := fun j : Fin d => (α j : ℕ)
    change (if (∑ j : Fin d, γ j) = ell then (c γ / multiFact γ) * a γ else 0)
      = A ell α * ∫ z : Fin d → ℝ, gshift z * ψ γ z ∂μ
    by_cases hsum : (∑ j : Fin d, γ j) = ell
    · have hIntψ : (∫ z : Fin d → ℝ, gshift z * ψ γ z ∂μ)
          = (∫ z : Fin d → ℝ, gshift z * H γ z ∂μ) / Real.sqrt (multiFact γ) := by
        calc
          (∫ z, gshift z * ψ γ z ∂μ)
              = ∫ z, (gshift z * H γ z) / Real.sqrt (multiFact γ) ∂μ := by
                  congr 1
                  funext z
                  simp only [ψ, div_eq_mul_inv]
                  ring
          _ = (∫ z, gshift z * H γ z ∂μ) / Real.sqrt (multiFact γ) := by
                  simp_rw [div_eq_mul_inv]
                  rw [MeasureTheory.integral_mul_const]
      have ha' : a γ = (σ ^ ell)⁻¹ * (∫ z : Fin d → ℝ, gshift z * H γ z ∂μ) := by
        simpa [μ, gshift, H, hsum] using ha γ
      have hmf_ne : multiFact γ ≠ 0 := ne_of_gt (hmf_pos γ)
      have hsqrt_ne : Real.sqrt (multiFact γ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hmf_pos γ))
      have hsigma_ne : σ ^ ell ≠ 0 := pow_ne_zero ell hσ.ne'
      have hsq : (Real.sqrt (multiFact γ)) ^ 2 = multiFact γ :=
        Real.sq_sqrt (hmf_pos γ).le
      have hAval : A ell α = c γ / (Real.sqrt (multiFact γ) * σ ^ ell) := by
        dsimp [A]
        rw [if_pos hsum]
      rw [if_pos hsum, hIntψ, ha', hAval]
      field_simp [hmf_ne, hsqrt_ne, hsigma_ne, hsq]
      rw [hsq]
      ring
    · have hA0 : A ell α = 0 := by
        dsimp [A]
        rw [if_neg hsum]
      simp [hsum, hA0]
  have hLHS_integral :
      ∑ ell ∈ Finset.Icc (1 : ℕ) k,
          multiSum ell (fun γ => (c γ / multiFact γ) * a γ)
        = ∫ z : Fin d → ℝ, gshift z * Q z ∂μ := by
    rw [hQ_g_integral]
    apply Finset.sum_congr rfl
    intro ell _
    rw [hmulti_eq_ell ell, hR_g_integral ell]
  have hR_mul_mem : ∀ ell ell' : ℕ,
      MemLp (fun z : Fin d → ℝ => R ell z * R ell' z) 1 μ := by
    intro ell ell'
    simpa [mul_comm] using (hR_mem ell).mul (hR_mem ell')
  have hR_mul_formula : ∀ ell ell' : ℕ,
      (∫ z : Fin d → ℝ, R ell z * R ell' z ∂μ)
        = ∑ α : Fin d → Fin (ell + 1),
            ∑ β : Fin d → Fin (ell' + 1),
              (A ell α * A ell' β) *
                (if (fun j : Fin d => (α j : ℕ)) =
                     (fun j : Fin d => (β j : ℕ)) then 1 else 0) := by
    intro ell ell'
    have hpoint : (fun z : Fin d → ℝ => R ell z * R ell' z)
        = fun z => ∑ α : Fin d → Fin (ell + 1),
            ∑ β : Fin d → Fin (ell' + 1),
              (A ell α * A ell' β) *
                (ψ (fun j : Fin d => (α j : ℕ)) z *
                  ψ (fun j : Fin d => (β j : ℕ)) z) := by
      funext z
      simp only [R]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    rw [hpoint, MeasureTheory.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro α _
      rw [MeasureTheory.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro β _
        rw [MeasureTheory.integral_const_mul,
          hψ_orth (fun j : Fin d => (α j : ℕ)) (fun j : Fin d => (β j : ℕ))]
      · intro β _
        exact (hψ_mul_integrable (fun j : Fin d => (α j : ℕ))
          (fun j : Fin d => (β j : ℕ))).const_mul (A ell α * A ell' β)
    · intro α _
      have hm : MemLp (fun z : Fin d → ℝ =>
          ∑ β : Fin d → Fin (ell' + 1),
            (A ell α * A ell' β) *
              (ψ (fun j : Fin d => (α j : ℕ)) z *
                ψ (fun j : Fin d => (β j : ℕ)) z)) 1 μ :=
        memLp_finset_sum (Finset.univ : Finset (Fin d → Fin (ell' + 1)))
          (f := fun β z => (A ell α * A ell' β) *
            (ψ (fun j : Fin d => (α j : ℕ)) z *
              ψ (fun j : Fin d => (β j : ℕ)) z))
          (fun β _ => (hψ_mul_mem (fun j : Fin d => (α j : ℕ))
            (fun j : Fin d => (β j : ℕ))).const_mul (A ell α * A ell' β))
      exact hm.integrable (by norm_num)
  have hR_mul_integral : ∀ ell ell' : ℕ,
      (∫ z : Fin d → ℝ, R ell z * R ell' z ∂μ)
        = if ell = ell' then
            ∑ α : Fin d → Fin (ell + 1), (A ell α) ^ 2
          else 0 := by
    intro ell ell'
    by_cases hell : ell = ell'
    · subst ell'
      rw [if_pos rfl, hR_mul_formula]
      apply Finset.sum_congr rfl
      intro α _
      have hgamma_inj : ∀ β : Fin d → Fin (ell + 1),
          ((fun j : Fin d => (α j : ℕ)) = (fun j : Fin d => (β j : ℕ))) ↔ α = β := by
        intro β
        constructor
        · intro h
          funext j
          exact Fin.ext (congrFun h j)
        · intro h
          subst h
          rfl
      rw [Finset.sum_eq_single α]
      · simp [pow_two]
      · intro β _ hβ
        have hneq : (fun j : Fin d => (α j : ℕ)) ≠
            (fun j : Fin d => (β j : ℕ)) := by
          intro h
          exact hβ ((hgamma_inj β).mp h).symm
        rw [if_neg hneq, mul_zero]
      · intro h
        exact (h (Finset.mem_univ α)).elim
    · rw [if_neg hell, hR_mul_formula]
      apply Finset.sum_eq_zero
      intro α _
      apply Finset.sum_eq_zero
      intro β _
      by_cases hEq :
          (fun j : Fin d => (α j : ℕ)) = (fun j : Fin d => (β j : ℕ))
      · have hAprod0 : A ell α * A ell' β = 0 := by
          by_cases hα : (∑ j : Fin d, (α j : ℕ)) = ell
          · by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ell'
            · have hsumEq :
                  (∑ j : Fin d, (fun j : Fin d => (α j : ℕ)) j) =
                    (∑ j : Fin d, (fun j : Fin d => (β j : ℕ)) j) := by
                rw [hEq]
              have hcontra : ell = ell' := hα.symm.trans (hsumEq.trans hβ)
              exact absurd hcontra hell
            · have hb0 : A ell' β = 0 := by
                dsimp [A]
                rw [if_neg hβ]
              simp [hb0]
          · have ha0 : A ell α = 0 := by
              dsimp [A]
              rw [if_neg hα]
            simp [ha0]
        simp [hEq, hAprod0]
      · simp [hEq]
  have hQ_sq_integral : (∫ z : Fin d → ℝ, Q z ^ 2 ∂μ)
      = ∑ ell ∈ Finset.Icc (1 : ℕ) k,
          ∑ α : Fin d → Fin (ell + 1), (A ell α) ^ 2 := by
    have hpoint : (fun z : Fin d → ℝ => Q z ^ 2)
        = fun z => ∑ ell ∈ Finset.Icc (1 : ℕ) k,
            ∑ ell' ∈ Finset.Icc (1 : ℕ) k, R ell z * R ell' z := by
      funext z
      simp only [Q, pow_two]
      rw [Finset.sum_mul_sum]
    rw [hpoint, MeasureTheory.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro ell hell
      rw [MeasureTheory.integral_finset_sum]
      · calc
          ∑ ell' ∈ Finset.Icc (1 : ℕ) k,
              (∫ z : Fin d → ℝ, R ell z * R ell' z ∂μ)
              = ∑ ell' ∈ Finset.Icc (1 : ℕ) k,
                  (if ell = ell' then
                    ∑ α : Fin d → Fin (ell + 1), (A ell α) ^ 2 else 0) := by
                    apply Finset.sum_congr rfl
                    intro ell' _
                    rw [hR_mul_integral ell ell']
          _ = ∑ α : Fin d → Fin (ell + 1), (A ell α) ^ 2 := by
                    rw [Finset.sum_eq_single ell]
                    · simp
                    · intro ell' _ hne
                      rw [if_neg]
                      exact Ne.symm hne
                    · intro h
                      exact (h hell).elim
      · intro ell' _
        exact (hR_mul_mem ell ell').integrable (by norm_num)
    · intro ell _
      have hm : MemLp (fun z : Fin d → ℝ =>
          ∑ ell' ∈ Finset.Icc (1 : ℕ) k, R ell z * R ell' z) 1 μ :=
        memLp_finset_sum (Finset.Icc (1 : ℕ) k)
          (f := fun ell' z => R ell z * R ell' z)
          (fun ell' _ => hR_mul_mem ell ell')
      exact hm.integrable (by norm_num)
  have hRHS_eq :
      ∑ ell ∈ Finset.Icc (1 : ℕ) k,
          multiSum ell (fun γ =>
            (c γ) ^ 2 / (multiFact γ * σ ^ (2 * (∑ j : Fin d, γ j))))
        = ∑ ell ∈ Finset.Icc (1 : ℕ) k,
            ∑ α : Fin d → Fin (ell + 1), (A ell α) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ell _
    rw [multiSum]
    apply Finset.sum_congr rfl
    intro α _
    let γ : Fin d → ℕ := fun j : Fin d => (α j : ℕ)
    change (if (∑ j : Fin d, γ j) = ell then
        (c γ) ^ 2 / (multiFact γ * σ ^ (2 * (∑ j : Fin d, γ j))) else 0)
      = (A ell α) ^ 2
    by_cases hsum : (∑ j : Fin d, γ j) = ell
    · have hAval : A ell α = c γ / (Real.sqrt (multiFact γ) * σ ^ ell) := by
        dsimp [A]
        rw [if_pos hsum]
      rw [if_pos hsum, hAval, hsum]
      rw [div_pow, mul_pow, Real.sq_sqrt (hmf_pos γ).le]
      rw [← pow_mul, mul_comm ell 2]
    · have hA0 : A ell α = 0 := by
        dsimp [A]
        rw [if_neg hsum]
      simp [hsum, hA0]
  have hshiftQ_integrable : Integrable (fun z : Fin d → ℝ => gshift z * Q z) μ :=
    hQ_integrable.bdd_mul hgshift_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hgshift_norm_le)
  have hhalfQ_integrable : Integrable (fun z : Fin d → ℝ => (1 / 2 : ℝ) * Q z) μ :=
    hQ_integrable.const_mul (1 / 2 : ℝ)
  have hhalfQ_integral : (∫ z : Fin d → ℝ, (1 / 2 : ℝ) * Q z ∂μ) = 0 := by
    rw [MeasureTheory.integral_const_mul, hQ_zero, mul_zero]
  have hsubtract :
      (∫ z : Fin d → ℝ, (gshift z - (1 / 2 : ℝ)) * Q z ∂μ)
        = ∫ z : Fin d → ℝ, gshift z * Q z ∂μ := by
    have hpoint : (fun z : Fin d → ℝ => (gshift z - (1 / 2 : ℝ)) * Q z)
        = fun z => gshift z * Q z - (1 / 2 : ℝ) * Q z := by
      funext z
      ring
    rw [hpoint, MeasureTheory.integral_sub hshiftQ_integrable hhalfQ_integrable,
      hhalfQ_integral, sub_zero]
  have hf_meas : Measurable (fun z : Fin d → ℝ => gshift z - (1 / 2 : ℝ)) :=
    hgshift_meas.sub measurable_const
  have hf_norm_le : ∀ z : Fin d → ℝ,
      ‖gshift z - (1 / 2 : ℝ)‖ ≤ (1 / 2 : ℝ) := by
    intro z
    rw [Real.norm_eq_abs]
    have hb := hg_bounds (x + σ • z)
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hfQ_integrable :
      Integrable (fun z : Fin d → ℝ => (gshift z - (1 / 2 : ℝ)) * Q z) μ :=
    hQ_integrable.bdd_mul hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hf_norm_le)
  have hpoint_abs_le : ∀ z : Fin d → ℝ,
      |(gshift z - (1 / 2 : ℝ)) * Q z| ≤ (1 / 2 : ℝ) * |Q z| := by
    intro z
    rw [abs_mul]
    have h := hf_norm_le z
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right h (abs_nonneg (Q z))
  have hmono :
      (∫ z : Fin d → ℝ, |(gshift z - (1 / 2 : ℝ)) * Q z| ∂μ)
        ≤ ∫ z : Fin d → ℝ, (1 / 2 : ℝ) * |Q z| ∂μ :=
    MeasureTheory.integral_mono_ae hfQ_integrable.abs
      (hQ_integrable.abs.const_mul (1 / 2 : ℝ))
      (Filter.Eventually.of_forall hpoint_abs_le)
  have hQ_mem_real : MemLp Q (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hQ_mem
  have hconst_mem_real :
      MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
    have hconst : MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) 2 μ :=
      MemLp.of_bound
        (measurable_const : Measurable fun _ : Fin d → ℝ => (1 : ℝ)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall (fun z => by simp))
    simpa using hconst
  have hHolder_raw := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (f := Q) (g := fun _ : Fin d → ℝ => (1 : ℝ))
    (p := 2) (q := 2) Real.HolderConjugate.two_two hQ_mem_real hconst_mem_real
  have hHolderQ :
      (∫ z : Fin d → ℝ, |Q z| ∂μ)
        ≤ Real.sqrt (∫ z : Fin d → ℝ, Q z ^ 2 ∂μ) := by
    simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow] using hHolder_raw
  have hsq_int_eq_rhs :
      (∫ z : Fin d → ℝ, Q z ^ 2 ∂μ)
        = ∑ ell ∈ Finset.Icc (1 : ℕ) k,
            multiSum ell (fun γ =>
              (c γ) ^ 2 / (multiFact γ * σ ^ (2 * (∑ j : Fin d, γ j)))) := by
    rw [hQ_sq_integral, ← hRHS_eq]
  calc
    |∑ ell ∈ Finset.Icc (1 : ℕ) k,
        multiSum ell (fun α => (c α / multiFact α) * a α)|
        = |∫ z : Fin d → ℝ, (gshift z - (1 / 2 : ℝ)) * Q z ∂μ| := by
            rw [hLHS_integral, ← hsubtract]
    _ ≤ ∫ z : Fin d → ℝ, |(gshift z - (1 / 2 : ℝ)) * Q z| ∂μ :=
            MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z : Fin d → ℝ, (1 / 2 : ℝ) * |Q z| ∂μ := hmono
    _ = (1 / 2 : ℝ) * ∫ z : Fin d → ℝ, |Q z| ∂μ := by
            rw [MeasureTheory.integral_const_mul]
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (∫ z : Fin d → ℝ, Q z ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hHolderQ (by norm_num)
    _ = (1 / 2 : ℝ) * Real.sqrt
          (∑ ell ∈ Finset.Icc (1 : ℕ) k,
            multiSum ell (fun α =>
              (c α) ^ 2 / (multiFact α * σ ^ (2 * (∑ j : Fin d, α j))))) := by
            rw [hsq_int_eq_rhs]
  /- @proof-region region.target-node.session.d57a394359a21f49 end -/

end Statlib.Imported

