import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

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
theorem degenerate_symmetric_unordered_pair_moment_d1602339 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 2 ≤ n)
    (Y : Fin n → Ω → ℝ)
    (hY_meas : ∀ k : Fin n, Measurable (Y k))
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_law : ∀ k : Fin n, ProbabilityTheory.HasLaw (Y k) ν μ)
    (q : ℝ × ℝ → ℝ)
    (hq_meas : Measurable q)
    (hq_bounded : ∃ M : ℝ, ∀ y z : ℝ, |q (y, z)| ≤ M)
    (hq_mean_left : ∀ x : ℝ, (∫ z : ℝ, q (x, z) ∂ν) = 0)
    (hq_mean_right : ∀ x : ℝ, (∫ y : ℝ, q (y, x) ∂ν) = 0),
    let Z : Ω → ℝ := fun ω =>
      ((n : ℝ)⁻¹) *
        (Finset.univ.filter
          (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))).sum
          (fun p => q (Y p.1 ω, Y p.2 ω) + q (Y p.2 ω, Y p.1 ω))
    MemLp Z 2 μ ∧
    (∫ ω, |Z ω| ^ 2 ∂μ) =
      (((n : ℝ) - 1) / (2 * (n : ℝ))) *
        (∫ y : ℝ, (∫ z : ℝ, |q (y, z) + q (z, y)| ^ 2 ∂ν) ∂ν) ∧
    (∫ ω, |Z ω| ^ 2 ∂μ) ≤
      ((1 : ℝ) / 2) *
        (∫ y : ℝ, (∫ z : ℝ, |q (y, z) + q (z, y)| ^ 2 ∂ν) ∂ν) := by
  /- @proof-region region.target-node.session.49846781ac7a0513 begin -/
  intro Ω _ μ _ ν _ n hn Y hY_meas hY_indep hY_law q hq_meas hq_bounded hq_mean_left hq_mean_right
  dsimp only
  let f : ℝ → ℝ → ℝ := fun y z => q (y, z) + q (z, y)
  let s : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ))
  let Z : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * s.sum (fun p => f (Y p.1 ω) (Y p.2 ω))
  obtain ⟨M, hM⟩ := hq_bounded
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (q (0, 0))) (hM 0 0)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hf_bound : ∀ y z : ℝ, |f y z| ≤ 2 * M := by
    intro y z
    dsimp only [f]
    calc
      |q (y, z) + q (z, y)| ≤ |q (y, z)| + |q (z, y)| := abs_add_le _ _
      _ ≤ M + M := add_le_add (hM y z) (hM z y)
      _ = 2 * M := by ring
  have hf_meas : Measurable (fun p : ℝ × ℝ => f p.1 p.2) := by
    dsimp only [f]
    fun_prop
  have hf_symm : ∀ y z : ℝ, f y z = f z y := by
    intro y z
    dsimp only [f]
    ring
  have hpair_law : ∀ {i j : Fin n}, i ≠ j →
      Measure.map (fun ω => (Y i ω, Y j ω)) μ = ν.prod ν := by
    intro i j hij
    have hind : Y i ⟂ᵢ[μ] Y j := hY_indep.indepFun hij
    have hmap :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hY_meas i).aemeasurable (hY_meas j).aemeasurable).mp hind
    calc
      Measure.map (fun ω => (Y i ω, Y j ω)) μ
          = (Measure.map (Y i) μ).prod (Measure.map (Y j) μ) := hmap
      _ = ν.prod ν := by rw [(hY_law i).map_eq, (hY_law j).map_eq]
  have hpair_integral : ∀ {i j : Fin n} (hij : i ≠ j) (g : ℝ × ℝ → ℝ),
      Measurable g → (∃ C : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ C) →
      ∫ ω, g (Y i ω, Y j ω) ∂μ =
        ∫ x : ℝ, (∫ y : ℝ, g (x, y) ∂ν) ∂ν := by
    intro i j hij g hg hgb
    obtain ⟨C, hC⟩ := hgb
    let pairfun : Ω → ℝ × ℝ := fun ω => (Y i ω, Y j ω)
    have hpair_meas : Measurable pairfun := by
      refine Measurable.prod (f := pairfun) ?_ ?_
      · simpa [pairfun] using hY_meas i
      · simpa [pairfun] using hY_meas j
    have hlaw : HasLaw pairfun (ν.prod ν) μ :=
      ⟨hpair_meas.aemeasurable, hpair_law hij⟩
    have hint : Integrable g (ν.prod ν) := by
      refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable |C| ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using le_trans (hC p) (le_abs_self C)
    calc
      ∫ ω, g (Y i ω, Y j ω) ∂μ
          = ∫ p : ℝ × ℝ, g p ∂(ν.prod ν) :=
            hlaw.integral_comp hg.aestronglyMeasurable
      _ = ∫ x : ℝ, (∫ y : ℝ, g (x, y) ∂ν) ∂ν :=
            MeasureTheory.integral_prod g hint
  have hq_row_integrable : ∀ x : ℝ, Integrable (fun z : ℝ => q (x, z)) ν := by
    intro x
    refine MeasureTheory.Integrable.of_bound ?_ |M| ?_
    · exact (hq_meas.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable
    · filter_upwards with z
      simpa [Real.norm_eq_abs] using le_trans (hM x z) (le_abs_self M)
  have hq_col_integrable : ∀ x : ℝ, Integrable (fun y : ℝ => q (y, x)) ν := by
    intro x
    refine MeasureTheory.Integrable.of_bound ?_ |M| ?_
    · exact (hq_meas.comp (measurable_prodMk_right (y := x))).aestronglyMeasurable
    · filter_upwards with y
      simpa [Real.norm_eq_abs] using le_trans (hM y x) (le_abs_self M)
  have hf_row_zero : ∀ x : ℝ, (∫ z : ℝ, f x z ∂ν) = 0 := by
    intro x
    dsimp only [f]
    rw [integral_add (hq_row_integrable x) (hq_col_integrable x),
      hq_mean_left x, hq_mean_right x]
    simp
  have hpair_f_mean : (∫ x : ℝ, (∫ z : ℝ, f x z ∂ν) ∂ν) = 0 := by
    simp [hf_row_zero]
  have hf_pair_int_zero : ∀ {i j : Fin n} (hij : i ≠ j),
      (∫ ω, f (Y i ω) (Y j ω) ∂μ) = 0 := by
    intro i j hij
    rw [hpair_integral hij (fun p : ℝ × ℝ => f p.1 p.2) hf_meas
      ⟨2 * M, fun p => hf_bound p.1 p.2⟩]
    exact hpair_f_mean
  have hind_single_pair : ∀ {a b c : Fin n}, a ≠ b → a ≠ c →
      IndepFun (Y a) (fun ω => (Y b ω, Y c ω)) μ := by
    intro a b c hab hac
    let S : Finset (Fin n) := {a}
    let T : Finset (Fin n) := {b, c}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [S, Finset.mem_singleton] at hxS
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      subst hxS
      rcases hxT with h | h
      · exact hab h
      · exact hac h
    have hgroup := ProbabilityTheory.iIndepFun.indepFun_finset (f := Y)
      S T hdisj hY_indep hY_meas
    let φ : ((i : ↥S) → ℝ) → ℝ := fun u => u ⟨a, by simp [S]⟩
    let ψ : ((i : ↥T) → ℝ) → ℝ × ℝ :=
      fun u => (u ⟨b, by simp [T]⟩, u ⟨c, by simp [T]⟩)
    have hφ : Measurable φ := by
      dsimp only [φ]
      exact measurable_pi_apply _
    have hψ : Measurable ψ := by
      refine Measurable.prod (f := ψ) ?_ ?_
      · dsimp only [ψ]
        exact measurable_pi_apply _
      · dsimp only [ψ]
        exact measurable_pi_apply _
    have hcomp := hgroup.comp hφ hψ
    simpa [Function.comp_def, φ, ψ, S, T] using hcomp
  have htriple_law : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
      Measure.map (fun ω => (Y a ω, (Y b ω, Y c ω))) μ =
        ν.prod (ν.prod ν) := by
    intro a b c hab hac hbc
    have hind := hind_single_pair hab hac
    have hbc_meas : Measurable (fun ω => (Y b ω, Y c ω)) := by
      refine Measurable.prod ?_ ?_
      · simpa using hY_meas b
      · simpa using hY_meas c
    have hmap :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hY_meas a).aemeasurable hbc_meas.aemeasurable).mp hind
    calc
      Measure.map (fun ω => (Y a ω, (Y b ω, Y c ω))) μ
          = (Measure.map (Y a) μ).prod
              (Measure.map (fun ω => (Y b ω, Y c ω)) μ) := hmap
      _ = ν.prod (ν.prod ν) := by
            rw [(hY_law a).map_eq, hpair_law hbc]
  have htriple_integral : ∀ {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) (g : ℝ × (ℝ × ℝ) → ℝ),
      Measurable g → (∃ C : ℝ, ∀ p : ℝ × (ℝ × ℝ), |g p| ≤ C) →
      ∫ ω, g (Y a ω, (Y b ω, Y c ω)) ∂μ =
        ∫ x : ℝ, (∫ y : ℝ, (∫ z : ℝ, g (x, (y, z)) ∂ν) ∂ν) ∂ν := by
    intro a b c hab hac hbc g hg hgb
    obtain ⟨C, hC⟩ := hgb
    let triplefun : Ω → ℝ × (ℝ × ℝ) :=
      fun ω => (Y a ω, (Y b ω, Y c ω))
    have hbc_meas : Measurable (fun ω => (Y b ω, Y c ω)) := by
      refine Measurable.prod ?_ ?_
      · simpa using hY_meas b
      · simpa using hY_meas c
    have htriple_meas : Measurable triplefun := by
      refine Measurable.prod (f := triplefun) ?_ ?_
      · simpa [triplefun] using hY_meas a
      · simpa [triplefun] using hbc_meas
    have hlaw : HasLaw triplefun (ν.prod (ν.prod ν)) μ :=
      ⟨htriple_meas.aemeasurable, htriple_law hab hac hbc⟩
    have hint : Integrable g (ν.prod (ν.prod ν)) := by
      refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable |C| ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using le_trans (hC p) (le_abs_self C)
    have hinner : ∀ x : ℝ,
        (∫ q : ℝ × ℝ, g (x, q) ∂(ν.prod ν)) =
          ∫ y : ℝ, (∫ z : ℝ, g (x, (y, z)) ∂ν) ∂ν := by
      intro x
      have hxmeas : Measurable (fun q : ℝ × ℝ => g (x, q)) :=
        hg.comp (measurable_prodMk_left (x := x))
      have hxint : Integrable (fun q : ℝ × ℝ => g (x, q)) (ν.prod ν) := by
        refine MeasureTheory.Integrable.of_bound hxmeas.aestronglyMeasurable |C| ?_
        filter_upwards with q
        simpa [Real.norm_eq_abs] using le_trans (hC (x, q)) (le_abs_self C)
      exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => g (x, q)) hxint
    calc
      ∫ ω, g (Y a ω, (Y b ω, Y c ω)) ∂μ
          = ∫ p : ℝ × (ℝ × ℝ), g p ∂(ν.prod (ν.prod ν)) :=
            hlaw.integral_comp hg.aestronglyMeasurable
      _ = ∫ x : ℝ, (∫ q : ℝ × ℝ, g (x, q) ∂(ν.prod ν)) ∂ν :=
            MeasureTheory.integral_prod g hint
      _ = ∫ x : ℝ, (∫ y : ℝ, (∫ z : ℝ, g (x, (y, z)) ∂ν) ∂ν) ∂ν := by
            simp_rw [hinner]
  have hpair_fun_meas : ∀ i j : Fin n,
      Measurable (fun ω => f (Y i ω) (Y j ω)) := by
    intro i j
    have hpair_meas : Measurable (fun ω => (Y i ω, Y j ω)) := by
      refine Measurable.prod ?_ ?_
      · simpa using hY_meas i
      · simpa using hY_meas j
    simpa [Function.comp_def] using hf_meas.comp hpair_meas
  have hshared_int_zero : ∀ {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c),
      (∫ ω, f (Y a ω) (Y b ω) * f (Y a ω) (Y c ω) ∂μ) = 0 := by
    intro a b c hab hac hbc
    let g : ℝ × (ℝ × ℝ) → ℝ := fun p => f p.1 p.2.1 * f p.1 p.2.2
    have hg_meas : Measurable g := by
      have hpair1 : Measurable (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) := by
        fun_prop
      have hpair2 : Measurable (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2)) := by
        fun_prop
      exact (hf_meas.comp hpair1).mul (hf_meas.comp hpair2)
    have hg_bound : ∃ C : ℝ, ∀ p : ℝ × (ℝ × ℝ), |g p| ≤ C := by
      refine ⟨(2 * M) * (2 * M), ?_⟩
      intro p
      dsimp only [g]
      rw [abs_mul]
      exact mul_le_mul (hf_bound _ _) (hf_bound _ _) (abs_nonneg _) (by linarith)
    have hinner_zero : ∀ x : ℝ,
        (∫ y : ℝ, (∫ z : ℝ, f x y * f x z ∂ν) ∂ν) = 0 := by
      intro x
      have hz_zero : ∀ y : ℝ, (∫ z : ℝ, f x y * f x z ∂ν) = 0 := by
        intro y
        rw [MeasureTheory.integral_const_mul (f := fun z : ℝ => f x z),
          hf_row_zero x, mul_zero]
      simp [hz_zero]
    rw [htriple_integral hab hac hbc g hg_meas hg_bound]
    change (∫ x : ℝ, (∫ y : ℝ, (∫ z : ℝ, f x y * f x z ∂ν) ∂ν) ∂ν) = 0
    simp [hinner_zero]
  have hdisjoint_int_zero : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
      (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l),
      (∫ ω, f (Y i ω) (Y j ω) * f (Y k ω) (Y l ω) ∂μ) = 0 := by
    intro i j k l hij hkl hik hil hjk hjl
    let S : Finset (Fin n) := {i, j}
    let T : Finset (Fin n) := {k, l}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxS with rfl | rfl <;> rcases hxT with h | h
      · exact hik h
      · exact hil h
      · exact hjk h
      · exact hjl h
    have hgroup := ProbabilityTheory.iIndepFun.indepFun_finset (f := Y)
      S T hdisj hY_indep hY_meas
    let φ : ((x : ↥S) → ℝ) → ℝ :=
      fun u => f (u ⟨i, by simp [S]⟩) (u ⟨j, by simp [S]⟩)
    let ψ : ((x : ↥T) → ℝ) → ℝ :=
      fun u => f (u ⟨k, by simp [T]⟩) (u ⟨l, by simp [T]⟩)
    have hφ : Measurable φ := by
      have hpairφ : Measurable
          (fun u : ((x : ↥S) → ℝ) => (u ⟨i, by simp [S]⟩, u ⟨j, by simp [S]⟩)) := by
        refine Measurable.prod ?_ ?_
        · exact measurable_pi_apply _
        · exact measurable_pi_apply _
      exact hf_meas.comp hpairφ
    have hψ : Measurable ψ := by
      have hpairψ : Measurable
          (fun u : ((x : ↥T) → ℝ) => (u ⟨k, by simp [T]⟩, u ⟨l, by simp [T]⟩)) := by
        refine Measurable.prod ?_ ?_
        · exact measurable_pi_apply _
        · exact measurable_pi_apply _
      exact hf_meas.comp hpairψ
    have hind_scalar :
        IndepFun (fun ω => f (Y i ω) (Y j ω))
          (fun ω => f (Y k ω) (Y l ω)) μ := by
      have hcomp := hgroup.comp hφ hψ
      simpa [Function.comp_def, φ, ψ, S, T] using hcomp
    have hprod := hind_scalar.integral_mul_eq_mul_integral
      (hpair_fun_meas i j).aestronglyMeasurable
      (hpair_fun_meas k l).aestronglyMeasurable
    have hprod' : (∫ ω, f (Y i ω) (Y j ω) * f (Y k ω) (Y l ω) ∂μ) =
        (∫ ω, f (Y i ω) (Y j ω) ∂μ) *
          (∫ ω, f (Y k ω) (Y l ω) ∂μ) := by
      simpa only [Pi.mul_apply] using hprod
    rw [hprod']
    simp [hf_pair_int_zero hij, hf_pair_int_zero hkl]
  let D : ℝ := ∫ y : ℝ, (∫ z : ℝ, |f y z| ^ 2 ∂ν) ∂ν
  let B : Fin n × Fin n → Ω → ℝ :=
    fun p ω => f (Y p.1 ω) (Y p.2 ω)
  have hB_meas : ∀ p : Fin n × Fin n, Measurable (B p) := by
    intro p
    simpa [B] using hpair_fun_meas p.1 p.2
  have hB_bound : ∀ (p : Fin n × Fin n) (ω : Ω), |B p ω| ≤ 2 * M := by
    intro p ω
    simpa [B] using hf_bound (Y p.1 ω) (Y p.2 ω)
  have hBprod_integrable : ∀ p q : Fin n × Fin n,
      Integrable (fun ω => B p ω * B q ω) μ := by
    intro p q
    refine MeasureTheory.Integrable.of_bound
      ((hB_meas p).mul (hB_meas q)).aestronglyMeasurable ((2 * M) * (2 * M)) ?_
    filter_upwards with ω
    have h1 : |B p ω * B q ω| = |B p ω| * |B q ω| := abs_mul _ _
    have h2 : |B p ω| * |B q ω| ≤ (2 * M) * (2 * M) :=
      mul_le_mul (hB_bound p ω) (hB_bound q ω) (abs_nonneg _) (by linarith)
    simpa [Real.norm_eq_abs] using le_trans (le_of_eq h1) h2
  have hterm_diag : ∀ p ∈ s, (∫ ω, B p ω * B p ω ∂μ) = D := by
    intro p hp
    have hp_lt : (p.1 : ℕ) < (p.2 : ℕ) := by simpa [s] using hp
    have hp_ne : p.1 ≠ p.2 := by
      intro h
      have hlt' : (p.1 : ℕ) < (p.1 : ℕ) := by simpa [h] using hp_lt
      exact Nat.lt_irrefl _ hlt'
    rw [hpair_integral hp_ne (fun r : ℝ × ℝ => f r.1 r.2 * f r.1 r.2)
      (hf_meas.mul hf_meas) ?_]
    · dsimp only [D]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      rw [← sq, sq_abs]
    · exact ⟨(2 * M) * (2 * M), fun r => by
        rw [abs_mul]
        exact mul_le_mul (hf_bound r.1 r.2) (hf_bound r.1 r.2)
          (abs_nonneg _) (by linarith)⟩
  have hterm_off : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      (∫ ω, B p ω * B q ω ∂μ) = 0 := by
    intro p hp q hq hpq
    have hp_lt : (p.1 : ℕ) < (p.2 : ℕ) := by simpa [s] using hp
    have hq_lt : (q.1 : ℕ) < (q.2 : ℕ) := by simpa [s] using hq
    have hp_ne : p.1 ≠ p.2 := by
      intro h
      have hlt' : (p.1 : ℕ) < (p.1 : ℕ) := by simpa [h] using hp_lt
      exact Nat.lt_irrefl _ hlt'
    have hq_ne : q.1 ≠ q.2 := by
      intro h
      have hlt' : (q.1 : ℕ) < (q.1 : ℕ) := by simpa [h] using hq_lt
      exact Nat.lt_irrefl _ hlt'
    by_cases h1 : p.1 = q.1
    · have ha_b : p.1 ≠ p.2 := hp_ne
      have ha_c : p.1 ≠ q.2 := by rw [h1]; exact hq_ne
      have hbc : p.2 ≠ q.2 := by
        intro h
        apply hpq
        exact Prod.ext h1 h
      trans ∫ ω, f (Y p.1 ω) (Y p.2 ω) *
          f (Y p.1 ω) (Y q.2 ω) ∂μ
      · apply MeasureTheory.integral_congr_ae
        filter_upwards with ω
        dsimp only [B]
        rw [← h1]
      · exact hshared_int_zero ha_b ha_c hbc
    · by_cases h2 : p.1 = q.2
      · have ha_b : p.1 ≠ p.2 := hp_ne
        have ha_c : p.1 ≠ q.1 := by
          intro h
          exact hq_ne (h.symm.trans h2)
        have hbc : p.2 ≠ q.1 := by
          intro h
          have h2v : (p.1 : ℕ) = (q.2 : ℕ) := congrArg Fin.val h2
          have hhv : (p.2 : ℕ) = (q.1 : ℕ) := congrArg Fin.val h
          omega
        trans ∫ ω, f (Y p.1 ω) (Y p.2 ω) *
            f (Y p.1 ω) (Y q.1 ω) ∂μ
        · apply MeasureTheory.integral_congr_ae
          filter_upwards with ω
          dsimp only [B]
          rw [← h2, hf_symm (Y q.1 ω) (Y p.1 ω)]
        · exact hshared_int_zero ha_b ha_c hbc
      · by_cases h3 : p.2 = q.1
        · have ha_b : p.2 ≠ p.1 := Ne.symm hp_ne
          have ha_c : p.2 ≠ q.2 := by
            intro h
            exact hq_ne (h3.symm.trans h)
          have hbc : p.1 ≠ q.2 := by
            intro h
            have h3v : (p.2 : ℕ) = (q.1 : ℕ) := congrArg Fin.val h3
            have hhv : (p.1 : ℕ) = (q.2 : ℕ) := congrArg Fin.val h
            omega
          trans ∫ ω, f (Y p.2 ω) (Y p.1 ω) *
              f (Y p.2 ω) (Y q.2 ω) ∂μ
          · apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            dsimp only [B]
            rw [← h3, hf_symm (Y p.1 ω) (Y p.2 ω)]
          · exact hshared_int_zero ha_b ha_c hbc
        · by_cases h4 : p.2 = q.2
          · have ha_b : p.2 ≠ p.1 := Ne.symm hp_ne
            have ha_c : p.2 ≠ q.1 := by
              intro h
              exact hq_ne (h.symm.trans h4)
            have hbc : p.1 ≠ q.1 := by
              intro h
              apply hpq
              exact Prod.ext h h4
            trans ∫ ω, f (Y p.2 ω) (Y p.1 ω) *
                f (Y p.2 ω) (Y q.1 ω) ∂μ
            · apply MeasureTheory.integral_congr_ae
              filter_upwards with ω
              dsimp only [B]
              rw [← h4, hf_symm (Y p.1 ω) (Y p.2 ω),
                hf_symm (Y q.1 ω) (Y p.2 ω)]
            · exact hshared_int_zero ha_b ha_c hbc
          · dsimp only [B]
            exact hdisjoint_int_zero hp_ne hq_ne h1 h2 h3 h4
  have hA_sq_integral :
      (∫ ω, (s.sum (fun p => B p ω)) * (s.sum (fun q => B q ω)) ∂μ) =
        (s.card : ℝ) * D := by
    calc
      (∫ ω, (s.sum (fun p => B p ω)) * (s.sum (fun q => B q ω)) ∂μ)
          = ∫ ω, s.sum (fun p => s.sum (fun q => B p ω * B q ω)) ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            exact Finset.sum_mul_sum s s (fun p => B p ω) (fun q => B q ω)
      _ = s.sum (fun p => ∫ ω, s.sum (fun q => B p ω * B q ω) ∂μ) := by
            exact MeasureTheory.integral_finset_sum s (fun p _ =>
              MeasureTheory.integrable_finset_sum s (fun q _ => hBprod_integrable p q))
      _ = s.sum (fun p => s.sum (fun q => ∫ ω, B p ω * B q ω ∂μ)) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact MeasureTheory.integral_finset_sum s (fun q _ => hBprod_integrable p q)
      _ = s.sum (fun p => ∫ ω, B p ω * B p ω ∂μ) := by
            apply Finset.sum_congr rfl
            intro p hp
            refine Finset.sum_eq_single p ?_ ?_
            · intro q hq hqp
              exact hterm_off p hp q hq (Ne.symm hqp)
            · intro hpnot
              exact (hpnot hp).elim
      _ = s.sum (fun _ => D) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hterm_diag p hp
      _ = (s.card : ℝ) * D := by simp
  have hZ_sq_integral :
      (∫ ω, |Z ω| ^ 2 ∂μ) =
        ((n : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * D) := by
    have hpoint : ∀ ω : Ω,
        |Z ω| ^ 2 =
          ((n : ℝ)⁻¹) ^ 2 *
            ((s.sum (fun p => B p ω)) * (s.sum (fun q => B q ω))) := by
      intro ω
      dsimp only [Z, B]
      rw [sq_abs, mul_pow]
      ring
    calc
      (∫ ω, |Z ω| ^ 2 ∂μ)
          = ∫ ω, ((n : ℝ)⁻¹) ^ 2 *
              ((s.sum (fun p => B p ω)) * (s.sum (fun q => B q ω))) ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            exact hpoint ω
      _ = ((n : ℝ)⁻¹) ^ 2 *
            (∫ ω, (s.sum (fun p => B p ω)) * (s.sum (fun q => B q ω)) ∂μ) := by
            exact MeasureTheory.integral_const_mul _ _
      _ = ((n : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * D) := by
            rw [hA_sq_integral]
  have hs_card_real : (s.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    let t : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n => (p.2 : ℕ) < (p.1 : ℕ))
    have hswap_inj : Function.Injective
        (Prod.swap : Fin n × Fin n → Fin n × Fin n) := by
      intro a b h
      apply Prod.ext
      · simpa [Prod.swap] using congrArg Prod.snd h
      · simpa [Prod.swap] using congrArg Prod.fst h
    have hswap_image : t = Finset.image Prod.swap s := by
      ext p
      simp only [t, s, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hlt
        refine ⟨Prod.swap p, ?_, ?_⟩
        · simpa [Prod.swap] using hlt
        · simp [Prod.swap]
      · rintro ⟨q, hq, rfl⟩
        simpa [Prod.swap] using hq
    have ht_card : t.card = s.card := by
      rw [hswap_image]
      exact Finset.card_image_of_injective s hswap_inj
    have hoff_eq : (Finset.univ : Finset (Fin n)).offDiag = s ∪ t := by
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        s, t, Finset.mem_filter]
      constructor
      · intro hne
        have hval : (p.1 : ℕ) ≠ (p.2 : ℕ) := by
          intro hv
          exact hne (Fin.ext hv)
        rcases Nat.lt_or_gt_of_ne hval with h | h
        · exact Or.inl h
        · exact Or.inr h
      · intro h
        have hval : (p.1 : ℕ) ≠ (p.2 : ℕ) := by
          rcases h with h | h <;> omega
        intro heq
        exact hval (congrArg Fin.val heq)
    have hst_disj : Disjoint s t := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT
      omega
    have hoff_card : (Finset.univ : Finset (Fin n)).offDiag.card =
        s.card + s.card := by
      calc
        (Finset.univ : Finset (Fin n)).offDiag.card
            = (s ∪ t).card := by rw [hoff_eq]
        _ = s.card + t.card := Finset.card_union_of_disjoint hst_disj
        _ = s.card + s.card := by rw [ht_card]
    have hoff_formula : (Finset.univ : Finset (Fin n)).offDiag.card =
        n * n - n := by
      rw [Finset.offDiag_card]
      simp
    have h2nat : s.card + s.card = n * n - n := by
      rw [← hoff_card, hoff_formula]
    have hprod : n * n - n = n * (n - 1) := by
      calc
        n * n - n = n * n - n * 1 := by rw [Nat.mul_one]
        _ = n * (n - 1) := (Nat.mul_sub_left_distrib n n 1).symm
    have h2prod : s.card + s.card = n * (n - 1) := h2nat.trans hprod
    have h2real : (s.card : ℝ) + (s.card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) h2prod
      have h1nat : 1 ≤ n := by omega
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1nat] using hcast
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hcard_le_nat : s.card ≤ n * n := by
    calc
      s.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
        simpa [s] using
          (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
            (p := fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ)))
      _ = n * n := by simp
  have hcard_le : (s.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast hcard_le_nat
  have hZ_meas : Measurable Z := by
    dsimp only [Z, s, f]
    fun_prop
  have hZ_bound : ∀ ω : Ω, |Z ω| ≤ (n : ℝ) * (n : ℝ) * (2 * M) := by
    intro ω
    have hsum_bound :
        |s.sum (fun p => f (Y p.1 ω) (Y p.2 ω))| ≤ (s.card : ℝ) * (2 * M) := by
      calc
        |s.sum (fun p => f (Y p.1 ω) (Y p.2 ω))|
            ≤ s.sum (fun p => |f (Y p.1 ω) (Y p.2 ω)|) :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ s.sum (fun _ => 2 * M) := by
          exact Finset.sum_le_sum (fun p _ => hf_bound _ _)
        _ = (s.card : ℝ) * (2 * M) := by simp
    have hinv_abs : |(n : ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hn_pos)]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc
      |Z ω| = |(n : ℝ)⁻¹| *
          |s.sum (fun p => f (Y p.1 ω) (Y p.2 ω))| := by
            dsimp only [Z]
            rw [abs_mul]
      _ ≤ 1 * ((s.card : ℝ) * (2 * M)) := by
            exact mul_le_mul hinv_abs hsum_bound (abs_nonneg _) (by norm_num)
      _ = (s.card : ℝ) * (2 * M) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) * (2 * M) := by
            exact mul_le_mul_of_nonneg_right hcard_le (by linarith)
  have hZ_mem : MemLp Z 2 μ := by
    refine MeasureTheory.MemLp.of_bound hZ_meas.aestronglyMeasurable
      ((n : ℝ) * (n : ℝ) * (2 * M)) ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hZ_bound ω
  have hD_nonneg : 0 ≤ D := by
    dsimp only [D]
    apply MeasureTheory.integral_nonneg
    intro y
    apply MeasureTheory.integral_nonneg
    intro z
    positivity
  have hmain_eq : (∫ ω, |Z ω| ^ 2 ∂μ) =
      (((n : ℝ) - 1) / (2 * (n : ℝ))) * D := by
    rw [hZ_sq_integral, hs_card_real]
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]
  have hcoeff : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hmul : ((1 : ℝ) / 2) * (2 * (n : ℝ)) = (n : ℝ) := by ring
    linarith
  have hmain_le : (∫ ω, |Z ω| ^ 2 ∂μ) ≤ ((1 : ℝ) / 2) * D := by
    rw [hmain_eq]
    exact mul_le_mul_of_nonneg_right hcoeff hD_nonneg
  refine ⟨?_, ?_, ?_⟩
  · simpa [Z, s, f] using hZ_mem
  · change (∫ ω, |Z ω| ^ 2 ∂μ) =
      (((n : ℝ) - 1) / (2 * (n : ℝ))) * D
    exact hmain_eq
  · change (∫ ω, |Z ω| ^ 2 ∂μ) ≤ ((1 : ℝ) / 2) * D
    exact hmain_le
  /- @proof-region region.target-node.session.49846781ac7a0513 end -/

end Statlib.Imported

