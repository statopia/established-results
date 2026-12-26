import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes.Node_3537212885_02e6f13b_3a84c60b

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem cond_exp_test_residual_given_training_data_084a2058 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (lam : ℝ) (hlam : 0 < lam)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (w : Ω → Fin p → ℝ)
    (eps : Ω → Fin n → ℝ) (Y : Ω → Fin n → ℝ)
    (xTest : Ω → Fin p → ℝ) (epsTest : Ω → ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hw_meas : ∀ i, Measurable (fun ω => w ω i))
    (heps_meas : ∀ i, Measurable (fun ω => eps ω i))
    (hY_meas : ∀ i, Measurable (fun ω => Y ω i))
    (hxTest_meas : ∀ i, Measurable (fun ω => xTest ω i))
    (hepsTest_meas : Measurable epsTest)
    (hY_eq : ∀ ω, Y ω = Matrix.mulVec (X ω) (w ω) + eps ω)
    (hX_sq : ∀ i j, Integrable (fun ω => (X ω i j) ^ (2 : ℕ)) μ)
    (hw_sq : ∀ i, Integrable (fun ω => (w ω i) ^ (2 : ℕ)) μ)
    (heps_sq : ∀ i, Integrable (fun ω => (eps ω i) ^ (2 : ℕ)) μ)
    (hxTest_sq : ∀ i, Integrable (fun ω => (xTest ω i) ^ (2 : ℕ)) μ)
    (hepsTest_sq : Integrable (fun ω => (epsTest ω) ^ (2 : ℕ)) μ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hxTest_mean : ∀ i, ∫ ω, xTest ω i ∂μ = 0)
    (hxTest_cov : ∀ i j, ∫ ω, xTest ω i * xTest ω j ∂μ = Sigma i j)
    (hepsTest_mean : ∫ ω, epsTest ω ∂μ = 0)
    (hepsTest_var : ∫ ω, (epsTest ω) ^ (2 : ℕ) ∂μ = 1)
    (hTest_indep_eps_x : IndepFun epsTest xTest μ)
    (hTest_indep_train :
      IndepFun (fun ω => (xTest ω, epsTest ω))
        (fun ω => ((X ω, w ω), eps ω)) μ),
    ∀ᵐ ω ∂μ,
      condExp
        (MeasurableSpace.comap (fun ω => ((X ω, w ω), eps ω)) inferInstance)
        μ
        (fun ω =>
          ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
            (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ)) ω
        = 1 + ∑ i : Fin p, ∑ j : Fin p,
            (ridgeWeight (X ω) (Y ω) lam i - w ω i) * Sigma i j *
              (ridgeWeight (X ω) (Y ω) lam j - w ω j) ∧
      1 + ∑ i : Fin p, ∑ j : Fin p,
            (ridgeWeight (X ω) (Y ω) lam i - w ω i) * Sigma i j *
              (ridgeWeight (X ω) (Y ω) lam j - w ω j)
        = 1 + ∑ i : Fin p,
            (ridgeWeight (X ω) (Y ω) lam i - w ω i) *
              (∑ j : Fin p,
                Sigma i j * (ridgeWeight (X ω) (Y ω) lam j - w ω j)) := by
  /- @proof-region region.target-node.session.3713c32d6660ed36 begin -/
  classical
  intro Ω _ μ _ n p hn hp lam hlam X w eps Y xTest epsTest
    hX_meas hw_meas heps_meas hY_meas hxTest_meas hepsTest_meas
    hY_eq hX_sq hw_sq heps_sq hxTest_sq hepsTest_sq Sigma
    hxTest_mean hxTest_cov hepsTest_mean hepsTest_var
    hTest_indep_eps_x hTest_indep_train
  have hX_all : Measurable (fun ω => X ω) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    exact hX_meas i
  have hw_all : Measurable (fun ω => w ω) := measurable_pi_iff.mpr hw_meas
  have heps_all : Measurable (fun ω => eps ω) := measurable_pi_iff.mpr heps_meas
  let Z : Ω → ((Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)) × (Fin n → ℝ)) :=
    fun ω => ((X ω, w ω), eps ω)
  have hZ_meas : Measurable Z := (hX_all.prodMk hw_all).prodMk heps_all
  have hG_le : MeasurableSpace.comap Z inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    measurable_iff_comap_le.mp hZ_meas
  let d : Ω → Fin p → ℝ :=
    fun ω i => ridgeWeight (X ω) (Y ω) lam i - w ω i
  have hdiff := ridge_weight_diff_measurable_square_integrable_02e6f13b
    (Ω := Ω) μ n p hn hp lam hlam X hX_meas w hw_meas hw_sq
    eps heps_meas heps_sq Y hY_eq Z (by intro ω; rfl)
  dsimp only at hdiff
  obtain ⟨hd_meas', hd_sq', hd_int', hd_prod'⟩ := hdiff
  have hd_meas : ∀ i : Fin p,
      Measurable[MeasurableSpace.comap Z inferInstance] (fun ω => d ω i) := by
    intro i
    simpa only [d] using hd_meas' i
  have hd_sq : ∀ i : Fin p, Integrable (fun ω => (d ω i) ^ (2 : ℕ)) μ := by
    intro i
    simpa only [d] using hd_sq' i
  have hd_int : ∀ i : Fin p, Integrable (fun ω => d ω i) μ := by
    intro i
    simpa only [d] using hd_int' i
  have hd_prod : ∀ i j : Fin p, Integrable (fun ω => d ω i * d ω j) μ := by
    intro i j
    simpa only [d] using hd_prod' i j
  have hres : ∀ ω,
      ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
            (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ)
        = (epsTest ω - ∑ i : Fin p, xTest ω i * d ω i) ^ (2 : ℕ) := by
    intro ω
    have hcomm :
        (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)
          = ∑ j : Fin p, xTest ω j * ridgeWeight (X ω) (Y ω) lam j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hcomm]
    congr 1
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    ring
  have halg : ∀ ω,
      1 + ∑ i : Fin p, ∑ j : Fin p,
          (ridgeWeight (X ω) (Y ω) lam i - w ω i) * Sigma i j *
            (ridgeWeight (X ω) (Y ω) lam j - w ω j)
        = 1 + ∑ i : Fin p,
            (ridgeWeight (X ω) (Y ω) lam i - w ω i) *
              (∑ j : Fin p,
                Sigma i j * (ridgeWeight (X ω) (Y ω) lam j - w ω j)) := by
    intro ω
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hxTest_all : Measurable (fun ω => xTest ω) := measurable_pi_iff.mpr hxTest_meas
  let T : Ω → (Fin p → ℝ) × ℝ := fun ω => (xTest ω, epsTest ω)
  have hT_meas : Measurable T := hxTest_all.prodMk hepsTest_meas
  have h_indep_of_comp (φ : (Fin p → ℝ) × ℝ → ℝ) (hφ : Measurable φ) :
      Indep (MeasurableSpace.comap (φ ∘ T) inferInstance)
        (MeasurableSpace.comap Z inferInstance) μ := by
    have h := hTest_indep_train.comp hφ measurable_id
    exact (IndepFun_iff_Indep (φ ∘ T) Z μ).mp (by simpa [T, Z] using h)
  have hcond_test_comp (φ : (Fin p → ℝ) × ℝ → ℝ) (hφ : Measurable φ)
      (hf_int : Integrable (fun ω => φ (T ω)) μ) :
      condExp (MeasurableSpace.comap Z inferInstance) μ (fun ω => φ (T ω))
        =ᵐ[μ] fun _ => ∫ ω, φ (T ω) ∂μ := by
    have hmeas : Measurable (fun ω => φ (T ω)) := hφ.comp hT_meas
    have hle1 : MeasurableSpace.comap (fun ω => φ (T ω)) inferInstance ≤
        (inferInstance : MeasurableSpace Ω) := measurable_iff_comap_le.mp hmeas
    have hmeas_comap :
        Measurable[MeasurableSpace.comap (fun ω => φ (T ω)) inferInstance]
          (fun ω => φ (T ω)) := measurable_iff_comap_le.mpr le_rfl
    exact condExp_indep_eq hle1 hG_le hmeas_comap.stronglyMeasurable
      (h_indep_of_comp φ hφ)
  have hindep_comp_g (φ : (Fin p → ℝ) × ℝ → ℝ) (hφ : Measurable φ)
      (g : Ω → ℝ) (hg : Measurable[MeasurableSpace.comap Z inferInstance] g) :
      (φ ∘ T) ⟂ᵢ[μ] g := by
    have hIndZ := h_indep_of_comp φ hφ
    have hleg : MeasurableSpace.comap g inferInstance ≤
        MeasurableSpace.comap Z inferInstance := measurable_iff_comap_le.mp hg
    have hIndg : Indep (MeasurableSpace.comap (φ ∘ T) inferInstance)
        (MeasurableSpace.comap g inferInstance) μ := by
      intro s t hs ht
      exact hIndZ s t hs (hleg t ht)
    exact (IndepFun_iff_Indep (φ ∘ T) g μ).mpr hIndg
  have hcond_pull (φ : (Fin p → ℝ) × ℝ → ℝ) (hφ : Measurable φ)
      (g : Ω → ℝ) (hg : Measurable[MeasurableSpace.comap Z inferInstance] g)
      (hf_int : Integrable (fun ω => φ (T ω)) μ)
      (hfg_int : Integrable (fun ω => φ (T ω) * g ω) μ) :
      condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => φ (T ω) * g ω)
        =ᵐ[μ] fun ω => (∫ x, φ (T x) ∂μ) * g ω := by
    have h1 := condExp_mul_of_stronglyMeasurable_right
      (μ := μ) (m := MeasurableSpace.comap Z inferInstance)
      (f := fun ω => φ (T ω)) (g := g) hg.stronglyMeasurable hfg_int hf_int
    have h2 := hcond_test_comp φ hφ hf_int
    filter_upwards [h1, h2] with ω hω1 hω2
    have hω1' : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => φ (T ω) * g ω) ω
        = condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => φ (T ω)) ω * g ω := by
      simpa [Pi.mul_apply] using hω1
    rw [hω1', hω2]
  have hx_memLp : ∀ i : Fin p, MemLp (fun ω => xTest ω i) 2 μ := by
    intro i
    exact (memLp_two_iff_integrable_sq (hxTest_meas i).aestronglyMeasurable).mpr
      (hxTest_sq i)
  have hepsTest_memLp : MemLp epsTest 2 μ :=
    (memLp_two_iff_integrable_sq hepsTest_meas.aestronglyMeasurable).mpr hepsTest_sq
  have hx_int : ∀ i : Fin p, Integrable (fun ω => xTest ω i) μ := by
    intro i
    exact (hx_memLp i).integrable (by norm_num)
  have hepsTest_int : Integrable epsTest μ :=
    hepsTest_memLp.integrable (by norm_num)
  have hxx_int : ∀ i j : Fin p,
      Integrable (fun ω => xTest ω i * xTest ω j) μ := by
    intro i j
    exact (hx_memLp i).integrable_mul (hx_memLp j)
  have hex_int : ∀ i : Fin p,
      Integrable (fun ω => epsTest ω * xTest ω i) μ := by
    intro i
    exact hepsTest_memLp.integrable_mul (hx_memLp i)
  have hd_meas_mul : ∀ i j : Fin p,
      Measurable[MeasurableSpace.comap Z inferInstance]
        (fun ω => d ω i * d ω j) := by
    intro i j
    exact (hd_meas i).mul (hd_meas j)
  have hexd_int : ∀ i : Fin p,
      Integrable (fun ω => (epsTest ω * xTest ω i) * d ω i) μ := by
    intro i
    have hφ : Measurable (fun t : (Fin p → ℝ) × ℝ => t.2 * t.1 i) :=
      measurable_snd.mul ((measurable_pi_apply i).comp measurable_fst)
    have hind := hindep_comp_g _ hφ (fun ω => d ω i) (hd_meas i)
    have h := hind.integrable_mul (hex_int i) (hd_int i)
    simpa [T, Pi.mul_apply] using h
  have hquad_int : ∀ i j : Fin p,
      Integrable (fun ω => (xTest ω i * xTest ω j) * (d ω i * d ω j)) μ := by
    intro i j
    have hφ : Measurable
        (fun t : (Fin p → ℝ) × ℝ => t.1 i * t.1 j) :=
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_fst)
    have hind := hindep_comp_g _ hφ (fun ω => d ω i * d ω j) (hd_meas_mul i j)
    have h := hind.integrable_mul (hxx_int i j) (hd_prod i j)
    simpa [T, Pi.mul_apply] using h
  let S : Ω → ℝ := fun ω => ∑ i : Fin p, xTest ω i * d ω i
  have hR2 : ∀ ω,
      (epsTest ω - S ω) ^ (2 : ℕ)
        = epsTest ω ^ (2 : ℕ)
          - ∑ i : Fin p, (epsTest ω * xTest ω i) * (2 * d ω i)
          + ∑ i : Fin p, ∑ j : Fin p,
              (xTest ω i * xTest ω j) * (d ω i * d ω j) := by
    intro ω
    have heS : epsTest ω * S ω =
        ∑ i : Fin p, epsTest ω * (xTest ω i * d ω i) := by
      simp only [S, Finset.mul_sum]
    have hSsq : S ω * S ω =
        ∑ i : Fin p, ∑ j : Fin p,
          (xTest ω i * d ω i) * (xTest ω j * d ω j) := by
      simp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
    have hs1 :
        2 * (∑ i : Fin p, epsTest ω * (xTest ω i * d ω i))
          = ∑ i : Fin p, (epsTest ω * xTest ω i) * (2 * d ω i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hs2 :
        (∑ i : Fin p, ∑ j : Fin p,
          (xTest ω i * d ω i) * (xTest ω j * d ω j))
          = ∑ i : Fin p, ∑ j : Fin p,
              (xTest ω i * xTest ω j) * (d ω i * d ω j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    have hbase : (epsTest ω - S ω) * (epsTest ω - S ω)
        = epsTest ω * epsTest ω - 2 * (epsTest ω * S ω) + S ω * S ω := by
      ring
    rw [pow_two, hbase, heS, hSsq, hs1, hs2, pow_two]
  have hmain : ∀ᵐ ω ∂μ,
      condExp
        (MeasurableSpace.comap (fun ω => ((X ω, w ω), eps ω)) inferInstance)
        μ
        (fun ω =>
          ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
            (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ)) ω
        = 1 + ∑ i : Fin p, ∑ j : Fin p,
            (ridgeWeight (X ω) (Y ω) lam i - w ω i) * Sigma i j *
              (ridgeWeight (X ω) (Y ω) lam j - w ω j) := by
    let cross : Fin p → Ω → ℝ :=
      fun i ω => (epsTest ω * xTest ω i) * (2 * d ω i)
    let quad : Fin p → Fin p → Ω → ℝ :=
      fun i j ω => (xTest ω i * xTest ω j) * (d ω i * d ω j)
    have hcross_int : ∀ i : Fin p, Integrable (cross i) μ := by
      intro i
      have h := (hexd_int i).const_mul 2
      simpa [cross, mul_assoc, mul_left_comm, mul_comm] using h
    have hcross_sum_int : Integrable (fun ω => ∑ i, cross i ω) μ :=
      integrable_finset_sum Finset.univ (fun i _ => hcross_int i)
    have hquad_sum_i_int : ∀ i : Fin p,
        Integrable (fun ω => ∑ j, quad i j ω) μ := by
      intro i
      exact integrable_finset_sum Finset.univ (fun j _ => hquad_int i j)
    have hquad_sum_int :
        Integrable (fun ω => ∑ i, ∑ j, quad i j ω) μ :=
      integrable_finset_sum Finset.univ (fun i _ => hquad_sum_i_int i)
    have hφ_e2 : Measurable (fun t : (Fin p → ℝ) × ℝ => t.2 * t.2) :=
      measurable_snd.mul measurable_snd
    have he2_int : Integrable (fun ω => epsTest ω * epsTest ω) μ := by
      simpa [pow_two] using hepsTest_sq
    have hce0 := hcond_test_comp (fun t : (Fin p → ℝ) × ℝ => t.2 * t.2) hφ_e2 he2_int
    have hce : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => epsTest ω ^ (2 : ℕ)) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hce0] with ω hω
      have hint : ∫ x, epsTest x * epsTest x ∂μ = 1 := by
        simpa [pow_two] using hepsTest_var
      rw [hint] at hω
      simpa [pow_two] using hω
    have hindep_ex : ∀ i : Fin p, epsTest ⟂ᵢ[μ] (fun ω => xTest ω i) := by
      intro i
      have h := hTest_indep_eps_x.comp measurable_id (measurable_pi_apply i)
      simpa using h
    have hint_ex : ∀ i : Fin p, ∫ ω, epsTest ω * xTest ω i ∂μ = 0 := by
      intro i
      have h := (hindep_ex i).integral_mul_eq_mul_integral
        hepsTest_meas.aestronglyMeasurable (hxTest_meas i).aestronglyMeasurable
      have h' : ∫ x, epsTest x * xTest x i ∂μ =
          (∫ x, epsTest x ∂μ) * ∫ x, xTest x i ∂μ := by
        simpa [Pi.mul_apply] using h
      rw [h', hepsTest_mean, hxTest_mean i, zero_mul]
    have hcond_cross_i : ∀ i : Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ (cross i)
          =ᵐ[μ] fun _ => 0 := by
      intro i
      have hφ : Measurable (fun t : (Fin p → ℝ) × ℝ => t.2 * t.1 i) :=
        measurable_snd.mul ((measurable_pi_apply i).comp measurable_fst)
      have hg_meas : Measurable[MeasurableSpace.comap Z inferInstance]
          (fun ω => 2 * d ω i) := (hd_meas i).const_mul 2
      have hcond := hcond_pull
        (fun t : (Fin p → ℝ) × ℝ => t.2 * t.1 i) hφ
        (fun ω => 2 * d ω i) hg_meas (hex_int i) (hcross_int i)
      filter_upwards [hcond] with ω hω
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ (cross i) ω =
          (∫ x, epsTest x * xTest x i ∂μ) * (2 * d ω i) := by
        simpa [cross, T, Pi.mul_apply] using hω
      rw [hω', hint_ex i, zero_mul]
    have hcond_quad_ij : ∀ i j : Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ (quad i j)
          =ᵐ[μ] fun ω => d ω i * Sigma i j * d ω j := by
      intro i j
      have hφ : Measurable
          (fun t : (Fin p → ℝ) × ℝ => t.1 i * t.1 j) :=
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_fst)
      have hcond := hcond_pull
        (fun t : (Fin p → ℝ) × ℝ => t.1 i * t.1 j) hφ
        (fun ω => d ω i * d ω j) (hd_meas_mul i j)
        (hxx_int i j) (hquad_int i j)
      filter_upwards [hcond] with ω hω
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ (quad i j) ω =
          (∫ x, xTest x i * xTest x j ∂μ) * (d ω i * d ω j) := by
        simpa [quad, T, Pi.mul_apply] using hω
      rw [hω', hxTest_cov i j]
      ring
    have hcc_all : ∀ᵐ ω ∂μ, ∀ i : Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ (cross i) ω = 0 :=
      (Filter.eventually_all).mpr (fun i => hcond_cross_i i)
    have hcq_all : ∀ᵐ ω ∂μ, ∀ ij : Fin p × Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ (quad ij.1 ij.2) ω =
          d ω ij.1 * Sigma ij.1 ij.2 * d ω ij.2 :=
      (Filter.eventually_all).mpr (fun ij => hcond_quad_ij ij.1 ij.2)
    have hcond_cross_sum :
        condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => ∑ i, cross i ω) =ᵐ[μ] fun _ => 0 := by
      have hsum := condExp_finset_sum (s := Finset.univ) (f := cross)
        (fun i _ => hcross_int i) (MeasurableSpace.comap Z inferInstance)
      filter_upwards [hsum, hcc_all] with ω hω hccω
      have hsumfun : (∑ i : Fin p, cross i : Ω → ℝ) =
          (fun ω => ∑ i : Fin p, cross i ω) := by
        funext x
        simp [Finset.sum_apply]
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => ∑ i, cross i ω) ω =
          ∑ i : Fin p, condExp (MeasurableSpace.comap Z inferInstance) μ (cross i) ω := by
        rw [hsumfun] at hω
        simpa [Finset.sum_apply] using hω
      rw [hω']
      simp [hccω]
    have hcond_quad_inner : ∀ i : Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => ∑ j, quad i j ω)
          =ᵐ[μ] fun ω => ∑ j, d ω i * Sigma i j * d ω j := by
      intro i
      have hsum := condExp_finset_sum (s := Finset.univ) (f := quad i)
        (fun j _ => hquad_int i j) (MeasurableSpace.comap Z inferInstance)
      filter_upwards [hsum, hcq_all] with ω hω hq
      have hsumfun : (∑ j : Fin p, quad i j : Ω → ℝ) =
          (fun ω => ∑ j : Fin p, quad i j ω) := by
        funext x
        simp [Finset.sum_apply]
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => ∑ j, quad i j ω) ω =
          ∑ j : Fin p, condExp (MeasurableSpace.comap Z inferInstance) μ (quad i j) ω := by
        rw [hsumfun] at hω
        simpa [Finset.sum_apply] using hω
      rw [hω']
      refine Finset.sum_congr rfl ?_
      intro j _
      exact hq (i, j)
    have hqi_all : ∀ᵐ ω ∂μ, ∀ i : Fin p,
        condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => ∑ j, quad i j ω) ω =
          ∑ j, d ω i * Sigma i j * d ω j :=
      (Filter.eventually_all).mpr hcond_quad_inner
    have hcond_quad_sum :
        condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => ∑ i, ∑ j, quad i j ω)
          =ᵐ[μ] fun ω => ∑ i, ∑ j, d ω i * Sigma i j * d ω j := by
      have hsum := condExp_finset_sum (s := Finset.univ)
        (f := fun i => fun ω => ∑ j, quad i j ω)
        (fun i _ => hquad_sum_i_int i) (MeasurableSpace.comap Z inferInstance)
      filter_upwards [hsum, hqi_all] with ω hω hqi
      have hsumfun :
          (∑ i : Fin p, (fun ω => ∑ j : Fin p, quad i j ω) : Ω → ℝ) =
          (fun ω => ∑ i : Fin p, ∑ j : Fin p, quad i j ω) := by
        funext x
        simp [Finset.sum_apply]
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => ∑ i, ∑ j, quad i j ω) ω =
          ∑ i : Fin p, condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => ∑ j, quad i j ω) ω := by
        rw [hsumfun] at hω
        simpa [Finset.sum_apply] using hω
      rw [hω']
      refine Finset.sum_congr rfl ?_
      intro i _
      exact hqi i
    have hsub_int : Integrable
        (fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω) μ :=
      hcross_sum_int.sub hquad_sum_int
    have h1 := condExp_sub (μ := μ)
      (f := fun ω => epsTest ω ^ (2 : ℕ))
      (g := fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω)
      hepsTest_sq hsub_int (MeasurableSpace.comap Z inferInstance)
    have h2 := condExp_sub (μ := μ)
      (f := fun ω => ∑ i, cross i ω)
      (g := fun ω => ∑ i, ∑ j, quad i j ω)
      hcross_sum_int hquad_sum_int (MeasurableSpace.comap Z inferInstance)
    have he2diff_fun :
        ((fun ω => epsTest ω ^ (2 : ℕ)) -
          (fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω) : Ω → ℝ) =
        (fun ω => epsTest ω ^ (2 : ℕ) -
          ((∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω)) := by
      funext x
      simp [Pi.sub_apply]
    have h1' : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => epsTest ω ^ (2 : ℕ) -
          ((∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω))
        =ᵐ[μ] fun ω =>
          condExp (MeasurableSpace.comap Z inferInstance) μ
              (fun ω => epsTest ω ^ (2 : ℕ)) ω -
            condExp (MeasurableSpace.comap Z inferInstance) μ
              (fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω) ω := by
      have h1a := h1
      rw [he2diff_fun] at h1a
      simpa [Pi.sub_apply] using h1a
    have hdiffquad_fun :
        ((fun ω => ∑ i, cross i ω) -
          (fun ω => ∑ i, ∑ j, quad i j ω) : Ω → ℝ) =
        (fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω) := by
      funext x
      simp [Pi.sub_apply]
    have h2' : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => (∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω)
        =ᵐ[μ] fun ω =>
          condExp (MeasurableSpace.comap Z inferInstance) μ
              (fun ω => ∑ i, cross i ω) ω -
            condExp (MeasurableSpace.comap Z inferInstance) μ
              (fun ω => ∑ i, ∑ j, quad i j ω) ω := by
      have h2a := h2
      rw [hdiffquad_fun] at h2a
      simpa [Pi.sub_apply] using h2a
    have hstep : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => epsTest ω ^ (2 : ℕ) -
          ((∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω))
        =ᵐ[μ] fun ω => 1 + ∑ i, ∑ j, d ω i * Sigma i j * d ω j := by
      filter_upwards [h1', h2', hce, hcond_cross_sum, hcond_quad_sum] with
        ω h1ω h2ω hceω hcrossω hquadω
      rw [h1ω, h2ω, hceω, hcrossω, hquadω]
      ring
    have hRsq_fun :
        (fun ω => (epsTest ω - S ω) ^ (2 : ℕ))
          = (fun ω => epsTest ω ^ (2 : ℕ) -
              ((∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω)) := by
      funext ω
      rw [hR2 ω]
      simp only [cross, quad]
      ring
    have hmain_d : ∀ᵐ ω ∂μ,
        condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => (epsTest ω - S ω) ^ (2 : ℕ)) ω
          = 1 + ∑ i, ∑ j, d ω i * Sigma i j * d ω j := by
      filter_upwards [hstep] with ω hω
      have hω' : condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => (epsTest ω - S ω) ^ (2 : ℕ)) ω =
          condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => epsTest ω ^ (2 : ℕ) -
              ((∑ i, cross i ω) - ∑ i, ∑ j, quad i j ω)) ω :=
        congrFun (congrArg (fun f => condExp (MeasurableSpace.comap Z inferInstance) μ f)
          hRsq_fun) ω
      rw [hω', hω]
    have hfun_eq :
        (fun ω =>
          ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
            (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ))
          = (fun ω => (epsTest ω - S ω) ^ (2 : ℕ)) := by
      funext ω
      simpa [S] using hres ω
    filter_upwards [hmain_d] with ω hω
    have hω' : condExp
        (MeasurableSpace.comap (fun ω => ((X ω, w ω), eps ω)) inferInstance) μ
        (fun ω =>
          ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
            (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ)) ω
        = condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => (epsTest ω - S ω) ^ (2 : ℕ)) ω := by
      have h := congrFun
        (congrArg (fun f => condExp (MeasurableSpace.comap Z inferInstance) μ f) hfun_eq) ω
      simpa [Z] using h
    rw [hω', hω]
  filter_upwards [hmain] with ω hω
  exact ⟨hω, halg ω⟩
  /- @proof-region region.target-node.session.3713c32d6660ed36 end -/

end Statlib.Imported

