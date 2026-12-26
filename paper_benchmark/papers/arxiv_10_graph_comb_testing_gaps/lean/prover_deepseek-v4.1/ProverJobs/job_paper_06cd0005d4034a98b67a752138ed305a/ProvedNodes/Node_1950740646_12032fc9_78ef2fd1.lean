import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_1293088628_4cc625ae_2ce1c776
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_3739440067_53adf4cc_bd85dde7

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem regime_one_uniform_bound_12032fc9 : ∀ (δ : ℝ) (hδ : 0 < δ),
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε < δ →
        ∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
          (∀ᶠ m : ℕ in atTop, 0 < μ m) →
          (∀ᶠ m : ℕ in atTop, (k m : ℝ) ^ 2 / (m : ℝ) ≤ (m : ℝ) ^ (-δ)) →
          (∀ᶠ m : ℕ in atTop, μ m ≤ C * (Real.log (m : ℝ)) ^ ((1 - ε) / 2)) →
          ∃ B : ℝ, 0 < B ∧
            ∀ᶠ m : ℕ in atTop,
              LowDegreeSecondMomentBoundedAt m (k m) (μ m) (lowDegree ε m) B := by
  /- @proof-region region.target-node.session.2924ec008f5c8c14 begin -/
  intro δ hδ
  let C : ℝ := δ / Real.sqrt (8 * Real.exp 1)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro ε hε hεδ k μ hμ hsparse hμbound
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hμ, hsparse, hμbound] with m hm2 hμpos hsp hmub
  rcases Nat.eq_zero_or_pos (k m) with hk0 | hkpos
  · rw [hk0]
    let D : ℕ := lowDegree ε m
    haveI : IsProbabilityMeasure (nullMeasure m) := by
      unfold nullMeasure
      infer_instance
    have hQ : mixtureMeasure m 0 (μ m) = nullMeasure m := by
      have hcond : ∀ π : Equiv.Perm (Fin m),
          conditionalMeasure m 0 (μ m) π = nullMeasure m := by
        intro π
        simp [conditionalMeasure, nullMeasure, cliqueEdges, cliqueVertices]
      calc
        mixtureMeasure m 0 (μ m)
            = (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ •
                (Fintype.card (Equiv.Perm (Fin m)) • nullMeasure m) := by
              simp [mixtureMeasure, hcond]
        _ = nullMeasure m := by
              have hcard0 : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ 0 := by
                exact_mod_cast Fintype.card_ne_zero
              have hcardtop : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ ⊤ :=
                ENNReal.natCast_ne_top _
              rw [← Nat.cast_smul_eq_nsmul ENNReal]
              rw [smul_smul, ENNReal.inv_mul_cancel hcard0 hcardtop, one_smul]
    have hL_ae : likelihoodRatio m 0 (μ m) =ᵐ[nullMeasure m]
        fun _ => (1 : ℝ) := by
      have hrn := Measure.rnDeriv_self (nullMeasure m)
      filter_upwards [hrn] with y hy
      simp [likelihoodRatio, hQ, hy]
    have h1_poly : IsPolynomialDegreeLE m D
        (fun _ : Edge m → ℝ => (1 : ℝ)) := by
      refine ⟨1, ?_, ?_⟩
      · simp
      · funext y
        simp
    have h1_mem : MemLp (fun _ : Edge m → ℝ => (1 : ℝ))
        (2 : ENNReal) (nullMeasure m) := by
      exact memLp_const (1 : ℝ)
    have hL_mem : MemLp (likelihoodRatio m 0 (μ m)) (2 : ENNReal)
        (nullMeasure m) := by
      exact (memLp_congr_ae hL_ae).mpr h1_mem
    have hdiff_ae : (fun y => likelihoodRatio m 0 (μ m) y - (1 : ℝ))
        =ᵐ[nullMeasure m] fun _ => (0 : ℝ) := by
      filter_upwards [hL_ae] with y hy
      simp [hy]
    have hdiff_mem : MemLp
        (fun y => likelihoodRatio m 0 (μ m) y - (1 : ℝ))
        (2 : ENNReal) (nullMeasure m) := by
      exact (memLp_congr_ae hdiff_ae).mpr (memLp_const (0 : ℝ))
    have horth : ∀ h : (Edge m → ℝ) → ℝ,
        IsPolynomialDegreeLE m D h →
        MemLp h (2 : ENNReal) (nullMeasure m) →
          ∫ y, (likelihoodRatio m 0 (μ m) y - (1 : ℝ)) * h y
            ∂(nullMeasure m) = 0 := by
      intro h hhpoly hhmem
      have hzero_ae : (fun y => (likelihoodRatio m 0 (μ m) y - (1 : ℝ)) * h y)
          =ᵐ[nullMeasure m] fun _ => (0 : ℝ) := by
        filter_upwards [hdiff_ae] with y hy
        simp [hy]
      calc
        ∫ y, (likelihoodRatio m 0 (μ m) y - (1 : ℝ)) * h y ∂(nullMeasure m)
            = ∫ _ : Edge m → ℝ, (0 : ℝ) ∂(nullMeasure m) :=
              MeasureTheory.integral_congr_ae hzero_ae
        _ = 0 := by simp
    have hproj : IsOrthogonalPolynomialProjection m 0 (μ m) D
        (fun _ : Edge m → ℝ => (1 : ℝ)) := by
      exact ⟨h1_poly, h1_mem, hL_mem, hdiff_mem, horth⟩
    have hint : ∫ y : Edge m → ℝ, ((fun _ : Edge m → ℝ => (1 : ℝ)) y) ^ 2
        ∂(nullMeasure m) = 1 := by
      simp
    exact ⟨fun _ : Edge m → ℝ => (1 : ℝ), hproj, by rw [hint]; norm_num⟩
  · let L : ℝ := Real.log (m : ℝ)
    let D : ℕ := lowDegree ε m
    have hmreal : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (show 0 < m by omega)
    have hmreal_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hLpos : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by linarith)
    have hkm_lt : k m < m := by
      by_contra hnot
      have hge : m ≤ k m := Nat.le_of_not_gt hnot
      have hkreal : (m : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hge
      have hk_nonneg : (0 : ℝ) ≤ (k m : ℝ) := by positivity
      have hsq : (m : ℝ) ^ 2 ≤ (k m : ℝ) ^ 2 := by nlinarith
      have hdiv : (m : ℝ) ≤ (k m : ℝ) ^ 2 / (m : ℝ) := by
        rw [le_div_iff₀ hmreal]
        nlinarith
      have hm_pow_lt_one : (m : ℝ) ^ (-δ) < 1 := by
        have hlog_lt : Real.log ((m : ℝ) ^ (-δ)) < Real.log (1 : ℝ) := by
          rw [Real.log_rpow hmreal, Real.log_one]
          nlinarith
        rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hmreal _) zero_lt_one]
        exact hlog_lt
      linarith
    have hk_le_m : k m ≤ m := by omega
    have hkreal_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkpos
    have hk2pos : (0 : ℝ) < (k m : ℝ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hkreal_pos)
    obtain ⟨g, hg⟩ := projection_existence_53adf4cc m (k m) D (μ m) hm2
    have hg_bound : ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) ≤
        1 + ∑ d ∈ Finset.Icc 1 D,
          ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
            (((d : ℝ) /
              Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)) := by
      exact squared_norm_overlap_binomial_bound_4cc625ae m hm2 (k m) hkpos hk_le_m
        (μ m) hμpos D g hg
    have hD_bound : (D : ℝ) ≤ L ^ (1 + ε) := by
      dsimp [D, lowDegree]
      exact Nat.floor_le (Real.rpow_nonneg (le_of_lt hLpos) _)
    have hterm_le : ∀ d ∈ Finset.Icc 1 D,
        ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
          (((d : ℝ) /
            Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d))
        ≤ (1 / 2 : ℝ) ^ d := by
      intro d hd
      have hd_nat : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
      have hdreal_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_nat
      have hdreal_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_nat
      have hd_le : (d : ℝ) ≤ L ^ (1 + ε) := le_trans (by exact_mod_cast hdD) hD_bound
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ δ :=
        Real.rpow_pos_of_pos hmreal _
      have hm_invpow_mul : (m : ℝ) ^ (-δ) * (m : ℝ) ^ δ = 1 := by
        rw [← Real.rpow_add hmreal]
        simp
      have hmul1 : ((k m : ℝ) ^ 2 / (m : ℝ)) * (m : ℝ) ^ δ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hsp (le_of_lt hm_pow_pos)
        simpa [hm_invpow_mul] using this
      have hmul1' : ((k m : ℝ) ^ 2 * (m : ℝ) ^ δ) / (m : ℝ) ≤ 1 := by
        simpa [div_mul_eq_mul_div] using hmul1
      have hmul2 : (k m : ℝ) ^ 2 * (m : ℝ) ^ δ ≤ (m : ℝ) := by
        have := (div_le_iff₀ hmreal).mp hmul1'
        nlinarith
      have harg_ge : (m : ℝ) ^ δ ≤
          (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by
        rw [le_div_iff₀ hk2pos]
        have hm_le_d : (m : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := by nlinarith
        nlinarith
      have hlog_den_pos : 0 < Real.log
          (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2) := by
        have harg_one : (1 : ℝ) < 1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by
          have hpos : 0 < (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by positivity
          linarith
        exact Real.log_pos harg_one
      have hlog_ge : δ * L ≤ Real.log
          (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2) := by
        have harg_one : (1 : ℝ) ≤ 1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by
          have hpos : 0 ≤ (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by positivity
          linarith
        have hfrac_le : (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2
            ≤ 1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := by
          calc
            (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2
                ≤ (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 + 1 :=
                  le_add_of_nonneg_right zero_le_one
            _ = 1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2 := add_comm _ _
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hmreal δ)
          (le_trans harg_ge hfrac_le)
        rwa [Real.log_rpow hmreal] at h1
      have hdeltaL_pos : 0 < δ * L := mul_pos hδ hLpos
      have hratio_nonneg : 0 ≤ (d : ℝ) / Real.log
          (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2) := by positivity
      have hratio_le :
          (d : ℝ) / Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)
            ≤ (d : ℝ) / (δ * L) := by
        rw [div_le_div_iff₀ hlog_den_pos hdeltaL_pos]
        nlinarith
      have hpow_ratio_le :
          ((d : ℝ) / Real.log
            (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)
          ≤ ((d : ℝ) / (δ * L)) ^ (2 * d) := by
        exact pow_le_pow_left₀ hratio_nonneg hratio_le (2 * d)
      have hfact : ((d : ℝ) / Real.exp 1) ^ d ≤ (Nat.factorial d : ℝ) := by
        have hs := Stirling.le_factorial_stirling d
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (d : ℝ)) := by
          apply Real.one_le_sqrt.mpr
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          calc
            (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (2 * Real.pi) * (d : ℝ) := by
              exact mul_le_mul h2pi hdreal_ge1 zero_le_one (by positivity)
            _ = 2 * Real.pi * (d : ℝ) := by ring
        have hpow_nonneg : 0 ≤ ((d : ℝ) / Real.exp 1) ^ d := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsqrt_ge1 hpow_nonneg
        nlinarith
      have hfactpos : (0 : ℝ) < (Nat.factorial d : ℝ) := by
        exact_mod_cast Nat.factorial_pos d
      have hbase_pos : (0 : ℝ) < (d : ℝ) / Real.exp 1 := by positivity
      have hinv_fact : ((Nat.factorial d : ℝ)⁻¹) ≤ (Real.exp 1 / (d : ℝ)) ^ d := by
        have hrew : (Real.exp 1 / (d : ℝ)) = ((d : ℝ) / Real.exp 1)⁻¹ := by
          field_simp [ne_of_gt hdreal_pos]
        rw [hrew, inv_pow]
        exact (inv_le_inv₀ hfactpos (pow_pos hbase_pos d)).mpr hfact
      let A : ℝ := (2 : ℝ) ^ d * (μ m) ^ (2 * d)
      have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
      have hfactinv_nonneg : 0 ≤ (Nat.factorial d : ℝ)⁻¹ := by positivity
      have hterm_eq :
          ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
            (((d : ℝ) / Real.log
              (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d))
          = A * (Nat.factorial d : ℝ)⁻¹ *
            (((d : ℝ) / Real.log
              (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)) := by
        dsimp [A]
        rw [div_eq_mul_inv]
      have hterm_aux1 :
          A * (Nat.factorial d : ℝ)⁻¹ *
            (((d : ℝ) / Real.log
              (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d))
          ≤ A * (Nat.factorial d : ℝ)⁻¹ * ((d : ℝ) / (δ * L)) ^ (2 * d) := by
        exact mul_le_mul_of_nonneg_left hpow_ratio_le
          (mul_nonneg hA_nonneg hfactinv_nonneg)
      have hterm_aux3 :
          A * (Nat.factorial d : ℝ)⁻¹ * ((d : ℝ) / (δ * L)) ^ (2 * d)
          ≤ A * (Real.exp 1 / (d : ℝ)) ^ d * ((d : ℝ) / (δ * L)) ^ (2 * d) := by
        have hrhs_nonneg : 0 ≤ ((d : ℝ) / (δ * L)) ^ (2 * d) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hinv_fact hA_nonneg
        exact mul_le_mul_of_nonneg_right hmul hrhs_nonneg
      have hpow_eq :
          A * (Real.exp 1 / (d : ℝ)) ^ d * ((d : ℝ) / (δ * L)) ^ (2 * d)
          = (2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ) / (δ ^ 2 * L ^ 2)) ^ d := by
        dsimp [A]
        have h2mu : (2 : ℝ) ^ d * (μ m) ^ (2 * d) =
            (2 * (μ m) ^ 2) ^ d := by
          have hmu_pow : (μ m) ^ (2 * d) = ((μ m) ^ 2) ^ d := by rw [pow_mul]
          rw [hmu_pow, ← mul_pow]
        have hd_pow : ((d : ℝ) / (δ * L)) ^ (2 * d) =
            (((d : ℝ) / (δ * L)) ^ 2) ^ d := by rw [pow_mul]
        rw [h2mu, hd_pow, ← mul_pow, ← mul_pow]
        congr 1
        field_simp [ne_of_gt hdreal_pos, ne_of_gt hdeltaL_pos]
      have hμ2_bound : (μ m) ^ 2 ≤ C ^ 2 * L ^ (1 - ε) := by
        have hsq := pow_le_pow_left₀ (le_of_lt hμpos) hmub 2
        have hLa_sq : (L ^ ((1 - ε) / 2)) ^ 2 = L ^ (1 - ε) := by
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul (le_of_lt hLpos)]
          norm_num
        calc
          (μ m) ^ 2 ≤ (C * L ^ ((1 - ε) / 2)) ^ 2 := hsq
          _ = C ^ 2 * (L ^ ((1 - ε) / 2)) ^ 2 := by rw [mul_pow]
          _ = C ^ 2 * L ^ (1 - ε) := by rw [hLa_sq]
      have hμd_bound : (μ m) ^ 2 * (d : ℝ) ≤ C ^ 2 * L ^ 2 := by
        have hmult := mul_le_mul hμ2_bound hd_le (le_of_lt hdreal_pos)
          (mul_nonneg (sq_nonneg C) (Real.rpow_nonneg (le_of_lt hLpos) _))
        have hLmul : L ^ (1 - ε) * L ^ (1 + ε) = L ^ 2 := by
          rw [← Real.rpow_add hLpos, show (1 - ε) + (1 + ε) = 2 by ring]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc
          (μ m) ^ 2 * (d : ℝ) ≤ (C ^ 2 * L ^ (1 - ε)) * L ^ (1 + ε) := hmult
          _ = C ^ 2 * L ^ 2 := by rw [mul_assoc, hLmul]
      have hC_alg : 2 * Real.exp 1 * C ^ 2 / δ ^ 2 = 1 / 4 := by
        dsimp [C]
        have hsqrt_pos : 0 < Real.sqrt (8 * Real.exp 1) :=
          Real.sqrt_pos.mpr (by positivity)
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hδ]
        ring
      have hC_alg' : 2 * Real.exp 1 * C ^ 2 = δ ^ 2 / 4 := by
        have hδ2ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hδ)
        field_simp [hδ2ne] at hC_alg ⊢
        linarith
      have hden_pos : 0 < δ ^ 2 * L ^ 2 :=
        mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hLpos)
      have hnum_le : 2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ)
          ≤ 2 * Real.exp 1 * C ^ 2 * L ^ 2 := by
        have := mul_le_mul_of_nonneg_left hμd_bound
          (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
        nlinarith
      have hq_le : 2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ) / (δ ^ 2 * L ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden_pos]
        calc
          2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ) ≤
              2 * Real.exp 1 * C ^ 2 * L ^ 2 := hnum_le
          _ = δ ^ 2 * L ^ 2 / 4 := by rw [hC_alg']; ring
          _ ≤ (1 / 2) * (δ ^ 2 * L ^ 2) := by nlinarith [hden_pos]
      have hbase_nonneg : 0 ≤ 2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ) /
          (δ ^ 2 * L ^ 2) := by positivity
      calc
        ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
          (((d : ℝ) / Real.log
            (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d))
            = A * (Nat.factorial d : ℝ)⁻¹ *
              (((d : ℝ) / Real.log
                (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)) := hterm_eq
        _ ≤ A * (Nat.factorial d : ℝ)⁻¹ * ((d : ℝ) / (δ * L)) ^ (2 * d) := hterm_aux1
        _ ≤ A * (Real.exp 1 / (d : ℝ)) ^ d * ((d : ℝ) / (δ * L)) ^ (2 * d) :=
              hterm_aux3
        _ = (2 * Real.exp 1 * (μ m) ^ 2 * (d : ℝ) / (δ ^ 2 * L ^ 2)) ^ d := hpow_eq
        _ ≤ (1 / 2 : ℝ) ^ d :=
              pow_le_pow_left₀ hbase_nonneg hq_le d
    have hsum_le : (∑ d ∈ Finset.Icc 1 D,
        ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
          (((d : ℝ) /
            Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)))
        ≤ ∑ d ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ d := by
      have hsubset : Finset.Icc 1 D ⊆ Finset.range (D + 1) := by
        intro x hx
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2
      have hsumIcc : (∑ d ∈ Finset.Icc 1 D,
          ((2 : ℝ) ^ d * (μ m) ^ (2 * d) / (Nat.factorial d : ℝ)) *
            (((d : ℝ) /
              Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k m : ℝ) ^ 2)) ^ (2 * d)))
          ≤ ∑ d ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ d := by
        exact Finset.sum_le_sum hterm_le
      calc
        _ ≤ ∑ d ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ d := hsumIcc
        _ ≤ ∑ d ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ d := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (by intro x hx hxnot; positivity)
    have hgeom := sum_geometric_two_le (D + 1)
    have hintegral_le : ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) ≤ 3 := by
      linarith
    exact ⟨g, hg, hintegral_le⟩
  /- @proof-region region.target-node.session.2924ec008f5c8c14 end -/

end Statlib.Imported

