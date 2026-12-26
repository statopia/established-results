import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_1363848797_fb4f1a98_5ca581c5
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_3020263270_cb3075d9_22e6809e
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sizewise_skew_noise_norm_summable_a09698f0 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : (n : ℕ) → SkewSpikeNoiseIndexAt n → Ω → ℝ)
    (hMeasurable : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), Measurable (eps n p))
    (hIndependent : ∀ n : ℕ, iIndepFun (eps n) μ)
    (hIdentical : ∀ (n m : ℕ) (p : SkewSpikeNoiseIndexAt n)
      (q : SkewSpikeNoiseIndexAt m), IdentDistrib (eps n p) (eps m q) μ μ)
    (hMean : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), (∫ ω, eps n p ω ∂μ) = 0)
    (hVariance : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), variance (eps n p) μ = 1)
    (hMoments : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n) (k : ℕ),
      Integrable (fun ω : Ω => |eps n p ω| ^ k) μ)
    (η : ℝ) (hη : 0 < η),
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      fun a b => Complex.I * (skewSpikeNoiseAt n (eps n) ω a b : ℂ) /
        (Real.sqrt (n : ℝ) : ℂ)
    (∑' n : ℕ, μ {ω : Ω | 2 + η < ‖W (n + 2) ω‖}) < ⊤ := by
  /- @proof-region region.target-node.session.7ae7916a5c5c4ebf begin -/
  classical
  intro Ω mΩ μ hμ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments η hη
  dsimp only
  let p₂ : SkewSpikeNoiseIndexAt 2 := ⟨(0, 1), by decide⟩
  let M : ℝ := ∫ ω, |eps 2 p₂ ω| ^ (32 : ℕ) ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  let W (m : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
    fun a b => Complex.I * (skewSpikeNoiseAt m (eps m) ω a b : ℂ) / (Real.sqrt (m : ℝ) : ℂ)
  change (∑' n : ℕ, μ {ω | 2 + η < ‖W (n + 2) ω‖}) < ⊤
  have hedge : Tendsto (fun n : ℕ => μ {ω | 2 + η/2 < ‖W (n+2) ω‖}) atTop (𝓝 0) :=
    sizewise_skew_noise_edge_tail_tendsto_zero_fb4f1a98 μ eps hMeasurable hIndependent
      hIdentical hMean hVariance hMoments (η/2) (by positivity)
  let B (n : ℕ) : ℝ := ((n+2 : ℕ) : ℝ) ^ (1/8 : ℝ)
  have hB (n : ℕ) : 0 < B n := by dsimp [B]; positivity
  let clip (n : ℕ) (x : ℝ) := max (-B n) (min (B n) x)
  have hc (n : ℕ) : Measurable (clip n) := by dsimp [clip]; fun_prop
  let U (n : ℕ) (p : SkewSpikeNoiseIndexAt (n+2)) : Ω → ℝ := clip n ∘ eps (n+2) p
  have hUmeas (n : ℕ) (p : SkewSpikeNoiseIndexAt (n+2)) : Measurable (U n p) :=
    (hc n).comp (hMeasurable _ _)
  have hUindep (n : ℕ) : iIndepFun (U n) μ :=
    (hIndependent _).comp (fun _ => clip n) (fun _ => hc n)
  have hUbound (n : ℕ) (p : SkewSpikeNoiseIndexAt (n+2)) (ω : Ω) : |U n p ω| ≤ B n := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith [hB n]) (min_le_left _ _)⟩
  let E (n : ℕ) : Set Ω := ⋃ p : SkewSpikeNoiseIndexAt (n+2), {ω | B n < |eps (n+2) p ω|}
  have hUnchanged (n : ℕ) (ω : Ω) (hω : ω ∉ E n) : (fun p => U n p ω) = (fun p => eps (n+2) p ω) := by
    funext p
    have hp : |eps (n+2) p ω| ≤ B n := le_of_not_gt (fun hp => hω (Set.mem_iUnion.mpr ⟨p, hp⟩))
    obtain ⟨hl, hr⟩ := abs_le.mp hp
    simp [U, clip, min_eq_right hr, max_eq_right hl]
  have hsingle (n : ℕ) (p : SkewSpikeNoiseIndexAt (n+2)) :
      μ {ω | B n < |eps (n+2) p ω|} ≤ ENNReal.ofReal (M / B n ^ 32) := by
    let f : Ω → ℝ := fun ω => |eps (n+2) p ω| ^ (32 : ℕ)
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hfi : Integrable f μ := hMoments _ _ _
    have hfm : (∫ ω, f ω ∂μ) = M :=
      ((hIdentical (n+2) 2 p p₂).comp (u := fun x : ℝ => |x| ^ (32 : ℕ)) (by fun_prop)).integral_eq
    have hs : {ω | B n < |eps (n+2) p ω|} ⊆ {ω | ENNReal.ofReal (B n ^ (32 : ℕ)) ≤ ENNReal.ofReal (f ω)} := by
      intro ω hω
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (hB n).le (le_of_lt hω) _
    have hp : 0 < B n ^ (32 : ℕ) := pow_pos (hB n) _
    rw [ENNReal.ofReal_div_of_pos hp, ENNReal.le_div_iff_mul_le (Or.inl (by simp [hp])) (Or.inl (by simp))]
    rw [mul_comm, ← hfm, ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun _ => pow_nonneg (abs_nonneg _) _))]
    exact (mul_le_mul_left' (measure_mono hs) _).trans (mul_meas_ge_le_lintegral (by fun_prop) _)
  have hBpow (n : ℕ) : B n ^ (32 : ℕ) = ((n+2 : ℕ) : ℝ) ^ (4 : ℕ) := by
    dsimp [B]
    have hn : 0 ≤ ((n+2 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast (n := 32), ← Real.rpow_mul hn]
    norm_num [Real.rpow_natCast]
  have hE (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (M * ((n+2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have hcard : Fintype.card (SkewSpikeNoiseIndexAt (n+2)) ≤ (n+2)*(n+2) := by
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective
        (fun p : SkewSpikeNoiseIndexAt (n+2) => p.val) Subtype.val_injective
    calc
      μ (E n) ≤ ∑' p : SkewSpikeNoiseIndexAt (n+2), μ {ω | B n < |eps (n+2) p ω|} := measure_iUnion_le _
      _ ≤ ∑ p : SkewSpikeNoiseIndexAt (n+2), ENNReal.ofReal (M / B n ^ 32) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum (fun p _ => hsingle n p)
      _ ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * ((n+2 : ℕ) : ℝ) * (M / B n ^ 32)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_right'
        exact_mod_cast hcard
      _ = _ := by
        rw [hBpow]
        congr 1
        have hn : 0 < ((n+2 : ℕ) : ℝ) := by positivity
        have hp : (((n+2 : ℕ) : ℝ) ^ (-2 : ℝ)) = (((n+2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [show (-2 : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]
        rw [hp]
        field_simp
  have hseries (K s : ℝ) (hK : 0 ≤ K) (hs : s < -1) :
      (∑' n : ℕ, ENNReal.ofReal (K * ((n+2 : ℕ) : ℝ) ^ s)) < ⊤ := by
    have h : Summable (fun n : ℕ => K * ((n+2 : ℕ) : ℝ) ^ s) :=
      (summable_nat_add_iff 2).mpr (((Real.summable_nat_rpow (p := s)).mpr hs).mul_left K)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK (by positivity)) h]
    simp
  have hElim : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    exact ((ENNReal.tsum_le_tsum hE).trans_lt (hseries M (-2) hM (by norm_num))).ne
  let A (n : ℕ) : (SkewSpikeNoiseIndexAt (n+2) → ℝ) →ₗ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
    { toFun := fun u a b => Complex.I * (skewSpikeNoiseAt (n+2) (fun p (_ : Unit) => u p) () a b : ℂ) /
        (Real.sqrt ((n+2 : ℕ) : ℝ) : ℂ)
      map_add' := by
        intro u v
        ext a b : 1
        simp only [skewSpikeNoiseAt]
        by_cases hab : a < b <;> by_cases hba : b < a <;>
          simp [hab, hba, skewSpikeNoiseAt] <;> ring
      map_smul' := by
        intro c u
        ext a b : 1
        simp only [skewSpikeNoiseAt]
        by_cases hab : a < b <;> by_cases hba : b < a <;>
          simp [hab, hba, skewSpikeNoiseAt, Algebra.smul_def] <;> ring }
  let F (n : ℕ) (u : SkewSpikeNoiseIndexAt (n+2) → ℝ) := ‖A n u‖
  have hFcont (n : ℕ) : Continuous (F n) := (A n).continuous_of_finiteDimensional.norm
  have hW (n : ℕ) (ω : Ω) : F n (fun p => eps (n+2) p ω) = ‖W (n+2) ω‖ := rfl
  have hfrob (n : ℕ) (D : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
      ‖D‖ ^ 2 ≤ ∑ a, ∑ b, ‖D a b‖ ^ 2 := by
    let S : ℝ := ∑ a, ∑ b, ‖D a b‖ ^ 2
    have hS : 0 ≤ S := by dsimp [S]; positivity
    change ‖D‖ ^ 2 ≤ S
    suffices h : ‖D‖ ≤ Real.sqrt S by
      calc
        ‖D‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
        _ = S := Real.sq_sqrt hS
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    change ‖Matrix.toEuclideanLin D v‖ ≤ Real.sqrt S * ‖v‖
    have hrow (a : Fin (n+2)) : ‖(D.mulVec v.ofLp) a‖ ^ 2 ≤ (∑ b, ‖D a b‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq v]
      change ‖∑ b, D a b * v.ofLp b‖ ^ 2 ≤ _
      calc
        _ ≤ (∑ b, ‖D a b * v.ofLp b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
        _ ≤ _ := by simpa only [norm_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖D a b‖) (fun b => ‖v.ofLp b‖)
    have hh : ‖Matrix.toEuclideanLin D v‖ ^ 2 ≤ (Real.sqrt S * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (Matrix.toEuclideanLin D v), Matrix.toEuclideanLin_apply, mul_pow, Real.sq_sqrt hS]
      calc
        _ ≤ ∑ a, (∑ b, ‖D a b‖ ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum (fun a _ => hrow a)
        _ = _ := by rw [Finset.sum_mul]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin D v), mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)]
  have hFn (n : ℕ) (u : SkewSpikeNoiseIndexAt (n+2) → ℝ) :
      F n u ^ 2 ≤ (2 / ((n+2 : ℕ) : ℝ)) * ∑ p, u p ^ 2 := by
    let r : ℝ := ((n+2 : ℕ) : ℝ)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    let up (a b : Fin (n+2)) : ℝ := if h : a < b then (u ⟨(a,b), h⟩)^2 else 0
    have he (a b : Fin (n+2)) : ‖A n u a b‖ ^ 2 = (up a b + up b a) / r := by
      change ‖Complex.I * (skewSpikeNoiseAt (n+2) (fun p (_ : Unit) => u p) () a b : ℂ) /
        (Real.sqrt r : ℂ)‖ ^ 2 = _
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, div_pow, abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr, sq_abs]
      by_cases hab : a < b
      · simp [up, skewSpikeNoiseAt, hab, not_lt_of_gt hab]
      · by_cases hba : b < a <;> simp [up, skewSpikeNoiseAt, hab, hba]
    have hu : (∑ a, ∑ b, up a b) = ∑ p, u p ^ 2 := by
      rw [← Fintype.sum_prod_type (fun x => up x.1 x.2)]
      let s : Finset (Fin (n+2) × Fin (n+2)) := Finset.univ.filter (fun x => x.1 < x.2)
      have hs : ∀ x, x ∈ s ↔ x.1 < x.2 := by intro x; simp [s]
      rw [← Finset.sum_subset (show s ⊆ Finset.univ from Finset.subset_univ s)
        (fun x _ hx => dif_neg (fun h => hx ((hs x).mpr h))), Finset.sum_subtype s hs]
      exact Finset.sum_congr rfl (fun x _ => dif_pos x.property)
    calc
      F n u ^ 2 ≤ ∑ a, ∑ b, ‖A n u a b‖ ^ 2 := hfrob _ _
      _ = (2 / r) * ∑ p, u p ^ 2 := by
        simp only [he, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Finset.sum_comm (f := fun a b => up b a), hu]
        ring
  let Q (n : ℕ) : Set (SkewSpikeNoiseIndexAt (n+2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B n) (B n))
  let C (n : ℕ) : ℝ := 8 * B n ^ 2 / ((n+2 : ℕ) : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := by dsimp [C]; positivity
  have hFbound (n : ℕ) : Bornology.IsBounded (F n '' Q n) :=
    ((isCompact_univ_pi (fun _ => isCompact_Icc)).image (hFcont n)).isBounded
  have hreplace (n : ℕ) :
      letI : DecidableEq (SkewSpikeNoiseIndexAt (n+2)) := Classical.decEq _
      ∀ (u v : SkewSpikeNoiseIndexAt (n+2) → ℝ), u ∈ Q n → v ∈ Q n →
      (∑ j, (max (F n u - F n (Function.update u j (v j))) 0)^2) ≤ C n := by
    intro u v hu hv
    letI : DecidableEq (SkewSpikeNoiseIndexAt (n+2)) := Classical.decEq _
    by_cases hzero : A n u = 0
    · simpa [F, hzero, max_eq_right (neg_nonpos.mpr (norm_nonneg _))] using hC n
    obtain ⟨g, hg, hgu⟩ := exists_dual_vector ℝ (A n u) hzero
    have hgLe (z : SkewSpikeNoiseIndexAt (n+2) → ℝ) : |g (A n z)| ≤ F n z := by
      simpa only [hg, one_mul, Real.norm_eq_abs, F] using g.le_opNorm (A n z)
    let e (j k : SkewSpikeNoiseIndexAt (n+2)) : ℝ := if k = j then 1 else 0
    let c (j : SkewSpikeNoiseIndexAt (n+2)) : ℝ := g (A n (e j))
    have hcoeff : g (A n c) = ∑ j, c j ^ 2 := by
      have hc' : c = ∑ j, c j • e j := by
        funext k
        simp [e, Finset.sum_ite, eq_comm (a := k)]
      calc
        g (A n c) = g (A n (∑ j, c j • e j)) := congrArg (fun z => g (A n z)) hc'
        _ = _ := by simp [map_sum, map_smul, c, pow_two]
    have hs : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (c j))
    have hcc : (∑ j, c j ^ 2) ≤ 2 / ((n+2 : ℕ) : ℝ) := by
      have h := (pow_le_pow_left₀ (abs_nonneg _) (hgLe c) 2).trans (hFn n c)
      rw [sq_abs, hcoeff] at h
      by_contra! hh
      have hpos : 0 < (∑ j, c j ^ 2) := lt_of_le_of_lt (by positivity) hh
      exact (not_lt_of_ge h) (by simpa only [pow_two] using mul_lt_mul_of_pos_right hh hpos)
    have hterm (j : SkewSpikeNoiseIndexAt (n+2)) :
        (max (F n u - F n (Function.update u j (v j))) 0)^2 ≤ (4 * B n ^ 2) * c j ^ 2 := by
      let z := Function.update u j (v j)
      have hz : u - z = (u j - v j) • e j := by
        funext k
        by_cases h : k = j
        · subst k; simp [z, e]
        · simp [z, e, h, Function.update_of_ne]
      have hlin : g (A n u) - g (A n z) = (u j - v j) * c j := by
        rw [← map_sub, ← map_sub, hz, map_smul, map_smul]
        rfl
      have habs : |u j - v j| ≤ 2 * B n := by
        have hj₁ : u j ∈ Set.Icc (-B n) (B n) := hu j (Set.mem_univ j)
        have hj₂ : v j ∈ Set.Icc (-B n) (B n) := hv j (Set.mem_univ j)
        exact abs_le.mpr ⟨by linarith [hj₁.1, hj₂.2], by linarith [hj₁.2, hj₂.1]⟩
      have hdiff : max (F n u - F n z) 0 ≤ (2 * B n) * |c j| := by
        apply max_le _ (by positivity)
        calc
          F n u - F n z ≤ g (A n u) - g (A n z) := by
            have hg' : g (A n u) = F n u := hgu
            rw [hg']
            linarith [(le_abs_self _).trans (hgLe z)]
          _ ≤ |(u j - v j) * c j| := hlin ▸ le_abs_self _
          _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      calc
        _ ≤ ((2 * B n) * |c j|)^2 := pow_le_pow_left₀ (le_max_right _ _) hdiff _
        _ = _ := by rw [mul_pow, sq_abs]; ring
    calc
      _ ≤ ∑ j, (4 * B n ^ 2) * c j ^ 2 := Finset.sum_le_sum (fun j _ => hterm j)
      _ = (4 * B n ^ 2) * ∑ j, c j ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hcc (show 0 ≤ 4 * B n ^ 2 by positivity)
        convert h using 1 <;> dsimp [C] <;> ring
  have hcompare (n : ℕ) (a : ℝ) :
      μ {ω | a < F n (fun p => U n p ω)} ≤ μ {ω | a < ‖W (n+2) ω‖} + μ (E n) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases he : ω ∈ E n
    · exact Or.inr he
    · exact Or.inl (by simpa only [Set.mem_setOf_eq, hUnchanged n ω he, hW] using hω)
  have hcompBack (n : ℕ) (a : ℝ) :
      μ {ω | a < ‖W (n+2) ω‖} ≤ μ {ω | a < F n (fun p => U n p ω)} + μ (E n) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases he : ω ∈ E n
    · exact Or.inr he
    · exact Or.inl (by simpa only [Set.mem_setOf_eq, hUnchanged n ω he, hW] using hω)
  have hsumlim : Tendsto (fun n => μ {ω | 2 + η / 2 < ‖W (n+2) ω‖} + μ (E n)) atTop (𝓝 0) := by
    simpa only [zero_add] using hedge.add hElim
  have hhalf : ∀ᶠ n in atTop, μ {ω | 2 + η / 2 < F n (fun p => U n p ω)} ≤ (1 : ENNReal) / 2 := by
    have h := (tendsto_order.mp hsumlim).2 ((1 : ENNReal) / 2) (ENNReal.div_pos (by simp) (by simp))
    filter_upwards [h] with n hn
    exact (hcompare n _).trans hn.le
  let K : ℝ := 1024 / (η / 2)^4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hscale (n : ℕ) : 16 * C n ^ 2 / (η / 2)^4 = K * ((n+2 : ℕ) : ℝ) ^ (-(3/2) : ℝ) := by
    let r : ℝ := ((n+2 : ℕ) : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    have hp : (B n ^ 2)^2 = r ^ (1/2 : ℝ) := by
      change ((r ^ (1/8 : ℝ)) ^ (2 : ℕ)) ^ (2 : ℕ) = _
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hr.le]
      norm_num
    have hr' : r ^ (-(3/2) : ℝ) = r ^ (1/2 : ℝ) / r ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
      norm_num
    change 16 * (8 * B n ^ 2 / r)^2 / (η / 2)^4 = (1024 / (η / 2)^4) * r ^ (-(3/2) : ℝ)
    rw [div_pow, mul_pow, hp, hr']
    ring
  have htail : ∀ᶠ n in atTop, μ {ω | 2 + η < ‖W (n+2) ω‖} ≤
      ENNReal.ofReal (K * ((n+2 : ℕ) : ℝ) ^ (-(3/2) : ℝ)) + ENNReal.ofReal (M * ((n+2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    filter_upwards [hhalf] with n hn
    have ht : 0 < η / 2 := half_pos hη
    have h : μ {ω | 2 + η / 2 + η / 2 < F n (fun p => U n p ω)} ≤
        ENNReal.ofReal (16 * C n ^ 2 / (η / 2)^4) := by
      refine bounded_independent_replacement_fourth_tail_cb3075d9 μ (U n) (hUmeas n) (hUindep n)
        (B n) (hB n).le (hUbound n) (F n) (hFcont n).measurable (hFbound n)
        (C n) (hC n) ?_ (2 + η / 2) hn (η / 2) ht
      dsimp only
      intro u v hu hv
      exact hreplace n u v hu hv
    rw [hscale, show 2 + η / 2 + η / 2 = 2 + η by ring] at h
    exact (hcompBack n _).trans (add_le_add h (hE n))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let a (n : ℕ) := μ {ω | 2 + η < ‖W (n+2) ω‖}
  let b (n : ℕ) := ENNReal.ofReal (K * ((n+2 : ℕ) : ℝ) ^ (-(3/2) : ℝ)) +
    ENNReal.ofReal (M * ((n+2 : ℕ) : ℝ) ^ (-2 : ℝ))
  let c (n : ℕ) : ENNReal := if n < N then 1 else 0
  have hab (n : ℕ) : a n ≤ c n + b n := by
    by_cases hn : n < N
    · have h₁ : a n ≤ 1 := by
        change μ _ ≤ 1
        calc
          μ _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact h₁.trans (by simp [c, hn])
    · simpa only [c, if_neg hn, zero_add] using hN n (Nat.le_of_not_gt hn)
  have hc' : (∑' n, c n) < ⊤ := by
    have hzero : ∀ n ∉ Finset.range N, c n = 0 := by
      intro n hn
      simpa [c] using hn
    rw [tsum_eq_sum hzero]
    exact ENNReal.sum_lt_top.mpr (by intro n hn; by_cases h : n < N <;> simp [c, h])
  have hb : (∑' n, b n) < ⊤ := by
    dsimp only [b]
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hseries K _ hK (by norm_num), hseries M _ hM (by norm_num)⟩
  change (∑' n, a n) < ⊤
  calc
    _ ≤ ∑' n, (c n + b n) := ENNReal.tsum_le_tsum hab
    _ < ⊤ := by rw [ENNReal.tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hc', hb⟩
  /- @proof-region region.target-node.session.7ae7916a5c5c4ebf end -/

end Statlib.Imported

