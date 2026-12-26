import Statlib.RandomMatrix.MeasuresAreProbability
import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_2729479922_4afeb4b3_829ed5a1
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae


open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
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
theorem local_law_finite_grid_f2628bf4 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ n : ℕ, 0 < n → ∀ ξ : Ω, (H n ξ).IsHermitian)
    (hMeasurable : ∀ n : ℕ, 0 < n → ∀ i j : Fin n,
      Measurable (fun ξ : Ω => H n ξ i j))
    (hIndependent : ∀ n : ℕ, 0 < n →
      iIndepFun (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (ξ : Ω) =>
        H n ξ p.1.1 p.1.2) μ)
    (hCentered : ∀ n : ℕ, 0 < n → ∀ i j : Fin n,
      i ≤ j → (∫ ξ, H n ξ i j ∂μ) = 0)
    (hProfile :
      let s (n : ℕ) (i j : Fin n) : ℝ := ∫ ξ, ‖H n ξ i j‖ ^ (2 : ℕ) ∂μ
      (∀ n : ℕ, 0 < n → ∀ i : Fin n, (∑ j : Fin n, s n i j) = 1) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ n : ℕ, 0 < n → ∀ i j : Fin n,
            c / (n : ℝ) ≤ s n i j ∧ s n i j ≤ C / (n : ℝ))
    (hMoments : ∀ p : ℕ, 0 < p → ∃ M : ℝ,
      ∀ n : ℕ, 0 < n → ∀ i j : Fin n,
        let f (ξ : Ω) : ℝ := ‖(Real.sqrt (n : ℝ) : ℂ) * H n ξ i j‖ ^ p
        Integrable f μ ∧ (∫ ξ, f ξ ∂μ) ≤ M)
    (v w : (n : ℕ) → EuclideanSpace ℂ (Fin n))
    (hv : ∀ n : ℕ, 0 < n → ‖v n‖ = 1)
    (hw : ∀ n : ℕ, 0 < n → ‖w n‖ = 1)
    (L : ℝ) (hL : 1 < L),
    let D (n : ℕ) : Set ℂ := {z : ℂ |
      |z.re| ≤ L ∧ (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ z.im ∧ z.im ≤ L}
    let msc (z : ℂ) : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹
      ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let R (n : ℕ) (ξ : Ω) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := (H n ξ - z • 1)⁻¹
    ∀ᵐ ξ ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → ∀ z : ℂ, z ∈ D n →
        ‖(∑ i : Fin n, star (w n i) * ((R n ξ z).mulVec (fun j : Fin n => v n j)) i) -
          msc z * (∑ i : Fin n, star (w n i) * v n i)‖ ≤ ε := by
  /- @proof-region region.target-node.session.cd46fe5b883504ef begin -/
  classical
  intro Ω _ μ _ H hHermitian hMeasurable hIndependent hCentered hProfile hMoments v w hv hw L hL
  intro D msc R
  have hnorm (n : ℕ) (hn : 0 < n) (i j : Fin n) :
      Integrable (fun ξ => H n ξ i j) μ := by
    obtain ⟨M, hM⟩ := hMoments 1 (by decide)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hscaled := (hM n hn i j).1
    have heq : (fun ξ : Ω => ‖(Real.sqrt (n : ℝ) : ℂ) * H n ξ i j‖ ^ (1 : ℕ)) =
        (fun ξ : Ω => Real.sqrt (n : ℝ) * ‖H n ξ i j‖) := by
      funext ξ
      rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [heq] at hscaled
    have h := hscaled.const_mul (Real.sqrt (n : ℝ))⁻¹
    have h' : Integrable (fun ξ => ‖H n ξ i j‖) μ := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] using h
    exact (integrable_norm_iff (hMeasurable n hn i j).aestronglyMeasurable).1 h'
  have hHerm (n : ℕ) : ∀ᵐ ξ ∂μ, (H n ξ).IsHermitian := by
    apply Eventually.of_forall
    intro ξ
    by_cases hn : 0 < n
    · exact hHermitian n hn ξ
    · have : n = 0 := by omega
      subst n
      ext i
      exact Fin.elim0 i
  have hMeas (n : ℕ) (i j : Fin n) : Measurable (fun ξ => H n ξ i j) :=
    hMeasurable n (Nat.zero_lt_of_lt i.isLt) i j
  have hInt (n : ℕ) (i j : Fin n) : Integrable (fun ξ => H n ξ i j) μ :=
    hnorm n (Nat.zero_lt_of_lt i.isLt) i j
  have hCent (n : ℕ) (i j : Fin n) (hij : i ≤ j) : (∫ ξ, H n ξ i j ∂μ) = 0 :=
    hCentered n (Nat.zero_lt_of_lt i.isLt) i j hij
  have hInd (n : ℕ) : iIndepFun
      (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (ξ : Ω) => H n ξ p.1.1 p.1.2) μ := by
    by_cases hn : 0 < n
    · exact hIndependent n hn
    · have : n = 0 := by omega
      subst n
      letI : IsEmpty {p : Fin 0 × Fin 0 // p.1 ≤ p.2} := ⟨fun p => Fin.elim0 p.1.1⟩
      exact iIndepFun.of_subsingleton
  obtain ⟨hRow, c, C, hc, hcC, hBounds⟩ := hProfile
  have hProf :
      let s (n : ℕ) (i j : Fin n) : ℝ := ∫ ξ, ‖H n ξ i j‖ ^ (2 : ℕ) ∂μ
      (∀ (n : ℕ) (i : Fin n), (∑ j : Fin n, s n i j) = 1) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (n : ℕ) (i j : Fin n),
        c / (n : ℝ) ≤ s n i j ∧ s n i j ≤ C / (n : ℝ) :=
    ⟨fun n i => hRow n (Nat.zero_lt_of_lt i.isLt) i, c, C, hc, hcC,
      fun n i j => hBounds n (Nat.zero_lt_of_lt i.isLt) i j⟩
  have hMom (p : ℕ) (hp : 0 < p) : ∃ M : ℝ, ∀ (n : ℕ) (i j : Fin n),
      let f (ξ : Ω) : ℝ := ‖(Real.sqrt (n : ℝ) : ℂ) * H n ξ i j‖ ^ p
      Integrable f μ ∧ (∫ ξ, f ξ ∂μ) ≤ M := by
    obtain ⟨M, hM⟩ := hMoments p hp
    exact ⟨M, fun n i j => hM n (Nat.zero_lt_of_lt i.isLt) i j⟩
  let θ : ℝ := (2 * L)⁻¹
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h : 1 < 2 * L := by linarith
    exact ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).2 h⟩
  have hlaw := ext_isotropic_local_semicircle_law_bloemendal_et_al_4e38c0b2
    μ H hHerm hMeas hInd hInt hCent hProf hMom θ hθ (1/8) 8 (by norm_num) (by norm_num)
  have hsc : (volume.withDensity (fun t : ℝ =>
        if t ∈ Set.Icc (-2 : ℝ) 2 then
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ))) else 0)) =
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
    unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    congr 1
    funext t
    unfold Statlib.RandomMatrix.Vocabulary.semicircleDensity
    split_ifs <;> simp_all [div_eq_mul_inv, mul_comm]
  rw [hsc] at hlaw
  letI := Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  let β (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  let err (n : ℕ) (ξ : Ω) (z : ℂ) : ℂ :=
    (∑ i : Fin n, star (w n i) * ((R n ξ z).mulVec (fun j : Fin n => v n j)) i) -
      msc z * (∑ i : Fin n, star (w n i) * v n i)
  have hgap (z : ℂ) (b : ℝ) (hb : 0 ≤ b) (hz : b ≤ z.im) (t : ℝ) :
      b ≤ ‖(t : ℂ) - z‖ := by
    have h := Complex.abs_im_le_norm ((t : ℂ) - z)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_nonneg (hb.trans hz)] at h
    exact hz.trans h
  have hmsc (z : ℂ) (b : ℝ) (hb : 0 < b) (hz : b ≤ z.im) : ‖msc z‖ ≤ b⁻¹ := by
    unfold msc
    apply (le_trans (norm_integral_le_of_norm_le_const (C := b⁻¹) _))
    · rw [probReal_univ, mul_one]
    · exact Eventually.of_forall fun t => by
        rw [norm_inv]
        exact inv_le_inv₀ (hb.trans_le (hgap z b hb.le hz t)) hb |>.2 (hgap z b hb.le hz t)
  have hβ (n : ℕ) (hn : 0 < n) : 0 < β n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  let rate (n : ℕ) : ℝ := 2 * (n : ℝ) ^ (-(1 : ℝ) / 4)
  have hpoint : ∀ᶠ n : ℕ in atTop, 0 < n → ∀ z ∈ D n,
      μ {ξ | rate n < ‖err n ξ z‖} ≤ ENNReal.ofReal ((n : ℝ) ^ (-8 : ℝ)) := by
    filter_upwards [hlaw] with n hnLaw hn z hz
    rcases hz with ⟨hzRe, hzlo, hzhi⟩
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hzpos : 0 < z.im := (hβ n hn).trans_le hzlo
    let Z : UpperHalfPlane := ⟨z, hzpos⟩
    have hθ' : θ ≤ 7 / 8 := by
      change (2 * L)⁻¹ ≤ 7 / 8
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 2 * L)]
      linarith
    have hL' : L ≤ θ⁻¹ := by change L ≤ ((2 * L)⁻¹)⁻¹; rw [inv_inv]; linarith
    have hlow : (n : ℝ) ^ (-1 + θ) ≤ Z.im :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -1 + θ ≤ -(1 : ℝ)/8)).trans hzlo
    have hprob := hnLaw (w n) (v n) Z (hw n hn) (hv n hn)
      (hzRe.trans hL') hlow (hzhi.trans hL')
    have hden : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) * z.im := by
      calc
        _ = (n : ℝ) * β n := by
          unfold β
          have he : (1 : ℝ) + (-(1 : ℝ) / 8) = 7 / 8 := by norm_num
          rw [← he, Real.rpow_add hnR, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hzlo hnR.le
    have hinv : 1 / ((n : ℝ) * z.im) ≤ (n : ℝ) ^ (- (7 / 8 : ℝ)) := by
      rw [Real.rpow_neg hnR.le]
      simpa [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        (Real.rpow_pos_of_pos hnR (7/8)) hden)
    have him : (msc z).im ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ |(msc z).im| := le_abs_self _
        _ ≤ ‖msc z‖ := Complex.abs_im_le_norm _
        _ ≤ (β n)⁻¹ := hmsc z (β n) (hβ n hn) hzlo
        _ = _ := by unfold β; rw [neg_div, Real.rpow_neg hnR.le, inv_inv]
    have hdiv : (msc z).im / ((n : ℝ) * z.im) ≤ (n : ℝ) ^ (- (3 / 4 : ℝ)) := by
      calc
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) / ((n : ℝ) * z.im) :=
          div_le_div_of_nonneg_right him (mul_pos hnR hzpos).le
        _ = (n : ℝ) ^ (1 / 8 : ℝ) * (1 / ((n : ℝ) * z.im)) := by ring
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (- (7 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hnR.le _)
        _ = _ := by rw [← Real.rpow_add hnR]; norm_num
    have hsqrt : Real.sqrt ((msc z).im / ((n : ℝ) * z.im)) ≤ (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le]
      norm_num
    have ht : (n : ℝ) ^ (1 / 8 : ℝ) *
        (Real.sqrt ((msc z).im / ((n : ℝ) * z.im)) + 1 / ((n : ℝ) * z.im)) ≤ rate n := by
      have hh := hinv.trans (Real.rpow_le_rpow_of_exponent_le hn1
        (by norm_num : -(7 / 8 : ℝ) ≤ -(3 / 8 : ℝ)))
      refine (mul_le_mul_of_nonneg_left (add_le_add hsqrt hh) (Real.rpow_nonneg hnR.le _)).trans_eq ?_
      unfold rate
      rw [mul_add, ← Real.rpow_add hnR]
      norm_num
      ring
    refine le_trans (measure_mono ?_) hprob
    intro ξ hξ
    exact lt_of_le_of_lt ht hξ
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * L + 1)
  let grid (n : ℕ) (p : Fin (k*n) × Fin (k*n)) : ℂ :=
    ⟨-L + (p.1.val : ℝ) / n, β n + (p.2.val : ℝ) / n⟩
  have hgrid (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ∈ D n) :
      ∃ p, grid n p ∈ D n ∧ ‖z - grid n p‖ ≤ 2 / (n : ℝ) := by
    rcases hz with ⟨hzre, hzlo, hzhi⟩
    obtain ⟨hzrlo, hzrhi⟩ := abs_le.mp hzre
    change β n ≤ z.im at hzlo
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hu : ∀ x a : ℝ, a ≤ x → x - a < k →
        ∃ i : Fin (k*n), a ≤ a + (i.val : ℝ) / n ∧
          a + (i.val : ℝ) / n ≤ x ∧ x - (a + (i.val : ℝ) / n) < 1 / (n : ℝ) := by
      intro x a hax hxk
      have hpos : 0 ≤ (x-a) * (n : ℝ) := mul_nonneg (sub_nonneg.mpr hax) hnR.le
      let i : ℕ := ⌊(x-a) * (n : ℝ)⌋₊
      have hi : i < k*n := by
        apply (Nat.floor_lt hpos).2
        push_cast
        exact mul_lt_mul_of_pos_right hxk hnR
      refine ⟨⟨i,hi⟩, ?_, ?_, ?_⟩
      · exact le_add_of_nonneg_right (div_nonneg (by positivity) hnR.le)
      · have h := (div_le_iff₀ hnR).2 (Nat.floor_le hpos)
        linarith
      · have h := (lt_div_iff₀ hnR).2 (show (x-a-(i : ℝ)/(n : ℝ)) * (n : ℝ) < 1 by
          rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
          linarith [Nat.lt_floor_add_one ((x-a) * (n : ℝ))])
        linarith
    obtain ⟨i, hi₁, hi₂, hi₃⟩ := hu z.re (-L) hzrlo (by linarith)
    obtain ⟨j, hj₁, hj₂, hj₃⟩ := hu z.im (β n) hzlo (by linarith [hβ n hn])
    refine ⟨(i,j), ⟨abs_le.mpr ⟨hi₁, hi₂.trans hzrhi⟩, hj₁, hj₂.trans hzhi⟩, ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    change |z.re - (-L + (i.val : ℝ)/n)| + |z.im - (β n + (j.val : ℝ)/n)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hi₂), abs_of_nonneg (sub_nonneg.mpr hj₂)]
    calc
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hi₃.le hj₃.le
      _ = _ := by ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpoint
  let bad (n : ℕ) (p : Fin (k*n) × Fin (k*n)) : Set Ω :=
    {ξ | N₀ ≤ n ∧ 0 < n ∧ grid n p ∈ D n ∧ rate n < ‖err n ξ (grid n p)‖}
  let failure (n : ℕ) : Set Ω := ⋃ p, bad n p
  have hbad (n : ℕ) (p : Fin (k*n) × Fin (k*n)) :
      μ (bad n p) ≤ ENNReal.ofReal ((n : ℝ) ^ (-8 : ℝ)) := by
    by_cases h : N₀ ≤ n ∧ 0 < n ∧ grid n p ∈ D n
    · simpa [bad, h.1, h.2.1, h.2.2] using hN₀ n h.1 h.2.1 (grid n p) h.2.2
    · have hempty : bad n p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ξ hξ
        exact h ⟨hξ.1, hξ.2.1, hξ.2.2.1⟩
      simp [hempty]
  let major (n : ℕ) : ℝ := (k : ℝ)^2 * (n : ℝ) ^ (-6 : ℝ)
  have hmajor (n : ℕ) : μ (failure n) ≤ ENNReal.ofReal (major n) := by
    by_cases hn : 0 < n
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      calc
        μ (failure n) ≤ ∑' p, μ (bad n p) := measure_iUnion_le _
        _ ≤ ∑ p : Fin (k*n) × Fin (k*n), ENNReal.ofReal ((n : ℝ)^(-8 : ℝ)) := by
          rw [tsum_fintype]
          exact Finset.sum_le_sum fun p _ => hbad n p
        _ = ENNReal.ofReal (major n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          unfold major
          have he := (Real.rpow_add hnR 2 (-8)).symm
          have hp : (n : ℝ) ^ (2 : ℝ) = (n : ℝ)^ (2 : ℕ) := by
            have h := Real.rpow_natCast (n : ℝ) 2
            norm_num at h ⊢
          rw [hp] at he
          rw [show (2 : ℝ) + -8 = -6 by norm_num] at he
          rw [← he]
          ring
    · have hn0 : n = 0 := by omega
      subst n
      simp [failure]
  have hsummable : Summable major := (Real.summable_nat_rpow.mpr (by norm_num : (-6 : ℝ) < -1)).mul_left _
  have haesafe : ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, ξ ∉ failure n := by
    apply ae_eventually_notMem
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hmajor).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold major; positivity) hsummable]
    exact ENNReal.ofReal_lt_top
  have hgood : ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ p, grid n p ∈ D n → ‖err n ξ (grid n p)‖ ≤ rate n := by
    filter_upwards [haesafe] with ξ hξ
    filter_upwards [hξ, eventually_atTop.mpr ⟨max N₀ 1, fun n hn => hn⟩] with n hs hn
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 0 < n := (le_max_right N₀ 1).trans hn
    refine ⟨hn1, fun p hp => le_of_not_gt fun h => hs ?_⟩
    exact Set.mem_iUnion.mpr ⟨p, hn0, hn1, hp, h⟩
  have hmscDiff (z z' : ℂ) (b : ℝ) (hb : 0 < b) (hz : b ≤ z.im) (hz' : b ≤ z'.im) :
      ‖msc z - msc z'‖ ≤ b⁻¹ * b⁻¹ * ‖z - z'‖ := by
    let ν := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let f (u : ℂ) (t : ℝ) := ((t : ℂ) - u)⁻¹
    have hf (u : ℂ) (hu : b ≤ u.im) (t : ℝ) : ‖f u t‖ ≤ b⁻¹ := by
      change ‖((t : ℂ) - u)⁻¹‖ ≤ _
      rw [norm_inv]
      exact (inv_le_inv₀ (hb.trans_le (hgap u b hb.le hu t)) hb).2 (hgap u b hb.le hu t)
    have hne (u : ℂ) (hu : b ≤ u.im) (t : ℝ) : (t : ℂ) - u ≠ 0 := by
      have hp := hb.trans_le (hgap u b hb.le hu t)
      intro he
      rw [he, norm_zero] at hp
      exact (lt_irrefl _ hp)
    have hi (u : ℂ) (hu : b ≤ u.im) : Integrable (f u) ν := by
      have hh : Continuous (f u) :=
        (Complex.continuous_ofReal.sub continuous_const).inv₀ (hne u hu)
      exact Integrable.of_bound hh.aestronglyMeasurable b⁻¹ (Eventually.of_forall (hf u hu))
    change ‖(∫ t, f z t ∂ν) - ∫ t, f z' t ∂ν‖ ≤ _
    rw [← integral_sub (hi z hz) (hi z' hz')]
    refine (norm_integral_le_of_norm_le_const (C := b⁻¹ * b⁻¹ * ‖z-z'‖) ?_).trans_eq ?_
    · apply Eventually.of_forall
      intro t
      have he : f z t - f z' t = f z t * f z' t * (z-z') := by
        dsimp [f]
        field_simp [hne z hz t, hne z' hz' t]
        <;> ring
      rw [he, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hf z hz t) (hf z' hz' t)
        (norm_nonneg _) (inv_nonneg.mpr hb.le)) (norm_nonneg _)
    · rw [probReal_univ, mul_one]
  let T (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  have hinner (n : ℕ) (x y : EuclideanSpace ℂ (Fin n)) :
      inner ℂ x y = ∑ i : Fin n, star (x i) * y i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have herr (n : ℕ) (ξ : Ω) (z : ℂ) : err n ξ z =
      inner ℂ (w n) (T n (R n ξ z) (v n)) - msc z * inner ℂ (w n) (v n) := by
    rw [hinner, hinner]
    rfl
  have hresDiff (n : ℕ) (hn : 0 < n) (ξ : Ω) (z z' : ℂ)
      (hz : β n ≤ z.im) (hz' : β n ≤ z'.im) :
      ‖T n (R n ξ z) - T n (R n ξ z')‖ ≤ (β n)⁻¹ * (β n)⁻¹ * ‖z-z'‖ := by
    let A := H n ξ
    have hA : A.IsHermitian := hHermitian n hn ξ
    let S (u : ℂ) : Matrix (Fin n) (Fin n) ℂ := A - u • 1
    have hS (u : ℂ) (hu : β n ≤ u.im) :
        IsUnit (S u).det ∧ ‖T n (R n ξ u)‖ ≤ (β n)⁻¹ := by
      obtain ⟨hd, _, hN⟩ := hermitian_shift_inverse_4afeb4b3 n hn A hA u (β n)
        (hβ n hn) (fun j => hgap u (β n) (hβ n hn).le hu (hA.eigenvalues j))
      exact ⟨isUnit_iff_ne_zero.mpr hd, hN⟩
    have hdif : S z' - S z = (z-z') • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      unfold S
      rw [sub_sub_sub_cancel_left, sub_smul]
    have he : R n ξ z - R n ξ z' = R n ξ z * (S z' - S z) * R n ξ z' := by
      change (S z)⁻¹ - (S z')⁻¹ = (S z)⁻¹ * (S z' - S z) * (S z')⁻¹
      rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (hS z hz).1, one_mul, mul_assoc,
        Matrix.mul_nonsing_inv _ (hS z' hz').1, mul_one]
    rw [← map_sub, he, hdif, map_mul, map_mul, map_smul, map_one]
    have hone : ‖(1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hmiddle : ‖(z-z') • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖ ≤ ‖z-z'‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) hone
    calc
      _ ≤ ‖T n (R n ξ z) * ((z-z') • 1)‖ * ‖T n (R n ξ z')‖ := norm_mul_le _ _
      _ ≤ (‖T n (R n ξ z)‖ * ‖(z-z') • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖) * ‖T n (R n ξ z')‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((β n)⁻¹ * ‖z-z'‖) * (β n)⁻¹ := by
        exact mul_le_mul (mul_le_mul (hS z hz).2 hmiddle (norm_nonneg _)
          (inv_nonneg.mpr (hβ n hn).le)) (hS z' hz').2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have herrDiff (n : ℕ) (hn : 0 < n) (ξ : Ω) (z z' : ℂ) (hz : z ∈ D n) (hz' : z' ∈ D n) :
      ‖err n ξ z - err n ξ z'‖ ≤ 2 * ((β n)⁻¹ * (β n)⁻¹ * ‖z-z'‖) := by
    let B := T n (R n ξ z) - T n (R n ξ z')
    let u := inner ℂ (w n) (v n)
    have hu : ‖u‖ ≤ 1 := by
      simpa only [hv n hn, hw n hn, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (w n) (v n)
    have hB : ‖inner ℂ (w n) (B (v n))‖ ≤ ‖B‖ := by
      calc
        _ ≤ ‖w n‖ * ‖B (v n)‖ := norm_inner_le_norm _ _
        _ = ‖B (v n)‖ := by rw [hw n hn, one_mul]
        _ ≤ ‖B‖ * ‖v n‖ := B.le_opNorm _
        _ = ‖B‖ := by rw [hv n hn, mul_one]
    have he : err n ξ z - err n ξ z' = inner ℂ (w n) (B (v n)) - (msc z - msc z') * u := by
      rw [herr, herr, sub_sub_sub_comm, ← inner_sub_right, ← ContinuousLinearMap.sub_apply, ← sub_mul]
    rw [he]
    calc
      _ ≤ ‖inner ℂ (w n) (B (v n))‖ + ‖(msc z - msc z') * u‖ := norm_sub_le _ _
      _ ≤ ‖B‖ + ‖msc z - msc z'‖ := by
        rw [norm_mul]
        exact add_le_add hB (mul_le_of_le_one_right (norm_nonneg _) hu)
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (hresDiff n hn ξ z z' hz.2.1 hz'.2.1)
          (hmscDiff z z' (β n) (hβ n hn) hz.2.1 hz'.2.1)
  have hlim : Tendsto (fun n : ℕ => 6 * (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [neg_div, mul_zero] using h.const_mul (6 : ℝ)
  filter_upwards [hgood] with ξ hξ
  intro ε hε
  have htail : ∀ᶠ n : ℕ in atTop, 6 * (n : ℝ) ^ (-(1 : ℝ) / 4) < ε :=
    hlim.eventually_lt_const hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hξ.and htail)
  refine ⟨N, fun n hnN hn z hz => ?_⟩
  obtain ⟨⟨_, hs⟩, hεn⟩ := hN n hnN
  obtain ⟨p, hp, hdist⟩ := hgrid n hn z hz
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (β n)⁻¹ * (β n)⁻¹ = (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold β
    rw [neg_div, Real.rpow_neg hnR.le, inv_inv, ← Real.rpow_add hnR]
    norm_num
  have hinterp : 2 * ((β n)⁻¹ * (β n)⁻¹ * (2 / (n : ℝ))) ≤
      4 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [hpow]
    have hinv : (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hnR.le, Real.rpow_one]
    calc
      _ = 4 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ)⁻¹) := by ring
      _ = 4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hinv, ← Real.rpow_add hnR]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
  change ‖err n ξ z‖ ≤ ε
  calc
    ‖err n ξ z‖ = ‖(err n ξ z - err n ξ (grid n p)) + err n ξ (grid n p)‖ := by rw [sub_add_cancel]
    _ ≤ ‖err n ξ z - err n ξ (grid n p)‖ + ‖err n ξ (grid n p)‖ := norm_add_le _ _
    _ ≤ 2 * ((β n)⁻¹ * (β n)⁻¹ * ‖z - grid n p‖) + rate n :=
      add_le_add (herrDiff n hn ξ z (grid n p) hz hp) (hs p hp)
    _ ≤ 2 * ((β n)⁻¹ * (β n)⁻¹ * (2 / (n : ℝ))) + rate n := by
      gcongr
    _ ≤ 4 * (n : ℝ) ^ (-(1 : ℝ) / 4) + rate n := add_le_add hinterp le_rfl
    _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by unfold rate; ring
    _ ≤ ε := hεn.le
  /- @proof-region region.target-node.session.cd46fe5b883504ef end -/

end Statlib.Imported

