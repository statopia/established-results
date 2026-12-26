import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem step_size_range_926af468 : ∀ (p μ L : ℝ)
    (hp : 1 < p) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L),
    0 < gammaBound p μ L ∧
      (∀ γ : ℝ, 0 < γ → γ < gammaBound p μ L →
        0 ≤ rhoPow p μ L γ ∧ rhoPow p μ L γ < 1) ∧
      (p ≥ 2 →
        {γ : ℝ | 0 < γ ∧ (1 + γ * L) ^ p = 1 + p * γ * L + p * μ * γ}
          = {gammaBound p μ L}) := by
  /- @proof-region region.target-node.session.f48464c79d2494cb begin -/
  intro p μ L hp hμ hL hμL
  by_cases hp2 : p < 2
  · set C : ℝ := (2 : ℝ) ^ (2 - p) * L ^ p with hCdef
    have hCpos : 0 < C := by
      rw [hCdef]
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
    have hp_pos : 0 < p := by linarith
    have hbasepos : 0 < p * μ / C := div_pos (mul_pos hp_pos hμ) hCpos
    have hgammaBound_eq : gammaBound p μ L = (p * μ / C) ^ (1 / (p - 1)) := by
      simp [gammaBound, hp, hp2, hCdef]
    refine ⟨?_, ?_, ?_⟩
    · rw [hgammaBound_eq]
      exact Real.rpow_pos_of_pos hbasepos _
    · intro γ hγ hγlt
      have hpm1 : 0 < p - 1 := by linarith
      have hγpow_lt : γ ^ (p - 1) < gammaBound p μ L ^ (p - 1) :=
        Real.rpow_lt_rpow (le_of_lt hγ) hγlt hpm1
      have hgammaBound_pow : gammaBound p μ L ^ (p - 1) = p * μ / C := by
        rw [hgammaBound_eq]
        rw [← Real.rpow_mul (le_of_lt hbasepos) (1 / (p - 1)) (p - 1)]
        have h1 : (1 / (p - 1)) * (p - 1) = 1 := by
          field_simp [ne_of_gt hpm1]
        rw [h1, Real.rpow_one]
      have hCγpow_lt : C * γ ^ (p - 1) < p * μ := by
        have h := mul_lt_mul_of_pos_left hγpow_lt hCpos
        rw [hgammaBound_pow] at h
        have hCmul : C * (p * μ / C) = p * μ := by
          field_simp [ne_of_gt hCpos]
        simpa [hCmul] using h
      have hγrpow : γ ^ (p - 1) * γ = γ ^ p := by
        calc
          γ ^ (p - 1) * γ = γ ^ (p - 1) * γ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = γ ^ ((p - 1) + 1) := by rw [← Real.rpow_add hγ]
          _ = γ ^ p := by rw [show p - 1 + 1 = p by ring]
      have hleft : (C * γ ^ (p - 1)) * γ = C * γ ^ p := by
        rw [mul_assoc, hγrpow]
      have hmul := mul_lt_mul_of_pos_right hCγpow_lt hγ
      rw [hleft] at hmul
      have hγpC_lt : γ ^ p * C < p * μ * γ := by
        simpa [mul_comm] using hmul
      have hrho_eq : rhoPow p μ L γ = 1 - p * μ * γ + γ ^ p * C := by
        simp [rhoPow, hp2, hCdef, mul_assoc]
      have hupper : rhoPow p μ L γ < 1 := by
        rw [hrho_eq]
        linarith
      refine ⟨?_, hupper⟩
      have ht : ∀ s : ℝ, 0 ≤ s → p * s - (p - 1) ≤ s ^ p := by
        intro s hs
        have hw1 : 0 ≤ 1 / p := by positivity
        have hw2 : 0 ≤ (p - 1) / p := by positivity
        have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs p
        have hsum : 1 / p + (p - 1) / p = 1 := by
          field_simp [ne_of_gt hp_pos]
          ring
        have hAM := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := 1 / p) (w₂ := (p - 1) / p) (p₁ := s ^ p) (p₂ := 1)
          hw1 hw2 hsp (by norm_num) hsum
        have hleft : (s ^ p) ^ (1 / p) * (1 : ℝ) ^ ((p - 1) / p) = s := by
          rw [Real.one_rpow, mul_one]
          rw [← Real.rpow_mul hs p (1 / p)]
          have hp_inv : p * (1 / p) = 1 := by field_simp [ne_of_gt hp_pos]
          rw [hp_inv, Real.rpow_one]
        rw [hleft] at hAM
        have hm := mul_le_mul_of_nonneg_left hAM (le_of_lt hp_pos)
        field_simp [ne_of_gt hp_pos] at hm
        nlinarith
      set gm : ℝ := (μ / C) ^ (1 / (p - 1)) with hgmdef
      have hgm_pos : 0 < gm := by
        rw [hgmdef]
        exact Real.rpow_pos_of_pos (div_pos hμ hCpos) _
      have hgm_pow : gm ^ (p - 1) = μ / C := by
        rw [hgmdef]
        rw [← Real.rpow_mul (le_of_lt (div_pos hμ hCpos)) (1 / (p - 1)) (p - 1)]
        have h1 : (1 / (p - 1)) * (p - 1) = 1 := by
          field_simp [ne_of_gt hpm1]
        rw [h1, Real.rpow_one]
      have hCgmpow : C * gm ^ (p - 1) = μ := by
        rw [hgm_pow]
        field_simp [ne_of_gt hCpos]
      have hLp_pos : 0 < L ^ p := Real.rpow_pos_of_pos hL p
      have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 - p) := by
        have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 2 - p)
        simpa [Real.one_rpow] using h
      have hCgt : L ^ p < C := by
        rw [hCdef]
        simpa using mul_lt_mul_of_pos_right h2gt1 hLp_pos
      have hquot_lt : μ / C < L / L ^ p := by
        rw [div_lt_div_iff₀ hCpos hLp_pos]
        calc
          μ * L ^ p ≤ L * L ^ p := mul_le_mul_of_nonneg_right hμL (le_of_lt hLp_pos)
          _ < L * C := mul_lt_mul_of_pos_left hCgt hL
      have hLdiv : L / L ^ p = L ^ (1 - p) := by
        rw [Real.rpow_sub hL 1 p, Real.rpow_one]
      have hgm_pow_lt : gm ^ (p - 1) < L ^ (1 - p) := by
        rw [hgm_pow, ← hLdiv]
        exact hquot_lt
      have hinv_eq : (L⁻¹) ^ (p - 1) = L ^ (1 - p) := by
        rw [Real.inv_rpow (le_of_lt hL) (p - 1)]
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (le_of_lt hL)]
      have hgm_lt : gm < L⁻¹ := by
        apply (Real.rpow_lt_rpow_iff (le_of_lt hgm_pos) (inv_nonneg.mpr (le_of_lt hL)) hpm1).mp
        rwa [hinv_eq]
      have hkgt : 0 < μ * gm := mul_pos hμ hgm_pos
      have hklt : μ * gm < 1 := by
        calc
          μ * gm < μ * L⁻¹ := mul_lt_mul_of_pos_left hgm_lt hμ
          _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_right hμL (inv_nonneg.mpr (le_of_lt hL))
          _ = 1 := by field_simp [ne_of_gt hL]
      have hprod_lt : (p - 1) * (μ * gm) < 1 := by
        calc
          (p - 1) * (μ * gm) ≤ (p - 1) * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hklt) (le_of_lt hpm1)
          _ = p - 1 := by ring
          _ < 1 := by linarith
      have hgm_rpow : gm ^ (p - 1) * gm = gm ^ p := by
        calc
          gm ^ (p - 1) * gm = gm ^ (p - 1) * gm ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = gm ^ ((p - 1) + 1) := by rw [← Real.rpow_add hgm_pos]
          _ = gm ^ p := by rw [show p - 1 + 1 = p by ring]
      have hCgm : C * gm ^ p = μ * gm := by
        calc
          C * gm ^ p = C * (gm ^ (p - 1) * gm) := by rw [hgm_rpow]
          _ = (C * gm ^ (p - 1)) * gm := by ring
          _ = μ * gm := by rw [hCgmpow]
      set s : ℝ := γ / gm with hsdef
      have hs_pos : 0 < s := by
        rw [hsdef]
        exact div_pos hγ hgm_pos
      have hγ_eq : γ = gm * s := by
        rw [hsdef]
        field_simp [ne_of_gt hgm_pos]
      have hs_pow : γ ^ p = gm ^ p * s ^ p := by
        rw [hγ_eq, Real.mul_rpow (le_of_lt hgm_pos) (le_of_lt hs_pos)]
      have hterm1 : p * μ * (gm * s) = p * (μ * gm) * s := by ring
      have hterm2 : (gm ^ p * s ^ p) * C = (μ * gm) * s ^ p := by
        calc
          (gm ^ p * s ^ p) * C = C * (gm ^ p * s ^ p) := by ring
          _ = (C * gm ^ p) * s ^ p := by ring
          _ = (μ * gm) * s ^ p := by rw [hCgm]
      have hrho_s : rhoPow p μ L γ = 1 - p * (μ * gm) * s + (μ * gm) * s ^ p := by
        rw [hrho_eq, hs_pow, hγ_eq, hterm1, hterm2]
      have htan := ht s (le_of_lt hs_pos)
      have hmul := mul_le_mul_of_nonneg_left htan (le_of_lt hkgt)
      rw [hrho_s]
      nlinarith [hmul, hprod_lt]
    · intro hge
      linarith
  · have hpge : 2 ≤ p := le_of_not_gt hp2
    have hpgt1 : 1 < p := by linarith
    let h : ℝ → ℝ := fun γ => (1 + γ * L) ^ p - 1 - p * γ * L - p * μ * γ
    have h0 : h 0 = 0 := by simp [h]
    have hgammaBound_eq : gammaBound p μ L =
        sInf {γ : ℝ | 0 < γ ∧ (1 + γ * L) ^ p = 1 + p * γ * L + p * μ * γ} := by
      simp [gammaBound, hp, hp2]
    have hlin' : HasDerivAt (fun x : ℝ => x * L) L 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const L
    have hlin : HasDerivAt (fun x : ℝ => 1 + x * L) L 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hlin'
      simpa only [Pi.add_apply, zero_add] using h
    have hpowderiv : HasDerivAt (fun x : ℝ => (1 + x * L) ^ p) (p * L) 0 := by
      have h := hlin.rpow_const (Or.inr (le_of_lt hpgt1))
      simpa [mul_comm, mul_left_comm, mul_assoc, Real.one_rpow] using h
    have hlin1 : HasDerivAt (fun x : ℝ => p * x * L) (p * L) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const (p * L)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hlin2 : HasDerivAt (fun x : ℝ => p * μ * x) (p * μ) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const (p * μ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hderiv : HasDerivAt h (-(p * μ)) 0 := by
      have h1 := (hpowderiv.sub_const (1 : ℝ)).sub hlin1
      have h2 := h1.sub hlin2
      simpa [h, mul_comm, mul_left_comm, mul_assoc] using h2
    have hderiv_neg : -(p * μ) < 0 := by
      have hp_pos : 0 < p := by linarith
      have h := mul_pos hp_pos hμ
      linarith
    have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (-(p * μ)) :=
      isOpen_Iio.mem_nhds hderiv_neg
    have hev_ne : ∀ᶠ y in nhdsWithin (0 : ℝ) ({0}ᶜ), slope h 0 y < 0 :=
      hderiv.tendsto_slope.eventually hmem
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
      nhdsWithin_mono 0 (by intro y hy; exact ne_of_gt hy)
    have hev_pos : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope h 0 y < 0 :=
      hev_ne.filter_mono hsub
    have hboth : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        slope h 0 y < 0 ∧ y ∈ Set.Ioi (0 : ℝ) :=
      hev_pos.and self_mem_nhdsWithin
    obtain ⟨y_small, hy_small_slope, hy_small_mem⟩ := hboth.exists
    have hy_small_pos : 0 < y_small := hy_small_mem
    have hy_small_neg : h y_small < 0 := by
      have hs := hy_small_slope
      simp [slope, h0] at hs
      have hm := mul_lt_mul_of_pos_right hs hy_small_pos
      have hleft : (y_small⁻¹ * h y_small) * y_small = h y_small := by
        rw [mul_comm (y_small⁻¹) (h y_small), mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hy_small_pos), mul_one]
      rw [hleft] at hm
      simpa using hm
    have hLsqpos : 0 < L ^ 2 := sq_pos_of_ne_zero (ne_of_gt hL)
    set γ0 : ℝ := (((p - 2) * L + p * μ + 1) / L ^ 2) with hγ0def
    have hnumpos : 0 < (p - 2) * L + p * μ + 1 := by
      have hp2nonneg : 0 ≤ p - 2 := by linarith
      have hpμpos : 0 < p * μ := mul_pos (by linarith) hμ
      nlinarith [mul_nonneg hp2nonneg (le_of_lt hL), hpμpos]
    have hγ0pos : 0 < γ0 := by
      rw [hγ0def]
      exact div_pos hnumpos hLsqpos
    have hγ0_L2 : γ0 * L ^ 2 = (p - 2) * L + p * μ + 1 := by
      rw [hγ0def]
      field_simp [ne_of_gt hLsqpos]
    have hbound_pos : ∀ z : ℝ, γ0 ≤ z → 0 < h z := by
      intro z hz
      have hzpos : 0 < z := lt_of_lt_of_le hγ0pos hz
      have hx1 : 1 ≤ 1 + z * L := by
        have hzL : 0 < z * L := mul_pos hzpos hL
        linarith
      have hpow_ge : (1 + z * L) ^ 2 ≤ (1 + z * L) ^ p := by
        have h := Real.rpow_le_rpow_of_exponent_le hx1 hpge
        simpa [Real.rpow_natCast] using h
      have hzL2_ge : γ0 * L ^ 2 ≤ z * L ^ 2 :=
        mul_le_mul_of_nonneg_right hz (sq_nonneg L)
      have hbr : 1 ≤ z * L ^ 2 + (2 - p) * L - p * μ := by
        nlinarith [hγ0_L2, hzL2_ge]
      have hz_le : z ≤ z * (z * L ^ 2 + (2 - p) * L - p * μ) := by
        have := mul_le_mul_of_nonneg_left hbr (le_of_lt hzpos)
        simpa using this
      have hsquare_diff :
          (1 + z * L) ^ 2 - 1 - p * z * L - p * μ * z =
            z * (z * L ^ 2 + (2 - p) * L - p * μ) := by ring
      dsimp [h]
      nlinarith [hpow_ge, hsquare_diff, hz_le, hzpos]
    have hbig0 : 0 < h γ0 := hbound_pos γ0 (le_refl γ0)
    set γbig : ℝ := γ0 + y_small + 1 with hγbigdef
    have hγbig_ge : γ0 ≤ γbig := by rw [hγbigdef]; linarith [hy_small_pos]
    have hγbig_gt_small : y_small < γbig := by rw [hγbigdef]; linarith [hγ0pos]
    have hbig : 0 < h γbig := hbound_pos γbig hγbig_ge
    have hcont_aff : Continuous (fun γ : ℝ => 1 + γ * L) := by continuity
    have hcont_pow : Continuous (fun γ : ℝ => (1 + γ * L) ^ p) :=
      (Real.continuous_rpow_const (le_of_lt (by linarith : (0 : ℝ) < p))).comp hcont_aff
    have hcont : Continuous h := by
      dsimp [h]
      exact ((hcont_pow.sub continuous_const).sub
        (by continuity : Continuous (fun γ : ℝ => p * γ * L))).sub
        (by continuity : Continuous (fun γ : ℝ => p * μ * γ))
    have hy_le_big : y_small ≤ γbig := le_of_lt hγbig_gt_small
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (h y_small) (h γbig) :=
      ⟨le_of_lt hy_small_neg, le_of_lt hbig⟩
    have himg := intermediate_value_Icc hy_le_big hcont.continuousOn
    obtain ⟨g, hgI, hg0⟩ := himg hzero_mem
    have hgpos : 0 < g := lt_of_lt_of_le hy_small_pos hgI.1
    have hgeq : (1 + g * L) ^ p = 1 + p * g * L + p * μ * g := by
      dsimp [h] at hg0
      linarith
    have hzero_of_eq : ∀ {x : ℝ},
        (1 + x * L) ^ p = 1 + p * x * L + p * μ * x → h x = 0 := by
      intro x hx
      dsimp [h]
      linarith
    have heq_of_zero : ∀ {x : ℝ}, h x = 0 →
        (1 + x * L) ^ p = 1 + p * x * L + p * μ * x := by
      intro x hx
      dsimp [h] at hx
      linarith
    have hstrict : ∀ {r γ : ℝ}, 0 < r → 0 < γ → γ < r → h r = 0 → h γ < 0 := by
      intro r γ hr hrpos hγr hrzero
      have hsc := (strictConvexOn_rpow hpgt1).2
      have hm1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
      have hm2 : (1 + r * L) ∈ Set.Ici (0 : ℝ) := by
        have hrL : 0 < r * L := mul_pos hr hL
        show (0 : ℝ) ≤ 1 + r * L
        linarith
      have hne : (1 : ℝ) ≠ 1 + r * L := by
        have hrL : 0 < r * L := mul_pos hr hL
        linarith
      set t : ℝ := γ / r with htdef
      have ht0 : 0 < t := by
        rw [htdef]
        exact div_pos hrpos hr
      have htlt1 : t < 1 := by
        rw [htdef]
        exact (div_lt_one hr).2 hγr
      have ht1 : 0 < 1 - t := by linarith
      have htsum : (1 - t) + t = 1 := by ring
      have hconv := hsc hm1 hm2 hne (a := 1 - t) (b := t) ht1 ht0 htsum
      simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
      have htr : t * r = γ := by
        rw [htdef]
        field_simp [ne_of_gt hr]
      have hbase_eq : (1 - t) + t * (1 + r * L) = 1 + γ * L := by
        calc
          (1 - t) + t * (1 + r * L) = 1 + (t * r) * L := by ring
          _ = 1 + γ * L := by rw [htr]
      have hrpow_eq : (1 + r * L) ^ p = 1 + p * r * L + p * μ * r := by
        dsimp [h] at hrzero
        linarith
      have hrhs_eq : (1 - t) + t * (1 + r * L) ^ p = 1 + p * γ * L + p * μ * γ := by
        rw [hrpow_eq]
        have htmp : t * (1 + p * r * L + p * μ * r) =
            t + (t * r) * (p * L + p * μ) := by ring
        rw [htmp, htr]
        ring
      rw [hbase_eq, hrhs_eq] at hconv
      dsimp [h]
      linarith
    have huniq : ∀ {a b : ℝ}, 0 < a → 0 < b →
        (1 + a * L) ^ p = 1 + p * a * L + p * μ * a →
        (1 + b * L) ^ p = 1 + p * b * L + p * μ * b → a = b := by
      intro a b ha hb haeq hbeq
      have hza := hzero_of_eq haeq
      have hzb := hzero_of_eq hbeq
      rcases lt_trichotomy a b with hab | hab | hab
      · have hneg := hstrict hb ha hab hzb
        linarith
      · exact hab
      · have hneg := hstrict ha hb hab hza
        linarith
    have hS_eq : {γ : ℝ | 0 < γ ∧ (1 + γ * L) ^ p = 1 + p * γ * L + p * μ * γ} = {g} := by
      ext x
      constructor
      · rintro ⟨hxpos, hxeq⟩
        have hxg := huniq hxpos hgpos hxeq hgeq
        exact Set.mem_singleton_iff.mpr hxg
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hgpos, hgeq⟩
    have hgamma_eq_g : gammaBound p μ L = g := by
      rw [hgammaBound_eq, hS_eq, csInf_singleton]
    have hgamma_pos : 0 < gammaBound p μ L := by
      rw [hgamma_eq_g]
      exact hgpos
    refine ⟨?_, ?_, ?_⟩
    · exact hgamma_pos
    · intro γ hγ hγlt
      have hrho_pow_eq : rhoPow p μ L γ = (1 + γ * L) ^ p - p * γ * L - p * μ * γ := by
        simp only [rhoPow, if_neg hp2]
      have hγltg : γ < g := by
        have := hγlt
        rwa [hgamma_eq_g] at this
      have hhγneg : h γ < 0 := hstrict hgpos hγ hγltg hg0
      have hrho_lt : rhoPow p μ L γ < 1 := by
        rw [hrho_pow_eq]
        dsimp [h] at hhγneg
        linarith
      have htan : ∀ (q : ℝ), 1 ≤ q → ∀ s : ℝ, 0 ≤ s →
          q * s - (q - 1) ≤ s ^ q := by
        intro q hq s hs
        have hqpos : 0 < q := by linarith
        have hw1 : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hqpos)
        have hw2 : 0 ≤ (q - 1) / q := div_nonneg (by linarith) (le_of_lt hqpos)
        have hsp : 0 ≤ s ^ q := Real.rpow_nonneg hs q
        have hsum : 1 / q + (q - 1) / q = 1 := by
          field_simp [ne_of_gt hqpos]
          ring
        have hAM := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := 1 / q) (w₂ := (q - 1) / q) (p₁ := s ^ q) (p₂ := 1)
          hw1 hw2 hsp (by norm_num) hsum
        have hleft : (s ^ q) ^ (1 / q) * (1 : ℝ) ^ ((q - 1) / q) = s := by
          rw [Real.one_rpow, mul_one]
          rw [← Real.rpow_mul hs q (1 / q)]
          have hq_inv : q * (1 / q) = 1 := by field_simp [ne_of_gt hqpos]
          rw [hq_inv, Real.rpow_one]
        rw [hleft] at hAM
        have hm := mul_le_mul_of_nonneg_left hAM (le_of_lt hqpos)
        field_simp [ne_of_gt hqpos] at hm
        nlinarith
      set c : ℝ := 1 + μ / L with hcdef
      have hcpos : 0 < c := by rw [hcdef]; positivity
      have hc_le2 : c ≤ 2 := by
        rw [hcdef]
        have hdiv : μ / L ≤ 1 := (div_le_one hL).2 hμL
        linarith
      have hpm1pos : 0 < p - 1 := by linarith
      set u : ℝ := c ^ (1 / (p - 1)) with hudef
      have hupos : 0 < u := by
        rw [hudef]
        exact Real.rpow_pos_of_pos hcpos _
      have hu_pow : u ^ (p - 1) = c := by
        rw [hudef]
        rw [← Real.rpow_mul (le_of_lt hcpos) (1 / (p - 1)) (p - 1)]
        have h1 : (1 / (p - 1)) * (p - 1) = 1 := by
          field_simp [ne_of_gt hpm1pos]
        rw [h1, Real.rpow_one]
      set s0 : ℝ := p / (p - 1) with hs0def
      have hs0pos : 0 < s0 := by
        rw [hs0def]
        positivity
      have htwo_le_s0pow : 2 ≤ s0 ^ (p - 1) := by
        have hq : 1 ≤ p - 1 := by linarith
        have h := htan (p - 1) hq s0 (le_of_lt hs0pos)
        have hcalc : (p - 1) * s0 - ((p - 1) - 1) = 2 := by
          rw [hs0def]
          field_simp [ne_of_gt hpm1pos]
          ring
        rwa [hcalc] at h
      have hc_le_s0pow : c ≤ s0 ^ (p - 1) := le_trans hc_le2 htwo_le_s0pow
      have hu_le0 : u ≤ (s0 ^ (p - 1)) ^ (1 / (p - 1)) := by
        rw [hudef]
        exact Real.rpow_le_rpow (le_of_lt hcpos) hc_le_s0pow
          (by positivity : (0 : ℝ) ≤ 1 / (p - 1))
      have hs0_nonneg : 0 ≤ s0 := le_of_lt hs0pos
      have hrhs_u : (s0 ^ (p - 1)) ^ (1 / (p - 1)) = s0 := by
        rw [← Real.rpow_mul hs0_nonneg (p - 1) (1 / (p - 1))]
        have hmul : (p - 1) * (1 / (p - 1)) = 1 := by
          field_simp [ne_of_gt hpm1pos]
        rw [hmul, Real.rpow_one]
      have hu_le : u ≤ s0 := by
        rwa [hrhs_u] at hu_le0
      set x : ℝ := 1 + γ * L with hxdef
      have hxpos : 0 < x := by
        rw [hxdef]
        have hγL : 0 < γ * L := mul_pos hγ hL
        linarith
      have htan_xu := htan p (le_of_lt hpgt1) (x / u) (by positivity)
      have hupow_pos : 0 < u ^ p := Real.rpow_pos_of_pos hupos p
      have hmul := mul_le_mul_of_nonneg_left htan_xu (le_of_lt hupow_pos)
      have hadd_one : (1 : ℝ) + (p - 1) = p := by ring
      have hup : u ^ p = u * c := by
        rw [← hadd_one, Real.rpow_add hupos 1 (p - 1), Real.rpow_one, hu_pow]
      have hratio : u ^ p / u = c := by
        have hsub := Real.rpow_sub hupos p 1
        rw [Real.rpow_one, hu_pow] at hsub
        exact hsub.symm
      have hratio' : u ^ p * u⁻¹ = c := by
        rw [← div_eq_mul_inv, hratio]
      have hleft : u ^ p * (p * (x / u) - (p - 1)) =
          p * c * x - (p - 1) * u * c := by
        rw [div_eq_mul_inv]
        calc
          u ^ p * (p * (x * u⁻¹) - (p - 1)) =
              p * x * (u ^ p * u⁻¹) - (p - 1) * u ^ p := by ring
          _ = p * x * c - (p - 1) * (u * c) := by rw [hratio', hup]
          _ = p * c * x - (p - 1) * u * c := by ring
      have hright : u ^ p * (x / u) ^ p = x ^ p := by
        rw [Real.div_rpow (le_of_lt hxpos) (le_of_lt hupos) p]
        field_simp [ne_of_gt hupow_pos]
      rw [hleft, hright] at hmul
      have hpu_le : (p - 1) * u ≤ p := by
        have h := mul_le_mul_of_nonneg_left hu_le (le_of_lt hpm1pos)
        have hcalc : (p - 1) * s0 = p := by
          rw [hs0def]
          field_simp [ne_of_gt hpm1pos]
        linarith
      have hterm_le : (p - 1) * u * c ≤ p * c := by
        have h := mul_le_mul_of_nonneg_right hpu_le (le_of_lt hcpos)
        simpa [mul_assoc] using h
      have hx_ge : p * c * (x - 1) ≤ x ^ p := by
        nlinarith [hmul, hterm_le]
      have hlin_eq : p * c * (x - 1) = p * γ * L + p * μ * γ := by
        rw [hxdef, hcdef]
        field_simp [ne_of_gt hL]
        ring
      have hgamma_pow_ge : p * γ * L + p * μ * γ ≤ (1 + γ * L) ^ p := by
        have h := hx_ge
        rw [hlin_eq, hxdef] at h
        exact h
      have hrho_ge : 0 ≤ rhoPow p μ L γ := by
        rw [hrho_pow_eq]
        linarith
      exact ⟨hrho_ge, hrho_lt⟩
    · intro _
      rw [hgamma_eq_g]
      exact hS_eq
  /- @proof-region region.target-node.session.f48464c79d2494cb end -/

end Statlib.Imported

