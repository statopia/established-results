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
theorem sgd_moment_contraction_case_p_lt_two_e1a76690 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (H : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (hH_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => H θ x) ν)
    (μ L γ p : ℝ) (hμ : 0 < μ) (hL : 0 < L) (hγ : 0 < γ)
    (hp : 1 < p) (hp2 : p < 2)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad ν H θ - meanGrad ν H θ') (θ - θ'))
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => H θ x - H θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖)),
    ∀ θ θ' : Vec d,
      ∫ x : 𝒳, ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ∂ν
        ≤ rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
  /- @proof-region region.target-node.session.6c900953a1d82803 begin -/
  intro d hd 𝒳 _ ν _ H hH_meas hH_int μ L γ p hμ hL hγ hp hp2 hμ_conv hL_lip θ θ'
  by_cases hθ : θ = θ'
  · subst θ'
    have h0p : (0 : ℝ) ^ p = 0 :=
      Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hp))
    simp [sgdUpdate, h0p]
  · let u : Vec d := θ - θ'
    let Z : 𝒳 → Vec d := fun x => H θ x - H θ' x
    have hu_ne : u ≠ 0 := by
      intro h
      apply hθ
      exact sub_eq_zero.mp h
    have ha_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hp0 : 0 < p := lt_trans zero_lt_one hp
    have hHθ_meas : Measurable (fun x : 𝒳 => H θ x) :=
      hH_meas.comp (Measurable.prodMk measurable_const measurable_id)
    have hHθ'_meas : Measurable (fun x : 𝒳 => H θ' x) :=
      hH_meas.comp (Measurable.prodMk measurable_const measurable_id)
    have hZ_meas : Measurable Z := hHθ_meas.sub hHθ'_meas
    have hZ_int : Integrable Z ν := (hH_int θ).sub (hH_int θ')
    have hq_ne0 : ENNReal.ofReal p ≠ 0 := by
      exact ENNReal.ofReal_ne_zero_iff.mpr hp0
    have hq_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hZ_memLp : MemLp Z (ENNReal.ofReal p) ν := by
      refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
      exact lt_of_le_of_lt (hL_lip θ θ') ENNReal.ofReal_lt_top
    have hZ_norm_int : Integrable (fun x : 𝒳 => ‖Z x‖ ^ p) ν := by
      have h := hZ_memLp.integrable_norm_rpow hq_ne0 hq_ne_top
      simpa [ENNReal.toReal_ofReal (le_of_lt hp0)] using h
    have hTaylor : ∀ (q z z0 : ℝ), 0 ≤ q → q ≤ 1 → 0 < z0 → 0 ≤ z →
        z ^ q ≤ z0 ^ q + q * z0 ^ (q - 1) * (z - z0) := by
      intro q z z0 hq0 hq1 hz0 hz
      have hy : -1 ≤ z / z0 - 1 := by
        have hzdiv : 0 ≤ z / z0 := div_nonneg hz (le_of_lt hz0)
        linarith
      have hber := rpow_one_add_le_one_add_mul_self hy hq0 hq1
      have h1 : 1 + (z / z0 - 1) = z / z0 := by ring
      rw [h1] at hber
      rw [Real.div_rpow hz (le_of_lt hz0)] at hber
      have hzp : 0 < z0 ^ q := Real.rpow_pos_of_pos hz0 q
      have hmul := mul_le_mul_of_nonneg_right hber (le_of_lt hzp)
      have hleft : z ^ q / z0 ^ q * z0 ^ q = z ^ q := by
        exact div_mul_cancel₀ _ (ne_of_gt hzp)
      have hsub : z0 ^ (q - 1) = z0 ^ q / z0 := by
        rw [Real.rpow_sub hz0 q 1, Real.rpow_one]
      have hright : (1 + q * (z / z0 - 1)) * z0 ^ q =
          z0 ^ q + q * z0 ^ (q - 1) * (z - z0) := by
        rw [hsub]
        field_simp [ne_of_gt hz0]
      rw [hleft, hright] at hmul
      exact hmul
    have hJensen : ∀ (q x : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ x → x ≤ 1 →
        x ^ q + (1 - x) ^ q ≤ (2 : ℝ) ^ (1 - q) := by
      intro q x hq0 hq1 hx0 hx1
      have ht1 := hTaylor q x (1 / 2) hq0 hq1 (by norm_num) hx0
      have ht2 := hTaylor q (1 - x) (1 / 2) hq0 hq1 (by norm_num) (by linarith)
      have hsum := add_le_add ht1 ht2
      have hrhs : ((1 / 2 : ℝ) ^ q + q * (1 / 2 : ℝ) ^ (q - 1) * (x - 1 / 2)) +
            ((1 / 2 : ℝ) ^ q + q * (1 / 2 : ℝ) ^ (q - 1) * (1 - x - 1 / 2)) =
          (2 : ℝ) ^ (1 - q) := by
        have hadd : ((1 / 2 : ℝ) ^ q + q * (1 / 2 : ℝ) ^ (q - 1) * (x - 1 / 2)) +
            ((1 / 2 : ℝ) ^ q + q * (1 / 2 : ℝ) ^ (q - 1) * (1 - x - 1 / 2)) =
            2 * (1 / 2 : ℝ) ^ q := by ring
        rw [hadd]
        have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        rw [hhalf, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) q]
        conv_lhs =>
          arg 1
          rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ) (-q)]
        congr 1
      rwa [hrhs] at hsum
    have hEndpoint : ∀ r : ℝ, 2 ≤ r →
        (r - 1) ^ p + p * r ≤ 1 + (2 : ℝ) ^ (2 - p) * r ^ p := by
      intro r hr
      let C : ℝ := (2 : ℝ) ^ (2 - p)
      let F : ℝ → ℝ := fun y => C * y ^ p - (y - 1) ^ p - p * y + 1
      have hF_at : ∀ x : ℝ, 2 < x → HasDerivAt F
          (p * (C * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1)) x := by
        intro x hx
        have hx0 : 0 < x := by linarith
        have hx1 : 0 < x - 1 := by linarith
        have hpow1 : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x := by
          have h := (hasDerivAt_id x).rpow_const (p := p) (Or.inl (ne_of_gt hx0))
          simpa using h
        have hbase : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
          simpa using (hasDerivAt_id x).sub_const 1
        have hpow2 : HasDerivAt (fun y : ℝ => (y - 1) ^ p)
            (p * (x - 1) ^ (p - 1)) x := by
          have h := hbase.rpow_const (p := p) (Or.inl (ne_of_gt hx1))
          simpa using h
        have hlin : HasDerivAt (fun y : ℝ => p * y) p x := by
          simpa using (hasDerivAt_id x).const_mul p
        have hraw := (((hpow1.const_mul C).sub hpow2).sub hlin).add_const 1
        have hder : C * (p * x ^ (p - 1)) -
            p * (x - 1) ^ (p - 1) - p =
            p * (C * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1) := by ring
        rw [hder] at hraw
        simpa [F] using hraw
      have hcont : ContinuousOn F (Set.Ici (2 : ℝ)) := by
        have hxcond : ∀ x ∈ Set.Ici (2 : ℝ), 0 < x := by
          intro x hx
          linarith [Set.mem_Ici.mp hx]
        have hc1 : ContinuousOn (fun x : ℝ => x ^ p) (Set.Ici (2 : ℝ)) :=
          ContinuousOn.rpow_const continuousOn_id
            (fun x hx => Or.inl (ne_of_gt (hxcond x hx)))
        have hc0 : ContinuousOn (fun x : ℝ => x - 1) (Set.Ici (2 : ℝ)) :=
          continuousOn_id.sub continuousOn_const
        have hc2 : ContinuousOn (fun x : ℝ => (x - 1) ^ p)
            (Set.Ici (2 : ℝ)) :=
          ContinuousOn.rpow_const hc0
            (fun x hx => Or.inl (ne_of_gt (by
              have hx2 := Set.mem_Ici.mp hx
              linarith)))
        have hc3 : ContinuousOn (fun x : ℝ => p * x) (Set.Ici (2 : ℝ)) :=
          continuousOn_const.mul continuousOn_id
        simpa [F] using (((continuousOn_const.mul hc1).sub hc2).sub hc3).add continuousOn_const
      have hder_nonneg : ∀ x : ℝ, 2 < x →
          0 ≤ p * (C * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1) := by
        intro x hx
        have hx0 : 0 < x := by linarith
        have hx1 : 0 ≤ x - 1 := by linarith
        let q : ℝ := p - 1
        have hq0 : 0 ≤ q := by dsimp [q]; linarith
        have hq1 : q ≤ 1 := by dsimp [q]; linarith
        have hy0 : 0 ≤ 1 / x := div_nonneg zero_le_one (le_of_lt hx0)
        have hy1 : 1 / x ≤ 1 := by
          rw [div_le_one hx0]
          linarith
        have hJ := hJensen q (1 / x) hq0 hq1 hy0 hy1
        have hCeq : (2 : ℝ) ^ (1 - q) = C := by
          dsimp [q, C]
          congr 1
          ring
        rw [hCeq] at hJ
        have hdiff_sub : (1 : ℝ) - 1 / x = (x - 1) / x := by
          field_simp [ne_of_gt hx0]
        rw [hdiff_sub] at hJ
        have hdiv1 : (1 / x : ℝ) ^ q = 1 / x ^ q := by
          rw [Real.div_rpow zero_le_one (le_of_lt hx0), Real.one_rpow]
        have hdiv2 : ((x - 1) / x : ℝ) ^ q = (x - 1) ^ q / x ^ q :=
          Real.div_rpow hx1 (le_of_lt hx0) q
        rw [hdiv1, hdiv2] at hJ
        have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
        have hm := mul_le_mul_of_nonneg_left hJ (le_of_lt hxq_pos)
        have hmleft : x ^ q * (1 / x ^ q + (x - 1) ^ q / x ^ q) =
            1 + (x - 1) ^ q := by
          field_simp [ne_of_gt hxq_pos]
        have hmright : x ^ q * C = C * x ^ q := by ring
        rw [hmleft, hmright] at hm
        have hqeq : q = p - 1 := rfl
        have hnonneg : 0 ≤ C * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1 := by
          rw [← hqeq]
          linarith
        exact mul_nonneg (le_of_lt hp0) hnonneg
      have hdiff : DifferentiableOn ℝ F (interior (Set.Ici (2 : ℝ))) := by
        intro x hx
        have hx2 : 2 < x := by
          simpa [interior_Ici] using hx
        exact (hF_at x hx2).differentiableAt.differentiableWithinAt
      have hmono : MonotoneOn F (Set.Ici (2 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici (2 : ℝ)) hcont hdiff ?_
        intro x hx
        have hx2 : 2 < x := by
          simpa [interior_Ici] using hx
        rw [(hF_at x hx2).deriv]
        exact hder_nonneg x hx2
      have hF2 : 0 ≤ F 2 := by
        have h2prod : C * (2 : ℝ) ^ p = 4 := by
          dsimp [C]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2) (2 - p) p]
          have hexp : 2 - p + p = (2 : ℝ) := by ring
          rw [hexp]
          norm_num
        dsimp [F]
        have hsub : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hsub, h2prod, Real.one_rpow]
        linarith [hp2]
      have hFr := hmono (Set.mem_Ici.mpr (le_refl (2 : ℝ)))
        (Set.mem_Ici.mpr hr) hr
      have hFr_nonneg : 0 ≤ F r := le_trans hF2 hFr
      dsimp [F, C] at hFr_nonneg
      linarith
    have hpt : ∀ x : 𝒳,
        ‖u - γ • Z x‖ ^ p ≤
          ‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) * inner ℝ u (Z x) +
            (2 : ℝ) ^ (2 - p) * γ ^ p * ‖Z x‖ ^ p := by
      intro x
      let w : Vec d := -(γ • Z x)
      let a : ℝ := ‖u‖
      let b : ℝ := ‖w‖
      let c : ℝ := inner ℝ u w
      let z : ℝ := ‖u + w‖ ^ (2 : ℕ)
      have hsq_rpow : ∀ (t r : ℝ), 0 ≤ t →
          (t ^ (2 : ℕ) : ℝ) ^ r = t ^ ((2 : ℝ) * r) := by
        intro t r ht
        calc
          (t ^ (2 : ℕ) : ℝ) ^ r = (t ^ (2 : ℝ)) ^ r := by rw [Real.rpow_two]
          _ = t ^ ((2 : ℝ) * r) := by rw [← Real.rpow_mul ht]
      have ha_pos' : 0 < a := by simpa [a] using ha_pos
      have hb_nonneg : 0 ≤ b := by simp [b]
      have hz_nonneg : 0 ≤ z := by simp [z]
      have hc_lower : -(a * b) ≤ c := by
        have hCau : |inner ℝ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
        have h := (abs_le.mp hCau).1
        dsimp [a, b, c]
        linarith
      have hnsq : z = a ^ (2 : ℕ) + 2 * c + b ^ (2 : ℕ) := by
        dsimp [z, a, b, c]
        have h := norm_add_sq (𝕜 := ℝ) u w
        simpa [mul_assoc] using h
      have hq0 : 0 ≤ p / 2 := div_nonneg (le_of_lt hp0) (by norm_num)
      have hq1 : p / 2 ≤ 1 := by linarith [hp2]
      have hkey : z ^ (p / 2) ≤ a ^ p + p * a ^ (p - 2) * c +
          (2 : ℝ) ^ (2 - p) * b ^ p := by
        by_cases hsmall : b ≤ 2 * a
        · have hz0_pos : 0 < (a ^ (2 : ℕ) : ℝ) := pow_pos ha_pos' 2
          have ht := hTaylor (p / 2) z (a ^ (2 : ℕ)) hq0 hq1 hz0_pos hz_nonneg
          have hta : (a ^ (2 : ℕ) : ℝ) ^ (p / 2) = a ^ p := by
            rw [hsq_rpow a (p / 2) (le_of_lt ha_pos')]
            congr 1
            ring
          have htb : (a ^ (2 : ℕ) : ℝ) ^ (p / 2 - 1) = a ^ (p - 2) := by
            rw [hsq_rpow a (p / 2 - 1) (le_of_lt ha_pos')]
            congr 1
            ring
          rw [hta, htb] at ht
          have hdelta : z - (a ^ (2 : ℕ) : ℝ) =
              2 * c + (b ^ (2 : ℕ) : ℝ) := by
            rw [hnsq]
            ring
          rw [hdelta] at ht
          have ht' : z ^ (p / 2) ≤ a ^ p + p * a ^ (p - 2) * c +
              (p / 2) * a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) := by
            calc
              z ^ (p / 2) ≤ a ^ p +
                  (p / 2) * a ^ (p - 2) * (2 * c + (b ^ (2 : ℕ) : ℝ)) := ht
              _ = a ^ p + p * a ^ (p - 2) * c +
                  (p / 2) * a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) := by ring
          have hrem : (p / 2) * a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (2 - p) * b ^ p := by
            by_cases hb0 : b = 0
            · subst b
              have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow (ne_of_gt hp0)
              rw [hb0, h0p]
              simp
            · have hbpos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
              have hb2_nonneg : 0 ≤ (b ^ (2 : ℕ) : ℝ) := by positivity
              have hb2le : b / 2 ≤ a := by linarith
              have hb2pos : 0 < b / 2 := by linarith
              have hanti : AntitoneOn (fun t : ℝ => t ^ (p - 2)) (Set.Ioi 0) :=
                Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith [hp2])
              have hpow_le : a ^ (p - 2) ≤ (b / 2) ^ (p - 2) :=
                hanti (Set.mem_Ioi.mpr hb2pos) (Set.mem_Ioi.mpr ha_pos') hb2le
              have hF_nonneg : 0 ≤ a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) :=
                mul_nonneg (Real.rpow_nonneg (le_of_lt ha_pos') _) hb2_nonneg
              have hstep1 : (p / 2) * a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) ≤
                  a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) := by
                have h := mul_le_mul_of_nonneg_right hq1 hF_nonneg
                simpa [mul_assoc] using h
              have hstep2 : a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) ≤
                  (b / 2) ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_le hb2_nonneg
              have hhalfpow : (b / 2) ^ (p - 2) =
                  b ^ (p - 2) / (2 : ℝ) ^ (p - 2) :=
                Real.div_rpow (le_of_lt hbpos) (by norm_num : (0 : ℝ) ≤ 2) (p - 2)
              have hbpow : b ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) = b ^ p := by
                rw [show (b ^ (2 : ℕ) : ℝ) = b ^ (2 : ℝ) by rw [Real.rpow_two]]
                rw [← Real.rpow_add hbpos]
                congr 1
                ring
              have h2pos : 0 < (2 : ℝ) ^ (p - 2) :=
                Real.rpow_pos_of_pos (by norm_num) _
              have h2prod : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 2) = 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                have hexp : 2 - p + (p - 2) = (0 : ℝ) := by ring
                rw [hexp, Real.rpow_zero]
              have hfinaleq : (b / 2) ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) =
                  (2 : ℝ) ^ (2 - p) * b ^ p := by
                rw [hhalfpow]
                calc
                  (b ^ (p - 2) / (2 : ℝ) ^ (p - 2)) * (b ^ (2 : ℕ) : ℝ)
                      = (b ^ (p - 2) * (b ^ (2 : ℕ) : ℝ)) /
                          (2 : ℝ) ^ (p - 2) := by ring
                  _ = b ^ p / (2 : ℝ) ^ (p - 2) := by rw [hbpow]
                  _ = (2 : ℝ) ^ (2 - p) * b ^ p := by
                    rw [div_eq_iff (ne_of_gt h2pos)]
                    calc
                      b ^ p = 1 * b ^ p := by ring
                      _ = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 2)) * b ^ p := by
                        rw [h2prod]
                      _ = ((2 : ℝ) ^ (2 - p) * b ^ p) *
                          (2 : ℝ) ^ (p - 2) := by ring
              calc
                (p / 2) * a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ)
                    ≤ a ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) := hstep1
                _ ≤ (b / 2) ^ (p - 2) * (b ^ (2 : ℕ) : ℝ) := hstep2
                _ = (2 : ℝ) ^ (2 - p) * b ^ p := hfinaleq
          linarith
        · have hlarge : 2 * a < b := lt_of_not_ge hsmall
          have hba_pos : 0 < b - a := by linarith
          have hz0_pos : 0 < ((b - a) ^ (2 : ℕ) : ℝ) := pow_pos hba_pos 2
          have ht := hTaylor (p / 2) z ((b - a) ^ (2 : ℕ))
            hq0 hq1 hz0_pos hz_nonneg
          have hta : ((b - a) ^ (2 : ℕ) : ℝ) ^ (p / 2) = (b - a) ^ p := by
            rw [hsq_rpow (b - a) (p / 2) (le_of_lt hba_pos)]
            congr 1
            ring
          have htb : ((b - a) ^ (2 : ℕ) : ℝ) ^ (p / 2 - 1) =
              (b - a) ^ (p - 2) := by
            rw [hsq_rpow (b - a) (p / 2 - 1) (le_of_lt hba_pos)]
            congr 1
            ring
          rw [hta, htb] at ht
          have hdelta : z - ((b - a) ^ (2 : ℕ) : ℝ) = 2 * (a * b + c) := by
            rw [hnsq]
            ring
          rw [hdelta] at ht
          have ht' : z ^ (p / 2) ≤ (b - a) ^ p +
              p * (b - a) ^ (p - 2) * (a * b + c) := by
            calc
              z ^ (p / 2) ≤ (b - a) ^ p +
                  (p / 2) * (b - a) ^ (p - 2) * (2 * (a * b + c)) := ht
              _ = (b - a) ^ p +
                  p * (b - a) ^ (p - 2) * (a * b + c) := by ring
          have hrem : (b - a) ^ p + p * (b - a) ^ (p - 2) * (a * b + c) ≤
              a ^ p + p * a ^ (p - 2) * c +
                (2 : ℝ) ^ (2 - p) * b ^ p := by
            have hba_ge_a : a ≤ b - a := by linarith
            have hanti : AntitoneOn (fun t : ℝ => t ^ (p - 2)) (Set.Ioi 0) :=
              Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith [hp2])
            have hα_le : (b - a) ^ (p - 2) ≤ a ^ (p - 2) :=
              hanti (Set.mem_Ioi.mpr ha_pos') (Set.mem_Ioi.mpr hba_pos) hba_ge_a
            have hac_nonneg : 0 ≤ a * b + c := by linarith [hc_lower]
            have hα_mul : (b - a) ^ (p - 2) * (a * b + c) ≤
                a ^ (p - 2) * (a * b + c) :=
              mul_le_mul_of_nonneg_right hα_le hac_nonneg
            have hmid : p * (b - a) ^ (p - 2) * (a * b + c) ≤
                p * a ^ (p - 2) * (a * b + c) := by
              have h := mul_le_mul_of_nonneg_left hα_mul (le_of_lt hp0)
              simpa [mul_assoc] using h
            have hExp : a ^ (p - 2) * (a * b) = a ^ (p - 1) * b := by
              have har : a ^ (p - 2) * a = a ^ (p - 1) := by
                calc
                  a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by
                    rw [Real.rpow_one]
                  _ = a ^ ((p - 2) + 1) := by
                    rw [← Real.rpow_add ha_pos' (p - 2) (1 : ℝ)]
                  _ = a ^ (p - 1) := by
                    congr 1
                    ring
              calc
                a ^ (p - 2) * (a * b) = (a ^ (p - 2) * a) * b := by ring
                _ = a ^ (p - 1) * b := by rw [har]
            have hmid_rhs : p * a ^ (p - 2) * (a * b + c) =
                p * a ^ (p - 1) * b + p * a ^ (p - 2) * c := by
              calc
                p * a ^ (p - 2) * (a * b + c) =
                    p * (a ^ (p - 2) * (a * b)) + p * a ^ (p - 2) * c := by ring
                _ = p * (a ^ (p - 1) * b) + p * a ^ (p - 2) * c := by rw [hExp]
                _ = p * a ^ (p - 1) * b + p * a ^ (p - 2) * c := by ring
            rw [hmid_rhs] at hmid
            have hr2 : 2 ≤ b / a := by
              rw [le_div_iff₀ ha_pos']
              linarith
            have hEp := hEndpoint (b / a) hr2
            have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha_pos' p
            have hm := mul_le_mul_of_nonneg_left hEp (le_of_lt hap_pos)
            have hsubba : b / a - 1 = (b - a) / a := by
              field_simp [ne_of_gt ha_pos']
            have hba_divpow : ((b - a) / a) ^ p = (b - a) ^ p / a ^ p :=
              Real.div_rpow (le_of_lt hba_pos) (le_of_lt ha_pos') p
            have hterm1 : a ^ p * (b / a - 1) ^ p = (b - a) ^ p := by
              rw [hsubba, hba_divpow]
              field_simp [ne_of_gt hap_pos]
            have ha_div : a ^ p * (b / a) = a ^ (p - 1) * b := by
              have hsub_rpow : a ^ (p - 1) = a ^ p / a := by
                rw [Real.rpow_sub ha_pos' p 1, Real.rpow_one]
              rw [hsub_rpow]
              field_simp [ne_of_gt ha_pos']
            have hdiva_pow : a ^ p * (b / a) ^ p = b ^ p := by
              rw [← Real.mul_rpow (le_of_lt ha_pos')
                (div_nonneg hb_nonneg (le_of_lt ha_pos'))]
              have hab : a * (b / a) = b := by
                field_simp [ne_of_gt ha_pos']
              rw [hab]
            have hleft_simpl : a ^ p * ((b / a - 1) ^ p + p * (b / a)) =
                (b - a) ^ p + p * a ^ (p - 1) * b := by
              calc
                a ^ p * ((b / a - 1) ^ p + p * (b / a)) =
                    a ^ p * (b / a - 1) ^ p + p * (a ^ p * (b / a)) := by ring
                _ = (b - a) ^ p + p * (a ^ (p - 1) * b) := by
                  rw [hterm1, ha_div]
                _ = (b - a) ^ p + p * a ^ (p - 1) * b := by ring
            have hright_simpl : a ^ p * (1 + (2 : ℝ) ^ (2 - p) * (b / a) ^ p) =
                a ^ p + (2 : ℝ) ^ (2 - p) * b ^ p := by
              calc
                a ^ p * (1 + (2 : ℝ) ^ (2 - p) * (b / a) ^ p) =
                    a ^ p + (2 : ℝ) ^ (2 - p) * (a ^ p * (b / a) ^ p) := by ring
                _ = a ^ p + (2 : ℝ) ^ (2 - p) * b ^ p := by rw [hdiva_pow]
            rw [hleft_simpl, hright_simpl] at hm
            linarith
          linarith
      have hzpow : z ^ (p / 2) = ‖u + w‖ ^ p := by
        dsimp [z]
        rw [hsq_rpow ‖u + w‖ (p / 2) (norm_nonneg _)]
        congr 1
        ring
      have huw : u + w = u - γ • Z x := by simp [w, sub_eq_add_neg]
      have hc_eq : c = -γ * inner ℝ u (Z x) := by
        dsimp [c, w]
        rw [inner_neg_right, inner_smul_right]
        simp
      have hb_eq : b ^ p = γ ^ p * ‖Z x‖ ^ p := by
        have hbnorm : b = γ * ‖Z x‖ := by
          simp [b, w, norm_smul, abs_of_pos hγ]
        rw [hbnorm, Real.mul_rpow (le_of_lt hγ) (norm_nonneg _)]
      rw [hzpow, huw, hc_eq, hb_eq] at hkey
      have hrhs_eq : a ^ p + p * a ^ (p - 2) * (-γ * inner ℝ u (Z x)) +
          (2 : ℝ) ^ (2 - p) * (γ ^ p * ‖Z x‖ ^ p) =
          a ^ p - p * γ * a ^ (p - 2) * inner ℝ u (Z x) +
            (2 : ℝ) ^ (2 - p) * γ ^ p * ‖Z x‖ ^ p := by ring
      rw [hrhs_eq] at hkey
      simpa [a] using hkey
    let T : Vec d →L[ℝ] ℝ := innerSL ℝ u
    have hInnerInt : Integrable (fun x : 𝒳 => inner ℝ u (Z x)) ν := by
      have h := T.integrable_comp hZ_int
      simpa [T] using h
    have hmeanZ : ∫ x : 𝒳, Z x ∂ν = meanGrad ν H θ - meanGrad ν H θ' := by
      rw [show (fun x : 𝒳 => H θ x - H θ' x) = fun x => H θ x - H θ' x from rfl,
        integral_sub (hH_int θ) (hH_int θ')]
      rfl
    have hInnerInt_eq : ∫ x : 𝒳, inner ℝ u (Z x) ∂ν =
        inner ℝ u (meanGrad ν H θ - meanGrad ν H θ') := by
      calc
        ∫ x : 𝒳, inner ℝ u (Z x) ∂ν = T (∫ x : 𝒳, Z x ∂ν) :=
          ContinuousLinearMap.integral_comp_comm T hZ_int
        _ = inner ℝ u (meanGrad ν H θ - meanGrad ν H θ') := by
          simp [T, hmeanZ]
    have hmono : μ * ‖u‖ ^ (2 : ℕ) ≤
        inner ℝ u (meanGrad ν H θ - meanGrad ν H θ') := by
      have h := hμ_conv θ θ'
      simpa [u, real_inner_comm] using h
    have hInner_ge : μ * ‖u‖ ^ (2 : ℕ) ≤
        ∫ x : 𝒳, inner ℝ u (Z x) ∂ν := by
      simpa [hInnerInt_eq] using hmono
    have hZn : ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ L ^ p * ‖u‖ ^ p := by
      have hI_nonneg : 0 ≤ ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν :=
        integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (Z x)) p)
      have hroot_nonneg : 0 ≤ (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ (1 / p) :=
        Real.rpow_nonneg hI_nonneg _
      have hEq := hZ_memLp.eLpNorm_eq_integral_rpow_norm hq_ne0 hq_ne_top
      have hEq' : eLpNorm Z (ENNReal.ofReal p) ν =
          ENNReal.ofReal ((∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ (1 / p)) := by
        simpa [one_div, ENNReal.toReal_ofReal (le_of_lt hp0)] using hEq
      have hroot_le : (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ (1 / p) ≤ L * ‖u‖ := by
        have hE0 : eLpNorm Z (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (L * ‖u‖) := by
          simpa [Z, u] using hL_lip θ θ'
        rw [hEq'] at hE0
        have hE' : ENNReal.ofReal ((∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ (1 / p))
            ≤ ENNReal.ofReal (L * ‖u‖) := hE0
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE'
        rw [ENNReal.toReal_ofReal hroot_nonneg,
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hL) (norm_nonneg u))] at hto
        exact hto
      have hpow_le := Real.rpow_le_rpow hroot_nonneg hroot_le (le_of_lt hp0)
      have hleft : ((∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ (1 / p)) ^ p
          = ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν := by
        rw [← Real.rpow_mul hI_nonneg]
        have hpne : p ≠ 0 := ne_of_gt hp0
        rw [one_div, inv_mul_cancel₀ hpne, Real.rpow_one]
      have hright : (L * ‖u‖) ^ p = L ^ p * ‖u‖ ^ p :=
        Real.mul_rpow (le_of_lt hL) (norm_nonneg u)
      rwa [hleft, hright] at hpow_le
    have hmain : ∫ x : 𝒳, ‖u - γ • Z x‖ ^ p ∂ν ≤
        (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) * ‖u‖ ^ p := by
      let g : 𝒳 → ℝ := fun x =>
        ‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) * inner ℝ u (Z x) +
          (2 : ℝ) ^ (2 - p) * γ ^ p * ‖Z x‖ ^ p
      have hinnerSc : Integrable (fun x : 𝒳 =>
          p * γ * ‖u‖ ^ (p - 2) * inner ℝ u (Z x)) ν := by
        have h := hInnerInt.const_mul (p * γ * ‖u‖ ^ (p - 2))
        simpa using h
      have hnormSc : Integrable (fun x : 𝒳 =>
          (2 : ℝ) ^ (2 - p) * γ ^ p * ‖Z x‖ ^ p) ν := by
        have h := hZ_norm_int.const_mul ((2 : ℝ) ^ (2 - p) * γ ^ p)
        simpa using h
      have hg_int : Integrable g ν := by
        have hconst : Integrable (fun _ : 𝒳 => ‖u‖ ^ p) ν := integrable_const _
        exact (hconst.sub hinnerSc).add hnormSc
      have hLHS_meas : Measurable (fun x : 𝒳 => ‖u - γ • Z x‖ ^ p) := by
        measurability
      have hLHS_int : Integrable (fun x : 𝒳 => ‖u - γ • Z x‖ ^ p) ν := by
        refine hg_int.mono' hLHS_meas.aestronglyMeasurable ?_
        refine Eventually.of_forall (fun x => ?_)
        have hnonneg : 0 ≤ ‖u - γ • Z x‖ ^ p :=
          Real.rpow_nonneg (norm_nonneg _) p
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hpt x
      have hint_mono : ∫ x : 𝒳, ‖u - γ • Z x‖ ^ p ∂ν ≤ ∫ x : 𝒳, g x ∂ν :=
        integral_mono hLHS_int hg_int (fun x => hpt x)
      have hIntG : ∫ x : 𝒳, g x ∂ν =
          ‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) *
              (∫ x : 𝒳, inner ℝ u (Z x) ∂ν) +
            (2 : ℝ) ^ (2 - p) * γ ^ p *
              (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) := by
        have hsub_int : Integrable (fun x : 𝒳 =>
            ‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) * inner ℝ u (Z x)) ν := by
          exact (integrable_const _).sub hinnerSc
        change ∫ x : 𝒳, (‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) * inner ℝ u (Z x)) +
            ((2 : ℝ) ^ (2 - p) * γ ^ p * ‖Z x‖ ^ p) ∂ν = _
        rw [integral_add hsub_int hnormSc,
          integral_sub (integrable_const _) hinnerSc]
        rw [integral_const_mul, integral_const_mul]
        simp
      have hC1_nonneg : 0 ≤ p * γ * ‖u‖ ^ (p - 2) := by
        have h1 : 0 < p * γ := mul_pos hp0 hγ
        have h2 : 0 < ‖u‖ ^ (p - 2) := Real.rpow_pos_of_pos ha_pos _
        exact (mul_pos h1 h2).le
      have hC2_nonneg : 0 ≤ (2 : ℝ) ^ (2 - p) * γ ^ p := by
        have h1 : 0 < (2 : ℝ) ^ (2 - p) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have h2 : 0 < γ ^ p := Real.rpow_pos_of_pos hγ _
        exact (mul_pos h1 h2).le
      have hterm1 : -(p * γ * ‖u‖ ^ (p - 2)) *
            (∫ x : 𝒳, inner ℝ u (Z x) ∂ν) ≤
          -(p * γ * ‖u‖ ^ (p - 2)) * (μ * ‖u‖ ^ (2 : ℕ)) := by
        have h := mul_le_mul_of_nonneg_left hInner_ge hC1_nonneg
        linarith
      have hterm2 : ((2 : ℝ) ^ (2 - p) * γ ^ p) *
            (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ≤
          ((2 : ℝ) ^ (2 - p) * γ ^ p) * (L ^ p * ‖u‖ ^ p) :=
        mul_le_mul_of_nonneg_left hZn hC2_nonneg
      have hpowcomb : ‖u‖ ^ (p - 2) * ‖u‖ ^ (2 : ℝ) = ‖u‖ ^ p := by
        rw [← Real.rpow_add ha_pos]
        congr 1
        ring
      have hC1_comb : (p * γ * ‖u‖ ^ (p - 2)) * (μ * ‖u‖ ^ (2 : ℕ)) =
          p * γ * μ * ‖u‖ ^ p := by
        rw [show ‖u‖ ^ (2 : ℕ) = ‖u‖ ^ (2 : ℝ) by rw [Real.rpow_two]]
        calc
          (p * γ * ‖u‖ ^ (p - 2)) * (μ * ‖u‖ ^ (2 : ℝ))
              = p * γ * μ * (‖u‖ ^ (p - 2) * ‖u‖ ^ (2 : ℝ)) := by ring
          _ = p * γ * μ * ‖u‖ ^ p := by rw [hpowcomb]
      have hRHS_alg : ‖u‖ ^ p -
            (p * γ * ‖u‖ ^ (p - 2)) * (μ * ‖u‖ ^ (2 : ℕ)) +
            ((2 : ℝ) ^ (2 - p) * γ ^ p) * (L ^ p * ‖u‖ ^ p) =
          (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) * ‖u‖ ^ p := by
        rw [hC1_comb]
        ring
      calc
        ∫ x : 𝒳, ‖u - γ • Z x‖ ^ p ∂ν ≤ ∫ x : 𝒳, g x ∂ν := hint_mono
        _ = ‖u‖ ^ p - p * γ * ‖u‖ ^ (p - 2) *
              (∫ x : 𝒳, inner ℝ u (Z x) ∂ν) +
            (2 : ℝ) ^ (2 - p) * γ ^ p * (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) := hIntG
        _ ≤ ‖u‖ ^ p - (p * γ * ‖u‖ ^ (p - 2)) * (μ * ‖u‖ ^ (2 : ℕ)) +
            ((2 : ℝ) ^ (2 - p) * γ ^ p) * (L ^ p * ‖u‖ ^ p) := by
              linarith
        _ = (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) * ‖u‖ ^ p :=
              hRHS_alg
    have hupd : ∀ x : 𝒳,
        sgdUpdate H γ x θ - sgdUpdate H γ x θ' = u - γ • Z x := by
      intro x
      simp [sgdUpdate, u, Z, smul_sub]
      abel
    have hpow : rhoPow p μ L γ = 1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p := by
      simp [rhoPow, hp2]
    calc
      ∫ x : 𝒳, ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ∂ν
          = ∫ x : 𝒳, ‖u - γ • Z x‖ ^ p ∂ν := by
              congr 1
              funext x
              rw [hupd x]
      _ ≤ (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) * ‖u‖ ^ p := hmain
      _ = rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by rw [hpow]
  /- @proof-region region.target-node.session.6c900953a1d82803 end -/

end Statlib.Imported

