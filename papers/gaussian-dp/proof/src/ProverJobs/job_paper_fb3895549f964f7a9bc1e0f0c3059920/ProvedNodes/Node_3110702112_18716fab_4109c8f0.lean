import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2412950199_ca2331a3_200aa2e6

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem shadow_functional_identities_18716fab : ∀ (f : ℝ → ℝ)
    (hsym : IsSymmetricTradeOff f)
    (hk3 : kappa3 f < (⊤ : ℝ≥0∞)),
    IntegrableOn
        (fun x : ℝ => (-deriv f (1 - x)) * Real.log (-deriv f (1 - x)))
        (Set.Ioo (0 : ℝ) 1) volume ∧
    IntegrableOn
        (fun x : ℝ => (-deriv f (1 - x)) * (Real.log (-deriv f (1 - x))) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume ∧
    IntegrableOn
        (fun x : ℝ =>
          (-deriv f (1 - x)) *
            |Real.log (-deriv f (1 - x)) -
              (∫ y in Set.Ioo (0 : ℝ) 1,
                (-deriv f (1 - y)) * Real.log (-deriv f (1 - y)))| ^ 3)
        (Set.Ioo (0 : ℝ) 1) volume ∧
    kl f < (⊤ : ℝ≥0∞) ∧
    kappa2 f < (⊤ : ℝ≥0∞) ∧
    barKappa3 f < (⊤ : ℝ≥0∞) ∧
    (kl f).toReal =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (-deriv f (1 - x)) * Real.log (-deriv f (1 - x))) ∧
    (kappa2 f).toReal =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (-deriv f (1 - x)) * (Real.log (-deriv f (1 - x))) ^ 2) ∧
    (barKappa3 f).toReal =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (-deriv f (1 - x)) *
          |Real.log (-deriv f (1 - x)) -
            (∫ y in Set.Ioo (0 : ℝ) 1,
              (-deriv f (1 - y)) * Real.log (-deriv f (1 - y)))| ^ 3) := by
  /- @proof-region region.target-node.session.15e1d222fc0dc886 begin -/
  intro f hsym hk3
  obtain ⟨hf0, hf1, hmono_ae, hpos_ae, hDint, hDInt, hDlint, hprob, htrade,
    hlogint, hklfin, hk2fin, hbk3fin, hkl_formula, hkl_nonneg,
    hk2_formula, hbk3_formula, hnonneg⟩ :=
    finite_tradeoff_canonical_density_ca2331a3 f hsym hk3
  have hfx_mem : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha
    have hAne : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ a}.Nonempty :=
      ⟨1, ⟨by norm_num, by norm_num⟩, by simpa [hf1] using ha.1⟩
    have hbdd : BddBelow {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ a} :=
      ⟨0, fun t ht => ht.1.1⟩
    rw [hsym.2 a ha]
    refine ⟨?_, ?_⟩
    · exact le_csInf hAne (fun t ht => ht.1.1)
    · exact csInf_le hbdd ⟨⟨by norm_num, by norm_num⟩, by simpa [hf1] using ha.1⟩
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    rw [hsym.2 a ha, hsym.2 b hb]
    unfold tradeOffInv
    have hAne : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ a}.Nonempty :=
      ⟨1, ⟨by norm_num, by norm_num⟩, by simpa [hf1] using ha.1⟩
    have hbdd : BddBelow {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ b} :=
      ⟨0, fun t ht => ht.1.1⟩
    apply le_csInf hAne
    intro t ht
    exact csInf_le hbdd ⟨ht.1, le_trans ht.2 hab⟩
  have hstrict : ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo (0 : ℝ) 1 →
      y ∈ Set.Ioo (0 : ℝ) 1 → x < y → f y < f x := by
    intro x y hx hy hxy
    have hxyIcc_x : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hxyIcc_y : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hle : f y ≤ f x := hanti hxyIcc_x hxyIcc_y (le_of_lt hxy)
    refine lt_of_le_of_ne hle ?_
    intro hEq
    have hzero_on : ∀ z ∈ Set.Ioo x y, deriv f z = 0 := by
      intro z hz
      have hloc : ∀ w ∈ Set.Ioo x y, f w = f x := by
        intro w hw
        have hwIcc : w ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (lt_trans hx.1 hw.1), le_of_lt (lt_trans hw.2 hy.2)⟩
        have hwx : f w ≤ f x := hanti hxyIcc_x hwIcc (le_of_lt hw.1)
        have hwy : f y ≤ f w := hanti hwIcc hxyIcc_y (le_of_lt hw.2)
        exact le_antisymm hwx (hEq ▸ hwy)
      have heq_nhds : f =ᶠ[𝓝 z] fun _ : ℝ => f x :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) (fun w hw => hloc w hw)
      have hderiv_eq : deriv f z = deriv (fun _ : ℝ => f x) z :=
        heq_nhds.deriv_eq
      simpa using hderiv_eq
    have hP : ∀ᵐ z ∂volume, z ∈ Set.Ioo (0 : ℝ) 1 →
        (deriv f z ≤ 0 ∧ deriv f z ≠ 0) :=
      (ae_restrict_iff' measurableSet_Ioo).mp hmono_ae
    have hnull0 : volume {z : ℝ |
        ¬(z ∈ Set.Ioo (0 : ℝ) 1 → (deriv f z ≤ 0 ∧ deriv f z ≠ 0))} = 0 :=
      (ae_iff).mp hP
    have hsub : Set.Ioo x y ⊆ {z : ℝ |
        ¬(z ∈ Set.Ioo (0 : ℝ) 1 → (deriv f z ≤ 0 ∧ deriv f z ≠ 0))} := by
      intro z hz hIMP
      have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hx.1 hz.1, lt_trans hz.2 hy.2⟩
      have hzP := hIMP hz01
      exact hzP.2 (hzero_on z hz)
    have hnullI : volume (Set.Ioo x y) = 0 :=
      measure_mono_null hsub hnull0
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo x y) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
    exact hpos.ne' hnullI
  have htoInterval : ∀ (g : ℝ → ℝ),
      (∫ x in Set.Ioo (0 : ℝ) 1, g x) = ∫ x in (0 : ℝ)..1, g x := by
    intro g
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hDInt_deriv : (∫ x in Set.Ioo (0 : ℝ) 1, -deriv f x) = 1 := by
    calc
      _ = ∫ x in (0 : ℝ)..1, -deriv f x := htoInterval _
      _ = ∫ x in (0 : ℝ)..1, -deriv f (1 - x) := by
        symm
        simpa using intervalIntegral.integral_comp_sub_left
          (fun x : ℝ => -deriv f x) (1 : ℝ)
      _ = ∫ x in Set.Ioo (0 : ℝ) 1, -deriv f (1 - x) :=
        (htoInterval _).symm
      _ = 1 := hDInt
  have hIntervalIntegrable_deriv : ∀ ⦃a b : ℝ⦄,
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun x : ℝ => -deriv f x) volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc ha hb
    have hmono_g : MonotoneOn (fun x : ℝ => -f x) (Set.uIcc a b) := by
      intro x hx y hy hxy
      have hanti' := hanti (hsub hx) (hsub hy) hxy
      linarith
    simpa using hmono_g.intervalIntegrable_deriv
  have hbound : ∀ ⦃a b : ℝ⦄,
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ (∫ x in a..b, -deriv f x) ∧
        (∫ x in a..b, -deriv f x) ≤ f a - f b := by
    intro a b ha hb hab
    have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc ha hb
    have hmono_g : MonotoneOn (fun x : ℝ => -f x) (Set.uIcc a b) := by
      intro x hx y hy hxy
      have hanti' := hanti (hsub hx) (hsub hy) hxy
      linarith
    have hmem := hmono_g.intervalIntegral_deriv_mem_uIcc
    have hsubn : 0 ≤ f a - f b := sub_nonneg.mpr (hanti ha hb hab)
    have hmem' : -(∫ x in a..b, deriv f x) ∈ Set.Icc (0 : ℝ) (f a - f b) := by
      have hmem1 : -(∫ x in a..b, deriv f x) ∈
          Set.uIcc (0 : ℝ) (-f b - -f a) := by
        simpa using hmem
      have hEq : -f b - -f a = f a - f b := by ring
      rw [hEq, Set.uIcc_of_le hsubn] at hmem1
      exact hmem1
    have hint_neg : (∫ x in a..b, -deriv f x) = -(∫ x in a..b, deriv f x) := by
      simp
    rw [hint_neg]
    exact hmem'
  have htotalInt : (∫ x in (0 : ℝ)..1, -deriv f x) = 1 := by
    rw [← htoInterval (fun x : ℝ => -deriv f x)]
    exact hDInt_deriv
  have hF_eq : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      f c = 1 - ∫ x in (0 : ℝ)..c, -deriv f x := by
    intro c hc
    by_cases hc0 : c = 0
    · subst c
      simp [hf0]
    by_cases hc1 : c = 1
    · subst c
      rw [htotalInt]
      simp [hf1]
    have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0), lt_of_le_of_ne hc.2 hc1⟩
    have h0c : 0 ≤ (∫ x in (0 : ℝ)..c, -deriv f x) ∧
        (∫ x in (0 : ℝ)..c, -deriv f x) ≤ f 0 - f c :=
      hbound (by norm_num) hc hc.1
    have hc1b : 0 ≤ (∫ x in c..1, -deriv f x) ∧
        (∫ x in c..1, -deriv f x) ≤ f c - f 1 :=
      hbound hc (by norm_num) hc.2
    have hint0c : IntervalIntegrable (fun x : ℝ => -deriv f x) volume 0 c :=
      hIntervalIntegrable_deriv (by norm_num) hc
    have hintc1 : IntervalIntegrable (fun x : ℝ => -deriv f x) volume c 1 :=
      hIntervalIntegrable_deriv hc (by norm_num)
    have haddsplit : (∫ x in (0 : ℝ)..c, -deriv f x) +
        (∫ x in c..1, -deriv f x) = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint0c hintc1,
        htotalInt]
    have hleft_eq : (∫ x in (0 : ℝ)..c, -deriv f x) = 1 - f c := by
      linarith [h0c.2, hc1b.2, hf0, hf1]
    linarith
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hint01 : IntervalIntegrable (fun x : ℝ => -deriv f x) volume 0 1 :=
      hIntervalIntegrable_deriv (by norm_num) (by norm_num)
    have hACprim : AbsolutelyContinuousOnInterval
        (fun x : ℝ => ∫ v in (0 : ℝ)..x, -deriv f v) 0 1 :=
      hint01.absolutelyContinuousOnInterval_intervalIntegral
        (by simp : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1)
    have hcontF : ContinuousOn
        (fun x : ℝ => 1 - ∫ v in (0 : ℝ)..x, -deriv f v)
        (Set.Icc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using
        continuousOn_const.sub hACprim.continuousOn
    exact hcontF.congr (fun x hx => hF_eq x hx)

  have hf_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    have hmem := hfx_mem x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne (by simpa using hmem.1) ?_
      intro hEq
      have hEq' : f x = 0 := hEq.symm
      let z : ℝ := (x + 1) / 2
      have hz : z ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor <;> simp [z] <;> linarith [hx.1, hx.2]
      have hxz : x < z := by simp [z]; linarith [hx.2]
      have hlt := hstrict hx hz hxz
      have hzmem := hfx_mem z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      rw [hEq'] at hlt
      linarith [hzmem.1]
    · refine lt_of_le_of_ne (by simpa using hmem.2) ?_
      intro hEq
      let z : ℝ := x / 2
      have hz : z ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor <;> simp [z] <;> linarith [hx.1, hx.2]
      have hzx : z < x := by simp [z]; linarith [hx.1]
      have hlt := hstrict hz hx hzx
      have hzmem := hfx_mem z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      rw [hEq] at hlt
      linarith [hzmem.2]
  have hinv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f (f x) = x := by
    intro x hx
    let A : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ x}
    have hAclosed : IsClosed A := by
      have hpre := hcont.preimage_isClosed_of_isClosed
        (t := Set.Iic x) isClosed_Icc (isClosed_Iic (a := x))
      simpa [A, Set.preimage, Set.mem_inter_iff] using hpre
    have hAne : A.Nonempty :=
      ⟨1, ⟨by norm_num, by norm_num⟩, by simpa [hf1] using le_of_lt hx.1⟩
    have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    have hycs : f x = sInf A := by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      simpa [A, tradeOffInv] using (hsym.2 x hxIcc)
    have hyA : f x ∈ A := by
      rw [hycs]
      exact hAclosed.csInf_mem hAne hAbdd
    have hyIoo : f x ∈ Set.Ioo (0 : ℝ) 1 := hf_Ioo x hx
    have hy0 : 0 < f x := hyIoo.1
    have hy1 : f x < 1 := hyIoo.2
    refine le_antisymm hyA.2 ?_
    by_contra hnot
    have hflt : f (f x) < x := lt_of_not_ge hnot
    have hcat : ContinuousAt f (f x) :=
      hcont.continuousAt (Icc_mem_nhds hy0 hy1)
    have hIic : Set.Iic x ∈ 𝓝 (f (f x)) := Iic_mem_nhds hflt
    have hpre_mem : f ⁻¹' Set.Iic x ∈ 𝓝 (f x) := hcat hIic
    rw [Metric.mem_nhds_iff] at hpre_mem
    obtain ⟨ε, hεpos, hball⟩ := hpre_mem
    let δ : ℝ := min ε (f x)
    have hδpos : 0 < δ := lt_min hεpos hy0
    let t : ℝ := f x - δ / 2
    have ht_lt : t < f x := by
      simp [t]
      positivity
    have ht_pos : 0 < t := by
      have hδle : δ ≤ f x := min_le_right _ _
      have hhalf : δ / 2 < f x := by linarith
      simpa [t] using sub_pos.mpr hhalf
    have ht_le1 : t ≤ 1 := le_of_lt (lt_trans ht_lt hy1)
    have ht_ball : t ∈ Metric.ball (f x) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hdiff : t - f x = -(δ / 2) := by simp [t]
      rw [hdiff, abs_neg, abs_of_pos (by positivity : 0 < δ / 2)]
      have hδle : δ ≤ ε := min_le_left _ _
      linarith
    have htpre := hball ht_ball
    have htA : t ∈ A := by
      exact ⟨⟨le_of_lt ht_pos, ht_le1⟩, htpre⟩
    have hle_t : sInf A ≤ t := csInf_le hAbdd htA
    linarith
  have hderiv_inv : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      deriv f (f x) * deriv f x = 1 := by
    have hmem_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    refine (hmem_ae.and hmono_ae).mono ?_
    rintro x ⟨hx, hderiv_prop⟩
    have hxdiff : DifferentiableAt ℝ f x := by
      by_contra hnd
      have hd0 : deriv f x = 0 := deriv_zero_of_not_differentiableAt hnd
      exact hderiv_prop.2 hd0
    have hdx : HasDerivAt f (deriv f x) x := hxdiff.hasDerivAt
    have hyIoo : f x ∈ Set.Ioo (0 : ℝ) 1 := hf_Ioo x hx
    have hfinv : f (f x) = x := hinv x hx
    have hinverse_deriv : HasDerivAt f (deriv f x)⁻¹ (f x) :=
      HasDerivAt.of_local_left_inverse
        (hcont.continuousAt (Icc_mem_nhds hyIoo.1 hyIoo.2))
        (by simpa [hfinv] using hdx)
        hderiv_prop.2
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyIoo)
          (fun y hy => hinv y hy))
    have hderiv_at_fx : deriv f (f x) = (deriv f x)⁻¹ :=
      hinverse_deriv.deriv
    rw [hderiv_at_fx]
    exact inv_mul_cancel₀ hderiv_prop.2
  have hchange : ∀ (g : ℝ → ℝ),
      IntegrableOn (fun x : ℝ => g (1 - f x)) (Set.Ioo (0 : ℝ) 1) volume →
      IntegrableOn (fun z : ℝ => (-deriv f (1 - z)) * g z)
        (Set.Ioo (0 : ℝ) 1) volume ∧
      (∫ z in Set.Ioo (0 : ℝ) 1, (-deriv f (1 - z)) * g z) =
        (∫ x in Set.Ioo (0 : ℝ) 1, g (1 - f x)) := by
    intro g hg
    let S : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ {x : ℝ | deriv f x ≠ 0}
    have hDmeas : MeasurableSet {x : ℝ | deriv f x ≠ 0} := by
      have h0 : MeasurableSet {x : ℝ | deriv f x = 0} :=
        (measurable_deriv f) (measurableSet_singleton (0 : ℝ))
      convert h0.compl using 1
    have hSmeas : MeasurableSet S :=
      measurableSet_Ioo.inter hDmeas
    have hSanti : AntitoneOn f S := by
      intro x hx y hy hxy
      exact hanti ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
        ⟨le_of_lt hy.1.1, le_of_lt hy.1.2⟩ hxy
    have hSderiv : ∀ x ∈ S, HasDerivWithinAt f (deriv f x) S x := by
      intro x hx
      have hxne : deriv f x ≠ 0 := by simpa using hx.2
      have hxdiff : DifferentiableAt ℝ f x := by
        by_contra hnd
        have hd0 : deriv f x = 0 := deriv_zero_of_not_differentiableAt hnd
        exact hxne hd0
      exact hxdiff.hasDerivAt.hasDerivWithinAt
    have hSformula : ∀ H : ℝ → ℝ,
        (∫ x in f '' S, H x) = ∫ x in S, (-deriv f x) * H (f x) := by
      intro H
      simpa [smul_eq_mul] using
        MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitone
          (F := ℝ) hSmeas hSderiv hSanti H
    have hS_int : (∫ x in S, -deriv f x) = 1 := by
      let G : ℝ → ℝ :=
        fun x => if x ∈ Set.Ioo (0 : ℝ) 1 then -deriv f x else 0
      have hSG : (∫ x in S, G x) = ∫ x, G x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) 1
        · have hzero : deriv f x = 0 := by
            by_contra hne
            exact hx ⟨hxIoo, hne⟩
          simp only [G]
          rw [if_pos hxIoo]
          simp [hzero]
        · simp only [G]
          rw [if_neg hxIoo]
      have hS_congr : (∫ x in S, G x) = ∫ x in S, -deriv f x := by
        apply setIntegral_congr_fun hSmeas
        intro x hx
        simp only [G]
        rw [if_pos hx.1]
      have hIooG : (∫ x in Set.Ioo (0 : ℝ) 1, G x) = ∫ x, G x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [G]
        rw [if_neg hx]
      have hIoo_congr : (∫ x in Set.Ioo (0 : ℝ) 1, G x) =
          ∫ x in Set.Ioo (0 : ℝ) 1, -deriv f x := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        simp only [G]
        rw [if_pos hx]
      rw [← hS_congr, hSG, ← hIooG, hIoo_congr]
      exact hDInt_deriv
    have hConstFormula : (∫ x in f '' S, (1 : ℝ)) = 1 := by
      rw [hSformula (fun _ : ℝ => (1 : ℝ))]
      simpa using hS_int
    have hImgReal : volume.real (f '' S) = 1 := by
      have h := hConstFormula
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at h
      exact h
    have hImg_subset : f '' S ⊆ Set.Ioo (0 : ℝ) 1 := by
      rintro y ⟨x, hx, rfl⟩
      exact hf_Ioo x hx.1
    have hImg_measurable : MeasurableSet (f '' S) := by
      have hcontIoo : ContinuousOn f (Set.Ioo (0 : ℝ) 1) :=
        hcont.mono (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
      let eIoo : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1 :=
        { toFun := fun x => ⟨f x, hf_Ioo x x.2⟩
          invFun := fun x => ⟨f x, hf_Ioo x x.2⟩
          left_inv := by
            intro x
            apply Subtype.ext
            exact hinv x x.2
          right_inv := by
            intro x
            apply Subtype.ext
            exact hinv x x.2
          continuous_toFun := by
            exact (continuousOn_iff_continuous_restrict.mp hcontIoo).subtype_mk
              (fun x => hf_Ioo x x.2)
          continuous_invFun := by
            exact (continuousOn_iff_continuous_restrict.mp hcontIoo).subtype_mk
              (fun x => hf_Ioo x x.2) }
      let Ssub : Set (Set.Ioo (0 : ℝ) 1) := {x | (x : ℝ) ∈ S}
      have hSsub : MeasurableSet Ssub :=
        hSmeas.preimage continuous_subtype_val.measurable
      have heMeas : MeasurableEmbedding eIoo := eIoo.measurableEmbedding
      have hImgSub : MeasurableSet (eIoo '' Ssub) :=
        heMeas.measurableSet_image.mpr hSsub
      have hvalMeas : MeasurableEmbedding
          (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) :=
        MeasurableEmbedding.subtype_coe (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      have heqImage : f '' S =
          (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' (eIoo '' Ssub) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨f x, hf_Ioo x hx.1⟩, ?_, rfl⟩
          refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
          exact hx
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w.1, hw, rfl⟩
      rw [heqImage]
      exact hvalMeas.measurableSet_image.mpr hImgSub
    have hImg_compl_null : volume (Set.Ioo (0 : ℝ) 1 \ f '' S) = 0 := by
      have hIooReal : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
        simp [MeasureTheory.Measure.real, Real.volume_Ioo]
      have htop : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
        simp [Real.volume_Ioo]
      have hdiffReal : volume.real (Set.Ioo (0 : ℝ) 1 \ f '' S) = 0 := by
        rw [MeasureTheory.measureReal_diff hImg_subset hImg_measurable htop]
        rw [hIooReal, hImgReal]
        norm_num
      have hdiff_fin : volume (Set.Ioo (0 : ℝ) 1 \ f '' S) ≠ ⊤ := by
        have hle : volume (Set.Ioo (0 : ℝ) 1 \ f '' S) ≤
            volume (Set.Ioo (0 : ℝ) 1) :=
          measure_mono (Set.diff_subset)
        exact ne_top_of_le_ne_top htop hle
      exact (MeasureTheory.measureReal_eq_zero_iff hdiff_fin).mp hdiffReal
    have hNS_null : volume (Set.Ioo (0 : ℝ) 1 \ S) = 0 := by
      have hP : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → deriv f x ≠ 0 := by
        have hmono_ne : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            deriv f x ≠ 0 := hmono_ae.mono (fun _ hx => hx.2)
        exact (ae_restrict_iff' measurableSet_Ioo).mp hmono_ne
      have hnull0 : volume {x : ℝ |
          ¬(x ∈ Set.Ioo (0 : ℝ) 1 → deriv f x ≠ 0)} = 0 :=
        (ae_iff).mp hP
      have hEqSet : Set.Ioo (0 : ℝ) 1 \ S =
          {x : ℝ | ¬(x ∈ Set.Ioo (0 : ℝ) 1 → deriv f x ≠ 0)} := by
        ext x
        simp [S, and_assoc]
      rw [hEqSet]
      exact hnull0
    have hS_ae : S =ᶠ[ae volume] Set.Ioo (0 : ℝ) 1 := by
      apply MeasureTheory.ae_eq_set.mpr
      constructor
      · have hdiff : S \ Set.Ioo (0 : ℝ) 1 = ∅ := by
          apply Set.diff_eq_empty.mpr
          intro x hx
          exact hx.1
        rw [hdiff]
        simp
      · exact hNS_null
    have hImg_ae : f '' S =ᶠ[ae volume] Set.Ioo (0 : ℝ) 1 := by
      apply MeasureTheory.ae_eq_set.mpr
      constructor
      · have hdiff : f '' S \ Set.Ioo (0 : ℝ) 1 = ∅ := by
          ext y
          constructor
          · rintro ⟨hy, hnot⟩
            exact hnot (hImg_subset hy)
          · simp
        rw [hdiff]
        simp
      · exact hImg_compl_null
    have hAux : ∀ H : ℝ → ℝ, IntegrableOn H (Set.Ioo (0 : ℝ) 1) volume →
        IntegrableOn (fun x : ℝ => (-deriv f x) * H (f x))
          (Set.Ioo (0 : ℝ) 1) volume ∧
        (∫ u in Set.Ioo (0 : ℝ) 1, H u) =
          ∫ x in Set.Ioo (0 : ℝ) 1, (-deriv f x) * H (f x) := by
      intro H hH
      have hHimg : IntegrableOn H (f '' S) volume := hH.mono_set hImg_subset
      have hForS_smul :=
        (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
          hSmeas hSderiv hSanti H).mp hHimg
      have hForS : IntegrableOn (fun x : ℝ => (-deriv f x) * H (f x)) S volume := by
        simpa [smul_eq_mul] using hForS_smul
      have hForIoo : IntegrableOn (fun x : ℝ => (-deriv f x) * H (f x))
          (Set.Ioo (0 : ℝ) 1) volume :=
        (MeasureTheory.integrableOn_congr_set_ae hS_ae).mp hForS
      refine ⟨hForIoo, ?_⟩
      calc
        ∫ u in Set.Ioo (0 : ℝ) 1, H u = ∫ u in f '' S, H u :=
          (MeasureTheory.setIntegral_congr_set hImg_ae).symm
        _ = ∫ x in S, (-deriv f x) * H (f x) := hSformula H
        _ = ∫ x in Set.Ioo (0 : ℝ) 1, (-deriv f x) * H (f x) :=
          MeasureTheory.setIntegral_congr_set hS_ae
    let H : ℝ → ℝ := fun u => g (1 - f u)
    have hH_int : IntegrableOn H (Set.Ioo (0 : ℝ) 1) volume := hg
    obtain ⟨hT1_int, hInt_H⟩ := hAux H hH_int
    let T : ℝ → ℝ := fun x => (-deriv f x) * g (1 - x)
    have hT1T : Set.EqOn (fun x : ℝ => (-deriv f x) * H (f x)) T
        (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      simp only [T, H]
      rw [hinv x hx]
    have hT_int : IntegrableOn T (Set.Ioo (0 : ℝ) 1) volume :=
      hT1_int.congr_fun hT1T measurableSet_Ioo
    have hInt_T : (∫ u in Set.Ioo (0 : ℝ) 1, H u) =
        ∫ x in Set.Ioo (0 : ℝ) 1, T x := by
      rw [hInt_H]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      exact hT1T hx
    have hInt_reflect : (∫ x in Set.Ioo (0 : ℝ) 1, T x) =
        ∫ z in Set.Ioo (0 : ℝ) 1, (-deriv f (1 - z)) * g z := by
      calc
        ∫ x in Set.Ioo (0 : ℝ) 1, T x =
            ∫ x in (0 : ℝ)..1, T x := htoInterval T
        _ = ∫ x in (0 : ℝ)..1, T (1 - x) := by
          symm
          simpa using intervalIntegral.integral_comp_sub_left T (1 : ℝ)
        _ = ∫ x in (0 : ℝ)..1, (-deriv f (1 - x)) * g x := by
          congr 1
          ext x
          simp [T]
        _ = ∫ z in Set.Ioo (0 : ℝ) 1, (-deriv f (1 - z)) * g z :=
          (htoInterval (fun z : ℝ => (-deriv f (1 - z)) * g z)).symm
    have hWeighted_int : IntegrableOn
        (fun z : ℝ => (-deriv f (1 - z)) * g z)
        (Set.Ioo (0 : ℝ) 1) volume := by
      let Tind : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) T
      have hTind_on : IntegrableOn Tind (Set.Ioo (0 : ℝ) 1) volume := by
        apply hT_int.congr_fun ?_ measurableSet_Ioo
        intro x hx
        simp [Tind, Set.indicator_of_mem hx]
      have hsupp : Function.support Tind ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        by_contra hnot
        exact hx (by simp [Tind, Set.indicator_of_notMem hnot])
      have hTind_int : Integrable Tind volume :=
        (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp hTind_on
      have href_int : Integrable (fun x : ℝ => Tind (1 - x)) volume :=
        (MeasureTheory.integrable_comp_sub_left (f := Tind) (g := (1 : ℝ))).mpr
          hTind_int
      have href_on : IntegrableOn (fun x : ℝ => Tind (1 - x))
          (Set.Ioo (0 : ℝ) 1) volume := href_int.integrableOn
      have hEqRef : Set.EqOn (fun x : ℝ => Tind (1 - x))
          (fun z : ℝ => (-deriv f (1 - z)) * g z) (Set.Ioo (0 : ℝ) 1) := by
        intro z hz
        have hmem : 1 - z ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        simp [Tind, T, Set.indicator_of_mem hmem]
      exact href_on.congr_fun hEqRef measurableSet_Ioo
    refine ⟨hWeighted_int, ?_⟩
    rw [← hInt_reflect]
    rw [← hInt_T]
  have hIntegrable_reflect : ∀ h : ℝ → ℝ,
      IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume ↔
        IntegrableOn (fun x : ℝ => h (1 - x)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hforward : ∀ h : ℝ → ℝ,
        IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume →
          IntegrableOn (fun x : ℝ => h (1 - x)) (Set.Ioo (0 : ℝ) 1) volume := by
      intro h hh
      let hi : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) h
      have hion : IntegrableOn hi (Set.Ioo (0 : ℝ) 1) volume := by
        apply hh.congr_fun ?_ measurableSet_Ioo
        intro x hx
        simp [hi, Set.indicator_of_mem hx]
      have hsupp : Function.support hi ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        by_contra hnot
        exact hx (by simp [hi, Set.indicator_of_notMem hnot])
      have hglob : Integrable hi volume :=
        (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp hion
      have href : Integrable (fun x : ℝ => hi (1 - x)) volume :=
        (MeasureTheory.integrable_comp_sub_left (f := hi) (g := (1 : ℝ))).mpr hglob
      have href_on : IntegrableOn (fun x : ℝ => hi (1 - x))
          (Set.Ioo (0 : ℝ) 1) volume := href.integrableOn
      have hEq : Set.EqOn (fun x : ℝ => hi (1 - x))
          (fun x : ℝ => h (1 - x)) (Set.Ioo (0 : ℝ) 1) := by
        intro x hx
        have hmem : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor <;> linarith [hx.1, hx.2]
        simp [hi, Set.indicator_of_mem hmem]
      exact href_on.congr_fun hEq measurableSet_Ioo
    intro h
    constructor
    · exact hforward h
    · intro hh
      have hh2 := hforward (fun y : ℝ => h (1 - y)) hh
      have hfun : (fun x : ℝ => h (1 - (1 - x))) = fun x : ℝ => h x := by
        ext x
        ring_nf
      rwa [hfun] at hh2
  have hIntegral_reflect : ∀ h : ℝ → ℝ,
      (∫ x in Set.Ioo (0 : ℝ) 1, h x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, h (1 - x) := by
    intro h
    calc
      ∫ x in Set.Ioo (0 : ℝ) 1, h x = ∫ x in (0 : ℝ)..1, h x :=
        htoInterval h
      _ = ∫ x in (0 : ℝ)..1, h (1 - x) := by
        symm
        simpa using intervalIntegral.integral_comp_sub_left h (1 : ℝ)
      _ = ∫ x in Set.Ioo (0 : ℝ) 1, h (1 - x) :=
        (htoInterval (fun x : ℝ => h (1 - x))).symm
  have hlog_abs_neg_int : IntegrableOn
      (fun x : ℝ => |Real.log (-deriv f x)|) (Set.Ioo (0 : ℝ) 1) volume := by
    have hEq_ae : (fun x : ℝ => |Real.log (|deriv f x|)|) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ => |Real.log (-deriv f x)|) :=
      hmono_ae.mono (fun x hx => by
        have hlt : deriv f x < 0 := lt_of_le_of_ne hx.1 hx.2
        dsimp only
        rw [abs_of_neg hlt])
    exact (MeasureTheory.integrable_congr hEq_ae).mp hlogint
  have hlog_int_deriv : IntegrableOn
      (fun x : ℝ => Real.log (-deriv f x)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => Real.log (-deriv f x))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      apply Measurable.aestronglyMeasurable
      exact Real.measurable_log.comp ((measurable_deriv f).neg)
    have hn : IntegrableOn (fun x : ℝ => ‖Real.log (-deriv f x)‖)
        (Set.Ioo (0 : ℝ) 1) volume := by
      simpa [Real.norm_eq_abs] using hlog_abs_neg_int
    exact (MeasureTheory.integrable_norm_iff hmeas).mp hn
  have hlog_Df_int : IntegrableOn
      (fun x : ℝ => Real.log (-deriv f (1 - x))) (Set.Ioo (0 : ℝ) 1) volume :=
    (hIntegrable_reflect (fun x : ℝ => Real.log (-deriv f x))).mp hlog_int_deriv
  have hcomp_log_ae : (fun x : ℝ => Real.log (-deriv f (1 - (1 - f x)))) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ => -Real.log (-deriv f x)) := by
    refine (hderiv_inv.and hmono_ae).mono ?_
    rintro x ⟨hprod, hx⟩
    dsimp only
    have hsub : 1 - (1 - f x) = f x := by ring
    rw [hsub]
    have hnega : (-deriv f x) ≠ 0 := by
      simpa using hx.2
    have hnegmul : (-deriv f (f x)) * (-deriv f x) = 1 := by
      rw [show (-deriv f (f x)) * (-deriv f x) =
        deriv f (f x) * deriv f x by ring, hprod]
    have hminus_eq : -deriv f (f x) = (-deriv f x)⁻¹ := by
      calc
        -deriv f (f x) =
            ((-deriv f (f x)) * (-deriv f x)) * (-deriv f x)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hnega, mul_one]
        _ = 1 * (-deriv f x)⁻¹ := by rw [hnegmul]
        _ = (-deriv f x)⁻¹ := one_mul _
    rw [hminus_eq, Real.log_inv]
  have hcomp_log_int : IntegrableOn
      (fun x : ℝ => Real.log (-deriv f (1 - (1 - f x))))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (MeasureTheory.integrable_congr hcomp_log_ae).mpr hlog_int_deriv.neg
  have hkl_toReal : (kl f).toReal =
      -∫ x in Set.Ioo (0 : ℝ) 1, Real.log (-deriv f (1 - x)) := by
    rw [hkl_formula, ENNReal.toReal_ofReal hkl_nonneg]
  have hWlog_eq_L :
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (-deriv f (1 - x)) * Real.log (-deriv f (1 - x))) =
        (kl f).toReal := by
    calc
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (-deriv f (1 - x)) * Real.log (-deriv f (1 - x))) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            Real.log (-deriv f (1 - (1 - f x))) :=
        (hchange (fun z : ℝ => Real.log (-deriv f (1 - z))) hcomp_log_int).2
      _ = ∫ x in Set.Ioo (0 : ℝ) 1, -Real.log (-deriv f x) :=
        MeasureTheory.integral_congr_ae hcomp_log_ae
      _ = -∫ x in Set.Ioo (0 : ℝ) 1, Real.log (-deriv f x) :=
        MeasureTheory.integral_neg (f := fun x : ℝ => Real.log (-deriv f x))
      _ = -∫ x in Set.Ioo (0 : ℝ) 1, Real.log (-deriv f (1 - x)) := by
        rw [hIntegral_reflect (fun x : ℝ => Real.log (-deriv f x))]
      _ = (kl f).toReal := hkl_toReal.symm
  have hlog_sq_meas : AEStronglyMeasurable
      (fun x : ℝ => (Real.log (-deriv f x)) ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hbase : AEStronglyMeasurable (fun x : ℝ => Real.log (-deriv f x))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hlog_int_deriv.aestronglyMeasurable
    have hmul : AEStronglyMeasurable
        (fun x : ℝ => Real.log (-deriv f x) * Real.log (-deriv f x))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hbase.mul hbase
    simpa [sq] using hmul
  have hlin_k2_eq :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          if deriv f x = 0 then ⊤
          else ENNReal.ofReal ((Real.log (|deriv f x|)) ^ 2)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Real.log (-deriv f x)) ^ 2) := by
    apply MeasureTheory.lintegral_congr_ae
    refine hmono_ae.mono ?_
    intro x hx
    dsimp only
    have hlt : deriv f x < 0 := lt_of_le_of_ne hx.1 hx.2
    rw [if_neg hx.2, abs_of_neg hlt]
  have hk2_def_lt :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          if deriv f x = 0 then ⊤
          else ENNReal.ofReal ((Real.log (|deriv f x|)) ^ 2)) < ⊤ := by
    simpa [kappa2] using hk2fin
  have hlin_k2_lt :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((Real.log (-deriv f x)) ^ 2)) < ⊤ := by
    rw [← hlin_k2_eq]
    exact hk2_def_lt
  have hlog_sq_deriv_int : IntegrableOn
      (fun x : ℝ => (Real.log (-deriv f x)) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => (Real.log (-deriv f x)) ^ 2) :=
      Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg _)
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hlog_sq_meas hnonneg).mp (ne_of_lt hlin_k2_lt)
  have hlog_sq_Df_int : IntegrableOn
      (fun x : ℝ => (Real.log (-deriv f (1 - x))) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hIntegrable_reflect (fun x : ℝ => (Real.log (-deriv f x)) ^ 2)).mp
      hlog_sq_deriv_int
  let L : ℝ := (kl f).toReal
  have hbase_cube_meas : Measurable
      (fun x : ℝ => |Real.log (-deriv f x) + L|) := by
    have hd : Measurable (deriv f) := measurable_deriv f
    have hlog : Measurable (fun x : ℝ => Real.log (-deriv f x)) :=
      Real.measurable_log.comp hd.neg
    have hsum : Measurable (fun x : ℝ => Real.log (-deriv f x) + L) :=
      hlog.add measurable_const
    exact hsum.abs
  have hcube_meas : AEStronglyMeasurable
      (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hm0 : Measurable
        (fun x : ℝ => |Real.log (-deriv f x) + L| *
          |Real.log (-deriv f x) + L| * |Real.log (-deriv f x) + L|) :=
      (hbase_cube_meas.mul hbase_cube_meas).mul hbase_cube_meas
    have hm : Measurable
        (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3) := by
      convert hm0 using 1
      ext x
      ring
    exact hm.aestronglyMeasurable
  have hlin_bk3_eq :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          if deriv f x = 0 then ⊤
          else ENNReal.ofReal
            ((|Real.log (|deriv f x|) + L|) ^ 3)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((|Real.log (-deriv f x) + L|) ^ 3) := by
    apply MeasureTheory.lintegral_congr_ae
    refine hmono_ae.mono ?_
    intro x hx
    dsimp only
    have hlt : deriv f x < 0 := lt_of_le_of_ne hx.1 hx.2
    rw [if_neg hx.2, abs_of_neg hlt]
  have hbk3_def_lt :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          if deriv f x = 0 then ⊤
          else ENNReal.ofReal
            ((|Real.log (|deriv f x|) + L|) ^ 3)) < ⊤ := by
    have hb := hbk3fin
    unfold barKappa3 at hb
    rw [if_neg (ne_of_lt hklfin)] at hb
    simpa [L] using hb
  have hlin_bk3_lt :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((|Real.log (-deriv f x) + L|) ^ 3)) < ⊤ := by
    rw [← hlin_bk3_eq]
    exact hbk3_def_lt
  have hcube_deriv_int : IntegrableOn
      (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3) :=
      Filter.Eventually.of_forall (fun x : ℝ => by positivity)
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hcube_meas hnonneg).mp (ne_of_lt hlin_bk3_lt)
  have hcube_Df_int : IntegrableOn
      (fun x : ℝ => |Real.log (-deriv f (1 - x)) + L| ^ 3)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hIntegrable_reflect
      (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3)).mp hcube_deriv_int
  refine ⟨?_, ?_, ?_, hklfin, hk2fin, hbk3fin, ?_, ?_, ?_⟩
  · exact (hchange (fun z : ℝ => Real.log (-deriv f (1 - z))) hcomp_log_int).1
  · have hcomp_sq_ae : (fun x : ℝ =>
        (Real.log (-deriv f (1 - (1 - f x)))) ^ 2) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => (Real.log (-deriv f x)) ^ 2) := by
      refine hcomp_log_ae.mono ?_
      intro x hx
      dsimp only at hx ⊢
      rw [hx]
      ring
    have hcomp_sq_int : IntegrableOn
        (fun x : ℝ => (Real.log (-deriv f (1 - (1 - f x)))) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (MeasureTheory.integrable_congr hcomp_sq_ae).mpr hlog_sq_deriv_int
    exact (hchange
      (fun z : ℝ => (Real.log (-deriv f (1 - z))) ^ 2) hcomp_sq_int).1
  · have hcomp_cube_ae : (fun x : ℝ =>
        |Real.log (-deriv f (1 - (1 - f x))) - L| ^ 3) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3) := by
      refine hcomp_log_ae.mono ?_
      intro x hx
      dsimp only at hx ⊢
      rw [hx]
      rw [show -Real.log (-deriv f x) - L =
        -(Real.log (-deriv f x) + L) by ring, abs_neg]
    have hcomp_cube_int : IntegrableOn
        (fun x : ℝ =>
          |Real.log (-deriv f (1 - (1 - f x))) - L| ^ 3)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (MeasureTheory.integrable_congr hcomp_cube_ae).mpr hcube_deriv_int
    have hWeightedCubeL := (hchange
      (fun z : ℝ => |Real.log (-deriv f (1 - z)) - L| ^ 3)
      hcomp_cube_int).1
    rw [show (∫ y in Set.Ioo (0 : ℝ) 1,
        (-deriv f (1 - y)) * Real.log (-deriv f (1 - y))) = L from by
      simpa [L] using hWlog_eq_L]
    exact hWeightedCubeL
  · exact hWlog_eq_L.symm
  · have hcomp_sq_ae : (fun x : ℝ =>
        (Real.log (-deriv f (1 - (1 - f x)))) ^ 2) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => (Real.log (-deriv f x)) ^ 2) := by
      refine hcomp_log_ae.mono ?_
      intro x hx
      dsimp only at hx ⊢
      rw [hx]
      ring
    have hcomp_sq_int : IntegrableOn
        (fun x : ℝ => (Real.log (-deriv f (1 - (1 - f x)))) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (MeasureTheory.integrable_congr hcomp_sq_ae).mpr hlog_sq_deriv_int
    have hWsq_eq :
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (-deriv f (1 - x)) *
              (Real.log (-deriv f (1 - x))) ^ 2) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            (Real.log (-deriv f (1 - x))) ^ 2 := by
      calc
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (-deriv f (1 - x)) *
              (Real.log (-deriv f (1 - x))) ^ 2) =
            ∫ x in Set.Ioo (0 : ℝ) 1,
              (Real.log (-deriv f (1 - (1 - f x)))) ^ 2 :=
          (hchange (fun z : ℝ =>
            (Real.log (-deriv f (1 - z))) ^ 2) hcomp_sq_int).2
        _ = ∫ x in Set.Ioo (0 : ℝ) 1,
              (Real.log (-deriv f x)) ^ 2 :=
          MeasureTheory.integral_congr_ae hcomp_sq_ae
        _ = ∫ x in Set.Ioo (0 : ℝ) 1,
              (Real.log (-deriv f (1 - x))) ^ 2 :=
          hIntegral_reflect (fun x : ℝ =>
            (Real.log (-deriv f x)) ^ 2)
    have hsq_nonneg : 0 ≤
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (Real.log (-deriv f (1 - x))) ^ 2 :=
      MeasureTheory.integral_nonneg
        (fun x : ℝ => sq_nonneg (Real.log (-deriv f (1 - x))))
    have hk2_toReal : (kappa2 f).toReal =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          (Real.log (-deriv f (1 - x))) ^ 2 := by
      rw [hk2_formula, ENNReal.toReal_ofReal hsq_nonneg]
    exact hk2_toReal.trans hWsq_eq.symm
  · have hcomp_cube_ae : (fun x : ℝ =>
        |Real.log (-deriv f (1 - (1 - f x))) - L| ^ 3) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x : ℝ => |Real.log (-deriv f x) + L| ^ 3) := by
      refine hcomp_log_ae.mono ?_
      intro x hx
      dsimp only at hx ⊢
      rw [hx]
      rw [show -Real.log (-deriv f x) - L =
        -(Real.log (-deriv f x) + L) by ring, abs_neg]
    have hcomp_cube_int : IntegrableOn
        (fun x : ℝ =>
          |Real.log (-deriv f (1 - (1 - f x))) - L| ^ 3)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (MeasureTheory.integrable_congr hcomp_cube_ae).mpr hcube_deriv_int
    have hWcube_eq :
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (-deriv f (1 - x)) *
              |Real.log (-deriv f (1 - x)) - L| ^ 3) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            |Real.log (-deriv f (1 - x)) + L| ^ 3 := by
      calc
        (∫ x in Set.Ioo (0 : ℝ) 1,
            (-deriv f (1 - x)) *
              |Real.log (-deriv f (1 - x)) - L| ^ 3) =
            ∫ x in Set.Ioo (0 : ℝ) 1,
              |Real.log (-deriv f (1 - (1 - f x))) - L| ^ 3 :=
          (hchange (fun z : ℝ =>
            |Real.log (-deriv f (1 - z)) - L| ^ 3) hcomp_cube_int).2
        _ = ∫ x in Set.Ioo (0 : ℝ) 1,
              |Real.log (-deriv f x) + L| ^ 3 :=
          MeasureTheory.integral_congr_ae hcomp_cube_ae
        _ = ∫ x in Set.Ioo (0 : ℝ) 1,
              |Real.log (-deriv f (1 - x)) + L| ^ 3 :=
          hIntegral_reflect (fun x : ℝ =>
            |Real.log (-deriv f x) + L| ^ 3)
    have hcube_nonneg : 0 ≤
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |Real.log (-deriv f (1 - x)) + L| ^ 3 :=
      MeasureTheory.integral_nonneg
        (fun x : ℝ => pow_nonneg (abs_nonneg _) 3)
    have hbk3_toReal : (barKappa3 f).toReal =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |Real.log (-deriv f (1 - x)) + L| ^ 3 := by
      rw [hbk3_formula, ENNReal.toReal_ofReal hcube_nonneg]
    rw [hWlog_eq_L]
    exact hbk3_toReal.trans hWcube_eq.symm
  /- @proof-region region.target-node.session.15e1d222fc0dc886 end -/

end Statlib.Imported

