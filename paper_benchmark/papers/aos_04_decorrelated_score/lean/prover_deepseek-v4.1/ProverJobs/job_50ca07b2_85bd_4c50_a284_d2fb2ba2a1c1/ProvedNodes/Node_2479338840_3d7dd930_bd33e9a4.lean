import Lean
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Vocabulary
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Base
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.ProvedNodes.Node_2110886192_669e829a_7be8cd38

namespace PaperProofTasks.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Statlib.Imported
open MeasureTheory Filter Topology
open scoped Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped Topology

set_option autoImplicit false in
theorem uniform_studentization_error_3d7dd930 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ → ℕ) (s : ℕ → ℕ)
    (μ : (n : ℕ) → (Fin (p n) → ℝ) → Measure Ω)
    (ell : (n : ℕ) → Ω → ℝ → (Fin (p n) → ℝ) → ℝ)
    (hatTheta : (n : ℕ) → Ω → ℝ)
    (hatGamma : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (hatW : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (info : (n : ℕ) → (Fin (p n) → ℝ) → InfoMatrix (p n))
    (eta2 eta5 : ℕ → ℝ)
    (C2 C5 : ℝ)
    (hC2 : 0 < C2) (hC5 : 0 < C5)
    (hProb : ∀ n γ, IsProbabilityMeasure (μ n γ))
    (hIbound : ∃ C' : ℝ, 0 < C' ∧ ∀ n γ, γ ∈ Theta0 p s n → C' ≤ Ipartial (info n γ))
    (hEta2 : Tendsto eta2 atTop (𝓝 0))
    (hEta5 : Tendsto eta5 atTop (𝓝 0))
    (hRateW : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
      |Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * eta5 n| < ε)
    (hRateTG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
      |eta2 n * ‖(info n γ).tg‖| < ε)
    (hF2 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
      1 - ε < (μ n γ).real {ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)})
    (hF5 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
      1 - ε < (μ n γ).real
        {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)})
    (hMeas : ∀ n γ, γ ∈ Theta0 p s n →
      MeasurableSet {ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)} ∧
      MeasurableSet {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)} ∧
      MeasurableSet (({ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)}) ∩
        {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)}) ∧
      MeasurableSet {ω : Ω | ¬ evF2 (C2 * eta2 n) (hatW n ω) (info n γ)} ∧
      MeasurableSet {ω : Ω | ¬ evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)})
    (hTail : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop atTop → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        (μ n γ).real {ω : Ω | |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ))| ≥ r n} < ε)
    (hPartial : ∃ e : ℕ → ℝ, (∀ n : ℕ, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n → ∀ ω : Ω,
        evF2 (C2 * eta2 n) (hatW n ω) (info n γ) →
        evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ) →
        |hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          - Ipartial (info n γ)| ≤ e n), ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        (μ n γ).real {ω : Ω |
          |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
            - Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              / Real.sqrt (Ipartial (info n γ))| ≥ δ n} < ε := by
  /- @proof-region region.target-node.session.9f1147662c4dcf7a begin -/
  intro Ω _ p s μ ell hatTheta hatGamma hatW info eta2 eta5 C2 C5 hC2 hC5 hProb
    hIbound hEta2 hEta5 hRateW hRateTG hF2 hF5 hMeas hTail hPartial
  rcases hIbound with ⟨C', hC'pos, hIlower⟩
  rcases hPartial with ⟨e, he_nonneg, he_tend, he_bound⟩
  let c0 : ℝ := C' / 2
  have hc0 : 0 < c0 := by dsimp [c0]; linarith
  let A : ℝ := c0⁻¹ + 1
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAgt : c0⁻¹ < A := by dsimp [A]; linarith
  let δ : ℕ → ℝ := fun n => Real.sqrt (A * e n + 1 / ((n : ℝ) + 1))
  have hδpos : ∀ n, 0 < δ n := by
    intro n
    have he : 0 ≤ A * e n := mul_nonneg hApos.le (he_nonneg n)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hrec : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hden
    have harg : 0 < A * e n + 1 / ((n : ℝ) + 1) := by linarith
    exact Real.sqrt_pos.mpr harg
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => A * e n) atTop (𝓝 0) := by
      simpa using he_tend.const_mul A
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsum : Tendsto (fun n : ℕ => A * e n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using h1.add h2
    have hsqrt : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0
    simpa [δ, Real.sqrt_zero] using hsqrt.comp hsum
  refine ⟨δ, hδpos, hδtend, ?_⟩
  have hQ_event :
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n → ∀ ω : Ω,
        evF2 (C2 * eta2 n) (hatW n ω) (info n γ) →
        evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ) →
        |1 - Real.sqrt (Ipartial (info n γ)) *
            invSqrt (hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω))| <
          δ n ^ 2 := by
    have hev_lt : ∀ᶠ n in atTop, e n < c0 :=
      he_tend.eventually (Iio_mem_nhds hc0)
    filter_upwards [he_bound, hev_lt] with n hb hen
    intro γ hγ ω hF2 hF5
    let Istar : ℝ := Ipartial (info n γ)
    let Ihat : ℝ := hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
    have hdiff_le : |Ihat - Istar| ≤ e n := hb γ hγ ω hF2 hF5
    have hIstar_low : 2 * c0 ≤ Istar := by
      have h0 : C' ≤ Istar := hIlower n γ hγ
      have hc0eq : C' = 2 * c0 := by dsimp [c0]; ring
      linarith
    have hdiff_lt : |Ihat - Istar| < c0 := lt_of_le_of_lt hdiff_le hen
    have hIhat_ge : c0 ≤ Ihat := by
      have hleft : -c0 ≤ Ihat - Istar := (abs_le.mp hdiff_lt.le).1
      linarith
    have hIhat_pos : 0 < Ihat := lt_of_lt_of_le hc0 hIhat_ge
    have hIstar_pos : 0 < Istar := by linarith
    have hinv : invSqrt Ihat = (Real.sqrt Ihat)⁻¹ := by
      simp [invSqrt, hIhat_pos]
    let s : ℝ := Real.sqrt Ihat
    let t : ℝ := Real.sqrt Istar
    have hs_pos : 0 < s := by dsimp [s]; exact Real.sqrt_pos.mpr hIhat_pos
    have ht_pos : 0 < t := by dsimp [t]; exact Real.sqrt_pos.mpr hIstar_pos
    have hs_sq : s ^ 2 = Ihat := by
      dsimp [s]; exact Real.sq_sqrt hIhat_pos.le
    have ht_sq : t ^ 2 = Istar := by
      dsimp [t]; exact Real.sq_sqrt hIstar_pos.le
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hst_pos : 0 < s + t := by linarith
    have hst_ne : s + t ≠ 0 := ne_of_gt hst_pos
    have hden_pos : 0 < (s + t) * s := mul_pos hst_pos hs_pos
    have hdiff_eq : s - t = (Ihat - Istar) / (s + t) := by
      field_simp [hst_ne]
      nlinarith [hs_sq, ht_sq]
    have hq_eq : |1 - t * s⁻¹| = |Ihat - Istar| / ((s + t) * s) := by
      have hrewrite : 1 - t * s⁻¹ = (Ihat - Istar) / ((s + t) * s) := by
        calc
          1 - t * s⁻¹ = (s - t) / s := by
            field_simp [hs_ne]
          _ = ((Ihat - Istar) / (s + t)) / s := by rw [hdiff_eq]
          _ = (Ihat - Istar) / ((s + t) * s) := by
            field_simp [hs_ne, hst_ne]
      rw [hrewrite, abs_div, abs_of_pos hden_pos]
    have hden_ge : c0 ≤ (s + t) * s := by
      calc
        c0 ≤ s * s := by
          rw [show s * s = s ^ 2 by ring, hs_sq]
          exact hIhat_ge
        _ ≤ (s + t) * s :=
          mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
    have hbound : |1 - t * s⁻¹| ≤ e n / c0 := by
      rw [hq_eq]
      rw [div_le_iff₀ hden_pos]
      calc
        |Ihat - Istar| ≤ e n := hdiff_le
        _ = (e n / c0) * c0 := by field_simp [ne_of_gt hc0]
        _ ≤ (e n / c0) * ((s + t) * s) :=
          mul_le_mul_of_nonneg_left hden_ge (div_nonneg (he_nonneg n) hc0.le)
    have harg_nonneg : 0 ≤ A * e n + 1 / ((n : ℝ) + 1) := by
      have h1 : 0 ≤ A * e n := mul_nonneg hApos.le (he_nonneg n)
      have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hδsq : δ n ^ 2 = A * e n + 1 / ((n : ℝ) + 1) := by
      dsimp [δ]
      exact Real.sq_sqrt harg_nonneg
    have hratio_lt : e n / c0 < A * e n + 1 / ((n : ℝ) + 1) := by
      have hscale : c0⁻¹ * e n ≤ A * e n :=
        mul_le_mul_of_nonneg_right hAgt.le (he_nonneg n)
      have hrecpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have heq : e n / c0 = c0⁻¹ * e n := by ring
      rw [heq]
      linarith
    have hstrict : |1 - t * s⁻¹| < δ n ^ 2 := by
      rw [hδsq]
      exact lt_of_le_of_lt hbound hratio_lt
    simpa [Ihat, Istar, s, t, hinv] using hstrict
  have hrpos : ∀ n, 0 < (δ n)⁻¹ := fun n => inv_pos.mpr (hδpos n)
  have hrtend : Tendsto (fun n : ℕ => (δ n)⁻¹) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    by_cases hb : b ≤ 0
    · refine ⟨0, fun n _ => ?_⟩
      have hp : 0 < (δ n)⁻¹ := hrpos n
      linarith
    · have hbpos : 0 < b := lt_of_not_ge hb
      have heps : 0 < 1 / (b + 1) := by positivity
      have hev : ∀ᶠ n in atTop, δ n < 1 / (b + 1) :=
        hδtend.eventually (Iio_mem_nhds heps)
      rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hlt : δ n < 1 / (b + 1) := hN n hn
      have hδp := hδpos n
      have hb1 : 0 < b + 1 := by linarith
      have hbδ : b * δ n < 1 := by
        have hle : b * δ n < b * (1 / (b + 1)) :=
          mul_lt_mul_of_pos_left hlt hbpos
        have hfrac : b * (1 / (b + 1)) = b / (b + 1) := by ring
        rw [hfrac] at hle
        have hfrac_lt : b / (b + 1) < 1 := by
          rw [div_lt_iff₀ hb1]
          linarith
        linarith
      have hb_lt_inv : b < 1 / δ n := by
        rw [lt_div_iff₀ hδp]
        exact hbδ
      simpa [one_div] using hb_lt_inv.le
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hε4 : 0 < ε / 4 := by linarith
  have htail_ev :
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        (μ n γ).real
          {ω : Ω | |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              / Real.sqrt (Ipartial (info n γ))| ≥ (δ n)⁻¹} < ε / 2 :=
    hTail (fun n => (δ n)⁻¹) hrpos hrtend (ε / 2) hε2
  filter_upwards [htail_ev, hF2 (ε / 4) hε4, hF5 (ε / 4) hε4, hQ_event]
    with n htn hp2n hp5n hqn
  intro γ hγ
  let F2 : Set Ω := {ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)}
  let F5 : Set Ω :=
    {ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)}
  let F : Set Ω := F2 ∩ F5
  let U : Ω → ℝ := fun ω =>
    Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
      / Real.sqrt (Ipartial (info n γ))
  let Tail : Set Ω := {ω | |U ω| ≥ (δ n)⁻¹}
  let Disc : Set Ω :=
    {ω | |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω| ≥ δ n}
  haveI hprob : IsProbabilityMeasure (μ n γ) := hProb n γ
  have hmeasF2 : MeasurableSet F2 := by
    dsimp [F2]
    exact (hMeas n γ hγ).1
  have hmeasF5 : MeasurableSet F5 := by
    dsimp [F5]
    exact (hMeas n γ hγ).2.1
  have hsum2 := MeasureTheory.probReal_add_probReal_compl (μ := μ n γ) hmeasF2
  have hp2ge : 1 - ε / 4 < (μ n γ).real F2 := by
    simpa [F2] using hp2n γ hγ
  have hcomp2 : (μ n γ).real F2ᶜ < ε / 4 := by linarith
  have hsum5 := MeasureTheory.probReal_add_probReal_compl (μ := μ n γ) hmeasF5
  have hp5ge : 1 - ε / 4 < (μ n γ).real F5 := by
    simpa [F5] using hp5n γ hγ
  have hcomp5 : (μ n γ).real F5ᶜ < ε / 4 := by linarith
  have hFsub : Fᶜ ⊆ F2ᶜ ∪ F5ᶜ := by
    intro ω hω
    simp only [Set.mem_compl_iff] at hω
    dsimp [F] at hω
    simp only [Set.mem_union, Set.mem_compl_iff]
    exact not_and_or.mp hω
  have hFcomp_le : (μ n γ).real Fᶜ ≤ (μ n γ).real (F2ᶜ ∪ F5ᶜ) :=
    MeasureTheory.measureReal_mono hFsub
  have hunion_le :=
    MeasureTheory.measureReal_union_le (μ := μ n γ) F2ᶜ F5ᶜ
  have hFcomp_lt : (μ n γ).real Fᶜ < ε / 2 := by linarith
  have hTail_lt : (μ n γ).real Tail < ε / 2 := by
    dsimp [Tail, U]
    exact htn γ hγ
  have hDisc_sub : Disc ⊆ Tail ∪ Fᶜ := by
    intro ω hω
    dsimp [Disc] at hω
    by_cases hF : ω ∈ F
    · left
      dsimp [Tail]
      by_contra hnot
      have hU_lt : |U ω| < (δ n)⁻¹ := lt_of_not_ge hnot
      have hFloc : ω ∈ F2 ∧ ω ∈ F5 := by simpa [F] using hF
      have hF2ω : evF2 (C2 * eta2 n) (hatW n ω) (info n γ) := by
        simpa [F2] using hFloc.1
      have hF5ω :
          evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ) := by
        simpa [F5] using hFloc.2
      let Istar : ℝ := Ipartial (info n γ)
      let Ihat : ℝ := hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
      have hQ :
          |1 - Real.sqrt Istar * invSqrt Ihat| < (δ n) ^ 2 := by
        simpa [Istar, Ihat] using hqn γ hγ ω hF2ω hF5ω
      have hIstar_pos : 0 < Istar := by
        dsimp [Istar]
        exact lt_of_lt_of_le hC'pos (hIlower n γ hγ)
      have hsqrtIstar_ne : Real.sqrt Istar ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hIstar_pos)
      have hUid :
          hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
            = U ω * (Real.sqrt Istar * invSqrt Ihat) := by
        dsimp [hatU, U, Ihat, Istar]
        field_simp [hsqrtIstar_ne]
        rw [mul_div_cancel_right₀ _ hsqrtIstar_ne]
      have hdiff_eq :
          |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω|
            = |U ω| * |1 - Real.sqrt Istar * invSqrt Ihat| := by
        rw [hUid]
        have hsub :
            U ω * (Real.sqrt Istar * invSqrt Ihat) - U ω
              = U ω * (Real.sqrt Istar * invSqrt Ihat - 1) := by ring
        rw [hsub, abs_mul, abs_sub_comm (Real.sqrt Istar * invSqrt Ihat) 1]
      have hprod_le :
          |U ω| * |1 - Real.sqrt Istar * invSqrt Ihat|
            ≤ |U ω| * (δ n) ^ 2 :=
        mul_le_mul_of_nonneg_left hQ.le (abs_nonneg _)
      have hprod_lt1 :
          |U ω| * (δ n) ^ 2 < (δ n)⁻¹ * (δ n) ^ 2 :=
        mul_lt_mul_of_pos_right hU_lt (pow_pos (hδpos n) 2)
      have hprod_eq : (δ n)⁻¹ * (δ n) ^ 2 = δ n := by
        field_simp [ne_of_gt (hδpos n)]
      have hprod_lt : |U ω| * |1 - Real.sqrt Istar * invSqrt Ihat| < δ n := by
        calc
          |U ω| * |1 - Real.sqrt Istar * invSqrt Ihat|
              ≤ |U ω| * (δ n) ^ 2 := hprod_le
          _ < (δ n)⁻¹ * (δ n) ^ 2 := hprod_lt1
          _ = δ n := hprod_eq
      have hcontra :
          |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω| < δ n := by
        rw [hdiff_eq]
        exact hprod_lt
      exact (not_lt_of_ge hω) hcontra
    · right
      exact hF
  have hDisc_le : (μ n γ).real Disc ≤ (μ n γ).real (Tail ∪ Fᶜ) :=
    MeasureTheory.measureReal_mono hDisc_sub
  have hfinal : (μ n γ).real Disc < ε := by
    calc
      (μ n γ).real Disc ≤ (μ n γ).real (Tail ∪ Fᶜ) := hDisc_le
      _ ≤ (μ n γ).real Tail + (μ n γ).real Fᶜ :=
        MeasureTheory.measureReal_union_le (μ := μ n γ) Tail Fᶜ
      _ < ε / 2 + ε / 2 := add_lt_add hTail_lt hFcomp_lt
      _ = ε := by ring
  simpa [Disc, U] using hfinal
  /- @proof-region region.target-node.session.9f1147662c4dcf7a end -/

end Statlib.Imported

