import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_1693410451_cda94593_dc1faefd
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3390535027_2e30a56a_d6c9562d
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_373148257_49d94d7b_d99b8ea2
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4045f6dde9b94a2fa07f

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
theorem weighted_derivative_increment_bound_d8c83153 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η σ γ : ℝ) (hη : 0 < η) (hσ : 0 < σ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (q : ℕ) (c : (Fin d → ℕ) → ℝ)
    (a h : Fin d → ℝ),
    let f : (Fin d → ℝ) → ℝ := fSmooth A p η σ
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ x =>
      (multiFact θ / (Nat.factorial q : ℝ)) *
        ∑ v : Fin q → Fin d,
          if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)
          then (iteratedFDeriv ℝ q f x)
            (fun k : Fin q => Pi.single (v k) (1 : ℝ))
          else 0
    |multiSum q (fun θ => c θ * (D θ (a + h) - D θ a))| ≤
      (lpNorm p h ^ γ / (η ^ γ * σ ^ q)) *
        Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) := by
  /- @proof-region region.target-node.session.ee0eab48dc79e2dc begin -/
  intro d hd A hA p hp η σ γ hη hσ hγ0 hγ1 q c a h
  let μ : Measure (Fin d → ℝ) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
  let ψ : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ z =>
    (∏ j : Fin d,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (θ j) (z j)) /
        Real.sqrt (multiFact θ)
  let H : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ z =>
    ∏ j : Fin d,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (θ j) (z j)
  let Dexpr : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ x =>
    (multiFact θ / (Nat.factorial q : ℝ)) *
      ∑ v : Fin q → Fin d,
        if (∀ j : Fin d,
            (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)
        then (iteratedFDeriv ℝ q (fSmooth A p η σ) x)
          (fun k : Fin q => Pi.single (v k) (1 : ℝ))
        else 0
  have htestG :
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η =
        gSmooth A p η := by
    unfold gSmooth
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
    unfold distSet
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
    unfold strictEnlarge
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
    unfold lpNorm
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm
    funext x
    simp only [max_comm]
  have htestF :
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ =
        fSmooth A p η σ := by
    unfold fSmooth
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
    rw [htestG]
  have hHerm : ∀ (α : Fin d → ℕ) (z : Fin d → ℝ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiHermite α z =
        ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (z j) := by
    intro α z
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiHermite
    rfl
  have hOrd : ∀ (α : Fin d → ℕ),
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder α =
        ∑ j : Fin d, α j := by
    intro α
    unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiOrder
    rfl
  have hExt :=
    PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
      d hd A hA p hp η σ hη hσ
  have hf_smooth : ContDiff ℝ ⊤ (fSmooth A p η σ) := by
    have h := hExt.1
    rwa [htestF] at h
  have hDbridge : ∀ (θ : Fin d → ℕ), (∑ j : Fin d, θ j) = q →
      ∀ x : Fin d → ℝ,
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.multiPartialDeriv
            θ (fSmooth A p η σ) x =
          (multiFact θ / (Nat.factorial q : ℝ)) *
            ∑ v : Fin q → Fin d,
              if (∀ j : Fin d,
                  (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)
              then (iteratedFDeriv ℝ q (fSmooth A p η σ) x)
                (fun k : Fin q => Pi.single (v k) (1 : ℝ))
              else 0 := by
    intro θ hθ x
    exact multi_partial_deriv_eq_weighted_iterated_fderiv_cda94593
      d hd q θ hθ (fSmooth A p η σ) hf_smooth x
  have hD_formula : ∀ (θ : Fin d → ℕ), (∑ j : Fin d, θ j) = q →
      ∀ x : Fin d → ℝ,
        (multiFact θ / (Nat.factorial q : ℝ)) *
          ∑ v : Fin q → Fin d,
            (if (∀ j : Fin d,
                (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)
            then (iteratedFDeriv ℝ q (fSmooth A p η σ) x)
              (fun k : Fin q => Pi.single (v k) (1 : ℝ))
            else 0) =
          (σ ^ q)⁻¹ *
            ∫ z : Fin d → ℝ,
              gSmooth A p η (x + σ • z) *
                (∏ j : Fin d,
                  Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (θ j) (z j))
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro θ hθ x
    rw [← hDbridge θ hθ x]
    have hpd := hExt.2.1 θ x
    rw [htestF, hOrd θ, hθ] at hpd
    rw [hpd]
    simp only [htestG, hHerm]
  have hg_nonneg : ∀ x : Fin d → ℝ, 0 ≤ gSmooth A p η x := by
    intro x
    by_cases hx : distSet p (strictEnlarge A p η) x = ⊤
    · simp [gSmooth, hx]
    · simp only [gSmooth, hx, if_false]
      exact le_max_left _ _
  have hg_le_one : ∀ x : Fin d → ℝ, gSmooth A p η x ≤ 1 := by
    intro x
    by_cases hx : distSet p (strictEnlarge A p η) x = ⊤
    · simp [gSmooth, hx]
    · simp only [gSmooth, hx, if_false]
      apply max_le
      · norm_num
      · have hnonneg : 0 ≤ (distSet p (strictEnlarge A p η) x).toReal :=
          ENNReal.toReal_nonneg
        have hdiv : 0 ≤ (distSet p (strictEnlarge A p η) x).toReal / η :=
          div_nonneg hnonneg hη.le
        linarith
  have hg_bound : ∀ x : Fin d → ℝ, |gSmooth A p η x| ≤ 1 := by
    intro x
    exact abs_le.mpr ⟨by linarith [hg_nonneg x], hg_le_one x⟩
  have hHermite_memLp : ∀ θ : Fin d → ℕ, MemLp (ψ θ) 2 μ := by
    intro θ
    simpa only [ψ, μ] using
      (statopia_math_node_3390535027_2e30a56a d hd θ θ).2.1 θ
  clear hExt hDbridge htestG htestF hHerm hOrd hf_smooth
  have hlpNorm_nonneg : ∀ (p : ℝ≥0∞) (y : Fin d → ℝ), 0 ≤ lpNorm p y := by
    intro r y
    by_cases hr : r = ⊤
    · subst r
      let j₀ : Fin d := ⟨0, by omega⟩
      have hbdd : BddAbove (Set.range fun j : Fin d => |y j|) := by
        refine ⟨∑ j : Fin d, |y j|, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
      have hle : |y j₀| ≤ sSup (Set.range fun j : Fin d => |y j|) :=
        le_csSup hbdd ⟨j₀, rfl⟩
      rw [lpNorm, if_pos rfl]
      exact le_trans (abs_nonneg (y j₀)) hle
    · rw [lpNorm, if_neg hr]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (y j)) _) _
  have hlpNorm_tendsto_zero : Tendsto (fun y : Fin d → ℝ => lpNorm p y) (𝓝 0) (𝓝 0) := by
    by_cases hp_top : p = ⊤
    · subst p
      let j₀ : Fin d := ⟨0, by omega⟩
      have hsum1_cont : Continuous (fun y : Fin d → ℝ => ∑ j : Fin d, |y j|) := by
        exact continuous_finset_sum Finset.univ
          (fun j _ => (continuous_apply j).abs)
      have hsum1_tendsto :
          Tendsto (fun y : Fin d → ℝ => ∑ j : Fin d, |y j|) (𝓝 0) (𝓝 0) := by
        simpa using hsum1_cont.tendsto 0
      have hbound : ∀ y : Fin d → ℝ,
          lpNorm ⊤ y ≤ ∑ j : Fin d, |y j| := by
        intro y
        rw [lpNorm, if_pos rfl]
        apply csSup_le
        · exact ⟨|y j₀|, ⟨j₀, rfl⟩⟩
        · rintro _ ⟨j, rfl⟩
          exact Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : Fin d → ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0))
        hsum1_tendsto ?_ ?_
      · exact Eventually.of_forall fun y => hlpNorm_nonneg ⊤ y
      · exact Eventually.of_forall fun y => hbound y
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp
      have hpr : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      have hsum_cont :
          Continuous (fun y : Fin d → ℝ => ∑ j : Fin d, |y j| ^ p.toReal) := by
        exact continuous_finset_sum Finset.univ (fun j _ =>
          ((continuous_apply j).abs).rpow_const (fun _ => Or.inr hpr.le))
      have hsum_tendsto :
          Tendsto (fun y : Fin d → ℝ => ∑ j : Fin d, |y j| ^ p.toReal)
            (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (ne_of_gt hpr)] using hsum_cont.tendsto 0
      have hexp_pos : 0 < 1 / p.toReal := one_div_pos.mpr hpr
      have hpow := Real.continuous_rpow_const (le_of_lt hexp_pos)
      have hcomp :
          Tendsto ((fun s : ℝ => s ^ (1 / p.toReal)) ∘
            (fun y : Fin d → ℝ => ∑ j : Fin d, |y j| ^ p.toReal))
            (𝓝 0) (𝓝 0) := by
        have hcomp0 := (hpow.tendsto 0).comp hsum_tendsto
        rw [Real.zero_rpow (ne_of_gt hexp_pos)] at hcomp0
        exact hcomp0
      simpa only [Function.comp_apply, lpNorm, if_neg hp_top] using hcomp
  have hlp_pow_tendsto :
      Tendsto (fun y : Fin d → ℝ => lpNorm p y ^ γ) (𝓝 0) (𝓝 0) := by
    have hpow := Real.continuous_rpow_const hγ0.le
    simpa [Real.zero_rpow (ne_of_gt hγ0)] using
      (hpow.tendsto 0).comp hlpNorm_tendsto_zero
  have hrhs_tendsto :
      Tendsto (fun y : Fin d → ℝ => lpNorm p y ^ γ / η ^ γ) (𝓝 0) (𝓝 0) := by
    simpa using hlp_pow_tendsto.div_const (η ^ γ)
  have hg_cont : Continuous (gSmooth A p η) := by
    rw [continuous_iff_continuousAt]
    intro x
    have habs_tendsto :
        Tendsto (fun y : Fin d → ℝ =>
          |gSmooth A p η (x + y) - gSmooth A p η x|) (𝓝 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : Fin d → ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0))
        hrhs_tendsto ?_ ?_
      · exact Eventually.of_forall fun y => abs_nonneg _
      · exact Eventually.of_forall fun y =>
          g_smooth_increment_bound_49d94d7b d hd A p hp η hη γ hγ0 hγ1 x y
    have hshift : Tendsto (fun y : Fin d → ℝ => gSmooth A p η (x + y))
        (𝓝 0) (𝓝 (gSmooth A p η x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using habs_tendsto
    have hsub : Tendsto (fun y : Fin d → ℝ => y - x) (𝓝 x) (𝓝 0) := by
      have hcont : Continuous (fun y : Fin d → ℝ => y - x) :=
        continuous_id.sub (continuous_const : Continuous (fun _ : Fin d → ℝ => x))
      simpa using hcont.tendsto x
    have hcomp := hshift.comp hsub
    have hfun : ((fun y : Fin d → ℝ => gSmooth A p η (x + y)) ∘
        fun y : Fin d → ℝ => y - x) = gSmooth A p η := by
      funext y
      simp
    rw [hfun] at hcomp
    exact hcomp
  clear hlpNorm_nonneg hlpNorm_tendsto_zero hlp_pow_tendsto hrhs_tendsto hg_nonneg hg_le_one
  have hmf_pos : ∀ θ : Fin d → ℕ, 0 < multiFact θ := by
    intro θ
    unfold multiFact
    exact Finset.prod_pos
      (fun j _ => by exact_mod_cast Nat.factorial_pos (θ j))
  have hsqrt_ne : ∀ θ : Fin d → ℕ, Real.sqrt (multiFact θ) ≠ 0 :=
    fun θ => (Real.sqrt_pos.mpr (hmf_pos θ)).ne'
  have hraw_memLp : ∀ θ : Fin d → ℕ, MemLp (H θ) 2 μ := by
    intro θ
    have hscaled : MemLp (fun z : Fin d → ℝ =>
        Real.sqrt (multiFact θ) * ψ θ z) 2 μ :=
      (hHermite_memLp θ).const_mul (Real.sqrt (multiFact θ))
    have hEq : (fun z : Fin d → ℝ =>
        Real.sqrt (multiFact θ) * ψ θ z) = H θ := by
      funext z
      simp only [H, ψ]
      field_simp [hsqrt_ne θ]
    rwa [hEq] at hscaled
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d
  have hH_int : ∀ θ : Fin d → ℕ, Integrable (H θ) μ := by
    intro θ
    exact (hraw_memLp θ).integrable (by norm_num)
  have hgH_int : ∀ (y : Fin d → ℝ) (θ : Fin d → ℕ),
      Integrable (fun z : Fin d → ℝ =>
        gSmooth A p η (y + σ • z) * H θ z) μ := by
    intro y θ
    have harg : Continuous (fun z : Fin d → ℝ => y + σ • z) := by
      exact continuous_const.add (continuous_const.smul continuous_id)
    have hgy : Continuous (fun z : Fin d → ℝ => gSmooth A p η (y + σ • z)) :=
      hg_cont.comp harg
    have hbdd : ∀ᵐ z ∂μ,
        ‖gSmooth A p η (y + σ • z)‖ ≤ 1 := by
      refine Eventually.of_forall ?_
      intro z
      simpa [Real.norm_eq_abs] using hg_bound (y + σ • z)
    have hmul := (hH_int θ).mul_bdd hgy.aestronglyMeasurable hbdd
    simpa [mul_comm] using hmul
  have hH_eq_psi : ∀ (θ : Fin d → ℕ) (z : Fin d → ℝ),
      H θ z = Real.sqrt (multiFact θ) * ψ θ z := by
    intro θ z
    simp only [H, ψ]
    field_simp [hsqrt_ne θ]
  let g1 : (Fin d → ℝ) → ℝ := fun z => gSmooth A p η (a + h + σ • z)
  let g0 : (Fin d → ℝ) → ℝ := fun z => gSmooth A p η (a + σ • z)
  have hdH_int : ∀ θ : Fin d → ℕ,
      Integrable (fun z : Fin d → ℝ =>
        (g1 z - g0 z) * H θ z) μ := by
    intro θ
    have h1 := hgH_int (a + h) θ
    have h0 := hgH_int a θ
    have hsub := h1.sub h0
    simpa only [g1, g0, sub_mul] using hsub
  let θb : (Fin d → Fin (q + 1)) → (Fin d → ℕ) := fun α j => (α j : ℕ)
  let active : (Fin d → Fin (q + 1)) → Prop :=
    fun α => (∑ j : Fin d, θb α j) = q
  let coeff : (Fin d → Fin (q + 1)) → ℝ := fun α =>
    if active α then c (θb α) * Real.sqrt (multiFact (θb α)) else 0
  let P : (Fin d → ℝ) → ℝ := fun z =>
    ∑ α : Fin d → Fin (q + 1), coeff α * ψ (θb α) z
  let term : (Fin d → Fin (q + 1)) → (Fin d → ℝ) → ℝ := fun α z =>
    if active α then
      c (θb α) * ((g1 z - g0 z) * H (θb α) z)
    else 0
  have hterm_int : ∀ α : Fin d → Fin (q + 1), Integrable (term α) μ := by
    intro α
    by_cases hα : active α
    · have h := (hdH_int (θb α)).const_mul (c (θb α))
      simpa only [term, hα, if_true] using h
    · simp [term, hα]
  have hpoint_sum : ∀ z : Fin d → ℝ,
      ∑ α : Fin d → Fin (q + 1), term α z =
        (g1 z - g0 z) * P z := by
    intro z
    calc
      (∑ α : Fin d → Fin (q + 1), term α z) =
          ∑ α : Fin d → Fin (q + 1),
            (g1 z - g0 z) * (coeff α * ψ (θb α) z) := by
        apply Finset.sum_congr rfl
        intro α _
        by_cases hα : active α
        · simp only [term, hα, if_true, coeff]
          rw [hH_eq_psi (θb α) z]
          ring
        · simp [term, hα, coeff]
      _ = (g1 z - g0 z) * P z := by
        simp only [P, Finset.mul_sum]
  have hterm_eq : ∀ α : Fin d → Fin (q + 1),
      (if active α then
        c (θb α) * (Dexpr (θb α) (a + h) - Dexpr (θb α) a)
      else 0) =
        (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, term α z ∂μ := by
    intro α
    by_cases hα : active α
    · let θ := θb α
      have hθ : (∑ j : Fin d, θ j) = q := hα
      have hD1 : Dexpr θ (a + h) =
          (σ ^ q)⁻¹ *
            ∫ z : Fin d → ℝ,
              gSmooth A p η (a + h + σ • z) * H θ z ∂μ := by
        simpa only [Dexpr, H] using hD_formula θ hθ (a + h)
      have hD0 : Dexpr θ a =
          (σ ^ q)⁻¹ *
            ∫ z : Fin d → ℝ,
              gSmooth A p η (a + σ • z) * H θ z ∂μ := by
        simpa only [Dexpr, H] using hD_formula θ hθ a
      have hI_diff :
          (∫ z : Fin d → ℝ,
              gSmooth A p η (a + h + σ • z) * H θ z ∂μ) -
            (∫ z : Fin d → ℝ,
              gSmooth A p η (a + σ • z) * H θ z ∂μ) =
            ∫ z : Fin d → ℝ, (g1 z - g0 z) * H θ z ∂μ := by
        rw [← integral_sub (hgH_int (a + h) θ) (hgH_int a θ)]
        congr 1
        funext z
        simp only [g1, g0]
        ring
      have hconst : (∫ z : Fin d → ℝ,
            c θ * ((g1 z - g0 z) * H θ z) ∂μ) =
          c θ * ∫ z : Fin d → ℝ, (g1 z - g0 z) * H θ z ∂μ :=
        integral_const_mul (c θ) (fun z => (g1 z - g0 z) * H θ z)
      simp only [term, hα, if_true]
      calc
        c θ * (Dexpr θ (a + h) - Dexpr θ a) =
            c θ * ((σ ^ q)⁻¹ *
              ((∫ z : Fin d → ℝ,
                  gSmooth A p η (a + h + σ • z) * H θ z ∂μ) -
                (∫ z : Fin d → ℝ,
                  gSmooth A p η (a + σ • z) * H θ z ∂μ))) := by
          rw [hD1, hD0]
          ring
        _ = c θ * ((σ ^ q)⁻¹ *
              ∫ z : Fin d → ℝ, (g1 z - g0 z) * H θ z ∂μ) := by
          rw [hI_diff]
        _ = (σ ^ q)⁻¹ *
              (c θ * ∫ z : Fin d → ℝ, (g1 z - g0 z) * H θ z ∂μ) := by
          ring
        _ = (σ ^ q)⁻¹ *
              ∫ z : Fin d → ℝ, c θ * ((g1 z - g0 z) * H θ z) ∂μ := by
          rw [hconst]
    · simp [term, hα]
  have hsum_eq :
      multiSum q (fun θ => c θ * (Dexpr θ (a + h) - Dexpr θ a)) =
        (σ ^ q)⁻¹ *
          ∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ := by
    have hsum0 :
        multiSum q (fun θ => c θ * (Dexpr θ (a + h) - Dexpr θ a)) =
          ∑ α : Fin d → Fin (q + 1),
            (if active α then
              c (θb α) * (Dexpr (θb α) (a + h) - Dexpr (θb α) a)
            else 0) := rfl
    rw [hsum0]
    calc
      (∑ α : Fin d → Fin (q + 1),
          (if active α then
            c (θb α) * (Dexpr (θb α) (a + h) - Dexpr (θb α) a)
          else 0)) =
          ∑ α : Fin d → Fin (q + 1),
            (σ ^ q)⁻¹ * ∫ z : Fin d → ℝ, term α z ∂μ := by
        apply Finset.sum_congr rfl
        intro α _
        exact hterm_eq α
      _ = (σ ^ q)⁻¹ *
          ∑ α : Fin d → Fin (q + 1), ∫ z : Fin d → ℝ, term α z ∂μ := by
        rw [Finset.mul_sum]
      _ = (σ ^ q)⁻¹ *
          ∫ z : Fin d → ℝ, ∑ α : Fin d → Fin (q + 1), term α z ∂μ := by
        have hint := integral_finset_sum Finset.univ
          (f := fun α => term α) (fun α _ => hterm_int α)
        rw [hint]
      _ = (σ ^ q)⁻¹ *
          ∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun z => hpoint_sum z
  let u : (Fin d → Fin (q + 1)) → (Fin d → ℝ) → ℝ := fun α z =>
    coeff α * ψ (θb α) z
  have hu_memLp : ∀ α : Fin d → Fin (q + 1), MemLp (u α) 2 μ := by
    intro α
    simpa only [u] using (hHermite_memLp (θb α)).const_mul (coeff α)
  have hP_memLp : MemLp P 2 μ := by
    have h := memLp_finset_sum Finset.univ
      (f := fun α => u α) (fun α _ => hu_memLp α)
    simpa only [P, u] using h
  have hP_int : Integrable P μ :=
    hP_memLp.integrable (by norm_num)
  have hP_abs_memLp : MemLp (fun z : Fin d → ℝ => |P z|) 2 μ :=
    hP_memLp.abs
  have hOrth : ∀ γ δ : Fin d → ℕ,
      (∫ z : Fin d → ℝ, ψ γ z * ψ δ z ∂μ) =
        if γ = δ then 1 else 0 := by
    intro γ δ
    simpa only [ψ, μ] using
      (statopia_math_node_3390535027_2e30a56a d hd γ δ).2.2.1 γ δ
  have htheta_inj : Function.Injective θb := by
    intro α β h
    funext j
    exact Fin.ext (congrFun h j)
  have hPP_int : ∀ α β : Fin d → Fin (q + 1),
      Integrable (fun z : Fin d → ℝ => u α z * u β z) μ := by
    intro α β
    exact MeasureTheory.MemLp.integrable_mul (hu_memLp α) (hu_memLp β)
  have hPu_int : ∀ α : Fin d → Fin (q + 1),
      Integrable (fun z : Fin d → ℝ => u α z * P z) μ := by
    intro α
    exact MeasureTheory.MemLp.integrable_mul (hu_memLp α) hP_memLp
  have hP_expand₁ :
      (∫ z : Fin d → ℝ, P z * P z ∂μ) =
        ∑ α : Fin d → Fin (q + 1),
          ∫ z : Fin d → ℝ, u α z * P z ∂μ := by
    have hfun : (fun z : Fin d → ℝ => P z * P z) =
        fun z : Fin d → ℝ => ∑ α : Fin d → Fin (q + 1), u α z * P z := by
      funext z
      change (∑ α, u α z) * P z = ∑ α, u α z * P z
      rw [Finset.sum_mul]
    rw [hfun]
    exact integral_finset_sum Finset.univ (fun α _ => hPu_int α)
  have hP_expand₂ : ∀ α : Fin d → Fin (q + 1),
      (∫ z : Fin d → ℝ, u α z * P z ∂μ) =
        ∑ β : Fin d → Fin (q + 1),
          ∫ z : Fin d → ℝ, u α z * u β z ∂μ := by
    intro α
    have hfun : (fun z : Fin d → ℝ => u α z * P z) =
        fun z : Fin d → ℝ =>
          ∑ β : Fin d → Fin (q + 1), u α z * u β z := by
      funext z
      change u α z * (∑ β, u β z) = ∑ β, u α z * u β z
      rw [Finset.mul_sum]
    rw [hfun]
    exact integral_finset_sum Finset.univ (fun β _ => hPP_int α β)
  have hterm_integral : ∀ α β : Fin d → Fin (q + 1),
      (∫ z : Fin d → ℝ, u α z * u β z ∂μ) =
        coeff α * coeff β * (if θb α = θb β then 1 else 0) := by
    intro α β
    have hfun : (fun z : Fin d → ℝ => u α z * u β z) =
        fun z : Fin d → ℝ =>
          (coeff α * coeff β) * (ψ (θb α) z * ψ (θb β) z) := by
      funext z
      simp only [u]
      ring
    rw [hfun, integral_const_mul, hOrth]
  have hdiag :
      (∑ α : Fin d → Fin (q + 1),
        ∑ β : Fin d → Fin (q + 1),
          coeff α * coeff β * (if θb α = θb β then 1 else 0)) =
        ∑ α : Fin d → Fin (q + 1), (coeff α) ^ 2 := by
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_eq_single α]
    · simp only [if_true, mul_one, sq]
    · intro β _ hβα
      have hne : θb α ≠ θb β := by
        intro hEq
        exact hβα (htheta_inj hEq).symm
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α))
  have hcoeff_sq :
      (∑ α : Fin d → Fin (q + 1), (coeff α) ^ 2) =
        multiSum q (fun θ => multiFact θ * (c θ) ^ 2) := by
    have hαeq : ∀ α : Fin d → Fin (q + 1),
        (coeff α) ^ 2 =
          if active α then multiFact (θb α) * (c (θb α)) ^ 2 else 0 := by
      intro α
      by_cases hα : active α
      · simp only [coeff, hα, if_true]
        rw [show (c (θb α) * Real.sqrt (multiFact (θb α))) ^ 2 =
            (Real.sqrt (multiFact (θb α))) ^ 2 * (c (θb α)) ^ 2 by ring]
        rw [Real.sq_sqrt (le_of_lt (hmf_pos (θb α)))]
      · simp [coeff, hα]
    calc
      (∑ α : Fin d → Fin (q + 1), (coeff α) ^ 2) =
          ∑ α : Fin d → Fin (q + 1),
            (if active α then multiFact (θb α) * (c (θb α)) ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro α _
        exact hαeq α
      _ = multiSum q (fun θ => multiFact θ * (c θ) ^ 2) := by
        simp only [multiSum, active, θb]
  have hP_sq_integral :
      (∫ z : Fin d → ℝ, P z * P z ∂μ) =
        multiSum q (fun θ => multiFact θ * (c θ) ^ 2) := by
    calc
      (∫ z : Fin d → ℝ, P z * P z ∂μ) =
          ∑ α : Fin d → Fin (q + 1),
            ∫ z : Fin d → ℝ, u α z * P z ∂μ := hP_expand₁
      _ = ∑ α : Fin d → Fin (q + 1),
            ∑ β : Fin d → Fin (q + 1),
              ∫ z : Fin d → ℝ, u α z * u β z ∂μ := by
        apply Finset.sum_congr rfl
        intro α _
        exact hP_expand₂ α
      _ = ∑ α : Fin d → Fin (q + 1),
            ∑ β : Fin d → Fin (q + 1),
              coeff α * coeff β * (if θb α = θb β then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        exact hterm_integral α β
      _ = ∑ α : Fin d → Fin (q + 1), (coeff α) ^ 2 := hdiag
      _ = multiSum q (fun θ => multiFact θ * (c θ) ^ 2) := hcoeff_sq
  have hP_abs_int : Integrable (fun z : Fin d → ℝ => |P z|) μ :=
    hP_abs_memLp.integrable (by norm_num)
  have hHolderConj : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderTriple_iff 2 2 1).2 (by norm_num)
  have hmem_one : MemLp (fun _ : Fin d → ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using (memLp_const (μ := μ) (p := 2) (1 : ℝ))
  have hCauchy :
      (∫ z : Fin d → ℝ, |P z| ∂μ) ≤
        Real.sqrt (∫ z : Fin d → ℝ, P z * P z ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ)) hHolderConj
      (Eventually.of_forall fun _ => by norm_num)
      (Eventually.of_forall fun z => abs_nonneg (P z))
      hmem_one
      (by simpa using hP_abs_memLp)
    simpa [Real.sqrt_eq_rpow, sq_abs, sq, one_pow] using h
  let C : ℝ := lpNorm p h ^ γ / η ^ γ
  have hgdiff_bound : ∀ z : Fin d → ℝ, |g1 z - g0 z| ≤ C := by
    intro z
    have hb := g_smooth_increment_bound_49d94d7b
      d hd A p hp η hη γ hγ0 hγ1 (a + σ • z) h
    have heq : a + σ • z + h = a + h + σ • z := by abel
    simpa [g1, g0, C, heq] using hb
  have hC_nonneg : 0 ≤ C :=
    le_trans (abs_nonneg (g1 0 - g0 0)) (hgdiff_bound 0)
  have hg1_cont : Continuous g1 := by
    dsimp only [g1]
    exact hg_cont.comp (continuous_const.add (continuous_const.smul continuous_id))
  have hg0_cont : Continuous g0 := by
    dsimp only [g0]
    exact hg_cont.comp (continuous_const.add (continuous_const.smul continuous_id))
  have hgd_cont : Continuous (fun z : Fin d → ℝ => g1 z - g0 z) :=
    hg1_cont.sub hg0_cont
  have hdiffP_int :
      Integrable (fun z : Fin d → ℝ => (g1 z - g0 z) * P z) μ := by
    have hbd : ∀ᵐ z ∂μ, ‖g1 z - g0 z‖ ≤ C := by
      refine Eventually.of_forall ?_
      intro z
      simpa [Real.norm_eq_abs] using hgdiff_bound z
    have h := hP_int.mul_bdd hgd_cont.aestronglyMeasurable hbd
    simpa [mul_comm] using h
  have hintegral_abs_bound :
      |∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| ≤
        C * ∫ z : Fin d → ℝ, |P z| ∂μ := by
    calc
      |∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| ≤
          ∫ z : Fin d → ℝ, |(g1 z - g0 z) * P z| ∂μ :=
        MeasureTheory.abs_integral_le_integral_abs
      _ = ∫ z : Fin d → ℝ, |g1 z - g0 z| * |P z| ∂μ := by
        congr 1
        funext z
        exact abs_mul _ _
      _ ≤ ∫ z : Fin d → ℝ, C * |P z| ∂μ := by
        have hleft : Integrable (fun z : Fin d → ℝ =>
            |g1 z - g0 z| * |P z|) μ := by
          have h := hdiffP_int.norm
          simpa only [Real.norm_eq_abs, abs_mul] using h
        have hright : Integrable (fun z : Fin d → ℝ => C * |P z|) μ :=
          hP_abs_int.const_mul C
        apply MeasureTheory.integral_mono_ae hleft hright
        refine Eventually.of_forall ?_
        intro z
        exact mul_le_mul_of_nonneg_right (hgdiff_bound z) (abs_nonneg (P z))
      _ = C * ∫ z : Fin d → ℝ, |P z| ∂μ := by
        rw [integral_const_mul]
  have hdiff_integral_sqrt :
      |∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| ≤
        C * Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) := by
    have hCauchy' :
        (∫ z : Fin d → ℝ, |P z| ∂μ) ≤
          Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) := by
      simpa only [hP_sq_integral] using hCauchy
    exact le_trans hintegral_abs_bound
      (mul_le_mul_of_nonneg_left hCauchy' hC_nonneg)
  dsimp only
  change |multiSum q (fun θ => c θ * (Dexpr θ (a + h) - Dexpr θ a))| ≤
    (lpNorm p h ^ γ / (η ^ γ * σ ^ q)) *
      Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2))
  rw [hsum_eq]
  have hσpow_pos : 0 < σ ^ q := pow_pos hσ q
  have habs_factor :
      |(σ ^ q)⁻¹ *
          ∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| =
        (σ ^ q)⁻¹ *
          |∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| := by
    rw [abs_mul]
    have hinv_nonneg : 0 ≤ (σ ^ q)⁻¹ := inv_nonneg.mpr (le_of_lt hσpow_pos)
    simp [abs_of_nonneg hinv_nonneg]
  rw [habs_factor]
  calc
    (σ ^ q)⁻¹ *
        |∫ z : Fin d → ℝ, (g1 z - g0 z) * P z ∂μ| ≤
        (σ ^ q)⁻¹ *
          (C * Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hdiff_integral_sqrt
        (inv_nonneg.mpr (le_of_lt hσpow_pos))
    _ = (lpNorm p h ^ γ / (η ^ γ * σ ^ q)) *
          Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) := by
      dsimp only [C]
      field_simp [ne_of_gt hσpow_pos, (Real.rpow_pos_of_pos hη γ).ne']
  /- @proof-region region.target-node.session.ee0eab48dc79e2dc end -/

end Statlib.Imported

