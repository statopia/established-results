import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3842022307_5fa7d58f_8c32635c

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem smooth_cutoff_c1_approximation_on_coordinates_bc56ef4f : ∀ {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (R : ℝ) (hR : 0 < R)
    (ρ : ℝ → ℝ)
    (hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρ_one : ∀ t : ℝ, |t| ≤ R → ρ t = 1)
    (hρ_zero : ∀ t : ℝ, R + 1 ≤ |t| → ρ t = 0)
    (f : (I → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf_supp : ∀ x : I → ℝ, (∃ i : I, R ≤ |x i|) → f x = 0)
    (η : ℝ) (hη : 0 < η),
    ∃ P : MvPolynomial I ℝ,
      ∀ (x : I → ℝ) (q : I),
        |MvPolynomial.eval x P * (∏ i : I, ρ (x i)) - f x| ≤ η ∧
        |deriv (fun t : ℝ =>
              MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
                (∏ i : I, ρ ((x + t • (Pi.single q (1 : ℝ) : I → ℝ)) i))) 0 -
          deriv (fun t : ℝ =>
              f (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0| ≤ η := by
  /- @proof-region region.target-node.session.056e153db5770c7d begin -/
  intro I _ _ _ R hR ρ hρ_smooth hρ_one hρ_zero f hf_smooth hf_supp η hη
  classical
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hρ_diff : Differentiable ℝ ρ := hρ_smooth.differentiable (by simp)
  have hline_diff : ∀ (i : I) (x : I → ℝ),
      DifferentiableAt ℝ
        (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : I → ℝ)) (0 : ℝ) := by
    intro i x
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single i (1 : ℝ) : I → ℝ)).const_add x
    simpa using h.differentiableAt
  have hline_deriv : ∀ (i : I) (x : I → ℝ),
      deriv (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : I → ℝ)) 0 =
        (Pi.single i (1 : ℝ) : I → ℝ) := by
    intro i x
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single i (1 : ℝ) : I → ℝ)).const_add x
    simpa using h.deriv
  have hf_slice : ∀ (i : I) (x : I → ℝ),
      DifferentiableAt ℝ
        (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : I → ℝ))) (0 : ℝ) := by
    intro i x
    exact DifferentiableAt.comp (0 : ℝ) (by simpa using hf_diff x) (hline_diff i x)
  have hf_cont : ∀ i : I,
      Continuous (fun x : I → ℝ =>
        deriv (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : I → ℝ))) 0) := by
    have hpair : Continuous (fun p : (I → ℝ) × (I → ℝ) =>
        (fderiv ℝ f p.1) p.2) := hf_smooth.continuous_fderiv_apply (by simp)
    intro i
    let v : I → ℝ := Pi.single i (1 : ℝ)
    have heq : (fun x : I → ℝ =>
        deriv (fun t : ℝ => f (x + t • v)) 0) = fun x => fderiv ℝ f x v := by
      funext x
      have hd := fderiv_comp_deriv (𝕜 := ℝ) (0 : ℝ) (l := f)
        (f := fun t : ℝ => x + t • v) (by simpa using hf_diff x) (hline_diff i x)
      simpa [Function.comp_def, v, hline_deriv i x] using hd
    rw [show (fun x : I → ℝ =>
        deriv (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : I → ℝ))) 0) = fun x : I → ℝ =>
          deriv (fun t : ℝ => f (x + t • v)) 0 by rfl]
    rw [heq]
    exact hpair.comp (continuous_id.prodMk continuous_const)
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hdρ_cont : Continuous (deriv ρ) := hρ_smooth.continuous_deriv (by simp)
  have hboundρ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |ρ t| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
      hρ_cont.continuousOn
    have hM0 : 0 ≤ M := by
      have h0mem : (0 : ℝ) ∈ Set.Icc (-(R + 1)) (R + 1) := by
        constructor <;> linarith
      have h0 := hM 0 h0mem
      rw [Real.norm_eq_abs] at h0
      exact le_trans (abs_nonneg _) h0
    refine ⟨M, hM0, ?_⟩
    intro t
    by_cases ht : t ∈ Set.Icc (-(R + 1)) (R + 1)
    · have h := hM t ht
      simpa [Real.norm_eq_abs] using h
    · have hgt : R + 1 ≤ |t| := by
        by_cases hlo : -(R + 1) ≤ t
        · have hhi : ¬ t ≤ R + 1 := fun hhi => ht ⟨hlo, hhi⟩
          have htr : R + 1 < t := lt_of_not_ge hhi
          rw [abs_of_pos (by linarith)]
          linarith
        · have htl : t < -(R + 1) := lt_of_not_ge hlo
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [hρ_zero t hgt]
      simpa using hM0
  have hbounddρ : ∃ N : ℝ, 0 ≤ N ∧ ∀ t : ℝ, |deriv ρ t| ≤ N := by
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
      hdρ_cont.continuousOn
    have hN0 : 0 ≤ N := by
      have h0mem : (0 : ℝ) ∈ Set.Icc (-(R + 1)) (R + 1) := by
        constructor <;> linarith
      have h0 := hN 0 h0mem
      rw [Real.norm_eq_abs] at h0
      exact le_trans (abs_nonneg _) h0
    refine ⟨N, hN0, ?_⟩
    intro t
    by_cases ht : t ∈ Set.Icc (-(R + 1)) (R + 1)
    · have h := hN t ht
      simpa [Real.norm_eq_abs] using h
    · have hgt : R + 1 < |t| := by
        by_cases hlo : -(R + 1) ≤ t
        · have hhi : ¬ t ≤ R + 1 := fun hhi => ht ⟨hlo, hhi⟩
          have htr : R + 1 < t := lt_of_not_ge hhi
          rw [abs_of_pos (by linarith)]
          exact htr
        · have htl : t < -(R + 1) := lt_of_not_ge hlo
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hopen : IsOpen {s : ℝ | R + 1 < |s|} :=
        isOpen_lt continuous_const continuous_abs
      have heq : ρ =ᶠ[nhds t] (fun _ : ℝ => 0) := by
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact hρ_zero s (le_of_lt hs)
      have hder0 : deriv ρ t = deriv (fun _ : ℝ => 0) t := heq.deriv_eq
      have hzero : deriv ρ t = 0 := by simpa using hder0
      rw [hzero]
      simpa using hN0
  obtain ⟨Mρ, hMρ0, hMρ⟩ := hboundρ
  obtain ⟨Mρ', hMρ'0, hMρ'⟩ := hbounddρ
  let χ : (I → ℝ) → ℝ := fun x => ∏ i : I, ρ (x i)
  let dχ : (I → ℝ) → I → ℝ := fun x q =>
    deriv (fun t : ℝ => χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0
  have hχ_deriv : ∀ (x : I → ℝ) (q : I),
      dχ x q = deriv ρ (x q) * (∏ i ∈ Finset.univ.erase q, ρ (x i)) := by
    intro x q
    let v : I → ℝ := Pi.single q (1 : ℝ)
    let K : ℝ := ∏ i ∈ Finset.univ.erase q, ρ (x i)
    have hfun : (fun t : ℝ => χ (x + t • v)) =
        fun t : ℝ => K * ρ (x q + t) := by
      funext t
      dsimp [χ, K, v]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : I => ρ (x i + t * (Pi.single q (1 : ℝ) : I → ℝ) i))
        (Finset.mem_univ q)]
      have hqcoord : x q + t * (Pi.single q (1 : ℝ) : I → ℝ) q = x q + t := by
        simp
      rw [hqcoord]
      have hprod : (∏ i ∈ Finset.univ.erase q,
          ρ (x i + t * (Pi.single q (1 : ℝ) : I → ℝ) i)) =
          ∏ i ∈ Finset.univ.erase q, ρ (x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hicoord : x i + t * (Pi.single q (1 : ℝ) : I → ℝ) i = x i := by
          simp [hiq]
        rw [hicoord]
      rw [hprod, mul_comm]
    have hfun' : (fun t : ℝ =>
        χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) =
        fun t : ℝ => K * ρ (x q + t) := by
      simpa [v] using hfun
    dsimp [dχ]
    rw [hfun']
    rw [deriv_const_mul_field]
    have hconst_add := (hasDerivAt_id (0 : ℝ)).const_add (x q)
    have hline_deriv : deriv (fun t : ℝ => x q + t) 0 = 1 := by
      simpa using hconst_add.deriv
    have hrho_line : deriv (fun t : ℝ => ρ (x q + t)) 0 = deriv ρ (x q) := by
      have hd := deriv_comp (0 : ℝ) (h₂ := ρ) (h := fun t : ℝ => x q + t)
        (by simpa using hρ_diff (x q)) hconst_add.differentiableAt
      simpa [Function.comp_def, hline_deriv] using hd
    rw [hrho_line, mul_comm]
  let B : ℝ := Mρ ^ Fintype.card I
  let C : ℝ := Mρ' * Mρ ^ (Fintype.card I - 1)
  have hB0 : 0 ≤ B := pow_nonneg hMρ0 _
  have hC0 : 0 ≤ C := mul_nonneg hMρ'0 (pow_nonneg hMρ0 _)
  have hχ_bound : ∀ x : I → ℝ, |χ x| ≤ B := by
    intro x
    calc
      |χ x| = ∏ i : I, |ρ (x i)| := by
        simpa [χ] using Finset.abs_prod (Finset.univ : Finset I) (fun i : I => ρ (x i))
      _ ≤ ∏ _i : I, Mρ := by
        exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hMρ (x i))
      _ = B := by simp [B]
  have hdχ_bound : ∀ (x : I → ℝ) (q : I), |dχ x q| ≤ C := by
    intro x q
    rw [hχ_deriv x q, abs_mul]
    have hprod : |∏ i ∈ Finset.univ.erase q, ρ (x i)| ≤
        ∏ _i ∈ Finset.univ.erase q, Mρ := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hMρ (x i))
    calc
      |deriv ρ (x q)| * |∏ i ∈ Finset.univ.erase q, ρ (x i)|
          ≤ Mρ' * (∏ _i ∈ Finset.univ.erase q, Mρ) := by
            exact mul_le_mul (hMρ' (x q)) hprod (abs_nonneg _) hMρ'0
      _ = C := by
        have hcard : (Finset.univ.erase q).card = Fintype.card I - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
        simp [C, Finset.prod_const, hcard]

  let D : ℝ := max 1 (max B (B + C))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := by linarith
  have hB_D : B ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC_D : B + C ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  let δ : ℝ := η / D
  have hδpos : 0 < δ := div_pos hη hDpos
  have hδB : δ * B ≤ η := by
    have hmul : δ * B ≤ δ * D := mul_le_mul_of_nonneg_left hB_D (le_of_lt hδpos)
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hδD : δ * D = η := by
      dsimp [δ]
      field_simp
    linarith
  have hδBC : δ * (B + C) ≤ η := by
    have hmul : δ * (B + C) ≤ δ * D := mul_le_mul_of_nonneg_left hBC_D (le_of_lt hδpos)
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hδD : δ * D = η := by
      dsimp [δ]
      field_simp
    linarith
  obtain ⟨P, hP⟩ :=
    multivariate_c1_polynomial_approximation_on_box_5fa7d58f
      (fun _ : I => -(R + 2)) (fun _ : I => R + 2)
      (by intro i; linarith) f hf_slice hf_cont δ hδpos
  have hρ_deriv_small : ∀ t : ℝ, |t| ≤ R → deriv ρ t = 0 := by
    intro t ht
    have htle : t ≤ R := (abs_le.mp ht).2
    have htge : -R ≤ t := (abs_le.mp ht).1
    by_cases ht0 : 0 ≤ t
    · have ht_mR : -R < t := by linarith
      have hnear : ∀ᶠ s in nhdsWithin t (Set.Iic t), -R < s := by
        exact nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_mR)
      have hev : ρ =ᶠ[nhdsWithin t (Set.Iic t)] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [hnear, self_mem_nhdsWithin] with s hs hst
        have hsle : s ≤ t := hst
        exact hρ_one s (abs_le.mpr ⟨le_of_lt hs, by linarith⟩)
      have hpoint : (fun _ : ℝ => (1 : ℝ)) t = ρ t := (hρ_one t ht).symm
      have hderEq := hev.symm.derivWithin_eq hpoint
      have hconst : derivWithin (fun _ : ℝ => (1 : ℝ)) (Set.Iic t) t = 0 := by
        simpa using congrFun (derivWithin_const (Set.Iic t) (1 : ℝ)) t
      have hwithin0 : derivWithin ρ (Set.Iic t) t = 0 := by
        rw [← hderEq, hconst]
      have hglobal := (hρ_diff t).derivWithin (uniqueDiffWithinAt_Iic t)
      rw [hglobal] at hwithin0
      exact hwithin0
    · have ht0le : t ≤ 0 := le_of_not_ge ht0
      have ht_R : t < R := by linarith
      have hnear : ∀ᶠ s in nhdsWithin t (Set.Ici t), s < R := by
        exact nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_R)
      have hev : ρ =ᶠ[nhdsWithin t (Set.Ici t)] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [hnear, self_mem_nhdsWithin] with s hs hst
        have hsts : t ≤ s := hst
        exact hρ_one s (abs_le.mpr ⟨by linarith, le_of_lt hs⟩)
      have hpoint : (fun _ : ℝ => (1 : ℝ)) t = ρ t := (hρ_one t ht).symm
      have hderEq := hev.symm.derivWithin_eq hpoint
      have hconst : derivWithin (fun _ : ℝ => (1 : ℝ)) (Set.Ici t) t = 0 := by
        simpa using congrFun (derivWithin_const (Set.Ici t) (1 : ℝ)) t
      have hwithin0 : derivWithin ρ (Set.Ici t) t = 0 := by
        rw [← hderEq, hconst]
      have hglobal := (hρ_diff t).derivWithin (uniqueDiffWithinAt_Ici t)
      rw [hglobal] at hwithin0
      exact hwithin0
  have hρ_deriv_large : ∀ t : ℝ, R + 1 < |t| → deriv ρ t = 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | R + 1 < |s|} :=
      isOpen_lt continuous_const continuous_abs
    have heq : ρ =ᶠ[nhds t] (fun _ : ℝ => 0) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hρ_zero s (le_of_lt hs)
    have h := heq.deriv_eq
    simpa using h
  have hf_local_zero : ∀ (x : I → ℝ) (j : I), R < |x j| →
      f x = 0 ∧ ∀ q : I,
        deriv (fun t : ℝ => f (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0 = 0 := by
    intro x j hj
    constructor
    · exact hf_supp x ⟨j, le_of_lt hj⟩
    · intro q
      let v : I → ℝ := Pi.single q (1 : ℝ)
      have hcont_aff : Continuous (fun t : ℝ => x + t • v) := by
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hcont_g : Continuous (fun t : ℝ => |(x + t • v) j|) :=
        continuous_abs.comp ((continuous_apply j).comp hcont_aff)
      have hopen : IsOpen {t : ℝ | R < |(x + t • v) j|} :=
        isOpen_Ioi.preimage hcont_g
      have h0mem : (0 : ℝ) ∈ {t : ℝ | R < |(x + t • v) j|} := by
        simpa [v] using hj
      have hev_pos : ∀ᶠ t in nhds (0 : ℝ), R < |(x + t • v) j| :=
        hopen.mem_nhds h0mem
      have hev_f : (fun t : ℝ => f (x + t • v)) =ᶠ[nhds (0 : ℝ)] (fun _ : ℝ => 0) := by
        filter_upwards [hev_pos] with t ht
        exact hf_supp (x + t • v) ⟨j, le_of_lt ht⟩
      have hd := hev_f.deriv_eq
      simpa using hd
  have hprod_rule : ∀ (x : I → ℝ) (q : I),
      deriv (fun t : ℝ =>
        MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
          χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0 =
      deriv (fun t : ℝ =>
        MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 * χ x +
      MvPolynomial.eval x P * dχ x q := by
    intro x q
    let v : I → ℝ := Pi.single q (1 : ℝ)
    let Pline : ℝ → ℝ := fun t => MvPolynomial.eval (x + t • v) P
    let χline : ℝ → ℝ := fun t => χ (x + t • v)
    have hP_eval_diff : DifferentiableAt ℝ
        (fun y : I → ℝ => MvPolynomial.eval y P) x :=
      ((AnalyticOnNhd.eval_mvPolynomial P) x (Set.mem_univ x)).differentiableAt
    have hPline_diff : DifferentiableAt ℝ Pline 0 := by
      have hP_at : DifferentiableAt ℝ
          (fun y : I → ℝ => MvPolynomial.eval y P) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hP_eval_diff
      exact DifferentiableAt.comp (0 : ℝ)
        (g := fun y : I → ℝ => MvPolynomial.eval y P)
        (f := fun t : ℝ => x + t • v)
        hP_at (by simpa only [v] using hline_diff q x)
    have hχline_diff : DifferentiableAt ℝ χline 0 := by
      have hprod_diff : DifferentiableAt ℝ
          (∏ i ∈ (Finset.univ : Finset I),
            fun t : ℝ => ρ ((x + t • v) i)) 0 := by
        apply DifferentiableAt.finset_prod
        intro i hi
        have hcoord : DifferentiableAt ℝ
            (fun t : ℝ => (x + t • v) i) 0 := by
          fun_prop
        have hρi : DifferentiableAt ℝ ρ ((x + (0 : ℝ) • v) i) := by
          simpa only [zero_smul, add_zero] using hρ_diff (x i)
        exact DifferentiableAt.comp (0 : ℝ)
          (g := fun y : ℝ => ρ y)
          (f := fun t : ℝ => (x + t • v) i)
          hρi hcoord
      have hprod_fun : DifferentiableAt ℝ
          (fun t : ℝ => ∏ i ∈ (Finset.univ : Finset I), ρ ((x + t • v) i)) 0 := by
        convert hprod_diff using 1
        funext t
        simp [Finset.prod_apply]
      simpa [χline, χ] using hprod_fun
    have hd := deriv_mul hPline_diff hχline_diff
    simpa [Pline, χline, dχ, v] using hd
  refine ⟨P, ?_⟩
  intro x q
  by_cases hout : ∃ j : I, R + 1 < |x j|
  · rcases hout with ⟨j, hj⟩
    have hχ0 : χ x = 0 := by
      dsimp [χ]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hρ_zero (x j) (le_of_lt hj))
    have hdχ0 : dχ x q = 0 := by
      rw [hχ_deriv x q]
      by_cases hjq : j = q
      · subst j
        rw [hρ_deriv_large (x q) hj]
        simp
      · have hprod0 : (∏ i ∈ Finset.univ.erase q, ρ (x i)) = 0 := by
          exact Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hjq, Finset.mem_univ j⟩)
            (hρ_zero (x j) (le_of_lt hj))
        rw [hprod0, mul_zero]
    have hfloc := hf_local_zero x j (by linarith)
    have hdH0 : deriv (fun t : ℝ =>
        MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
          χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0 = 0 := by
      rw [hprod_rule x q, hχ0, hdχ0]
      simp
    have hdH0_raw : deriv (fun t : ℝ =>
        MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
          (∏ i : I, ρ ((x + t • (Pi.single q (1 : ℝ) : I → ℝ)) i))) 0 = 0 := by
      simpa [χ] using hdH0
    refine ⟨?_, ?_⟩
    · simpa [χ, hχ0, hfloc.1] using le_of_lt hη
    · rw [hdH0_raw, hfloc.2 q]
      simpa using le_of_lt hη
  · have hxle : ∀ i : I, |x i| ≤ R + 1 := by
      intro i
      exact le_of_not_gt (fun hi => hout ⟨i, hi⟩)
    have hxbox : ∀ i : I, -(R + 2) ≤ x i ∧ x i ≤ R + 2 := by
      intro i
      have hi : |x i| ≤ R + 2 := le_trans (hxle i) (by linarith)
      exact abs_le.mp hi
    have hPx := hP x hxbox
    have hPval : |MvPolynomial.eval x P - f x| ≤ δ := hPx.1
    have hPder : |deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 -
        deriv (fun t : ℝ =>
          f (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0| ≤ δ := hPx.2 q
    by_cases hall : ∀ i : I, |x i| ≤ R
    · have hχ1 : χ x = 1 := by
        dsimp [χ]
        apply Finset.prod_eq_one
        intro i hi
        exact hρ_one (x i) (hall i)
      have hdχ0 : dχ x q = 0 := by
        rw [hχ_deriv x q, hρ_deriv_small (x q) (hall q)]
        simp
      have hdH : deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
            χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0 =
          deriv (fun t : ℝ =>
            MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 := by
        rw [hprod_rule x q, hχ1, hdχ0]
        ring
      have hδη : δ ≤ η := by
        have hmul : δ * 1 ≤ δ * D :=
          mul_le_mul_of_nonneg_left hD1 (le_of_lt hδpos)
        have hδD : δ * D = η := by
          dsimp [δ]
          field_simp
        linarith
      have hdH_raw : deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
            (∏ i : I, ρ ((x + t • (Pi.single q (1 : ℝ) : I → ℝ)) i))) 0 =
          deriv (fun t : ℝ =>
            MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 := by
        simpa [χ] using hdH
      refine ⟨?_, ?_⟩
      · simpa [χ, hχ1] using le_trans hPval hδη
      · rw [hdH_raw]
        simpa using le_trans hPder hδη
    · push_neg at hall
      rcases hall with ⟨j, hj⟩
      have hfloc := hf_local_zero x j hj
      have hf0 := hfloc.1
      have hdf0 := hfloc.2 q
      have hPval0 : |MvPolynomial.eval x P| ≤ δ := by
        simpa [hf0] using hPval
      have hPder0 : |deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0| ≤ δ := by
        simpa [hdf0] using hPder
      have hdH_abs : |deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
            χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0| ≤ δ * B + δ * C := by
        rw [hprod_rule x q]
        calc
          |deriv (fun t : ℝ =>
                MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 *
                χ x + MvPolynomial.eval x P * dχ x q|
              ≤ |deriv (fun t : ℝ =>
                    MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0 *
                    χ x| + |MvPolynomial.eval x P * dχ x q| := abs_add_le _ _
          _ = |deriv (fun t : ℝ =>
                  MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P) 0| *
                  |χ x| + |MvPolynomial.eval x P| * |dχ x q| := by
                rw [abs_mul, abs_mul]
          _ ≤ δ * B + δ * C := by
                exact add_le_add
                  (mul_le_mul hPder0 (hχ_bound x) (abs_nonneg _) (le_of_lt hδpos))
                  (mul_le_mul hPval0 (hdχ_bound x q) (abs_nonneg _) (le_of_lt hδpos))
      have hdH_le : |deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
            χ (x + t • (Pi.single q (1 : ℝ) : I → ℝ))) 0| ≤ η := by
        have heq : δ * B + δ * C = δ * (B + C) := by ring
        linarith
      have hval_le : |MvPolynomial.eval x P * χ x| ≤ η := by
        have h1 : |MvPolynomial.eval x P * χ x| ≤ δ * B := by
          rw [abs_mul]
          exact mul_le_mul hPval0 (hχ_bound x) (abs_nonneg _) (le_of_lt hδpos)
        linarith
      have hdH_le_raw : |deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : I → ℝ)) P *
            (∏ i : I, ρ ((x + t • (Pi.single q (1 : ℝ) : I → ℝ)) i))) 0| ≤ η := by
        simpa [χ] using hdH_le
      refine ⟨?_, ?_⟩
      · simpa [χ, hf0] using hval_le
      · rw [hdf0]
        simpa only [sub_zero] using hdH_le_raw
  /- @proof-region region.target-node.session.056e153db5770c7d end -/

end Statlib.Imported

