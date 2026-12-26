import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_4239918983_e91f8559_4b8dcbf9

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib
open scoped Interval

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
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
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem polydisc_geometric_power_series_expansion_0df0f7a9 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (G : (Fin d → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (a : Fin d → ℂ)
    (ρ R : Fin d → ℝ)
    (hρ : ∀ j : Fin d, 0 ≤ ρ j)
    (hρR : ∀ j : Fin d, ρ j < R j),
    let c : (Fin d → ℕ) → ℂ := fun α =>
      (((2 * (Real.pi : ℂ)) * Complex.I) ^ d)⁻¹ *
        (((List.finRange d).foldl
          (fun (F : (Fin d → ℂ) → ℂ) (j : Fin d) =>
            fun (w : Fin d → ℂ) =>
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                F (Function.update w j
                      (a j + (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
                  (Complex.I * (R j : ℂ) *
                    Complex.exp (Complex.I * (t : ℂ))))
          (fun (ζ : Fin d → ℂ) =>
            G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1))) a)
    let term : (Fin d → ℂ) → (Fin d → ℕ) → ℂ :=
      fun z α => c α * ∏ j : Fin d, (z j - a j) ^ (α j)
    (∀ z : Fin d → ℂ, (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      Summable (fun α : Fin d → ℕ => ‖term z α‖) ∧
      HasSum (fun α : Fin d → ℕ => term z α) (G z)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ s : Finset (Fin d → ℕ),
      ∀ t : Finset (Fin d → ℕ), s ⊆ t →
        ∀ z : Fin d → ℂ, (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
          ‖(∑ α ∈ t, term z α) - G z‖ < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ s : Finset (Fin d → ℕ),
      ∀ t : Finset (Fin d → ℕ), Disjoint t s →
        ∀ z : Fin d → ℂ, (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
          (∑ α ∈ t, ‖term z α‖) < ε) := by
  /- @proof-region region.target-node.session.f99b387dd9843da2 begin -/
  classical
  intro d hd G hG a ρ R hρ hρR c term
  have hRpos : ∀ j : Fin d, 0 < R j := fun j => lt_of_le_of_lt (hρ j) (hρR j)
  let γ : Fin d → ℝ → ℂ := fun j t =>
    a j + (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  let step : ((Fin d → ℂ) → ℂ) → Fin d → (Fin d → ℂ) → ℂ :=
    fun F j w => ∫ t in (0 : ℝ)..(2 * Real.pi),
      F (Function.update w j (γ j t)) *
        (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    intro t
    rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I t
  have hgamma_mem : ∀ (j : Fin d) (t : ℝ), ‖γ j t - a j‖ = R j := by
    intro j t
    dsimp [γ]
    rw [show a j + (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - a j
        = (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hRpos j), hexp_norm t, mul_one]
  have hM : ∃ M : ℝ, 0 ≤ M ∧
      ∀ ζ : Fin d → ℂ, (∀ j : Fin d, ‖ζ j - a j‖ = R j) → ‖G ζ‖ ≤ M := by
    let T : Set (Fin d → ℂ) := {ζ | ∀ j, ζ j ∈ Metric.sphere (a j) (R j)}
    have hTcompact : IsCompact T := by
      apply isCompact_pi_infinite
      intro j
      exact isCompact_sphere (a j) (R j)
    have hcont : ContinuousOn (fun ζ : Fin d → ℂ => ‖G ζ‖) T :=
      (continuous_norm.comp hG.continuous).continuousOn
    obtain ⟨C, hC⟩ := hTcompact.exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro ζ hζ
    have hζT : ζ ∈ T := by
      intro j
      rw [Metric.mem_sphere, dist_eq_norm]
      exact hζ j
    have hCζ : ‖G ζ‖ ≤ C := by simpa using hC ζ hζT
    exact le_trans hCζ (le_max_left _ _)
  obtain ⟨M, hM0, hMb⟩ := hM
  have fold_bound : ∀ (B : ℝ) (F : (Fin d → ℂ) → ℂ) (L : List (Fin d)),
      L.Nodup → 0 ≤ B →
      (∀ ζ : Fin d → ℂ, (∀ j : Fin d, ‖ζ j - a j‖ = R j) → ‖F ζ‖ ≤ B) →
      ∀ w : Fin d → ℂ,
        (∀ j : Fin d, j ∉ L → ‖w j - a j‖ = R j) →
        ‖(L.foldl step F) w‖ ≤
          (2 * Real.pi) ^ L.length * (L.map (fun j : Fin d => R j)).prod * B := by
    intro B F L
    induction L using List.reverseRecOn with
    | nil =>
        intro _ _ hFB w hw
        simpa using hFB w (by intro j; exact hw j (by simp))
    | append_singleton L j ih =>
        intro hnod hB hFB w hw
        have hparts := List.nodup_append.mp hnod
        have hLNod : L.Nodup := hparts.1
        have hdisj := hparts.2.2
        have hjnot : j ∉ L := by
          intro hj
          exact hdisj j hj j (by simp) rfl
        have hIntBound : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
            ‖(L.foldl step F) (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
              (2 * Real.pi) ^ L.length * (L.map (fun j : Fin d => R j)).prod * B * R j := by
          intro t _
          have hw' : ∀ k : Fin d, k ∉ L →
              ‖(Function.update w j (γ j t)) k - a k‖ = R k := by
            intro k hkL
            by_cases hkj : k = j
            · subst k
              rw [Function.update_self]
              exact hgamma_mem j t
            · rw [Function.update_of_ne hkj]
              exact hw k (by simp [hkL, hkj])
          have hIH := ih hLNod hB hFB (Function.update w j (γ j t)) hw'
          have hderiv_norm :
              ‖Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = R j := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (hRpos j), hexp_norm t, mul_one]
          rw [norm_mul, hderiv_norm]
          exact mul_le_mul_of_nonneg_right hIH (le_of_lt (hRpos j))
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 2 * Real.pi)
          (C := (2 * Real.pi) ^ L.length *
            (L.map (fun j : Fin d => R j)).prod * B * R j)
          (f := fun t : ℝ =>
            (L.foldl step F) (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          hIntBound
        have hlen : |(2 * Real.pi) - (0 : ℝ)| = 2 * Real.pi := by
          rw [sub_zero, abs_of_pos]
          positivity
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        dsimp [step]
        calc
          ‖∫ t in (0 : ℝ)..(2 * Real.pi),
              (L.foldl step F)
                (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
              ≤ ((2 * Real.pi) ^ L.length * (L.map (fun j : Fin d => R j)).prod * B * R j) *
                  |(2 * Real.pi) - (0 : ℝ)| := hint
          _ = (2 * Real.pi) ^ (L ++ [j]).length *
                ((L ++ [j]).map (fun j : Fin d => R j)).prod * B := by
                rw [hlen]
                simp [List.length_append, List.map_append, List.prod_append, pow_succ]
                ring
  let Tset : Set (Fin d → ℂ) :=
    {ζ | ∀ j : Fin d, ‖ζ j - a j‖ = R j}
  have hγcont : ∀ j : Fin d, Continuous (γ j) := by
    intro j
    dsimp [γ]
    fun_prop
  have hderiv_cont : ∀ j : Fin d,
      Continuous (fun t : ℝ =>
        Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
    intro j
    fun_prop
  have fold_cont : ∀ (L : List (Fin d)) (F : (Fin d → ℂ) → ℂ),
      ContinuousOn F Tset →
      ∀ {X : Type} [TopologicalSpace X] (φ : X → Fin d → ℂ),
        Continuous φ →
        (∀ x : X, ∀ k : Fin d, k ∉ L → ‖φ x k - a k‖ = R k) →
        Continuous (fun x : X => (L.foldl step F) (φ x)) := by
    intro L F
    induction L using List.reverseRecOn with
    | nil =>
        intro hF X _ φ hφ hmem
        exact hF.comp_continuous hφ (fun x => by
          intro k
          exact hmem x k (by simp))
    | append_singleton L l ih =>
        intro hF X _ φ hφ hmem
        let Φ : X × ℝ → Fin d → ℂ :=
          fun p => Function.update (φ p.1) l (γ l p.2)
        have hΦcont : Continuous Φ := by
          refine continuous_pi ?_
          intro k
          by_cases hkl : k = l
          · subst k
            have hcoord :
                (fun p : X × ℝ => Φ p l) = fun p => γ l p.2 := by
              funext p
              simp [Φ]
            rw [hcoord]
            exact (hγcont l).comp continuous_snd
          · have hcoord :
                (fun p : X × ℝ => Φ p k) = fun p => φ p.1 k := by
              funext p
              simp [Φ, Function.update_of_ne hkl]
            rw [hcoord]
            exact (continuous_apply k).comp (hφ.comp continuous_fst)
        have hmemΦ : ∀ p : X × ℝ, ∀ k : Fin d, k ∉ L →
            ‖Φ p k - a k‖ = R k := by
          intro p k hkL
          by_cases hkl : k = l
          · subst k
            have hcoord : Φ p l = γ l p.2 := by
              simp [Φ]
            rw [hcoord]
            exact hgamma_mem l p.2
          · have hcoord : Φ p k = φ p.1 k := by
              simp [Φ, Function.update_of_ne hkl]
            rw [hcoord]
            exact hmem p.1 k (by simp [hkL, hkl])
        have hinner :
            Continuous (fun p : X × ℝ => (L.foldl step F) (Φ p)) :=
          ih hF Φ hΦcont hmemΦ
        let f : X → ℝ → ℂ := fun x t =>
          (L.foldl step F) (Function.update (φ x) l (γ l t)) *
            (Complex.I * (R l : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        have hfcont : Continuous (Function.uncurry f) := by
          have hprod : Continuous (fun p : X × ℝ =>
              ((L.foldl step F) (Φ p)) *
                (Complex.I * (R l : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) :=
            hinner.mul ((hderiv_cont l).comp continuous_snd)
          simpa [Function.uncurry, f, Φ] using hprod
        have hrewrite :
            (fun x : X => ((L ++ [l]).foldl step F) (φ x)) =
              fun x => ∫ t in (0 : ℝ)..(2 * Real.pi), f x t := by
          funext x
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          dsimp [step, f]
        rw [hrewrite]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hfcont 0 (2 * Real.pi)
  have fold_smul : ∀ (C : ℂ) (F : (Fin d → ℂ) → ℂ) (L : List (Fin d))
      (w : Fin d → ℂ),
      (L.foldl step (fun ζ => C * F ζ)) w = C * (L.foldl step F) w := by
    intro C F L
    induction L using List.reverseRecOn with
    | nil => intro w; rfl
    | append_singleton L j ih =>
        intro w
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp [step]
        have hfun :
            (fun t : ℝ =>
              (L.foldl step (fun ζ => C * F ζ))
                (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ =>
              C * ((L.foldl step F)
                (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          funext t
          rw [ih (Function.update w j (γ j t))]
          ring
        rw [hfun, intervalIntegral.integral_const_mul]
  have fold_sum : ∀ {ι : Type} (s : Finset ι)
      (Fam : ι → (Fin d → ℂ) → ℂ),
      (∀ i ∈ s, ContinuousOn (Fam i) Tset) →
      ∀ (L : List (Fin d)), L.Nodup →
      ∀ w : Fin d → ℂ,
        (∀ k : Fin d, k ∉ L → ‖w k - a k‖ = R k) →
        (L.foldl step (fun ζ => ∑ i ∈ s, Fam i ζ)) w =
          ∑ i ∈ s, (L.foldl step (Fam i)) w := by
    intro ι s Fam hFam L
    induction L using List.reverseRecOn with
    | nil =>
        intro _ w _
        simp
    | append_singleton L j ih =>
        intro hnod w hw
        have hparts := List.nodup_append.mp hnod
        have hLNod : L.Nodup := hparts.1
        have hdisj := hparts.2.2
        have hjnot : j ∉ L := by
          intro hj
          exact hdisj j hj j (by simp) rfl
        let Φ : ℝ → Fin d → ℂ := fun t => Function.update w j (γ j t)
        have hΦcont : Continuous Φ := by
          refine continuous_pi ?_
          intro k
          by_cases hkj : k = j
          · subst k
            have hcoord : (fun t : ℝ => Φ t j) = fun t => γ j t := by
              funext t
              simp [Φ]
            rw [hcoord]
            exact hγcont j
          · have hcoord : (fun t : ℝ => Φ t k) = fun _ => w k := by
              funext t
              simp [Φ, Function.update_of_ne hkj]
            rw [hcoord]
            exact continuous_const
        have hΦmem : ∀ t : ℝ, ∀ k : Fin d, k ∉ L →
            ‖Φ t k - a k‖ = R k := by
          intro t k hkL
          by_cases hkj : k = j
          · subst k
            have hcoord : Φ t j = γ j t := by simp [Φ]
            rw [hcoord]
            exact hgamma_mem j t
          · have hcoord : Φ t k = w k := by
              simp [Φ, Function.update_of_ne hkj]
            rw [hcoord]
            exact hw k (by simp [hkL, hkj])
        have hcont_i : ∀ i ∈ s,
            Continuous (fun t : ℝ =>
              (L.foldl step (Fam i)) (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          intro i hi
          have hinner : Continuous (fun t : ℝ =>
              (L.foldl step (Fam i)) (Function.update w j (γ j t))) :=
            fold_cont L (Fam i) (hFam i hi) Φ hΦcont hΦmem
          exact hinner.mul (hderiv_cont j)
        have hli : ∀ i ∈ s,
            IntervalIntegrable
              (fun t : ℝ =>
                (L.foldl step (Fam i)) (Function.update w j (γ j t)) *
                  (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
              volume 0 (2 * Real.pi) := by
          intro i hi
          exact (hcont_i i hi).intervalIntegrable 0 (2 * Real.pi)
        have hinner_rewrite : ∀ t : ℝ,
            (L.foldl step (fun ζ => ∑ i ∈ s, Fam i ζ))
              (Function.update w j (γ j t)) =
            ∑ i ∈ s, (L.foldl step (Fam i))
              (Function.update w j (γ j t)) := by
          intro t
          exact ih hLNod (Function.update w j (γ j t)) (hΦmem t)
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp [step]
        have hfun :
            (fun t : ℝ =>
              (L.foldl step (fun ζ => ∑ i ∈ s, Fam i ζ))
                (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ =>
              ∑ i ∈ s,
                ((L.foldl step (Fam i))
                  (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          funext t
          rw [hinner_rewrite t, Finset.sum_mul]
        rw [hfun, intervalIntegral.integral_finset_sum hli]
  have fold_sub : ∀ (F G : (Fin d → ℂ) → ℂ),
      ContinuousOn F Tset → ContinuousOn G Tset →
      ∀ (L : List (Fin d)), L.Nodup → ∀ w : Fin d → ℂ,
        (∀ k : Fin d, k ∉ L → ‖w k - a k‖ = R k) →
        (L.foldl step (fun ζ => F ζ - G ζ)) w =
          (L.foldl step F) w - (L.foldl step G) w := by
    intro F G hF hG L
    induction L using List.reverseRecOn with
    | nil =>
        intro _ w _
        rfl
    | append_singleton L j ih =>
        intro hnod w hw
        have hparts := List.nodup_append.mp hnod
        have hLNod : L.Nodup := hparts.1
        let Φ : ℝ → Fin d → ℂ := fun t => Function.update w j (γ j t)
        have hΦcont : Continuous Φ := by
          refine continuous_pi ?_
          intro k
          by_cases hkj : k = j
          · subst k
            have hcoord : (fun t : ℝ => Φ t j) = fun t => γ j t := by
              funext t
              simp [Φ]
            rw [hcoord]
            exact hγcont j
          · have hcoord : (fun t : ℝ => Φ t k) = fun _ => w k := by
              funext t
              simp [Φ, Function.update_of_ne hkj]
            rw [hcoord]
            exact continuous_const
        have hΦmem : ∀ t : ℝ, ∀ k : Fin d, k ∉ L →
            ‖Φ t k - a k‖ = R k := by
          intro t k hkL
          by_cases hkj : k = j
          · subst k
            have hcoord : Φ t j = γ j t := by simp [Φ]
            rw [hcoord]
            exact hgamma_mem j t
          · have hcoord : Φ t k = w k := by
              simp [Φ, Function.update_of_ne hkj]
            rw [hcoord]
            exact hw k (by simp [hkL, hkj])
        have hcontF : Continuous (fun t : ℝ =>
            (L.foldl step F) (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          have hinner := fold_cont L F hF Φ hΦcont hΦmem
          exact hinner.mul (hderiv_cont j)
        have hcontG : Continuous (fun t : ℝ =>
            (L.foldl step G) (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          have hinner := fold_cont L G hG Φ hΦcont hΦmem
          exact hinner.mul (hderiv_cont j)
        have hliF : IntervalIntegrable
            (fun t : ℝ =>
              (L.foldl step F) (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
            volume 0 (2 * Real.pi) :=
          hcontF.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
        have hliG : IntervalIntegrable
            (fun t : ℝ =>
              (L.foldl step G) (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
            volume 0 (2 * Real.pi) :=
          hcontG.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp [step]
        have hfun :
            (fun t : ℝ =>
              (L.foldl step (fun ζ => F ζ - G ζ))
                (Function.update w j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ =>
              (L.foldl step F) (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))) -
              (L.foldl step G) (Function.update w j (γ j t)) *
                (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
          funext t
          rw [ih hLNod (Function.update w j (γ j t)) (hΦmem t)]
          ring
        rw [hfun, intervalIntegral.integral_sub hliF hliG]
  have fold_w_const : ∀ (F : (Fin d → ℂ) → ℂ) (L : List (Fin d)),
      ∀ w₁ w₂ : Fin d → ℂ,
        (∀ j : Fin d, j ∉ L → w₁ j = w₂ j) →
        (L.foldl step F) w₁ = (L.foldl step F) w₂ := by
    intro F L
    induction L using List.reverseRecOn with
    | nil =>
        intro w₁ w₂ hw
        have : w₁ = w₂ := by
          funext j
          exact hw j (by simp)
        rw [this]
    | append_singleton L j ih =>
        intro w₁ w₂ hw
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp [step]
        have hfun :
            (fun t : ℝ =>
              (L.foldl step F)
                (Function.update w₁ j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ =>
              (L.foldl step F)
                (Function.update w₂ j (γ j t)) *
              (Complex.I * (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
          funext t
          congr 1
          apply ih
          intro k hk
          by_cases hkj : k = j
          · subst k
            simp
          · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
            exact hw k (by simp [hk, hkj])
        rw [hfun]
  let P : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hPnorm : ‖P‖ = 2 * Real.pi := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    dsimp [P]
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, h2, hpi]
  have norm_fold_le : ∀ (F : (Fin d → ℂ) → ℂ) (B : ℝ), 0 ≤ B →
      (∀ ζ : Fin d → ℂ, (∀ j : Fin d, ‖ζ j - a j‖ = R j) → ‖F ζ‖ ≤ B) →
      ‖(P ^ d)⁻¹ * ((List.finRange d).foldl step F) a‖ ≤
        (∏ j : Fin d, R j) * B := by
    intro F B hB hFB
    have hfold := fold_bound B F (List.finRange d) (List.nodup_finRange d) hB hFB a (by simp)
    have hlistprod :
        (List.map (fun j : Fin d => R j) (List.finRange d)).prod = ∏ j : Fin d, R j :=
      (Fin.prod_univ_def (fun j : Fin d => R j)).symm
    rw [hlistprod, List.length_finRange] at hfold
    have hPpow_norm : ‖P ^ d‖ = (2 * Real.pi) ^ d := by rw [norm_pow, hPnorm]
    have hinvnorm : ‖(P ^ d)⁻¹‖ = ((2 * Real.pi) ^ d)⁻¹ := by
      rw [norm_inv, hPpow_norm]
    have hpowpos : 0 < (2 * Real.pi) ^ d := by positivity
    calc
      ‖(P ^ d)⁻¹ * ((List.finRange d).foldl step F) a‖
          = ‖(P ^ d)⁻¹‖ * ‖(List.finRange d).foldl step F a‖ := norm_mul _ _
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
            ((2 * Real.pi) ^ d * (∏ j : Fin d, R j) * B) := by
            rw [hinvnorm]
            exact mul_le_mul_of_nonneg_left hfold (by positivity)
      _ = (∏ j : Fin d, R j) * B := by
            field_simp [hpowpos.ne']
  have geom_one : ∀ (r : ℂ), ‖r‖ < 1 →
      Summable (fun n : ℕ => ‖r ^ n‖) ∧ HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := by
    intro r hr
    exact ⟨summable_norm_geometric_of_norm_lt_one hr, hasSum_geometric_of_norm_lt_one hr⟩
  have geom_pi : ∀ (n : ℕ) (hn : 1 ≤ n) (r : Fin n → ℂ),
      (∀ j : Fin n, ‖r j‖ < 1) →
      Summable (fun α : Fin n → ℕ => ‖∏ j : Fin n, r j ^ α j‖) ∧
      HasSum (fun α : Fin n → ℕ => ∏ j : Fin n, r j ^ α j)
        (∏ j : Fin n, (1 - r j)⁻¹) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero =>
            intro r hr
            let e1 : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
            have hnorm_nat : Summable (fun k : ℕ => ‖(r 0) ^ k‖) :=
              (geom_one (r 0) (hr 0)).1
            have hhas_nat : HasSum (fun k : ℕ => (r 0) ^ k) (1 - r 0)⁻¹ :=
              (geom_one (r 0) (hr 0)).2
            have hcomp_fun :
                (fun α : Fin 1 → ℕ => ∏ j : Fin 1, r j ^ α j) =
                  (fun k : ℕ => (r 0) ^ k) ∘ (⇑e1) := by
              funext α
              simp [e1, Equiv.funUnique]
            have hcomp_norm :
                (fun α : Fin 1 → ℕ => ‖∏ j : Fin 1, r j ^ α j‖) =
                  (fun k : ℕ => ‖(r 0) ^ k‖) ∘ (⇑e1) := by
              funext α
              simp [e1, Equiv.funUnique]
            constructor
            · rw [hcomp_norm]
              exact (Equiv.summable_iff e1).mpr hnorm_nat
            · have htarget :
                  (∏ j : Fin 1, (1 - r j)⁻¹) = (1 - r 0)⁻¹ := by simp
              rw [htarget, hcomp_fun]
              exact (Equiv.hasSum_iff e1).mpr hhas_nat
        | succ m =>
            intro r hr
            have hih := ih (by omega : 1 ≤ m + 1) (fun i : Fin (m + 1) => r i.succ)
              (fun i => hr i.succ)
            let e : (ℕ × (Fin (m + 1) → ℕ)) ≃ (Fin (m + 2) → ℕ) :=
              { toFun := fun p => Fin.cons p.1 p.2
                invFun := fun α => (α 0, fun i : Fin (m + 1) => α i.succ)
                left_inv := by
                  intro p
                  rcases p with ⟨k, β⟩
                  simp [Fin.cons_zero, Fin.cons_succ]
                right_inv := by
                  intro α
                  funext i
                  refine Fin.cases ?_ ?_ i
                  · simp [Fin.cons_zero]
                  · intro j
                    simp [Fin.cons_succ] }
            let B : ℕ → ℂ := fun k => (r 0) ^ k
            let A : (Fin (m + 1) → ℕ) → ℂ :=
              fun β => ∏ j : Fin (m + 1), r j.succ ^ β j
            have h0 := geom_one (r 0) (hr 0)
            have hprod_norm :
                Summable (fun z : ℕ × (Fin (m + 1) → ℕ) =>
                  ‖B z.1 * A z.2‖) :=
              Summable.mul_norm h0.1 hih.1
            have hprod_summable :
                Summable (fun z : ℕ × (Fin (m + 1) → ℕ) =>
                  B z.1 * A z.2) :=
              Summable.of_norm (by simpa [B, A] using hprod_norm)
            have hprod_has :
                HasSum (fun z : ℕ × (Fin (m + 1) → ℕ) =>
                  B z.1 * A z.2)
                  ((1 - r 0)⁻¹ * ∏ j : Fin (m + 1), (1 - r j.succ)⁻¹) :=
              HasSum.mul h0.2 hih.2 hprod_summable
            have hpoint :
                ∀ z : ℕ × (Fin (m + 1) → ℕ),
                  (∏ j : Fin (m + 2), r j ^ (Fin.cons z.1 z.2 j)) =
                    B z.1 * A z.2 := by
              intro z
              rcases z with ⟨k, β⟩
              rw [Fin.prod_univ_succ]
              simp [B, A, Fin.cons_zero, Fin.cons_succ]
            have hfun_comp :
                (fun α : Fin (m + 2) → ℕ =>
                    ∏ j : Fin (m + 2), r j ^ α j) ∘ (⇑e) =
                  (fun z : ℕ × (Fin (m + 1) → ℕ) => B z.1 * A z.2) := by
              funext z
              exact hpoint z
            have hnorm_comp :
                (fun α : Fin (m + 2) → ℕ =>
                    ‖∏ j : Fin (m + 2), r j ^ α j‖) ∘ (⇑e) =
                  (fun z : ℕ × (Fin (m + 1) → ℕ) =>
                    ‖B z.1 * A z.2‖) := by
              funext z
              have hz := congrArg (fun x : ℂ => ‖x‖) (hpoint z)
              simpa [e, Function.comp_apply] using hz
            constructor
            · exact (Equiv.summable_iff e).mp (by
                rw [hnorm_comp]
                exact hprod_norm)
            · refine (Equiv.hasSum_iff e).mp ?_
              rw [hfun_comp]
              have htarget :
                  (∏ j : Fin (m + 2), (1 - r j)⁻¹) =
                    (1 - r 0)⁻¹ * ∏ j : Fin (m + 1), (1 - r j.succ)⁻¹ := by
                rw [Fin.prod_univ_succ]
              rw [htarget]
              exact hprod_has
  have hcoeff_bound : ∀ α : Fin d → ℕ,
      ‖c α‖ ≤ M * ∏ j : Fin d, (R j)⁻¹ ^ (α j) := by
    intro α
    let Fα : (Fin d → ℂ) → ℂ :=
      fun ζ => G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1)
    have hFα_bound : ∀ ζ : Fin d → ℂ,
        (∀ j : Fin d, ‖ζ j - a j‖ = R j) →
        ‖Fα ζ‖ ≤ M * ∏ j : Fin d, (R j)⁻¹ ^ (α j + 1) := by
      intro ζ hζ
      have hden : ‖∏ j : Fin d, (ζ j - a j) ^ (α j + 1)‖ =
          ∏ j : Fin d, (R j) ^ (α j + 1) := by
        rw [norm_prod]
        apply Finset.prod_congr rfl
        intro j _
        rw [norm_pow, hζ j]
      have hdenpos : 0 < ∏ j : Fin d, (R j) ^ (α j + 1) := by
        apply Finset.prod_pos
        intro j _
        exact pow_pos (hRpos j) _
      dsimp [Fα]
      rw [norm_div, hden]
      calc
        ‖G ζ‖ / (∏ j : Fin d, (R j) ^ (α j + 1))
            ≤ M / (∏ j : Fin d, (R j) ^ (α j + 1)) := by
              gcongr
              exact hMb ζ hζ
        _ = M * ∏ j : Fin d, (R j)⁻¹ ^ (α j + 1) := by
              rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
              congr 1
              apply Finset.prod_congr rfl
              intro j _
              rw [inv_pow]
    have hB_nonneg : 0 ≤ M * ∏ j : Fin d, (R j)⁻¹ ^ (α j + 1) := by
      apply mul_nonneg hM0
      apply Finset.prod_nonneg
      intro j _
      exact pow_nonneg (inv_nonneg.mpr (le_of_lt (hRpos j))) _
    have hnorm := norm_fold_le Fα _ hB_nonneg hFα_bound
    have hceq : c α = (P ^ d)⁻¹ * ((List.finRange d).foldl step Fα) a := by
      rfl
    rw [hceq]
    calc
      ‖(P ^ d)⁻¹ * ((List.finRange d).foldl step Fα) a‖
          ≤ (∏ j : Fin d, R j) *
              (M * ∏ j : Fin d, (R j)⁻¹ ^ (α j + 1)) := hnorm
      _ = M * ∏ j : Fin d, (R j)⁻¹ ^ (α j) := by
            have hprod_step :
                (∏ j : Fin d, R j) *
                  (∏ j : Fin d, (R j)⁻¹ ^ (α j + 1)) =
                ∏ j : Fin d, (R j)⁻¹ ^ (α j) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro j _
              rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (hRpos j).ne', one_mul]
            rw [← mul_assoc, mul_comm (∏ j : Fin d, R j) M,
              mul_assoc, hprod_step]
  let q : Fin d → ℝ := fun j => ρ j / R j
  let Q : (Fin d → ℕ) → ℝ := fun α => ∏ j : Fin d, q j ^ (α j)
  have hq_nonneg : ∀ j : Fin d, 0 ≤ q j := by
    intro j
    exact div_nonneg (hρ j) (le_of_lt (hRpos j))
  have hq_lt_one : ∀ j : Fin d, q j < 1 := by
    intro j
    exact (div_lt_one (hRpos j)).mpr (hρR j)
  have hQ_nonneg : ∀ α : Fin d → ℕ, 0 ≤ Q α := by
    intro α
    apply Finset.prod_nonneg
    intro j _
    exact pow_nonneg (hq_nonneg j) _
  have hQsum : Summable Q := by
    let rq : Fin d → ℂ := fun j => (q j : ℂ)
    have hrq : ∀ j : Fin d, ‖rq j‖ < 1 := by
      intro j
      dsimp [rq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq_nonneg j)]
      exact hq_lt_one j
    have hgeomq := (geom_pi d hd rq hrq).1
    have hnorm_eq : (fun α : Fin d → ℕ => ‖∏ j : Fin d, rq j ^ α j‖) = Q := by
      funext α
      dsimp [Q]
      rw [norm_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [norm_pow]
      simp [rq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq_nonneg j)]
    rw [← hnorm_eq]
    exact hgeomq
  have hQ_cauchy : ∀ δ : ℝ, 0 < δ →
      ∃ s : Finset (Fin d → ℕ), ∀ r : Finset (Fin d → ℕ),
        Disjoint r s → ∑ α ∈ r, Q α < δ := by
    intro δ hδ
    have hc : CauchySeq (fun s : Finset (Fin d → ℕ) => ∑ α ∈ s, Q α) :=
      (summable_iff_cauchySeq_finset).mp hQsum
    obtain ⟨s, hs⟩ := (cauchySeq_finset_iff_vanishing_norm.mp hc) δ hδ
    refine ⟨s, fun r hr => ?_⟩
    have hnorm := hs r hr
    rw [Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg (fun α _ => hQ_nonneg α))] at hnorm
    exact hnorm
  let invRprod : ℝ := ∏ j : Fin d, (R j)⁻¹
  have hinvR_nonneg : 0 ≤ invRprod := by
    apply Finset.prod_nonneg
    intro j _
    exact inv_nonneg.mpr (le_of_lt (hRpos j))
  have hRprod_invR : (∏ j : Fin d, R j) * invRprod = 1 := by
    dsimp [invRprod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    exact mul_inv_cancel₀ (hRpos j).ne'
  have hasSum_eventually : ∀ {ι : Type} {f : ι → ℂ} {b : ℂ},
      HasSum f b → ∀ η : ℝ, 0 < η →
      ∃ v : Finset ι, ∀ u : Finset ι, v ⊆ u →
        ‖(∑ i ∈ u, f i) - b‖ < η := by
    intro ι f b hf η hη
    have ht : Tendsto (fun u : Finset ι => ∑ i ∈ u, f i) atTop (nhds b) := hf
    rw [Metric.tendsto_nhds] at ht
    have hev := ht η hη
    rw [Filter.eventually_atTop] at hev
    obtain ⟨v, hv⟩ := hev
    refine ⟨v, fun u hu => ?_⟩
    have hdist := hv u hu
    simpa [dist_eq_norm] using hdist
  have geom_zeta : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      ∀ ζ : Fin d → ℂ, ζ ∈ Tset →
        HasSum (fun α : Fin d → ℕ =>
          (∏ j : Fin d, (ζ j - a j)⁻¹) *
            ∏ j : Fin d,
              ((z j - a j) / (ζ j - a j)) ^ (α j))
          (1 / ∏ j : Fin d, (ζ j - z j)) ∧
        (∀ α : Fin d → ℕ,
          ‖(∏ j : Fin d, (ζ j - a j)⁻¹) *
            ∏ j : Fin d,
              ((z j - a j) / (ζ j - a j)) ^ (α j)‖ ≤ invRprod * Q α) := by
    intro z hz ζ hζ
    have hneA : ∀ j : Fin d, ζ j - a j ≠ 0 := by
      intro j h0
      have hRzero : R j = 0 := by
        have h0' := hζ j
        rw [h0, norm_zero] at h0'
        exact h0'.symm
      exact (hRpos j).ne' hRzero
    have hneZ : ∀ j : Fin d, ζ j - z j ≠ 0 := by
      intro j h0
      have hζz : ζ j = z j := sub_eq_zero.mp h0
      have hzeq : ‖z j - a j‖ = R j := by
        rw [← hζz]
        exact hζ j
      have hzle := hz j
      linarith [hρR j]
    let rζ : Fin d → ℂ := fun j => (z j - a j) / (ζ j - a j)
    have hrζ_le : ∀ j : Fin d, ‖rζ j‖ ≤ q j := by
      intro j
      dsimp [rζ, q]
      rw [norm_div, hζ j]
      exact div_le_div_of_nonneg_right (hz j) (le_of_lt (hRpos j))
    have hrζ : ∀ j : Fin d, ‖rζ j‖ < 1 :=
      fun j => lt_of_le_of_lt (hrζ_le j) (hq_lt_one j)
    have hpi := geom_pi d hd rζ hrζ
    let fac : ℂ := ∏ j : Fin d, (ζ j - a j)⁻¹
    have hfac_norm : ‖fac‖ = invRprod := by
      dsimp [fac, invRprod]
      rw [norm_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [norm_inv, hζ j]
    have hcoord : ∀ j : Fin d,
        (ζ j - a j)⁻¹ * (1 - rζ j)⁻¹ = (ζ j - z j)⁻¹ := by
      intro j
      have h1r : 1 - rζ j = (ζ j - z j) / (ζ j - a j) := by
        dsimp [rζ]
        field_simp [hneA j]
        ring
      rw [h1r, inv_div]
      field_simp [hneA j, hneZ j]
    have hsum_eq : fac * (∏ j : Fin d, (1 - rζ j)⁻¹) =
        1 / ∏ j : Fin d, (ζ j - z j) := by
      calc
        fac * (∏ j : Fin d, (1 - rζ j)⁻¹)
            = ∏ j : Fin d, ((ζ j - a j)⁻¹ * (1 - rζ j)⁻¹) := by
              dsimp [fac]
              rw [← Finset.prod_mul_distrib]
        _ = ∏ j : Fin d, (ζ j - z j)⁻¹ :=
              Finset.prod_congr rfl (fun j _ => hcoord j)
        _ = (∏ j : Fin d, (ζ j - z j))⁻¹ := by
              rw [Finset.prod_inv_distrib]
        _ = 1 / ∏ j : Fin d, (ζ j - z j) := by
              rw [one_div]
    have hHas :
        HasSum (fun α : Fin d → ℕ =>
          fac * ∏ j : Fin d, rζ j ^ α j)
          (1 / ∏ j : Fin d, (ζ j - z j)) := by
      have := hpi.2.mul_left fac
      rw [hsum_eq] at this
      simpa [fac, rζ] using this
    have hBound : ∀ α : Fin d → ℕ,
        ‖fac * ∏ j : Fin d, rζ j ^ α j‖ ≤ invRprod * Q α := by
      intro α
      have hprod_le : ‖∏ j : Fin d, rζ j ^ α j‖ ≤ Q α := by
        dsimp [Q]
        rw [norm_prod]
        apply Finset.prod_le_prod
        · intro j _
          exact norm_nonneg _
        · intro j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hrζ_le j) (α j)
      calc
        ‖fac * ∏ j : Fin d, rζ j ^ α j‖
            = ‖fac‖ * ‖∏ j : Fin d, rζ j ^ α j‖ := norm_mul _ _
        _ = invRprod * ‖∏ j : Fin d, rζ j ^ α j‖ := by rw [hfac_norm]
        _ ≤ invRprod * Q α := mul_le_mul_of_nonneg_left hprod_le hinvR_nonneg
    constructor
    · simpa [fac, rζ] using hHas
    · intro α
      simpa [fac, rζ] using hBound α
  have cont_Fα : ∀ α : Fin d → ℕ,
      ContinuousOn (fun ζ : Fin d → ℂ =>
        G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1)) Tset := by
    intro α
    have hden_cont : Continuous (fun ζ : Fin d → ℂ =>
        ∏ j : Fin d, (ζ j - a j) ^ (α j + 1)) := by
      fun_prop
    have hden_ne : ∀ ζ ∈ Tset,
        (∏ j : Fin d, (ζ j - a j) ^ (α j + 1)) ≠ 0 := by
      intro ζ hζ
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      apply pow_ne_zero
      intro h0
      have hnorm := hζ j
      rw [h0, norm_zero] at hnorm
      exact (hRpos j).ne' hnorm.symm
    exact (hG.continuous.continuousOn).div hden_cont.continuousOn hden_ne
  have cont_F0 : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      ContinuousOn (fun ζ : Fin d → ℂ =>
        G ζ / ∏ j : Fin d, (ζ j - z j)) Tset := by
    intro z hz
    have hden_cont : Continuous (fun ζ : Fin d → ℂ =>
        ∏ j : Fin d, (ζ j - z j)) := by
      fun_prop
    have hden_ne : ∀ ζ ∈ Tset, (∏ j : Fin d, (ζ j - z j)) ≠ 0 := by
      intro ζ hζ
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      intro h0
      have hζz : ζ j = z j := sub_eq_zero.mp h0
      have hzeq : ‖z j - a j‖ = R j := by
        rw [← hζz]
        exact hζ j
      have hzle := hz j
      linarith [hρR j]
    exact (hG.continuous.continuousOn).div hden_cont.continuousOn hden_ne
  have H_eq_Gg : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      ∀ ζ : Fin d → ℂ, ζ ∈ Tset → ∀ α : Fin d → ℕ,
        (∏ j : Fin d, (z j - a j) ^ (α j)) *
          (G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1)) =
        G ζ * ((∏ j : Fin d, (ζ j - a j)⁻¹) *
          ∏ j : Fin d,
            ((z j - a j) / (ζ j - a j)) ^ (α j)) := by
    intro z hz ζ hζ α
    have hneA : ∀ j : Fin d, ζ j - a j ≠ 0 := by
      intro j h0
      have hRzero : R j = 0 := by
        have h0' := hζ j
        rw [h0, norm_zero] at h0'
        exact h0'.symm
      exact (hRpos j).ne' hRzero
    have hratio :
        (∏ j : Fin d, (z j - a j) ^ (α j)) /
          (∏ j : Fin d, (ζ j - a j) ^ (α j + 1)) =
        (∏ j : Fin d, (ζ j - a j)⁻¹) *
          ∏ j : Fin d,
            ((z j - a j) / (ζ j - a j)) ^ (α j) := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [pow_succ', div_pow]
      field_simp [hneA j, pow_ne_zero (α j) (hneA j)]
    calc
      (∏ j : Fin d, (z j - a j) ^ (α j)) *
          (G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1))
          = G ζ * ((∏ j : Fin d, (z j - a j) ^ (α j)) /
              (∏ j : Fin d, (ζ j - a j) ^ (α j + 1))) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
      _ = G ζ * ((∏ j : Fin d, (ζ j - a j)⁻¹) *
            ∏ j : Fin d,
              ((z j - a j) / (ζ j - a j)) ^ (α j)) := by
            rw [hratio]
  have hterm_bound : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      ∀ α : Fin d → ℕ, ‖term z α‖ ≤ M * Q α := by
    intro z hz α
    have hCnorm :
        ‖∏ j : Fin d, (z j - a j) ^ (α j)‖ ≤
          ∏ j : Fin d, (ρ j) ^ (α j) := by
      rw [norm_prod]
      apply Finset.prod_le_prod
      · intro j _
        exact norm_nonneg _
      · intro j _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz j) (α j)
    have hB_nonneg2 : 0 ≤ M * ∏ j : Fin d, (R j)⁻¹ ^ (α j) := by
      apply mul_nonneg hM0
      apply Finset.prod_nonneg
      intro j _
      exact pow_nonneg (inv_nonneg.mpr (le_of_lt (hRpos j))) _
    calc
      ‖term z α‖
          = ‖c α‖ * ‖∏ j : Fin d, (z j - a j) ^ (α j)‖ := by
            dsimp [term]
            rw [norm_mul]
      _ ≤ (M * ∏ j : Fin d, (R j)⁻¹ ^ (α j)) *
            (∏ j : Fin d, (ρ j) ^ (α j)) := by
            exact mul_le_mul (hcoeff_bound α) hCnorm
              (norm_nonneg _) hB_nonneg2
      _ = M * Q α := by
            dsimp [Q, q]
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            apply Finset.prod_congr rfl
            intro j _
            rw [← mul_pow, div_eq_mul_inv, mul_comm]
  have huniform : ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset (Fin d → ℕ),
        ∀ t : Finset (Fin d → ℕ), s ⊆ t →
          ∀ z : Fin d → ℂ, (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
            ‖(∑ α ∈ t, term z α) - G z‖ < ε := by
    intro ε hε
    let C0 : ℝ := M + 1
    have hC0pos : 0 < C0 := by dsimp [C0]; linarith
    let PR : ℝ := ∏ j : Fin d, R j
    have hPRpos : 0 < PR := by
      dsimp [PR]
      apply Finset.prod_pos
      intro j _
      exact hRpos j
    let η : ℝ := ε / (8 * C0 * (PR + 1))
    let δ : ℝ := ε / (8 * C0)
    have hηpos : 0 < η := by
      dsimp [η]
      exact div_pos hε (by positivity)
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact div_pos hε (by positivity)
    obtain ⟨s, hs⟩ := hQ_cauchy δ hδpos
    refine ⟨s, ?_⟩
    intro t hst z hz
    let Cα : (Fin d → ℕ) → ℂ :=
      fun α => ∏ j : Fin d, (z j - a j) ^ (α j)
    let Fα : (Fin d → ℕ) → (Fin d → ℂ) → ℂ :=
      fun α ζ => G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1)
    let Hsum : (Fin d → ℂ) → ℂ :=
      fun ζ => ∑ α ∈ t, Cα α * Fα α ζ
    have hHsum_cont : ContinuousOn Hsum Tset := by
      dsimp [Hsum]
      apply continuousOn_finset_sum
      intro α _
      exact continuousOn_const.mul (cont_Fα α)
    have hfold_sum := fold_sum (s := t)
      (Fam := fun α ζ => Cα α * Fα α ζ)
      (fun α _ => continuousOn_const.mul (cont_Fα α))
      (List.finRange d) (List.nodup_finRange d) a (by
        intro k hk
        exact absurd (List.mem_finRange k) hk)
    have hpartial :
        (∑ α ∈ t, term z α) =
          (P ^ d)⁻¹ * ((List.finRange d).foldl step Hsum) a := by
      calc
        (∑ α ∈ t, term z α)
            = ∑ α ∈ t, ((P ^ d)⁻¹ *
                (Cα α * (List.finRange d).foldl step (Fα α) a)) := by
              apply Finset.sum_congr rfl
              intro α _
              have hceq : c α =
                  (P ^ d)⁻¹ * ((List.finRange d).foldl step (Fα α)) a := by
                rfl
              dsimp [term]
              rw [hceq]
              ring
        _ = (P ^ d)⁻¹ *
              ∑ α ∈ t, (Cα α * (List.finRange d).foldl step (Fα α) a) := by
              rw [Finset.mul_sum]
        _ = (P ^ d)⁻¹ *
              ∑ α ∈ t,
                (List.finRange d).foldl step (fun ζ => Cα α * Fα α ζ) a := by
              congr 1
              apply Finset.sum_congr rfl
              intro α _
              rw [← fold_smul (Cα α) (Fα α) (List.finRange d) a]
        _ = (P ^ d)⁻¹ * ((List.finRange d).foldl step Hsum) a := by
              rw [← hfold_sum]
    let F0 : (Fin d → ℂ) → ℂ :=
      fun ζ => G ζ / ∏ j : Fin d, (ζ j - z j)
    have hcauchy :
        (P ^ d)⁻¹ * ((List.finRange d).foldl step F0) a = G z := by
      have hconst := fold_w_const F0 (List.finRange d) a z (by
        intro j hj
        exact absurd (List.mem_finRange j) hj)
      rw [hconst]
      simpa [P, F0, step, γ] using
        polydisc_cauchy_integral_formula_e91f8559 d hd G hG a R hRpos z
          (fun j => lt_of_le_of_lt (hz j) (hρR j))
    let E : (Fin d → ℂ) → ℂ := fun ζ => F0 ζ - Hsum ζ
    have hfold_E := fold_sub F0 Hsum (cont_F0 z hz) hHsum_cont
      (List.finRange d) (List.nodup_finRange d) a (by
        intro k hk
        exact absurd (List.mem_finRange k) hk)
    have hG_minus_partial :
        G z - (∑ α ∈ t, term z α) =
          (P ^ d)⁻¹ * ((List.finRange d).foldl step E) a := by
      calc
        G z - (∑ α ∈ t, term z α)
            = (P ^ d)⁻¹ * ((List.finRange d).foldl step F0) a -
                (P ^ d)⁻¹ * ((List.finRange d).foldl step Hsum) a := by
              rw [hcauchy, hpartial]
        _ = (P ^ d)⁻¹ *
              (((List.finRange d).foldl step F0) a -
                ((List.finRange d).foldl step Hsum) a) := by
              rw [mul_sub]
        _ = (P ^ d)⁻¹ * ((List.finRange d).foldl step E) a := by
              rw [← hfold_E]
    have hEbound : ∀ ζ : Fin d → ℂ, ζ ∈ Tset →
        ‖E ζ‖ ≤ M * (η + invRprod * δ) := by
      intro ζ hζT
      let g : (Fin d → ℕ) → ℂ := fun α =>
        (∏ j : Fin d, (ζ j - a j)⁻¹) *
          ∏ j : Fin d,
            ((z j - a j) / (ζ j - a j)) ^ (α j)
      have hgz := geom_zeta z hz ζ hζT
      have hHas_g : HasSum g (1 / ∏ j : Fin d, (ζ j - z j)) := by
        simpa [g] using hgz.1
      have hBound_g : ∀ α : Fin d → ℕ, ‖g α‖ ≤ invRprod * Q α := by
        intro α
        simpa [g] using hgz.2 α
      obtain ⟨v, hv⟩ := hasSum_eventually hHas_g η hηpos
      let u : Finset (Fin d → ℕ) := t ∪ v
      have htu : t ⊆ u := Finset.subset_union_left
      have hvu : v ⊆ u := Finset.subset_union_right
      have hu_close :
          ‖(∑ α ∈ u, g α) - (1 / ∏ j : Fin d, (ζ j - z j))‖ < η :=
        hv u hvu
      let r : Finset (Fin d → ℕ) := u \ t
      have hdisj : Disjoint r s := by
        rw [Finset.disjoint_left]
        intro α hαr hαs
        have hαnot : α ∉ t := (Finset.mem_sdiff.mp hαr).2
        exact hαnot (hst hαs)
      have hQtail : ∑ α ∈ r, Q α < δ := hs r hdisj
      have hsum_norm_r : ‖∑ α ∈ r, g α‖ ≤ invRprod * ∑ α ∈ r, Q α := by
        calc
          ‖∑ α ∈ r, g α‖ ≤ ∑ α ∈ r, ‖g α‖ := norm_sum_le r g
          _ ≤ ∑ α ∈ r, invRprod * Q α :=
                Finset.sum_le_sum (fun α _ => hBound_g α)
          _ = invRprod * ∑ α ∈ r, Q α := by
                rw [Finset.mul_sum]
      have hdiff_sum :
          (∑ α ∈ u, g α) - (∑ α ∈ t, g α) = ∑ α ∈ r, g α := by
        have hsd := Finset.sum_sdiff (s₁ := t) (s₂ := u) (f := g) htu
        dsimp [r]
        rw [← hsd]
        ring
      have hclose_t :
          ‖(1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ t, g α)‖ <
            η + invRprod * δ := by
        have hsplit :
            (1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ t, g α) =
              ((1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ u, g α)) +
                ((∑ α ∈ u, g α) - (∑ α ∈ t, g α)) := by
          ring
        rw [hsplit]
        have h1 :
            ‖(1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ u, g α)‖ < η := by
          rw [norm_sub_rev]
          exact hu_close
        have h2 :
            ‖(∑ α ∈ u, g α) - (∑ α ∈ t, g α)‖ ≤ invRprod * δ := by
          rw [hdiff_sum]
          exact le_trans hsum_norm_r
            (mul_le_mul_of_nonneg_left (le_of_lt hQtail) hinvR_nonneg)
        calc
          ‖((1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ u, g α)) +
              ((∑ α ∈ u, g α) - (∑ α ∈ t, g α))‖
              ≤ ‖(1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ u, g α)‖ +
                  ‖(∑ α ∈ u, g α) - (∑ α ∈ t, g α)‖ := norm_add_le _ _
          _ < η + invRprod * δ := add_lt_add_of_lt_of_le h1 h2
      have hsum_rewrite :
          (∑ α ∈ t, Cα α * Fα α ζ) = G ζ * (∑ α ∈ t, g α) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro α _
        exact H_eq_Gg z hz ζ hζT α
      have hF0_eq : F0 ζ = G ζ * (1 / ∏ j : Fin d, (ζ j - z j)) := by
        dsimp [F0]
        rw [div_eq_mul_inv, one_div]
      have hEeq :
          E ζ = G ζ *
            ((1 / ∏ j : Fin d, (ζ j - z j)) - (∑ α ∈ t, g α)) := by
        dsimp [E, Hsum]
        rw [hsum_rewrite, hF0_eq, mul_sub]
      rw [hEeq, norm_mul]
      exact mul_le_mul (hMb ζ hζT) (le_of_lt hclose_t)
        (norm_nonneg _) hM0
    have hB_pos : 0 ≤ M * (η + invRprod * δ) := by
      apply mul_nonneg hM0
      exact add_nonneg (le_of_lt hηpos)
        (mul_nonneg hinvR_nonneg (le_of_lt hδpos))
    have hnorm_final := norm_fold_le E (M * (η + invRprod * δ)) hB_pos hEbound
    have hineq : M * (PR * η + δ) < ε := by
      have hPRnonneg : 0 ≤ PR := le_of_lt hPRpos
      have hfrac_le : PR / (PR + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hPRHη : PR * η ≤ ε / (8 * C0) := by
        dsimp [η]
        have hden : 0 < PR + 1 := by linarith
        have hC0 : 0 < 8 * C0 := by positivity
        calc
          PR * (ε / (8 * C0 * (PR + 1)))
              = (PR / (PR + 1)) * (ε / (8 * C0)) := by
                field_simp [hden.ne', hC0.ne']
          _ ≤ 1 * (ε / (8 * C0)) := by
                exact mul_le_mul_of_nonneg_right hfrac_le (by positivity)
          _ = ε / (8 * C0) := one_mul _
      have hsum_le : PR * η + δ ≤ ε / (4 * C0) := by
        dsimp [δ]
        have hε8 := hPRHη
        have hden : 0 < 8 * C0 := by positivity
        have hsum_eq : ε / (8 * C0) + ε / (8 * C0) = ε / (4 * C0) := by
          field_simp
          ring
        linarith
      have hMlt : M < 4 * C0 := by dsimp [C0]; linarith
      have hMε : M * (ε / (4 * C0)) < ε := by
        have hdenpos : 0 < 4 * C0 := by positivity
        have hmul := mul_lt_mul_of_pos_right hMlt hε
        have hdiv : M * (ε / (4 * C0)) = (M * ε) / (4 * C0) := by ring
        rw [hdiv, div_lt_iff₀ hdenpos]
        nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le hM0) hMε
    have hPR_eq : PR * (M * (η + invRprod * δ)) = M * (PR * η + δ) := by
      have hPRinv : PR * invRprod = 1 := hRprod_invR
      calc
        PR * (M * (η + invRprod * δ)) = M * (PR * η + (PR * invRprod) * δ) := by
          ring
        _ = M * (PR * η + δ) := by
          rw [hPRinv]
          ring
    have hboundE : ‖(P ^ d)⁻¹ * ((List.finRange d).foldl step E) a‖ < ε := by
      calc
        ‖(P ^ d)⁻¹ * ((List.finRange d).foldl step E) a‖
            ≤ PR * (M * (η + invRprod * δ)) := hnorm_final
        _ = M * (PR * η + δ) := hPR_eq
        _ < ε := hineq
    rw [norm_sub_rev, hG_minus_partial]
    exact hboundE
  have habs_summable : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      Summable (fun α : Fin d → ℕ => ‖term z α‖) := by
    intro z hz
    have hMQ : Summable (fun α : Fin d → ℕ => M * Q α) := hQsum.mul_left M
    exact Summable.of_nonneg_of_le (fun α => norm_nonneg _)
      (fun α => hterm_bound z hz α) hMQ
  have hHasSum_term : ∀ (z : Fin d → ℂ),
      (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
      HasSum (fun α : Fin d → ℕ => term z α) (G z) := by
    intro z hz
    have ht : Tendsto (fun t : Finset (Fin d → ℕ) => ∑ α ∈ t, term z α)
        atTop (nhds (G z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨s, hs⟩ := huniform ε hε
      rw [Filter.eventually_atTop]
      refine ⟨s, fun t hst => ?_⟩
      have h := hs t hst z hz
      simpa [dist_eq_norm] using h
    exact ht
  have htail : ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset (Fin d → ℕ),
        ∀ t : Finset (Fin d → ℕ), Disjoint t s →
          ∀ z : Fin d → ℂ, (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
            (∑ α ∈ t, ‖term z α‖) < ε := by
    intro ε hε
    let δ3 : ℝ := ε / (M + 1)
    have hδ3pos : 0 < δ3 := by
      dsimp [δ3]
      exact div_pos hε (by linarith)
    obtain ⟨s, hs⟩ := hQ_cauchy δ3 hδ3pos
    refine ⟨s, ?_⟩
    intro t hts z hz
    have hsum_le : ∑ α ∈ t, ‖term z α‖ ≤ M * ∑ α ∈ t, Q α := by
      calc
        ∑ α ∈ t, ‖term z α‖ ≤ ∑ α ∈ t, M * Q α :=
          Finset.sum_le_sum (fun α _ => hterm_bound z hz α)
        _ = M * ∑ α ∈ t, Q α := by
          rw [Finset.mul_sum]
    have htQ := hs t hts
    have hmul_lt : M * (∑ α ∈ t, Q α) < ε := by
      have hle : ∑ α ∈ t, Q α ≤ δ3 := le_of_lt htQ
      calc
        M * (∑ α ∈ t, Q α) ≤ M * δ3 :=
          mul_le_mul_of_nonneg_left hle hM0
        _ = (M * ε) / (M + 1) := by
          dsimp [δ3]
          ring
        _ < ε := by
          have hden : 0 < M + 1 := by linarith
          rw [div_lt_iff₀ hden]
          nlinarith [hε]
    exact lt_of_le_of_lt hsum_le hmul_lt
  refine ⟨?_, huniform, htail⟩
  intro z hz
  exact ⟨habs_summable z hz, hHasSum_term z hz⟩
  /- @proof-region region.target-node.session.f99b387dd9843da2 end -/

end Statlib.Imported

