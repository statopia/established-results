import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1998314059_d7131991_763afb6f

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
theorem c1_separated_polynomial_approx_cube_37edae20 : ∀ {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (hR : 0 ≤ R)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (δ : ℝ) (hδ : 0 < δ),
    ∃ m : ℕ, ∃ c : Fin m → ℝ,
      ∃ q : Fin m → Fin n → DataSpace d → ℝ,
        (∀ k : Fin m, ∀ i : Fin n,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q k i)) ∧
        let H : (Fin n → DataSpace d) → ℝ :=
          fun z => ∑ k : Fin m, c k * ∏ i : Fin n, q k i (z i)
        ∀ z : Fin n → DataSpace d,
          (∀ i : Fin n, ∀ a : Fin d, |z i a| ≤ R) →
            |F z - H z| ≤ δ ∧
            ∀ i : Fin n, ∀ a : Fin d,
              |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a -
               pderiv (fun y : DataSpace d => H (Function.update z i y)) (z i) a| ≤ δ := by
  /- @proof-region region.target-node.session.50adb8056a284aa7 begin -/
  classical
  intro d n hd hn R hR F hF δ hδ
  let R' : ℝ := R + 1
  have hR'pos : 0 < R' := by dsimp [R']; linarith
  have h2R'pos : 0 < 2 * R' := by positivity
  let S := Fin n × Fin d
  let zOf : (S → ℝ) → (Fin n → DataSpace d) :=
    fun u i a => -R' + (2 * R') * u (i, a)
  have hzOf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zOf := by
    dsimp [zOf]
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro a
    fun_prop
  let g : (S → ℝ) → ℝ := fun u => F (zOf u)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    simpa [g] using hF.comp hzOf
  let ε : ℝ := δ * min 1 (2 * R')
  have hε : 0 < ε := mul_pos hδ (lt_min zero_lt_one h2R'pos)
  obtain ⟨m, c, r, hr, happrox⟩ :=
    tensor_bernstein_c1_unit_cube_approx_d7131991 S g hg ε hε
  let q : Fin m → Fin n → DataSpace d → ℝ :=
    fun k i y => ∏ a : Fin d, r k (i, a) ((y a + R') / (2 * R'))
  have hq : ∀ k i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q k i) := by
    intro k i
    dsimp [q]
    apply contDiff_prod
    intro a ha
    have harg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : DataSpace d => (y a + R') / (2 * R')) := by
      fun_prop
    exact (hr k (i, a)).comp harg
  let H : (Fin n → DataSpace d) → ℝ :=
    fun z => ∑ k : Fin m, c k * ∏ i : Fin n, q k i (z i)
  have hH_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H := by
    dsimp [H]
    apply ContDiff.sum
    intro k hk
    apply ContDiff.mul
    · exact contDiff_const
    · apply contDiff_prod
      intro i hi
      exact (hq k i).comp (by fun_prop)
  have hHdiff : Differentiable ℝ H := hH_smooth.differentiable (by simp)
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hp_deriv : ∀ (Ψ : (Fin n → DataSpace d) → ℝ),
      Differentiable ℝ Ψ → ∀ (w : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => Ψ (Function.update w i y)) (w i) a =
        deriv (fun τ : ℝ => Ψ (Function.update w i (Function.update (w i) a τ))) (w i a) := by
    intro Ψ hΨ w i a
    have hUpd := hasFDerivAt_update (𝕜 := ℝ) (ι := Fin n)
      (E := fun _ : Fin n => DataSpace d) w (i := i) (y := w i)
    have hsecdiff : DifferentiableAt ℝ (fun y : DataSpace d => Ψ (Function.update w i y)) (w i) := by
      exact DifferentiableAt.comp (w i) (hΨ (Function.update w i (w i))) hUpd.differentiableAt
    have hsec_has := hsecdiff.hasFDerivAt
    have hsec_at : HasFDerivAt (fun y : DataSpace d => Ψ (Function.update w i y))
        (fderiv ℝ (fun y : DataSpace d => Ψ (Function.update w i y)) (w i))
        (Function.update (w i) a (w i a)) := by
      simpa using hsec_has
    have hinner := hasDerivAt_update (w i) a (w i a)
    have hcomp := hsec_at.comp_hasDerivAt (w i a) hinner
    simpa [pderiv] using hcomp.deriv.symm
  have hchain : ∀ (Ψ : (Fin n → DataSpace d) → ℝ),
      Differentiable ℝ Ψ → ∀ (u : S → ℝ) (i : Fin n) (a : Fin d),
      deriv (fun t : ℝ => Ψ (zOf (Function.update u (i, a) t))) (u (i, a)) =
        (2 * R') *
          deriv (fun τ : ℝ => Ψ (Function.update (zOf u) i
            (Function.update ((zOf u) i) a τ))) ((zOf u) i a) := by
    intro Ψ hΨ u i a
    let z := zOf u
    let φ : ℝ → ℝ := fun t => -R' + (2 * R') * t
    let T : ℝ → ℝ := fun τ =>
      Ψ (Function.update z i (Function.update (z i) a τ))
    have hUpd := hasFDerivAt_update (𝕜 := ℝ) (ι := Fin n)
      (E := fun _ : Fin n => DataSpace d) z (i := i) (y := z i)
    have hsecdiff : DifferentiableAt ℝ
        (fun y : DataSpace d => Ψ (Function.update z i y)) (z i) := by
      exact DifferentiableAt.comp (z i) (hΨ (Function.update z i (z i))) hUpd.differentiableAt
    have hsec_has := hsecdiff.hasFDerivAt
    have hsec_at : HasFDerivAt (fun y : DataSpace d => Ψ (Function.update z i y))
        (fderiv ℝ (fun y : DataSpace d => Ψ (Function.update z i y)) (z i))
        (Function.update (z i) a (z i a)) := by
      simpa using hsec_has
    have hinner := hasDerivAt_update (z i) a (z i a)
    have hT_has : HasDerivAt T
        ((fderiv ℝ (fun y : DataSpace d => Ψ (Function.update z i y)) (z i))
          (Pi.single a 1)) (z i a) := by
      simpa [T] using hsec_at.comp_hasDerivAt (z i a) hinner
    have hTdiff : DifferentiableAt ℝ T (z i a) := hT_has.differentiableAt
    have harg : ∀ t : ℝ, zOf (Function.update u (i, a) t) =
        Function.update z i (Function.update (z i) a (φ t)) := by
      intro t
      funext j b
      by_cases hj : j = i
      · subst j
        by_cases hb : b = a
        · subst b
          simp [z, zOf, φ, Function.update]
        · have hne : (i, b) ≠ (i, a) := by
            intro h
            exact hb (congrArg Prod.snd h)
          simp [z, zOf, Function.update, hne, hb]
      · have hne : (j, b) ≠ (i, a) := by
          intro h
          exact hj (congrArg Prod.fst h)
        simp [z, zOf, Function.update, hne, hj]
    have hfun : (fun t : ℝ => Ψ (zOf (Function.update u (i, a) t))) = T ∘ φ := by
      funext t
      simp only [Function.comp_apply, T]
      rw [harg t]
    have hφdiff : DifferentiableAt ℝ φ (u (i, a)) := by fun_prop
    have hφderiv : deriv φ (u (i, a)) = 2 * R' := by
      have hlin : HasDerivAt (fun t : ℝ => (2 * R') * t) (2 * R') (u (i, a)) := by
        simpa using (hasDerivAt_id (u (i, a))).const_mul (2 * R')
      have hc : HasDerivAt (fun _ : ℝ => -R') (0 : ℝ) (u (i, a)) :=
        hasDerivAt_const (u (i, a)) (-R')
      have hsum := hc.add hlin
      have hsum' := hsum.congr_deriv (by ring : (0 : ℝ) + (2 * R') = 2 * R')
      have hfunφ : ((fun _ : ℝ => -R') + fun t : ℝ => (2 * R') * t) = φ := by
        funext t
        dsimp [φ]
      have hφ0 : HasDerivAt φ (2 * R') (u (i, a)) := by
        rwa [hfunφ] at hsum'
      exact hφ0.deriv
    have hzφ : φ (u (i, a)) = z i a := rfl
    rw [hfun, deriv_comp (u (i, a)) hTdiff hφdiff, hφderiv, hzφ]
    ring
  have hB_eq : ∀ u : S → ℝ,
      (∑ k : Fin m, c k * ∏ s : S, r k s (u s)) = H (zOf u) := by
    intro u
    have hcoord : ∀ p : S,
        (-R' + (2 * R') * u p + R') / (2 * R') = u p := by
      intro p
      have hden : 2 * R' ≠ 0 := ne_of_gt h2R'pos
      field_simp [hden]
      ring
    dsimp [H, q, zOf]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro a ha
    rw [hcoord (i, a)]
  refine ⟨m, c, q, hq, ?_⟩
  dsimp only
  intro z hz
  change |F z - H z| ≤ δ ∧
    ∀ i : Fin n, ∀ a : Fin d,
      |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a -
       pderiv (fun y : DataSpace d => H (Function.update z i y)) (z i) a| ≤ δ
  let u : S → ℝ := fun p => (z p.1 p.2 + R') / (2 * R')
  have hu : ∀ p : S, u p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hzp : |z p.1 p.2| ≤ R := hz p.1 p.2
    have hbounds := abs_le.mp hzp
    constructor
    · dsimp [u]
      apply div_nonneg
      · dsimp [R']; linarith
      · exact le_of_lt h2R'pos
    · dsimp [u]
      rw [div_le_iff₀ h2R'pos]
      dsimp [R']; linarith
  have hzOf_u : zOf u = z := by
    funext i a
    dsimp [zOf, u]
    have hden : 2 * R' ≠ 0 := ne_of_gt h2R'pos
    field_simp [hden]
    ring
  have hg_u : g u = F z := by
    dsimp [g]
    rw [hzOf_u]
  have hB_u : (∑ k : Fin m, c k * ∏ s : S, r k s (u s)) = H z := by
    dsimp [H, q, u]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    rw [Fintype.prod_prod_type]
  have hval_child : |g u - (∑ k : Fin m, c k * ∏ s : S, r k s (u s))| ≤ ε :=
    (happrox u hu).1
  have hval : |F z - H z| ≤ δ := by
    rw [hg_u, hB_u] at hval_child
    exact le_trans hval_child (mul_le_of_le_one_right (le_of_lt hδ) (min_le_left _ _))
  refine ⟨hval, ?_⟩
  intro i a
  let PF : ℝ := pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a
  let PH : ℝ := pderiv (fun y : DataSpace d => H (Function.update z i y)) (z i) a
  change |PF - PH| ≤ δ
  let B : (S → ℝ) → ℝ := fun u => ∑ k : Fin m, c k * ∏ s : S, r k s (u s)
  have hderiv_child : |deriv (fun t : ℝ => g (Function.update u (i, a) t)) (u (i, a)) -
      deriv (fun t : ℝ => B (Function.update u (i, a) t)) (u (i, a))| ≤ ε := by
    simpa [B] using (happrox u hu).2 (i, a)
  have hBsec : (fun t : ℝ => B (Function.update u (i, a) t)) =
      (fun t : ℝ => H (zOf (Function.update u (i, a) t))) := by
    funext t
    exact hB_eq (Function.update u (i, a) t)
  have hF_chain : deriv (fun t : ℝ => g (Function.update u (i, a) t)) (u (i, a)) =
      (2 * R') * PF := by
    have h1 := hchain F hFdiff u i a
    have h2 := hp_deriv F hFdiff (zOf u) i a
    rw [hzOf_u] at h1 h2
    change deriv (fun t : ℝ => F (zOf (Function.update u (i, a) t))) (u (i, a)) = _
    rw [h1, ← h2]
  have hH_chain : deriv (fun t : ℝ => H (zOf (Function.update u (i, a) t))) (u (i, a)) =
      (2 * R') * PH := by
    have h1 := hchain H hHdiff u i a
    have h2 := hp_deriv H hHdiff (zOf u) i a
    rw [hzOf_u] at h1 h2
    rw [h1, ← h2]
  rw [hBsec, hF_chain, hH_chain] at hderiv_child
  have hfac : (2 * R') * |PF - PH| ≤ ε := by
    have htmp := hderiv_child
    rw [← mul_sub, abs_mul, abs_of_pos h2R'pos] at htmp
    exact htmp
  have hε2 : ε ≤ (2 * R') * δ := by
    dsimp [ε]
    calc
      δ * min 1 (2 * R') ≤ δ * (2 * R') :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hδ)
      _ = (2 * R') * δ := mul_comm _ _
  exact (mul_le_mul_iff_right₀ h2R'pos).mp (le_trans hfac hε2)
  /- @proof-region region.target-node.session.50adb8056a284aa7 end -/

end Statlib.Imported

