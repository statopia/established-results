import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem bernstein_head_uniform_c1_approx_12e87fc1 : ∀ (n : ℕ) (G : DataSpace (n + 1) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (ε : ℝ) (hε : 0 < ε),
    ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
          ∀ v : DataSpace n, (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |G (Fin.cons t v) -
              (∑ j : Fin (N + 1),
                ((Nat.choose N (j : ℕ) : ℝ) * t ^ (j : ℕ) *
                    (1 - t) ^ (N - (j : ℕ))) *
                  G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v))| ≤ ε ∧
            |deriv (fun y : ℝ => G (Fin.cons y v)) t -
              deriv (fun y : ℝ =>
                ∑ j : Fin (N + 1),
                  ((Nat.choose N (j : ℕ) : ℝ) * y ^ (j : ℕ) *
                      (1 - y) ^ (N - (j : ℕ))) *
                    G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v)) t| ≤ ε := by
  /- @proof-region region.target-node.session.6e07bdfc658023f9 begin -/
  classical
  intro n G hG ε hε
  let K := Fin n → unitInterval
  let cube : K → DataSpace n := fun w i => (w i : ℝ)
  let e1 : DataSpace (n + 1) := Pi.single 0 1
  have hcube : Continuous cube := by
    refine continuous_pi ?_
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have hcons : Continuous fun p : unitInterval × K =>
      Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (p.1 : ℝ) (cube p.2) := by
    refine continuous_pi ?_
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using (continuous_subtype_val.comp continuous_fst)
    · intro j
      simpa using continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
  let gF : C(unitInterval × K, ℝ) :=
    ⟨fun p => G (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (p.1 : ℝ) (cube p.2)),
      hG.continuous.comp hcons⟩
  let F : C(unitInterval, C(K, ℝ)) := gF.curry
  let gF' : C(unitInterval × K, ℝ) :=
    ⟨fun p => fderiv ℝ G
        (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (p.1 : ℝ) (cube p.2)) e1, by
      have hdir : Continuous fun p : unitInterval × K =>
          (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (p.1 : ℝ) (cube p.2), e1) :=
        hcons.prodMk (continuous_const : Continuous fun _ : unitInterval × K => e1)
      exact (hG.continuous_fderiv_apply (by simp)).comp hdir⟩
  let F' : C(unitInterval, C(K, ℝ)) := gF'.curry
  have hF_apply (t : unitInterval) (w : K) :
      F t w = G (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (t : ℝ) (cube w)) := by
    rfl
  have hF'_apply (t : unitInterval) (w : K) :
      F' t w = fderiv ℝ G
        (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (t : ℝ) (cube w)) e1 := by
    rfl
  have hz (m : ℕ) (j : Fin (m + 1)) :
      (bernstein.z (n := m) j : ℝ) = ((j : ℕ) : ℝ) / (m : ℝ) := by
    rfl
  have hline_hasDeriv (v : DataSpace n) (x : ℝ) :
      HasDerivAt (fun y : ℝ =>
        Fin.cons (α := fun _ : Fin (n + 1) => ℝ) y v) e1 x := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [e1] using hasDerivAt_id x
    · intro j
      simpa [e1, Pi.single] using hasDerivAt_const x (v j)
  have hline_deriv (v : DataSpace n) (x : ℝ) :
      HasDerivAt (fun y : ℝ => G (Fin.cons y v))
        (fderiv ℝ G (Fin.cons x v) e1) x := by
    have hGd : DifferentiableAt ℝ G (Fin.cons x v) :=
      hG.contDiffAt.differentiableAt (by simp)
    have hcomp := hGd.hasFDerivAt.comp_hasDerivAt x (hline_hasDeriv v x)
    simpa [Function.comp_def] using hcomp
  have hweight_sum (m : ℕ) (t : unitInterval) :
      (∑ j : Fin (m + 1), (bernstein m (j : ℕ)) t) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (bernstein m j) t)]
    simp only [bernstein_apply]
    calc
      (∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (t : ℝ) ^ j * (1 - (t : ℝ)) ^ (m - j))
          = ∑ j ∈ Finset.range (m + 1),
              (t : ℝ) ^ j * (1 - (t : ℝ)) ^ (m - j) * (m.choose j : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = ((t : ℝ) + (1 - (t : ℝ))) ^ m := by
            rw [Commute.add_pow (Commute.all (t : ℝ) (1 - (t : ℝ)))]
      _ = 1 := by ring
  have hbp_eval (m j : ℕ) (y : ℝ) :
      Polynomial.eval y (bernsteinPolynomial ℝ m j) =
        (Nat.choose m j : ℝ) * y ^ j * (1 - y) ^ (m - j) := by
    simp [bernsteinPolynomial]
  have hbern_deriv (N : ℕ) (hN : 0 < N) (c : ℕ → ℝ) (t : unitInterval) :
      deriv (fun y : ℝ => ∑ j : Fin (N + 1),
        ((Nat.choose N (j : ℕ) : ℝ) * y ^ (j : ℕ) *
          (1 - y) ^ (N - (j : ℕ))) * c (j : ℕ)) (t : ℝ)
      = (N : ℝ) * ∑ j : Fin N,
          (bernstein (N - 1) (j : ℕ)) t *
            (c ((j : ℕ) + 1) - c (j : ℕ)) := by
    let P : Polynomial ℝ :=
      ∑ j : Fin (N + 1),
        Polynomial.C (c (j : ℕ)) * bernsteinPolynomial ℝ N (j : ℕ)
    have hfun : (fun y : ℝ => ∑ j : Fin (N + 1),
        ((Nat.choose N (j : ℕ) : ℝ) * y ^ (j : ℕ) *
          (1 - y) ^ (N - (j : ℕ))) * c (j : ℕ)) =
        fun y : ℝ => Polynomial.eval y P := by
      funext y
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hbp_eval]
      ring
    rw [hfun, (Polynomial.hasDerivAt P (t : ℝ)).deriv]
    have hPderiv :
        Polynomial.eval (t : ℝ) (Polynomial.derivative P) =
          ∑ j : Fin (N + 1), c (j : ℕ) *
            Polynomial.eval (t : ℝ)
              (Polynomial.derivative (bernsteinPolynomial ℝ N (j : ℕ))) := by
      simp [P, Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    rw [hPderiv, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero]
    rw [bernsteinPolynomial.derivative_zero]
    simp_rw [bernsteinPolynomial.derivative_succ]
    have hbp_bern (m j : ℕ) :
        Polynomial.eval (t : ℝ) (bernsteinPolynomial ℝ m j) =
          (bernstein m j) t := by
      rw [hbp_eval, bernstein_apply]
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_natCast, hbp_bern]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      c (i + 1) * ((N : ℝ) *
        ((bernstein (N - 1) i) t - (bernstein (N - 1) (i + 1)) t)))]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (bernstein (N - 1) j) t * (c (j + 1) - c j))]
    let b : ℕ → ℝ := fun k => (bernstein (N - 1) k) t
    change c 0 * (-(N : ℝ) * b 0) +
      (∑ x ∈ Finset.range N, c (x + 1) * ((N : ℝ) * (b x - b (x + 1)))) =
      (N : ℝ) * ∑ x ∈ Finset.range N, b x * (c (x + 1) - c x)
    have hbN : b N = 0 := by
      simp only [b, bernstein_apply]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hshift :
        (∑ x ∈ Finset.range N, c (x + 1) * b (x + 1)) =
          (∑ x ∈ Finset.range N, c x * b x) - c 0 * b 0 := by
      have h1 := Finset.sum_range_succ' (fun x => c x * b x) N
      have h2 := Finset.sum_range_succ (fun x => c x * b x) N
      have h3 : c N * b N = 0 := by rw [hbN, mul_zero]
      linarith
    have hsumL :
        (∑ x ∈ Finset.range N,
            c (x + 1) * ((N : ℝ) * (b x - b (x + 1)))) =
          (N : ℝ) *
            ((∑ x ∈ Finset.range N, c (x + 1) * b x) -
              (∑ x ∈ Finset.range N, c (x + 1) * b (x + 1))) := by
      calc
        (∑ x ∈ Finset.range N,
            c (x + 1) * ((N : ℝ) * (b x - b (x + 1))))
            = ∑ x ∈ Finset.range N,
                (N : ℝ) * (c (x + 1) * b x - c (x + 1) * b (x + 1)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              ring
        _ = (N : ℝ) * ∑ x ∈ Finset.range N,
                (c (x + 1) * b x - c (x + 1) * b (x + 1)) := by
              rw [Finset.mul_sum]
        _ = (N : ℝ) *
              ((∑ x ∈ Finset.range N, c (x + 1) * b x) -
                (∑ x ∈ Finset.range N, c (x + 1) * b (x + 1))) := by
              rw [Finset.sum_sub_distrib]
    have hsumR :
        (∑ x ∈ Finset.range N, b x * (c (x + 1) - c x)) =
          (∑ x ∈ Finset.range N, c (x + 1) * b x) -
            (∑ x ∈ Finset.range N, c x * b x) := by
      calc
        (∑ x ∈ Finset.range N, b x * (c (x + 1) - c x))
            = ∑ x ∈ Finset.range N,
                (c (x + 1) * b x - c x * b x) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              ring
        _ = (∑ x ∈ Finset.range N, c (x + 1) * b x) -
              (∑ x ∈ Finset.range N, c x * b x) := by
              rw [Finset.sum_sub_distrib]
    rw [hsumL, hsumR, hshift]
    ring
  have hBern_F_eval (N : ℕ) (tI : unitInterval) (w : K) :
      (bernsteinApproximation N F) tI w =
        ∑ j : Fin (N + 1), (bernstein N (j : ℕ)) tI *
          G (Fin.cons (α := fun _ : Fin (n + 1) => ℝ)
            ((((j : ℕ) : ℝ) / (N : ℝ))) (cube w)) := by
    rw [bernsteinApproximation.apply]
    simp [F, gF, hF_apply, hz, mul_comm]
  have hBern_F'_eval (M : ℕ) (tI : unitInterval) (w : K) :
      (bernsteinApproximation M F') tI w =
        ∑ j : Fin (M + 1), (bernstein M (j : ℕ)) tI *
          fderiv ℝ G (Fin.cons (α := fun _ : Fin (n + 1) => ℝ)
            ((((j : ℕ) : ℝ) / (M : ℝ))) (cube w)) e1 := by
    rw [bernsteinApproximation.apply]
    simp [F', gF', hF'_apply, hz, mul_comm]
  have hline_cont (v : DataSpace n) :
      Continuous fun y : ℝ => G (Fin.cons y v) := by
    have hline : Continuous fun y : ℝ =>
        Fin.cons (α := fun _ : Fin (n + 1) => ℝ) y v := by
      refine continuous_pi ?_
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using continuous_id
      · intro j
        simpa using continuous_const
    exact hG.continuous.comp hline
  have hF_conv : Tendsto (fun N => bernsteinApproximation N F) atTop (nhds F) :=
    bernsteinApproximation_uniform F
  have hF'_conv : Tendsto (fun M => bernsteinApproximation M F') atTop (nhds F') :=
    bernsteinApproximation_uniform F'
  have hvalEv : ∀ᶠ N in atTop, ‖bernsteinApproximation N F - F‖ < ε / 2 :=
    hF_conv.eventually (eventually_norm_sub_lt F (by linarith))
  have hderEv : ∀ᶠ M in atTop, ‖bernsteinApproximation M F' - F'‖ < ε / 2 :=
    hF'_conv.eventually (eventually_norm_sub_lt F' (by linarith))
  obtain ⟨Nv, hNv⟩ := Filter.eventually_atTop.mp hvalEv
  obtain ⟨Nd0, hNd0⟩ := Filter.eventually_atTop.mp hderEv
  have hF'_uc : UniformContinuous F' :=
    CompactSpace.uniformContinuous_of_continuous F'.continuous
  obtain ⟨η, hηpos, hη⟩ :=
    (Metric.uniformContinuous_iff.mp hF'_uc) (ε / 2) (by linarith)
  obtain ⟨Nη, hNη⟩ := exists_nat_gt (1 / η)
  let N0 : ℕ := max (max (max 2 Nv) (Nd0 + 1)) Nη
  refine ⟨N0, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_left 2 Nv))
  intro N hNle t ht v hv
  have hbounds : ((2 ≤ N ∧ Nv ≤ N) ∧ Nd0 + 1 ≤ N) ∧ Nη ≤ N := by
    have h := hNle
    simp only [N0, max_le_iff] at h
    exact h
  have h2N : 2 ≤ N := hbounds.1.1.1
  have hNvN : Nv ≤ N := hbounds.1.1.2
  have hNdN : Nd0 + 1 ≤ N := hbounds.1.2
  have hNηN : Nη ≤ N := hbounds.2
  let tI : unitInterval := ⟨t, ht⟩
  let w : K := fun i => ⟨v i, hv i⟩
  have hcube_w : cube w = v := by
    funext i
    rfl
  have hpt_val :
      |(bernsteinApproximation N F) tI w - G (Fin.cons t v)| < ε / 2 := by
    have h1 := ContinuousMap.norm_coe_le_norm (bernsteinApproximation N F - F) tI
    have h2 := ContinuousMap.norm_coe_le_norm
      ((bernsteinApproximation N F - F) tI) w
    have h3 : ‖((bernsteinApproximation N F - F) tI) w‖ ≤
        ‖bernsteinApproximation N F - F‖ := le_trans h2 h1
    have h4 : ‖bernsteinApproximation N F - F‖ < ε / 2 := hNv N hNvN
    have h5 : ‖((bernsteinApproximation N F - F) tI) w‖ < ε / 2 :=
      lt_of_le_of_lt h3 h4
    have h5' : |(bernsteinApproximation N F) tI w - F tI w| < ε / 2 := by
      simpa [Real.norm_eq_abs] using h5
    simpa [hF_apply, hcube_w] using h5'
  have hval :
      |G (Fin.cons t v) -
        (∑ j : Fin (N + 1),
          ((Nat.choose N (j : ℕ) : ℝ) * t ^ (j : ℕ) *
              (1 - t) ^ (N - (j : ℕ))) *
            G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v))| ≤ ε := by
    have hEq : (bernsteinApproximation N F) tI w =
        ∑ j : Fin (N + 1),
          ((Nat.choose N (j : ℕ) : ℝ) * t ^ (j : ℕ) *
              (1 - t) ^ (N - (j : ℕ))) *
            G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v) := by
      rw [hBern_F_eval]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hcube_w, bernstein_apply]
    have hG : G (Fin.cons t v) = F tI w := by
      rw [hF_apply, hcube_w]
    rw [hG, ← hEq, abs_sub_comm]
    exact le_trans (le_of_lt hpt_val) (by linarith)
  refine ⟨hval, ?_⟩
  let c : ℕ → ℝ := fun k =>
    G (Fin.cons (((k : ℕ) : ℝ) / (N : ℝ)) v)
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hMpos : 0 < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - 1 by omega)
  have hMne : ((N - 1 : ℕ) : ℝ) ≠ 0 := hMpos.ne'
  have hN_eq_M : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N = N - 1 + 1 by omega)
  have hterm (j : Fin N) :
      |(N : ℝ) * (c ((j : ℕ) + 1) - c (j : ℕ)) -
        fderiv ℝ G (Fin.cons
          (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1| < ε / 2 := by
    let k : ℕ := (j : ℕ)
    let a : ℝ := ((k : ℕ) : ℝ) / (N : ℝ)
    let b : ℝ := (((k + 1 : ℕ)) : ℝ) / (N : ℝ)
    let cpoint : ℝ := ((k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
    have hklt : k < N := j.isLt
    have hab : a < b := by
      dsimp [a, b]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hNpos
    have hb_sub : b - a = 1 / (N : ℝ) := by
      dsimp [a, b]
      field_simp [hNne]
      norm_num
    obtain ⟨ξ, hξmem, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun y : ℝ => G (Fin.cons y v))
      (fun x : ℝ => fderiv ℝ G (Fin.cons x v) e1)
      hab (hline_cont v).continuousOn
      (by
        intro x hx
        exact hline_deriv v x)
    have hMVT : (N : ℝ) * (c ((k : ℕ) + 1) - c (k : ℕ)) =
        fderiv ℝ G (Fin.cons ξ v) e1 := by
      have hnum : c (k + 1) - c k =
          (fun y : ℝ => G (Fin.cons y v)) b -
            (fun y : ℝ => G (Fin.cons y v)) a := by
        dsimp [c, a, b]
      calc
        (N : ℝ) * (c (k + 1) - c k)
            = (N : ℝ) *
                ((fun y : ℝ => G (Fin.cons y v)) b -
                  (fun y : ℝ => G (Fin.cons y v)) a) := by rw [hnum]
        _ = ((fun y : ℝ => G (Fin.cons y v)) b -
                (fun y : ℝ => G (Fin.cons y v)) a) / (b - a) := by
              rw [hb_sub]
              field_simp [hNne]
        _ = fderiv ℝ G (Fin.cons ξ v) e1 := hξeq.symm
    have ha0 : 0 ≤ a := by
      dsimp [a]
      positivity
    have hb1 : b ≤ 1 := by
      dsimp [b]
      rw [div_le_iff₀ hNpos]
      norm_num
      exact_mod_cast (show k + 1 ≤ N by omega)
    have hξ01 : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha0 hξmem.1.le, le_trans hξmem.2.le hb1⟩
    have hc_a : a ≤ cpoint := by
      dsimp [a, cpoint]
      rw [div_le_div_iff₀ hNpos hMpos]
      have hMN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show N - 1 ≤ N by omega)
      exact mul_le_mul_of_nonneg_left hMN (by positivity)
    have hc_b : cpoint ≤ b := by
      dsimp [cpoint, b]
      rw [div_le_div_iff₀ hMpos hNpos]
      have hkM : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ N - 1 by omega)
      have hk1 : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by norm_num
      nlinarith
    have hc01 : cpoint ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha0 hc_a, le_trans hc_b hb1⟩
    have hbounded : |ξ - cpoint| < b - a := by
      rw [abs_lt]
      constructor <;> linarith [hξmem.1, hξmem.2, hc_a, hc_b]
    have h1N_lt : (1 : ℝ) / (N : ℝ) < η := by
      have hNgt : (1 : ℝ) / η < (N : ℝ) :=
        lt_of_lt_of_le hNη (by exact_mod_cast hNηN)
      field_simp [hηpos.ne', hNne] at hNgt ⊢
      nlinarith
    have hξη : |ξ - cpoint| < η := by
      linarith [hbounded, hb_sub, h1N_lt]
    let ξI : unitInterval := ⟨ξ, hξ01⟩
    let cI : unitInterval := ⟨cpoint, hc01⟩
    have hdist : dist ξI cI < η := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hξη
    have huc : ‖F' ξI - F' cI‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hη hdist
    have hnormw := ContinuousMap.norm_coe_le_norm (F' ξI - F' cI) w
    have hw_lt : ‖(F' ξI - F' cI) w‖ < ε / 2 :=
      lt_of_le_of_lt hnormw huc
    have hw_abs : |F' ξI w - F' cI w| < ε / 2 := by
      simpa [Real.norm_eq_abs] using hw_lt
    have hFxi : F' ξI w = fderiv ℝ G (Fin.cons ξ v) e1 := by
      rw [hF'_apply, hcube_w]
    have hFc : F' cI w = fderiv ℝ G (Fin.cons
        (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1 := by
      rw [hF'_apply, hcube_w]
    rw [hFxi, hFc, ← hMVT] at hw_abs
    simpa [c, k] using hw_abs
  have hweights :
      (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI) = 1 := by
    have h := hweight_sum (N - 1) tI
    rw [show N - 1 + 1 = N by omega] at h
    exact h
  have hBder_eval :
      (bernsteinApproximation (N - 1) F') tI w =
        ∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
          fderiv ℝ G (Fin.cons
            (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1 := by
    have h := hBern_F'_eval (N - 1) tI w
    rw [show N - 1 + 1 = N by omega] at h
    rw [hcube_w] at h
    exact h
  have hM_ge : Nd0 ≤ N - 1 := by omega
  have hpt_B :
      |(bernsteinApproximation (N - 1) F') tI w - F' tI w| < ε / 2 := by
    have h1 := ContinuousMap.norm_coe_le_norm
      (bernsteinApproximation (N - 1) F' - F') tI
    have h2 := ContinuousMap.norm_coe_le_norm
      ((bernsteinApproximation (N - 1) F' - F') tI) w
    have h3 : ‖((bernsteinApproximation (N - 1) F' - F') tI) w‖ ≤
        ‖bernsteinApproximation (N - 1) F' - F'‖ := le_trans h2 h1
    have h4 : ‖bernsteinApproximation (N - 1) F' - F'‖ < ε / 2 :=
      hNd0 (N - 1) hM_ge
    have h5 : ‖((bernsteinApproximation (N - 1) F' - F') tI) w‖ < ε / 2 :=
      lt_of_le_of_lt h3 h4
    simpa [Real.norm_eq_abs] using h5
  have hweighted :
      |(N : ℝ) *
          (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            (c ((j : ℕ) + 1) - c (j : ℕ))) -
        (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
          fderiv ℝ G (Fin.cons
            (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1)| ≤ ε / 2 := by
    have hdiff :
        (N : ℝ) *
            (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
              (c ((j : ℕ) + 1) - c (j : ℕ))) -
          (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            fderiv ℝ G (Fin.cons
              (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1) =
          ∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            ((N : ℝ) * (c ((j : ℕ) + 1) - c (j : ℕ)) -
              fderiv ℝ G (Fin.cons
                (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
    rw [hdiff]
    calc
      |∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
          ((N : ℝ) * (c ((j : ℕ) + 1) - c (j : ℕ)) -
            fderiv ℝ G (Fin.cons
              (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1)|
          ≤ ∑ j : Fin N,
              |(bernstein (N - 1) (j : ℕ)) tI *
                ((N : ℝ) * (c ((j : ℕ) + 1) - c (j : ℕ)) -
                  fderiv ℝ G (Fin.cons
                    (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            |(N : ℝ) * (c ((j : ℕ) + 1) - c (j : ℕ)) -
              fderiv ℝ G (Fin.cons
                (((j : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) v) e1| := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hw : 0 ≤ (bernstein (N - 1) (j : ℕ)) tI := bernstein_nonneg
            rw [abs_mul, abs_of_nonneg hw]
      _ ≤ ∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI * (ε / 2) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            exact mul_le_mul_of_nonneg_left (le_of_lt (hterm j)) bernstein_nonneg
      _ = (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI) * (ε / 2) := by
            rw [Finset.sum_mul]
      _ = ε / 2 := by
            rw [hweights]
            ring
  have hderiv_G :
      deriv (fun y : ℝ => G (Fin.cons y v)) t = F' tI w := by
    rw [(hline_deriv v t).deriv, hF'_apply, hcube_w]
  have hderiv_B :
      deriv (fun y : ℝ =>
        ∑ j : Fin (N + 1),
          ((Nat.choose N (j : ℕ) : ℝ) * y ^ (j : ℕ) *
              (1 - y) ^ (N - (j : ℕ))) *
            G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v)) t =
        (N : ℝ) * ∑ j : Fin N,
          (bernstein (N - 1) (j : ℕ)) tI *
            (c ((j : ℕ) + 1) - c (j : ℕ)) := by
    simpa [c, tI] using hbern_deriv N (by omega) c tI
  have hweighted' :
      |(N : ℝ) *
          (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            (c ((j : ℕ) + 1) - c (j : ℕ))) -
        (bernsteinApproximation (N - 1) F') tI w| ≤ ε / 2 := by
    rw [hBder_eval]
    exact hweighted
  rw [hderiv_G, hderiv_B]
  have hsplit :
      F' tI w -
          (N : ℝ) * (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            (c ((j : ℕ) + 1) - c (j : ℕ))) =
        (F' tI w - (bernsteinApproximation (N - 1) F') tI w) +
          ((bernsteinApproximation (N - 1) F') tI w -
            (N : ℝ) * (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
              (c ((j : ℕ) + 1) - c (j : ℕ)))) := by
    ring
  rw [hsplit]
  have h1 : |F' tI w - (bernsteinApproximation (N - 1) F') tI w| < ε / 2 := by
    rw [abs_sub_comm]
    exact hpt_B
  have h2 : |(bernsteinApproximation (N - 1) F') tI w -
      (N : ℝ) * (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
        (c ((j : ℕ) + 1) - c (j : ℕ)))| ≤ ε / 2 := by
    rw [abs_sub_comm]
    exact hweighted'
  calc
    |(F' tI w - (bernsteinApproximation (N - 1) F') tI w) +
        ((bernsteinApproximation (N - 1) F') tI w -
          (N : ℝ) * (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
            (c ((j : ℕ) + 1) - c (j : ℕ))))|
        ≤ |F' tI w - (bernsteinApproximation (N - 1) F') tI w| +
          |(bernsteinApproximation (N - 1) F') tI w -
            (N : ℝ) * (∑ j : Fin N, (bernstein (N - 1) (j : ℕ)) tI *
              (c ((j : ℕ) + 1) - c (j : ℕ)))| := abs_add_le _ _
    _ ≤ ε := by linarith
  /- @proof-region region.target-node.session.6e07bdfc658023f9 end -/

end Statlib.Imported

