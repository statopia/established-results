import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1041456771_12e87fc1_f420509b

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
theorem tensor_bernstein_c1_unit_cube_approx_d7131991 : ∀ (S : Type) [Fintype S] [DecidableEq S]
    (g : (S → ℝ) → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (ε : ℝ) (hε : 0 < ε),
    ∃ (m : ℕ) (c : Fin m → ℝ) (r : Fin m → S → ℝ → ℝ),
      (∀ (k : Fin m) (s : S),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (r k s)) ∧
      ∀ u : S → ℝ, (∀ s : S, u s ∈ Set.Icc (0 : ℝ) 1) →
        |g u - (∑ k : Fin m, c k * ∏ s : S, r k s (u s))| ≤ ε ∧
        ∀ s : S,
          |deriv (fun t : ℝ => g (Function.update u s t)) (u s) -
            deriv (fun t : ℝ =>
              ∑ k : Fin m, c k *
                ∏ s' : S, r k s' (Function.update u s t s')) (u s)| ≤ ε := by
  /- @proof-region region.target-node.session.1de0a5759eee4a15 begin -/
  intro S hFin hDec g hg ε hε
  classical
  have hεpos : 0 < ε := hε
  have aux : ∀ (n : ℕ) (G : DataSpace n → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ∀ (δ : ℝ), 0 < δ →
      ∃ (m : ℕ) (c : Fin m → ℝ) (r : Fin m → Fin n → ℝ → ℝ),
        (∀ (k : Fin m) (s : Fin n),
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (r k s)) ∧
        ∀ u : DataSpace n, (∀ s : Fin n, u s ∈ Set.Icc (0 : ℝ) 1) →
          |G u - (∑ k : Fin m, c k * ∏ s : Fin n, r k s (u s))| ≤ δ ∧
          ∀ s : Fin n,
            |deriv (fun t : ℝ => G (Function.update u s t)) (u s) -
              deriv (fun t : ℝ =>
                ∑ k : Fin m, c k *
                  ∏ s' : Fin n, r k s' (Function.update u s t s')) (u s)| ≤ δ := by
    intro n
    induction n with
    | zero =>
        intro G hG δ hδ
        refine ⟨1, fun _ => G (fun i => Fin.elim0 i),
          fun _ s => Fin.elim0 s, ?_, ?_⟩
        · intro k s
          exact Fin.elim0 s
        · intro u hu
          have hu0 : u = (fun i : Fin 0 => Fin.elim0 i) := by
            funext i
            exact Fin.elim0 i
          constructor
          · simp [hu0]
            exact le_of_lt hδ
          · intro s
            exact Fin.elim0 s
    | succ n ih =>
        intro G hG δ hδ
        let H : Fin n → DataSpace (n + 1) → ℝ := fun r w =>
          fderiv ℝ G w (Pi.single r.succ (1 : ℝ))
        have hHsmooth : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H r) := by
          intro r
          have hpair : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun p : DataSpace (n + 1) × DataSpace (n + 1) => fderiv ℝ G p.1 p.2) := by
            simpa using hG.contDiff_fderiv_apply
              (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
          have hvec : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun w : DataSpace (n + 1) =>
                (w, (Pi.single r.succ (1 : ℝ) : DataSpace (n + 1)))) := by
            fun_prop
          simpa [H] using hpair.comp hvec
        have hpath : ∀ (r : Fin n) (w : DataSpace (n + 1)) (y : ℝ),
            HasDerivAt (fun z : ℝ => Function.update w r.succ z)
              (Pi.single r.succ (1 : ℝ)) y := by
          intro r w y
          have hEq : (fun z : ℝ => Function.update w r.succ z) =
              (fun z : ℝ => w +
                (z - w r.succ) • (Pi.single r.succ (1 : ℝ) : DataSpace (n + 1))) := by
            funext z
            ext j
            by_cases hj : j = r.succ
            · subst hj
              simp
            · simp [Function.update, hj]
          rw [hEq]
          have h1 : HasDerivAt (fun z : ℝ => z - w r.succ) (1 : ℝ) y := by
            simpa using (hasDerivAt_id y).sub_const (w r.succ)
          have h2 : HasDerivAt
              (fun z : ℝ => (z - w r.succ) •
                (Pi.single r.succ (1 : ℝ) : DataSpace (n + 1)))
              ((1 : ℝ) • (Pi.single r.succ (1 : ℝ) : DataSpace (n + 1))) y :=
            h1.smul_const _
          simpa using h2.const_add w
        have hHderiv : ∀ (r : Fin n) (w : DataSpace (n + 1)),
            deriv (fun y : ℝ => G (Function.update w r.succ y)) (w r.succ) = H r w := by
          intro r w
          have hFG0 : HasFDerivAt G (fderiv ℝ G w) w :=
            ((hG.contDiffAt (x := w)).differentiableAt (by simp)).hasFDerivAt
          have hFG : HasFDerivAt G (fderiv ℝ G w)
              (Function.update w r.succ (w r.succ)) := by
            simpa using hFG0
          have hcomp := hFG.comp_hasDerivAt (w r.succ) (hpath r w (w r.succ))
          exact hcomp.deriv
        let τ : ℝ := δ / 3
        have hτ : 0 < τ := by positivity
        obtain ⟨N0, hN02, hGbound⟩ :=
          bernstein_head_uniform_c1_approx_12e87fc1 n G hG τ hτ
        have hHex : ∀ r : Fin n, ∃ N0r : ℕ, 2 ≤ N0r ∧
            ∀ N : ℕ, N0r ≤ N → ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
              ∀ v : DataSpace n, (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
                |(H r) (Fin.cons t v) -
                  (∑ j : Fin (N + 1),
                    ((Nat.choose N (j : ℕ) : ℝ) * t ^ (j : ℕ) *
                        (1 - t) ^ (N - (j : ℕ))) *
                      (H r) (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v))| ≤ τ := by
          intro r
          obtain ⟨N0r, hN0r2, hbound⟩ :=
            bernstein_head_uniform_c1_approx_12e87fc1 n (H r) (hHsmooth r) τ hτ
          exact ⟨N0r, hN0r2, fun N hN t ht v hv => (hbound N hN t ht v hv).1⟩
        choose N0r hN0r2 hHbound using hHex
        let N : ℕ := N0 + (∑ r : Fin n, N0r r) + 2
        have hNge0 : N0 ≤ N := by
          dsimp [N]
          omega
        have hNger : ∀ r : Fin n, N0r r ≤ N := by
          intro r
          have hle : N0r r ≤ ∑ i : Fin n, N0r i :=
            Finset.single_le_sum (f := N0r) (s := Finset.univ)
              (by intro i hi; exact Nat.zero_le _) (Finset.mem_univ r)
          dsimp [N]
          omega
        have hN2 : 2 ≤ N := le_trans hN02 hNge0
        let η : ℝ := min (δ / 3) (δ / (6 * ((N : ℝ) + 1)))
        have hη : 0 < η := by positivity
        let a : Fin (N + 1) → DataSpace n → ℝ := fun j v =>
          G (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v)
        have ha_smooth : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a j) := by
          intro j
          apply hG.comp
          rw [contDiff_pi]
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa [a, Fin.cons_zero] using
              (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                fun _ : DataSpace n => (((j : ℕ) : ℝ) / (N : ℝ)))
          · intro i
            simpa [a, Fin.cons_succ] using
              (contDiff_apply ℝ ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (ι := Fin n) i)
        have hexA : ∀ j : Fin (N + 1),
            ∃ (mj : ℕ) (cj : Fin mj → ℝ) (rj : Fin mj → Fin n → ℝ → ℝ),
              (∀ (k : Fin mj) (s : Fin n),
                ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rj k s)) ∧
              ∀ v : DataSpace n, (∀ s : Fin n, v s ∈ Set.Icc (0 : ℝ) 1) →
                |a j v - (∑ k : Fin mj, cj k * ∏ s : Fin n, rj k s (v s))| ≤ η ∧
                ∀ s : Fin n,
                  |deriv (fun t : ℝ => a j (Function.update v s t)) (v s) -
                    deriv (fun t : ℝ =>
                      ∑ k : Fin mj, cj k *
                        ∏ s' : Fin n, rj k s' (Function.update v s t s')) (v s)| ≤ η := by
          intro j
          exact ih (a j) (ha_smooth j) η hη
        choose mj cj rj hAj_smooth hAj_bound using hexA
        let A : (j : Fin (N + 1)) → DataSpace n → ℝ := fun j v =>
          ∑ k : Fin (mj j), cj j k * ∏ i : Fin n, rj j k i (v i)
        let b : Fin (N + 1) → ℝ → ℝ := fun j t =>
          (Nat.choose N (j : ℕ) : ℝ) * t ^ (j : ℕ) * (1 - t) ^ (N - (j : ℕ))
        let P : DataSpace (n + 1) → ℝ := fun w =>
          ∑ j : Fin (N + 1), b j (w 0) * A j (Fin.tail w)
        let M : ℕ := Fintype.card (Sigma fun j : Fin (N + 1) => Fin (mj j))
        let e : Fin M ≃ (Sigma fun j : Fin (N + 1) => Fin (mj j)) :=
          (Fintype.equivFin (Sigma fun j : Fin (N + 1) => Fin (mj j))).symm
        let cF : Fin M → ℝ := fun q => cj (e q).1 (e q).2
        let rF : Fin M → Fin (n + 1) → ℝ → ℝ := fun q =>
          fun s => Fin.cases (fun t => b (e q).1 t)
            (fun i t => rj (e q).1 (e q).2 i t) s
        have hb_smooth : ∀ j : Fin (N + 1),
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b j) := by
          intro j
          dsimp [b]
          fun_prop
        have hrF_smooth : ∀ (q : Fin M) (s : Fin (n + 1)),
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rF q s) := by
          intro q s
          dsimp [rF]
          refine Fin.cases ?_ ?_ s
          · simpa using hb_smooth (e q).1
          · intro i
            simpa using hAj_smooth (e q).1 (e q).2 i
        have hP_repr : ∀ w : DataSpace (n + 1),
            P w = ∑ q : Fin M, cF q * ∏ s : Fin (n + 1), rF q s (w s) := by
          intro w
          let g : (Sigma fun j : Fin (N + 1) => Fin (mj j)) → ℝ := fun x =>
            cj x.1 x.2 * (b x.1 (w 0) * ∏ i : Fin n, rj x.1 x.2 i (Fin.tail w i))
          have h1 : P w =
              ∑ x : (Sigma fun j : Fin (N + 1) => Fin (mj j)), g x := by
            rw [Fintype.sum_sigma]
            dsimp [P, A, g]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
          rw [h1]
          rw [← Equiv.sum_comp e (fun x : (Sigma fun j : Fin (N + 1) => Fin (mj j)) => g x)]
          apply Finset.sum_congr rfl
          intro q hq
          dsimp [g, cF, rF]
          rw [Fin.prod_univ_succ]
          rfl
        have hb_sum_one : ∀ t : ℝ, (∑ j : Fin (N + 1), b j t) = 1 := by
          intro t
          dsimp [b]
          rw [Fin.sum_univ_eq_sum_range
            (fun m : ℕ => (Nat.choose N m : ℝ) * t ^ m * (1 - t) ^ (N - m)) (N + 1)]
          have h := add_pow t (1 - t) N
          calc
            (∑ m ∈ Finset.range (N + 1),
                (Nat.choose N m : ℝ) * t ^ m * (1 - t) ^ (N - m))
                = ∑ m ∈ Finset.range (N + 1),
                    t ^ m * (1 - t) ^ (N - m) * (Nat.choose N m : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro m hm
                  ring
            _ = (t + (1 - t)) ^ N := h.symm
            _ = 1 := by ring
        have hb_nonneg : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
            ∀ j : Fin (N + 1), 0 ≤ b j t := by
          intro t ht j
          dsimp [b]
          exact mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))
            (pow_nonneg (by linarith [ht.2]) _)
        have hbern_eval : ∀ (K q : ℕ) (t : ℝ), q ≤ K →
            Polynomial.eval t (bernsteinPolynomial ℝ K q) =
              (Nat.choose K q : ℝ) * t ^ q * (1 - t) ^ (K - q) := by
          intro K q t hq
          simp [bernsteinPolynomial]
        have hbern_nonneg : ∀ (K q : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
            0 ≤ Polynomial.eval t (bernsteinPolynomial ℝ K q) := by
          intro K q t ht
          by_cases hq : q ≤ K
          · rw [hbern_eval K q t hq]
            exact mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))
              (pow_nonneg (by linarith [ht.2]) _)
          · have hlt : K < q := Nat.lt_of_not_ge hq
            rw [bernsteinPolynomial.eq_zero_of_lt ℝ hlt]
            simp
        have hb_eq_poly : ∀ (j : Fin (N + 1)) (t : ℝ),
            b j t = Polynomial.eval t (bernsteinPolynomial ℝ N (j : ℕ)) := by
          intro j t
          dsimp [b]
          exact (hbern_eval N (j : ℕ) t (Nat.lt_succ_iff.mp j.isLt)).symm
        have hderiv_poly : ∀ (j : Fin (N + 1)) (t : ℝ),
            deriv (b j) t =
              Polynomial.eval t
                (Polynomial.derivative (bernsteinPolynomial ℝ N (j : ℕ))) := by
          intro j t
          rw [show b j = (fun y : ℝ => Polynomial.eval y
              (bernsteinPolynomial ℝ N (j : ℕ))) from funext (hb_eq_poly j)]
          exact Polynomial.deriv (bernsteinPolynomial ℝ N (j : ℕ))
        have hderiv_zero : ∀ t : ℝ,
            deriv (b 0) t =
              -(N : ℝ) * Polynomial.eval t (bernsteinPolynomial ℝ (N - 1) 0) := by
          intro t
          rw [hderiv_poly 0 t]
          simp [bernsteinPolynomial.derivative_zero]
        have hderiv_succ : ∀ (i : Fin N) (t : ℝ),
            deriv (b i.succ) t =
              (N : ℝ) *
                (Polynomial.eval t (bernsteinPolynomial ℝ (N - 1) (i : ℕ)) -
                  Polynomial.eval t
                    (bernsteinPolynomial ℝ (N - 1) ((i : ℕ) + 1))) := by
          intro i t
          rw [hderiv_poly i.succ t]
          have hi : ((i.succ : Fin (N + 1)) : ℕ) = (i : ℕ) + 1 := rfl
          rw [hi, bernsteinPolynomial.derivative_succ]
          simp
        have hb_deriv_sum : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
            (∑ j : Fin (N + 1), |deriv (b j) t|) ≤ 2 * (N : ℝ) := by
          intro t ht
          let A : ℕ → ℝ := fun q =>
            Polynomial.eval t (bernsteinPolynomial ℝ (N - 1) q)
          have hrangeN : (∑ q ∈ Finset.range N, A q) = 1 := by
            have hpoly := congrArg (fun p : Polynomial ℝ => Polynomial.eval t p)
              (bernsteinPolynomial.sum ℝ (N - 1))
            dsimp only at hpoly
            rw [Polynomial.eval_finset_sum] at hpoly
            simpa [A, Nat.sub_add_cancel (by omega : 1 ≤ N)] using hpoly
          have hsumA : (∑ i : Fin N, A (i : ℕ)) = 1 := by
            rw [Fin.sum_univ_eq_sum_range A N]
            exact hrangeN
          have hAN : A N = 0 := by
            dsimp [A]
            rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : N - 1 < N)]
            simp
          have hrangeAll : (∑ q ∈ Finset.range (N + 1), A q) = 1 := by
            rw [Finset.sum_range_succ]
            simp [hAN, hrangeN]
          have hsumAll : (∑ q : Fin (N + 1), A (q : ℕ)) = 1 := by
            rw [Fin.sum_univ_eq_sum_range A (N + 1)]
            exact hrangeAll
          have hsumNext : (∑ i : Fin N, A ((i : ℕ) + 1)) = 1 - A 0 := by
            have hsplit := Fin.sum_univ_succ
              (f := fun q : Fin (N + 1) => A (q : ℕ))
            rw [hsumAll] at hsplit
            have hsplit' : (1 : ℝ) = A 0 + ∑ i : Fin N, A ((i : ℕ) + 1) := by
              simpa using hsplit
            linarith
          rw [Fin.sum_univ_succ]
          have hb0 : |deriv (b 0) t| ≤ (N : ℝ) * A 0 := by
            rw [hderiv_zero t]
            have hA0 : 0 ≤ A 0 := hbern_nonneg (N - 1) 0 t ht
            rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg hA0]
          have hbsucc : ∀ i : Fin N,
              |deriv (b i.succ) t| ≤ (N : ℝ) * (A (i : ℕ) + A ((i : ℕ) + 1)) := by
            intro i
            rw [hderiv_succ i t]
            have hAi : 0 ≤ A (i : ℕ) := hbern_nonneg (N - 1) (i : ℕ) t ht
            have hAi1 : 0 ≤ A ((i : ℕ) + 1) :=
              hbern_nonneg (N - 1) ((i : ℕ) + 1) t ht
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
            calc
              |A (i : ℕ) - A ((i : ℕ) + 1)| ≤ |A (i : ℕ)| + |A ((i : ℕ) + 1)| :=
                abs_sub _ _
              _ = A (i : ℕ) + A ((i : ℕ) + 1) := by
                rw [abs_of_nonneg hAi, abs_of_nonneg hAi1]
          calc
            |deriv (b 0) t| + ∑ i : Fin N, |deriv (b i.succ) t|
                ≤ (N : ℝ) * A 0 +
                    ∑ i : Fin N, (N : ℝ) * (A (i : ℕ) + A ((i : ℕ) + 1)) := by
                  exact add_le_add hb0 (Finset.sum_le_sum (by
                    intro i hi
                    exact hbsucc i))
            _ = (N : ℝ) * (A 0 + (∑ i : Fin N, A (i : ℕ)) +
                    (∑ i : Fin N, A ((i : ℕ) + 1))) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← mul_add]
                  ring
            _ = 2 * (N : ℝ) := by
                  rw [hsumA, hsumNext]
                  ring
        have hdiff_b : ∀ (j : Fin (N + 1)) (y : ℝ),
            DifferentiableAt ℝ (b j) y := by
          intro j y
          exact (hb_smooth j).contDiffAt.differentiableAt (by simp)
        have hderiv_lin : ∀ (d : Fin (N + 1) → ℝ) (t : ℝ),
            deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * d j) t =
              ∑ j : Fin (N + 1), deriv (b j) t * d j := by
          intro d t
          have hfun_sum : (fun y : ℝ => ∑ j : Fin (N + 1), b j y * d j) =
              ∑ j : Fin (N + 1), (fun y : ℝ => b j y * d j) := by
            funext y
            simp [Finset.sum_apply]
          rw [hfun_sum, deriv_sum]
          · apply Finset.sum_congr rfl
            intro j hj
            have hfun : (fun y : ℝ => b j y * d j) =
                (fun y : ℝ => d j * b j y) := by
              funext y
              ring
            rw [hfun, deriv_const_mul (d j) (hdiff_b j t)]
            ring
          · intro j hj
            exact DifferentiableAt.mul (hdiff_b j t) (differentiableAt_const _)
        have hreplace : ∀ (t : ℝ) (v : DataSpace n), t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |(∑ j : Fin (N + 1), b j t * a j v) -
              (∑ j : Fin (N + 1), b j t * A j v)| ≤ η := by
          intro t v ht hv
          rw [← Finset.sum_sub_distrib]
          calc
            |∑ j : Fin (N + 1), (b j t * a j v - b j t * A j v)|
                ≤ ∑ j : Fin (N + 1), |b j t * a j v - b j t * A j v| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (N + 1), b j t * η := by
              apply Finset.sum_le_sum
              intro j hj
              rw [← mul_sub, abs_mul, abs_of_nonneg (hb_nonneg t ht j)]
              exact mul_le_mul_of_nonneg_left (hAj_bound j v hv).1 (hb_nonneg t ht j)
            _ = η := by
              rw [← Finset.sum_mul, hb_sum_one, one_mul]
        have hη_bound : η * (2 * (N : ℝ)) ≤ δ / 3 := by
          have hηle : η ≤ δ / (6 * ((N : ℝ) + 1)) := by
            dsimp [η]
            exact min_le_right _ _
          have hfrac : (2 * (N : ℝ)) / (6 * ((N : ℝ) + 1)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
          calc
            η * (2 * (N : ℝ)) ≤ (δ / (6 * ((N : ℝ) + 1))) * (2 * (N : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hηle (by positivity)
            _ = δ * ((2 * (N : ℝ)) / (6 * ((N : ℝ) + 1))) := by
              ring
            _ ≤ δ * (1 / 3) := by
              exact mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ)
            _ = δ / 3 := by ring
        have hhead_replace : ∀ (t : ℝ) (v : DataSpace n), t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t -
              deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) t| ≤ δ / 3 := by
          intro t v ht hv
          rw [hderiv_lin (fun j => a j v) t, hderiv_lin (fun j => A j v) t,
            ← Finset.sum_sub_distrib]
          calc
            |∑ j : Fin (N + 1),
                (deriv (b j) t * a j v - deriv (b j) t * A j v)|
                ≤ ∑ j : Fin (N + 1),
                    |deriv (b j) t * a j v - deriv (b j) t * A j v| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (N + 1), |deriv (b j) t| * η := by
              apply Finset.sum_le_sum
              intro j hj
              rw [← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (hAj_bound j v hv).1 (abs_nonneg _)
            _ = η * (∑ j : Fin (N + 1), |deriv (b j) t|) := by
              rw [← Finset.sum_mul]
              ring
            _ ≤ η * (2 * (N : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (hb_deriv_sum t ht) (le_of_lt hη)
            _ ≤ δ / 3 := hη_bound
        have hA_smooth : ∀ j : Fin (N + 1),
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (A j) := by
          intro j
          have hprod : ∀ k : Fin (mj j),
              ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                (fun v : DataSpace n => ∏ i : Fin n, rj j k i (v i)) := by
            intro k
            have hall : ∀ s : Finset (Fin n),
                ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                  (fun v : DataSpace n => ∏ i ∈ s, rj j k i (v i)) := by
              intro s
              induction s using Finset.induction_on with
              | empty =>
                  simpa using
                    (contDiff_const :
                      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                        (fun _ : DataSpace n => (1 : ℝ)))
              | insert a s ha ih =>
                  have ha_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
                      (fun v : DataSpace n => rj j k a (v a)) := by
                    exact (hAj_smooth j k a).comp
                      (contDiff_apply ℝ ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
                        (ι := Fin n) a)
                  simpa [Finset.prod_insert ha] using ha_s.mul ih
            simpa using hall Finset.univ
          dsimp [A]
          apply ContDiff.sum
          intro k hk
          simpa using
            (contDiff_const (c := cj j k)).mul (hprod k)
        have hpathv : ∀ (r : Fin n) (v : DataSpace n) (y : ℝ),
            HasDerivAt (fun z : ℝ => Function.update v r z)
              (Pi.single r (1 : ℝ)) y := by
          intro r v y
          have hEq : (fun z : ℝ => Function.update v r z) =
              (fun z : ℝ => v +
                (z - v r) • (Pi.single r (1 : ℝ) : DataSpace n)) := by
            funext z
            ext j
            by_cases hj : j = r
            · subst hj
              simp
            · simp [Function.update, hj]
          rw [hEq]
          have h1 : HasDerivAt (fun z : ℝ => z - v r) (1 : ℝ) y := by
            simpa using (hasDerivAt_id y).sub_const (v r)
          have h2 : HasDerivAt
              (fun z : ℝ => (z - v r) • (Pi.single r (1 : ℝ) : DataSpace n))
              ((1 : ℝ) • (Pi.single r (1 : ℝ) : DataSpace n)) y :=
            h1.smul_const _
          simpa using h2.const_add v
        have hcons_update : ∀ (t : ℝ) (v : DataSpace n) (r : Fin n) (y : ℝ),
            (Fin.cons t (Function.update v r y) : DataSpace (n + 1)) =
              Function.update (Fin.cons t v : DataSpace (n + 1)) r.succ y := by
          intro t v r y
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero, Function.update, (Fin.succ_ne_zero r).symm]
          · intro j
            by_cases hj : j = r
            · subst hj
              simp [Function.update, Fin.cons_succ]
            · simp [Function.update, Fin.cons_succ, hj]
        have hAdiff_path : ∀ (v : DataSpace n) (r : Fin n) (j : Fin (N + 1)) (y : ℝ),
            DifferentiableAt ℝ (fun z : ℝ => A j (Function.update v r z)) y := by
          intro v r j y
          have hout : DifferentiableAt ℝ (A j) (Function.update v r y) :=
            (hA_smooth j).contDiffAt.differentiableAt (by simp)
          exact hout.comp y (hpathv r v y).differentiableAt
        have hP_tail_deriv : ∀ (t : ℝ) (v : DataSpace n) (r : Fin n),
            deriv (fun y : ℝ => P (Function.update (Fin.cons t v : DataSpace (n + 1)) r.succ y)) (v r) =
              ∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => A j (Function.update v r y)) (v r) := by
          intro t v r
          have hfun : (fun y : ℝ => P (Function.update (Fin.cons t v : DataSpace (n + 1)) r.succ y)) =
              ∑ j : Fin (N + 1),
                (fun y : ℝ => b j t * A j (Function.update v r y)) := by
            funext y
            dsimp [P]
            have hw0 : Function.update (Fin.cons t v : DataSpace (n + 1)) r.succ y 0 = t := by
              simp [Function.update, (Fin.succ_ne_zero r).symm]
            have hwt : Fin.tail (Function.update (Fin.cons t v : DataSpace (n + 1)) r.succ y) =
                Function.update v r y := by
              rw [← hcons_update t v r y, Fin.tail_cons]
            simp [Finset.sum_apply, hw0, hwt]
          rw [hfun, deriv_sum]
          · apply Finset.sum_congr rfl
            intro j hj
            rw [deriv_const_mul (b j t) (hAdiff_path v r j (v r))]
          · intro j hj
            exact DifferentiableAt.mul (differentiableAt_const _)
              (hAdiff_path v r j (v r))
        have hsum_le_delta : τ + η ≤ δ := by
          have hηle : η ≤ δ / 3 := by
            dsimp [η]
            exact min_le_left _ _
          dsimp [τ]
          linarith
        have ha_tail_deriv : ∀ (j : Fin (N + 1)) (v : DataSpace n) (r : Fin n),
            deriv (fun y : ℝ => a j (Function.update v r y)) (v r) =
              H r (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v) := by
          intro j v r
          have hfun : (fun y : ℝ => a j (Function.update v r y)) =
              (fun y : ℝ => G (Function.update
                (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v : DataSpace (n + 1))
                r.succ y)) := by
            funext y
            dsimp [a]
            rw [hcons_update]
          rw [hfun]
          have hw := hHderiv r (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v)
          simpa using hw
        have htail_replace : ∀ (t : ℝ) (v : DataSpace n) (r : Fin n),
            t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |(∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => a j (Function.update v r y)) (v r)) -
              (∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => A j (Function.update v r y)) (v r))| ≤ η := by
          intro t v r ht hv
          rw [← Finset.sum_sub_distrib]
          calc
            |∑ j : Fin (N + 1),
                (b j t * deriv (fun y : ℝ => a j (Function.update v r y)) (v r) -
                  b j t * deriv (fun y : ℝ => A j (Function.update v r y)) (v r))|
                ≤ ∑ j : Fin (N + 1),
                    |b j t * deriv (fun y : ℝ => a j (Function.update v r y)) (v r) -
                      b j t * deriv (fun y : ℝ => A j (Function.update v r y)) (v r)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (N + 1), b j t * η := by
              apply Finset.sum_le_sum
              intro j hj
              rw [← mul_sub, abs_mul, abs_of_nonneg (hb_nonneg t ht j)]
              apply mul_le_mul_of_nonneg_left _ (hb_nonneg t ht j)
              simpa [A] using (hAj_bound j v hv).2 r
            _ = η := by
              rw [← Finset.sum_mul, hb_sum_one, one_mul]
        have htail_bound : ∀ (t : ℝ) (v : DataSpace n) (r : Fin n),
            t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |deriv (fun y : ℝ => G (Function.update
                (Fin.cons t v : DataSpace (n + 1)) r.succ y)) (v r) -
              deriv (fun y : ℝ => P (Function.update
                (Fin.cons t v : DataSpace (n + 1)) r.succ y)) (v r)| ≤ δ := by
          intro t v r ht hv
          have hHval := hHbound r N (hNger r) t ht v hv
          have hsumEq : (∑ j : Fin (N + 1), b j t *
                H r (Fin.cons (((j : ℕ) : ℝ) / (N : ℝ)) v)) =
              ∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => a j (Function.update v r y)) (v r) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [ha_tail_deriv j v r]
          have hHval' : |H r (Fin.cons t v) -
              (∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => a j (Function.update v r y)) (v r))| ≤ τ := by
            rw [← hsumEq]
            exact hHval
          have hcomb : |H r (Fin.cons t v) -
              (∑ j : Fin (N + 1), b j t *
                deriv (fun y : ℝ => A j (Function.update v r y)) (v r))| ≤ τ + η := by
            calc
              |H r (Fin.cons t v) -
                  (∑ j : Fin (N + 1), b j t *
                    deriv (fun y : ℝ => A j (Function.update v r y)) (v r))|
                  = |(H r (Fin.cons t v) -
                      (∑ j : Fin (N + 1), b j t *
                        deriv (fun y : ℝ => a j (Function.update v r y)) (v r))) +
                      ((∑ j : Fin (N + 1), b j t *
                        deriv (fun y : ℝ => a j (Function.update v r y)) (v r)) -
                      (∑ j : Fin (N + 1), b j t *
                        deriv (fun y : ℝ => A j (Function.update v r y)) (v r)))| := by
                    ring_nf
              _ ≤ |H r (Fin.cons t v) -
                    (∑ j : Fin (N + 1), b j t *
                      deriv (fun y : ℝ => a j (Function.update v r y)) (v r))| +
                  |(∑ j : Fin (N + 1), b j t *
                      deriv (fun y : ℝ => a j (Function.update v r y)) (v r)) -
                    (∑ j : Fin (N + 1), b j t *
                      deriv (fun y : ℝ => A j (Function.update v r y)) (v r))| :=
                abs_add_le _ _
              _ ≤ τ + η := add_le_add hHval' (htail_replace t v r ht hv)
          have hHrewrite : H r (Fin.cons t v) =
              deriv (fun y : ℝ => G (Function.update
                (Fin.cons t v : DataSpace (n + 1)) r.succ y)) (v r) := by
            have hw := hHderiv r (Fin.cons t v)
            simpa using hw.symm
          rw [← hHrewrite, hP_tail_deriv t v r]
          exact le_trans hcomb hsum_le_delta
        have hvalue_bound : ∀ (t : ℝ) (v : DataSpace n),
            t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |G (Fin.cons t v) - P (Fin.cons t v)| ≤ δ := by
          intro t v ht hv
          have hval := (hGbound N hNge0 t ht v hv).1
          have hval' : |G (Fin.cons t v) -
              (∑ j : Fin (N + 1), b j t * a j v)| ≤ τ := by
            simpa [b, a] using hval
          have hrep := hreplace t v ht hv
          have hP_eq : P (Fin.cons t v) =
              ∑ j : Fin (N + 1), b j t * A j v := by
            dsimp [P]
            simp [Fin.cons_zero, Fin.tail_cons]
          rw [hP_eq]
          have htri : |G (Fin.cons t v) -
                (∑ j : Fin (N + 1), b j t * A j v)|
              ≤ |G (Fin.cons t v) -
                  (∑ j : Fin (N + 1), b j t * a j v)| +
                |(∑ j : Fin (N + 1), b j t * a j v) -
                  (∑ j : Fin (N + 1), b j t * A j v)| := by
            have h := abs_add_le
              (G (Fin.cons t v) - (∑ j : Fin (N + 1), b j t * a j v))
              ((∑ j : Fin (N + 1), b j t * a j v) -
                (∑ j : Fin (N + 1), b j t * A j v))
            convert h using 1
            ring
          exact le_trans htri (le_trans (add_le_add hval' hrep) hsum_le_delta)
        have hcons_zero_update : ∀ (t y : ℝ) (v : DataSpace n),
            (Fin.cons y v : DataSpace (n + 1)) =
              Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y := by
          intro t y v
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero, Function.update]
          · intro j
            simp [Fin.cons_succ, Function.update]
        have hP_head_deriv : ∀ (t : ℝ) (v : DataSpace n),
            deriv (fun y : ℝ => P
              (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t =
              deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) t := by
          intro t v
          have hfun : (fun y : ℝ => P
                (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) =
              (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) := by
            funext y
            dsimp [P]
            have hw0 : Function.update
                (Fin.cons t v : DataSpace (n + 1)) 0 y 0 = y := by
              simp [Function.update]
            have hwt : Fin.tail (Function.update
                (Fin.cons t v : DataSpace (n + 1)) 0 y) = v := by
              rw [← hcons_zero_update t y v, Fin.tail_cons]
            simp [hw0, hwt]
          rw [hfun]
        have hhead_bound : ∀ (t : ℝ) (v : DataSpace n),
            t ∈ Set.Icc (0 : ℝ) 1 →
            (∀ i : Fin n, v i ∈ Set.Icc (0 : ℝ) 1) →
            |deriv (fun y : ℝ => G
                (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t -
              deriv (fun y : ℝ => P
                (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t| ≤ δ := by
          intro t v ht hv
          have hhead := (hGbound N hNge0 t ht v hv).2
          have hhead' : |deriv (fun y : ℝ => G (Fin.cons y v)) t -
              deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t| ≤ τ := by
            simpa [b, a] using hhead
          have hGhead_rewrite : deriv (fun y : ℝ => G (Fin.cons y v)) t =
              deriv (fun y : ℝ => G
                (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t := by
            have hfun : (fun y : ℝ => G (Fin.cons y v)) =
                (fun y : ℝ => G
                  (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) := by
              funext y
              rw [hcons_zero_update]
            rw [hfun]
          rw [hGhead_rewrite] at hhead'
          have hrep := hhead_replace t v ht hv
          rw [hP_head_deriv t v]
          have htri : |deriv (fun y : ℝ => G
                  (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t -
                deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) t|
              ≤ |deriv (fun y : ℝ => G
                    (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t -
                  deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t| +
                |deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t -
                  deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) t| := by
            have h := abs_add_le
              (deriv (fun y : ℝ => G
                  (Function.update (Fin.cons t v : DataSpace (n + 1)) 0 y)) t -
                deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t)
              (deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * a j v) t -
                deriv (fun y : ℝ => ∑ j : Fin (N + 1), b j y * A j v) t)
            convert h using 1
            ring
          have hsum23 : τ + δ / 3 ≤ δ := by
            dsimp [τ]
            linarith
          exact le_trans htri (le_trans (add_le_add hhead' hrep) hsum23)
        refine ⟨M, cF, rF, hrF_smooth, ?_⟩
        intro u hu
        have ht : u 0 ∈ Set.Icc (0 : ℝ) 1 := hu 0
        have hv : ∀ i : Fin n, Fin.tail u i ∈ Set.Icc (0 : ℝ) 1 := by
          intro i
          exact hu i.succ
        have hu_eq : u = Fin.cons (u 0) (Fin.tail u) :=
          (Fin.cons_self_tail u).symm
        have hfinal_deriv_P : ∀ (w : DataSpace (n + 1)) (s : Fin (n + 1)),
            deriv (fun y : ℝ =>
              ∑ q : Fin M, cF q *
                ∏ s' : Fin (n + 1), rF q s'
                  (Function.update w s y s')) (w s) =
            deriv (fun y : ℝ => P (Function.update w s y)) (w s) := by
          intro w s
          congr 1
          funext y
          exact (hP_repr (Function.update w s y)).symm
        constructor
        · rw [← hP_repr u]
          have h := hvalue_bound (u 0) (Fin.tail u) ht hv
          rw [hu_eq]
          exact h
        · intro s
          rw [hfinal_deriv_P u s]
          refine Fin.cases ?_ ?_ s
          · have h := hhead_bound (u 0) (Fin.tail u) ht hv
            have hGfun : (fun y : ℝ => G (Function.update u 0 y)) =
                (fun y : ℝ => G (Function.update
                  (Fin.cons (u 0) (Fin.tail u) : DataSpace (n + 1)) 0 y)) := by
              funext y
              exact congrArg (fun w : DataSpace (n + 1) =>
                G (Function.update w 0 y)) hu_eq
            have hPfun : (fun y : ℝ => P (Function.update u 0 y)) =
                (fun y : ℝ => P (Function.update
                  (Fin.cons (u 0) (Fin.tail u) : DataSpace (n + 1)) 0 y)) := by
              funext y
              exact congrArg (fun w : DataSpace (n + 1) =>
                P (Function.update w 0 y)) hu_eq
            rw [hGfun, hPfun]
            exact h
          · intro r
            have h := htail_bound (u 0) (Fin.tail u) r ht hv
            have hGfun : (fun y : ℝ => G (Function.update u r.succ y)) =
                (fun y : ℝ => G (Function.update
                  (Fin.cons (u 0) (Fin.tail u) : DataSpace (n + 1)) r.succ y)) := by
              funext y
              exact congrArg (fun w : DataSpace (n + 1) =>
                G (Function.update w r.succ y)) hu_eq
            have hPfun : (fun y : ℝ => P (Function.update u r.succ y)) =
                (fun y : ℝ => P (Function.update
                  (Fin.cons (u 0) (Fin.tail u) : DataSpace (n + 1)) r.succ y)) := by
              funext y
              exact congrArg (fun w : DataSpace (n + 1) =>
                P (Function.update w r.succ y)) hu_eq
            rw [hGfun, hPfun]
            exact h
  let n : ℕ := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let G : DataSpace n → ℝ := fun u => g (fun s : S => u (e.symm s))
  have hG_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    apply hg.comp
    rw [contDiff_pi]
    intro s
    exact contDiff_apply ℝ ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (ι := Fin n) (e.symm s)
  obtain ⟨m, c, r, hr, hbound⟩ := aux n G hG_smooth ε hε
  let rS : Fin m → S → ℝ → ℝ := fun k s => r k (e.symm s)
  refine ⟨m, c, rS, ?_, ?_⟩
  · intro k s
    exact hr k (e.symm s)
  · intro u hu
    let uFin : DataSpace n := fun i => u (e i)
    have huFin_cube : ∀ i : Fin n, uFin i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact hu (e i)
    have hG_value_of : ∀ v : S → ℝ,
        G (fun j : Fin n => v (e j)) = g v := by
      intro v
      dsimp [G]
      congr 1
      funext s
      simp [e]
    have hsum_map : ∀ v : S → ℝ,
        (∑ k : Fin m, c k * ∏ i : Fin n, r k i (v (e i))) =
          ∑ k : Fin m, c k * ∏ s : S, rS k s (v s) := by
      intro v
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      have hp := Equiv.prod_comp e (fun s : S => r k (e.symm s) (v s))
      simpa [rS] using hp
    have hb := hbound uFin huFin_cube
    constructor
    · have hGval : G uFin = g u := hG_value_of u
      have hb_val : |g u -
          (∑ k : Fin m, c k * ∏ i : Fin n, r k i (u (e i)))| ≤ ε := by
        simpa [hGval, uFin] using hb.1
      simpa [hsum_map u] using hb_val
    · intro s
      let i : Fin n := e.symm s
      have hui : uFin i = u s := by
        simp [uFin, i, e]
      have hupd : ∀ t : ℝ,
          (fun j : Fin n => Function.update u s t (e j)) =
            Function.update uFin i t := by
        intro t
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Function.update, uFin, i, e]
        · have hne : e j ≠ s := by
            intro hjeq
            apply hj
            apply e.injective
            calc
              e j = s := hjeq
              _ = e i := by simp [i]
          simp [Function.update, hj, hne, uFin]
      have hGsec : (fun t : ℝ => G (Function.update uFin i t)) =
          (fun t : ℝ => g (Function.update u s t)) := by
        funext t
        calc
          G (Function.update uFin i t)
              = G (fun j : Fin n => Function.update u s t (e j)) := by
                rw [← hupd t]
          _ = g (Function.update u s t) := hG_value_of (Function.update u s t)
      have hBsec : (fun t : ℝ =>
            ∑ k : Fin m, c k *
              ∏ s' : Fin n, r k s' (Function.update uFin i t s')) =
          (fun t : ℝ =>
            ∑ k : Fin m, c k *
              ∏ s' : S, rS k s' (Function.update u s t s')) := by
        funext t
        calc
          (∑ k : Fin m, c k *
                ∏ s' : Fin n, r k s' (Function.update uFin i t s'))
              = (∑ k : Fin m, c k *
                  ∏ s' : Fin n, r k s' (Function.update u s t (e s'))) := by
                apply Finset.sum_congr rfl
                intro k hk
                congr 1
                apply Finset.prod_congr rfl
                intro j hj
                exact congrArg (fun z => r k j z) (congrFun (hupd t) j).symm
          _ = (∑ k : Fin m, c k *
                ∏ s' : S, rS k s' (Function.update u s t s')) :=
                hsum_map (Function.update u s t)
      simpa [hGsec, hBsec, hui] using hb.2 i
  /- @proof-region region.target-node.session.1de0a5759eee4a15 end -/

end Statlib.Imported

