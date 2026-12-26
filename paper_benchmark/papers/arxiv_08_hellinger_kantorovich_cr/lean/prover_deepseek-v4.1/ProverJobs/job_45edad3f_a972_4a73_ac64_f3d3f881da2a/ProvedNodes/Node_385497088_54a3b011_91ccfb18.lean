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
theorem multivariate_bernstein_polynomial_representation_54a3b011 : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m) (g : DataSpace d → ℝ),
    let beta : ℕ → ℤ → ℝ → ℝ := fun r j u =>
      if 0 ≤ j ∧ j ≤ (r : ℤ) then
        (Nat.choose r j.toNat : ℝ) * u ^ j.toNat * (1 - u) ^ (r - j.toNat)
      else 0;
    ∃ P : MvPolynomial (Fin d) ℝ,
      (∀ t : DataSpace d,
        MvPolynomial.eval t P =
          ∑ k : Fin d → Fin (m + 1),
            g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
              (∏ i : Fin d, beta m ((k i).val : ℤ) (t i))) ∧
      (∀ (a : Fin d) (t : DataSpace d),
        pderiv (fun y : DataSpace d => MvPolynomial.eval y P) t a =
          (m : ℝ) * ∑ k : Fin d → Fin (m + 1),
            g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
              (∏ i ∈ Finset.univ.erase a, beta m ((k i).val : ℤ) (t i)) *
              (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a))) ∧
      (∀ (a : Fin d) (t : DataSpace d),
        pderiv (fun y : DataSpace d => MvPolynomial.eval y P) t a =
          (m : ℝ) * ∑ r : Fin d → Fin (m + 1),
            if (r a).val < m then
              (g (fun i => (((r i).val + (if i = a then (1 : ℕ) else 0)) : ℝ) / (m : ℝ)) -
                g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
              beta (m - 1) ((r a).val : ℤ) (t a) *
              (∏ i ∈ Finset.univ.erase a, beta m ((r i).val : ℤ) (t i))
            else 0) := by
  /- @proof-region region.target-node.session.d92dea6e79eca9a6 begin -/
  intro d m hd hm g
  dsimp only
  have hk : ∀ k : Fin (m + 1), (k.val : ℤ) ≤ (m : ℤ) := by
    intro k
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  let beta : ℕ → ℤ → ℝ → ℝ := fun r j u =>
    if 0 ≤ j ∧ j ≤ (r : ℤ) then
      (Nat.choose r j.toNat : ℝ) * u ^ j.toNat * (1 - u) ^ (r - j.toNat)
    else 0
  let betaPoly : ℕ → ℕ → ℝ → ℝ := fun r q u =>
    (Nat.choose r q : ℝ) * u ^ q * (1 - u) ^ (r - q)
  have beta_nat : ∀ (r j : ℕ) (u : ℝ), j ≤ r →
      beta r (j : ℤ) u = (Nat.choose r j : ℝ) * u ^ j * (1 - u) ^ (r - j) := by
    intro r j u hj
    have hjI : (j : ℤ) ≤ (r : ℤ) := by exact_mod_cast hj
    simp [beta, hjI]
  have beta_neg_one : ∀ (r : ℕ) (u : ℝ), beta r (-1) u = 0 := by
    intro r u
    simp [beta]
  have beta_out : ∀ (r j : ℕ) (u : ℝ), r < j → beta r (j : ℤ) u = 0 := by
    intro r j u hj
    have hjI : ¬ (j : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast Nat.not_le.mpr hj
    simp [beta, hjI]
  have hbeta_deriv : ∀ (q : Fin (m + 1)) (u : ℝ),
      HasDerivAt (fun x : ℝ => betaPoly m q.val x)
        ((m : ℝ) * (beta (m - 1) ((q.val : ℤ) - 1) u -
          beta (m - 1) (q.val : ℤ) u)) u := by
    intro q u
    have hbase : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    by_cases hq0 : q.val = 0
    · have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ m)
          ((m : ℝ) * (1 - u) ^ (m - 1) * (-1)) u := by
        simpa using hbase.pow m
      convert hpow using 1
      · ext x
        simp [betaPoly, hq0]
      · rw [hq0]
        change (m : ℝ) * (beta (m - 1) ((0 : ℤ) - 1) u -
          beta (m - 1) (0 : ℤ) u) = _
        norm_num
        have hb0 : beta (m - 1) (0 : ℤ) u = (1 - u) ^ (m - 1) := by
          simp [beta]
        rw [beta_neg_one, hb0]
        ring
    · by_cases hqm : q.val = m
      · have hpow : HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * u ^ (m - 1)) u := by
          simpa using (hasDerivAt_id (𝕜 := ℝ) u).pow m
        have hsubcast : (q.val : ℤ) - 1 = ((q.val - 1 : ℕ) : ℤ) := by omega
        convert hpow using 1
        · ext x
          simp [betaPoly, hqm]
        · rw [hsubcast, beta_nat (m - 1) (q.val - 1) u (by omega)]
          rw [beta_out (m - 1) q.val u (by omega)]
          rw [hqm]
          simp
      · have hq1 : 1 ≤ q.val := by omega
        have hqle : q.val ≤ m - 1 := by omega
        have hsubcast : (q.val : ℤ) - 1 = ((q.val - 1 : ℕ) : ℤ) := by omega
        have hx : HasDerivAt (fun x : ℝ => x ^ q.val)
            ((q.val : ℝ) * u ^ (q.val - 1)) u := by
          simpa using (hasDerivAt_id (𝕜 := ℝ) u).pow q.val
        have h1mx : HasDerivAt (fun x : ℝ => (1 - x) ^ (m - q.val))
            (((m - q.val : ℕ) : ℝ) * (1 - u) ^ (m - q.val - 1) * (-1)) u := by
          simpa using hbase.pow (m - q.val)
        have hmul := (hx.mul h1mx).const_mul (Nat.choose m q.val : ℝ)
        have hderiv : (Nat.choose m q.val : ℝ) *
              (((q.val : ℝ) * u ^ (q.val - 1)) * (1 - u) ^ (m - q.val) +
                u ^ q.val * ((((m - q.val : ℕ) : ℝ) * (1 - u) ^ (m - q.val - 1)) * (-1))) =
            (m : ℝ) * (beta (m - 1) ((q.val : ℤ) - 1) u -
              beta (m - 1) (q.val : ℤ) u) := by
          rw [hsubcast, beta_nat (m - 1) (q.val - 1) u (by omega)]
          rw [beta_nat (m - 1) q.val u hqle]
          rw [show m - 1 - (q.val - 1) = m - q.val by omega]
          rw [show m - 1 - q.val = m - q.val - 1 by omega]
          have hnat1 := Nat.choose_mul (n := m) (k := q.val) (s := 1) (by omega)
          have hC1 : (q.val : ℝ) * (Nat.choose m q.val : ℝ) =
              (m : ℝ) * (Nat.choose (m - 1) (q.val - 1) : ℝ) := by
            have hnat : q.val * Nat.choose m q.val =
                m * Nat.choose (m - 1) (q.val - 1) := by
              simpa [Nat.choose_one_right, mul_comm] using hnat1
            exact_mod_cast hnat
          have hnat2 := Nat.choose_mul_succ_eq (m - 1) q.val
          have hm1 : m - 1 + 1 = m := by omega
          have hm1q : m - 1 + 1 - q.val = m - q.val := by omega
          have hnat2' : Nat.choose (m - 1) q.val * m =
              Nat.choose m q.val * (m - q.val) := by
            simpa [hm1, hm1q] using hnat2
          have hR : (Nat.choose (m - 1) q.val : ℝ) * (m : ℝ) =
              (Nat.choose m q.val : ℝ) * ((m - q.val : ℕ) : ℝ) := by
            exact_mod_cast hnat2'
          have hC2 : ((m - q.val : ℕ) : ℝ) * (Nat.choose m q.val : ℝ) =
              (m : ℝ) * (Nat.choose (m - 1) q.val : ℝ) := by
            calc
              ((m - q.val : ℕ) : ℝ) * (Nat.choose m q.val : ℝ)
                  = (Nat.choose m q.val : ℝ) * ((m - q.val : ℕ) : ℝ) := by ring
              _ = (Nat.choose (m - 1) q.val : ℝ) * (m : ℝ) := hR.symm
              _ = (m : ℝ) * (Nat.choose (m - 1) q.val : ℝ) := by ring
          calc
            (Nat.choose m q.val : ℝ) *
                (((q.val : ℝ) * u ^ (q.val - 1)) * (1 - u) ^ (m - q.val) +
                  u ^ q.val * ((((m - q.val : ℕ) : ℝ) * (1 - u) ^ (m - q.val - 1)) * (-1)))
                = ((q.val : ℝ) * (Nat.choose m q.val : ℝ)) *
                    u ^ (q.val - 1) * (1 - u) ^ (m - q.val) -
                  (((m - q.val : ℕ) : ℝ) * (Nat.choose m q.val : ℝ)) *
                    u ^ q.val * (1 - u) ^ (m - q.val - 1) := by ring
            _ = ((m : ℝ) * (Nat.choose (m - 1) (q.val - 1) : ℝ)) *
                    u ^ (q.val - 1) * (1 - u) ^ (m - q.val) -
                  ((m : ℝ) * (Nat.choose (m - 1) q.val : ℝ)) *
                    u ^ q.val * (1 - u) ^ (m - q.val - 1) := by rw [hC1, hC2]
            _ = (m : ℝ) * ((Nat.choose (m - 1) (q.val - 1) : ℝ) *
                    u ^ (q.val - 1) * (1 - u) ^ (m - q.val) -
                  (Nat.choose (m - 1) q.val : ℝ) *
                    u ^ q.val * (1 - u) ^ (m - q.val - 1)) := by
                    ring
        convert hmul using 1
        · ext x
          simp [betaPoly, mul_assoc]
        · exact hderiv.symm
  let B : (Fin d → Fin (m + 1)) → MvPolynomial (Fin d) ℝ := fun k =>
    MvPolynomial.C (g (fun i => ((k i).val : ℝ) / (m : ℝ))) *
      ∏ i : Fin d,
        MvPolynomial.C (Nat.choose m (k i).val : ℝ) *
          (MvPolynomial.X i) ^ (k i).val *
          (1 - MvPolynomial.X i) ^ (m - (k i).val)
  let P : MvPolynomial (Fin d) ℝ := ∑ k, B k
  let F : DataSpace d → ℝ := fun y =>
    ∑ k : Fin d → Fin (m + 1),
      g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
        (∏ i : Fin d, betaPoly m (k i).val (y i))
  have hF_eval : ∀ y : DataSpace d, MvPolynomial.eval y P = F y := by
    intro y
    simp [P, B, F, betaPoly]
  have hderiv : ∀ (a : Fin d) (t : DataSpace d),
      pderiv (fun y : DataSpace d => MvPolynomial.eval y P) t a =
        (m : ℝ) * ∑ k : Fin d → Fin (m + 1),
          g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            (∏ i ∈ Finset.univ.erase a, beta m ((k i).val : ℤ) (t i)) *
            (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
              beta (m - 1) ((k a).val : ℤ) (t a)) := by
    intro a t
    dsimp only [pderiv]
    have hF_diff : DifferentiableAt ℝ F t := by
      dsimp only [F, betaPoly]
      fun_prop
    have hfun : (fun y : DataSpace d => MvPolynomial.eval y P) = F := funext hF_eval
    rw [hfun]
    let v : DataSpace d := Pi.single a (1 : ℝ)
    have hγ : HasDerivAt (fun s : ℝ => t + s • v) v 0 := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add t
    have hpd : fderiv ℝ F t v = deriv (fun s : ℝ => F (t + s • v)) 0 := by
      have hF_at : HasFDerivAt F (fderiv ℝ F t) (t + (0 : ℝ) • v) := by
        simpa using hF_diff.hasFDerivAt
      have hcomp := hF_at.comp_hasDerivAt 0 hγ
      rw [← hcomp.deriv]
      rfl
    have hterm : ∀ k : Fin d → Fin (m + 1),
        HasDerivAt (fun s : ℝ =>
          g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            (∏ i : Fin d, betaPoly m (k i).val ((t + s • v) i)))
          (g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            ((∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) *
              ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a))))) 0 := by
      intro k
      let A : Fin d → ℝ → ℝ := fun i s => betaPoly m (k i).val ((t + s • v) i)
      let A' : Fin d → ℝ := fun i =>
        if i = a then
          (m : ℝ) * (beta (m - 1) (((k i).val : ℤ) - 1) (t i) -
            beta (m - 1) ((k i).val : ℤ) (t i))
        else 0
      have hA : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasDerivAt (A i) (A' i) 0 := by
        intro i hi
        by_cases hia : i = a
        · subst i
          have hshift : HasDerivAt (fun s : ℝ => t a + s) 1 0 := by
            simpa using (hasDerivAt_id (𝕜 := ℝ) 0).const_add (t a)
          have hcomp := (hbeta_deriv (k a) (t a + 0)).comp 0 hshift
          simpa [A, A', v, Pi.single_apply] using hcomp
        · have hconst : HasDerivAt (fun s : ℝ => betaPoly m (k i).val (t i)) 0 0 :=
            hasDerivAt_const 0 _
          simpa [A, A', v, Pi.single_apply, hia] using hconst
      have hprod := HasDerivAt.finset_prod (u := (Finset.univ : Finset (Fin d)))
        (f := A) (f' := A') hA
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ≠ a →
          (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, A j 0) • A' i = 0 := by
        intro i hi hia
        simp [A', hia]
      have hsingle := Finset.sum_eq_single a (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, A j 0) • A' i)
        hzero (by intro ha; simp at ha)
      have hsum' : (∑ i ∈ (Finset.univ : Finset (Fin d)),
            (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, A j 0) • A' i) =
          (∏ i ∈ (Finset.univ : Finset (Fin d)).erase a, betaPoly m (k i).val (t i)) *
            ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
              beta (m - 1) ((k a).val : ℤ) (t a))) := by
        rw [hsingle]
        simp [A, A', v, smul_eq_mul]
      have hprod' : HasDerivAt
          (fun s : ℝ => ∏ i : Fin d, betaPoly m (k i).val ((t + s • v) i))
          ((∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) *
            ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
              beta (m - 1) ((k a).val : ℤ) (t a)))) 0 := by
        convert hprod using 1
        · ext s
          simp [A]
        · exact hsum'.symm
      have hfull := hprod'.const_mul (g (fun i => ((k i).val : ℝ) / (m : ℝ)))
      simpa [mul_assoc] using hfull
    have hline : HasDerivAt (fun s : ℝ => F (t + s • v))
        (∑ k : Fin d → Fin (m + 1),
          g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            ((∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) *
              ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a))))) 0 := by
      have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin d → Fin (m + 1))))
        (A := fun k s =>
          g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            (∏ i : Fin d, betaPoly m (k i).val ((t + s • v) i)))
        (A' := fun k =>
          g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
            ((∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) *
              ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a)))))
        (by intro k hk; exact hterm k)
      convert hsum using 1
      · ext s
        simp [F]
    calc
      fderiv ℝ F t v = deriv (fun s : ℝ => F (t + s • v)) 0 := hpd
      _ = (∑ k : Fin d → Fin (m + 1),
            g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
              ((∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) *
                ((m : ℝ) * (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                  beta (m - 1) ((k a).val : ℤ) (t a))))) := hline.deriv
      _ = (m : ℝ) * ∑ k : Fin d → Fin (m + 1),
            g (fun i => ((k i).val : ℝ) / (m : ℝ)) *
              (∏ i ∈ Finset.univ.erase a, beta m ((k i).val : ℤ) (t i)) *
              (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hkk
        have hprod_beta : (∏ i ∈ Finset.univ.erase a, betaPoly m (k i).val (t i)) =
            (∏ i ∈ Finset.univ.erase a, beta m ((k i).val : ℤ) (t i)) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [beta, betaPoly, hk (k i)]
        rw [hprod_beta]
        ring
  refine ⟨P, ?_, ?_, ?_⟩
  · intro t
    rw [hF_eval t]
    simp [F, betaPoly, hk]
  · intro a t
    exact hderiv a t
  · intro a t
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun j =>
        if h : j.val = m then 0 else ⟨j.val + 1, by have := j.isLt; omega⟩
      invFun := fun j =>
        if h : j.val = 0 then ⟨m, by omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩
      left_inv := by
        intro j
        ext
        dsimp
        by_cases h : j.val = m
        · simp [h] <;> omega
        · simp [h] <;> omega
      right_inv := by
        intro j
        ext
        dsimp
        by_cases h : j.val = 0
        · simp [h] <;> omega
        · have hne : j.val - 1 ≠ m := by have := j.isLt; omega
          simp [h, hne] <;> omega
    }
    let E : (Fin d → Fin (m + 1)) ≃ (Fin d → Fin (m + 1)) :=
    { toFun := fun k i => if i = a then e (k i) else k i
      invFun := fun k i => if i = a then e.symm (k i) else k i
      left_inv := by
        intro k
        funext i
        by_cases hi : i = a
        · subst i
          simp
        · simp [hi]
      right_inv := by
        intro k
        funext i
        by_cases hi : i = a
        · subst i
          simp
        · simp [hi]
    }
    let Pk : (Fin d → Fin (m + 1)) → ℝ := fun k =>
      ∏ i ∈ Finset.univ.erase a, beta m ((k i).val : ℤ) (t i)
    let Fp : (Fin d → Fin (m + 1)) → ℝ := fun k =>
      g (fun i => ((k i).val : ℝ) / (m : ℝ)) * Pk k *
        beta (m - 1) (((k a).val : ℤ) - 1) (t a)
    let Fm : (Fin d → Fin (m + 1)) → ℝ := fun k =>
      g (fun i => ((k i).val : ℝ) / (m : ℝ)) * Pk k *
        beta (m - 1) ((k a).val : ℤ) (t a)
    have hplus : (∑ k : Fin d → Fin (m + 1), Fp k) =
        ∑ r : Fin d → Fin (m + 1), Fp (E r) := by
      exact Fintype.sum_equiv E.symm Fp (fun r => Fp (E r)) (by intro k; simp)
    have hpoint : ∀ r : Fin d → Fin (m + 1),
        (if (r a).val < m then
          (g (fun i => (((r i).val + (if i = a then (1 : ℕ) else 0)) : ℝ) / (m : ℝ)) -
            g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
            beta (m - 1) ((r a).val : ℤ) (t a) *
            Pk r
          else 0) = Fp (E r) - Fm r := by
      intro r
      by_cases hr : (r a).val < m
      · rw [if_pos hr]
        have hne : (r a).val ≠ m := by omega
        have hvalE : ((E r) a).val = (r a).val + 1 := by
          simp [E, e, hne]
        have hintE : (((E r) a).val : ℤ) - 1 = ((r a).val : ℤ) := by
          rw [hvalE]
          push_cast
          ring
        have hPk : Pk (E r) = Pk r := by
          apply Finset.prod_congr rfl
          intro i hi
          have hia : i ≠ a := by
            have hmem := hi
            simp [Finset.mem_erase] at hmem
            exact hmem
          simp [E, hia]
        have hgrid : (fun i : Fin d => (((E r) i).val : ℝ) / (m : ℝ)) =
            (fun i : Fin d => ((((r i).val + (if i = a then (1 : ℕ) else 0)) : ℝ) / (m : ℝ))) := by
          funext i
          by_cases hia : i = a
          · subst i
            simp [hvalE]
          · simp [E, hia]
        simp [Fp, Fm, hPk, hintE, hgrid] <;> ring
      · have hrm : (r a).val = m := by
          have := (r a).isLt
          omega
        rw [if_neg hr]
        have hvalE0 : ((E r) a).val = 0 := by
          simp [E, e, hrm]
        have hintE : (((E r) a).val : ℤ) - 1 = -1 := by
          rw [hvalE0]
          norm_num
        have hbout : beta (m - 1) (m : ℤ) (t a) = 0 :=
          beta_out (m - 1) m (t a) (by omega)
        have hbout' : beta (m - 1) ((r a).val : ℤ) (t a) = 0 := by
          simpa [hrm] using hbout
        simp [Fp, Fm, hintE, beta_neg_one, hbout']
    have hD := by
      calc
        (∑ k : Fin d → Fin (m + 1),
            g (fun i => ((k i).val : ℝ) / (m : ℝ)) * Pk k *
              (beta (m - 1) (((k a).val : ℤ) - 1) (t a) -
                beta (m - 1) ((k a).val : ℤ) (t a)))
            = ∑ k : Fin d → Fin (m + 1), (Fp k - Fm k) := by
              apply Finset.sum_congr rfl
              intro k hk
              simp [Fp, Fm]
              ring
        _ = (∑ k : Fin d → Fin (m + 1), Fp k) -
              ∑ k : Fin d → Fin (m + 1), Fm k := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ r : Fin d → Fin (m + 1), Fp (E r)) -
              ∑ r : Fin d → Fin (m + 1), Fm r := by rw [hplus]
        _ = ∑ r : Fin d → Fin (m + 1), (Fp (E r) - Fm r) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ r : Fin d → Fin (m + 1),
              if (r a).val < m then
                (g (fun i => (((r i).val + (if i = a then (1 : ℕ) else 0)) : ℝ) / (m : ℝ)) -
                  g (fun i => ((r i).val : ℝ) / (m : ℝ))) *
                  beta (m - 1) ((r a).val : ℤ) (t a) *
                  Pk r
              else 0 := by
              apply Finset.sum_congr rfl
              intro r hr
              exact (hpoint r).symm
    rw [hderiv a t, hD]
  /- @proof-region region.target-node.session.d92dea6e79eca9a6 end -/

end Statlib.Imported

