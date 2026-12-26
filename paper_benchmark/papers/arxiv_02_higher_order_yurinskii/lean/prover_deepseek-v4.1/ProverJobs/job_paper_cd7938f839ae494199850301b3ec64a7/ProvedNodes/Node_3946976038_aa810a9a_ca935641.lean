import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3866883891_d8c83153_8d2af094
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
theorem homogeneous_taylor_coefficient_bound_aa810a9a : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η σ γ : ℝ) (hη : 0 < η) (hσ : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ell r : ℕ)
    (x v h : Fin d → ℝ)
    (hvh : lpNorm p v ≤ lpNorm p h)
    (δ : (Fin d → ℕ) → ℝ),
    let q : ℕ := ell + r
    let f : (Fin d → ℝ) → ℝ := fSmooth A p η σ
    let c : (Fin d → ℕ) → ℝ := fun θ =>
      ∑ α : Fin d → Fin (ell + 1), ∑ ν : Fin d → Fin (r + 1),
        if (∑ j : Fin d, (α j : ℕ)) = ell ∧
            (∑ j : Fin d, (ν j : ℕ)) = r ∧
            (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
          δ (fun j => (α j : ℕ)) * multiMono (fun j => (ν j : ℕ)) h /
            (multiFact (fun j => (α j : ℕ)) * multiFact (fun j => (ν j : ℕ)))
        else 0
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ y =>
      (multiFact θ / (Nat.factorial q : ℝ)) *
        ∑ w : Fin q → Fin d,
          if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => w k = j)).card = θ j)
          then (iteratedFDeriv ℝ q f y)
            (fun k : Fin q => Pi.single (w k) (1 : ℝ))
          else 0
    |multiSum q (fun θ => c θ * (D θ (x + v) - D θ x))| ≤
      ((2 / σ) ^ q * (lpNorm 2 h ^ r * lpNorm p h ^ γ) /
        (Real.sqrt (Nat.factorial r : ℝ) * η ^ γ)) *
        Real.sqrt (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) := by
  /- @proof-region region.target-node.session.b8a94c8d9459ee04 begin -/
  classical
  intro d hd A hA p hp η σ γ hη hσ hγ0 hγ1 ell r x v h hvh δ
  let q : ℕ := ell + r
  let f : (Fin d → ℝ) → ℝ := fSmooth A p η σ
  let c : (Fin d → ℕ) → ℝ := fun θ =>
    ∑ α : Fin d → Fin (ell + 1), ∑ ν : Fin d → Fin (r + 1),
      if (∑ j : Fin d, (α j : ℕ)) = ell ∧
          (∑ j : Fin d, (ν j : ℕ)) = r ∧
          (∀ j : Fin d, (α j : ℕ) + (ν j : ℕ) = θ j) then
        δ (fun j => (α j : ℕ)) * multiMono (fun j => (ν j : ℕ)) h /
          (multiFact (fun j => (α j : ℕ)) * multiFact (fun j => (ν j : ℕ)))
      else 0
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ y =>
    (multiFact θ / (Nat.factorial q : ℝ)) *
      ∑ w : Fin q → Fin d,
        if (∀ j : Fin d,
            (Finset.univ.filter (fun k : Fin q => w k = j)).card = θ j)
        then (iteratedFDeriv ℝ q f y)
          (fun k : Fin q => Pi.single (w k) (1 : ℝ))
        else 0
  change |multiSum q (fun θ => c θ * (D θ (x + v) - D θ x))| ≤
    ((2 / σ) ^ q * (lpNorm 2 h ^ r * lpNorm p h ^ γ) /
      (Real.sqrt (Nat.factorial r : ℝ) * η ^ γ)) *
      Real.sqrt (multiSum ell (fun α => (δ α) ^ 2 / multiFact α))
  have hstep := weighted_derivative_increment_bound_d8c83153 d hd A hA p hp
    η σ γ hη hσ hγ0 hγ1 q c x v
  have hfac_coord : ∀ a b : ℕ,
      (a + b).factorial ≤ 2 ^ (a + b) * a.factorial * b.factorial := by
    intro a b
    rw [← Nat.add_choose_mul_factorial_mul_factorial a b]
    exact Nat.mul_le_mul_right b.factorial
      (Nat.mul_le_mul_right a.factorial (Nat.choose_le_two_pow (a + b) b))
  have hpow_le : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        calc n + 2 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hfac_multi : ∀ (α ν θ : Fin d → ℕ),
      (∀ j : Fin d, α j + ν j = θ j) →
      multiFact θ ≤
        (2 : ℝ) ^ (∑ j : Fin d, θ j) * multiFact α * multiFact ν := by
    intro α ν θ hpt
    unfold multiFact
    calc
      ∏ j : Fin d, (Nat.factorial (θ j) : ℝ)
          = ∏ j : Fin d, (Nat.factorial (α j + ν j) : ℝ) := by
              refine Finset.prod_congr rfl ?_
              intro j _
              rw [hpt j]
      _ ≤ ∏ j : Fin d,
            ((2 : ℝ) ^ (α j + ν j) *
              (Nat.factorial (α j) : ℝ) * (Nat.factorial (ν j) : ℝ)) := by
              refine Finset.prod_le_prod ?_ ?_
              · intro j _
                positivity
              · intro j _
                exact_mod_cast hfac_coord (α j) (ν j)
      _ = (2 : ℝ) ^ (∑ j : Fin d, θ j) *
            (∏ j : Fin d, (Nat.factorial (α j) : ℝ)) *
            (∏ j : Fin d, (Nat.factorial (ν j) : ℝ)) := by
              simp_rw [Finset.prod_mul_distrib]
              have hsum : (∑ j : Fin d, (α j + ν j)) = ∑ j : Fin d, θ j := by
                exact Finset.sum_congr rfl (fun j _ => hpt j)
              rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hcard_bound : ∀ (θ : Fin d → ℕ), (∑ j : Fin d, θ j = q) →
      (Finset.univ.filter
        (fun p : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)) =>
          (∑ j : Fin d, (p.1 j : ℕ)) = ell ∧
          (∑ j : Fin d, (p.2 j : ℕ)) = r ∧
          ∀ j : Fin d, (p.1 j : ℕ) + (p.2 j : ℕ) = θ j)).card ≤ 2 ^ q := by
    intro θ hθ
    let T := Finset.univ.filter
      (fun p : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)) =>
        (∑ j : Fin d, (p.1 j : ℕ)) = ell ∧
        (∑ j : Fin d, (p.2 j : ℕ)) = r ∧
        ∀ j : Fin d, (p.1 j : ℕ) + (p.2 j : ℕ) = θ j)
    change T.card ≤ 2 ^ q
    let F : ((Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1))) →
        ((j : Fin d) → Fin (θ j + 1)) :=
      fun p j =>
        ⟨Nat.min (p.1 j : ℕ) (θ j), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hcard_to : T.card ≤
        (Finset.univ : Finset ((j : Fin d) → Fin (θ j + 1))).card := by
      refine Finset.card_le_card_of_injOn F ?_ ?_
      · intro p hp
        simp
      · intro p hp q hq hpq
        have hpP : (∑ j : Fin d, (p.1 j : ℕ)) = ell ∧
            (∑ j : Fin d, (p.2 j : ℕ)) = r ∧
            ∀ j : Fin d, (p.1 j : ℕ) + (p.2 j : ℕ) = θ j := by
          simpa [T] using hp
        have hqP : (∑ j : Fin d, (q.1 j : ℕ)) = ell ∧
            (∑ j : Fin d, (q.2 j : ℕ)) = r ∧
            ∀ j : Fin d, (q.1 j : ℕ) + (q.2 j : ℕ) = θ j := by
          simpa [T] using hq
        have hα : p.1 = q.1 := by
          funext j
          apply Fin.ext
          have hval := congrArg Fin.val (congr_fun hpq j)
          change Nat.min (p.1 j : ℕ) (θ j) =
            Nat.min (q.1 j : ℕ) (θ j) at hval
          have hle1 : (p.1 j : ℕ) ≤ θ j := by
            have := hpP.2.2 j
            omega
          have hle2 : (q.1 j : ℕ) ≤ θ j := by
            have := hqP.2.2 j
            omega
          have hmin1 : (p.1 j : ℕ).min (θ j) = (p.1 j : ℕ) :=
            Nat.min_eq_left hle1
          have hmin2 : (q.1 j : ℕ).min (θ j) = (q.1 j : ℕ) :=
            Nat.min_eq_left hle2
          rw [hmin1, hmin2] at hval
          exact hval
        have hν : p.2 = q.2 := by
          funext j
          apply Fin.ext
          have hpj := hpP.2.2 j
          have hqj := hqP.2.2 j
          have haj : (p.1 j : ℕ) = (q.1 j : ℕ) := by
            exact congrArg Fin.val (congr_fun hα j)
          omega
        exact Prod.ext hα hν
    calc
      T.card ≤ Fintype.card ((j : Fin d) → Fin (θ j + 1)) := by
        simpa using hcard_to
      _ = ∏ j : Fin d, (θ j + 1) := by
        simp [Fintype.card_pi]
      _ ≤ ∏ j : Fin d, 2 ^ (θ j) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro j _
          exact Nat.zero_le _
        · intro j _
          exact hpow_le (θ j)
      _ = 2 ^ (∑ j : Fin d, θ j) := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ q := by rw [hθ]
  have htheta_bound : ∀ (θ : Fin d → ℕ), (∑ j : Fin d, θ j = q) →
      multiFact θ * (c θ) ^ 2 ≤
        (2 : ℝ) ^ (2 * q) *
          ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
            if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                (∀ j : Fin d, (pr.1 j : ℕ) + (pr.2 j : ℕ) = θ j) then
              (δ (fun j => (pr.1 j : ℕ))) ^ 2 *
                multiMono (fun j => (pr.2 j : ℕ)) (fun j => h j ^ 2) /
                (multiFact (fun j => (pr.1 j : ℕ)) *
                  multiFact (fun j => (pr.2 j : ℕ)))
            else 0 := by
    intro θ hθ
    let T : Finset ((Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1))) :=
      Finset.univ.filter
        (fun pr =>
          (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
          (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
          ∀ j : Fin d, (pr.1 j : ℕ) + (pr.2 j : ℕ) = θ j)
    let w : ((Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1))) → ℝ :=
      fun pr =>
        δ (fun j => (pr.1 j : ℕ)) * multiMono (fun j => (pr.2 j : ℕ)) h /
          (multiFact (fun j => (pr.1 j : ℕ)) *
            multiFact (fun j => (pr.2 j : ℕ)))
    let term : ((Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1))) → ℝ :=
      fun pr =>
        (δ (fun j => (pr.1 j : ℕ))) ^ 2 *
          multiMono (fun j => (pr.2 j : ℕ)) (fun j => h j ^ 2) /
          (multiFact (fun j => (pr.1 j : ℕ)) *
            multiFact (fun j => (pr.2 j : ℕ)))
    have hcT : c θ = ∑ pr ∈ T, w pr := by
      simp only [c, T, w]
      rw [Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    have hsum_sq : (c θ) ^ 2 ≤
        (T.card : ℝ) * ∑ pr ∈ T, (w pr) ^ 2 := by
      rw [hcT]
      simpa using sq_sum_le_card_mul_sum_sq (s := T) (f := w)
    have hfacθ_nonneg : 0 ≤ multiFact θ := by
      unfold multiFact
      exact Finset.prod_nonneg (fun j _ => by positivity)
    have hw_sum_nonneg : 0 ≤ ∑ pr ∈ T, (w pr) ^ 2 :=
      Finset.sum_nonneg (fun pr _ => sq_nonneg (w pr))
    have hcardR : (T.card : ℝ) ≤ (2 : ℝ) ^ q := by
      have hcard_nat : T.card ≤ 2 ^ q := hcard_bound θ hθ
      exact_mod_cast hcard_nat
    have hdouble : multiFact θ * (c θ) ^ 2 ≤
        multiFact θ * ((2 : ℝ) ^ q * ∑ pr ∈ T, (w pr) ^ 2) := by
      have hsq : (c θ) ^ 2 ≤ (2 : ℝ) ^ q * ∑ pr ∈ T, (w pr) ^ 2 :=
        le_trans hsum_sq (mul_le_mul_of_nonneg_right hcardR hw_sum_nonneg)
      exact mul_le_mul_of_nonneg_left hsq hfacθ_nonneg
    have hterm_le : ∀ pr ∈ T, multiFact θ * (w pr) ^ 2 ≤
        (2 : ℝ) ^ q * term pr := by
      intro pr hpr
      have hprP : (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
          (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
          ∀ j : Fin d, (pr.1 j : ℕ) + (pr.2 j : ℕ) = θ j := by
        simpa [T] using hpr
      let α : Fin d → ℕ := fun j => (pr.1 j : ℕ)
      let ν : Fin d → ℕ := fun j => (pr.2 j : ℕ)
      have hpt : ∀ j : Fin d, α j + ν j = θ j := hprP.2.2
      have hfacθ_le : multiFact θ ≤
          (2 : ℝ) ^ q * multiFact α * multiFact ν := by
        have hh := hfac_multi α ν θ hpt
        simpa [hθ] using hh
      have hαpos : 0 < multiFact α := by
        unfold multiFact
        refine Finset.prod_pos ?_
        intro j _
        exact_mod_cast Nat.factorial_pos (α j)
      have hνpos : 0 < multiFact ν := by
        unfold multiFact
        refine Finset.prod_pos ?_
        intro j _
        exact_mod_cast Nat.factorial_pos (ν j)
      have halg : ((2 : ℝ) ^ q * multiFact α * multiFact ν) * (w pr) ^ 2 =
          (2 : ℝ) ^ q *
            (((δ α) ^ 2 * (multiMono ν h) ^ 2) /
              (multiFact α * multiFact ν)) := by
        dsimp only [w, α, ν]
        field_simp [hαpos.ne', hνpos.ne']
      have hmono_sq : (multiMono ν h) ^ 2 =
          multiMono ν (fun j => h j ^ 2) := by
        unfold multiMono
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl ?_
        intro j _
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      calc
        multiFact θ * (w pr) ^ 2
            ≤ ((2 : ℝ) ^ q * multiFact α * multiFact ν) * (w pr) ^ 2 :=
                mul_le_mul_of_nonneg_right hfacθ_le (sq_nonneg (w pr))
        _ = (2 : ℝ) ^ q *
              (((δ α) ^ 2 * (multiMono ν h) ^ 2) /
                (multiFact α * multiFact ν)) := halg
        _ = (2 : ℝ) ^ q *
              (((δ α) ^ 2 * multiMono ν (fun j => h j ^ 2)) /
                (multiFact α * multiFact ν)) := by rw [hmono_sq]
        _ = (2 : ℝ) ^ q * term pr := by simp only [term, α, ν]
    have hinner : ∑ pr ∈ T, multiFact θ * (w pr) ^ 2 ≤
        ∑ pr ∈ T, (2 : ℝ) ^ q * term pr :=
      Finset.sum_le_sum hterm_le
    have hTterm : ∑ pr ∈ T, term pr =
        ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
          if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
              (∀ j : Fin d, (pr.1 j : ℕ) + (pr.2 j : ℕ) = θ j) then
            term pr
          else 0 := by
      simp only [T, Finset.sum_filter]
    calc
      multiFact θ * (c θ) ^ 2
          ≤ multiFact θ * ((2 : ℝ) ^ q * ∑ pr ∈ T, (w pr) ^ 2) := hdouble
      _ = (2 : ℝ) ^ q *
            (multiFact θ * ∑ pr ∈ T, (w pr) ^ 2) := by ring
      _ = (2 : ℝ) ^ q *
            ∑ pr ∈ T, multiFact θ * (w pr) ^ 2 := by
              rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ q * ∑ pr ∈ T, (2 : ℝ) ^ q * term pr := by
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 : ℝ) ^ q * ((2 : ℝ) ^ q * ∑ pr ∈ T, term pr) := by
            rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (2 * q) * ∑ pr ∈ T, term pr := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega
      _ = (2 : ℝ) ^ (2 * q) *
            ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d, (pr.1 j : ℕ) + (pr.2 j : ℕ) = θ j) then
                term pr
              else 0 := by
            rw [hTterm]
  have hmult :
      multiSum r (fun ν => multiMono ν (fun j => h j ^ 2) / multiFact ν) =
        lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ) := by
    have hlp2 : lpNorm 2 h = Real.sqrt (∑ j : Fin d, (h j) ^ 2) := by
      unfold lpNorm
      have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [if_neg htop]
      have hto : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [hto]
      have hsum : (∑ j : Fin d, |h j| ^ (2 : ℝ)) =
          ∑ j : Fin d, (h j) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Real.rpow_two, sq_abs]
      rw [hsum, ← Real.sqrt_eq_rpow]
    have hlp2pow : lpNorm 2 h ^ (2 * r) =
        (∑ j : Fin d, (h j) ^ 2) ^ r := by
      rw [hlp2]
      have hS : 0 ≤ ∑ j : Fin d, (h j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg (h j))
      calc
        (Real.sqrt (∑ j : Fin d, (h j) ^ 2)) ^ (2 * r)
            = ((Real.sqrt (∑ j : Fin d, (h j) ^ 2)) ^ 2) ^ r := by
                rw [pow_mul]
        _ = (∑ j : Fin d, (h j) ^ 2) ^ r := by rw [Real.sq_sqrt hS]
    let C := (Finset.univ : Finset (Fin d)).piAntidiag r
    have hmulti_pi :
        multiSum r (fun ν => multiMono ν (fun j => h j ^ 2) / multiFact ν) =
          ∑ k ∈ C, multiMono k (fun j => h j ^ 2) / multiFact k := by
      unfold multiSum
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ν _ => fun j : Fin d => (ν j : ℕ)) ?_ ?_ ?_ ?_
      · intro ν hν
        rw [Finset.mem_filter] at hν
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, ?_⟩
        · simpa using hν.2
        · intro i _
          simp
      · intro ν₁ _ ν₂ _ heq
        funext j
        apply Fin.ext
        exact congr_fun heq j
      · intro k hk
        rw [Finset.mem_piAntidiag] at hk
        have hsumk : ∑ j : Fin d, k j = r := hk.1
        let ν : Fin d → Fin (r + 1) := fun j =>
          ⟨k j, by
            have hle : k j ≤ ∑ i : Fin d, k i :=
              Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
                (Finset.mem_univ j)
            omega⟩
        refine ⟨ν, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [ν] using hsumk
        · funext j
          rfl
      · intro ν _
        rfl
    have hmultinom :
        (∑ k ∈ C, multiMono k (fun j => h j ^ 2) / multiFact k) =
          (∑ k ∈ C,
            (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
              multiMono k (fun j => h j ^ 2)) /
            (Nat.factorial r : ℝ) := by
      have hterm_eq : ∀ k ∈ C,
          multiMono k (fun j => h j ^ 2) / multiFact k =
            ((Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
                multiMono k (fun j => h j ^ 2)) /
              (Nat.factorial r : ℝ) := by
        intro k hk
        have hsumk : ∑ j : Fin d, k j = r := (Finset.mem_piAntidiag.mp hk).1
        have hApos : 0 < multiFact k := by
          unfold multiFact
          refine Finset.prod_pos ?_
          intro j _
          exact_mod_cast Nat.factorial_pos (k j)
        have hCne : (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.multinomial_pos (Finset.univ : Finset (Fin d)) k).ne'
        have hspec_real : multiFact k *
            (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) =
            (Nat.factorial r : ℝ) := by
          have h := congrArg (fun n : ℕ => (n : ℝ))
            (Nat.multinomial_spec (Finset.univ : Finset (Fin d)) k)
          rw [hsumk] at h
          push_cast at h
          simpa [multiFact] using h
        rw [← hspec_real]
        field_simp [hApos.ne', hCne]
      calc
        (∑ k ∈ C, multiMono k (fun j => h j ^ 2) / multiFact k)
            = ∑ k ∈ C,
                ((Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
                    multiMono k (fun j => h j ^ 2)) /
                  (Nat.factorial r : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              exact hterm_eq k hk
        _ = (∑ k ∈ C,
              (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
                multiMono k (fun j => h j ^ 2)) /
              (Nat.factorial r : ℝ) := by
              rw [Finset.sum_div]
    have hpow : (∑ j : Fin d, (h j) ^ 2) ^ r =
        ∑ k ∈ C,
          (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
            multiMono k (fun j => h j ^ 2) := by
      have h := Finset.sum_pow_eq_sum_piAntidiag
        (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d => (h j) ^ 2) (n := r)
      simpa [C, multiMono] using h
    calc
      multiSum r (fun ν => multiMono ν (fun j => h j ^ 2) / multiFact ν)
          = ∑ k ∈ C, multiMono k (fun j => h j ^ 2) / multiFact k := hmulti_pi
      _ = (∑ k ∈ C,
            (Nat.multinomial (Finset.univ : Finset (Fin d)) k : ℝ) *
              multiMono k (fun j => h j ^ 2)) /
            (Nat.factorial r : ℝ) := hmultinom
      _ = ((∑ j : Fin d, (h j) ^ 2) ^ r) / (Nat.factorial r : ℝ) := by
            rw [← hpow]
      _ = lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ) := by
            rw [← hlp2pow]
  have hcoef :
      multiSum q (fun θ => multiFact θ * (c θ) ^ 2) ≤
        (2 : ℝ) ^ (2 * q) *
          (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
          (lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ)) := by
    let Afun : (Fin d → Fin (ell + 1)) → ℝ := fun α =>
      (δ (fun j => (α j : ℕ))) ^ 2 / multiFact (fun j => (α j : ℕ))
    let Nfun : (Fin d → Fin (r + 1)) → ℝ := fun ν =>
      multiMono (fun j => (ν j : ℕ)) (fun j => h j ^ 2) /
        multiFact (fun j => (ν j : ℕ))
    let termP : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)) → ℝ :=
      fun pr =>
        (δ (fun j => (pr.1 j : ℕ))) ^ 2 *
          multiMono (fun j => (pr.2 j : ℕ)) (fun j => h j ^ 2) /
          (multiFact (fun j => (pr.1 j : ℕ)) *
            multiFact (fun j => (pr.2 j : ℕ)))
    have hsum1 :
        multiSum q (fun θ => multiFact θ * (c θ) ^ 2) ≤
          (2 : ℝ) ^ (2 * q) *
            ∑ θ : Fin d → Fin (q + 1),
              if (∑ j : Fin d, (θ j : ℕ)) = q then
                ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
                  if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                      (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                      (∀ j : Fin d,
                        (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                    termP pr
                  else 0
              else 0 := by
      unfold multiSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro θ _
      by_cases hθ : (∑ j : Fin d, (θ j : ℕ)) = q
      · rw [if_pos hθ, if_pos hθ]
        simpa only [termP] using htheta_bound (fun j : Fin d => (θ j : ℕ)) hθ
      · rw [if_neg hθ, if_neg hθ]
        simp
    have hdouble_eq :
        (∑ θ : Fin d → Fin (q + 1),
          if (∑ j : Fin d, (θ j : ℕ)) = q then
            ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d,
                    (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                termP pr
              else 0
          else 0)
        =
        (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
          (multiSum r (fun ν =>
            multiMono ν (fun j => h j ^ 2) / multiFact ν)) := by
      have hmerge :
          (∑ θ : Fin d → Fin (q + 1),
            if (∑ j : Fin d, (θ j : ℕ)) = q then
              ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
                if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                    (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                    (∀ j : Fin d,
                      (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                  termP pr
                else 0
            else 0)
          =
          ∑ θ : Fin d → Fin (q + 1),
            ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d,
                    (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                termP pr
              else 0 := by
        refine Finset.sum_congr rfl ?_
        intro θ _
        by_cases hθ : (∑ j : Fin d, (θ j : ℕ)) = q
        · rw [if_pos hθ]
          refine Finset.sum_congr rfl ?_
          intro pr _
          by_cases hp : (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
              (∀ j : Fin d,
                (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ))
          · rw [if_pos hp, if_pos ⟨hθ, hp⟩]
          · rw [if_neg hp, if_neg]
            intro hcomb
            exact hp hcomb.2
        · simp [hθ]
      have hswap :
          (∑ θ : Fin d → Fin (q + 1),
            ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d,
                    (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                termP pr
              else 0)
          =
          ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
            ∑ θ : Fin d → Fin (q + 1),
              if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                  (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d,
                    (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                termP pr
              else 0 := by
        rw [Finset.sum_comm]
      have hinnerθ : ∀ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
          (∑ θ : Fin d → Fin (q + 1),
            if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                (∀ j : Fin d,
                  (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
              termP pr
            else 0)
          =
          if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
              (∑ j : Fin d, (pr.2 j : ℕ)) = r then
            termP pr
          else 0 := by
        intro pr
        by_cases hgood : (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
            (∑ j : Fin d, (pr.2 j : ℕ)) = r
        · rw [if_pos hgood]
          rcases hgood with ⟨hαsum, hνsum⟩
          let θ0 : Fin d → Fin (q + 1) := fun j =>
            ⟨(pr.1 j : ℕ) + (pr.2 j : ℕ), by
              have h1 : (pr.1 j : ℕ) < ell + 1 := (pr.1 j).2
              have h2 : (pr.2 j : ℕ) < r + 1 := (pr.2 j).2
              dsimp [q]
              omega⟩
          have hθ0sum : (∑ j : Fin d, (θ0 j : ℕ)) = q := by
            dsimp only [θ0]
            rw [Finset.sum_add_distrib]
            dsimp [q]
            rw [hαsum, hνsum]
          rw [Finset.sum_eq_single θ0]
          · have hpred : (∑ j : Fin d, (θ0 j : ℕ)) = q ∧
                (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                ∀ j : Fin d,
                  (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ0 j : ℕ) :=
              ⟨hθ0sum, hαsum, hνsum, fun j => rfl⟩
            rw [if_pos hpred]
          · intro θ _ hne
            rw [if_neg]
            intro hp
            apply hne
            funext j
            apply Fin.ext
            exact (hp.2.2.2 j).symm
          · intro hnot
            exact absurd (Finset.mem_univ θ0) hnot
        · rw [if_neg hgood]
          refine Finset.sum_eq_zero ?_
          intro θ _
          rw [if_neg]
          intro hp
          exact hgood ⟨hp.2.1, hp.2.2.1⟩
      have hterm_factor :
          ∀ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
            (if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                (∑ j : Fin d, (pr.2 j : ℕ)) = r then
              termP pr
            else 0) =
            (if (∑ j : Fin d, (pr.1 j : ℕ)) = ell then Afun pr.1 else 0) *
              (if (∑ j : Fin d, (pr.2 j : ℕ)) = r then Nfun pr.2 else 0) := by
        intro pr
        by_cases hα : (∑ j : Fin d, (pr.1 j : ℕ)) = ell
        · by_cases hν : (∑ j : Fin d, (pr.2 j : ℕ)) = r
          · rw [if_pos ⟨hα, hν⟩, if_pos hα, if_pos hν]
            dsimp only [termP, Afun, Nfun]
            have hApos : 0 < multiFact (fun j => (pr.1 j : ℕ)) := by
              unfold multiFact
              refine Finset.prod_pos ?_
              intro j _
              exact_mod_cast Nat.factorial_pos (pr.1 j : ℕ)
            have hNpos : 0 < multiFact (fun j => (pr.2 j : ℕ)) := by
              unfold multiFact
              refine Finset.prod_pos ?_
              intro j _
              exact_mod_cast Nat.factorial_pos (pr.2 j : ℕ)
            field_simp [hApos.ne', hNpos.ne']
          · rw [if_neg (fun h => hν h.2), if_pos hα, if_neg hν]
            simp
        · rw [if_neg (fun h => hα h.1), if_neg hα]
          simp
      calc
        (∑ θ : Fin d → Fin (q + 1),
          if (∑ j : Fin d, (θ j : ℕ)) = q then
            ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                  (∀ j : Fin d,
                    (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                termP pr
              else 0
          else 0)
            = ∑ θ : Fin d → Fin (q + 1),
                ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
                  if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                      (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                      (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                      (∀ j : Fin d,
                        (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                    termP pr
                  else 0 := hmerge
        _ = ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              ∑ θ : Fin d → Fin (q + 1),
                if (∑ j : Fin d, (θ j : ℕ)) = q ∧
                    (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                    (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                    (∀ j : Fin d,
                      (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                  termP pr
                else 0 := hswap
        _ = ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                  (∑ j : Fin d, (pr.2 j : ℕ)) = r then
                termP pr
              else 0 := by
              refine Finset.sum_congr rfl ?_
              intro pr _
              exact hinnerθ pr
        _ = ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
              (if (∑ j : Fin d, (pr.1 j : ℕ)) = ell then Afun pr.1 else 0) *
                (if (∑ j : Fin d, (pr.2 j : ℕ)) = r then Nfun pr.2 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro pr _
              exact hterm_factor pr
        _ = (∑ α : Fin d → Fin (ell + 1),
              if (∑ j : Fin d, (α j : ℕ)) = ell then Afun α else 0) *
            (∑ ν : Fin d → Fin (r + 1),
              if (∑ j : Fin d, (ν j : ℕ)) = r then Nfun ν else 0) := by
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_mul_sum]
        _ = (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
            (multiSum r (fun ν =>
              multiMono ν (fun j => h j ^ 2) / multiFact ν)) := by
              simp only [multiSum, Afun, Nfun]
    calc
      multiSum q (fun θ => multiFact θ * (c θ) ^ 2)
          ≤ (2 : ℝ) ^ (2 * q) *
              (∑ θ : Fin d → Fin (q + 1),
                if (∑ j : Fin d, (θ j : ℕ)) = q then
                  ∑ pr : (Fin d → Fin (ell + 1)) × (Fin d → Fin (r + 1)),
                    if (∑ j : Fin d, (pr.1 j : ℕ)) = ell ∧
                        (∑ j : Fin d, (pr.2 j : ℕ)) = r ∧
                        (∀ j : Fin d,
                          (pr.1 j : ℕ) + (pr.2 j : ℕ) = (θ j : ℕ)) then
                      termP pr
                    else 0
                else 0) := hsum1
      _ = (2 : ℝ) ^ (2 * q) *
            ((multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
              (multiSum r (fun ν =>
                multiMono ν (fun j => h j ^ 2) / multiFact ν))) := by
            rw [hdouble_eq]
      _ = (2 : ℝ) ^ (2 * q) *
            (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
            (lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ)) := by
            rw [hmult]
            ring
  have hmf_pos : ∀ α : Fin d → ℕ, 0 < multiFact α := by
    intro α
    unfold multiFact
    refine Finset.prod_pos ?_
    intro j _
    exact_mod_cast Nat.factorial_pos (α j)
  have hS_nonneg :
      0 ≤ multiSum ell (fun α => (δ α) ^ 2 / multiFact α) := by
    unfold multiSum
    refine Finset.sum_nonneg ?_
    intro α _
    split_ifs with hα
    · exact div_nonneg (sq_nonneg (δ _)) (le_of_lt (hmf_pos _))
    · exact le_refl 0
  have hlp_nonneg : ∀ (p' : ℝ≥0∞) (y : Fin d → ℝ), 0 ≤ lpNorm p' y := by
    intro p' y
    unfold lpNorm
    split_ifs with hp'
    · have hbdd : BddAbove (Set.range fun j : Fin d => |y j|) :=
        (Set.finite_range (fun j : Fin d => |y j|)).bddAbove
      let j0 : Fin d := ⟨0, by omega⟩
      have hle : |y j0| ≤ sSup (Set.range fun j : Fin d => |y j|) :=
        le_csSup hbdd (Set.mem_range_self j0)
      exact le_trans (abs_nonneg (y j0)) hle
    · exact Real.rpow_nonneg
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (y j)) _)) _
  have hLpv_nonneg : 0 ≤ lpNorm p v := hlp_nonneg p v
  have hLph_nonneg : 0 ≤ lpNorm p h := hlp_nonneg p h
  have hL2_nonneg : 0 ≤ lpNorm 2 h := hlp_nonneg 2 h
  have hRpos : 0 < (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.factorial_pos r
  have hsqrtRpos : 0 < Real.sqrt (Nat.factorial r : ℝ) :=
    Real.sqrt_pos.mpr hRpos
  have hηpow_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
  have hσpow_pos : 0 < σ ^ q := pow_pos hσ q
  have hden_pos : 0 < η ^ γ * σ ^ q := mul_pos hηpow_pos hσpow_pos
  have hLv_le : lpNorm p v ^ γ ≤ lpNorm p h ^ γ :=
    Real.rpow_le_rpow hLpv_nonneg hvh (le_of_lt hγ0)
  have hsqrtP :
      Real.sqrt ((2 : ℝ) ^ (2 * q) *
          (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
          (lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ))) =
        (2 : ℝ) ^ q *
          Real.sqrt (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
          (lpNorm 2 h ^ r / Real.sqrt (Nat.factorial r : ℝ)) := by
    have htwo : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by
      rw [show 2 * q = q * 2 by ring, pow_mul]
    have hLpow : lpNorm 2 h ^ (2 * r) = (lpNorm 2 h ^ r) ^ 2 := by
      rw [show 2 * r = r * 2 by ring, pow_mul]
    rw [htwo, hLpow]
    have hA_nonneg : 0 ≤ ((2 : ℝ) ^ q) ^ 2 *
        multiSum ell (fun α => (δ α) ^ 2 / multiFact α) :=
      mul_nonneg (sq_nonneg _) hS_nonneg
    rw [Real.sqrt_mul hA_nonneg]
    rw [Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ q))]
    rw [Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_div (sq_nonneg (lpNorm 2 h ^ r))]
    rw [Real.sqrt_sq (pow_nonneg hL2_nonneg r)]
  calc
    |multiSum q (fun θ => c θ * (D θ (x + v) - D θ x))|
        ≤ (lpNorm p v ^ γ / (η ^ γ * σ ^ q)) *
            Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) := hstep
    _ ≤ (lpNorm p h ^ γ / (η ^ γ * σ ^ q)) *
          Real.sqrt ((2 : ℝ) ^ (2 * q) *
            (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
            (lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ))) := by
        have hfrac :
            lpNorm p v ^ γ / (η ^ γ * σ ^ q) ≤
              lpNorm p h ^ γ / (η ^ γ * σ ^ q) :=
          div_le_div_of_nonneg_right hLv_le (le_of_lt hden_pos)
        have hsqrtM_le :
            Real.sqrt (multiSum q (fun θ => multiFact θ * (c θ) ^ 2)) ≤
              Real.sqrt ((2 : ℝ) ^ (2 * q) *
                (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
                (lpNorm 2 h ^ (2 * r) / (Nat.factorial r : ℝ))) :=
          Real.sqrt_le_sqrt hcoef
        exact mul_le_mul hfrac hsqrtM_le (Real.sqrt_nonneg _)
          (div_nonneg (Real.rpow_nonneg hLph_nonneg γ) (le_of_lt hden_pos))
    _ = (lpNorm p h ^ γ / (η ^ γ * σ ^ q)) *
          ((2 : ℝ) ^ q *
            Real.sqrt (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) *
            (lpNorm 2 h ^ r / Real.sqrt (Nat.factorial r : ℝ))) := by
        rw [hsqrtP]
    _ = ((2 / σ) ^ q * (lpNorm 2 h ^ r * lpNorm p h ^ γ) /
          (Real.sqrt (Nat.factorial r : ℝ) * η ^ γ)) *
          Real.sqrt (multiSum ell (fun α => (δ α) ^ 2 / multiFact α)) := by
        rw [div_pow]
        field_simp [hσpow_pos.ne', hηpow_pos.ne', hsqrtRpos.ne']
  /- @proof-region region.target-node.session.b8a94c8d9459ee04 end -/

end Statlib.Imported

