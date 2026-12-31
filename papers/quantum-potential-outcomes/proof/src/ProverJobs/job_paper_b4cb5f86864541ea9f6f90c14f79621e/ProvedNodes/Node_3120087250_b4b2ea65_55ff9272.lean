import Lean
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Vocabulary
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Base

namespace PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported

set_option autoImplicit false in
theorem fixed_array_assignment_contrast_variance_b4b2ea65 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {arms : Finset (S × R)} (n : ℕ) (hn : 2 ≤ n)
    (size : ATEArm arms → ℕ)
    (hsizePos : ∀ g : ATEArm arms, 0 < size g)
    (hsizeSum : (∑ g : ATEArm arms, size g) = n)
    (w : (Fin n → ATEArm arms) → ℝ)
    (hwNonneg : ∀ a : Fin n → ATEArm arms, 0 ≤ w a)
    (hwTotal : (∑ a : Fin n → ATEArm arms, w a) = 1)
    (hwConst : ∀ a b : Fin n → ATEArm arms,
      (∀ g : ATEArm arms, (ATETrial.assigned a g).card = size g) →
      (∀ g : ATEArm arms, (ATETrial.assigned b g).card = size g) → w a = w b)
    (hwZero : ∀ a : Fin n → ATEArm arms,
      ¬ (∀ g : ATEArm arms, (ATETrial.assigned a g).card = size g) → w a = 0)
    (x : ATEArm arms → Fin n → ℝ) (c : ATEArm arms → ℝ),
    let Ew := fun f : (Fin n → ATEArm arms) → ℝ =>
      ∑ a : Fin n → ATEArm arms, w a * f a
    let D := fun a : Fin n → ATEArm arms =>
      ∑ g : ATEArm arms, (c g / (size g : ℝ)) *
        (∑ i ∈ ATETrial.assigned a g, x g i)
    let T := fun i : Fin n => ∑ g : ATEArm arms, c g * x g i
    Ew (fun a : Fin n → ATEArm arms => (D a - Ew D) ^ (2 : ℕ)) =
      (∑ g : ATEArm arms, (c g ^ (2 : ℕ) / (size g : ℝ)) * atePopCov (x g) (x g)) -
        atePopCov T T / (n : ℝ) := by
  /- @proof-region region.target-node.session.8592806e5e377af2 begin -/
  classical
  intro S R _ _ arms n hn size hsizePos hsizeSum w hwNonneg hwTotal hwConst hwZero x c Ew D T
  let G := ATEArm arms
  let Z : (Fin n → G) → Fin n → G → ℝ := fun a i g => if a i = g then 1 else 0
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 (g : G) : (size g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hsizePos g))
  have hfilter (a : Fin n → G) (g : G) :
      ATETrial.assigned a g = Finset.univ.filter (fun i => a i = g) := by
    ext i
    simp [ATETrial.assigned, eq_comm]
  have hsumZ (a : Fin n → G) (g : G) :
      (∑ i, Z a i g) = ((ATETrial.assigned a g).card : ℝ) := by
    rw [hfilter, Finset.card_filter]
    push_cast
    rfl
  have hcovDef (p q : Fin n → ℝ) : atePopCov p q =
      (∑ i, (p i - (∑ j, p j) / (n : ℝ)) * (q i - (∑ j, q j) / (n : ℝ))) /
        ((n : ℝ) - 1) := by
    rfl
  have hweight (e : Equiv.Perm (Fin n)) (a : Fin n → G) : w a = w (a ∘ e) := by
    have hc (g : G) : (ATETrial.assigned a g).card = (ATETrial.assigned (a ∘ e) g).card := by
      have h : (∑ i, Z (a ∘ e) i g) = ∑ i, Z a i g := Equiv.sum_comp e (fun i => Z a i g)
      rw [hsumZ, hsumZ] at h
      exact_mod_cast h.symm
    by_cases ha : ∀ g, (ATETrial.assigned a g).card = size g
    · exact hwConst a (a ∘ e) ha (fun g => (hc g).symm.trans (ha g))
    · rw [hwZero a ha, hwZero (a ∘ e) (fun hb => ha (fun g => (hc g).trans (hb g)))]
  have hperm (e : Equiv.Perm (Fin n)) (f : (Fin n → G) → ℝ) :
      Ew f = Ew (fun a => f (a ∘ e)) := by
    let E : (Fin n → G) ≃ (Fin n → G) :=
      { toFun := fun a => a ∘ e.symm
        invFun := fun a => a ∘ e
        left_inv := by intro a; funext i; simp
        right_inv := by intro a; funext i; simp }
    change (∑ a, w a * f a) = ∑ a, w a * f (a ∘ e)
    apply Fintype.sum_equiv E
    intro a
    change w a * f a = w (a ∘ e.symm) * f ((a ∘ e.symm) ∘ e)
    have he : (a ∘ e.symm) ∘ e = a := by
      funext i
      simp
    rw [← hweight e.symm a, he]
  have hcomm (f : (Fin n → G) → ℝ) (k : ℝ) : Ew (fun a => k * f a) = k * Ew f := by
    change (∑ a, w a * (k * f a)) = k * ∑ a, w a * f a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hEsum {J : Type} (s : Finset J) (f : J → (Fin n → G) → ℝ) :
      Ew (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, Ew (f j) := by
    simp only [Ew, Finset.mul_sum]
    exact Finset.sum_comm
  have hfirst (i : Fin n) (g : G) : Ew (fun a => Z a i g) = (size g : ℝ) / n := by
    have heq (j : Fin n) : Ew (fun a => Z a j g) = Ew (fun a => Z a i g) := by
      simpa [Z] using hperm (Equiv.swap j i) (fun a => Z a j g)
    have hs : Ew (fun a => ∑ j, Z a j g) = (size g : ℝ) := by
      change (∑ a, w a * ∑ j, Z a j g) = (size g : ℝ)
      calc
        _ = ∑ a, w a * (size g : ℝ) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : ∀ h, (ATETrial.assigned a h).card = size h
          · rw [hsumZ, ha g]
          · simp [hwZero a ha]
        _ = _ := by rw [← Finset.sum_mul, hwTotal, one_mul]
    rw [hEsum, Finset.sum_congr rfl (fun j _ => heq j)] at hs
    simp at hs
    apply (eq_div_iff hn0).2
    simpa [mul_comm] using hs
  have hsame (a : Fin n → G) (i : Fin n) (g h : G) :
      Z a i g * Z a i h = if g = h then Z a i g else 0 := by
    by_cases hgh : g = h
    · subst h
      by_cases ha : a i = g <;> simp [Z, ha]
    · by_cases ha : a i = g <;> simp [Z, ha, hgh]
  have hdiag (i : Fin n) (g h : G) : Ew (fun a => Z a i g * Z a i h) =
      if g = h then (size g : ℝ) / n else 0 := by
    change (∑ a, w a * (Z a i g * Z a i h)) = _
    simp only [hsame]
    by_cases hh : g = h
    · simpa [hh] using hfirst i g
    · simp [hh]
  have hpair (i j : Fin n) (hij : i ≠ j) (g h : G) :
      Ew (fun a => Z a i g * Z a j h) =
        ((size g : ℝ) / n) * ((size h : ℝ) - (if g = h then 1 else 0)) / ((n : ℝ) - 1) := by
    let s := (Finset.univ : Finset (Fin n)).erase i
    let B := ((size h : ℝ) - (if g = h then 1 else 0))
    have heq (k : Fin n) (hk : k ∈ s) :
        Ew (fun a => Z a i g * Z a k h) = Ew (fun a => Z a i g * Z a j h) := by
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      simpa [Z, Equiv.swap_apply_of_ne_of_ne hki hij] using
        hperm (Equiv.swap k j) (fun a => Z a i g * Z a k h)
    have hs : Ew (fun a => ∑ k ∈ s, Z a i g * Z a k h) = B * Ew (fun a => Z a i g) := by
      rw [← hcomm]
      change (∑ a, w a * ∑ k ∈ s, Z a i g * Z a k h) = ∑ a, w a * (B * Z a i g)
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : ∀ l, (ATETrial.assigned a l).card = size l
      · have ht := Finset.sum_erase_add Finset.univ (fun k => Z a k h) (Finset.mem_univ i)
        rw [hsumZ, ha h] at ht
        change (∑ k ∈ s, Z a k h) + Z a i h = (size h : ℝ) at ht
        rw [← Finset.mul_sum, show (∑ k ∈ s, Z a k h) = (size h : ℝ) - Z a i h by linarith,
          mul_sub, hsame]
        congr 1
        by_cases hh : g = h <;> simp [B, hh] <;> ring
      · simp [hwZero a ha]
    rw [hEsum, Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hfirst] at hs
    have hc : (s.card : ℝ) = (n : ℝ) - 1 := by
      simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
    rw [hc] at hs
    apply (eq_div_iff hn1).2
    convert hs using 1 <;> ring
  let μ (p : Fin n → ℝ) := (∑ i, p i) / (n : ℝ)
  let u (g : G) (i : Fin n) := x g i - μ (x g)
  have hu (g : G) : (∑ i, u g i) = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ]
    field_simp <;> ring
  have hassigned (a : Fin n → G) (g : G) (p : Fin n → ℝ) :
      (∑ i ∈ ATETrial.assigned a g, p i) = ∑ i, Z a i g * p i := by
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i = g <;> simp [Z, hi]
  have hEsumG (f : G → (Fin n → G) → ℝ) :
      Ew (fun a => ∑ g, f g a) = ∑ g, Ew (f g) := by
    simp only [Ew, Finset.mul_sum]
    exact Finset.sum_comm
  have hmeanD : Ew D = ∑ g, c g * μ (x g) := by
    change Ew (fun a => ∑ g, (c g / (size g : ℝ)) *
      ∑ i ∈ ATETrial.assigned a g, x g i) = _
    rw [hEsumG]
    apply Finset.sum_congr rfl
    intro g _
    rw [hcomm]
    simp only [hassigned, hEsum]
    have hinner (i : Fin n) : Ew (fun a => Z a i g * x g i) = ((size g : ℝ) / n) * x g i := by
      rw [show (fun a => Z a i g * x g i) = (fun a => x g i * Z a i g) by
        funext a; ring, hcomm, hfirst, mul_comm]
    simp only [hinner, ← Finset.mul_sum, μ]
    field_simp [hm0 g]
  let H (g : G) (a : Fin n → G) := ∑ i, Z a i g * u g i
  let b (g : G) := c g / (size g : ℝ)
  have hcenter (a : Fin n → G) (ha : ∀ g, (ATETrial.assigned a g).card = size g) :
      D a - Ew D = ∑ g, b g * H g a := by
    rw [hmeanD]
    change (∑ g, b g * ∑ i ∈ ATETrial.assigned a g, x g i) - (∑ g, c g * μ (x g)) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [hassigned]
    simp only [H, u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumZ, ha g, b]
    field_simp [hm0 g]
    <;> ring
  have hsecond (g h : G) : Ew (fun a => H g a * H h a) =
      (if g = h then (size g : ℝ) * atePopCov (x g) (x g) else 0) -
        ((size g : ℝ) * (size h : ℝ) / n) * atePopCov (x g) (x h) := by
    let P := ((size g : ℝ) / n) * ((size h : ℝ) - (if g = h then 1 else 0)) / ((n : ℝ) - 1)
    let Q : ℝ := if g = h then (size g : ℝ) / n else 0
    have hrow (i : Fin n) :
        (∑ j, (u g i * u h j) * Ew (fun a => Z a i g * Z a j h)) =
          (u g i * u h i) * (Q - P) := by
      have hf (j : Fin n) : (u g i * u h j) * Ew (fun a => Z a i g * Z a j h) =
          (u g i * u h j) * P + (if i = j then (u g i * u h j) * (Q - P) else 0) := by
        by_cases hij : i = j
        · subst j
          rw [hdiag]
          simp only [if_true]
          change (u g i * u h i) * Q = _
          ring
        · rw [hpair i j hij]
          simp [hij, P]
      simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.sum_mul, ← Finset.mul_sum, hu, mul_zero, zero_mul, zero_add]
    have hexp (a : Fin n → G) : H g a * H h a =
        ∑ i, ∑ j, (u g i * u h j) * (Z a i g * Z a j h) := by
      unfold H
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = Ew (fun a => ∑ i, ∑ j, (u g i * u h j) * (Z a i g * Z a j h)) := by
        rw [show (fun a => H g a * H h a) = _ from funext hexp]
      _ = (∑ i, u g i * u h i) * (Q - P) := by
        simp only [hEsum, hcomm, hrow, Finset.sum_mul]
      _ = _ := by
        simp only [hcovDef]
        change _ = (if g = h then (size g : ℝ) * ((∑ i, u g i * u g i) / ((n : ℝ) - 1)) else 0) -
          ((size g : ℝ) * (size h : ℝ) / n) * ((∑ i, u g i * u h i) / ((n : ℝ) - 1))
        by_cases hh : g = h
        · subst h
          simp [P, Q]
          field_simp
          <;> ring
        · simp [P, Q, hh] <;> ring
  let K (g h : G) := c g * c h * atePopCov (x g) (x h)
  let L (g : G) := (c g ^ 2 / (size g : ℝ)) * atePopCov (x g) (x g)
  have hT (i : Fin n) : T i - μ T = ∑ g, c g * u g i := by
    have hm : μ T = ∑ g, c g * μ (x g) := by
      change (∑ i, ∑ g, c g * x g i) / (n : ℝ) = _
      rw [Finset.sum_comm]
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum]
      change (c g * ∑ i, x g i) * (n : ℝ)⁻¹ = c g * ((∑ i, x g i) / (n : ℝ))
      ring
    rw [hm]
    simp only [T, u, mul_sub, Finset.sum_sub_distrib]
  have hpop : atePopCov T T = ∑ g, ∑ h, K g h := by
    have hswap (F : Fin n → G → G → ℝ) : (∑ i, ∑ g, ∑ h, F i g h) =
        ∑ g, ∑ h, ∑ i, F i g h := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      exact Finset.sum_comm
    rw [hcovDef]
    change (∑ i, (T i - μ T) * (T i - μ T)) / ((n : ℝ) - 1) = _
    simp only [hT]
    have hprod (i : Fin n) : (∑ g, c g * u g i) * (∑ h, c h * u h i) =
        ∑ g, ∑ h, (c g * u g i) * (c h * u h i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
    simp only [hprod]
    rw [hswap (fun i g h => (c g * u g i) * (c h * u h i)), div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    change _ = c g * c h * ((∑ i, u g i * u h i) / ((n : ℝ) - 1))
    have hprod' : (∑ i, c g * u g i * (c h * u h i)) =
        (c g * c h) * ∑ i, u g i * u h i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hprod']
    ring
  have hscaled (g h : G) : (b g * b h) * Ew (fun a => H g a * H h a) =
      (if g = h then L g else 0) - K g h / (n : ℝ) := by
    rw [hsecond]
    by_cases hh : g = h
    · subst h
      simp only [if_true, b, L, K]
      field_simp [hm0 g]
      <;> ring
    · simp only [hh, if_false, b, K]
      field_simp [hm0 g, hm0 h]
      <;> ring
  have hsq (a : Fin n → G) : (∑ g, b g * H g a) ^ 2 =
      ∑ g, ∑ h, (b g * b h) * (H g a * H h a) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  calc
    _ = Ew (fun a => (∑ g, b g * H g a) ^ 2) := by
      change (∑ a, w a * (D a - Ew D) ^ 2) = ∑ a, w a * (∑ g, b g * H g a) ^ 2
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : ∀ g, (ATETrial.assigned a g).card = size g
      · rw [hcenter a ha]
      · simp [hwZero a ha]
    _ = ∑ g, ∑ h, ((if g = h then L g else 0) - K g h / (n : ℝ)) := by
      simp only [hsq, hEsumG, hcomm, hscaled]
    _ = (∑ g, L g) - atePopCov T T / (n : ℝ) := by
      have hL (g : G) : (∑ h : G, if g = h then L g else 0) = L g := by
        simpa only [Finset.mem_univ, if_true] using
          (Finset.sum_ite_eq Finset.univ g (fun _ : G => L g))
      rw [hpop]
      simp only [Finset.sum_sub_distrib, hL, div_eq_mul_inv, Finset.sum_mul]
  /- @proof-region region.target-node.session.8592806e5e377af2 end -/

end Statlib.Imported

