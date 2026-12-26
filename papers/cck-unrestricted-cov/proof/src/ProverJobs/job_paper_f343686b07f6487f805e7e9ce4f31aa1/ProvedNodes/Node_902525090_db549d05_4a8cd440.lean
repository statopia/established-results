import Statlib.StatFoundation.Vocabulary.EmpiricalProcess
import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem signed_square_contraction_db549d05 : ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (eta : ℝ) (heta : 0 ≤ eta) (z : Matrix (Fin m) (Fin n) ℝ)
    (hz : ∀ (alpha : Fin m) (i : Fin n), |z alpha i| ≤ eta),
    let P : Measure (Fin n → Bool) := (PMF.uniformOfFintype (Fin n → Bool)).toMeasure
    let eps : (Fin n → Bool) → Fin n → ℝ :=
      fun signs i => Statlib.StatFoundation.Vocabulary.rademacherSign (signs i)
    (∫ signs, (⨆ alpha : Fin m, |∑ i : Fin n, eps signs i * (z alpha i) ^ 2|) ∂P) ≤
      4 * eta * (∫ signs, (⨆ alpha : Fin m, |∑ i : Fin n, eps signs i * z alpha i|) ∂P) := by
  /- @proof-region region.target-node.session.9d16a4f98c8741fd begin -/
  classical
  intro n m hn hm eta heta z hz P eps
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let M : (Option (Fin m) → ℝ) → ℝ := fun f => ⨆ r, f r
  have leM (f : Option (Fin m) → ℝ) (r : Option (Fin m)) : f r ≤ M f :=
    le_ciSup (Finite.bddAbove_range f) r
  have Mle (f : Option (Fin m) → ℝ) (c : ℝ) (h : ∀ r, f r ≤ c) : M f ≤ c :=
    ciSup_le h
  have attain (f : Option (Fin m) → ℝ) : ∃ r, M f = f r := by
    obtain ⟨r, hr⟩ := Finite.exists_max f
    exact ⟨r, le_antisymm (Mle f _ hr) (leM f r)⟩
  let w : Option (Fin m) → Fin n → ℝ := fun r i => r.elim 0 (fun a => z a i)
  have hw (r : Option (Fin m)) (i : Fin n) : |w r i| ≤ eta := by
    cases r with
    | none => simpa [w] using heta
    | some a => exact hz a i
  have pair (a x : Option (Fin m) → ℝ) (hx : ∀ r, |x r| ≤ eta) :
      M (fun r => a r + (x r)^2) + M (fun r => a r - (x r)^2) ≤
      M (fun r => a r + (2 * eta) * x r) + M (fun r => a r - (2 * eta) * x r) := by
    obtain ⟨j, hj⟩ := attain (fun r => a r + (x r)^2)
    obtain ⟨k, hk⟩ := attain (fun r => a r - (x r)^2)
    rw [hj, hk]
    have hjb := abs_le.mp (hx j)
    have hkb := abs_le.mp (hx k)
    rcases le_total (x j) (x k) with h | h
    · have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * eta + (x j + x k) by linarith [hjb.1, hkb.1])
      have hl := leM (fun r => a r + (2 * eta) * x r) k
      have hr := leM (fun r => a r - (2 * eta) * x r) j
      nlinarith only [hp, hl, hr]
    · have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * eta - (x j + x k) by linarith [hjb.2, hkb.2])
      have hl := leM (fun r => a r + (2 * eta) * x r) j
      have hr := leM (fun r => a r - (2 * eta) * x r) k
      nlinarith only [hp, hl, hr]
  have eps_neg (b : Bool) : Statlib.StatFoundation.Vocabulary.rademacherSign (!b) =
      -Statlib.StatFoundation.Vocabulary.rademacherSign b := by
    cases b <;> norm_num [Statlib.StatFoundation.Vocabulary.rademacherSign]
  have eps_cases (s : Fin n → Bool) (i : Fin n) : eps s i = 1 ∨ eps s i = -1 := by
    dsimp [eps]
    cases s i <;> norm_num [Statlib.StatFoundation.Vocabulary.rademacherSign]
  let Cube := Fin n → Bool
  let flip (i : Fin n) : Cube ≃ Cube :=
    { toFun := fun s j => if j = i then !(s j) else s j
      invFun := fun s j => if j = i then !(s j) else s j
      left_inv := by intro s; funext j; by_cases h : j = i <;> simp [h, Bool.not_not]
      right_inv := by intro s; funext j; by_cases h : j = i <;> simp [h, Bool.not_not] }
  have at_flip (s : Cube) (i : Fin n) : eps (flip i s) i = -(eps s i) := by
    change Statlib.StatFoundation.Vocabulary.rademacherSign (if i = i then !(s i) else s i) = _
    simpa only [if_pos rfl] using eps_neg (s i)
  have off_flip (s : Cube) (i j : Fin n) (h : j ≠ i) : eps (flip i s) j = eps s j := by
    change Statlib.StatFoundation.Vocabulary.rademacherSign (if j = i then !(s j) else s j) = _
    rw [if_neg h]
  let coeff (S : Finset (Fin n)) (r : Option (Fin m)) (i : Fin n) : ℝ :=
    if i ∈ S then (2 * eta) * w r i else (w r i)^2
  let T (S : Finset (Fin n)) (s : Cube) (r : Option (Fin m)) : ℝ :=
    ∑ i, eps s i * coeff S r i
  let F (S : Finset (Fin n)) (s : Cube) : ℝ := M (T S s)
  have step (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
      (∑ s : Cube, F S s) ≤ ∑ s : Cube, F (insert i S) s := by
    have hp (s : Cube) : F S s + F S (flip i s) ≤
        F (insert i S) s + F (insert i S) (flip i s) := by
      let a (r : Option (Fin m)) := ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, eps s j * coeff S r j
      have split (U : Finset (Fin n)) (q : Cube) (hq : ∀ j, j ≠ i → eps q j = eps s j)
          (hU : ∀ j, j ≠ i → (j ∈ U ↔ j ∈ S)) :
          T U q = fun r => a r + eps q i * coeff U r i := by
        funext r
        change (∑ j, eps q j * coeff U r j) = _
        rw [← Finset.sum_erase_add Finset.univ (fun j => eps q j * coeff U r j) (Finset.mem_univ i)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        rw [hq j hji]
        simp only [coeff, hU j hji]
      have hs := split S s (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      have hf := split S (flip i s) (fun j h => off_flip s i j h) (fun _ _ => Iff.rfl)
      have hins : ∀ j, j ≠ i → (j ∈ insert i S ↔ j ∈ S) := by
        intro j hj
        simp [Finset.mem_insert, hj]
      have hs' := split (insert i S) s (fun _ _ => rfl) hins
      have hf' := split (insert i S) (flip i s) (fun j h => off_flip s i j h) hins
      have hc := pair a (fun r => w r i) (fun r => hw r i)
      change M (T S s) + M (T S (flip i s)) ≤ M (T (insert i S) s) + M (T (insert i S) (flip i s))
      rw [hs, hf, hs', hf', at_flip]
      rcases eps_cases s i with he | he
      · simpa [he, coeff, hi, sub_eq_add_neg] using hc
      · simpa [he, coeff, hi, sub_eq_add_neg, add_comm] using hc
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Cube)) (fun s _ => hp s)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp (flip i) (F S),
      Equiv.sum_comp (flip i) (F (insert i S))] at hsum
    linarith only [hsum]
  have iter (S : Finset (Fin n)) : (∑ s : Cube, F ∅ s) ≤ ∑ s : Cube, F S s := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert i S hi ih => exact ih.trans (step S i hi)
  let rev : Cube ≃ Cube :=
    { toFun := fun s i => !(s i)
      invFun := fun s i => !(s i)
      left_inv := by intro s; funext i; exact Bool.not_not (s i)
      right_inv := by intro s; funext i; exact Bool.not_not (s i) }
  have trev (S : Finset (Fin n)) (s : Cube) (r : Option (Fin m)) :
      T S (rev s) r = -(T S s r) := by
    change (∑ i, Statlib.StatFoundation.Vocabulary.rademacherSign (!(s i)) * coeff S r i) =
      -(∑ i, eps s i * coeff S r i)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [eps_neg, neg_mul])
  have tnone (S : Finset (Fin n)) (s : Cube) : T S s none = 0 := by
    dsimp [T, coeff, w]
    simp
  have Fnonneg (S : Finset (Fin n)) (s : Cube) : 0 ≤ F S s := by
    simpa only [tnone] using leM (T S s) none
  let A (s : Cube) : ℝ := ⨆ r : Fin m, |∑ i, eps s i * (z r i)^2|
  let B (s : Cube) : ℝ := ⨆ r : Fin m, |∑ i, eps s i * z r i|
  have abnd (s : Cube) : A s ≤ F ∅ s + F ∅ (rev s) := by
    apply ciSup_le
    intro r
    have hT (q : Cube) : T ∅ q (some r) = ∑ i, eps q i * (z r i)^2 := by
      simp [T, coeff, w]
    rw [← hT s]
    have hp : T ∅ s (some r) ≤ F ∅ s := leM (T ∅ s) (some r)
    have hq : -T ∅ s (some r) ≤ F ∅ (rev s) := by
      rw [← trev]
      exact leM (T ∅ (rev s)) (some r)
    exact abs_le.mpr ⟨by linarith [Fnonneg ∅ s], by linarith [Fnonneg ∅ (rev s)]⟩
  have bbnd (s : Cube) : F Finset.univ s ≤ (2 * eta) * B s := by
    have b_le (r : Fin m) : |∑ i, eps s i * z r i| ≤ B s :=
      le_ciSup (Finite.bddAbove_range (fun r : Fin m => |∑ i, eps s i * z r i|)) r
    have h2 : 0 ≤ 2 * eta := by linarith
    apply Mle
    intro r
    cases r with
    | none =>
      rw [tnone]
      exact mul_nonneg h2 ((abs_nonneg _).trans (b_le ⟨0, hm⟩))
    | some r =>
      have hT : T Finset.univ s (some r) = (2 * eta) * ∑ i, eps s i * z r i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [coeff, w]
        ring
      rw [hT]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b_le r)) h2
  have ha : (∑ s : Cube, A s) ≤ 2 * ∑ s : Cube, F ∅ s := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset Cube)) (fun s _ => abnd s)
    rw [Finset.sum_add_distrib, Equiv.sum_comp rev (F ∅)] at h
    linarith only [h]
  have hb : (∑ s : Cube, F Finset.univ s) ≤ (2 * eta) * ∑ s : Cube, B s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun s _ => bbnd s)
  have hsums : (∑ s : Cube, A s) ≤ (4 * eta) * ∑ s : Cube, B s := calc
    _ ≤ 2 * ∑ s : Cube, F ∅ s := ha
    _ ≤ 2 * ((2 * eta) * ∑ s : Cube, B s) := by
      exact mul_le_mul_of_nonneg_left ((iter Finset.univ).trans hb) (by norm_num)
    _ = _ := by ring
  let c : ℝ := (((Fintype.card Cube : ℕ) : ENNReal)⁻¹).toReal
  have avg (f : Cube → ℝ) : (∫ s, f s ∂P) = c * ∑ s : Cube, f s := by
    change (∫ s, f s ∂(PMF.uniformOfFintype Cube).toMeasure) = _
    rw [PMF.integral_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [PMF.uniformOfFintype_apply]
    rfl
  change (∫ s, A s ∂P) ≤ (4 * eta) * (∫ s, B s ∂P)
  rw [avg, avg]
  calc
    _ ≤ c * ((4 * eta) * ∑ s : Cube, B s) := mul_le_mul_of_nonneg_left hsums ENNReal.toReal_nonneg
    _ = _ := by ring
  /- @proof-region region.target-node.session.9d16a4f98c8741fd end -/

end Statlib.Imported

