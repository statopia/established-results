import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Vocabulary
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Base

open scoped BigOperators
open MeasureTheory
open Statlib.Imported
open Statlib.Imported.MaskedTent
open Statlib.Imported.MaskedTent.ReLUNet
open MaskedTent

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Statlib.Imported
open MaskedTent

set_option autoImplicit false in
theorem signed_max_block_8188482a : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ (V : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ)
      (R : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ),
      (∀ (u v : ℝ) (w : Fin d → ℝ), (∀ k : Fin d, 0 ≤ w k) →
        R.mulVec (fun i : Fin (d + 4) => relu (V.mulVec (Fin.cons u (Fin.cons v w)) i)) =
          Fin.cons (max u v) w) ∧
      (∀ I : Finset (Fin (d + 4)),
        (∀ i j : Fin (d + 4), i ∈ I → j ∈ I → i ≠ j → V i ≠ -V j) →
        (∀ xi : Fin (d + 2) → ℝ,
          (∑ i ∈ I, (V.mulVec xi i) ^ 2) ≤ ∑ j : Fin (d + 2), xi j ^ 2) ∧
        (∀ eta : Fin (d + 4) → ℝ, (∀ j : Fin (d + 4), j ∉ I → eta j = 0) →
          (∑ i : Fin (d + 1), (R.mulVec eta i) ^ 2) ≤ ∑ j : Fin (d + 4), eta j ^ 2)) := by
  /- @proof-region region.target-node.session.4750f21caf822158 begin -/
  intro d hd
  classical
  let c : ℝ := Real.sqrt (1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  let p : Fin (d + 2) → ℝ := Fin.cons c (Fin.cons c (fun _ => 0))
  let q : Fin (d + 2) → ℝ := Fin.cons c (Fin.cons (-c) (fun _ => 0))
  let δ {n : ℕ} (k j : Fin n) : ℝ := if j = k then 1 else 0
  let V : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ :=
    Matrix.of (Fin.cons p (Fin.cons (-p) (Fin.cons q (Fin.cons (-q)
      (fun k : Fin d => δ k.succ.succ)))))
  let r : Fin (d + 4) → ℝ := Fin.cons c (Fin.cons (-c) (Fin.cons c (Fin.cons c (fun _ => 0))))
  let R : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ :=
    Matrix.of (Fin.cons r (fun k : Fin d => δ k.succ.succ.succ.succ))
  let j₁ : Fin (d + 4) := (0 : Fin (d + 3)).succ
  let j₂ : Fin (d + 4) := (0 : Fin (d + 2)).succ.succ
  let j₃ : Fin (d + 4) := (0 : Fin (d + 1)).succ.succ.succ
  have hδ {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
      dotProduct (δ k) x = x k := by
    simp [dotProduct, δ, ite_mul, Finset.sum_ite_eq']
  have hVp : V 0 = p := rfl
  have hVnp : V j₁ = -p := rfl
  have hVq : V j₂ = q := rfl
  have hVnq : V j₃ = -q := rfl
  have hp (x : Fin (d+2) → ℝ) : V.mulVec x 0 = c * (x 0 + x (0 : Fin (d+1)).succ) := by
    simp [Matrix.mulVec, hVp, dotProduct, p, Fin.sum_univ_succ]
    ring
  have hnp (x : Fin (d+2) → ℝ) : V.mulVec x j₁ = -(c * (x 0 + x (0 : Fin (d+1)).succ)) := by
    simp [Matrix.mulVec, hVnp, dotProduct, p, Fin.sum_univ_succ]
    ring
  have hq (x : Fin (d+2) → ℝ) : V.mulVec x j₂ = c * (x 0 - x (0 : Fin (d+1)).succ) := by
    simp [Matrix.mulVec, hVq, dotProduct, q, Fin.sum_univ_succ]
    ring
  have hnq (x : Fin (d+2) → ℝ) : V.mulVec x j₃ = -(c * (x 0 - x (0 : Fin (d+1)).succ)) := by
    simp [Matrix.mulVec, hVnq, dotProduct, q, Fin.sum_univ_succ]
    ring
  have hVcopy (x : Fin (d+2) → ℝ) (k : Fin d) :
      V.mulVec x k.succ.succ.succ.succ = x k.succ.succ := by
    have he : V k.succ.succ.succ.succ = δ k.succ.succ := by
      funext j
      simp only [V, Matrix.of_apply, Fin.cons_succ]
    change dotProduct (V _) x = _
    rw [he, hδ]
  have hR0 (y : Fin (d+4) → ℝ) :
      R.mulVec y 0 = c * (y 0 - y j₁ + y j₂ + y j₃) := by
    have he : R 0 = r := rfl
    simp [Matrix.mulVec, he, dotProduct, r, j₁, j₂, j₃, Fin.sum_univ_succ]
    ring
  have hRcopy (y : Fin (d+4) → ℝ) (k : Fin d) :
      R.mulVec y k.succ = y k.succ.succ.succ.succ := by
    have he : R k.succ = δ k.succ.succ.succ.succ := by
      funext j
      simp only [R, Matrix.of_apply, Fin.cons_succ]
    change dotProduct (R _) y = _
    rw [he, hδ]
  refine ⟨V, R, ?_, ?_⟩
  · intro u v w hw
    let x : Fin (d + 2) → ℝ := Fin.cons u (Fin.cons v w)
    have hsub (s : ℝ) : relu s - relu (-s) = s := by
      by_cases hs : 0 ≤ s
      · rw [relu, relu, max_eq_left hs, max_eq_right (by linarith : -s ≤ 0)]
        ring
      · rw [relu, relu, max_eq_right (by linarith : s ≤ 0), max_eq_left (by linarith : 0 ≤ -s)]
        ring
    have hadd : relu (c * (u - v)) + relu (-(c * (u - v))) =
        if v ≤ u then c * (u - v) else -(c * (u - v)) := by
      by_cases huv : v ≤ u
      · have hh : 0 ≤ c * (u - v) := mul_nonneg hc0 (by linarith)
        simp [huv, relu, max_eq_left hh, max_eq_right (by linarith : -(c * (u - v)) ≤ 0)]
      · have hh : c * (u - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
        simp [huv, relu, max_eq_right hh, max_eq_left (by linarith : 0 ≤ -(c * (u - v)))]
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change R.mulVec (fun j => relu (V.mulVec x j)) 0 = max u v
      rw [hR0, hp, hnp, hq, hnq]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      rw [show ∀ a b s t : ℝ, a - b + s + t = (a - b) + (s + t) by intros; ring,
        hsub, hadd]
      by_cases huv : v ≤ u
      · rw [if_pos huv, max_eq_left huv]
        calc
          _ = 2 * c ^ 2 * u := by ring
          _ = u := by rw [hc]; ring
      · rw [if_neg huv, max_eq_right (by linarith : u ≤ v)]
        calc
          _ = 2 * c ^ 2 * v := by ring
          _ = v := by rw [hc]; ring
    · change R.mulVec (fun j => relu (V.mulVec x j)) k.succ = w k
      rw [hRcopy, hVcopy]
      exact max_eq_left (hw k)
  · intro I hI
    have h01 : ¬ (0 ∈ I ∧ j₁ ∈ I) := by
      rintro ⟨h0, h1⟩
      have hne : (0 : Fin (d + 4)) ≠ j₁ := by
        intro he
        have hv := congrArg Fin.val he
        change (0 : ℕ) = 1 at hv
        omega
      apply hI 0 j₁ h0 h1 hne
      rw [hVp, hVnp, neg_neg]
    have h23 : ¬ (j₂ ∈ I ∧ j₃ ∈ I) := by
      rintro ⟨h2, h3⟩
      have hne : j₂ ≠ j₃ := by
        intro he
        have hv := congrArg Fin.val he
        change (2 : ℕ) = 3 at hv
        omega
      apply hI j₂ j₃ h2 h3 hne
      rw [hVq, hVnq, neg_neg]
    have hsum4 (f : Fin (d + 4) → ℝ) :
        (∑ i, f i) = f 0 + (f j₁ + (f j₂ + (f j₃ + ∑ k : Fin d, f k.succ.succ.succ.succ))) := by
      simp only [Fin.sum_univ_succ, j₁, j₂, j₃]
    constructor
    · intro x
      let a : ℝ := c * (x 0 + x (0 : Fin (d+1)).succ)
      let b : ℝ := c * (x 0 - x (0 : Fin (d+1)).succ)
      have hab : a ^ 2 + b ^ 2 = x 0 ^ 2 + x (0 : Fin (d+1)).succ ^ 2 := by
        calc
          _ = (2 * c ^ 2) * (x 0 ^ 2 + x (0 : Fin (d+1)).succ ^ 2) := by dsimp [a, b]; ring
          _ = _ := by rw [hc]; ring
      have hpair (i j : Fin (d+4)) (hij : ¬ (i ∈ I ∧ j ∈ I)) (s : ℝ)
          (hi : V.mulVec x i = s) (hj : V.mulVec x j = -s) :
          (if i ∈ I then (V.mulVec x i)^2 else 0) +
            (if j ∈ I then (V.mulVec x j)^2 else 0) ≤ s^2 := by
        rw [hi, hj]
        by_cases hmi : i ∈ I
        · have hmj : j ∉ I := fun h => hij ⟨hmi, h⟩
          simp [hmi, hmj]
        · by_cases hmj : j ∈ I
          · simp [hmi, hmj]
          · simpa [hmi, hmj] using sq_nonneg s
      have htail : (∑ k : Fin d, if k.succ.succ.succ.succ ∈ I then
          (V.mulVec x k.succ.succ.succ.succ)^2 else 0) ≤ ∑ k : Fin d, x k.succ.succ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [hVcopy]
        split
        · rfl
        · exact sq_nonneg _
      have hfilter : Finset.univ.filter (fun i => i ∈ I) = I := by
        ext i
        simp
      rw [← hfilter, Finset.sum_filter, hsum4, Fin.sum_univ_succ, Fin.sum_univ_succ]
      linarith only [hpair 0 j₁ h01 a (hp x) (hnp x),
        hpair j₂ j₃ h23 b (hq x) (hnq x), htail, hab]
    · intro y hy
      have hvanish (i j : Fin (d+4)) (hij : ¬ (i ∈ I ∧ j ∈ I)) : y i = 0 ∨ y j = 0 := by
        by_cases hi : i ∈ I
        · exact Or.inr (hy j (fun hj => hij ⟨hi, hj⟩))
        · exact Or.inl (hy i hi)
      have ha : (y 0 - y j₁)^2 = y 0 ^ 2 + y j₁ ^ 2 := by
        rcases hvanish 0 j₁ h01 with h | h <;> rw [h] <;> ring
      have hb : (y j₂ + y j₃)^2 = y j₂ ^ 2 + y j₃ ^ 2 := by
        rcases hvanish j₂ j₃ h23 with h | h <;> rw [h] <;> ring
      have hquad (a b : ℝ) : (c * (a + b))^2 ≤ a^2 + b^2 := by
        calc
          _ = c^2 * (a + b)^2 := by ring
          _ ≤ _ := by rw [hc]; nlinarith [sq_nonneg (a - b)]
      have hhead : (R.mulVec y 0)^2 ≤ y 0 ^ 2 + y j₁ ^ 2 + y j₂ ^ 2 + y j₃ ^ 2 := by
        rw [hR0, add_assoc (y 0 - y j₁)]
        calc
          _ ≤ (y 0 - y j₁)^2 + (y j₂ + y j₃)^2 := hquad _ _
          _ = _ := by rw [ha, hb]; ring
      rw [Fin.sum_univ_succ, hsum4]
      simp only [hRcopy]
      linarith only [hhead]
  /- @proof-region region.target-node.session.4750f21caf822158 end -/

end Statlib.Imported

end
