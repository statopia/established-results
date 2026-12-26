import HighOrderLocal

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

noncomputable def highFloorNat (d K : ℕ) (x : E d) (i : Fin d) : ℕ :=
  Int.toNat ⌊(K : ℝ) * x.ofLp i⌋

lemma highPsi_coord_floor_or_succ (d K : ℕ) {τ : GridNode d K} {x : E d}
    (hK : 0 < K) (hx : x ∈ cube d) (hpos : 0 < Psi d K τ x) (i : Fin d) :
    (τ i : ℕ) = highFloorNat d K x i ∨
      (τ i : ℕ) = highFloorNat d K x i + 1 := by
  classical
  let r : ℝ := (K : ℝ) * x.ofLp i
  let z : ℤ := ⌊r⌋
  let q : ℕ := highFloorNat d K x i
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg (by positivity) (hx i).1
  have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hr0
  have hqz : (q : ℤ) = z := Int.toNat_of_nonneg hz0
  have hqr : (q : ℝ) ≤ r := by
    have h := Int.floor_le r
    have hcast : (q : ℝ) = ((⌊r⌋ : ℤ) : ℝ) := by
      have hqz' : (q : ℤ) = ⌊r⌋ := by simpa [z] using hqz
      exact_mod_cast hqz'
    rw [hcast]
    exact h
  have hrq1 : r < (q : ℝ) + 1 := by
    have h := Int.lt_floor_add_one r
    have hcast : (q : ℝ) = ((⌊r⌋ : ℤ) : ℝ) := by
      have hqz' : (q : ℤ) = ⌊r⌋ := by simpa [z] using hqz
      exact_mod_cast hqz'
    rwa [hcast]
  have hcoord := Psi_pos_abs_lt hpos i
  change |r - (τ i : ℝ)| < 1 at hcoord
  have hlow : r - (τ i : ℝ) < 1 := (abs_lt.mp hcoord).2
  have hhigh : -1 < r - (τ i : ℝ) := (abs_lt.mp hcoord).1
  have ht_lt_q2 : (τ i : ℝ) < (q : ℝ) + 2 := by
    linarith
  have hq_lt_t1 : (q : ℝ) < (τ i : ℝ) + 1 := by
    linarith
  have htz : (τ i : ℤ) < (q : ℤ) + 2 := by exact_mod_cast ht_lt_q2
  have hqzlt : (q : ℤ) < (τ i : ℤ) + 1 := by exact_mod_cast hq_lt_t1
  have hle1 : (τ i : ℕ) ≤ q + 1 := by omega
  have hle2 : q ≤ (τ i : ℕ) := by omega
  omega

noncomputable def highSupportBit (d K : ℕ) (x : E d) (i : Fin d)
    (τ : GridNode d K) : Bool :=
  decide ((τ i : ℕ) = highFloorNat d K x i)

lemma highSupportBit_injective_on_support (d K : ℕ)
    {x : E d} (hK : 0 < K) (hx : x ∈ cube d) :
    Function.Injective
      (fun s : {τ : GridNode d K // 0 < Psi d K τ x} =>
        fun i : Fin d => highSupportBit d K x i s.1) := by
  classical
  intro s₁ s₂ hbits
  apply Subtype.ext
  funext i
  apply Fin.ext
  let q := highFloorNat d K x i
  have h1 := highPsi_coord_floor_or_succ d K hK hx s₁.2 i
  have h2 := highPsi_coord_floor_or_succ d K hK hx s₂.2 i
  have hb : decide ((s₁.1 i : ℕ) = q) = decide ((s₂.1 i : ℕ) = q) := by
    simpa [highSupportBit, q] using congrFun hbits i
  by_cases heq1 : (s₁.1 i : ℕ) = q
  · have hb2 : decide ((s₂.1 i : ℕ) = q) = true := by simpa [heq1] using hb
    have heq2 : (s₂.1 i : ℕ) = q := of_decide_eq_true hb2
    exact heq1.trans heq2.symm
  · have heq1' : (s₁.1 i : ℕ) = q + 1 := h1.resolve_left heq1
    have hb2 : decide ((s₂.1 i : ℕ) = q) = false := by simpa [heq1] using hb
    have hne2 : (s₂.1 i : ℕ) ≠ q := of_decide_eq_false hb2
    have heq2' : (s₂.1 i : ℕ) = q + 1 := h2.resolve_left hne2
    exact heq1'.trans heq2'.symm

lemma highPsi_support_card_le (d K : ℕ) (hK : 0 < K) {x : E d}
    (hx : x ∈ cube d) :
    (Finset.univ.filter (fun τ : GridNode d K => 0 < Psi d K τ x)).card ≤ 2 ^ d := by
  classical
  let P : GridNode d K → Prop := fun τ => 0 < Psi d K τ x
  have hcardSub := Fintype.card_le_of_injective
    (fun s : {τ : GridNode d K // P τ} =>
      fun i : Fin d => highSupportBit d K x i s.1)
    (highSupportBit_injective_on_support d K hK hx)
  have hcardFun : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  have hcard : Fintype.card {τ : GridNode d K // P τ} ≤ 2 ^ d := by
    simpa [hcardFun] using hcardSub
  have hfilter : (Finset.univ.filter P).card = Fintype.card {τ : GridNode d K // P τ} := by
    simpa [P] using (Fintype.card_subtype P).symm
  rw [hfilter]
  exact hcard

noncomputable def highCoeff (d K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (τ : GridNode d K) : ℝ :=
  gridDeriv α f (gridPoint d K τ) / (multiFactorial α : ℝ)

lemma multiFactorial_pos (α : MultiIndex d) : 0 < multiFactorial α := by
  unfold multiFactorial
  exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)

lemma highCoeff_abs_le_one {d : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (K : ℕ) (hK : 0 < K) (α : MultiIndex d)
    (τ : GridNode d K) (hord : multiOrder α ≤ holderOrder s) :
    |highCoeff d K α f τ| ≤ 1 := by
  classical
  let y := gridPoint d K τ
  have hy : y ∈ cube d := gridPoint_mem_cube hK τ
  have hderiv : |partialDerivWithin (repeatIndex α) f y| ≤ 1 := by
    simpa using hf.2.2.1 (multiOrder α) hord (repeatIndex α) y hy
  have hfact_nat : 0 < multiFactorial α := multiFactorial_pos α
  have hfact : (0 : ℝ) < (multiFactorial α : ℝ) := by exact_mod_cast hfact_nat
  have hfact1 : (1 : ℝ) ≤ (multiFactorial α : ℝ) := by exact_mod_cast hfact_nat
  unfold highCoeff gridDeriv
  rw [abs_div, abs_of_pos hfact]
  have h1 : |partialDerivWithin (repeatIndex α) f y| / (multiFactorial α : ℝ) ≤
      1 / (multiFactorial α : ℝ) :=
    div_le_div_of_nonneg_right hderiv (le_of_lt hfact)
  have h2 : 1 / (multiFactorial α : ℝ) ≤ 1 := by
    rw [div_le_one hfact]
    exact hfact1
  exact h1.trans h2

end LipschitzNN
