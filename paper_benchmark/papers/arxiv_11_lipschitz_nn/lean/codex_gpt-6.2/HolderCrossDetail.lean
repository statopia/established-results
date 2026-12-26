import SignedCrossDetail
import DetailEnvelope
import ApproximationClass

open WithLp Set
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

def fullGrid {n : ℕ} (K₁ : ℕ) (K : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) K₁ K

noncomputable def crossMesh {n : ℕ} (K₁ : ℕ) (K : Fin n → ℕ) : Fin (n+1) → ℝ :=
  fun i => 1 / ((fullGrid K₁ K i : ℕ) : ℝ)

def fullCell {n K₁ : ℕ} (j : Fin K₁) (a : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) j.val a

noncomputable def crossDetailCoefficient {n K₁ : ℕ} (K : Fin n → ℕ) (f : Point (n+1) → ℝ)
    (a : Fin n → ℕ) (j : Fin K₁) : ℝ :=
  if ∀ i, a i < K i then
    let center := toLp 2 fun i : Fin (n+1) => ((fullCell j a i : ℝ) + 1/2) * crossMesh K₁ K i
    mixedDifference (crossMesh K₁ K) f (List.ofFn fun i : Fin (n+1) => i) center
  else 0

theorem crossDetailCoefficient_le {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) {s ζ : ℝ} {f : Point (n+1) → ℝ}
    (hs : 0 < s) (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 1/2)
    (hmargin : ((n : ℝ)+1)*(1/2+ζ)+1 < s) (hf : HolderOnCube s 1 f)
    (a : Fin n → ℕ) (j : Fin K₁) :
    |crossDetailCoefficient K f a j| ≤ detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ := by
  let h := crossMesh K₁ K
  have hfK (i : Fin (n+1)) : 0 < fullGrid K₁ K i := Fin.cases hK₁ hK i
  have hh (i : Fin (n+1)) : 0 < h i := one_div_pos.mpr (by exact_mod_cast hfK i)
  unfold crossDetailCoefficient
  split
  · rename_i ha
    let p := toLp 2 fun i : Fin (n+1) => ((fullCell j a i : ℝ)+1/2)*h i
    have hrect (i : Fin (n+1)) : h i/2 ≤ p i ∧ p i + h i/2 ≤ 1 := by
      have hi : fullCell j a i < fullGrid K₁ K i := Fin.cases j.isLt ha i
      have hle : (fullCell j a i : ℝ)+1 ≤ fullGrid K₁ K i := by exact_mod_cast hi
      have hscaled := mul_le_mul_of_nonneg_right hle (hh i).le
      have hcancel : (fullGrid K₁ K i : ℝ) * h i = 1 := mul_one_div_cancel
        (by exact_mod_cast (hfK i).ne')
      change h i/2 ≤ ((fullCell j a i : ℝ)+1/2)*h i ∧ ((fullCell j a i : ℝ)+1/2)*h i + h i/2 ≤ 1
      refine ⟨?_, by linarith⟩
      have hnonneg : (0:ℝ) ≤ fullCell j a i := Nat.cast_nonneg _
      nlinarith [mul_nonneg hnonneg (hh i).le]
    have hp : p ∈ differenceRectangle h (List.ofFn fun i : Fin (n+1) => i) := by
      refine ⟨fun i => ?_, fun i _ => hrect i⟩
      exact ⟨by linarith [(hrect i).1, (hh i).le], by linarith [(hrect i).2, (hh i).le]⟩
    exact holder_mixedDetail_envelope (Nat.succ_pos n) hs hζ hζ'
      (by exact_mod_cast hmargin) hf hh hp
  · rw [abs_zero]
    exact (detailEnvelope_positive (Nat.succ_pos n) hh ζ).le

noncomputable def crossDetailBudget (n : ℕ) : ℝ :=
  let E := max (((n:ℝ)+2)*((2:ℝ)^(n+1))^2) ((n:ℝ)/2)
  let k := Nat.clog 2 (n+1)
  2 * Real.exp ((2:ℝ)^n * ((3*Real.sqrt (2*Real.exp 1))^k *
    (Real.sqrt (n+1) * ((Real.sqrt 2)^(n+1) * Real.exp E)) * (1 + (n:ℝ)*(2*(2:ℝ)^(n+1)))))

theorem crossDetail_with_envelope {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (coeff : (Fin n → ℕ) → Fin K₁ → ℝ)
    (hcoeff : ∀ a j, |coeff a j| ≤ detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ)
    (m : ℕ) :
    let δ : ℝ := 1/K₁
    let h (i : Fin n) := 1/(K i : ℝ)
    let k := Nat.clog 2 (n+1)
    let W := max (4+2*n) (5+n)
    let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
    ∃ N : Network (1+n) 1,
      N.depth = 2^n * ((4+2*n) * (K₁ * ∏ i, K i) + k*(m+1) + 1) ∧
      N.width ≤ max 2 (2*W') ∧
      (N.ssnp : ℝ) ≤ crossDetailBudget n ∧
      ∀ (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n), x ∈ Icc 0 1 →
        (∀ i, z i ∈ Icc 0 1) → inOuterCell h (fun i => (a i).val) z →
        |N.scalar (Fin.append ![x] z) -
          (∑ j : Fin K₁, coeff (fun i => (a i).val) j * cellHat δ j.val x) *
            ∏ i, cellHat (h i) (a i).val (z i)| ≤
          2 * detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar (Fin.append ![x] z)| ≤ 2 * detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ := by
  let δ : ℝ := 1/K₁
  let h (i : Fin n) := 1/(K i : ℝ)
  let B := detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ
  let R : ℝ := B⁻¹ + ∑ i, 2 / (Real.sqrt (h i) * h i)
  let c (a : Fin n → ℕ) (j : Fin K₁) := 2/δ * coeff a j
  have hfK (i : Fin (n+1)) : 0 < fullGrid K₁ K i := Fin.cases hK₁ hK i
  have hh (i : Fin (n+1)) : 0 < crossMesh K₁ K i := one_div_pos.mpr (by exact_mod_cast hfK i)
  have hh' (i : Fin (n+1)) : crossMesh K₁ K i ≤ 1 := by
    apply div_le_one_of_le₀ (by exact_mod_cast hfK i)
    positivity
  have hδ : 0 < δ := hh 0
  have hB : 0 < B := detailEnvelope_positive (Nat.succ_pos n) hh ζ
  have hgeom (i : Fin n) : 0 ≤ 2 / (Real.sqrt (h i) * h i) :=
    div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (hh i.succ).le)
  have hR : 0 ≤ R := add_nonneg (inv_nonneg.mpr hB.le) (Finset.sum_nonneg fun i _ => hgeom i)
  have hv (i : Fin (n+1)) : |cellSignalNormalization h B i| ≤ R := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change |B⁻¹| ≤ R
      rw [abs_of_nonneg (inv_nonneg.mpr hB.le)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hgeom i)
    · change |2/(Real.sqrt (h j)*h j)| ≤ R
      rw [abs_of_nonneg (hgeom j)]
      exact (Finset.single_le_sum (fun i _ => hgeom i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (inv_nonneg.mpr hB.le))
  have hc (a : Fin n → ℕ) (j : Fin K₁) : |c a j| * (δ/2) ≤ B := by
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/δ)]
    have he : 2/δ * |coeff a j| * (δ/2) =
        |coeff a j| := by field_simp [hδ.ne']
    rw [he]
    exact hcoeff a j
  have hm (j : Fin (n+1)) :
      (K₁ : ℝ) * (∏ i, (K i : ℝ)) * (B / crossMesh K₁ K j)^2 ≤ ((2:ℝ)^(n+1))^2 := by
    have he := detailEnvelope_energy (Nat.succ_pos n) hfK hζ j
    dsimp only at he
    rw [Fin.prod_univ_succ] at he
    exact he
  have hRbudget : B * R ≤ 1 + (n:ℝ)*(2*(2:ℝ)^(n+1)) := by
    dsimp only [R]
    rw [mul_add, mul_inv_cancel₀ hB.ne', Finset.mul_sum]
    apply add_le_add_right
    calc
      _ ≤ ∑ _ : Fin n, 2*(2:ℝ)^(n+1) :=
        Finset.sum_le_sum fun i _ => detailEnvelope_geometry (Nat.succ_pos n) hh hh' hζ i.succ
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨N, hNd, hNw, hNG, hNe⟩ := signedCrossDetail K hK hK₁ δ B hδ hB c hc m hR hv (hm 0)
    (fun j => hm j.succ)
  refine ⟨N, hNd, hNw, ?_, ?_⟩
  · apply hNG.trans
    unfold crossDetailBudget
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans ?_ (mul_le_mul_of_nonneg_left hRbudget (by positivity))
    apply le_of_eq
    ring
  · intro a x z hx hz hcell
    have he := hNe a x z hx hz hcell
    have hsum :
        (∑ j : Fin K₁, c (fun i => (a i).val) j * tent (((j.val : ℝ)+1/2)*δ) δ x) =
          ∑ j : Fin K₁, coeff (fun i => (a i).val) j * cellHat δ j.val x := by
      apply Finset.sum_congr rfl
      intro j _
      unfold c cellHat
      ring
    simpa only [hsum] using he

theorem holderCrossDetail_ssnn {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) {s ζ : ℝ} {f : Point (n+1) → ℝ}
    (hs : 0 < s) (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 1/2)
    (hmargin : ((n:ℝ)+1)*(1/2+ζ)+1 < s) (hf : HolderOnCube s 1 f)
    (m : ℕ) :
    let δ : ℝ := 1/K₁
    let h (i : Fin n) := 1/(K i : ℝ)
    let k := Nat.clog 2 (n+1)
    let W := max (4+2*n) (5+n)
    let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
    ∃ N : Network (1+n) 1,
      N.depth = 2^n * ((4+2*n) * (K₁ * ∏ i, K i) + k*(m+1) + 1) ∧
      N.width ≤ max 2 (2*W') ∧
      (N.ssnp : ℝ) ≤ crossDetailBudget n ∧
      ∀ (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n), x ∈ Icc 0 1 →
        (∀ i, z i ∈ Icc 0 1) → inOuterCell h (fun i => (a i).val) z →
        |N.scalar (Fin.append ![x] z) -
          (∑ j : Fin K₁, crossDetailCoefficient K f (fun i => (a i).val) j * cellHat δ j.val x) *
            ∏ i, cellHat (h i) (a i).val (z i)| ≤
          2 * detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar (Fin.append ![x] z)| ≤ 2 * detailEnvelope (Nat.succ_pos n) (crossMesh K₁ K) ζ := by
  exact crossDetail_with_envelope K hK₁ hK hζ (crossDetailCoefficient K f)
    (crossDetailCoefficient_le K hK₁ hK hs hζ hζ' hmargin hf) m

theorem scaledHolderCrossDetail_ssnn {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) {s ζ κ : ℝ} {f : Point (n+1) → ℝ}
    (hs : 0 < s) (hκ : 0 ≤ κ) (hκζ : κ ≤ ζ) (hζ' : ζ ≤ 1/2)
    (hmargin : ((n:ℝ)+1)*(1/2+ζ)+1 < s) (hf : HolderOnCube s 1 f)
    (m : ℕ) :
    let δ : ℝ := 1/K₁
    let h (i : Fin n) := 1/(K i : ℝ)
    let k := Nat.clog 2 (n+1)
    let W := max (4+2*n) (5+n)
    let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
    let a₀ := crossDetailScale (crossMesh K₁ K) κ
    ∃ N : Network (1+n) 1,
      N.depth = 2^n * ((4+2*n) * (K₁ * ∏ i, K i) + k*(m+1) + 1) ∧
      N.width ≤ max 2 (2*W') ∧
      (N.ssnp : ℝ) ≤ a₀ * crossDetailBudget n ∧
      ∀ (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n), x ∈ Icc 0 1 →
        (∀ i, z i ∈ Icc 0 1) → inOuterCell h (fun i => (a i).val) z →
        |N.scalar (Fin.append ![x] z) -
          (∑ j : Fin K₁, crossDetailCoefficient K f (fun i => (a i).val) j * cellHat δ j.val x) *
            ∏ i, cellHat (h i) (a i).val (z i)| ≤
          a₀ * (2:ℝ)^(n+2) * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar (Fin.append ![x] z)| ≤ a₀ * (2:ℝ)^(n+2) := by
  let h := crossMesh K₁ K
  let a₀ := crossDetailScale h κ
  have hfK (i : Fin (n+1)) : 0 < fullGrid K₁ K i := Fin.cases hK₁ hK i
  have hh (i : Fin (n+1)) : 0 < h i := one_div_pos.mpr (by exact_mod_cast hfK i)
  have hh' (i : Fin (n+1)) : h i ≤ 1 := by
    apply div_le_one_of_le₀ (by exact_mod_cast hfK i)
    positivity
  have ha₀ : 0 < a₀ := crossDetailScale_pos hh κ
  let coeff (a : Fin n → ℕ) (j : Fin K₁) := crossDetailCoefficient K f a j / a₀
  have hcoef (a : Fin n → ℕ) (j : Fin K₁) :
      |coeff a j| ≤ detailEnvelope (Nat.succ_pos n) h (ζ-κ) := by
    dsimp only [coeff]
    rw [abs_div, abs_of_pos ha₀]
    refine (div_le_div_of_nonneg_right
      (crossDetailCoefficient_le K hK₁ hK hs (hκ.trans hκζ) hζ' hmargin hf a j) ha₀.le).trans ?_
    exact detailEnvelope_div_scale (Nat.succ_pos n) hh ζ κ
  obtain ⟨A, hAd, hAw, hAg, hAe⟩ := crossDetail_with_envelope K hK₁ hK (sub_nonneg.mpr hκζ)
    coeff hcoef m
  let c : ℝ≥0 := ⟨a₀, ha₀.le⟩
  let N := scaleNetwork c A
  have hN := scaleNetwork_ssnn ⟨hAd, hAw, hAg⟩
    (Nat.le_trans (by decide : 1 ≤ 2) (le_max_left _ _)) c
  refine ⟨N, hN.1, hN.2.1, hN.2.2, ?_⟩
  intro a x z hx hz ha
  obtain ⟨he, hb⟩ := hAe a x z hx hz ha
  have hEnv := detailEnvelope_le_dimensionConstant (Nat.succ_pos n)
    (fun i => (hh i).le) hh' (sub_nonneg.mpr hκζ)
  have hbound : 2 * detailEnvelope (Nat.succ_pos n) h (ζ-κ) ≤ (2:ℝ)^(n+2) := by
    rw [pow_succ, mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hEnv (by norm_num)
  rw [show N.scalar _ = a₀ * A.scalar _ from scaleNetwork_eval c A _]
  have hsum :
      a₀ * (∑ j : Fin K₁, coeff (fun i => (a i).val) j * cellHat (1/K₁) j.val x) =
        ∑ j : Fin K₁, crossDetailCoefficient K f (fun i => (a i).val) j * cellHat (1/K₁) j.val x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [coeff]
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ ha₀.ne']
  rw [← hsum, mul_assoc, ← mul_sub, abs_mul, abs_of_pos ha₀,
    abs_mul, abs_of_pos ha₀]
  constructor
  · apply (mul_le_mul_of_nonneg_left he ha₀.le).trans
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hf : 0 ≤ (2:ℝ)^Nat.clog 2 (n+1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound ha₀.le) hf
  · exact mul_le_mul_of_nonneg_left (hb.trans hbound) ha₀.le

end LipschitzApproximation
