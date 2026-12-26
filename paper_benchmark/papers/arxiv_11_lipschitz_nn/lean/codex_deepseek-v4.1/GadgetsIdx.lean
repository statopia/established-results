import Block
import GadgetsNorm

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

abbrev TwoState (α : Type) := Unit ⊕ α
abbrev MaxMid (α : Type) := Unit ⊕ (Unit ⊕ α)
abbrev MaxHidden (α : Type) := Fin 4 ⊕ α

noncomputable def invSqrtTwo : ℝ := 1 / Real.sqrt 2

lemma invSqrtTwo_sq : invSqrtTwo ^ 2 = (1 / 2 : ℝ) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold invSqrtTwo
  field_simp
  nlinarith

lemma invSqrtTwo_nonneg : 0 ≤ invSqrtTwo := by
  unfold invSqrtTwo
  positivity

lemma invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = (1 / 2 : ℝ) := by
  simpa [pow_two] using invSqrtTwo_sq

noncomputable def iMaxMinLayer1 (α : Type) : ILayer (MaxMid α) (MaxHidden α) := by
  classical
  exact {
    W := Matrix.of fun out inp =>
      match out, inp with
      | Sum.inl k, Sum.inl _ =>
          if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
          else if k = 2 then invSqrtTwo else -invSqrtTwo
      | Sum.inl k, Sum.inr (Sum.inl _) =>
          if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
          else if k = 2 then -invSqrtTwo else invSqrtTwo
      | Sum.inl _, Sum.inr (Sum.inr _) => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr (Sum.inl _) => 0
      | Sum.inr a, Sum.inr (Sum.inr b) => if a = b then 1 else 0
    b := 0 }

noncomputable def iMaxMinLayer2 (rho : ℝ) (α : Type) : ILayer (MaxHidden α) (TwoState α) := by
  classical
  exact {
    W := Matrix.of fun out inp =>
      match out, inp with
      | Sum.inl _, Sum.inl k =>
          if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
          else if k = 2 then rho * invSqrtTwo else rho * invSqrtTwo
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr a, Sum.inl _ => 0
      | Sum.inr a, Sum.inr b => if a = b then 1 else 0
    b := 0 }

lemma iMaxMinLayer1_apply {α : Type} [Fintype α]
    (u v : ℝ) (w : α → ℝ) :
    (iMaxMinLayer1 α).apply (Sum.elim (fun _ : Unit => u) (Sum.elim (fun _ : Unit => v) w)) =
      Sum.elim
        (fun k : Fin 4 =>
          if k = 0 then invSqrtTwo * (u + v)
          else if k = 1 then -(invSqrtTwo * (u + v))
          else if k = 2 then invSqrtTwo * (u - v)
          else invSqrtTwo * (v - u))
        w := by
  ext out
  cases out with
  | inl k =>
      fin_cases k <;>
        simp [iMaxMinLayer1, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four] <;> ring
  | inr a =>
      classical
      simp only [iMaxMinLayer1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, Fintype.sum_equiv]
      simp [Sum.elim]

lemma iMaxMinLayer2_apply {α : Type} [Fintype α] (rho : ℝ)
    (h : Fin 4 ⊕ α → ℝ) :
    (iMaxMinLayer2 rho α).apply h =
      Sum.elim
        (fun _ : Unit =>
          invSqrtTwo * h (Sum.inl 0) - invSqrtTwo * h (Sum.inl 1) +
            rho * invSqrtTwo * h (Sum.inl 2) + rho * invSqrtTwo * h (Sum.inl 3))
        (fun a : α => h (Sum.inr a)) := by
  ext out
  cases out with
  | inl u =>
      cases u
      simp [iMaxMinLayer2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, Fin.sum_univ_four]
      ring
  | inr a =>
      classical
      simp only [iMaxMinLayer2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique]
      simp

noncomputable def iMaxMinBlock (rho : ℝ) (α : Type) [Fintype α] :
    IActBlock (MaxMid α) (MaxHidden α) (TwoState α) where
  hidden := .relu inferInstance inferInstance inferInstance (iMaxMinLayer1 α)
    (.id (MaxHidden α) inferInstance)
  out := iMaxMinLayer2 rho α

lemma iMaxMinBlock_hidden_eval {α : Type} [Fintype α] (h : MaxMid α → ℝ) :
    IActNet.evalVec
      ((iMaxMinBlock 0 α).hidden) h =
      irelu ((iMaxMinLayer1 α).apply h) := by
  rfl

lemma iMaxMinBlock_eval {α : Type} [Fintype α] (rho : ℝ)
    (u v : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (iMaxMinBlock rho α).evalVec
      (Sum.elim (fun _ : Unit => u) (Sum.elim (fun _ : Unit => v) w)) =
      Sum.elim (fun _ : Unit => (u + v + rho * |u - v|) / 2) w := by
  classical
  have h1 := iMaxMinLayer1_apply (α := α) u v w
  let a : ℝ := invSqrtTwo * (u + v)
  let b : ℝ := invSqrtTwo * (u - v)
  let z : Fin 4 ⊕ α → ℝ := Sum.elim
    (fun k : Fin 4 => if k = 0 then invSqrtTwo * (u + v)
      else if k = 1 then -(invSqrtTwo * (u + v))
      else if k = 2 then invSqrtTwo * (u - v) else invSqrtTwo * (v - u)) w
  have hrel : irelu z = Sum.elim
      (fun k : Fin 4 => if k = 0 then max a 0
        else if k = 1 then max (-a) 0
        else if k = 2 then max b 0 else max (-b) 0) w := by
    funext out
    cases out with
    | inl k =>
        fin_cases k <;> simp [z, irelu, a, b]
        all_goals ring_nf
    | inr a => simp [z, irelu, hw a]
  have h2 := iMaxMinLayer2_apply (α := α) rho (irelu z)
  change (iMaxMinLayer2 rho α).apply
    (irelu ((iMaxMinLayer1 α).apply
      (Sum.elim (fun _ : Unit => u) (Sum.elim (fun _ : Unit => v) w)))) = _
  rw [h1, h2, hrel]
  funext out
  cases out with
  | inl _ =>
      have haexp : invSqrtTwo * a = (u + v) / 2 := by
        calc
          invSqrtTwo * a = (invSqrtTwo * invSqrtTwo) * (u + v) := by
            simp [a]
            ring
          _ = (u + v) / 2 := by rw [invSqrtTwo_mul_self]; ring
      have hbexp : invSqrtTwo * b = (u - v) / 2 := by
        calc
          invSqrtTwo * b = (invSqrtTwo * invSqrtTwo) * (u - v) := by
            simp [b]
            ring
          _ = (u - v) / 2 := by rw [invSqrtTwo_mul_self]; ring
      have hbabs : |b| = invSqrtTwo * |u - v| := by
        calc
          |b| = |invSqrtTwo| * |u - v| := by
            simp [b, abs_mul]
          _ = invSqrtTwo * |u - v| := by
            rw [abs_of_nonneg invSqrtTwo_nonneg]
      have hbterm : invSqrtTwo * |b| = |u - v| / 2 := by
        calc
          invSqrtTwo * |b| = invSqrtTwo * (invSqrtTwo * |u - v|) := by rw [hbabs]
          _ = (invSqrtTwo * invSqrtTwo) * |u - v| := by ring
          _ = |u - v| / 2 := by rw [invSqrtTwo_mul_self]; ring
      have hA : max a 0 - max (-a) 0 = a := relu_sub_neg a
      have hB : max b 0 + max (-b) 0 = |b| := by
        simpa [add_comm] using relu_add_neg b
      have hvalall :
          invSqrtTwo * (max a 0 - max (-a) 0) =
              (u + v) / 2 ∧
          invSqrtTwo * (max b 0 + max (-b) 0) = |u - v| / 2 := by
        rw [hA, hB, haexp, hbterm]
        constructor <;> rfl
      obtain ⟨hvalA, hvalB⟩ := hvalall
      have hval :
          invSqrtTwo * max a 0 - invSqrtTwo * max (-a) 0 +
            rho * invSqrtTwo * max b 0 + rho * invSqrtTwo * max (-b) 0 =
              (u + v + rho * |u - v|) / 2 := by
        calc
          invSqrtTwo * max a 0 - invSqrtTwo * max (-a) 0 +
              rho * invSqrtTwo * max b 0 + rho * invSqrtTwo * max (-b) 0
              = invSqrtTwo * (max a 0 - max (-a) 0) +
                  rho * (invSqrtTwo * (max b 0 + max (-b) 0)) := by ring
          _ = (u + v) / 2 + rho * (|u - v| / 2) := by rw [hvalA, hvalB]
          _ = (u + v + rho * |u - v|) / 2 := by ring
      simpa using hval
  | inr a =>
      simp [irelu, hw a]

end LipschitzNN
