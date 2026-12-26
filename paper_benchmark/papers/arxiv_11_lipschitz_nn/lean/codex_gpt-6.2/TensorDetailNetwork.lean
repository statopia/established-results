import TensorPartition

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

private def Network.castInput {p p' q : ℕ} (A : Network p q) (h : p = p') : Network p' q :=
  h ▸ A

private theorem Network.castInput_shape {p p' q : ℕ} (A : Network p q) (h : p = p') :
    (A.castInput h).depth = A.depth ∧ (A.castInput h).width = A.width ∧ (A.castInput h).ssnp = A.ssnp := by
  subst p'
  exact ⟨rfl, rfl, rfl⟩

private theorem Network.castInput_eval {p p' q : ℕ} (A : Network p q) (h : p = p') (x : Vec p') :
    (A.castInput h).eval x = A.eval (x ∘ Fin.cast h) := by
  subst p'
  rfl

theorem holderTensorDetail_ssnn {n : ℕ} (K : Fin (n+1) → ℕ) (hK : ∀ i, 0 < K i)
    {s ζ κ : ℝ} {f : Point (n+1) → ℝ}
    (hs : 0 < s) (hκ : 0 ≤ κ) (hκζ : κ ≤ ζ) (hζ' : ζ ≤ 1/2)
    (hmargin : ((n:ℝ)+1)*(1/2+ζ)+1 < s) (hf : HolderOnCube s 1 f) (m : ℕ) :
    let k := Nat.clog 2 (n+1)
    let W := max (4+2*n) (5+n)
    let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
    let a₀ := crossDetailScale (fun i => 1/(K i : ℝ)) κ
    ∃ N : Network (n+1) 1,
      N.depth = 2^n * ((4+2*n) * (∏ i, K i) + k*(m+1) + 1) ∧
      N.width ≤ max 2 (2*W') ∧
      (N.ssnp : ℝ) ≤ a₀ * crossDetailBudget n ∧
      ∀ x ∈ cube (n+1),
        |N.scalar x.ofLp - tensorApply (n+1) (fun i => axisDetail (K i) (x i)) (f ∘ toLp 2)| ≤
          a₀ * (2:ℝ)^(n+2) * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar x.ofLp| ≤ a₀ * (2:ℝ)^(n+2) := by
  let K₁ := K 0
  let K' := Fin.tail K
  have hgrid : fullGrid K₁ K' = K := Fin.cons_self_tail K
  have hmesh : crossMesh K₁ K' = fun i => 1/(K i : ℝ) := by
    unfold crossMesh
    rw [hgrid]
  obtain ⟨A, hAd, hAw, hAg, hAe⟩ := scaledHolderCrossDetail_ssnn K' (hK 0) (fun i => hK i.succ)
    hs hκ hκζ hζ' hmargin hf m
  let N := A.castInput (Nat.add_comm 1 n)
  have hn := A.castInput_shape (Nat.add_comm 1 n)
  refine ⟨N, ?_, hn.2.1.le.trans hAw, ?_, ?_⟩
  · rw [show N.depth = A.depth from hn.1, hAd, Fin.prod_univ_succ]
    rfl
  · have hN : N.ssnp = A.ssnp := hn.2.2
    rw [hN, ← hmesh]
    exact hAg
  · intro x hx
    let z := Fin.tail x.ofLp
    have hz (i : Fin n) : z i ∈ Icc 0 1 := hx i.succ
    obtain ⟨a, ha⟩ := uniformOuterCell_exists K' (fun i => hK i.succ) hz
    have he := hAe a (x 0) z (hx 0) hz ha
    have htensor := tensorDetail_as_crossDetail K' (hK 0) (fun i => hK i.succ)
      f a (x 0) z (hx 0) hz ha
    have hv : Fin.cons (α := fun _ => ℝ) (x 0) z = x.ofLp := Fin.cons_self_tail x.ofLp
    dsimp only at htensor
    rw [hv, hgrid] at htensor
    have hinput : x.ofLp ∘ Fin.cast (Nat.add_comm 1 n) = Fin.append ![x 0] z := by
      funext i
      refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
      · intro j
        fin_cases j
        rfl
      · intro j
        rw [Fin.append_right]
        change x.ofLp (Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 j)) = x.ofLp j.succ
        have hi : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 j) = j.succ :=
          Fin.ext (by simp [Nat.add_comm])
        rw [hi]
    have hNe : N.scalar x.ofLp = A.scalar (Fin.append ![x 0] z) := by
      unfold N Network.scalar
      rw [Network.castInput_eval, hinput]
    rw [hNe, htensor, ← hmesh]
    exact he

end LipschitzApproximation
