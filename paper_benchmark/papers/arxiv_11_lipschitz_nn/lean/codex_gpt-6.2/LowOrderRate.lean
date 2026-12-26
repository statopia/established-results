import LowOrderTerm

open Set WithLp
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private abbrev LowOrderShape {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) :=
  Σ p : Fin (S.m+1), Σ m : Fin (S.m+1), (Fin p.val ⊕ Fin m.val ≃ Fin S.m)

private def LowOrderShape.axes {d : ℕ} {α : MultiIndex d} {S : TaylorSupport α}
    (P : LowOrderShape S) : GroupedTaylorAxes d S.q P.1.val P.2.1.val :=
  ⟨S.m,S.axis,P.2.2⟩

private theorem lowOrder_uniform_branch {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) :
    ∃ (C W : ℕ) (G₀ : ℝ), 0 ≤ G₀ ∧
      ∀ {s : ℝ} {f : Point d → ℝ}, HolderOnCube s 1 f → order α ≤ degree s →
        ∀ {κ ζ : ℝ}, κ ≤ ζ → 0 ≤ ζ → ζ ≤ 1/4 → 1+(d:ℝ)*(1/2+ζ) < s →
        ∀ {J : ℕ} (v : LowTermIndex S J), lowTermAllowed S v.1 → ∀ M : ℕ,
        ∃ N : Network d 1, 0 < N.depth ∧
          N.depth ≤ C * ((2^J)^(S.q+1) * (∏ j, bandGrid (v.2.1.1 j)) + (M+1)) ∧
          N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G₀ ∧
          ∀ x ∈ cube d, |N.scalar x.ofLp-lowTermFunction S v f κ x| ≤ G₀*mesh (M+1)^2 ∧
            |N.scalar x.ofLp| ≤ G₀ := by
  classical
  have hF : (0:ℝ) < (2:ℝ)^d := by positivity
  choose C W G h using fun P : LowOrderShape S => groupedBranch_ssnn P.axes α hF
  let C₀ := ∑ i, C i
  let W₀ := ∑ i, W i
  let G₀ := ∑ i, G i
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg (fun i _ => (h i).1)
  refine ⟨C₀,W₀,G₀,hG₀,?_⟩
  intro s f hf hα κ ζ hκζ hζ hζ₁ hmargin J v hη M
  let R := refinementSplit v.2.1.1
  let P : LowOrderShape S := ⟨⟨R.r,Nat.lt_succ_of_le R.r_le⟩,⟨⟨R.n,Nat.lt_succ_of_le R.n_le⟩,R.axes⟩⟩
  let E := P.axes
  let K : ℕ := 2^J
  let GG := lowTermGrids S v
  have hK : 0 < K := by dsimp [K]; positivity
  have hGG (j : Fin R.r) : 0 < GG j := bandGrid_pos _
  have hGGK (j : Fin R.r) : GG j ≤ K := bandGrid_le_grid _
  have hco := fun k b => detailCoefficient_weighted E hK hf α hα S.active S.active_le_order
    hζ hζ₁ hmargin v.1 hη v.2.1.2 GG hGG hGGK k b
  obtain ⟨N,hNd,hNC,hNw,hNG,hNe⟩ := (h P).2 hK GG hGG hGGK v.1 v.2.1.2 v.2.2 f hκζ hco M
  have hC' : C P ≤ C₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
  have hW' : W P ≤ W₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
  have hG' : G P ≤ G₀ := Finset.single_le_sum (fun i _ => (h i).1) (Finset.mem_univ P)
  have hp : (∏ j, GG j) = ∏ j, bandGrid (v.2.1.1 j) := R.grid_product
  refine ⟨N,hNd,?_,hNw.trans hW',hNG.trans hG',?_⟩
  · exact (hNC.trans (Nat.mul_le_mul_right _ hC')).trans_eq (by rw [hp])
  · intro x hx
    obtain ⟨he,hb⟩ := hNe x hx
    exact ⟨he.trans (mul_le_mul_of_nonneg_right hG' (sq_nonneg _)),hb.trans hG'⟩

private theorem sum_lowTermIndex {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    {A : Type*} [Semiring A] (g : RefinementTerm S.m J → A) :
    (∑ v : LowTermIndex S J, g v.2.1) = (2:A)^(S.q+1) * (2:A)^(S.q+1) * ∑ v, g v := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [mul_assoc]

private theorem intermediateSmoothness {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s) :
    ∃ κ ζ : ℝ, 0 < κ ∧ κ ≤ ζ ∧ 0 ≤ ζ ∧ ζ ≤ 1/4 ∧ 1+(d:ℝ)*(1/2+ζ) < s := by
  let t := s-1-(d:ℝ)/2
  let ζ := min (1/4:ℝ) (t/(2*(d:ℝ)))
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := by dsimp [t]; linarith
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos ht (by positivity))
  refine ⟨ζ/2,ζ,by positivity,by linarith,hζ.le,min_le_left _ _,?_⟩
  have hm := mul_le_mul_of_nonneg_left (min_le_right (1/4:ℝ) (t/(2*(d:ℝ)))) hd'.le
  change (d:ℝ)*ζ ≤ _ at hm
  rw [show (d:ℝ)*(t/(2*(d:ℝ))) = t/2 by field_simp [hd'.ne'] <;> ring] at hm
  dsimp [t] at *
  nlinarith

theorem lowOrderTaylorTerm_grid_rate {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s)
    (α : MultiIndex d) (hα₀ : 0 < order α) (hα : order α ≤ degree s) :
    ∃ (C W : ℕ) (G E : ℝ), 0 ≤ E ∧
      ∀ {f : Point d → ℝ}, HolderOnCube s 1 f → ∀ J : ℕ, ∃ N : Network d 1,
        N.depth ≤ C*(2^J)^d*(J+1) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x ∈ cube d, |taylorTerm (2^J) α f x-N.scalar x.ofLp| ≤ E*((2:ℝ)^J)^(-s) := by
  classical
  let S := taylorSupport hα₀
  obtain ⟨C,W,G,hG,hbranch⟩ := lowOrder_uniform_branch S
  obtain ⟨κ,ζ,hκ,hκζ,hζ,hζ₁,hmargin⟩ := intermediateSmoothness hd hs
  let Q := (2:ℝ)^(S.q+1)*(2:ℝ)^(S.q+1) * ((2:ℝ)^S.m * (1+(1-(2:ℝ)^(-κ))⁻¹)^S.m)
  have hQ : 0 ≤ Q := by
    have ha := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hκ)
    rw [Real.rpow_zero] at ha
    have hpos : 0 < 1-(2:ℝ)^(-κ) := sub_pos.mpr ha
    positivity
  let C₀ := (2:ℕ)^(S.q+1)*2^(S.q+1)*(C+2)*2^S.m
  let Ec := Q*G
  refine ⟨C₀*(⌈s⌉₊+2), (1+d)+max 1 (max W (max d 1)), Real.exp Ec, Ec, by positivity, ?_⟩
  intro f hf J
  let K : ℕ := 2^J
  let M := ⌈s*(J:ℝ)⌉₊
  let T := (Finset.univ : Finset (LowTermIndex S J))
  let a (v : LowTermIndex S J) := lowTermScale S v κ
  let g (v : LowTermIndex S J) := lowTermFunction S v f κ
  let c (v : LowTermIndex S J) := K^(S.q+1) * (∏ j, bandGrid (v.2.1.1 j)) + (M+1)
  have hex (v : LowTermIndex S J) :
      ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ (C+1)*c v ∧
        N.width ≤ max W (max d 1) ∧ (N.ssnp:ℝ) ≤ G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - (if lowTermAllowed S v.1 then g v x else 0)| ≤
          G*mesh (M+1)^2 ∧ |N.scalar x.ofLp| ≤ G := by
    by_cases hv : lowTermAllowed S v.1
    · obtain ⟨N,hNd,hNC,hNw,hNg,hNe⟩ := hbranch hf hα hκζ hζ hζ₁ hmargin v hv M
      refine ⟨N,hNd,hNC.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
        hNw.trans (le_max_left _ _),hNg,?_⟩
      simpa only [if_pos hv] using hNe
    · obtain ⟨N,hN,hNe⟩ := zeroNetwork_correct d 1
      refine ⟨N, by rw [hN.1]; decide, ?_, hN.2.1.trans (le_max_right _ _), hN.2.2.trans hG, ?_⟩
      · rw [hN.1]
        have hc : 0 < c v := by dsimp [c]; positivity
        exact Nat.mul_pos (Nat.succ_pos C) hc
      · intro x hx
        simp [if_neg hv,hNe,hG,mul_nonneg hG (sq_nonneg (mesh (M+1)))]
  choose A hA using hex
  let g' (v : LowTermIndex S J) (x : Point d) := if lowTermAllowed S v.1 then g v x else 0
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := signedSum_approximation T A g' a hG (sq_nonneg (mesh (M+1)))
    (fun v _ => ⟨(hA v).1,(hA v).2.2.1,(hA v).2.2.2.1,(hA v).2.2.2.2⟩)
  have hsum : ∑ v ∈ T, |a v| ≤ Q := by
    refine (Finset.sum_le_sum (fun v _ => lowTermScale_bound S v κ)).trans ?_
    rw [sum_lowTermIndex S (fun v => ∏ j, bandScale κ (v.1 j))]
    exact mul_le_mul_of_nonneg_left (refinementTerm_scale_le hκ) (by positivity)
  have hcost : ∑ v ∈ T, c v ≤ 2^(S.q+1)*2^(S.q+1)*2^S.m*K^d*(M+2) := by
    rw [sum_lowTermIndex S (fun v => K^(S.q+1) * (∏ j, bandGrid (v.1 j)) + (M+1))]
    have hU : (1:ℕ) ≤ K^(S.q+1) := Nat.pow_pos (by dsimp [K]; positivity)
    have hcost' :
        (∑ v : RefinementTerm S.m J, (K^(S.q+1)*(∏ j, bandGrid (v.1 j)) + (M+1))) ≤
        K^(S.q+1) * (2^S.m*K^S.m*(M+2)) := by
      calc
        _ ≤ ∑ v : RefinementTerm S.m J, K^(S.q+1)*((∏ j, bandGrid (v.1 j))+(M+1)) := by
          apply Finset.sum_le_sum
          intro v _
          rw [Nat.mul_add]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hU) _
        _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ refinementTerm_cost_le
    have h := Nat.mul_le_mul_left (2^(S.q+1)*2^(S.q+1)) hcost'
    refine h.trans_eq ?_
    rw [show K^d = K^(S.q+1)*K^S.m from
      (congrArg (fun n => K^n) S.count.symm).trans (pow_add K _ _)]
    ring
  have hNdepth : N.depth ≤ C₀*K^d*(M+2) := by
    rw [hNd]
    calc
      _ ≤ ∑ v ∈ T, (C+1+1)*c v := by
        apply Finset.sum_le_sum
        intro v _
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (hA v).2.1 (by dsimp [c]; omega)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        dsimp only [C₀]
        exact (Nat.mul_le_mul_left _ hcost).trans_eq (by ring)
  have hMJ : M ≤ ⌈s⌉₊*J := by
    apply (Nat.ceil_le).mpr
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil s) (Nat.cast_nonneg J)
  have hL : M+2 ≤ (⌈s⌉₊+2)*(J+1) := by
    rw [Nat.add_mul, Nat.mul_succ (⌈s⌉₊), Nat.mul_succ 2]
    omega
  refine ⟨N, hNdepth.trans ((Nat.mul_le_mul_left _ hL).trans_eq (by ring)),hNw,?_,?_⟩
  · exact hNg.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum hG))
  · intro x hx
    have hw (v : LowTermIndex S J) : a v*g' v x = a v*g v x := by
      by_cases hv : lowTermAllowed S v.1 <;> simp [a,g',lowTermScale,hv]
    have H := hNe x hx
    simp_rw [hw] at H
    rw [lowTerm_sum_exact S f κ hx, abs_sub_comm]
    have hl : s*(J:ℝ) ≤ (M:ℝ) := Nat.le_ceil _
    have hM : mesh (M+1)^2 ≤ ((2:ℝ)^J)^(-s) := by
      unfold mesh
      rw [← pow_mul, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast (2:ℝ) J, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hG) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hM (by positivity)))

end LipschitzApproximation
