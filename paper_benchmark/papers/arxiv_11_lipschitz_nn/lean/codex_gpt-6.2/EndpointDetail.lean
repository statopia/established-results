import TensorDetailNetwork
import BoundaryProduct
import CubeRestriction

open Set WithLp
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

def activeEmbedding {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) : Fin r ↪ Fin d :=
  ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩

def endpointPoint {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) : Point d :=
  toLp 2 (mergeCoordinates e 0 (fun j => (ν j).val))

theorem endpointPoint_mem_cube {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) :
    endpointPoint e ν ∈ cube d := by
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j => change mergeCoordinates e 0 _ (e (Sum.inl j)) ∈ _; simp
  | inr j =>
    change mergeCoordinates e 0 _ (e (Sum.inr j)) ∈ _
    rw [mergeCoordinates_inr]
    exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (ν j).isLt⟩

theorem frozenCoordinates_endpoint {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2)
    (v : Point r) :
    frozenCoordinates (activeEmbedding e) (endpointPoint e ν) v =
      toLp 2 (mergeCoordinates e v.ofLp (fun j => (ν j).val)) := by
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    rw [show e (Sum.inl j) = activeEmbedding e j from rfl, frozenCoordinates_image]
    exact (mergeCoordinates_inl e _ _ j).symm
  | inr j =>
    rw [frozenCoordinates_off_image]
    · change mergeCoordinates e 0 (fun j => (ν j).val) (e (Sum.inr j)) =
        mergeCoordinates e v.ofLp (fun j => (ν j).val) (e (Sum.inr j))
      rw [mergeCoordinates_inr, mergeCoordinates_inr]
    · rintro ⟨i, hi⟩
      exact Sum.inl_ne_inr (e.injective hi)

private def activeRead {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) : Affine d r :=
  selectAndPad (fun i => e (Sum.inl i)) 0

private theorem activeRead_eval {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (x : Vec d) :
    (activeRead e).eval x = fun i => x (e (Sum.inl i)) := by
  unfold activeRead
  rw [selectAndPad_eval]
  funext i
  have he := Fin.append_left (fun i => x (e (Sum.inl i))) (fun _ : Fin 0 => (1:ℝ)) i
  exact he

private def endpointRead {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) : Affine d n :=
  ⟨fun j i => if e (Sum.inr j) = i then if ν j = 0 then -1 else 1 else 0,
    fun j => if ν j = 0 then 1 else 0⟩

private theorem finTwoCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem endpointRead_eval {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2)
    (x : Vec d) (j : Fin n) :
    (endpointRead e ν).eval x j = zeroLevelWeight (x (e (Sum.inr j))) (ν j) := by
  simp only [endpointRead, Affine.eval, Matrix.mulVec, dotProduct, Pi.add_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rcases finTwoCases (ν j) with h | h <;> simp [h, zeroLevelWeight, sub_eq_add_neg, add_comm]

private theorem endpointRead_norm {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) :
    (spectral (endpointRead e ν).weight : ℝ) ≤ Real.sqrt ((d:ℝ)*n) := by
  convert spectral_le_of_entries (endpointRead e ν).weight (b := 1) zero_le_one _ using 1
  · rw [mul_one]
  · intro j i
    by_cases h : e (Sum.inr j) = i <;> by_cases h' : ν j = 0 <;> simp [endpointRead, h, h']

private theorem endpointRead_range {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2)
    {x : Vec d} (hx : ∀ i, x i ∈ Icc 0 1) :
    ∀ j, (endpointRead e ν).eval x j ∈ Icc 0 1 := by
  intro j
  rw [endpointRead_eval]
  rcases finTwoCases (ν j) with h | h
  · rw [h, zeroLevelWeight, Matrix.cons_val_zero]
    exact ⟨by linarith [(hx (e (Sum.inr j))).2], by linarith [(hx (e (Sum.inr j))).1]⟩
  · simpa [h, zeroLevelWeight] using hx (e (Sum.inr j))

noncomputable def endpointDetailFunction {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2)
    (K : Fin r → ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  (∏ j, zeroLevelWeight (x (e (Sum.inr j))) (ν j)) *
    tensorApply r (fun i => axisDetail (K i) (x (e (Sum.inl i))))
      ((f ∘ frozenCoordinates (activeEmbedding e) (endpointPoint e ν)) ∘ toLp 2)

theorem tensorApply_mixed_endpoint_frozen {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d)
    (K : Fin r → ℕ) (hK : ∀ i, 0 < K i) (f : Point d → ℝ) {x : Point d} (hx : x ∈ cube d) :
    tensorApply d (partitionAxes e (fun i => axisDetail (K i) (x (e (Sum.inl i))))
      (fun j => axisInterpolation 1 (x (e (Sum.inr j))))) (f ∘ toLp 2) =
        ∑ ν : Fin n → Fin 2, endpointDetailFunction e ν K f x := by
  rw [tensorApply_mixed_endpoint e K hK _ _ (fun i => hx _) (fun i => hx _)]
  apply Finset.sum_congr rfl
  intro ν _
  simp only [endpointDetailFunction]
  congr 2
  funext v
  simp only [Function.comp_apply, frozenCoordinates_endpoint]

theorem endpointDetail_ssnn {d r n : ℕ} (e : Fin (r+1) ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) :
    ∃ (C W : ℕ) (G : ℝ), ∀ (K : Fin (r+1) → ℕ), (∀ i, 0 < K i) →
      ∀ {s ζ κ : ℝ} {f : Point d → ℝ}, 0 < s → 0 ≤ κ → κ ≤ ζ → ζ ≤ 1/2 →
      ((r:ℝ)+1)*(1/2+ζ)+1 < s → HolderOnCube s 1 f → ∀ m : ℕ,
      let a₀ := crossDetailScale (fun i => 1/(K i : ℝ)) κ
      ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ C * ((∏ i, K i)+(m+1)) ∧
        N.width ≤ W ∧ (N.ssnp : ℝ) ≤ a₀ * G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - endpointDetailFunction e ν K f x| ≤
          a₀ * G * mesh (m+1)^2 ∧ |N.scalar x.ofLp| ≤ a₀ * G := by
  let k := Nat.clog 2 (r+1)
  let k₁ := Nat.clog 2 (1+n)
  let k₀ := Nat.clog 2 n
  let Wd := max 2 (2 * ((1+(1+r)) + max ((1+r)+(r+1)*max (4+2*r) (5+r)) (9*leafCount k)))
  let V := max (max Wd (max d (r+1))) 1 + max d n
  let W := max 2 (max V (9*leafCount k₁) + max (max d n) (9*leafCount k₀))
  let C := 2^r * (4+2*r+k+1) + k₁ + k₀
  let M₀ : ℝ := (2:ℝ)^(r+2)
  let G₀ : ℝ≥0 := ⟨crossDetailBudget r * Real.sqrt (r+1) / (2*M₀) + Real.sqrt ((d:ℝ)*n),
    by unfold crossDetailBudget M₀; positivity⟩
  let G₁ := 2 * (2*M₀ * (3*Real.sqrt (2*Real.exp 1))^k₁ *
    (Real.sqrt (1+n) * Real.sqrt 2 * G₀) + M₀ * (3*Real.sqrt (2*Real.exp 1))^k₀ *
    (Real.sqrt n * G₀))
  let E₀ := M₀ * ((2^k-1 : ℝ) + 2*(2^k₁-1 : ℝ) + (2^k₀-1 : ℝ))
  let G := max G₁ (max E₀ (3*M₀))
  refine ⟨C, W, G, ?_⟩
  intro K hK s ζ κ f hs hκ hκζ hζ' hmargin hf m
  let p := (f ∘ frozenCoordinates (activeEmbedding e) (endpointPoint e ν))
  have hp : HolderOnCube s 1 p := hf.freeze (activeEmbedding e) (endpointPoint_mem_cube e ν)
  let a₀ := crossDetailScale (fun i => 1/(K i : ℝ)) κ
  let M := a₀*M₀
  have ha₀ : 0 < a₀ := crossDetailScale_pos (fun i => one_div_pos.mpr (by exact_mod_cast hK i)) κ
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  have hM : 0 < M := mul_pos ha₀ hM₀
  obtain ⟨A, hAd, hAw, hAg, hAe⟩ := holderTensorDetail_ssnn K hK hs hκ hκζ hζ' hmargin hp m
  let I := Network.output (activeRead e)
  let B := Network.output (endpointRead e ν)
  let Q := A.comp I
  have hI : (I.ssnp : ℝ) ≤ Real.sqrt (r+1) :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (by
      simpa only [Nat.cast_add, Nat.cast_one] using selectAndPad_norm (fun i : Fin (r+1) => e (Sum.inl i)) 0)
  have hQ : (Q.ssnp : ℝ) ≤ a₀ * crossDetailBudget r * Real.sqrt (r+1) :=
    (Network.ssnp_comp_le_real _ _).trans (mul_le_mul hAg hI (by positivity)
      (by unfold crossDetailBudget; positivity))
  have hQG : ((normalizedSignedNetwork Q M).ssnp : ℝ) ≤ G₀ := by
    refine (normalizedSigned_ssnp Q hM).trans ?_
    dsimp only [G₀]
    refine (mul_le_mul_of_nonneg_left hQ (by positivity)).trans ?_
    have he : (2*M)⁻¹ * (a₀ * crossDetailBudget r * Real.sqrt (r+1)) =
        crossDetailBudget r * Real.sqrt (r+1) / (2*M₀) := by
      dsimp only [M]
      field_simp [ha₀.ne', hM₀.ne']
    rw [he]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hBG : B.ssnp ≤ G₀ :=
    NNReal.coe_le_coe.mp (((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans
      (endpointRead_norm e ν)).trans (le_add_of_nonneg_left (by
        dsimp [crossDetailBudget, M₀]; positivity)))
  have hQex (x : Point d) (hx : x ∈ cube d) :
      |Q.scalar x.ofLp -
        tensorApply (r+1) (fun i => axisDetail (K i) (x (e (Sum.inl i)))) (p ∘ toLp 2)| ≤
        M * (2^k-1 : ℝ) * mesh (m+1)^2 ∧ |Q.scalar x.ofLp| ≤ M := by
    have he := hAe (toLp 2 (fun i => x (e (Sum.inl i)))) (fun i => hx _)
    have hq : Q.scalar x.ofLp = A.scalar (fun i => x (e (Sum.inl i))) := by
      unfold Q Network.scalar
      rw [Network.eval_comp]
      simp only [I, Network.eval, activeRead_eval]
    rw [hq]
    exact he
  obtain ⟨N, hNd, hNw, hNg, hNe⟩ := boundaryProduct Q B hM G₀ hQG hBG m
    (fun x hx => (hQex (toLp 2 x) hx).2) (fun x hx => endpointRead_range e ν hx)
  have hQd : Q.depth = 2^r * ((4+2*r) * (∏ i, K i) + k*(m+1) + 1) := by
    simp [Q, I, Network.depth, hAd, k]
  have hBdepth : B.depth = 0 := rfl
  have hQw : Q.width ≤ max Wd (max d (r+1)) :=
    (Network.width_comp_le _ _).trans (max_le_max_right _ hAw)
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNd, hQd, hBdepth]
    have hl : 0 < 2^r * ((4+2*r)*(∏ i, K i) + k*(m+1)+1) := Nat.mul_pos (by positivity) (by omega)
    exact hl.trans_le ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans (le_max_left _ _)))
  · rw [hNd, hQd, hBdepth]
    have hQb : 2^r * ((4+2*r) * (∏ i, K i) + k*(m+1) + 1) ≤
        2^r*(4+2*r+k+1)*((∏ i, K i)+(m+1)) := by
      rw [Nat.mul_assoc (2^r)]
      apply Nat.mul_le_mul_left _
      have hn : 1 ≤ ∏ i, K i := Finset.prod_pos fun i _ => hK i
      nlinarith [Nat.zero_le ((4+2*r)*(m+1)), Nat.zero_le (k * ∏ i, K i)]
    dsimp only [C]
    rw [max_eq_left (Nat.zero_le (2^r * ((4+2*r)*(∏ i, K i) + k*(m+1) + 1))), zero_add]
    apply max_le
    · calc
        _ ≤ (2^r*(4+2*r+k+1))*((∏ i, K i)+(m+1)) + k₁*((∏ i, K i)+(m+1)) :=
          Nat.add_le_add hQb (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        _ ≤ _ := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul_left k₀ (Nat.le_add_left _ _)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left k₀ _))
  · apply hNw.trans
    apply max_le_max_left
    apply Nat.add_le_add_right
    apply max_le_max_right
    exact Nat.add_le_add_right (max_le_max_right 1 hQw) _
  · refine hNg.trans ?_
    calc
      _ = a₀*G₁ := by dsimp only [M, G₁, productBudget, k₁, k₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha₀.le
  · intro x hx
    obtain ⟨hNe₁, hNe₂⟩ := hNe x.ofLp hx
    have hQe := (hQex x hx).1
    have hgate : (∏ j, B.eval x.ofLp j) ∈ Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg (fun j _ => (endpointRead_range e ν hx j).1),
        (Finset.prod_le_prod (fun j _ => (endpointRead_range e ν hx j).1)
          (fun j _ => (endpointRead_range e ν hx j).2)).trans_eq Finset.prod_const_one⟩
    have he : |Q.scalar x.ofLp * (∏ j, B.eval x.ofLp j) - endpointDetailFunction e ν K f x| ≤
        M*(2^k-1 : ℝ)*mesh (m+1)^2 := by
      have hb (j : Fin n) : B.eval x.ofLp j = zeroLevelWeight (x (e (Sum.inr j))) (ν j) :=
        endpointRead_eval e ν _ _
      unfold endpointDetailFunction
      simp_rw [← hb]
      rw [mul_comm (∏ j, B.eval x.ofLp j), ← sub_mul, abs_mul, abs_of_nonneg hgate.1]
      exact (mul_le_mul_of_nonneg_right hQe hgate.1).trans
        (mul_le_of_le_one_right ((abs_nonneg _).trans hQe) hgate.2)
    refine ⟨(abs_sub_le _ _ _).trans ((add_le_add hNe₁ he).trans ?_), ?_⟩
    · calc
        _ = a₀ * E₀ * mesh (m+1)^2 := by dsimp only [M, E₀, k, k₀, k₁]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_max_left E₀ _).trans (le_max_right _ _)) ha₀.le) (sq_nonneg _)
    · exact hNe₂.trans ((show 3*M = a₀*(3*M₀) by dsimp [M]; ring).le.trans
        (mul_le_mul_of_nonneg_left ((le_max_right E₀ _).trans (le_max_right _ _)) ha₀.le))

theorem everyEndpointDetail_ssnn {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2) :
    ∃ (C W : ℕ) (G : ℝ), ∀ (K : Fin r → ℕ), (∀ i, 0 < K i) →
      ∀ {s ζ κ : ℝ} {f : Point d → ℝ}, 0 < s → 0 ≤ κ → κ ≤ ζ → ζ ≤ 1/2 →
      (r:ℝ)*(1/2+ζ)+1 < s → HolderOnCube s 1 f → ∀ m : ℕ,
      let a₀ := crossDetailScale (fun i => 1/(K i : ℝ)) κ
      ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ C * ((∏ i, K i)+(m+1)) ∧
        N.width ≤ W ∧ (N.ssnp : ℝ) ≤ a₀ * G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - endpointDetailFunction e ν K f x| ≤
          a₀ * G * mesh (m+1)^2 ∧ |N.scalar x.ofLp| ≤ a₀ * G := by
  cases r with
  | succ r =>
    obtain ⟨C, W, G, h⟩ := endpointDetail_ssnn e ν
    refine ⟨C, W, G, fun K hK s ζ κ f hs hκ hκζ hζ' hm hf m => ?_⟩
    exact h K hK hs hκ hκζ hζ' (by exact_mod_cast hm) hf m
  | zero =>
    let k := Nat.clog 2 n
    let G := max 1 (max ((3*Real.sqrt (2*Real.exp 1))^k *
      (Real.sqrt n * Real.sqrt ((d:ℝ)*n))) ((2:ℝ)^k-1))
    refine ⟨k+1, max (max d n) (9*leafCount k), G, ?_⟩
    intro K hK s ζ κ f hs hκ hκζ hζ' hm hf m
    have ha₀ : crossDetailScale (fun i => 1/(K i : ℝ)) κ = 1 := by simp [crossDetailScale]
    let b := f (endpointPoint e ν)
    have hb : |b| ≤ 1 := hf.bound_value (endpointPoint_mem_cube e ν)
    let B := Network.output (endpointRead e ν)
    obtain ⟨A, hAd, hAw, hAg, hAe⟩ := scaledScannerProduct B 1 zero_le_one (fun i => by simp) b m
    let N := A.pad ![1] 1
    refine ⟨N, by simp [N], ?_, by simpa [N, B, Network.width] using hAw, ?_, ?_⟩
    · simp only [N, Network.depth_pad, hAd, show B.depth = 0 from rfl, zero_add, ha₀]
      have hprod : (∏ i : Fin 0, K i) = 1 := by simp
      rw [hprod]
      change k*(m+1)+1 ≤ (k+1)*(1+(m+1))
      nlinarith
    · rw [ha₀, one_mul]
      apply (NNReal.coe_le_coe.mpr (A.ssnp_pad_le _ _)).trans
      refine hAg.trans ?_
      apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
      have hBg : (B.ssnp : ℝ) ≤ Real.sqrt ((d:ℝ)*n) :=
        (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (endpointRead_norm e ν)
      rw [mul_one, ← one_mul (((3*Real.sqrt (2*Real.exp 1))^k) *
        (Real.sqrt n * Real.sqrt ((d:ℝ)*n))), mul_assoc |b|]
      exact mul_le_mul hb (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBg (Real.sqrt_nonneg _))
        (by positivity)) (by positivity) zero_le_one
    · intro x hx
      obtain ⟨he, habs, _⟩ := hAe x.ofLp (fun i => by
        simpa only [Pi.one_apply, one_mul] using endpointRead_range e ν hx i)
      have heval : N.scalar x.ofLp = A.scalar x.ofLp := by
        unfold N Network.scalar
        rw [A.eval_pad _ _ _]
        intro i
        fin_cases i
        change 0 ≤ A.scalar x.ofLp + 1
        linarith [(abs_le.mp (habs.trans hb)).1]
      have ht : endpointDetailFunction e ν K f x = b * ∏ i, B.eval x.ofLp i := by
        have hzero : frozenCoordinates (activeEmbedding e) (endpointPoint e ν)
            (toLp 2 (fun i => Fin.elim0 i)) = endpointPoint e ν := by
          rw [frozenCoordinates_endpoint]
          congr 2
          funext i
          exact Fin.elim0 i
        simp only [endpointDetailFunction, tensorApply, Function.comp_apply, hzero, b, mul_comm]
        simp only [B, Network.eval, endpointRead_eval]
      rw [heval, ht, ha₀, one_mul]
      refine ⟨?_, habs.trans (hb.trans (le_max_left _ _))⟩
      have hcoef : (0:ℝ) ≤ 2^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      simp only [Pi.one_apply, one_mul] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hcoef hb).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (sq_nonneg _))

end LipschitzApproximation
