import PatchPreparation

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

def signWeight {d : ℕ} (α : MultiIndex d) (ε : Fin d → Bool) : ℝ :=
  ∏ i, if α i = 0 then (if ε i then 0 else 1)
    else (if ε i then (-1 : ℝ) ^ α i else 1)

theorem abs_signWeight_le {d : ℕ} (α : MultiIndex d) (ε : Fin d → Bool) :
    |signWeight α ε| ≤ 1 := by
  rw [signWeight, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin d, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · exact fun _ _ => abs_nonneg _
      · intro i _
        by_cases h : α i = 0 <;> cases ε i <;> simp [h, abs_pow]
    _ = 1 := Finset.prod_const_one

def patchFactors {d K : ℕ} (τ : Node d K) (α : MultiIndex d) (ε : Fin d → Bool)
    (x : Point d) : Vec (d + order α) :=
  Fin.append (fun i => hat (normalizedCoordinate τ x i))
    (fun j =>
      let i := coordinateOfSlot α j
      clipSide (ε i) (normalizedCoordinate τ x i))

theorem patchFactors_range {d K : ℕ} (τ : Node d K) (α : MultiIndex d)
    (ε : Fin d → Bool) (x : Point d) (i : Fin (d + order α)) :
    patchFactors τ α ε x i ∈ Set.Icc (0 : ℝ) 1 := by
  refine Fin.addCases (m := d) (n := order α) ?_ ?_ i <;> intro j
  · simpa [patchFactors] using
      (show hat (normalizedCoordinate τ x j) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨hat_nonneg _, hat_le_one _⟩)
  · rw [patchFactors, Fin.append_right]
    exact clipSide_range _ _

theorem localPatch_as_products {d K : ℕ} (hK : 0 < K)
    (τ : Node d K) (x : Point d) (α : MultiIndex d) :
    gridWeight τ x * monomial α (x - gridPoint τ) =
      (1 / (K : ℝ)) ^ order α *
        ∑ ε : Fin d → Bool, signWeight α ε * ∏ i, patchFactors τ α ε x i := by
  classical
  rw [localPatch_factorization hK]
  apply congrArg (fun z => (1 / (K : ℝ)) ^ order α * z)
  apply Finset.sum_congr rfl
  intro ε _
  rw [patchFactors, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [prod_coordinates α (fun i => clipSide (ε i) (normalizedCoordinate τ x i)), signWeight]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : α i = 0 <;> cases he : ε i
  all_goals (simp [localFactor, hh] <;> ring)

private def factorCoordinates {d : ℕ} (α : MultiIndex d) (ε : Fin d → Bool) :
    Fin (d + order α) → Fin (d * 3) :=
  Fin.append (fun i => packIndex i 0)
    (fun j => let i := coordinateOfSlot α j; packIndex i (if ε i then 2 else 1))

theorem prepFactor_eval {d K n : ℕ} (τ : Node d K) (α : MultiIndex d) (ε : Fin d → Bool)
    (x : Point d) :
    (selectAndPad (factorCoordinates α ε) n).eval ((patchPrep τ).eval x.ofLp) =
      Fin.append (patchFactors τ α ε x) (fun _ => 1) := by
  rw [selectAndPad_eval]
  apply congrArg (fun y => Fin.append y (fun _ : Fin n => (1 : ℝ)))
  funext i
  refine Fin.addCases (m := d) (n := order α) ?_ ?_ i <;> intro j
  · rw [factorCoordinates, Fin.append_left, patchPrep_eval]
    simp [patchFactors, normalizedSignals]
  · rw [factorCoordinates, Fin.append_right, patchFactors, Fin.append_right, patchPrep_eval]
    by_cases h : ε (coordinateOfSlot α j) <;> simp [h, normalizedSignals]

private def scalarRead (b : ℝ) : Affine 1 1 := ⟨!![b], 0⟩

private theorem scalarRead_norm (b : ℝ) : (spectral (scalarRead b).weight : ℝ) ≤ |b| := by
  apply spectral_le_of_sq _ (abs_nonneg _)
  intro x
  simp [scalarRead, dotProduct, mul_pow]

private theorem scalarRead_eval (b : ℝ) (x : Vec 1) :
    (scalarRead b).eval x 0 = b * x 0 := by
  simp [scalarRead, Affine.eval, dotProduct]

noncomputable def patchConstant (d r : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * (d * 4)) *
    Real.sqrt (((d * 4 : ℕ) : ℝ) * (d * 3)) * Real.sqrt (d+r) *
      (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 (d+r)

private theorem productTreeAt_zero (m k n : ℕ) (h : n = leafCount k)
    (z : Vec n) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (h0 : ∃ i, z i = 0) :
    (productTreeAt m k n h).scalar z = 0 := by
  subst n
  exact productTree_zero z hz h0

theorem signedPatch_ssnn {d K : ℕ} (_hK : 0 < K) (τ : Node d K)
    (α : MultiIndex d) (ε : Fin d → Bool) (a : ℝ) (m : ℕ) :
    let r := order α
    let k := Nat.clog 2 (d+r)
    let b := a * (1 / (K : ℝ)) ^ r * signWeight α ε
    ∃ N : Network d 1,
      N.depth = 2 + k * (m+1) ∧
      N.width ≤ max (4*d) (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ patchConstant d r * (K : ℝ) * |b| ∧
      ∀ x : Point d,
        (|N.scalar x.ofLp - b * (∏ i, patchFactors τ α ε x i)| ≤
          |b| * (2 ^ k - 1 : ℝ) * mesh (m+1) ^ 2) ∧
        |N.scalar x.ofLp| ≤ |b| ∧
        (gridWeight τ x = 0 → N.scalar x.ofLp = 0) := by
  dsimp only
  let r := order α
  let k := Nat.clog 2 (d+r)
  let b := a * (1 / (K : ℝ)) ^ r * signWeight α ε
  let p := leafCount k - (d + r)
  have hl : d + r ≤ leafCount k := by
    rw [leafCount_eq]
    exact Nat.le_pow_clog (by decide) _
  have hn : d + r + p = leafCount k := Nat.add_sub_of_le hl
  let T := productTreeAt m k (d+r+p) hn
  let P := selectAndPad (factorCoordinates α ε) p
  let mid := (Network.output P).comp (patchPrep τ)
  let R := (Network.output (scalarRead b))
  let N := R.comp (T.comp mid)
  obtain ⟨_, hd, hs⟩ := productTreeAt_properties m k _ hn
  have hwAt (n : ℕ) (he : n = leafCount k) :
      (productTreeAt m k n he).width ≤ 9 * leafCount k := by
    subst n
    exact productTree_width _ _
  have hwT : T.width ≤ 9 * leafCount k := hwAt _ hn
  have hT0 : (T.ssnp : ℝ) ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ k := hs
  have hpbound : ((Network.output P).ssnp : ℝ) ≤ Real.sqrt (d+r) :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le P)).trans (by
      simpa [P, r, Nat.cast_add] using selectAndPad_norm (factorCoordinates α ε) p)
  let C := Real.sqrt ((d : ℝ) * (d * 4)) * Real.sqrt (((d*4 : ℕ) : ℝ) * (d * 3))
  have hmid : (mid.ssnp : ℝ) ≤ Real.sqrt (d+r) * (C * K) := by
    refine (Network.ssnp_comp_le_real _ _).trans ?_
    exact mul_le_mul hpbound (patchPrep_ssnp τ) (by positivity) (by positivity)
  have hR : (R.ssnp : ℝ) ≤ |b| :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le (scalarRead b))).trans (scalarRead_norm b)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · change N.depth = 2 + k * (m+1)
    have ht : T.depth = k * (m+1) := hd
    simp [N, mid, R, ht, Network.depth, patchPrep_depth, add_comm]
  · change N.width ≤ max (4*d) (9*leafCount k)
    apply (Network.width_comp_le _ _).trans
    apply max_le
    · have hleaf : 0 < leafCount k := by rw [leafCount_eq]; positivity
      change 1 ≤ _
      exact (show 1 ≤ 9 * leafCount k by omega).trans (le_max_right _ _)
    · apply (Network.width_comp_le _ _).trans
      apply max_le (hwT.trans (le_max_right _ _))
      apply (Network.width_comp_le _ _).trans
      have hp : (Network.output P).width = max (d*3) (leafCount k) := by
        change max (d*3) (d+r+p) = _
        rw [hn]
      rw [hp]
      exact max_le (max_le (by omega) (by omega)) ((patchPrep_width _).trans (le_max_left _ _))
  · change (N.ssnp : ℝ) ≤ patchConstant d r * (K : ℝ) * |b|
    apply (Network.ssnp_comp_le_real _ _).trans
    refine (mul_le_mul hR ((Network.ssnp_comp_le_real _ _).trans
      (mul_le_mul hT0 hmid (by positivity) (by positivity))) (by positivity) (abs_nonneg _)).trans ?_
    unfold patchConstant
    dsimp [k, r, C]
    ring_nf
    exact le_rfl
  · intro x
    let z : Vec (d+r+p) := Fin.append (patchFactors τ α ε x) (fun _ => 1)
    have heval : N.scalar x.ofLp = b * T.scalar z := by
      unfold N mid R Network.scalar
      rw [Network.eval_comp, Network.eval_comp, Network.eval_comp]
      simp only [Network.eval]
      rw [prepFactor_eval, scalarRead_eval]
    have hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      refine Fin.addCases (m := d+r) (n := p) ?_ ?_ i <;> intro j
      · simpa [z] using patchFactors_range τ α ε x j
      · simp [z]
    have hprod : (∏ i, z i) = ∏ i, patchFactors τ α ε x i := by
      dsimp only [z]
      rw [Fin.prod_univ_add (a := d+r) (b := p)]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · have ht := productTreeAt_error m k _ hn z hz
      rw [hprod] at ht
      rw [heval, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    · have ht (n : ℕ) (h : n = leafCount k) (v : Vec n)
          (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
          (productTreeAt m k n h).scalar v ∈ Set.Icc (0 : ℝ) 1 := by
        subst n
        exact productTree_range v hv
      have htz := ht _ hn z hz
      rw [heval, abs_mul, abs_of_nonneg htz.1]
      exact mul_le_of_le_one_right (abs_nonneg _) htz.2
    · intro hzero
      obtain ⟨i, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
      have h0 : ∃ j, z j = 0 := by
        refine ⟨Fin.castAdd p (Fin.castAdd r i), ?_⟩
        dsimp only [z, r, patchFactors]
        rw [Fin.append_left, Fin.append_left]
        exact hi.2
      rw [heval, productTreeAt_zero m k _ hn z hz h0, mul_zero]

end LipschitzApproximation
