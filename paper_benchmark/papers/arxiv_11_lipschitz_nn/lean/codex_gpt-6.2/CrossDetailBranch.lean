import NodalScan
import ScannerNetwork
import ScannerProduct

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private def coordinateRead {d : ℕ} (i : Fin d) : Affine d 1 :=
  ⟨fun _ j => if j = i then 1 else 0, 0⟩

private theorem coordinateRead_eval {d : ℕ} (i : Fin d) (x : Vec d) :
    (coordinateRead i).eval x = ![x i] := by
  funext j
  fin_cases j
  simp [coordinateRead, Affine.eval, Matrix.mulVec, dotProduct, ite_mul]

private theorem coordinateRead_norm {d : ℕ} (i : Fin d) :
    (spectral (coordinateRead i).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  have he := coordinateRead_eval i x
  simp only [Affine.eval, show (coordinateRead i).bias = 0 from rfl, add_zero] at he
  rw [he, Fin.sum_univ_one, Matrix.cons_val_zero, one_pow, one_mul]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private noncomputable def geometryRead {n : ℕ} (h : Vec n) (K : Fin n → ℕ)
    (r : Fin n → Fin 2) (j : Fin n) : Network (1+n) 1 :=
  (cellParityScan (h j) (K j) (r j)).comp (Network.output (coordinateRead (Fin.natAdd 1 j)))

private theorem geometryRead_eval {n : ℕ} (h : Vec n) (K : Fin n → ℕ) (r : Fin n → Fin 2)
    (j : Fin n) (x : ℝ) (z : Vec n) :
    (geometryRead h K r j).scalar (Fin.append ![x] z) =
      (cellParityScan (h j) (K j) (r j)).scalar ![z j] := by
  unfold geometryRead Network.scalar
  rw [Network.eval_comp]
  simp only [Network.eval, coordinateRead_eval, Fin.append_right]

private theorem geometryRead_size {n : ℕ} (h : Vec n) (K : Fin n → ℕ)
    (r : Fin n → Fin 2) (j : Fin n) :
    (geometryRead h K r j).depth = 2*K j ∧ (geometryRead h K r j).width ≤ max 5 (1+n) := by
  have he := cellParityScan_size (h j) (K j) (r j)
  refine ⟨by simpa [geometryRead, Network.depth] using he.1, ?_⟩
  exact (Network.width_comp_le _ _).trans (max_le (he.2.trans (le_max_left _ _))
    (by change max (1+n) 1 ≤ _; omega))

private theorem geometryRead_ssnp {n : ℕ} (h : Vec n) (K : Fin n → ℕ)
    (r : Fin n → Fin 2) (j : Fin n) (hh : 0 ≤ h j) :
    ((geometryRead h K r j).ssnp : ℝ) ≤ Real.exp ((K j : ℝ) * h j / 2) := by
  have hu : ((Network.output (coordinateRead (Fin.natAdd 1 j))).ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (coordinateRead_norm _)
  unfold geometryRead
  apply (Network.ssnp_comp_le_real _ _).trans
  exact (mul_le_mul (cellParityScan_ssnp hh _ _) hu (by positivity) (Real.exp_nonneg _)).trans_eq
    (mul_one _)

noncomputable def cellHat (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 / h * tent (((k : ℝ)+1/2)*h) h x

theorem cellHat_range {h : ℝ} (hh : 0 < h) (a : ℕ) (x : ℝ) :
    cellHat h a x ∈ Set.Icc 0 1 := by
  refine ⟨mul_nonneg (by positivity) (tent_nonneg _ _ _), ?_⟩
  unfold cellHat
  exact (mul_le_mul_of_nonneg_left (tent_le_half hh.le _ _) (by positivity)).trans_eq (by field_simp)

theorem uniformCell_exists {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ k : Fin K, x ∈ Set.Icc ((k.val : ℝ)*(1/K)) (((k.val : ℝ)+1)*(1/K)) := by
  let X : ℝ := K*x
  let m := min ⌊X⌋₊ (K-1)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hX : 0 ≤ X := mul_nonneg hK'.le hx.1
  have hXK : X ≤ K := by simpa [X] using mul_le_of_le_one_right hK'.le hx.2
  have hm : m < K := (min_le_right _ _).trans_lt (Nat.sub_lt hK (by decide))
  have hmX : (m : ℝ) ≤ X :=
    (show (m : ℝ) ≤ (⌊X⌋₊ : ℕ) by exact_mod_cast min_le_left ⌊X⌋₊ (K-1)).trans (Nat.floor_le hX)
  have hXm : X ≤ (m : ℝ) + 1 := by
    by_cases h : ⌊X⌋₊ ≤ K-1
    · simpa [m, min_eq_left h] using (Nat.lt_floor_add_one X).le
    · have he : m+1 = K := by simp [m, min_eq_right (by omega : K-1 ≤ ⌊X⌋₊)]; omega
      have he' : (m : ℝ)+1 = K := by exact_mod_cast he
      rwa [he']
  refine ⟨⟨m, hm⟩, ?_⟩
  simp only [← div_eq_mul_one_div]
  exact ⟨(div_le_iff₀ hK').mpr (by simpa [X, mul_comm] using hmX),
    (le_div_iff₀ hK').mpr (by simpa [X, mul_comm] using hXm)⟩

theorem coefficientScalar_row_value {n K : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (c : (Fin n → ℕ) → Fin K → ℝ≥0)
    (hc : ∀ a i, (c a i : ℝ) * (δ/2) ≤ B)
    (as : List (Fin n → ℕ)) (horder : as.Pairwise (fun b a => ∃ i, a i < b i))
    {a : Fin n → ℕ} (ha : a ∈ as) {x : ℝ} {z : Vec n} (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hcell : inOuterCell h a z) :
    (coefficientScalar h B (parity a) (fun a => scannerRow δ (c a)) as).scalar (Fin.append ![x] z) =
      ∑ i, (c a i : ℝ) * tent (((i.val : ℝ)+1/2)*δ) δ x := by
  rw [coefficientScalar_eval h hh B hB _ _ _ hx hz
    (fun a => scannerRow_candidate_bound hδ (c a) (hc a) x),
    coefficientScan_exact h hh hB _ _ z as horder a ha hcell, scannerRow_exact hδ]
  intro a p hp
  obtain ⟨⟨S, c'⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact scannerRow_candidate_bound hδ (c a) (hc a) x _ hm

noncomputable def scannedCellSignals {n : ℕ} (h : Vec n) (K : Fin n → ℕ) (B : ℝ)
    (r : Fin n → Fin 2) (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) :
    Fin (n+1) → Network (1+n) 1 :=
  Fin.cons (α := fun _ => Network (1+n) 1) (coefficientScalar h B r data as) (geometryRead h K r)

theorem scannedCellSignals_size {n : ℕ} (h : Vec n) (K : Fin n → ℕ) (B : ℝ)
    (r : Fin n → Fin 2) (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ))
    (j : Fin (n+1)) :
    (scannedCellSignals h K B r data as j).depth ≤
      (as.map (fun a => 2 * ((data a).length+1))).sum + ∑ i, 2*K i ∧
      (scannedCellSignals h K B r data as j).width ≤ max (4+2*n) (5+n) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have he := coefficientScalar_size h B r data as
    exact ⟨he.1.trans (Nat.le_add_right _ _), he.2⟩
  · have he := geometryRead_size h K r i
    refine ⟨?_, he.2.trans (by omega)⟩
    rw [scannedCellSignals, Fin.cons_succ, he.1]
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (2*K j)) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)

theorem scannedCellSignals_ssnp {n : ℕ} (h : Vec n) (K : Fin n → ℕ) (B : ℝ)
    (r : Fin n → Fin 2) (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ))
    (hh : ∀ j, 0 ≤ h j) (j : Fin (n+1)) :
    ((scannedCellSignals h K B r data as j).ssnp : ℝ) ≤
      Real.exp (max ((as.map (fun a => rowEnergy h B (data a))).sum / 2)
        (∑ i, (K i : ℝ) * h i / 2)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (coefficientScalar_ssnp h B r data as).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  · refine (geometryRead_ssnp h K r i (hh i)).trans (Real.exp_le_exp.mpr ?_)
    exact (Finset.single_le_sum (f := fun j => (K j : ℝ) * h j / 2)
      (fun j _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hh j)) (by norm_num))
      (Finset.mem_univ i)).trans (le_max_right _ _)

noncomputable def cellSignalNormalization {n : ℕ} (h : Vec n) (B : ℝ) : Vec (n+1) :=
  Fin.cons (α := fun _ => ℝ) B⁻¹ (fun i => 2 / (Real.sqrt (h i) * h i))

theorem crossDetailBranch {n K₁ : ℕ} (h : Vec n) (K : Fin n → ℕ) (hh : ∀ i, 0 < h i)
    (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 < B) (r : Fin n → Fin 2)
    (c : (Fin n → ℕ) → Fin K₁ → ℝ≥0) (hc : ∀ a i, (c a i : ℝ) * (δ/2) ≤ B)
    (as : List (Fin n → ℕ)) (horder : as.Pairwise (fun b a => ∃ i, a i < b i))
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (hRv : ∀ j, |cellSignalNormalization h B j| ≤ R) :
    let data := fun a => scannerRow δ (c a)
    let L := (as.map (fun a => 2 * ((data a).length+1))).sum + ∑ i, 2*K i
    let W := max (4+2*n) (5+n)
    let E := max ((as.map (fun a => rowEnergy h B (data a))).sum / 2) (∑ i, (K i : ℝ)*h i/2)
    let k := Nat.clog 2 (n+1)
    ∃ N : Network (1+n) 1,
      N.depth = L + k*(m+1) ∧ N.width ≤ max ((1+n)+(n+1)*W) (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ B * (3*Real.sqrt (2*Real.exp 1))^k *
        (Real.sqrt (n+1) * R * ((Real.sqrt 2)^(n+1) * Real.exp E)) ∧
      ∀ (a : ∀ i, Fin (K i)), (fun i => (a i).val) ∈ as →
        ∀ (x : ℝ) (z : Vec n), 0 ≤ x → inOuterCell h (fun i => (a i).val) z →
        let input := Fin.append ![x] z
        (|N.scalar input - (if r = parity (fun i => (a i).val) then
            (∑ j, (c (fun i => (a i).val) j : ℝ) * tent (((j.val : ℝ)+1/2)*δ) δ x) *
              ∏ i, cellHat (h i) (a i).val (z i) else 0)| ≤
            B * (2^k-1 : ℝ) * mesh (m+1)^2) ∧
          |N.scalar input| ≤ B ∧ (r ≠ parity (fun i => (a i).val) → N.scalar input = 0) := by
  dsimp only
  let data := fun a => scannerRow δ (c a)
  let L := (as.map (fun a => 2 * ((data a).length+1))).sum + ∑ i, 2*K i
  let W := max (4+2*n) (5+n)
  let E := max ((as.map (fun a => rowEnergy h B (data a))).sum / 2) (∑ i, (K i : ℝ)*h i/2)
  let G : ℝ≥0 := ⟨Real.exp E, Real.exp_nonneg _⟩
  let A := scannedCellSignals h K B r data as
  let v := cellSignalNormalization h B
  obtain ⟨P, hPL, hPW, hPG, hPE⟩ := sharedInputSignals A G
    (fun j => (scannedCellSignals_size h K B r data as j).1)
    (fun j => (scannedCellSignals_size h K B r data as j).2)
    (fun j => NNReal.coe_le_coe.mp (scannedCellSignals_ssnp h K B r data as (fun i => (hh i).le) j)) 0
  obtain ⟨N, hNL, hNW, hNG, hNE⟩ := scaledScannerProduct P v hR hRv B m
  refine ⟨N, hNL.trans (by rw [hPL]), hNW.trans (max_le_max_right _ hPW), ?_, ?_⟩
  · rw [abs_of_pos hB] at hNG
    exact hNG.trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_left hPG (mul_nonneg (Real.sqrt_nonneg _) hR))
  · intro a ha x z hx hcell
    let input := Fin.append ![x] z
    let row := fun i => (a i).val
    have hz (i : Fin n) : 0 ≤ z i :=
      (mul_nonneg (Nat.cast_nonneg _) (hh i).le).trans (hcell i).1
    have hcoeff := coefficientScalar_eval h hh B hB.le r data as hx hz
      (fun a => scannerRow_candidate_bound hδ (c a) (hc a) x)
    have hbounds : (coefficientScalar h B r data as).scalar input ∈ Set.Icc 0 B := by
      rw [hcoeff]
      apply coefficientScan_bounds h hh hB.le
      intro a p hp
      obtain ⟨⟨S, c'⟩, hm, rfl⟩ := List.mem_map.mp hp
      exact scannerRow_candidate_bound hδ (c a) (hc a) x _ hm
    have hgeom (i : Fin n) : (geometryRead h K r i).scalar input =
        if (a i).val % 2 = (r i).val then
          Real.sqrt (h i) * tent ((((a i).val : ℝ)+1/2)*h i) (h i) (z i) else 0 :=
      (geometryRead_eval h K r i x z).trans (cellParityScan_on_cell (hh i).le (a i) (r i) (hcell i))
    have hpos (i : Fin (n+1)) : 0 ≤ (A i).scalar input := by
      refine Fin.cases hbounds.1 (fun j => ?_) i
      change 0 ≤ (geometryRead h K r j).scalar input
      rw [hgeom]
      split
      · exact mul_nonneg (Real.sqrt_nonneg _) (tent_nonneg _ _ _)
      · exact le_rfl
    have hP := hPE input (fun i => by simpa only [Pi.zero_apply, add_zero] using hpos i)
    have hgeom' (i : Fin n) : v i.succ * P.eval input i.succ =
        if (a i).val % 2 = (r i).val then cellHat (h i) (a i).val (z i) else 0 := by
      rw [hP]
      change (2 / (Real.sqrt (h i) * h i)) * (geometryRead h K r i).scalar input = _
      rw [hgeom]
      split
      · unfold cellHat
        field_simp [ne_of_gt (Real.sqrt_pos_of_pos (hh i)), (hh i).ne']
      · simp
    have hP₀ : v 0 * P.eval input 0 =
        B⁻¹ * (coefficientScalar h B r data as).scalar input := by rw [hP]; rfl
    have hPmem (j : Fin (n+1)) : v j * P.eval input j ∈ Set.Icc 0 1 := by
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hP₀]
        exact ⟨mul_nonneg (inv_nonneg.mpr hB.le) hbounds.1,
          (mul_le_mul_of_nonneg_left hbounds.2 (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')⟩
      · rw [hgeom']
        split
        · exact cellHat_range (hh i) _ _
        · exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨hE, hM, hzero⟩ := hNE input hPmem
    have htarget :
        B * (∏ j, v j * P.eval input j) =
          if r = parity row then (∑ j, (c row j : ℝ) * tent (((j.val : ℝ)+1/2)*δ) δ x) *
            ∏ i, cellHat (h i) (a i).val (z i) else 0 := by
      by_cases hr : r = parity row
      · rw [if_pos hr, Fin.prod_univ_succ, hP₀]
        have hC := coefficientScalar_row_value h hh hδ hB.le c hc as horder ha hx hz hcell
        have hr' (i : Fin n) : (a i).val % 2 = (r i).val := by rw [hr]; rfl
        simp_rw [hgeom', hr', if_true]
        rw [← hr] at hC
        rw [show data = _ by rfl, hC]
        rw [← mul_assoc B, ← mul_assoc B, mul_inv_cancel₀ hB.ne', one_mul]
      · rw [if_neg hr]
        have hmis : ∃ i : Fin n, (a i).val % 2 ≠ (r i).val := by
          by_contra! h
          apply hr
          funext i
          exact Fin.ext (h i).symm
        obtain ⟨i, hi⟩ := hmis
        rw [Finset.prod_eq_zero (Finset.mem_univ i.succ) (by rw [hgeom', if_neg hi]), mul_zero]
    refine ⟨by rwa [htarget, abs_of_pos hB] at hE, by simpa [abs_of_pos hB] using hM, ?_⟩
    intro hr
    have hmis : ∃ i : Fin n, (a i).val % 2 ≠ (r i).val := by
      by_contra! h
      apply hr
      funext i
      exact Fin.ext (h i).symm
    obtain ⟨i, hi⟩ := hmis
    exact hzero ⟨i.succ, by rw [hgeom', if_neg hi]⟩

end LipschitzApproximation
