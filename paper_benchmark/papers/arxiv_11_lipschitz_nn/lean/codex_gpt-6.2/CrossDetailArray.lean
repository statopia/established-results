import CrossDetailBranch
import Serial

open scoped BigOperators NNReal

namespace LipschitzApproximation

noncomputable def outerRows {n : ℕ} (K : Fin n → ℕ) : List (Fin n → ℕ) :=
  ((Finset.univ : Finset (Lex (∀ i, Fin (K i)))).sort (· ≥ ·)).map
    (fun a i => (ofLex a i).val)

theorem outerRows_order {n : ℕ} (K : Fin n → ℕ) :
    (outerRows K).Pairwise (fun b a => ∃ i, a i < b i) := by
  rw [outerRows, List.pairwise_map]
  exact ((Finset.univ : Finset (Lex (∀ i, Fin (K i)))).sortedGT_sort).pairwise.imp
    (fun h => by
      obtain ⟨j, _, hj⟩ := h
      exact ⟨j, hj⟩)

theorem mem_outerRows {n : ℕ} (K : Fin n → ℕ) (a : ∀ i, Fin (K i)) :
    (fun i => (a i).val) ∈ outerRows K := by
  apply List.mem_map.mpr
  exact ⟨toLex a, by simp, rfl⟩

theorem outerRows_length {n : ℕ} (K : Fin n → ℕ) :
    (outerRows K).length = ∏ i, K i := by
  rw [outerRows, List.length_map, Finset.length_sort, Finset.card_univ]
  simp [Lex, Fintype.card_pi]

private theorem append_head_tail {n : ℕ} (x : Vec (1+n)) :
    Fin.append ![x 0] (secondVec (p := 1) (q := n) x) = x := by
  funext i
  refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
  · intro j
    fin_cases j
    rfl
  · intro j
    simp [secondVec]

theorem uniformOuterCell_exists {n : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 0 < K i)
    {z : Vec n} (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ a : ∀ i, Fin (K i), inOuterCell (fun i => 1/(K i : ℝ)) (fun i => (a i).val) z := by
  choose a ha using fun i => uniformCell_exists (hK i) (hz i)
  exact ⟨a, ha⟩

theorem crossDetailArray {n K₁ : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 0 < K i)
    (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 < B)
    (c : (Fin n → ℕ) → Fin K₁ → ℝ≥0) (hc : ∀ a i, (c a i : ℝ) * (δ/2) ≤ B)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hRv : ∀ j, |cellSignalNormalization (fun i => 1/(K i : ℝ)) B j| ≤ R) :
    let h (i : Fin n) := 1/(K i : ℝ)
    let as := outerRows K
    let data := fun a => scannerRow δ (c a)
    let L := (as.map (fun a => 2 * ((data a).length+1))).sum + ∑ i, 2*K i
    let W := max (4+2*n) (5+n)
    let E := max ((as.map (fun a => rowEnergy h B (data a))).sum / 2) (∑ i, (K i : ℝ)*h i/2)
    let k := Nat.clog 2 (n+1)
    let G := B * (3*Real.sqrt (2*Real.exp 1))^k *
        (Real.sqrt (n+1) * R * ((Real.sqrt 2)^(n+1) * Real.exp E))
    ∃ N : Network (1+n) 1,
      N.depth = 2^n * (L + k*(m+1) + 1) ∧
      N.width ≤ (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ Real.exp ((2:ℝ)^n * G) ∧
      ∀ (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n), x ∈ Set.Icc 0 1 →
        (∀ i, z i ∈ Set.Icc 0 1) → inOuterCell h (fun i => (a i).val) z →
        |N.scalar (Fin.append ![x] z) -
            (∑ j, (c (fun i => (a i).val) j : ℝ) * tent (((j.val : ℝ)+1/2)*δ) δ x) *
              ∏ i, cellHat (h i) (a i).val (z i)| ≤ B * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar (Fin.append ![x] z)| ≤ B := by
  classical
  let h (i : Fin n) := 1/(K i : ℝ)
  let as := outerRows K
  let data := fun a => scannerRow δ (c a)
  let L := (as.map (fun a => 2 * ((data a).length+1))).sum + ∑ i, 2*K i
  let W := max (4+2*n) (5+n)
  let k := Nat.clog 2 (n+1)
  let P := max ((1+n)+(n+1)*W) (9*leafCount k)
  let E := max ((as.map (fun a => rowEnergy h B (data a))).sum / 2) (∑ i, (K i : ℝ)*h i/2)
  let G := B * (3*Real.sqrt (2*Real.exp 1))^k *
    (Real.sqrt (n+1) * R * ((Real.sqrt 2)^(n+1) * Real.exp E))
  let D := L+k*(m+1)
  let e := B * (2^k-1 : ℝ) * mesh (m+1)^2
  have hD : 0 < D := by
    have he : (as.map (fun a => 2 * ((data a).length+1))).sum > 0 := by
      cases hl : as with
      | nil =>
        have h := outerRows_length K
        change as.length = _ at h
        rw [hl, List.length_nil] at h
        exact ((Finset.prod_pos (fun i _ => hK i)).ne' h.symm).elim
      | cons _ _ => simp
    dsimp [D, L]
    omega
  have hh (i : Fin n) : 0 < h i := one_div_pos.mpr (by exact_mod_cast hK i)
  choose F hF using fun r : Fin n → Fin 2 =>
    crossDetailBranch h K hh δ B hδ hB r c hc as (outerRows_order K) m hR hRv
  let Ns := (Finset.univ : Finset (Fin n → Fin 2)).toList.map F
  have hsetup (A : Network (1+n) 1) (ha : A ∈ Ns) :
      0 < A.depth ∧ A.width ≤ P ∧ 0 ≤ B := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hF r).1.symm ▸ hD, (hF r).2.1, hB.le⟩
  have hbound (A : Network (1+n) 1) (ha : A ∈ Ns) (x : Vec (1+n))
      (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : |A.scalar x| ≤ B := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    let z := secondVec (p := 1) (q := n) x
    have hz (i : Fin n) : z i ∈ Set.Icc (0:ℝ) 1 := hx (Fin.natAdd 1 i)
    obtain ⟨a, ha⟩ := uniformOuterCell_exists K hK hz
    have h := (hF r).2.2.2 a (mem_outerRows K a) (x 0) z (hx 0).1 ha
    rw [← append_head_tail x]
    exact h.2.1
  obtain ⟨N, hNL, hNW, hNG, hNE⟩ := serialSum Ns (fun _ => B) hsetup hbound
  refine ⟨N, ?_, hNW, ?_, ?_⟩
  · rw [hNL]
    simp only [Ns, List.map_map, Function.comp_apply, Finset.sum_map_toList]
    simp_rw [fun r => (hF r).1]
    simp [as, Fintype.card_pi]
  · apply hNG.trans
    apply Real.exp_le_exp.mpr
    simp only [Ns, List.map_map, Function.comp_apply, Finset.sum_map_toList]
    calc
      _ ≤ ∑ _ : Fin n → Fin 2, G := Finset.sum_le_sum fun r _ => (hF r).2.2.1
      _ = _ := by simp [G, E, h, k, data, as, Fintype.card_pi, nsmul_eq_mul]
  · intro a x z hx hz hcell
    let input := Fin.append ![x] z
    have hinput (i : Fin (1+n)) : input i ∈ Set.Icc (0:ℝ) 1 := by
      refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
      · intro j
        fin_cases j
        exact hx
      · intro j
        simpa only [input, Fin.append_right] using hz j
    have hN := hNE input hinput
    simp only [Ns, List.map_map, Function.comp_apply, Finset.sum_map_toList] at hN
    let r := parity (fun i => (a i).val)
    have hzero (s : Fin n → Fin 2) (_ : s ∈ Finset.univ) (hs : s ≠ r) :
        (F s).scalar input = 0 :=
      ((hF s).2.2.2 a (mem_outerRows K a) x z hx.1 hcell).2.2 hs
    rw [Finset.sum_eq_single r hzero (by simp)] at hN
    obtain ⟨hloc, hbound, _⟩ := (hF r).2.2.2 a (mem_outerRows K a) x z hx.1 hcell
    rw [if_pos rfl] at hloc
    rw [← hN] at hloc
    exact ⟨by simpa [h, input] using hloc, hN ▸ hbound⟩

end LipschitzApproximation
