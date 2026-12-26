import MaskedTent
import CoefficientScan

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private theorem sqrt_one_add_le_exp {E : ℝ} (hE : 0 ≤ E) :
    Real.sqrt (1+E) ≤ Real.exp (E/2) := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_nonneg _)
  rw [Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  rw [show ((2 : ℕ) : ℝ) * (E / 2) = E by push_cast; ring]
  exact (Real.add_one_le_exp _).trans_eq' (add_comm _ _)

def outerThreshold {n : ℕ} (h : Vec n) (a : Fin n → ℕ) : Vec n :=
  fun i => (a i : ℝ) * h i

private theorem barrier_mul {n : ℕ} (h : Vec n) (a : Fin n → ℕ) (z : Vec n) (c : ℝ) :
    ∑ i, (c / h i) * relu (outerThreshold h a i - z i) = c * scanBarrier h a z := by
  rw [scanBarrier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold outerThreshold
  ring

noncomputable def scannerReset {n : ℕ} (h : Vec n) (B : ℝ) (a : Fin n → ℕ) :
    Network (1+(1+n)) (1+(1+n)) :=
  multivariateReset (Fin.append ![0] fun i => B / h i) (Fin.append ![0] (outerThreshold h a))

theorem scannerReset_eval {n : ℕ} (h : Vec n) (B : ℝ) (a : Fin n → ℕ)
    {H x : ℝ} {z : Vec n} (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i) :
    (scannerReset h B a).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![min H (B * scanBarrier h a z)] (Fin.append ![x] z) := by
  have hn (i : Fin (1+n)) : 0 ≤ Fin.append ![x] z i := by
    refine Fin.addCases (m := 1) (n := n) ?_ ?_ i
    · intro j
      fin_cases j
      simpa only [Fin.append_left, Matrix.cons_val_zero] using hx
    · intro j
      simpa only [Fin.append_right] using hz j
  rw [scannerReset, multivariateReset_eval _ _ hH hn, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, zero_mul, zero_add, barrier_mul]

noncomputable def scannerInsert {n : ℕ} (h : Vec n) (a : Fin n → ℕ)
    (S : TentStep) (A : ℝ) : Network (1+(1+n)) (1+(1+n)) :=
  multivariateMaskedTent S.coefficient S.center S.meshWidth (fun i => A / h i) (outerThreshold h a)

theorem scannerInsert_eval {n : ℕ} (h : Vec n) (a : Fin n → ℕ) (S : TentStep) (A : ℝ)
    {H x : ℝ} {z : Vec n} (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i) :
    (scannerInsert h a S A).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![maskedUpdate (scanBarrier h a z) H (S.candidate x, A)] (Fin.append ![x] z) := by
  rw [scannerInsert, multivariateMaskedTent_eval _ _ _ _ _ hH hx hz, barrier_mul]
  rfl

noncomputable def scannerEnergy {n : ℕ} (h : Vec n) (A : ℝ) : ℝ :=
  ∑ i, (A / h i)^2

theorem scannerReset_ssnp {n : ℕ} (h : Vec n) (B : ℝ) (a : Fin n → ℕ) :
    ((scannerReset h B a).ssnp : ℝ) ≤ Real.exp (scannerEnergy h B / 2) := by
  have hn : 0 ≤ scannerEnergy h B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (sqrt_one_add_le_exp hn)
  simpa only [scannerReset, Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, scannerEnergy]
    using multivariateReset_ssnp (Fin.append ![0] (fun i => B / h i))
      (Fin.append ![0] (outerThreshold h a))

theorem scannerInsert_ssnp {n : ℕ} (h : Vec n) (a : Fin n → ℕ) (S : TentStep) (A : ℝ) :
    ((scannerInsert h a S A).ssnp : ℝ) ≤ Real.exp ((S.energy + scannerEnergy h A) / 2) := by
  rw [scannerInsert]
  apply (multivariateMaskedTent_ssnp _ _ _ _ _).trans
  rw [add_assoc]
  exact sqrt_one_add_le_exp (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

noncomputable def scannerInsertions {n : ℕ} (h : Vec n) (a : Fin n → ℕ) :
    List (TentStep × ℝ) → Network (1+(1+n)) (1+(1+n))
  | [] => .identity _
  | (S, c) :: Ss => (scannerInsertions h a Ss).comp (scannerInsert h a S c)

theorem scannerInsertions_eval {n : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i)
    (a : Fin n → ℕ) (B : ℝ) (Ss : List (TentStep × ℝ))
    {H x : ℝ} {z : Vec n} (hH : H ∈ Set.Icc 0 B) (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ s ∈ Ss, s.1.candidate x ≤ s.2 ∧ s.2 ∈ Set.Icc 0 B) :
    (scannerInsertions h a Ss).eval (Fin.append ![H] (Fin.append ![x] z)) =
      Fin.append ![maskedInsertions (scanBarrier h a z)
        (Ss.map fun (S, c) => (S.candidate x, c)) H] (Fin.append ![x] z) := by
  induction Ss generalizing H with
  | nil => simp [scannerInsertions, Network.identity, Network.eval, Affine.eval, maskedInsertions]
  | cons s Ss ih =>
    rcases s with ⟨S, c⟩
    have hhead := hs (S,c) List.mem_cons_self
    rw [scannerInsertions, Network.eval_comp, scannerInsert_eval h a S c hH.1 hx hz]
    apply ih
    · exact maskedUpdate_mem (scanBarrier_nonneg hh a z) hH hhead.1 hhead.2
    · exact fun s h => hs s (List.mem_cons_of_mem _ h)

theorem scannerInsertions_size {n : ℕ} (h : Vec n) (a : Fin n → ℕ) (Ss : List (TentStep × ℝ)) :
    (scannerInsertions h a Ss).depth = 2 * Ss.length ∧
      (scannerInsertions h a Ss).width ≤ max (4+2*n) (5+n) := by
  induction Ss with
  | nil => simp [scannerInsertions, Network.identity, Network.depth, Network.width]; omega
  | cons s Ss ih =>
    rcases s with ⟨S, c⟩
    rw [scannerInsertions]
    have hs := multivariateMaskedTent_size S.coefficient S.center S.meshWidth
      (fun i => c / h i) (outerThreshold h a)
    refine ⟨?_, (Network.width_comp_le _ _).trans (max_le ih.2 hs.2)⟩
    rw [Network.depth_comp, ih.1, show (scannerInsert h a S c).depth = 2 from hs.1]
    simp [Nat.mul_succ]

theorem scannerInsertions_ssnp {n : ℕ} (h : Vec n) (a : Fin n → ℕ) (Ss : List (TentStep × ℝ)) :
    ((scannerInsertions h a Ss).ssnp : ℝ) ≤
      Real.exp ((Ss.map (fun (S, c) => S.energy + scannerEnergy h c)).sum / 2) := by
  induction Ss with
  | nil =>
    simpa [scannerInsertions, Network.identity] using
      (NNReal.coe_le_coe.mpr ((Network.ssnp_output_le (⟨1, 0⟩ : Affine (1+(1+n)) (1+(1+n)))).trans
        (spectral_one_le _)))
  | cons s Ss ih =>
    rcases s with ⟨S, c⟩
    rw [scannerInsertions]
    have he := (Network.ssnp_comp_le_real _ _).trans
      (mul_le_mul ih (scannerInsert_ssnp h a S c) (by positivity) (by positivity))
    simpa only [List.map_cons, List.sum_cons, add_div, ← Real.exp_add, add_comm] using he

noncomputable def coefficientNetwork {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) :
    List (Fin n → ℕ) → Network (1+(1+n)) (1+(1+n))
  | [] => .identity _
  | a :: as =>
    let before := coefficientNetwork h B r data as
    if r = parity a then (scannerInsertions h a (data a)).comp ((scannerReset h B a).comp before)
    else before

theorem coefficientNetwork_eval {n : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i)
    (B : ℝ) (hB : 0 ≤ B) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ))
    {x : ℝ} {z : Vec n} (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ a, ∀ S ∈ data a, S.1.candidate x ≤ S.2 ∧ S.2 ∈ Set.Icc 0 B) :
    (coefficientNetwork h B r data as).eval (Fin.append ![0] (Fin.append ![x] z)) =
      Fin.append ![coefficientScan h B
        (fun a => (data a).map fun (S, c) => (S.candidate x, c)) z as r] (Fin.append ![x] z) := by
  let cv (a : Fin n → ℕ) := (data a).map fun (S, c) => (S.candidate x, c)
  have hcv (a : Fin n → ℕ) (p : ℝ × ℝ) (hp : p ∈ cv a) :
      p.1 ≤ p.2 ∧ p.2 ∈ Set.Icc 0 B := by
    obtain ⟨⟨S, c⟩, h, rfl⟩ := List.mem_map.mp hp
    exact hs a (S,c) h
  change _ = Fin.append ![coefficientScan h B cv z as r] _
  induction as with
  | nil => simp [coefficientNetwork, Network.identity, Network.eval, Affine.eval, coefficientScan]
  | cons a as ih =>
    by_cases he : r = parity a
    · simp only [coefficientNetwork, coefficientScan, if_pos he, Network.eval_comp, ih]
      have hstate := coefficientScan_bounds h hh hB cv hcv z as r
      rw [scannerReset_eval h B a hstate.1 hx hz]
      have hm : min (coefficientScan h B cv z as r) (B * scanBarrier h a z) ∈ Set.Icc 0 B :=
        ⟨le_min hstate.1 (mul_nonneg hB (scanBarrier_nonneg hh a z)),
          (min_le_left _ _).trans hstate.2⟩
      exact scannerInsertions_eval h hh a B (data a) hm hx hz (hs a)
    · simpa only [coefficientNetwork, coefficientScan, he, if_false] using ih

theorem coefficientNetwork_exact {n : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i) {B : ℝ} (hB : 0 ≤ B)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ))
    (horder : as.Pairwise (fun b a => ∃ i, a i < b i))
    {x : ℝ} {z : Vec n} (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ a, ∀ S ∈ data a, S.1.candidate x ≤ S.2 ∧ S.2 ∈ Set.Icc 0 B)
    {a : Fin n → ℕ} (ha : a ∈ as) (hcell : inOuterCell h a z) :
    (coefficientNetwork h B (parity a) data as).eval (Fin.append ![0] (Fin.append ![x] z)) =
      Fin.append ![maskedInsertions 0 ((data a).map fun (S, c) => (S.candidate x, c)) 0]
        (Fin.append ![x] z) := by
  rw [coefficientNetwork_eval h hh B hB _ data as hx hz hs,
    coefficientScan_exact h hh hB _ _ z as horder a ha hcell]
  intro a p hp
  obtain ⟨⟨S, c⟩, he, rfl⟩ := List.mem_map.mp hp
  exact hs a (S,c) he

private theorem maskedInsertions_zero_eq_sum (qs : List (ℝ × ℝ)) {H : ℝ} (hH : 0 ≤ H)
    (hHq : ∀ p ∈ qs, H = 0 ∨ relu p.1 = 0)
    (hdis : qs.Pairwise (fun p q => relu p.1 = 0 ∨ relu q.1 = 0)) :
    maskedInsertions 0 qs H = H + (qs.map fun p => relu p.1).sum := by
  induction qs generalizing H with
  | nil => simp [maskedInsertions]
  | cons p qs ih =>
    obtain ⟨hp, hdis'⟩ := List.pairwise_cons.mp hdis
    have hhead := hHq p List.mem_cons_self
    have he : maskedUpdate 0 H p = H + relu p.1 := by
      simp only [maskedUpdate, mul_zero, sub_zero]
      rcases hhead with rfl | hh
      · simp [relu, max_comm]
      · have h0 : p.1 ≤ 0 := (le_max_left p.1 0).trans_eq hh
        rw [max_eq_left (h0.trans hH), hh, add_zero]
    have ht (q : ℝ × ℝ) (hq : q ∈ qs) : H + relu p.1 = 0 ∨ relu q.1 = 0 := by
      rcases hHq q (List.mem_cons_of_mem _ hq), hp q hq with ⟨rfl | hz, he | hz'⟩
      · exact Or.inl (by simp [he])
      · exact Or.inr hz'
      · exact Or.inr hz
      · exact Or.inr hz
    rw [maskedInsertions, List.foldl_cons, he]
    have hnonneg : 0 ≤ H + relu p.1 := add_nonneg hH (le_max_right _ _)
    rw [show qs.foldl (maskedUpdate 0) (H + relu p.1) =
      maskedInsertions 0 qs (H + relu p.1) from rfl, ih hnonneg ht hdis']
    simp [add_assoc]

noncomputable def scannerRow {K : ℕ} (h : ℝ) (c : Fin K → ℝ≥0) : List (TentStep × ℝ) :=
  List.ofFn fun i => (gridTentStep h i.val (c i), (c i : ℝ) * (h/2))

theorem scannerRow_candidate_bound {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (c : Fin K → ℝ≥0) {B : ℝ} (hc : ∀ i, (c i : ℝ) * (h/2) ≤ B)
    (x : ℝ) (S : TentStep × ℝ) (hS : S ∈ scannerRow h c) :
    S.1.candidate x ≤ S.2 ∧ S.2 ∈ Set.Icc 0 B := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
  simp only [TentStep.candidate, gridTentStep, tentCandidate_eq]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) (c i).coe_nonneg,
    mul_nonneg (c i).coe_nonneg (by positivity), hc i⟩

theorem scannerRow_exact {K : ℕ} {h : ℝ} (hh : 0 ≤ h) (c : Fin K → ℝ≥0) (x : ℝ) :
    maskedInsertions 0 ((scannerRow h c).map fun (S, a) => (S.candidate x, a)) 0 =
      ∑ i, (c i : ℝ) * tent (((i.val : ℝ)+1/2)*h) h x := by
  have hd : ((scannerRow h c).map fun (S, a) => (S.candidate x, a)).Pairwise
      (fun p q => relu p.1 = 0 ∨ relu q.1 = 0) := by
    simp only [scannerRow, List.map_ofFn, List.pairwise_ofFn, Function.comp_apply]
    intro i j hij
    exact gridTent_disjoint hh (Nat.ne_of_lt hij) _ _
  rw [maskedInsertions_zero_eq_sum _ le_rfl (fun _ _ => Or.inl rfl) hd, zero_add]
  simp only [scannerRow, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  exact (gridTentStep h i.val (c i)).value_eq x

theorem coefficientNetwork_size {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) :
    (coefficientNetwork h B r data as).depth ≤ (as.map (fun a => 2 * ((data a).length+1))).sum ∧
      (coefficientNetwork h B r data as).width ≤ max (4+2*n) (5+n) := by
  induction as with
  | nil => simp [coefficientNetwork, Network.identity, Network.width, Network.depth]; omega
  | cons a as ih =>
    by_cases he : r = parity a
    · simp only [coefficientNetwork, if_pos he, Network.depth_comp, List.map_cons, List.sum_cons]
      have hr := multivariateReset_size (Fin.append ![0] fun i => B / h i)
        (Fin.append ![0] (outerThreshold h a))
      have hw : (scannerReset h B a).width ≤ max (4+2*n) (5+n) := hr.2.trans (by omega)
      have hI := scannerInsertions_size h a (data a)
      refine ⟨?_, (Network.width_comp_le _ _).trans
        (max_le hI.2 ((Network.width_comp_le _ _).trans (max_le hw ih.2)))⟩
      rw [hI.1, show (scannerReset h B a).depth = 2 from hr.1]
      omega
    · simp only [coefficientNetwork, if_neg he, List.map_cons, List.sum_cons]
      exact ⟨ih.1.trans (Nat.le_add_left _ _), ih.2⟩

noncomputable def rowEnergy {n : ℕ} (h : Vec n) (B : ℝ) (row : List (TentStep × ℝ)) : ℝ :=
  scannerEnergy h B + (row.map (fun (S, c) => S.energy + scannerEnergy h c)).sum

theorem coefficientNetwork_ssnp {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) :
    ((coefficientNetwork h B r data as).ssnp : ℝ) ≤
      Real.exp ((as.map (fun a => rowEnergy h B (data a))).sum / 2) := by
  induction as with
  | nil =>
    simpa [coefficientNetwork, Network.identity] using
      (NNReal.coe_le_coe.mpr ((Network.ssnp_output_le (⟨1, 0⟩ : Affine (1+(1+n)) (1+(1+n)))).trans
        (spectral_one_le _)))
  | cons a as ih =>
    by_cases he : r = parity a
    · simp only [coefficientNetwork, if_pos he]
      refine (Network.ssnp_comp_le_real _ _).trans ((mul_le_mul (scannerInsertions_ssnp h a (data a))
        ((Network.ssnp_comp_le_real _ _).trans (mul_le_mul (scannerReset_ssnp h B a) ih
          (by positivity) (by positivity))) (by positivity) (by positivity)).trans_eq ?_)
      simp only [List.map_cons, List.sum_cons, rowEnergy, ← Real.exp_add]
      congr 1
      ring
    · simp only [coefficientNetwork, if_neg he, List.map_cons, List.sum_cons]
      apply ih.trans
      apply Real.exp_le_exp.mpr
      have hf : ∀ c, 0 ≤ scannerEnergy h c := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr : 0 ≤ rowEnergy h B (data a) := add_nonneg (hf _) (List.sum_nonneg (fun x hx => by
        obtain ⟨⟨S,c⟩, _, rfl⟩ := List.mem_map.mp hx
        exact add_nonneg (sq_nonneg _) (hf c)))
      linarith

private def coefficientInput (d : ℕ) : Affine d (1+d) :=
  ⟨Fin.append (fun _ : Fin 1 => 0) (1 : Matrix (Fin d) (Fin d) ℝ), 0⟩

private def coefficientOutput (d : ℕ) : Affine (1+d) 1 :=
  ⟨fun _ j => if j = 0 then 1 else 0, 0⟩

private theorem coefficientInput_mulVec (d : ℕ) (x : Vec d) :
    (coefficientInput d).weight *ᵥ x = Fin.append ![0] x := by
  funext i
  refine Fin.addCases (m := 1) (n := d) ?_ ?_ i
  · intro j
    fin_cases j
    simp [coefficientInput, Matrix.mulVec, dotProduct]
  · intro j
    change Fin.append (fun _ : Fin 1 => (0 : Vec d)) (1 : Matrix (Fin d) (Fin d) ℝ)
      (Fin.natAdd 1 j) ⬝ᵥ x = _
    rw [Fin.append_right, Fin.append_right]
    simp [dotProduct, Matrix.one_apply]

private theorem coefficientInput_norm (d : ℕ) : (spectral (coefficientInput d).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  rw [coefficientInput_mulVec, Fin.sum_univ_add, Fin.sum_univ_one]
  simp

private theorem coefficientOutput_mulVec (d : ℕ) (x : Vec (1+d)) :
    (coefficientOutput d).weight *ᵥ x = ![x 0] := by
  funext i
  fin_cases i
  simp [coefficientOutput, Matrix.mulVec, dotProduct, ite_mul]

private theorem coefficientOutput_norm (d : ℕ) : (spectral (coefficientOutput d).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  rw [coefficientOutput_mulVec, Fin.sum_univ_one, Matrix.cons_val_zero, one_pow, one_mul]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ 0)

noncomputable def coefficientScalar {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) : Network (1+n) 1 :=
  (Network.output (coefficientOutput (1+n))).comp
    ((coefficientNetwork h B r data as).comp (Network.output (coefficientInput (1+n))))

theorem coefficientScalar_eval {n : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i)
    (B : ℝ) (hB : 0 ≤ B) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ))
    {x : ℝ} {z : Vec n} (hx : 0 ≤ x) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ a, ∀ S ∈ data a, S.1.candidate x ≤ S.2 ∧ S.2 ∈ Set.Icc 0 B) :
    (coefficientScalar h B r data as).scalar (Fin.append ![x] z) =
      coefficientScan h B (fun a => (data a).map fun (S, c) => (S.candidate x, c)) z as r := by
  rw [coefficientScalar, Network.scalar, Network.eval_comp, Network.eval_comp]
  simp only [Network.eval, Affine.eval, coefficientInput_mulVec, show
    (coefficientInput (1+n)).bias = 0 from rfl, add_zero]
  rw [coefficientNetwork_eval h hh B hB r data as hx hz hs, coefficientOutput_mulVec]
  simp only [show (coefficientOutput (1+n)).bias = 0 from rfl, add_zero, Matrix.cons_val_zero]
  change Fin.append ![coefficientScan h B _ z as r] (Fin.append ![x] z)
    (Fin.castAdd (1+n) (0 : Fin 1)) = _
  simp only [Fin.append_left, Matrix.cons_val_zero]

theorem coefficientScalar_size {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) :
    (coefficientScalar h B r data as).depth ≤ (as.map (fun a => 2 * ((data a).length+1))).sum ∧
      (coefficientScalar h B r data as).width ≤ max (4+2*n) (5+n) := by
  have hS := coefficientNetwork_size h B r data as
  refine ⟨by simpa [coefficientScalar, Network.depth] using hS.1, ?_⟩
  unfold coefficientScalar
  apply (Network.width_comp_le _ _).trans
  apply max_le (by simp [Network.width]; omega)
  exact (Network.width_comp_le _ _).trans (max_le hS.2 (by simp [Network.width]; omega))

theorem coefficientScalar_ssnp {n : ℕ} (h : Vec n) (B : ℝ) (r : Fin n → Fin 2)
    (data : (Fin n → ℕ) → List (TentStep × ℝ)) (as : List (Fin n → ℕ)) :
    ((coefficientScalar h B r data as).ssnp : ℝ) ≤
      Real.exp ((as.map (fun a => rowEnergy h B (data a))).sum / 2) := by
  have hI : ((Network.output (coefficientInput (1+n))).ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (coefficientInput_norm _)
  have hO : ((Network.output (coefficientOutput (1+n))).ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (coefficientOutput_norm _)
  apply (Network.ssnp_comp_le_real _ _).trans
  refine (mul_le_mul hO ((Network.ssnp_comp_le_real _ _).trans
    (mul_le_mul (coefficientNetwork_ssnp h B r data as) hI (by positivity)
      (Real.exp_nonneg _))) (by positivity) zero_le_one).trans_eq ?_
  simp

end LipschitzApproximation
