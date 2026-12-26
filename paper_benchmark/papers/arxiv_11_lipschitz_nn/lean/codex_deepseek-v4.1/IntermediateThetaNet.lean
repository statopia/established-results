import IntermediateTheta
import AtBridge
import FactorChain
import ScannerCertificates

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LipschitzNN

/-! ## Exact nodal scans for the theta factors -/

noncomputable def thetaNodalStepList (q K : ℕ) (i : Fin q) :
    List (Scan.SigBlock (NodalState q q)) :=
  (List.finRange (K + 1)).map fun m =>
    nodalStep (d := q) (q := q) (K := K) id i m

noncomputable def thetaNodalSteps (q K : ℕ) :
    List (Scan.SigBlock (NodalState q q)) :=
  (List.finRange q).flatMap (thetaNodalStepList q K)

noncomputable def thetaNodalChain (q K : ℕ) :
    Scan.SigBlock (NodalState q q) :=
  Scan.chainList (Scan.idSig (NodalState q q)) (thetaNodalSteps q K)

lemma thetaNodalStepList_evalBlocks_eq (q K : ℕ) (i : Fin q)
    (z : NodalState q q → ℝ) :
    Scan.evalBlocks (thetaNodalStepList q K i) z =
      (List.finRange (K + 1)).foldl (fun y m =>
        (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) z := by
  simp [Scan.evalBlocks, thetaNodalStepList, List.foldl_map]

lemma thetaNodalStep_nonneg (q K : ℕ) (i : Fin q)
    (m : Fin (K + 1)) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z u := by
  classical
  change ∀ u, 0 ≤ (Scan.tentSigOn
    (nodalHState i (decide (m.val % 2 = 1)))
    (nodalXState (q := q) (id i))
    (nodalHState_ne_xState i (decide (m.val % 2 = 1)) (id i))
    (Real.sqrt ((K : ℝ)⁻¹)) ((m.val : ℝ) * (K : ℝ)⁻¹)
    (((2 : ℕ) : ℝ) * (K : ℝ)⁻¹)).evalVec z u
  exact Scan.tentSigOn_nonneg _ _ _ _ _ _ z hz (Real.sqrt_nonneg _)

lemma thetaNodalStep_preserve_of_ne (q K : ℕ) (i : Fin q)
    (m : Fin (K + 1)) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) {u : NodalState q q}
    (hu : u ≠ nodalHState i (decide (m.val % 2 = 1))) :
    (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z u = z u := by
  classical
  change (Scan.tentSigOn
    (nodalHState i (decide (m.val % 2 = 1)))
    (nodalXState (q := q) (id i))
    (nodalHState_ne_xState i (decide (m.val % 2 = 1)) (id i))
    (Real.sqrt ((K : ℝ)⁻¹)) ((m.val : ℝ) * (K : ℝ)⁻¹)
    (((2 : ℕ) : ℝ) * (K : ℝ)⁻¹)).evalVec z u = z u
  rw [Scan.tentSigOn_eval (x := z) (hx := hz) (hc0 := Real.sqrt_nonneg _)]
  simp [Function.update, hu]

lemma thetaNodalStep_preserve_H_of_ne (q K : ℕ) (i j : Fin q)
    (γ : Bool) (m : Fin (K + 1)) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) (hj : j ≠ i) :
    (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z
        (nodalHState j γ) = z (nodalHState j γ) := by
  refine thetaNodalStep_preserve_of_ne (q := q) (K := K) (i := i) (m := m)
    (z := z) (u := nodalHState j γ) hz ?_
  intro h
  apply hj
  have := congrArg (fun u : NodalState q q => match u with
    | Sum.inl _ => none
    | Sum.inr p => some p.1) h
  simpa [nodalHState] using this

lemma thetaNodalNodes_fold_H (q K : ℕ) (hK : 0 < K) (i : Fin q) (γ : Bool)
    (L : List (Fin (K + 1))) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) :
    let x0 := z (nodalXState (q := q) i)
    let h32 : ℝ := ((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)
    (L.foldl (fun y m =>
      (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) z)
        (nodalHState i γ) =
      L.foldl (fun b m => if decide (m.val % 2 = 1) = γ then
        max b (h32 * interpNodeHat K m.val x0) else b)
        (z (nodalHState i γ)) := by
  induction L generalizing z with
  | nil => simp
  | cons m ms ih =>
      let y := (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z
      have hy : ∀ u, 0 ≤ y u := thetaNodalStep_nonneg q K i m hz
      have hyx : y (nodalXState (q := q) i) = z (nodalXState (q := q) i) := by
        refine thetaNodalStep_preserve_of_ne (q := q) (K := K) (i := i) (m := m)
          (z := z) (u := nodalXState (q := q) i) hz ?_
        exact (nodalHState_ne_xState i _ i).symm
      have hstep : y (nodalHState i γ) =
          if decide (m.val % 2 = 1) = γ then
            max (z (nodalHState i γ))
              ((((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)) * interpNodeHat K m.val
                (z (nodalXState (q := q) i)))
          else z (nodalHState i γ) := by
        dsimp only [y]
        rw [nodalStep_eval (d := q) (q := q) (K := K) hK id i m z hz]
        by_cases hp : decide (m.val % 2 = 1) = γ
        · have hupd : (nodalHState (d := q) i γ) =
              nodalHState (d := q) i (decide (m.val % 2 = 1)) := by
            simp [nodalHState, hp]
          rw [hupd, Function.update_self]
          simp [hp]
        · have hne : (nodalHState (d := q) i γ) ≠
              nodalHState (d := q) i (decide (m.val % 2 = 1)) := by
            intro h
            apply hp
            have := congrArg (fun u : NodalState q q => match u with
              | Sum.inl _ => none
              | Sum.inr p => some p.2) h
            simpa [nodalHState] using this.symm
          simp [Function.update, hp, hne]
      change (ms.foldl (fun y m =>
        (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) y)
          (nodalHState i γ) = _
      rw [ih hy]
      simp only [List.foldl_cons]
      rw [hyx, hstep]

lemma thetaNodalStepList_preserve_other (q K : ℕ) (i : Fin q)
    (L : List (Fin (K + 1))) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) {u : NodalState q q}
    (hu0 : u ≠ nodalHState i false) (hu1 : u ≠ nodalHState i true) :
    (L.foldl (fun y m =>
      (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) z) u = z u := by
  induction L generalizing z with
  | nil => rfl
  | cons m ms ih =>
      let y := (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z
      have hy : ∀ v, 0 ≤ y v := thetaNodalStep_nonneg q K i m hz
      have hpres : y u = z u := by
        refine thetaNodalStep_preserve_of_ne (q := q) (K := K) (i := i) (m := m)
          (z := z) (u := u) hz ?_
        cases h : decide (m.val % 2 = 1)
        · simpa [h] using hu0
        · simpa [h] using hu1
      change (ms.foldl (fun y m =>
        (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) y) u = z u
      rw [ih hy, hpres]

lemma thetaNodalStepList_nonneg_eval (q K : ℕ) (i : Fin q)
    {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ Scan.evalBlocks (thetaNodalStepList q K i) z u := by
  classical
  rw [thetaNodalStepList_evalBlocks_eq]
  induction (List.finRange (K + 1)) generalizing z with
  | nil => simpa using hz
  | cons m ms ih =>
      let y := (nodalStep (d := q) (q := q) (K := K) id i m).evalVec z
      have hy : ∀ u, 0 ≤ y u := thetaNodalStep_nonneg q K i m hz
      change ∀ u, 0 ≤ (ms.foldl (fun y m =>
        (nodalStep (d := q) (q := q) (K := K) id i m).evalVec y) y) u
      exact ih hy

lemma thetaNodalStepList_preserve_x (q K : ℕ) (i j : Fin q)
    {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u) :
    Scan.evalBlocks (thetaNodalStepList q K i) z (nodalXState (q := q) j) =
      z (nodalXState (q := q) j) := by
  classical
  rw [thetaNodalStepList_evalBlocks_eq]
  exact thetaNodalStepList_preserve_other q K i (List.finRange (K + 1)) hz
    (nodalHState_ne_xState i false j).symm (nodalHState_ne_xState i true j).symm

lemma thetaNodalStepList_preserve_H_of_ne (q K : ℕ) (i j : Fin q)
    (γ : Bool) (hj : j ≠ i) {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u) :
    Scan.evalBlocks (thetaNodalStepList q K i) z (nodalHState j γ) =
      z (nodalHState j γ) := by
  classical
  rw [thetaNodalStepList_evalBlocks_eq]
  exact thetaNodalStepList_preserve_other q K i (List.finRange (K + 1)) hz (by
    intro h
    apply hj
    have := congrArg (fun u : NodalState q q => match u with
      | Sum.inl _ => none
      | Sum.inr p => some p.1) h
    simpa [nodalHState] using this) (by
    intro h
    apply hj
    have := congrArg (fun u : NodalState q q => match u with
      | Sum.inl _ => none
      | Sum.inr p => some p.1) h
    simpa [nodalHState] using this)

lemma thetaNodalStepList_eval (q K : ℕ) (hK : 0 < K) (i : Fin q)
    {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hx0 : 0 ≤ z (nodalXState (q := q) i))
    (hx1 : z (nodalXState (q := q) i) ≤ 1) :
    let z' := Scan.evalBlocks (thetaNodalStepList q K i) z
    (∀ u, 0 ≤ z' u) ∧
    z' (nodalXState (q := q) i) = z (nodalXState (q := q) i) ∧
    (∀ γ : Bool, z' (nodalHState i γ) =
      max (z (nodalHState i γ))
        ((((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)) * interpHat K γ
          (z (nodalXState (q := q) i)))) ∧
    (∀ j : Fin q, j ≠ i → ∀ γ : Bool,
      z' (nodalHState j γ) = z (nodalHState j γ)) := by
  classical
  let x0 : ℝ := z (nodalXState (q := q) i)
  let L := List.finRange (K + 1)
  obtain ⟨k, t, hxK, ht0, ht1⟩ := exists_interp_cell (K := K) hK hx0 hx1
  let z' := Scan.evalBlocks (thetaNodalStepList q K i) z
  have hnonneg : ∀ u, 0 ≤ z' u := thetaNodalStepList_nonneg_eval q K i hz
  have hxpres : z' (nodalXState (q := q) i) = z (nodalXState (q := q) i) :=
    thetaNodalStepList_preserve_x q K i i hz
  have hH : ∀ γ : Bool, z' (nodalHState i γ) = max (z (nodalHState i γ))
      ((((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)) * interpHat K γ x0) := by
    intro γ
    dsimp only [z']
    rw [thetaNodalStepList_evalBlocks_eq]
    rw [thetaNodalNodes_fold_H q K hK i γ L hz]
    exact foldParity_eq_interpHat hK hxK ht0 ht1 γ
      (b := z (nodalHState i γ)) (le_trans (by norm_num) (hz (nodalHState i γ)))
  have hHother : ∀ j : Fin q, j ≠ i → ∀ γ : Bool,
      z' (nodalHState j γ) = z (nodalHState j γ) :=
    fun j hj γ => thetaNodalStepList_preserve_H_of_ne q K i j γ hj hz
  exact ⟨hnonneg, hxpres, hH, hHother⟩

lemma thetaNodalCoordFold_nonneg (q K : ℕ) (M : List (Fin q))
    {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (M.foldl (fun y i => Scan.evalBlocks (thetaNodalStepList q K i) y) z) u := by
  induction M generalizing z with
  | nil => simpa using hz
  | cons i is ih =>
      let z1 := Scan.evalBlocks (thetaNodalStepList q K i) z
      have hz1 : ∀ u, 0 ≤ z1 u := thetaNodalStepList_nonneg_eval q K i hz
      change ∀ u, 0 ≤ (is.foldl (fun y i =>
        Scan.evalBlocks (thetaNodalStepList q K i) y) z1) u
      exact ih hz1

lemma thetaNodalList_eval (q K : ℕ) (hK : 0 < K)
    (M : List (Fin q)) (hnd : M.Nodup)
    (xA : Fin q → ℝ) (hx0 : ∀ i, 0 ≤ xA i) (hx1 : ∀ i, xA i ≤ 1)
    {z : NodalState q q → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hxz : ∀ j, z (nodalXState (q := q) j) = xA j)
    (hzero : ∀ i ∈ M, ∀ γ : Bool, z (nodalHState i γ) = 0) :
    let z' := Scan.evalBlocks (M.flatMap (thetaNodalStepList q K)) z
    (∀ u, 0 ≤ z' u) ∧
    (∀ j, z' (nodalXState (q := q) j) = xA j) ∧
    (∀ i ∈ M, ∀ γ, z' (nodalHState i γ) =
      (((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)) * interpHat K γ (xA i)) ∧
    (∀ i ∉ M, ∀ γ, z' (nodalHState i γ) = z (nodalHState i γ)) := by
  classical
  induction M generalizing z with
  | nil =>
      dsimp only
      simp only [List.flatMap_nil, Scan.evalBlocks]
      refine ⟨hz, hxz, ?_, ?_⟩
      · intro i hi; cases hi
      · intro i _ γ; rfl
  | cons i is ih =>
      have hinot : i ∉ is := (List.nodup_cons.mp hnd).1
      have hndTail : is.Nodup := (List.nodup_cons.mp hnd).2
      let z1 := Scan.evalBlocks (thetaNodalStepList q K i) z
      have hiStep := thetaNodalStepList_eval q K hK i hz
        (by rw [hxz i]; exact hx0 i) (by rw [hxz i]; exact hx1 i)
      dsimp only at hiStep
      rcases hiStep with ⟨hz1, hxzi, hHi, hHother⟩
      have hxz1 : ∀ j, z1 (nodalXState (q := q) j) = xA j := by
        intro j
        dsimp only [z1]
        rw [thetaNodalStepList_preserve_x q K i j hz, hxz j]
      have hzero1 : ∀ j ∈ is, ∀ γ, z1 (nodalHState j γ) = 0 := by
        intro j hj γ
        have hji : j ≠ i := by
          intro hEq; subst hEq; exact hinot hj
        dsimp only [z1]
        rw [hHother j hji γ]
        exact hzero j (by simp [hj]) γ
      have hIH := ih hndTail hz1 hxz1 hzero1
      rcases hIH with ⟨hz2, hx2, hHmem, hHout⟩
      have hflat : Scan.evalBlocks ((i :: is).flatMap (thetaNodalStepList q K)) z =
          Scan.evalBlocks (is.flatMap (thetaNodalStepList q K)) z1 := by
        rw [List.flatMap_cons, Scan.evalBlocks_append]
      dsimp only
      rw [hflat]
      refine ⟨hz2, hx2, ?_, ?_⟩
      · intro j hj γ
        rcases List.mem_cons.mp hj with rfl | hjtail
        · have hjnot : j ∉ is := hinot
          rw [hHout j hjnot γ]
          rw [hHi γ, hxz j]
          have hzj : z (nodalHState j γ) = 0 := hzero j (by simp) γ
          rw [hzj, max_eq_right (mul_nonneg
            (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) _)
            (interpHat_nonneg K γ (xA j)))]
        · exact hHmem j hjtail γ
      · intro j hj γ
        have hji : j ≠ i := by
          intro hEq; subst hEq; exact hj (by simp)
        have hjnot : j ∉ is := by
          intro hmem; exact hj (by simp [hmem])
        rw [hHout j hjnot γ]
        exact hHother j hji γ

lemma thetaNodalSteps_eval (q K : ℕ) (hK : 0 < K)
    (xA : Fin q → ℝ) (hx0 : ∀ i, 0 ≤ xA i) (hx1 : ∀ i, xA i ≤ 1) :
    let z := Scan.evalBlocks (thetaNodalSteps q K) (nodalInit (q := q) xA)
    (∀ u, 0 ≤ z u) ∧
    (∀ j, z (nodalXState (q := q) j) = xA j) ∧
    (∀ i γ, z (nodalHState i γ) =
      (((K : ℝ)⁻¹) ^ (3 / 2 : ℝ)) * interpHat K γ (xA i)) := by
  classical
  let z0 := nodalInit (q := q) xA
  have hz0 : ∀ u, 0 ≤ z0 u := nodalInit_nonneg hx0
  have hxz : ∀ j, z0 (nodalXState (q := q) j) = xA j := by intro j; rfl
  have hzero : ∀ i ∈ List.finRange q, ∀ γ, z0 (nodalHState i γ) = 0 := by
    intro i _ γ; rfl
  have h := thetaNodalList_eval q K hK (List.finRange q) (List.nodup_finRange q)
    xA hx0 hx1 hz0 hxz hzero
  simpa [thetaNodalSteps] using h

lemma mem_thetaNodalSteps {q K : ℕ} {B : Scan.SigBlock (NodalState q q)} :
    B ∈ thetaNodalSteps q K ↔
      ∃ (i : Fin q) (m : Fin (K + 1)),
        B = nodalStep (d := q) (q := q) (K := K) id i m := by
  constructor
  · intro hB
    rcases List.mem_flatMap.mp hB with ⟨i, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨m, _, rfl⟩
    exact ⟨i, m, rfl⟩
  · rintro ⟨i, m, rfl⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩⟩

lemma thetaNodalChain_eval (q K : ℕ) {z : NodalState q q → ℝ}
    (hz : ∀ u, 0 ≤ z u) :
    (thetaNodalChain q K).evalVec z = Scan.evalBlocks (thetaNodalSteps q K) z := by
  classical
  apply Scan.evalBlocks_chainList (thetaNodalSteps q K) hz
  intro B hB y hy
  rcases (mem_thetaNodalSteps.mp hB) with ⟨i, m, rfl⟩
  exact thetaNodalStep_nonneg q K i m hy

lemma card_nodalState (q : ℕ) : Fintype.card (NodalState q q) = 3 * q := by
  simp [NodalState, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

lemma thetaNodalStepList_depth_sum (q K : ℕ) (i : Fin q) :
    ((thetaNodalStepList q K i).map Scan.SigBlock.depth).sum = 2 * (K + 1) := by
  simp [thetaNodalStepList, List.map_map, Function.comp_def, nodalStep_depth, Nat.mul_comm]

lemma thetaNodalSteps_depth_sum (q K : ℕ) :
    ((thetaNodalSteps q K).map Scan.SigBlock.depth).sum = 2 * q * (K + 1) := by
  classical
  have hgen : ∀ (L : List (Fin q)),
      ((L.flatMap (thetaNodalStepList q K)).map Scan.SigBlock.depth).sum =
        2 * (K + 1) * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i is ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append,
          thetaNodalStepList_depth_sum, ih]
        simp
        ring
  rw [thetaNodalSteps, hgen, List.length_finRange]
  ring

lemma thetaNodalChain_depth (q K : ℕ) :
    (thetaNodalChain q K).depth = 2 * q * (K + 1) := by
  classical
  have hpos : ∀ B ∈ thetaNodalSteps q K, 0 < B.depth := by
    intro B hB
    rcases (mem_thetaNodalSteps.mp hB) with ⟨i, m, rfl⟩
    rw [nodalStep_depth]
    norm_num
  rw [thetaNodalChain, Scan.depth_chainList _ _ hpos]
  simp only [Scan.idSig_depth, zero_add]
  exact thetaNodalSteps_depth_sum q K

lemma thetaNodalStep_width_le (q K : ℕ) (i : Fin q) (m : Fin (K + 1)) :
    (nodalStep (d := q) (q := q) (K := K) id i m).width ≤ 5 + 3 * q := by
  have h := nodalStep_width_le (d := q) (q := q) (K := K) id i m
  rw [card_nodalState] at h
  simpa [Nat.mul_comm] using h

lemma Scan.listWidth_le_of_forall {α : Type*} {f : α → ℕ} {l : List α} {C : ℕ}
    (h : ∀ a ∈ l, f a ≤ C) : Scan.listWidth f l ≤ C := by
  induction l with
  | nil => simp [Scan.listWidth]
  | cons a as ih =>
      simp only [Scan.listWidth]
      exact max_le (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

lemma thetaNodalStepList_width_le (q K : ℕ) (i : Fin q) :
    Scan.listWidth Scan.SigBlock.width (thetaNodalStepList q K i) ≤ 5 + 3 * q := by
  classical
  apply Scan.listWidth_le_of_forall
  intro B hB
  rcases List.mem_map.mp hB with ⟨m, _, rfl⟩
  exact thetaNodalStep_width_le q K i m

lemma thetaNodalChain_width_le (q K : ℕ) :
    (thetaNodalChain q K).width ≤ 5 + 3 * q := by
  classical
  let S := NodalState q q
  let Bs := thetaNodalSteps q K
  have hw := Scan.width_chainList (Scan.idSig S) Bs
  have hid : (Scan.idSig S).width = 3 * q := by
    rw [Scan.idSig_width]
    exact card_nodalState q
  have hlist : Scan.listWidth Scan.SigBlock.width Bs ≤ 5 + 3 * q := by
    apply Scan.listWidth_le_of_forall
    intro B hB
    rcases (mem_thetaNodalSteps.mp hB) with ⟨i, m, rfl⟩
    exact thetaNodalStep_width_le q K i m
  change (Scan.chainList (Scan.idSig S) Bs).width ≤ 5 + 3 * q
  rw [hid] at hw
  exact hw.trans (max_le (by omega) hlist)

lemma thetaNodalStep_splitFactor_le (q K : ℕ) (i : Fin q) (m : Fin (K + 1))
    (prev : Finset (Finset (NodalState q q))) (hprev : prev.Nonempty) :
    (nodalStep (d := q) (q := q) (K := K) id i m).splitFactor prev hprev ≤
      Real.sqrt (1 + ((K : ℝ)⁻¹)) := by
  classical
  have hc0 : (Real.sqrt ((K : ℝ)⁻¹)) ^ 2 = (K : ℝ)⁻¹ := by
    rw [Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg K))]
  have h := Scan.tentSigOn_splitFactor_le
    (S := NodalState q q)
    (nodalHState i (decide (m.val % 2 = 1)))
    (nodalXState (q := q) (id i))
    (nodalHState_ne_xState i (decide (m.val % 2 = 1)) (id i))
    (Real.sqrt ((K : ℝ)⁻¹)) ((m.val : ℝ) * (K : ℝ)⁻¹)
    (((2 : ℕ) : ℝ) * (K : ℝ)⁻¹) prev hprev
  simpa [nodalStep, hc0] using h

lemma thetaNodalSteps_prod_splitFactor_le (q K : ℕ) (hK : 0 < K) :
    ((thetaNodalSteps q K).map fun B =>
      B.splitFactor (Finset.univ : Finset (Finset (NodalState q q)))
        ⟨∅, Finset.mem_univ _⟩).prod ≤ Real.exp (4 * q) := by
  classical
  let hval : ℝ := ((K : ℝ)⁻¹)
  let Nfun : Scan.SigBlock (NodalState q q) → ℝ := fun B =>
    B.splitFactor (Finset.univ : Finset (Finset (NodalState q q)))
      ⟨∅, Finset.mem_univ _⟩
  have hN0 : ∀ B ∈ thetaNodalSteps q K, 0 ≤ Nfun B := by
    intro B _
    exact Scan.SigBlock.splitFactor_nonneg B _ _
  have hNexp : ∀ B ∈ thetaNodalSteps q K, Nfun B ≤ Real.exp hval := by
    intro B hB
    rcases (mem_thetaNodalSteps.mp hB) with ⟨i, m, rfl⟩
    have hle := thetaNodalStep_splitFactor_le q K i m
      (Finset.univ : Finset (Finset (NodalState q q)))
      ⟨∅, Finset.mem_univ _⟩
    have hsqrt : Real.sqrt (1 + hval) ≤ Real.exp hval := by
      have hv0 : 0 ≤ hval := inv_nonneg.mpr (Nat.cast_nonneg K)
      simpa [hval] using Scan.sqrt_one_add_le_exp hv0
    exact hle.trans hsqrt
  have hprod := Scan.list_prod_le_exp_sum (thetaNodalSteps q K) Nfun (fun _ => hval)
    hN0 hNexp
  have hlen : (thetaNodalSteps q K).length = q * (K + 1) := by
    simp [thetaNodalSteps, List.length_flatMap, thetaNodalStepList,
      List.length_map, List.length_finRange]
  have hlen : ((thetaNodalSteps q K).map (fun _ => hval)).sum =
      ((q * (K + 1) : ℕ) : ℝ) * hval := by
    simp [List.sum_replicate, hlen]
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hratio : (((K + 1 : ℕ) : ℝ) * hval) ≤ 2 := by
    change (((K + 1 : ℕ) : ℝ) * ((K : ℝ)⁻¹)) ≤ 2
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by norm_num
    rw [hcast]
    field_simp [ne_of_gt hKpos]
    linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsum_le : ((q * (K + 1) : ℕ) : ℝ) * hval ≤ 4 * (q : ℝ) := by
    rw [Nat.cast_mul, mul_assoc]
    have hqk : (q : ℝ) * (((K + 1 : ℕ) : ℝ) * hval) ≤ (q : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left (hratio.trans (by norm_num)) hq0
    norm_num at hqk ⊢
    linarith
  calc
    ((thetaNodalSteps q K).map fun B => B.splitFactor
        (Finset.univ : Finset (Finset (NodalState q q)))
        ⟨∅, Finset.mem_univ _⟩).prod
        ≤ Real.exp (((thetaNodalSteps q K).map (fun _ => hval)).sum) := hprod
    _ = Real.exp (((q * (K + 1) : ℕ) : ℝ) * hval) := by rw [hlen]
    _ ≤ Real.exp (4 * (q : ℝ)) := Real.exp_le_exp.mpr hsum_le

end LipschitzNN
