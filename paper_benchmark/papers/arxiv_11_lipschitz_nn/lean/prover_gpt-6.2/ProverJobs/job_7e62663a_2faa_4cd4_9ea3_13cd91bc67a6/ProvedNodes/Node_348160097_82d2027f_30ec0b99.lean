import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

import Mathlib.Analysis.Calculus.Taylor
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem statopia_math_node_348160097_82d2027f : ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 < s),
    let u : ℕ := Nat.ceil s - 1
    let beta : ℝ := s - (u : ℝ)
    let toCoords : UnitCube d → (Fin d → ℝ) := fun x j => (x j : ℝ)
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (f : UnitCube d → ℝ),
        0 ≤ B →
        ContDiffOn ℝ (↑u) (Function.extend toCoords f (fun _ => 0))
          (Set.Icc (0 : Fin d → ℝ) 1) →
        (∀ (α : Fin d → ℕ), (∑ j : Fin d, α j) = u →
          ∀ x y : UnitCube d,
            |multiPartial α f x - multiPartial α f y| ≤
              B * Real.rpow (cubeDist x y) beta) →
        ∀ a x : UnitCube d,
          let T : ℝ :=
            ∑ α ∈ (Finset.univ : Finset (Fin d → Fin (u + 1))).filter
                (fun α => (∑ j : Fin d, (α j).val) ≤ u),
              (multiPartial (fun j => (α j).val) f a /
                (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) *
                (∏ j : Fin d, (toCoords x j - toCoords a j) ^ (α j).val)
          |f x - T| ≤ C * B * Real.rpow ‖toCoords x - toCoords a‖ s := by
  /- @proof-region region.external.fbe5a415116570a980209f096b5309ed begin -/
  intro d hd s hs
  let u : ℕ := Nat.ceil s - 1
  let beta : ℝ := s - (u : ℝ)
  let coords : UnitCube d → (Fin d → ℝ) := fun x j => (x j : ℝ)
  change ∃ C : ℝ, 0 < C ∧ _
  have hceil : 1 ≤ Nat.ceil s := Nat.ceil_pos.mpr hs
  have hu : (u : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    simp [u, Nat.cast_sub hceil]
  have hbeta : 0 < beta := by
    dsimp [beta]
    rw [hu]
    linarith [Nat.ceil_lt_add_one hs.le]
  have hbeta' : beta ≤ 1 := by
    dsimp [beta]
    rw [hu]
    linarith [Nat.le_ceil s]
  let K : ℝ := Real.sqrt (d : ℝ)
  have hK : 0 < K := by positivity
  have hdist (a x : UnitCube d) : cubeDist x a ≤ K * ‖coords x - coords a‖ := by
    unfold cubeDist
    calc
      _ ≤ Real.sqrt ((d : ℝ) * ‖coords x - coords a‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h (j : Fin d) : ((x j : ℝ) - (a j : ℝ)) ^ 2 ≤ ‖coords x - coords a‖ ^ 2 := by
          have hj := norm_le_pi_norm (coords x - coords a) j
          change ‖(x j : ℝ) - (a j : ℝ)‖ ≤ ‖coords x - coords a‖ at hj
          rw [Real.norm_eq_abs] at hj
          nlinarith [abs_nonneg ((x j : ℝ) - (a j : ℝ)), sq_abs ((x j : ℝ) - (a j : ℝ)), norm_nonneg (coords x - coords a)]
        simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => h j)
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have h0 (f : UnitCube d → ℝ) (y : UnitCube d) : multiPartial (fun _ : Fin d => 0) f y = f y := by
    have aux (l : List (Fin d)) : l.flatMap (fun _ => ([] : List (Fin d))) = [] := by
      induction l with
      | nil => rfl
      | cons i l ih => simp [ih]
    unfold multiPartial partialIndices
    simp only [List.replicate_zero, aux, iteratedPartial]
  by_cases hzero : u = 0
  · refine ⟨K ^ beta, by positivity, ?_⟩
    intro B f hB hf hH a x
    change (∀ (α : Fin d → ℕ), (∑ j, α j) = u → ∀ x y : UnitCube d,
      |multiPartial α f x - multiPartial α f y| ≤ B * cubeDist x y ^ beta) at hH
    change |f x - (∑ α ∈ (Finset.univ : Finset (Fin d → Fin (u + 1))).filter
      (fun α => (∑ j : Fin d, (α j).val) ≤ u),
      (multiPartial (fun j => (α j).val) f a / (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) *
      (∏ j : Fin d, (coords x j - coords a j) ^ (α j).val))| ≤ _
    have hT : (∑ α ∈ (Finset.univ : Finset (Fin d → Fin (u + 1))).filter
      (fun α => (∑ j : Fin d, (α j).val) ≤ u),
      (multiPartial (fun j => (α j).val) f a / (∏ j : Fin d, (Nat.factorial (α j).val : ℝ))) *
      (∏ j : Fin d, (coords x j - coords a j) ^ (α j).val)) = f a := by
      rw [hzero]
      simp [h0]
    have hb : beta = s := by simp [beta, hzero]
    change _ ≤ K ^ beta * B * ‖coords x - coords a‖ ^ s
    rw [hT, ← hb]
    calc
      |f x - f a| ≤ B * cubeDist x a ^ beta := by
        simpa only [h0] using hH (fun _ => 0) (by simp [hzero]) x a
      _ ≤ B * (K * ‖coords x - coords a‖) ^ beta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold cubeDist; positivity) (hdist a x) hbeta.le) hB
      _ = _ := by rw [Real.mul_rpow hK.le (norm_nonneg _)]; ring
  · let C : ℝ := (Fintype.card (Fin d → Fin (u + 1)) : ℝ) * K ^ beta
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro B f hB hf hH a x
    let D := Set.Icc (0 : Fin d → ℝ) 1
    let F := Function.extend coords f (fun _ => 0)
    change ContDiffOn ℝ (u : WithTop ℕ∞) F D at hf
    change (∀ (α : Fin d → ℕ), (∑ j, α j) = u → ∀ x y : UnitCube d,
      |multiPartial α f x - multiPartial α f y| ≤ B * cubeDist x y ^ beta) at hH
    let v := coords x - coords a
    let I := Set.Icc (0 : ℝ) 1
    let A := Fin d → Fin (u + 1)
    let ord (α : A) : ℕ := ∑ j, (α j).val
    let term (α : A) (y : UnitCube d) : ℝ :=
      (multiPartial (fun j => (α j).val) f y / (∏ j, (Nat.factorial (α j).val : ℝ))) *
        (∏ j, v j ^ (α j).val)
    let P (r : ℕ) (y : UnitCube d) : ℝ := ∑ α ∈ Finset.univ.filter (fun α : A => ord α = r), term α y
    let Q (r : ℕ) : ℝ := ∑ α ∈ Finset.univ.filter (fun α : A => ord α ≤ r), term α a
    change |f x - Q u| ≤ C * B * ‖v‖ ^ s
    have hor0 (α : A) : ord α = 0 ↔ α = 0 := by
      constructor
      · intro h
        funext j
        apply Fin.ext
        change (α j).val = 0
        have hj : (α j).val ≤ ord α := Finset.single_le_sum (fun i _ => Nat.zero_le (α i).val) (Finset.mem_univ j)
        omega
      · rintro rfl
        simp [ord, A]
    have hP0 (y : UnitCube d) : P 0 y = f y := by
      have e : Finset.univ.filter (fun α : A => ord α = 0) = {0} := by
        ext α
        simp [hor0]
      dsimp only [P]
      rw [e, Finset.sum_singleton]
      have ez (j : Fin d) : ((0 : A) j).val = 0 := rfl
      simp only [term, h0, ez, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
        div_one, pow_zero, mul_one]
    have hQ0 : Q 0 = f a := by simpa [P, Q, Nat.le_zero] using hP0 a
    have hQs (r : ℕ) : Q (r + 1) = Q r + P (r + 1) a := by
      symm
      have h := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun α : A => ord α ≤ r + 1)) (fun α => ord α ≤ r) (fun α => term α a)
      have e₁ : ((Finset.univ.filter (fun α : A => ord α ≤ r + 1)).filter fun α => ord α ≤ r) =
          Finset.univ.filter (fun α => ord α ≤ r) := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have e₂ : ((Finset.univ.filter (fun α : A => ord α ≤ r + 1)).filter fun α => ¬ ord α ≤ r) =
          Finset.univ.filter (fun α => ord α = r + 1) := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [e₁, e₂] at h
      exact h
    by_cases hv : ‖v‖ = 0
    · have hv0 := norm_eq_zero.mp hv
      have hcoord : coords x = coords a := sub_eq_zero.mp hv0
      have hxa : x = a := by
        funext j
        apply Subtype.ext
        exact congrFun hcoord j
      have hvan (α : A) (hα : α ≠ 0) : term α a = 0 := by
        have he : ∃ j, (α j).val ≠ 0 := by
          by_contra! hn
          apply hα
          funext j
          apply Fin.ext
          exact hn j
        obtain ⟨j, hj⟩ := he
        have hprod : (∏ i, v i ^ (α i).val) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          rw [show v j = 0 from congrFun hv0 j, zero_pow hj]
        simp [term, hprod]
      have hQ : Q u = Q 0 := by
        unfold Q
        symm
        apply Finset.sum_subset
        · intro α hα
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.trans (Nat.zero_le u)⟩
        intro α hα hn
        apply hvan
        intro he
        apply hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq ((hor0 α).2 he)⟩
      rw [hxa, hQ, hQ0, sub_self, abs_zero]
      dsimp only [C]
      positivity
    have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    let line (t : ℝ) := coords a + t • v
    have hD (y : UnitCube d) : coords y ∈ D := by
      exact ⟨fun j => (y j).property.1, fun j => (y j).property.2⟩
    have hline : Set.MapsTo line I D := by
      intro t ht
      constructor <;> intro j
      · change 0 ≤ (a j : ℝ) + t * ((x j : ℝ) - (a j : ℝ))
        have h : 0 ≤ (1 - t) * (a j : ℝ) + t * (x j : ℝ) :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (a j).property.1)
            (mul_nonneg ht.1 (x j).property.1)
        linarith
      · change (a j : ℝ) + t * ((x j : ℝ) - (a j : ℝ)) ≤ 1
        have ha := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (a j).property.2)
        have hx := mul_nonneg ht.1 (sub_nonneg.mpr (x j).property.2)
        linarith
    let pt (t : ℝ) (ht : t ∈ I) : UnitCube d := fun j =>
      ⟨line t j, ⟨(hline ht).1 j, (hline ht).2 j⟩⟩
    let g : ℝ → ℝ := F ∘ line
    have hFf (y : UnitCube d) : F (coords y) = f y := by
      have hinj : Function.Injective coords := by
        intro y z h
        funext j
        apply Subtype.ext
        exact congrFun h j
      exact hinj.extend_apply f (fun _ => 0) y
    have hpt (t : ℝ) (ht : t ∈ I) : g t = f (pt t ht) := hFf (pt t ht)
    have hg : ContDiffOn ℝ (u : WithTop ℕ∞) g I :=
      hf.comp (by fun_prop) hline
    have h0I : (0 : ℝ) ∈ I := by exact ⟨le_rfl, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ I := by exact ⟨zero_le_one, le_rfl⟩
    have hpt0 : pt 0 h0I = a := by ext j; simp [pt, line, coords]
    have hpt1 : pt 1 h1I = x := by ext j; simp [pt, line, coords, v, Pi.add_apply, Pi.sub_apply]
    have hDi : (interior D).Nonempty := by
      have e : D = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
        ext p
        change ((∀ j, 0 ≤ p j) ∧ (∀ j, p j ≤ 1)) ↔ _
        simp [Set.pi, Set.Icc, forall_and]
      change (interior D).Nonempty
      rw [e, interior_pi_set Set.finite_univ]
      refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
      intro j _
      rw [interior_Icc]
      constructor <;> norm_num
    have hDc : Convex ℝ D := convex_Icc _ _
    have hUD : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDc hDi
    have hEvalDeriv (r : ℕ) (hr : r < u) (b w : Fin d → ℝ) (m : Fin r → (Fin d → ℝ))
        (hmap : Set.MapsTo (fun t : ℝ => b + t • w) I D) (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt (fun z => (iteratedFDerivWithin ℝ r F D (b + z • w)) m)
          ((iteratedFDerivWithin ℝ (r + 1) F D (b + t • w)) (Fin.cons w m)) I t := by
      have hlt : (r : WithTop ℕ∞) < (u : WithTop ℕ∞) := by exact_mod_cast hr
      have hF := (hf.differentiableOn_iteratedFDerivWithin hlt hUD _ (hmap ht)).hasFDerivWithinAt
      have hlin : HasDerivAt (fun z : ℝ => b + z • w) w t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add b
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin d → ℝ) ℝ m
      have hcomp := L.hasFDerivAt.hasFDerivWithinAt.comp t
        (hF.comp t hlin.hasDerivWithinAt.hasFDerivWithinAt hmap) (Set.mapsTo_univ _ _)
      have hh := hcomp.hasDerivWithinAt
      rw [iteratedFDerivWithin_succ_apply_left]
      simpa [L] using hh
    have hdiag (r : ℕ) (hr : r ≤ u) (t : ℝ) (ht : t ∈ I) :
        iteratedDerivWithin r g I t = (iteratedFDerivWithin ℝ r F D (line t)) (fun _ => v) := by
      induction r generalizing t with
      | zero => simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply, g]
      | succ r ih =>
        rw [iteratedDerivWithin_succ]
        have h := hEvalDeriv r (by omega) (coords a) v (fun _ => v) hline t ht
        have e : (Fin.cons v (fun _ : Fin r => v)) = (fun _ => v) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [e] at h
        have h' := h.congr (fun z hz => ih (by omega) z hz) (ih (by omega) t ht)
        exact h'.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hmix (l : List (Fin d)) (hl : l.length ≤ u) (y : UnitCube d) :
        iteratedPartial l f y = (iteratedFDerivWithin ℝ l.length F D (coords y))
          (fun i => Pi.single (l.get i) 1) := by
      induction l generalizing y with
      | nil =>
        change f y = (iteratedFDerivWithin ℝ 0 F D (coords y)) _
        rw [iteratedFDerivWithin_zero_apply, hFf]
      | cons i l ih =>
        let w : Fin d → ℝ := Pi.single i 1
        let b : Fin d → ℝ := coords y - (y i : ℝ) • w
        let m : Fin l.length → (Fin d → ℝ) := fun j => Pi.single (l.get j) 1
        have he (z : ℝ) (hz : z ∈ I) :
            b + z • w = coords (Function.update y i ⟨z, hz⟩) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [b, w, coords, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
          · simp [b, w, coords, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single, hj]
        have hmap : Set.MapsTo (fun z : ℝ => b + z • w) I D := by
          intro z hz
          change b + z • w ∈ D
          rw [he z hz]
          exact hD _
        have hyi : (y i : ℝ) ∈ I := (y i).property
        have hy : b + (y i : ℝ) • w = coords y := by dsimp only [b]; abel
        have h := hEvalDeriv l.length (by simp at hl; omega) b w m hmap (y i) hyi
        have hEq (z : ℝ) (hz : z ∈ I) :
            coordSlice (iteratedPartial l f) i y z = (iteratedFDerivWithin ℝ l.length F D (b + z • w)) m := by
          rw [he z hz]
          have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
          simp only [coordSlice, dif_pos hz']
          exact ih (by simp at hl; omega) _
        have h' := (h.congr hEq (hEq _ hyi)).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hyi)
        rw [hy] at h'
        change derivWithin (coordSlice (iteratedPartial l f) i y) I (y i : ℝ) = _
        rw [h']
        congr 1
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    have hCD (r k : ℕ) (hr : r + k ≤ u) :
        ContDiffOn ℝ (k : WithTop ℕ∞) (iteratedFDerivWithin ℝ r F D) D := by
      induction r generalizing k with
      | zero =>
        rw [iteratedFDerivWithin_zero_eq_comp]
        exact (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (hf.of_le (by exact_mod_cast (show k ≤ u by omega)))
      | succ r ih =>
        rw [iteratedFDerivWithin_succ_eq_comp_left]
        have hh := ih (k + 1) (by omega)
        have hh' := hh.fderivWithin hUD (show (k : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞) by norm_cast)
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Fin d → ℝ) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hh'
    have hSwap (i j : Fin d) (l : List (Fin d)) (hl : l.length + 2 ≤ u) :
        iteratedPartial (i :: j :: l) f = iteratedPartial (j :: i :: l) f := by
      funext y
      rw [hmix (i :: j :: l) hl, hmix (j :: i :: l) hl]
      let m : Fin l.length → (Fin d → ℝ) := fun k => Pi.single (l.get k) 1
      let G := iteratedFDerivWithin ℝ l.length F D
      let GD := fderivWithin ℝ G D
      let L (p : Fin d → ℝ) := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => Fin d → ℝ) ℝ m).comp
        (ContinuousLinearMap.apply ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin l.length => Fin d → ℝ) ℝ) p))
      have hCG : ContDiffOn ℝ 2 G D := hCD l.length 2 hl
      have hCDGD : ContDiffOn ℝ 1 GD D := hCG.fderivWithin hUD (by norm_num)
      have hev (p : Fin d → ℝ) : Set.EqOn
          (fun z => (iteratedFDerivWithin ℝ (l.length + 1) F D z) (Fin.cons p m))
          (fun z => L p (GD z)) D := by
        intro z hz
        change (iteratedFDerivWithin ℝ (l.length + 1) F D z) (Fin.cons p m) = L p (GD z)
        rw [iteratedFDerivWithin_succ_apply_left]
        rfl
      have hform (p q : Fin d → ℝ) :
          (iteratedFDerivWithin ℝ (l.length + 2) F D (coords y)) (Fin.cons p (Fin.cons q m)) =
            ((fderivWithin ℝ GD D (coords y)) p q) m := by
        rw [iteratedFDerivWithin_succ_apply_left]
        let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l.length + 1) => Fin d → ℝ) ℝ (Fin.cons q m)
        have hlt : (↑(l.length + 1) : WithTop ℕ∞) < (u : WithTop ℕ∞) := by exact_mod_cast (show l.length + 1 < u by omega)
        have hh := (hf.differentiableOn_iteratedFDerivWithin hlt hUD _ (hD y)).hasFDerivWithinAt
        have h₁ := (E.hasFDerivAt.hasFDerivWithinAt.comp (coords y) hh (Set.mapsTo_univ _ _)).fderivWithin (hUD _ (hD y))
        have hGD := (hCDGD.differentiableOn one_ne_zero _ (hD y)).hasFDerivWithinAt
        have h₂ := ((L q).hasFDerivAt.hasFDerivWithinAt.comp (coords y)
          hGD (Set.mapsTo_univ _ _)).fderivWithin (hUD _ (hD y))
        have h₃ := fderivWithin_congr (𝕜 := ℝ) (hev q) (hev q (hD y))
        change fderivWithin ℝ (E ∘ iteratedFDerivWithin ℝ (l.length + 1) F D) D (coords y) =
          fderivWithin ℝ ((L q) ∘ GD) D (coords y) at h₃
        rw [h₁, h₂] at h₃
        exact congrArg (fun H : (Fin d → ℝ) →L[ℝ] ℝ => H p) h₃
      have hycl : coords y ∈ closure (interior D) := by
        rw [hDc.closure_interior_eq_closure_of_nonempty_interior hDi]
        exact subset_closure (hD y)
      have hsym := (hCG.contDiffWithinAt (hD y)).isSymmSndFDerivWithinAt
        (by simp [minSmoothness_of_isRCLikeNormedField]) hUD hycl (hD y)
      have hcons (p q : Fin d) : (fun k : Fin (l.length + 2) => Pi.single ((p :: q :: l).get k) (1 : ℝ)) =
          (Fin.cons (Pi.single p 1) (Fin.cons (Pi.single q 1) m) : Fin (l.length + 2) → (Fin d → ℝ)) := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · rfl
        · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
      change (iteratedFDerivWithin ℝ (l.length + 2) F D (coords y))
          (fun k => Pi.single ((i :: j :: l).get k) 1) =
        (iteratedFDerivWithin ℝ (l.length + 2) F D (coords y))
          (fun k => Pi.single ((j :: i :: l).get k) 1)
      rw [hcons i j, hcons j i]
      rw [hform, hform]
      exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin l.length => Fin d → ℝ) ℝ => M m)
        (hsym (Pi.single i 1) (Pi.single j 1))
    have hPerm (l l' : List (Fin d)) (hp : l.Perm l') (hl : l.length ≤ u) :
        iteratedPartial l f = iteratedPartial l' f := by
      induction hp with
      | nil => rfl
      | cons i hp ih =>
        simp only [iteratedPartial]
        rw [ih (by simp at hl; omega)]
      | swap i j l =>
        apply hSwap
        simpa [Nat.add_assoc] using hl
      | trans hp hq ihp ihq =>
        rw [ihp hl, ihq (hp.length_eq ▸ hl)]
    have hCount (w : Fin d → ℕ) (j : Fin d) : (partialIndices w).count j = w j := by
      rw [partialIndices, List.count_flatMap]
      have hh := (List.sum_toFinset (fun i : Fin d => (List.replicate (w i) i).count j) (List.nodup_finRange d)).symm
      rw [List.toFinset_finRange] at hh
      change (List.map (fun i : Fin d => (List.replicate (w i) i).count j) (List.finRange d)).sum = w j
      rw [hh]
      simp [List.count_replicate]
    let freq (r : ℕ) (p : Fin r → Fin d) (j : Fin d) : ℕ := (Finset.univ.filter (fun i => p i = j)).card
    have hFreq (r : ℕ) (p : Fin r → Fin d) : (∑ j, freq r p j) = r := by
      rw [show (∑ j, freq r p j) = (Finset.univ.filter (fun i : Fin r => p i ∈ (Finset.univ : Finset (Fin d)))).card from
        Finset.sum_card_fiberwise_eq_card_filter _ _ _]
      simp
    have hDsum (r : ℕ) (y : UnitCube d) :
        (iteratedFDerivWithin ℝ r F D (coords y)) (fun _ => v) =
          ∑ p : Fin r → Fin d, (∏ i, v (p i)) *
            (iteratedFDerivWithin ℝ r F D (coords y)) (fun i => Pi.single (p i) 1) := by
      let M := iteratedFDerivWithin ℝ r F D (coords y)
      have hh : (∑ j : Fin d, v j • (Pi.single j 1 : Fin d → ℝ)) = v := by
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          have hkj : k ≠ j := Ne.symm hj
          simp [Pi.smul_apply, Pi.single, hkj]
        · simp
      have he := M.map_sum_finset (fun (_ : Fin r) (j : Fin d) => v j • (Pi.single j 1 : Fin d → ℝ))
        (fun _ => Finset.univ)
      rw [Fintype.piFinset_univ] at he
      simp only [hh] at he
      change M (fun _ => v) = _
      rw [he]
      apply Finset.sum_congr rfl
      intro p _
      exact M.map_smul_univ (fun i => v (p i)) (fun i => Pi.single (p i) 1)
    have hCountTuple (r : ℕ) (p : Fin r → Fin d) (j : Fin d) : (List.ofFn p).count j = freq r p j := by
      rw [List.ofFn_eq_map]
      change (List.map p (List.finRange r)).countP (fun i => i == j) = _
      rw [List.countP_map, List.countP_eq_length_filter]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _), List.toFinset_filter, List.toFinset_finRange]
      simp [freq]
    have hTuple (r : ℕ) (hr : r ≤ u) (p : Fin r → Fin d) (y : UnitCube d) :
        (iteratedFDerivWithin ℝ r F D (coords y)) (fun i => Pi.single (p i) 1) = multiPartial (freq r p) f y := by
      have he (l : List (Fin d)) (n : ℕ) (hn : l.length = n) (q : Fin n → Fin d)
          (hq : ∀ k : Fin l.length, l.get k = q (Fin.cast hn k)) (hu' : n ≤ u) :
          iteratedPartial l f y = (iteratedFDerivWithin ℝ n F D (coords y)) (fun i => Pi.single (q i) 1) := by
        subst n
        simpa only [hq] using hmix l hu' y
      rw [← he (List.ofFn p) r List.length_ofFn p (List.get_ofFn p) hr]
      have hp : (List.ofFn p).Perm (partialIndices (freq r p)) := by
        rw [List.perm_iff_count]
        intro j
        rw [hCountTuple, hCount]
      exact congrFun (hPerm _ _ hp (by simpa using hr)) y
    have hCard (r : ℕ) (w : Fin d → ℕ) (hw : (∑ j, w j) = r) :
        (Finset.univ.filter (fun p : Fin r → Fin d => freq r p = w)).card = Nat.multinomial Finset.univ w := by
      classical
      let J (w' : Fin d → ℕ) : Fin d →₀ ℕ := ∑ j, Finsupp.single j (w' j)
      have hJ (w' : Fin d → ℕ) (j : Fin d) : J w' j = w' j := by
        dsimp only [J]
        rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have hJinj : Function.Injective J := by
        intro p q hp
        funext j
        simpa only [hJ] using congrArg (fun z : Fin d →₀ ℕ => z j) hp
      let X (j : Fin d) : MvPolynomial (Fin d) ℕ := MvPolynomial.monomial (Finsupp.single j 1) 1
      have hprod {ι : Type} (S : Finset ι) (e : ι → Fin d →₀ ℕ) :
          (∏ i ∈ S, (MvPolynomial.monomial (e i) 1 : MvPolynomial (Fin d) ℕ)) =
            MvPolynomial.monomial (∑ i ∈ S, e i) 1 := by
        induction S using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using (MvPolynomial.one_def : (1 : MvPolynomial (Fin d) ℕ) = _) 
        | insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.monomial_mul, mul_one]
      have hprodX (p : Fin r → Fin d) : (∏ i, X (p i)) = MvPolynomial.monomial (J (freq r p)) 1 := by
        rw [show (∏ i, X (p i)) = (∏ i, MvPolynomial.monomial (Finsupp.single (p i) 1) 1) from rfl, hprod]
        apply congrArg (fun s : Fin d →₀ ℕ => (MvPolynomial.monomial s 1 : MvPolynomial (Fin d) ℕ))
        apply Finsupp.ext
        intro j
        rw [Finsupp.finset_sum_apply, hJ]
        simp only [Finsupp.single_apply, freq, Finset.card_filter]
      have hprodPow (q : Fin d → ℕ) : (∏ j, X j ^ q j) = MvPolynomial.monomial (J q) 1 := by
        have he (j : Fin d) : q j • (Finsupp.single j 1 : Fin d →₀ ℕ) = Finsupp.single j (q j) := by
          ext k
          by_cases hj : j = k <;> simp [hj]
        simp only [X, MvPolynomial.monomial_pow, one_pow, he]
        exact hprod _ _
      have htuples : (∑ j, X j) ^ r = ∑ p : Fin r → Fin d, ∏ i, X (p i) := by
        simpa using (Fintype.prod_sum (fun (_ : Fin r) (j : Fin d) => X j))
      have hcoefL : MvPolynomial.coeff (J w) ((∑ j, X j) ^ r) =
          (Finset.univ.filter (fun p : Fin r → Fin d => freq r p = w)).card := by
        rw [htuples, MvPolynomial.coeff_sum]
        simp only [hprodX, MvPolynomial.coeff_monomial, hJinj.eq_iff, Finset.card_filter]
      have hcoefR : MvPolynomial.coeff (J w) ((∑ j, X j) ^ r) = Nat.multinomial Finset.univ w := by
        rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
        have he (q : Fin d → ℕ) : (↑(Nat.multinomial Finset.univ q) : MvPolynomial (Fin d) ℕ) =
            MvPolynomial.C (Nat.multinomial Finset.univ q) := by simp
        simp only [hprodPow, he, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hJinj.eq_iff]
        rw [Finset.sum_eq_single w]
        · simp
        · intro q _ hq
          simp [hq]
        · intro hn
          exact (hn (Finset.mem_piAntidiag.mpr ⟨hw, fun j _ => Finset.mem_univ j⟩)).elim
      exact hcoefL.symm.trans hcoefR
    have hmulti (r : ℕ) (hr : r ≤ u) (y : UnitCube d) :
        (iteratedFDerivWithin ℝ r F D (coords y)) (fun _ => v) / (Nat.factorial r : ℝ) = P r y := by
      classical
      let S := Finset.univ.filter (fun α : A => ord α = r)
      let pack (p : Fin r → Fin d) : A := fun j => ⟨freq r p j, by
        have h := Finset.single_le_sum (fun k _ => Nat.zero_le (freq r p k)) (Finset.mem_univ j)
        rw [hFreq] at h
        omega⟩
      have hpack (p : Fin r → Fin d) : pack p ∈ S := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFreq r p⟩
      have hprod (p : Fin r → Fin d) : (∏ i, v (p i)) = ∏ j, v j ^ freq r p j := by
        rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin d)))
          (fun (i : Fin r) (_ : i ∈ Finset.univ) => Finset.mem_univ (p i)) (fun i => v (p i))]
        apply Finset.prod_congr rfl
        intro j _
        have hh : (∏ i ∈ Finset.univ.filter (fun i : Fin r => p i = j), v (p i)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin r => p i = j), v j := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        rw [hh, Finset.prod_const]
      let b (α : A) : ℝ := (∏ j, v j ^ (α j).val) * multiPartial (fun j => (α j).val) f y
      have hgroups := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin r → Fin d)))
        (t := S) (g := pack) (fun p _ => hpack p) (fun α => b α / (Nat.factorial r : ℝ))
      rw [hDsum, Finset.sum_div]
      simp only [hTuple r hr, hprod]
      change (∑ p : Fin r → Fin d, b (pack p) / (Nat.factorial r : ℝ)) = ∑ α ∈ S, term α y
      rw [← hgroups]
      apply Finset.sum_congr rfl
      intro α hα
      let w : Fin d → ℕ := fun j => (α j).val
      have hw : (∑ j, w j) = r := (Finset.mem_filter.mp hα).2
      have hfib : (Finset.univ.filter fun p : Fin r → Fin d => pack p = α) =
          (Finset.univ.filter fun p : Fin r → Fin d => freq r p = w) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          funext j
          exact congrArg (fun a' : A => (a' j).val) h
        · intro h
          funext j
          exact Fin.ext (congrFun h j)
      rw [hfib, Finset.sum_const, nsmul_eq_mul, hCard r w hw]
      have hc : (∏ j, (Nat.factorial (w j) : ℝ)) * (Nat.multinomial Finset.univ w : ℝ) =
          (Nat.factorial r : ℝ) := by
        have h := Nat.multinomial_spec Finset.univ w
        rw [hw] at h
        exact_mod_cast h
      have hfct : (↑r.factorial : ℝ) ≠ 0 := by positivity
      have hden : (∏ j, (Nat.factorial (w j) : ℝ)) ≠ 0 := by positivity
      change (Nat.multinomial Finset.univ w : ℝ) *
        ((∏ j, v j ^ w j) * multiPartial w f y / (Nat.factorial r : ℝ)) =
        (multiPartial w f y / (∏ j, (Nat.factorial (w j) : ℝ))) * (∏ j, v j ^ w j)
      field_simp
      linear_combination (∏ j, v j ^ w j) * multiPartial w f y * hc
    have hExp (r : ℕ) (hr : r ≤ u) (t : ℝ) (ht : t ∈ I) :
        iteratedDerivWithin r g I t / (Nat.factorial r : ℝ) = P r (pt t ht) := by
      rw [hdiag r hr t ht]
      exact hmulti r hr (pt t ht)
    have hR (r : ℕ) (hr : r ≤ u) : taylorWithinEval g r I 0 1 = Q r := by
      induction r with
      | zero => rw [taylor_within_zero_eval, hpt 0 h0I, hpt0, hQ0]
      | succ r ih =>
        rw [taylorWithinEval_succ, ih (by omega), hQs]
        have h := hExp (r + 1) hr 0 h0I
        rw [hpt0] at h
        rw [← h]
        simp [Nat.factorial_succ, div_eq_inv_mul]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, u = n + 1 := ⟨u - 1, by omega⟩
    have hgn : ContDiffOn ℝ (n : WithTop ℕ∞) g I := hg.of_le (by exact_mod_cast (show n ≤ u by omega))
    have hgd : DifferentiableOn ℝ (iteratedDerivWithin n g I) (Set.Ioo 0 1) := by
      have hlt : (n : WithTop ℕ∞) < (u : WithTop ℕ∞) := by exact_mod_cast (show n < u by omega)
      exact (hg.differentiableOn_iteratedDerivWithin hlt (uniqueDiffOn_Icc zero_lt_one)).mono
        (fun _ hy => ⟨hy.1.le, hy.2.le⟩)
    obtain ⟨t, ht, htEq⟩ := taylor_mean_remainder_lagrange zero_lt_one hgn hgd
    have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    have hsplit : Q u = Q n + P u a := by rw [hn, hQs]
    have hrem : f x - Q u = P u (pt t htI) - P u a := by
      have he := hExp u le_rfl t htI
      have he' : iteratedDerivWithin (n + 1) g I t / (Nat.factorial (n + 1) : ℝ) = P u (pt t htI) := by
        rw [← hn]; exact he
      rw [hR n (by omega), hpt 1 h1I, hpt1] at htEq
      simp only [sub_zero, one_pow, mul_one] at htEq
      change f x - Q n = iteratedDerivWithin (n + 1) g I t / (Nat.factorial (n + 1) : ℝ) at htEq
      rw [he'] at htEq
      rw [hsplit]
      linarith only [htEq]
    rw [hrem]
    let y := pt t htI
    let S := Finset.univ.filter (fun α : A => ord α = u)
    have hy : coords y - coords a = t • v := by
      change (coords a + t • v) - coords a = t • v
      abel
    have hdy : cubeDist y a ≤ K * ‖v‖ := by
      calc
        _ ≤ K * ‖coords y - coords a‖ := hdist a y
        _ = K * (t * ‖v‖) := by rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        _ ≤ K * ‖v‖ := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hvp.le
    have hbound (α : A) (hα : α ∈ S) : |term α y - term α a| ≤
        B * (K * ‖v‖) ^ beta * ‖v‖ ^ u := by
      have ho : ord α = u := (Finset.mem_filter.mp hα).2
      have hprod : |∏ j, v j ^ (α j).val| ≤ ‖v‖ ^ u := by
        rw [Finset.abs_prod]
        have hpow : (∏ j, ‖v‖ ^ (α j).val) = ‖v‖ ^ u := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact congrArg (fun n : ℕ => ‖v‖ ^ n) ho
        rw [← hpow]
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) _
      let den : ℝ := ∏ j, (Nat.factorial (α j).val : ℝ)
      have hden : 1 ≤ den := by
        dsimp only [den]
        have hh (j : Fin d) : (1 : ℝ) ≤ (Nat.factorial (α j).val : ℝ) := by
          exact_mod_cast (Nat.factorial_pos (α j).val)
        simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
          (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun j _ => hh j))
      let δ := multiPartial (fun j => (α j).val) f y - multiPartial (fun j => (α j).val) f a
      have hδ : |δ| ≤ B * (K * ‖v‖) ^ beta := (hH _ ho y a).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold cubeDist; positivity) hdy hbeta.le) hB)
      have he : term α y - term α a = δ / den * (∏ j, v j ^ (α j).val) := by
        dsimp only [term, δ, den]
        rw [sub_div, sub_mul]
      rw [he, abs_mul, abs_div, abs_of_nonneg (zero_le_one.trans hden)]
      exact mul_le_mul ((div_le_self (abs_nonneg _) hden).trans hδ) hprod (abs_nonneg _) (by positivity)
    let bnd := B * (K * ‖v‖) ^ beta * ‖v‖ ^ u
    change |(∑ α ∈ S, term α y) - ∑ α ∈ S, term α a| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ α ∈ S, |term α y - term α a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α ∈ S, bnd := Finset.sum_le_sum hbound
      _ = (S.card : ℝ) * bnd := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card A : ℝ) * bnd :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) (by dsimp [bnd]; positivity)
      _ = C * B * ‖v‖ ^ s := by
        have hb : s = beta + (u : ℝ) := by dsimp [beta]; ring
        change (Fintype.card A : ℝ) * (B * (K * ‖v‖) ^ beta * ‖v‖ ^ u) =
          (Fintype.card A : ℝ) * K ^ beta * B * ‖v‖ ^ s
        rw [Real.mul_rpow hK.le hvp.le, hb, Real.rpow_add hvp, Real.rpow_natCast]
        ring
  /- @proof-region region.external.fbe5a415116570a980209f096b5309ed end -/

end Statlib.Imported
