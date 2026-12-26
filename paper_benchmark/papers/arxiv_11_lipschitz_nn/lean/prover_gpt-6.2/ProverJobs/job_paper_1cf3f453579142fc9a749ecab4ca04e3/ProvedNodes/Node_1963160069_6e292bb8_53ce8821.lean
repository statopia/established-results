import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem selected_carrier_branch_opnorm_6e292bb8 : ∀ (m n p q c : ℕ)
    (r : Fin m → Fin p) (s : Fin n → Fin q)
    (u : Fin c → Fin p) (v : Fin c → Fin q)
    (hr : Function.Injective r) (hs : Function.Injective s)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (hB : ∀ (i : Fin p) (j : Fin q),
      B i j = (∑ t : Fin c, if u t = i ∧ v t = j then (1 : ℝ) else 0) +
        ∑ a : Fin m, ∑ b : Fin n, if r a = i ∧ s b = j then A a b else 0)
    (I : Finset (Fin p)) (J : Finset (Fin q))
    (K : ℝ) (hK : 0 ≤ K)
    (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (A.submatrix (fun a : {a : Fin m // r a ∈ I} => a.val)
        (fun b : {b : Fin n // s b ∈ J} => b.val)))‖ ≤ K),
    let rowDisjoint : Prop := Disjoint (Set.range r) (Set.range u)
    let colDisjoint : Prop := Disjoint (Set.range s) (Set.range v)
    let normB : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (B.submatrix (fun i : {i : Fin p // i ∈ I} => i.val)
        (fun j : {j : Fin q // j ∈ J} => j.val)))‖
    (rowDisjoint ∧ colDisjoint → normB ≤ max 1 K) ∧
      (rowDisjoint ∨ colDisjoint → normB ≤ Real.sqrt (1 + K ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.73624bbc46450bf4 begin -/
  intro m n p q c r s u v hr hs hu hv A B hB I J K hK hA
  dsimp only
  classical
  let X := {i : Fin p // i ∈ I}
  let Y := {j : Fin q // j ∈ J}
  let P := {a : Fin m // r a ∈ I}
  let Q := {b : Fin n // s b ∈ J}
  let T := {t : Fin c // u t ∈ I ∧ v t ∈ J}
  let er : P → X := fun a => ⟨r a.val, a.property⟩
  let es : Q → Y := fun b => ⟨s b.val, b.property⟩
  let eu : T → X := fun t => ⟨u t.val, t.property.1⟩
  let ev : T → Y := fun t => ⟨v t.val, t.property.2⟩
  have her : Function.Injective er := fun _ _ h => Subtype.ext (hr (congrArg Subtype.val h))
  have hes : Function.Injective es := fun _ _ h => Subtype.ext (hs (congrArg Subtype.val h))
  have heu : Function.Injective eu := fun _ _ h => Subtype.ext (hu (congrArg Subtype.val h))
  have hev : Function.Injective ev := fun _ _ h => Subtype.ext (hv (congrArg Subtype.val h))
  let FA : EuclideanSpace ℝ Q →L[ℝ] EuclideanSpace ℝ P :=
    (Matrix.toEuclideanLin (A.submatrix Subtype.val Subtype.val)).toContinuousLinearMap
  let FB : EuclideanSpace ℝ Y →L[ℝ] EuclideanSpace ℝ X :=
    (Matrix.toEuclideanLin (B.submatrix Subtype.val Subtype.val)).toContinuousLinearMap
  change ‖FA‖ ≤ K at hA
  change (Disjoint (Set.range r) (Set.range u) ∧ Disjoint (Set.range s) (Set.range v) →
    ‖FB‖ ≤ max 1 K) ∧ (Disjoint (Set.range r) (Set.range u) ∨
    Disjoint (Set.range s) (Set.range v) → ‖FB‖ ≤ Real.sqrt (1 + K ^ 2))
  have hsq {D : Type} [Fintype D] (z : EuclideanSpace ℝ D) :
      ‖z‖ ^ 2 = ∑ i, (z.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  let restrict {D E : Type} (e : D → E) (z : EuclideanSpace ℝ E) : EuclideanSpace ℝ D :=
    WithLp.toLp 2 (fun i => z.ofLp (e i))
  let scatter {D E : Type} [Fintype D] (e : D → E) (w : EuclideanSpace ℝ D) :
      EuclideanSpace ℝ E :=
    WithLp.toLp 2 (fun j => ∑ i, if e i = j then w.ofLp i else 0)
  have hscatter_in {D E : Type} [Fintype D] (e : D → E) (he : Function.Injective e)
      (w : EuclideanSpace ℝ D) (i : D) : (scatter e w).ofLp (e i) = w.ofLp i := by
    change (∑ k, if e k = e i then w.ofLp k else 0) = w.ofLp i
    calc
      _ = (if e i = e i then w.ofLp i else 0) := by
        apply Finset.sum_eq_single i
        · intro k _ hk
          simp [show e k ≠ e i from fun h => hk (he h)]
        · simp
      _ = _ := if_pos rfl
  have hscatter_out {D E : Type} [Fintype D] (e : D → E) (w : EuclideanSpace ℝ D)
      (j : E) (hj : j ∉ Set.range e) : (scatter e w).ofLp j = 0 := by
    change (∑ i, if e i = j then w.ofLp i else 0) = 0
    have h (i : D) : e i ≠ j := fun hi => hj ⟨i, hi⟩
    simp [h]
  have hscatter_sq {D E : Type} [Fintype D] [Fintype E] (e : D → E)
      (he : Function.Injective e) (w : EuclideanSpace ℝ D) : ‖scatter e w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hsq, hsq w]
    calc
      _ = ∑ j ∈ Finset.univ.image e, ((scatter e w).ofLp j) ^ 2 := by
        symm
        apply Finset.sum_subset (by simp)
        intro j _ hj
        rw [hscatter_out e w j (by simpa using hj)]
        norm_num
      _ = _ := by rw [Finset.sum_image he.injOn]; simp only [hscatter_in e he w]
  have hrestrict_sq {D E : Type} [Fintype D] [DecidableEq E] (e : D → E)
      (he : Function.Injective e) (z : EuclideanSpace ℝ E) :
      ‖restrict e z‖ ^ 2 = ∑ j ∈ Finset.univ.image e, (z.ofLp j) ^ 2 := by
    rw [hsq, Finset.sum_image he.injOn]
  have hrestrict_le {D E : Type} [Fintype D] [Fintype E] (e : D → E)
      (he : Function.Injective e) (z : EuclideanSpace ℝ E) :
      ‖restrict e z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hrestrict_sq e he z, hsq z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intros; positivity)
  have hselect {D : Type} [Fintype D] {S : D → Prop} [DecidablePred S]
      (f : D → ℝ) (g : Subtype S → ℝ)
      (hin : ∀ i : Subtype S, f i.val = g i) (hout : ∀ i, ¬S i → f i = 0) :
      ∑ i, f i = ∑ i, g i := by
    calc
      _ = ∑ i ∈ Finset.univ.filter S, f i := by
        symm
        apply Finset.sum_subset (by simp)
        intro i _ hi
        exact hout i (by simpa using hi)
      _ = ∑ i : Subtype S, f i.val := Finset.sum_subtype _ (by simp) f
      _ = _ := Finset.sum_congr rfl (fun i _ => hin i)
  have hmat {D E : Type} [Fintype D] [Fintype E] (M : Matrix E D ℝ)
      (z : EuclideanSpace ℝ D) (i : E) :
      (((Matrix.toEuclideanLin M).toContinuousLinearMap) z).ofLp i =
        ∑ j, M i j * z.ofLp j := by
    change ((Matrix.toEuclideanLin M) z).ofLp i = _
    rw [Matrix.toEuclideanLin_apply]
    rfl
  have hsplit (z : EuclideanSpace ℝ Y) :
      FB z = scatter er (FA (restrict es z)) + scatter eu (restrict ev z) := by
    have hcol (H : Prop) [Decidable H] (k : Fin q) (d : ℝ) :
        (∑ j : Y, (if H ∧ k = j.val then d else 0) * z.ofLp j) =
          if hk : k ∈ J then (if H then d * z.ofLp ⟨k, hk⟩ else 0) else 0 := by
      by_cases hk : k ∈ J
      · rw [dif_pos hk, Fintype.sum_eq_single (⟨k, hk⟩ : Y)]
        · by_cases h : H <;> simp [h]
        · intro j hj
          have hneq : k ≠ j.val := fun e => hj (Subtype.ext e.symm)
          simp [hneq]
      · rw [dif_neg hk]
        have hneq (j : Y) : k ≠ j.val := fun e => hk (e ▸ j.property)
        simp [hneq]
    have hC (i : X) :
        (∑ j : Y, (∑ t : Fin c, if u t = i.val ∧ v t = j.val then (1 : ℝ) else 0) * z.ofLp j) =
          (scatter eu (restrict ev z)).ofLp i := by
      simp only [scatter, restrict, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply hselect
      · intro t
        rw [hcol, dif_pos t.property.2]
        have hh : eu t = i ↔ u t.val = i.val := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
        simp [hh, ev]
      · intro t ht
        rw [hcol]
        split
        · rename_i hvJ
          have hn : u t ≠ i.val := fun he => ht ⟨he.symm ▸ i.property, hvJ⟩
          simp [hn]
        · rfl
    have hD (i : X) :
        (∑ j : Y, (∑ a : Fin m, ∑ b : Fin n,
          if r a = i.val ∧ s b = j.val then A a b else 0) * z.ofLp j) =
          (scatter er (FA (restrict es z))).ofLp i := by
      simp only [scatter, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply hselect
      · intro a
        rw [Finset.sum_comm]
        have hh : er a = i ↔ r a.val = i.val := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
        by_cases hi : r a.val = i.val
        · rw [if_pos (hh.mpr hi)]
          refine Eq.trans (b := ∑ b : Q, A a.val b.val * (restrict es z).ofLp b) ?_ ?_
          · apply hselect
            · intro b
              rw [hcol, dif_pos b.property, if_pos hi]
            · intro b hb
              rw [hcol, dif_neg hb]
          · exact (hmat (A.submatrix (Subtype.val : P → Fin m) (Subtype.val : Q → Fin n))
              (restrict es z) (a : P)).symm
        · simp [hi, hh]
      · intro a ha
        have hi : r a ≠ i.val := fun e => ha (e.symm ▸ i.property)
        simp [hi]
    change WithLp.toLp 2 ((FB z).ofLp) = WithLp.toLp 2
      (fun i => (scatter er (FA (restrict es z))).ofLp i + (scatter eu (restrict ev z)).ofLp i)
    congr 1
    funext i
    calc
      (FB z).ofLp i = ∑ j : Y, B i.val j.val * z.ofLp j :=
        hmat (B.submatrix (Subtype.val : X → Fin p) (Subtype.val : Y → Fin q)) z i
      _ = _ := by
        rw [← hD i, ← hC i]
        simp only [hB, add_mul, Finset.sum_add_distrib, add_comm]
  have hrow (h : Disjoint (Set.range r) (Set.range u)) :
      Disjoint (Set.range er) (Set.range eu) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨a, ha⟩ ⟨t, ht⟩
    exact Set.disjoint_left.mp h ⟨a.val, congrArg Subtype.val ha⟩ ⟨t.val, congrArg Subtype.val ht⟩
  have hcols (h : Disjoint (Set.range s) (Set.range v)) :
      Disjoint (Set.range es) (Set.range ev) := by
    apply Set.disjoint_left.mpr
    rintro j ⟨b, hb⟩ ⟨t, ht⟩
    exact Set.disjoint_left.mp h ⟨b.val, congrArg Subtype.val hb⟩ ⟨t.val, congrArg Subtype.val ht⟩
  have hrestr_pair (h : Disjoint (Set.range s) (Set.range v)) (z : EuclideanSpace ℝ Y) :
      ‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hd : Disjoint (Finset.univ.image es) (Finset.univ.image ev) := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hk
      exact Set.disjoint_left.mp (hcols h) ⟨b, hb⟩ ⟨t, ht⟩
    rw [hrestrict_sq es hes z, hrestrict_sq ev hev z, hsq z]
    calc
      _ = ∑ j ∈ Finset.univ.image es ∪ Finset.univ.image ev, (z.ofLp j) ^ 2 :=
        (Finset.sum_union (f := fun j : Y => (z.ofLp j) ^ 2) hd).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intros; positivity)
  have horth (h : Disjoint (Set.range r) (Set.range u))
      (w : EuclideanSpace ℝ P) (y : EuclideanSpace ℝ T) :
      ‖scatter er w + scatter eu y‖ ^ 2 = ‖scatter er w‖ ^ 2 + ‖scatter eu y‖ ^ 2 := by
    rw [hsq (scatter er w + scatter eu y), hsq (scatter er w), hsq (scatter eu y), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((scatter er w).ofLp i + (scatter eu y).ofLp i) ^ 2 = _
    by_cases hi : i ∈ Set.range er
    · rw [hscatter_out eu y i (Set.disjoint_left.mp (hrow h) hi)]
      ring
    · rw [hscatter_out er w i hi]
      ring
  have hbranch (z : EuclideanSpace ℝ Y) :
      ‖scatter er (FA (restrict es z))‖ ≤ K * ‖restrict es z‖ := by
    have heq : ‖scatter er (FA (restrict es z))‖ ≤ ‖FA (restrict es z)‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hscatter_sq er her (FA (restrict es z))).le
    exact heq.trans ((FA.le_opNorm (restrict es z)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have hcarrier (z : EuclideanSpace ℝ Y) : ‖scatter eu (restrict ev z)‖ ≤ ‖restrict ev z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hscatter_sq eu heu (restrict ev z)).le
  have hrowsq (h : Disjoint (Set.range r) (Set.range u)) (z : EuclideanSpace ℝ Y) :
      ‖FB z‖ ^ 2 ≤ K ^ 2 * ‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2 := by
    rw [hsplit z, horth h, hscatter_sq eu heu]
    have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr (hbranch z)
    rw [mul_pow] at hb
    exact add_le_add hb le_rfl
  have hrad : 0 ≤ 1 + K ^ 2 := by positivity
  have hroot : Real.sqrt (1 + K ^ 2) ^ 2 = 1 + K ^ 2 := Real.sq_sqrt hrad
  constructor
  · rintro ⟨hR, hC⟩
    let M : ℝ := max 1 K
    have hm1 : 1 ≤ M := by dsimp [M]; order
    have hmK : K ≤ M := by dsimp [M]; order
    have hm : 0 ≤ M := by linarith only [hm1]
    apply FB.opNorm_le_bound hm
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
    rw [mul_pow]
    calc
      ‖FB z‖ ^ 2 ≤ K ^ 2 * ‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2 := hrowsq hR z
      _ ≤ M ^ 2 * ‖restrict es z‖ ^ 2 + M ^ 2 * ‖restrict ev z‖ ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hK hm).mpr hmK) (sq_nonneg _)
        · have hm2 : 1 ≤ M ^ 2 := by
            simpa using (sq_le_sq₀ (show (0 : ℝ) ≤ 1 by norm_num) hm).mpr hm1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖restrict ev z‖)
      _ = M ^ 2 * (‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2) := by ring
      _ ≤ M ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hrestr_pair hC z) (sq_nonneg _)
  · intro h
    have hroot0 := Real.sqrt_nonneg (1 + K ^ 2)
    apply FB.opNorm_le_bound hroot0
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hroot0 (norm_nonneg _))).mp
    rw [mul_pow, hroot]
    rcases h with hR | hC
    · calc
        ‖FB z‖ ^ 2 ≤ K ^ 2 * ‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2 := hrowsq hR z
        _ ≤ K ^ 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hrestrict_le es hes z) (sq_nonneg _)) (hrestrict_le ev hev z)
        _ = (1 + K ^ 2) * ‖z‖ ^ 2 := by ring
    · have htri : ‖FB z‖ ≤ K * ‖restrict es z‖ + ‖restrict ev z‖ := by
        rw [hsplit z]
        exact (norm_add_le _ _).trans (add_le_add (hbranch z) (hcarrier z))
      have htri0 : 0 ≤ K * ‖restrict es z‖ + ‖restrict ev z‖ :=
        add_nonneg (mul_nonneg hK (norm_nonneg _)) (norm_nonneg _)
      calc
        ‖FB z‖ ^ 2 ≤ (K * ‖restrict es z‖ + ‖restrict ev z‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) htri0).mpr htri
        _ ≤ (1 + K ^ 2) * (‖restrict es z‖ ^ 2 + ‖restrict ev z‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖restrict es z‖ - K * ‖restrict ev z‖)]
        _ ≤ (1 + K ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hrestr_pair hC z) hrad
  /- @proof-region region.target-node.session.73624bbc46450bf4 end -/

end Statlib.Imported
