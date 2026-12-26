import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_3544930379_dda94d77_5a44ae2b
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_368254771_5f53e246_6c15a851
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem taylor_dyadic_factorization_8bd81ce9 : ∀ (d J : ℕ) (_hJ : 0 < J)
    (α : Fin d → ℕ) (f : UnitCube d → ℝ) (x : UnitCube d),
    let K : ℕ := 2 ^ J
    let hK : 0 < K := pow_pos (by decide : 0 < (2 : ℕ)) J
    let g : UnitCube d → ℝ := fun y =>
      multiPartial α f y / (∏ i : Fin d, ((α i).factorial : ℝ))
    taylorMultiTerm hK α f x =
      ∑ η : TaylorDyadic.Parity α, ∑ lam : TaylorDyadic.Group α J,
        TaylorDyadic.component g η lam x := by
  /- @proof-region region.target-node.session.49a78e9f5cf07253 begin -/
  classical
  intro d J hJ α f x K hK g
  let h : ℝ := TaylorDyadic.mesh J
  have hh : h = (K : ℝ)⁻¹ := by
    dsimp [h, TaylorDyadic.mesh, K]
    norm_num
  have hL : taylorMultiTerm hK α f x =
      ∑ τ : Fin d → Fin (K + 1),
        (∏ i : Fin d, max (1 - (|(K : ℝ) * (x i : ℝ) - ((τ i).val : ℝ)|)) 0 *
          ((x i : ℝ) - ((τ i).val : ℝ) * h) ^ α i) * g (gridVertex hK τ) := by
    unfold taylorMultiTerm gridWeight
    apply Finset.sum_congr rfl
    intro τ hτ
    change (∏ i : Fin d, max (1 - |(K : ℝ) * (x i : ℝ) - ((τ i).val : ℝ)|) 0) *
        g (gridVertex hK τ) *
        (∏ i : Fin d, ((x i : ℝ) - ((τ i).val : ℝ) / (K : ℝ)) ^ α i) = _
    simp only [hh, div_eq_mul_inv, Finset.prod_mul_distrib]
    ring
  let p : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let N := Fin (K + 1)
  let D := Fin 2 ⊕ (Σ l : Fin J, Fin (2 ^ l.val) × Fin 3)
  let c : Fin 3 → ℝ := fun v => if v = 1 then 1 else -1 / 2
  let nd : N → Set.Icc (0 : ℝ) 1 := fun n => p ((n.val : ℝ) * h)
  let L : Fin d → N → ℝ := fun i n =>
    max (1 - |(K : ℝ) * (x i : ℝ) - (n.val : ℝ)|) 0 *
      ((x i : ℝ) - (n.val : ℝ) * h) ^ α i
  let DW : Fin d → D → ℝ := fun i a => match a with
    | .inl e => TaylorDyadic.endpoint e (x i : ℝ)
    | .inr ⟨l, b, v⟩ =>
      let H := TaylorDyadic.mesh l.val
      (2 / H) * TaylorDyadic.tent H b.val (x i : ℝ) * c v
  let DZ : D → Set.Icc (0 : ℝ) 1 := fun a => match a with
    | .inl e => p (e.val : ℝ)
    | .inr ⟨l, b, v⟩ => p (((b.val : ℝ) + (v.val : ℝ) / 2) * TaylorDyadic.mesh l.val)
  have hD (i : Fin d) (hi : α i = 0) (F : Set.Icc (0 : ℝ) 1 → ℝ) :
      (∑ n : N, L i n * F (nd n)) = ∑ a : D, DW i a * F (DZ a) := by
    have hcK : (K : ℝ) = (2 : ℝ) ^ J := by simp [K]
    simpa only [N, D, L, hi, pow_zero, mul_one, nd, h, hcK, DW, DZ,
      Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type] using
      dyadic_inactive_interpolation_5f53e246 J (x i) F
  let E : Fin d → Type := fun i => {e : Fin 2 // α i = 1 → e = 1}
  let A : Fin d → Type := fun i => E i × Fin K × Fin 2
  let θ : Fin d → Fin 2 → ℝ := fun i e =>
    let H := fun b => TaylorDyadic.nodalHat J b (x i : ℝ)
    max (H 0) (H 1) * (H 1 ^ (α i - 1) + (-1 : ℝ) ^ (α i + e.val) * H 0 ^ (α i - 1)) / 2
  let V : Fin d → Fin K → ℝ := fun i k => TaylorDyadic.tent h k.val (x i : ℝ)
  let AW : (i : Fin d) → A i → ℝ := fun i a =>
    h ^ (α i - 1) * θ i a.1.val * V i a.2.1 *
      (-1 : ℝ) ^ ((α i + a.1.val.val) * a.2.1.val) * (-1 : ℝ) ^ (a.1.val.val * a.2.2.val)
  let AZ : (i : Fin d) → A i → Set.Icc (0 : ℝ) 1 := fun _ a =>
    p (((a.2.1.val : ℝ) + (a.2.2.val : ℝ)) * h)
  letI (i : Fin d) : Fintype (E i) := Subtype.fintype _
  letI (i : Fin d) : Fintype (A i) := inferInstanceAs (Fintype (E i × Fin K × Fin 2))
  have hA (i : Fin d) (hi : 0 < α i) (F : Set.Icc (0 : ℝ) 1 → ℝ) :
      (∑ n : N, L i n * F (nd n)) = ∑ a : A i, AW i a * F (AZ i a) := by
    let R := fun e : Fin 2 => ∑ k : Fin K, ∑ v : Fin 2,
      h ^ (α i - 1) * θ i e * V i k * (-1 : ℝ) ^ ((α i + e.val) * k.val) *
        (-1 : ℝ) ^ (e.val * v.val) * F (p (((k.val : ℝ) + (v.val : ℝ)) * h))
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => α i = 1 → e = 1), R e :=
        dyadic_active_kernel_dda94d77 J (α i) hJ hi (x i) F
      _ = ∑ e : E i, R e.val := Finset.sum_subtype _ (by simp) R
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]; rfl
  have hnd (τ : Fin d → N) : gridVertex hK τ = fun i => nd (τ i) := by
    funext i
    change gridVertex hK τ i = p (((τ i).val : ℝ) * h)
    have hv : (gridVertex hK τ i : ℝ) = ((τ i).val : ℝ) * h := by
      change ((τ i).val : ℝ) / (K : ℝ) = _
      rw [hh, div_eq_mul_inv]
    rw [← hv]
    exact (Set.projIcc_of_mem zero_le_one (gridVertex hK τ i).property).symm
  rw [hL]
  simp only [hnd]
  change (∑ τ : Fin d → N, (∏ i, L i (τ i)) * g (fun i => nd (τ i))) = _
  let B : Fin d → Type := fun i => if 0 < α i then A i else D
  letI (i : Fin d) : Fintype (B i) := by
    dsimp only [B]
    split <;> infer_instance
  let BW : (i : Fin d) → B i → ℝ := fun i => by
    by_cases hi : 0 < α i
    · exact fun b => AW i (cast (if_pos hi) b)
    · exact fun b => DW i (cast (if_neg hi) b)
  let BZ : (i : Fin d) → B i → Set.Icc (0 : ℝ) 1 := fun i => by
    by_cases hi : 0 < α i
    · exact fun b => AZ i (cast (if_pos hi) b)
    · exact fun b => DZ (cast (if_neg hi) b)
  have hB (i : Fin d) (F : Set.Icc (0 : ℝ) 1 → ℝ) :
      (∑ n : N, L i n * F (nd n)) = ∑ b : B i, BW i b * F (BZ i b) := by
    by_cases hi : 0 < α i
    · refine (hA i hi F).trans (Fintype.sum_equiv (Equiv.cast (if_pos hi).symm) _ _ ?_)
      intro a
      simp [BW, BZ, hi]
    · refine (hD i (Nat.eq_zero_of_not_pos hi) F).trans
        (Fintype.sum_equiv (Equiv.cast (if_neg hi).symm) _ _ ?_)
      intro a
      simp [BW, BZ, hi]
  let Q (i : Fin d) : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image nd ∪ Finset.univ.image (BZ i)
  let TL (i : Fin d) (T : Type) [Fintype T] (w : T → ℝ) (z : T → Set.Icc (0 : ℝ) 1)
      (y : Q i) : ℝ := ∑ a : T, w a * (if z a = y.val then 1 else 0)
  have expand (T : Fin d → Type) [∀ i, Fintype (T i)]
      (w : (i : Fin d) → T i → ℝ) (z : (i : Fin d) → T i → Set.Icc (0 : ℝ) 1)
      (hz : ∀ i a, z i a ∈ Q i) :
      (∑ a : (i : Fin d) → T i, (∏ i, w i (a i)) * g (fun i => z i (a i))) =
        ∑ y : (i : Fin d) → Q i, (∏ i, TL i (T i) (w i) (z i) (y i)) *
          g (fun i => (y i).val) := by
    symm
    unfold TL
    simp only [Fintype.prod_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    let y₀ : (i : Fin d) → Q i := fun i => ⟨z i (a i), hz i (a i)⟩
    rw [Finset.sum_eq_single y₀]
    · simp [y₀]
    · intro y hy hne
      obtain ⟨i, hi⟩ : ∃ i, z i (a i) ≠ (y i).val := by
        by_contra! hn
        exact hne (funext fun j => Subtype.ext (hn j).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  have hs : (∑ a : Fin d → N, (∏ i, L i (a i)) * g (fun i => nd (a i))) =
      ∑ b : (i : Fin d) → B i, (∏ i, BW i (b i)) * g (fun i => BZ i (b i)) := by
    rw [expand (fun _ => N) L (fun _ => nd) (by intro i a; simp [Q]),
      expand B BW BZ (by intro i a; simp [Q])]
    apply Finset.sum_congr rfl
    intro y hy
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact hB i (fun a => if a = (y i).val then 1 else 0)
  rw [hs]
  let Ac := TaylorDyadic.Active α
  let Ic := TaylorDyadic.Inactive α
  have ic (i : Fin d) : (¬ 0 < α i) ↔ α i = 0 := by omega
  let eB : ((i : Fin d) → B i) ≃ ((i : Ac) → A i.val) × (Ic → D) :=
    (Equiv.piEquivPiSubtypeProd (fun i => 0 < α i) B).trans
      (Equiv.prodCongr
        (Equiv.piCongrRight fun i : Ac => Equiv.cast (if_pos i.property))
        ((Equiv.piCongrLeft (fun i : Ic => B i.val)
            (Equiv.subtypeEquivRight ic)).trans
          (Equiv.piCongrRight fun i : Ic => Equiv.cast (if_neg ((ic i.val).2 i.property)))))
  let samp (a : (i : Ac) → A i.val) (z : Ic → D) : UnitCube d := fun i =>
    if hi : 0 < α i then AZ i (a ⟨i, hi⟩) else DZ (z ⟨i, Nat.eq_zero_of_not_pos hi⟩)
  let F₀ : (((i : Ac) → A i.val) × (Ic → D)) → ℝ := fun az =>
    ((∏ i : Ac, AW i.val (az.1 i)) * ∏ j : Ic, DW j.val (az.2 j)) * g (samp az.1 az.2)
  have eBa (b : (i : Fin d) → B i) (i : Ac) :
      (eB b).1 i = cast (if_pos i.property) (b i.val) := rfl
  have eBi (b : (i : Fin d) → B i) (i : Ic) :
      (eB b).2 i = cast (if_neg ((ic i.val).2 i.property)) (b i.val) := rfl
  have splitB : (∑ b : (i : Fin d) → B i, (∏ i, BW i (b i)) * g (fun i => BZ i (b i))) =
      ∑ az, F₀ az := by
    apply Fintype.sum_equiv eB
    intro b
    unfold F₀
    congr 1
    · rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => 0 < α i)]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp [eBa, BW, i.property]
      · apply Fintype.prod_equiv (Equiv.subtypeEquivRight ic)
        intro i
        simp [eBi, BW, i.property, Equiv.subtypeEquivRight]
    · congr 1
      funext i
      by_cases hi : 0 < α i <;> simp [samp, eBa, eBi, BZ, hi]
  rw [splitB, Fintype.sum_prod_type]
  let T := Σ l : Fin J, Fin (2 ^ l.val) × Fin 3
  let G := Σ S : Finset Ic, (S → T) × ({j : Ic // j ∉ S} → Fin 2)
  let joinI : G → Ic → D := fun ⟨S, t, e⟩ j =>
    if hj : j ∈ S then Sum.inr (t ⟨j, hj⟩) else Sum.inl (e ⟨j, hj⟩)
  let discr (z : Ic → D) : Finset Ic := Finset.univ.filter fun j => (z j).isRight = true
  have dj (S : Finset Ic) (t : S → T) (e : {j : Ic // j ∉ S} → Fin 2) :
      discr (joinI ⟨S, t, e⟩) = S := by
    ext j
    by_cases hj : j ∈ S <;> simp [discr, joinI, hj, Sum.isRight]
  have injI : Function.Injective joinI := by
    intro a b hab
    rcases a with ⟨S, t, e⟩
    rcases b with ⟨S', t', e'⟩
    have hSS : S = S' := by simpa only [dj] using congrArg discr hab
    subst S'
    have ht : t = t' := by
      funext j
      have heq : Sum.inr (α := Fin 2) (t j) = Sum.inr (t' j) := by
        simpa only [joinI, j.property, dite_true] using congrFun hab j.val
      injection heq
    have he : e = e' := by
      funext j
      have heq : Sum.inl (β := T) (e j) = Sum.inl (e' j) := by
        simpa only [joinI, j.property, dite_false] using congrFun hab j.val
      injection heq
    subst t'
    subst e'
    rfl
  have surjI : Function.Surjective joinI := by
    intro z
    let S := discr z
    have hmem (j : Ic) : j ∈ S ↔ (z j).isRight = true := by simp [S, discr]
    have ht (j : S) : ∃ t : T, z j.val = Sum.inr t := by
      have hm := (hmem j.val).mp j.property
      cases hj : z j.val with
      | inl b => simp [hj, Sum.isRight] at hm
      | inr b => exact ⟨b, rfl⟩
    have he (j : {j : Ic // j ∉ S}) : ∃ e : Fin 2, z j.val = Sum.inl e := by
      have hn := j.property
      cases hj : z j.val with
      | inl b => exact ⟨b, rfl⟩
      | inr b => exact (hn ((hmem j.val).mpr (by simp [hj, Sum.isRight]))).elim
    let t : S → T := fun j => Classical.choose (ht j)
    let e : {j : Ic // j ∉ S} → Fin 2 := fun j => Classical.choose (he j)
    refine ⟨⟨S, t, e⟩, ?_⟩
    funext j
    by_cases hj : j ∈ S
    · simpa only [joinI, hj, dite_true, t] using (Classical.choose_spec (ht ⟨j, hj⟩)).symm
    · simpa only [joinI, hj, dite_false, e] using (Classical.choose_spec (he ⟨j, hj⟩)).symm
  let eI : G ≃ (Ic → D) := Equiv.ofBijective joinI ⟨injI, surjI⟩
  have sumI (a : (i : Ac) → A i.val) :
      (∑ z : Ic → D, F₀ (a,z)) = ∑ y : G, F₀ (a,joinI y) :=
    (Fintype.sum_equiv eI (fun y => F₀ (a,joinI y)) (fun z => F₀ (a,z)) (fun _ => rfl)).symm
  simp only [sumI]
  have hG : (∑ a : (i : Ac) → A i.val, ∑ y : G, F₀ (a,joinI y)) =
      ∑ ay : ((i : Ac) → A i.val) × G, F₀ (ay.1,joinI ay.2) := by
    rw [Fintype.sum_prod_type]
  rw [hG]
  let U := Σ η : TaylorDyadic.Parity α, Σ lam : TaylorDyadic.Group α J,
    Σ kb : TaylorDyadic.Cells lam, ((j : lam.1) → Fin 3) × (Ac → Fin 2)
  letI (lam : TaylorDyadic.Group α J) : Fintype (TaylorDyadic.Cells lam) := by
    change Fintype ((Ac → Fin K) × ((j : lam.1) → Fin (2 ^ (lam.2.1 j).val)))
    infer_instance
  letI : Fintype (TaylorDyadic.Parity α) := Subtype.fintype _
  letI (lam : TaylorDyadic.Group α J) : Fintype
      (Σ _ : TaylorDyadic.Cells lam, ((j : lam.1) → Fin 3) × (Ac → Fin 2)) :=
    Sigma.instFintype
  letI : Fintype (Σ lam : TaylorDyadic.Group α J,
      Σ _ : TaylorDyadic.Cells lam, ((j : lam.1) → Fin 3) × (Ac → Fin 2)) :=
    Sigma.instFintype
  letI : Fintype U := Sigma.instFintype
  let re : (((i : Ac) → A i.val) × G) ≃ U := {
    toFun := fun ⟨a, S, t, e⟩ =>
      ⟨⟨fun i => (a i).1.val, fun i => (a i).1.property⟩,
        ⟨S, (fun j => (t j).1), e⟩, (fun i => (a i).2.1, fun j => (t j).2.1),
        (fun j => (t j).2.2), fun i => (a i).2.2⟩
    invFun := fun ⟨η, lam, kb, v, ν⟩ =>
      (fun i => (⟨η.val i, η.property i⟩, kb.1 i, ν i),
        ⟨lam.1, (fun j => ⟨lam.2.1 j, kb.2 j, v j⟩), lam.2.2⟩)
    left_inv := by rintro ⟨a, S, t, e⟩; rfl
    right_inv := by rintro ⟨η, lam, kb, v, ν⟩; rfl }
  have hre : (∑ ay : ((i : Ac) → A i.val) × G, F₀ (ay.1,joinI ay.2)) =
      ∑ u : U, F₀ ((re.symm u).1,joinI (re.symm u).2) := by
    apply Fintype.sum_equiv re
    intro ay
    rw [re.symm_apply_apply]
  have hexp : (∑ i : Ac, (α i.val - 1)) = (∑ i : Fin d, α i) - Fintype.card Ac := by
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun i : Fin d => 0 < α i) α
    have hz : (∑ i : {i : Fin d // ¬ 0 < α i}, α i.val) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact Nat.eq_zero_of_not_pos i.property
    rw [hz, add_zero] at hsum
    have hsplit : (∑ i : Ac, ((α i.val - 1) + 1)) = ∑ i : Ac, α i.val := by
      apply Finset.sum_congr rfl
      intro i hi
      have hp := i.property
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsplit
    change (∑ i : Ac, α i.val) = _ at hsum
    rw [← hsum, ← hsplit]
    change _ = _ + Fintype.card Ac - Fintype.card Ac
    omega
  rw [hre]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro η hη
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro lam hlam
  rw [Fintype.sum_sigma]
  simp only [TaylorDyadic.component, TaylorDyadic.groupCoefficient, TaylorDyadic.activeCoefficient,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro kb hkb
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro ν hν
  let a : (i : Ac) → A i.val := fun i => (⟨η.val i, η.property i⟩, kb.1 i, ν i)
  let z : Ic → D := joinI ⟨lam.1, (fun j => ⟨lam.2.1 j, kb.2 j, v j⟩), lam.2.2⟩
  let DT (j : lam.1) : ℝ :=
    let H := TaylorDyadic.mesh (lam.2.1 j).val
    (2 / H) * TaylorDyadic.tent H (kb.2 j).val (x j.val.val : ℝ)
  have hpI : (∏ j : Ic, DW j.val (z j)) =
      ((∏ j : lam.1, DT j) * ∏ j : lam.1, c (v j)) *
        (∏ j : {j : Ic // j ∉ lam.1}, TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Ic => j ∈ lam.1)]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine @Fintype.prod_equiv (↥lam.1) (↥lam.1) ℝ
        (Subtype.fintype (fun j : Ic => j ∈ lam.1)) (inferInstance : Fintype (↥lam.1)) _
        (Equiv.refl _) _ _ ?_
      intro j
      change DW j.val.val (z j.val) = DT j * c (v j)
      have hj : j.val ∈ lam.1 := j.property
      simp only [z, joinI, hj, dite_true, DW, DT]
      rfl
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [z, joinI, j.property, dite_false, DW]
  have hpA : (∏ i : Ac, AW i.val (a i)) =
      h ^ ((∑ i : Fin d, α i) - Fintype.card Ac) *
        TaylorDyadic.theta J η (fun i => (x i.val : ℝ)) *
        (∏ i : Ac, V i.val (kb.1 i)) *
        (-1 : ℝ) ^ (∑ i : Ac, (α i.val + (η.val i).val) * (kb.1 i).val) *
        (-1 : ℝ) ^ (∑ i : Ac, (η.val i).val * (ν i).val) := by
    simp only [AW, a, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hexp]
    rfl
  have hz (j : Ic) : DZ (z j) = (if hj : j ∈ lam.1 then
      let i : lam.1 := ⟨j, hj⟩
      p ((((kb.2 i).val : ℝ) + ((v i).val : ℝ) / 2) * TaylorDyadic.mesh (lam.2.1 i).val)
      else p ((lam.2.2 ⟨j, hj⟩).val : ℝ)) := by
    by_cases hj : j ∈ lam.1 <;> simp [z, joinI, DZ, hj]
  change (((∏ i : Ac, AW i.val (a i)) * ∏ j : Ic, DW j.val (z j)) * g (samp a z)) = _
  rw [hpA, hpI]
  simp only [samp, hz, AZ, a, V, DT, h, c, p]
  ring
  /- @proof-region region.target-node.session.49a78e9f5cf07253 end -/

end

end Statlib.Imported
