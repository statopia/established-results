import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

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
theorem register_lift_layer_bounds_8692ec9b : ∀ (d H : ℕ) (hH : 1 ≤ H) (b : ℝ) (hb : 0 ≤ b)
    (A : VectorReLUNet d 1 H) (R : VectorReLUNet (d + 1) (d + 1) H)
    (split : ∀ (l : ℕ), 0 < l → l ≤ H →
      (Fin (A.p l) ⊕ Fin (d + 1)) ≃ Fin (R.p l)),
    let r : (k : Fin (H + 1)) → Fin (d + 1) → Fin (R.p k.val) :=
      fun k j => if hk : k.val = 0 then
        Fin.cast ((congrArg R.p hk).trans R.inputWidth).symm j
      else
        split k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) (Sum.inr j)
    let a : (k : Fin (H + 1)) → Fin (A.p k.val) → Fin (R.p k.val) :=
      fun k i => if hk : k.val = 0 then
        r k (Fin.castSucc (Fin.cast ((congrArg A.p hk).trans A.inputWidth) i))
      else
        split k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) (Sum.inl i)
    let T := fun (k : Fin (H + 1)) => (A.weight k).mulVec
    let M := fun (k : Fin (H + 1)) => (R.weight k).mulVec
    (∀ (k : Fin (H + 1)) (hk : k.val < H) (z : Fin (R.p k.val) → ℝ)
        (i : Fin (A.p (k.val + 1))),
      M k z (split (k.val + 1) (Nat.succ_pos k.val) (Nat.succ_le_of_lt hk) (Sum.inl i)) =
        T k (z ∘ a k) i) →
    (∀ (k : Fin (H + 1)) (hk : k.val < H) (i : Fin (A.p (k.val + 1))),
      R.bias k (split (k.val + 1) (Nat.succ_pos k.val) (Nat.succ_le_of_lt hk) (Sum.inl i)) =
        A.bias k i) →
    (∀ (k : Fin (H + 1)) (hk : k.val < H) (z : Fin (R.p k.val) → ℝ)
        (j : Fin (d + 1)),
      M k z (split (k.val + 1) (Nat.succ_pos k.val) (Nat.succ_le_of_lt hk) (Sum.inr j)) =
        z (r k j)) →
    (∀ (z : Fin (R.p H) → ℝ) (j : Fin (d + 1)),
      M (Fin.last H) z (Fin.cast R.outputWidth.symm j) =
        z (r (Fin.last H) j) +
          b * T (Fin.last H) (z ∘ a (Fin.last H)) (Fin.cast A.outputWidth.symm (0 : Fin 1)) *
            (if j = Fin.last d then (1 : ℝ) else 0)) →
    R.layerSSNP 0 ≤ Real.sqrt (1 + (A.layerSSNP 0) ^ (2 : ℕ)) ∧
      (∀ (k : Fin (H + 1)), 0 < k.val → k.val < H →
        R.layerSSNP k ≤ max 1 (A.layerSSNP k)) ∧
      R.layerSSNP (Fin.last H) ≤ Real.sqrt (1 + (b * A.layerSSNP (Fin.last H)) ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.f27baf4c0d46897f begin -/
  classical
  intro d H hH b hb A R split r a T M hT hB hM hlast
  let energy (n : ℕ) (I : Finset (Fin n)) (z : Fin n → ℝ) : ℝ := ∑ i ∈ I, (z i)^2
  have energy_nonneg (n : ℕ) (I : Finset (Fin n)) (z : Fin n → ℝ) :
      0 ≤ energy n I z := Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
  have norm_energy (n : ℕ) (I : Finset (Fin n))
      (v : EuclideanSpace ℝ {i : Fin n // i ∈ I}) (z : Fin n → ℝ)
      (hz : ∀ i : {i : Fin n // i ∈ I}, v.ofLp i = z i.val) :
      ‖v‖ ^ 2 = energy n I z := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold energy
    rw [Finset.sum_subtype I (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz, Real.norm_eq_abs, sq_abs]
  have subapply (d₁ e₁ : ℕ) (N : VectorReLUNet d₁ e₁ H) (k : Fin (H+1))
      (I : Finset (Fin (N.p (k.val+1)))) (J : Finset (Fin (N.p k.val)))
      (z : Fin (N.p k.val) → ℝ) (hz : ∀ j ∉ J, z j = 0) :
      let B := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
        (fun j : {j // j ∈ J} => j.val)
      let v : EuclideanSpace ℝ {j // j ∈ J} := WithLp.toLp 2 (fun j => z j.val)
      ∀ i : {i // i ∈ I}, ((Matrix.toEuclideanLin B) v).ofLp i = (N.weight k).mulVec z i.val := by
    dsimp only
    intro i
    rw [Matrix.ofLp_toEuclideanLin_apply]
    change (∑ j : {j // j ∈ J}, N.weight k i.val j.val * z j.val) = ∑ j, N.weight k i.val j * z j
    rw [← Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => N.weight k i.val j * z j)]
    calc
      _ = ∑ j, if j ∈ J then N.weight k i.val j * z j else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ J <;> simp [hj, hz j]
  have sub_nonneg (d₁ e₁ : ℕ) (N : VectorReLUNet d₁ e₁ H) (k : Fin (H+1))
      (I : Finset (Fin (N.p (k.val+1)))) (J : Finset (Fin (N.p k.val))) :
      0 ≤ N.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have admissible_exists (d₁ e₁ : ℕ) (N : VectorReLUNet d₁ e₁ H) (l : ℕ)
      (hl : l < H+2) : ∃ I, N.admissible l I := by
    cases l with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ l =>
      by_cases hk : l < H
      · let i : Fin (N.p (l+1)) := ⟨0, N.positiveWidth ⟨l+1, hl⟩⟩
        refine ⟨{i}, ?_⟩
        simp only [VectorReLUNet.admissible, dif_pos hk]
        intro u v hu hv hne
        have hu' : u = i := Finset.mem_singleton.mp hu
        have hv' : v = i := Finset.mem_singleton.mp hv
        exact (hne (hu'.trans hv'.symm)).elim
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
  have layer_upper (d₁ e₁ : ℕ) (N : VectorReLUNet d₁ e₁ H) (k : Fin (H+1))
      (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ I J, N.admissible (k.val+1) I → N.admissible k.val J →
        ∀ z : Fin (N.p k.val) → ℝ, (∀ j ∉ J, z j = 0) →
          energy _ I ((N.weight k).mulVec z) ≤ C^2 * energy _ J z) :
      N.layerSSNP k ≤ C := by
    unfold VectorReLUNet.layerSSNP
    apply csSup_le
    · obtain ⟨I,hI⟩ := admissible_exists d₁ e₁ N (k.val+1) (by omega)
      obtain ⟨J,hJ⟩ := admissible_exists d₁ e₁ N k.val (by omega)
      exact ⟨_, I, J, hI, hJ, rfl⟩
    · rintro c ⟨I,J,hI,hJ,rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split
      · exact hC
      · apply ContinuousLinearMap.opNorm_le_bound _ hC
        intro v
        let z : Fin (N.p k.val) → ℝ := fun j => if hj : j ∈ J then v.ofLp ⟨j,hj⟩ else 0
        have hz : ∀ j ∉ J, z j = 0 := fun j hj => dif_neg hj
        have hv : ∀ j : {j // j ∈ J}, v.ofLp j = z j.val := by
          intro j
          simp [z, j.property]
        have hv' : WithLp.toLp 2 (fun j : {j // j ∈ J} => z j.val) = v := by
          have he : (fun j : {j // j ∈ J} => z j.val) = v.ofLp := funext (fun j => (hv j).symm)
          rw [he]
        have ho := norm_energy _ I _ _ (by
          intro i
          simpa only [hv'] using subapply d₁ e₁ N k I J z hz i)
        have hi := norm_energy _ J v z hv
        have hh := h I J hI hJ z hz
        rw [← ho, ← hi, ← mul_pow] at hh
        change ‖(Matrix.toEuclideanLin _) v‖ ≤ C * ‖v‖
        exact le_of_sq_le_sq hh (mul_nonneg hC (norm_nonneg _))
  have sub_le_layer (k : Fin (H+1)) (I : Finset (Fin (A.p (k.val+1))))
      (J : Finset (Fin (A.p k.val))) (hI : A.admissible (k.val+1) I) (hJ : A.admissible k.val J) :
      A.submatrixNorm k I J ≤ A.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP
    refine le_csSup ?_ ?_
    swap
    · exact ⟨I,J,hI,hJ,rfl⟩
    let f : Finset (Fin (A.p (k.val+1))) × Finset (Fin (A.p k.val)) → ℝ :=
      fun P => A.submatrixNorm k P.1 P.2
    apply ((Set.finite_range f).subset ?_).bddAbove
    rintro c ⟨I',J',_,_,rfl⟩
    exact ⟨(I',J'), rfl⟩
  have layer_nonneg (k : Fin (H+1)) : 0 ≤ A.layerSSNP k := by
    obtain ⟨I,hI⟩ := admissible_exists d 1 A (k.val+1) (by omega)
    obtain ⟨J,hJ⟩ := admissible_exists d 1 A k.val (by omega)
    exact (sub_nonneg d 1 A k I J).trans (sub_le_layer k I J hI hJ)
  have branch_energy (k : Fin (H+1)) (I : Finset (Fin (A.p (k.val+1))))
      (J : Finset (Fin (A.p k.val))) (hI : A.admissible (k.val+1) I) (hJ : A.admissible k.val J)
      (z : Fin (A.p k.val) → ℝ) (hz : ∀ j ∉ J, z j = 0) :
      energy _ I (T k z) ≤ (A.layerSSNP k)^2 * energy _ J z := by
    by_cases hempty : I = ∅ ∨ J = ∅
    · rcases hempty with rfl | rfl
      · simpa [energy] using mul_nonneg (sq_nonneg (A.layerSSNP k)) (energy_nonneg _ J z)
      · have hz' : z = 0 := funext (fun j => hz j (by simp))
        simp [energy, T, hz']
    · let B := (A.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
      let v : EuclideanSpace ℝ {j // j ∈ J} := WithLp.toLp 2 (fun j => z j.val)
      let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
      have hF : ‖F‖ ≤ A.layerSSNP k := by
        simpa only [VectorReLUNet.submatrixNorm, if_neg hempty] using sub_le_layer k I J hI hJ
      have h := (F.le_opNorm v).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg v))
      have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (layer_nonneg k) (norm_nonneg v))).2 h
      rw [mul_pow, norm_energy _ J v z (fun _ => rfl)] at hh
      have ho : ‖F v‖ ^ 2 = energy _ I (T k z) :=
        norm_energy _ I _ _ (subapply d 1 A k I J z hz)
      rwa [ho] at hh
  let pull (n m : ℕ) (I : Finset (Fin m)) (f : Fin n → Fin m) : Finset (Fin n) :=
    Finset.univ.filter (fun i => f i ∈ I)
  have mem_pull (n m : ℕ) (I : Finset (Fin m)) (f : Fin n → Fin m) (i : Fin n) :
      i ∈ pull n m I f ↔ f i ∈ I := by simp [pull]
  have full_energy (n : ℕ) (I : Finset (Fin n)) (z : Fin n → ℝ)
      (hz : ∀ j ∉ I, z j = 0) : energy n I z = energy n Finset.univ z := by
    apply Finset.sum_subset (fun _ _ => Finset.mem_univ _)
    intro i _ hi
    simp [hz i hi]
  have hidden_adm (k : Fin (H+1)) (hk : k.val < H) (I : Finset (Fin (R.p (k.val+1))))
      (hI : R.admissible (k.val+1) I) :
      A.admissible (k.val+1) (pull _ _ I (fun i =>
        split (k.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk) (Sum.inl i))) := by
    let e := split (k.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk)
    rcases k with ⟨k,hk'⟩
    simp only [VectorReLUNet.admissible, dif_pos hk] at hI ⊢
    intro i j hi hj hij hop
    have hW : A.weight ⟨k,hk'⟩ i = -A.weight ⟨k,hk'⟩ j := congrArg Prod.fst hop
    have hBias : A.bias ⟨k,hk'⟩ i = -A.bias ⟨k,hk'⟩ j := congrArg Prod.snd hop
    have hv (z : Fin (R.p k) → ℝ) : M ⟨k,hk'⟩ z (e (Sum.inl i)) = - M ⟨k,hk'⟩ z (e (Sum.inl j)) := by
      rw [hT ⟨k,hk'⟩ hk z i, hT ⟨k,hk'⟩ hk z j]
      change (∑ l, A.weight ⟨k,hk'⟩ i l * z (a ⟨k,hk'⟩ l)) =
        -(∑ l, A.weight ⟨k,hk'⟩ j l * z (a ⟨k,hk'⟩ l))
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      have hwl : A.weight ⟨k,hk'⟩ i l = -A.weight ⟨k,hk'⟩ j l := congrFun hW l
      rw [hwl, neg_mul]
    have hrw : R.weight ⟨k,hk'⟩ (e (Sum.inl i)) = -R.weight ⟨k,hk'⟩ (e (Sum.inl j)) := by
      funext l
      simpa only [M, Matrix.mulVec_single_one, Matrix.col_apply] using hv (Pi.single l 1)
    have hrb : R.bias ⟨k,hk'⟩ (e (Sum.inl i)) = -R.bias ⟨k,hk'⟩ (e (Sum.inl j)) := by
      rw [hB ⟨k,hk'⟩ hk i, hB ⟨k,hk'⟩ hk j, hBias]
    apply hI (e (Sum.inl i)) (e (Sum.inl j)) ((mem_pull _ _ _ _ _).mp hi) ((mem_pull _ _ _ _ _).mp hj)
    · exact fun he => hij (Sum.inl_injective (e.injective he))
    · exact Prod.ext hrw hrb
  have hidden_col (k : Fin (H+1)) (hk : 0 < k.val) (J : Finset (Fin (R.p k.val)))
      (hJ : R.admissible k.val J) : A.admissible k.val (pull _ _ J (a k)) := by
    rcases k with ⟨l,hl⟩
    cases l with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ l =>
      have hl' : l < H := by change l+1 < H+1 at hl; omega
      simpa only [a, dif_neg (Nat.succ_ne_zero l)] using hidden_adm ⟨l, by omega⟩ hl' J hJ
  have energy_split (n m : ℕ) (e : Fin n ⊕ Fin (d+1) ≃ Fin m)
      (I : Finset (Fin m)) (y : Fin m → ℝ) :
      energy m I y = energy n (pull _ _ I (fun i => e (Sum.inl i))) (fun i => y (e (Sum.inl i))) +
        energy (d+1) (pull _ _ I (fun j => e (Sum.inr j))) (fun j => y (e (Sum.inr j))) := by
    let f : Fin m → ℝ := fun i => if i ∈ I then (y i)^2 else 0
    have h : energy m I y = ∑ i, f i := by
      simpa [energy, f, ← Finset.sum_filter]
    rw [h, ← e.sum_comp f, Fintype.sum_sum_type]
    simp only [energy, pull, Finset.sum_filter, f]
  have energy_mono (n : ℕ) (I : Finset (Fin n)) (y : Fin n → ℝ) :
      energy n I y ≤ energy n Finset.univ y :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) (fun i _ _ => sq_nonneg (y i))
  have input_hidden (k : Fin (H+1)) (hk : 0 < k.val) (z : Fin (R.p k.val) → ℝ) :
      energy _ Finset.univ z = energy _ Finset.univ (z ∘ a k) + energy _ Finset.univ (z ∘ r k) := by
    simp only [a, r, dif_neg (Nat.ne_of_gt hk), Function.comp_def]
    simpa [pull] using energy_split _ _ (split k.val hk (Nat.le_of_lt_succ k.isLt)) Finset.univ z
  have input_zero (k : Fin (H+1)) (hk : k.val = 0) (z : Fin (R.p k.val) → ℝ) :
      energy _ Finset.univ (z ∘ a k) ≤ energy _ Finset.univ z ∧
      energy _ Finset.univ (z ∘ r k) = energy _ Finset.univ z := by
    let er := finCongr ((congrArg R.p hk).trans R.inputWidth).symm
    let ea : Fin (A.p k.val) ↪ Fin (R.p k.val) := ⟨a k, by
      simp only [a, r, dif_pos hk]
      exact (Fin.cast_injective _).comp ((Fin.castSucc_injective d).comp (Fin.cast_injective _))⟩
    constructor
    · change (∑ i, (z (ea i))^2) ≤ ∑ i, (z i)^2
      rw [← Finset.sum_map Finset.univ ea (fun i => (z i)^2)]
      exact energy_mono _ _ _
    · simp only [r, dif_pos hk, energy, Function.comp_def]
      exact er.sum_comp (fun i => (z i)^2)
  have col_adm (k : Fin (H+1)) (J : Finset (Fin (R.p k.val))) (hJ : R.admissible k.val J) :
      A.admissible k.val (pull _ _ J (a k)) := by
    by_cases hk : k.val = 0
    · rcases k with ⟨l, hl⟩
      change l = 0 at hk
      subst l
      change J = Finset.univ at hJ
      subst J
      change pull _ _ Finset.univ _ = Finset.univ
      simp [pull]
    · exact hidden_col k (Nat.pos_of_ne_zero hk) J hJ
  have hidden_output (k : Fin (H+1)) (hk : k.val < H)
      (I : Finset (Fin (R.p (k.val+1)))) (J : Finset (Fin (R.p k.val)))
      (hI : R.admissible (k.val+1) I) (hJ : R.admissible k.val J)
      (z : Fin (R.p k.val) → ℝ) (hz : ∀ j ∉ J, z j = 0) :
      energy _ I (M k z) ≤ (A.layerSSNP k)^2 * energy _ Finset.univ (z ∘ a k) +
        energy _ Finset.univ (z ∘ r k) := by
    let e := split (k.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk)
    let IA := pull _ _ I (fun i => e (Sum.inl i))
    let JA := pull _ _ J (a k)
    have hzA : ∀ j ∉ JA, (z ∘ a k) j = 0 := by
      intro j hj
      exact hz (a k j) (fun hm => hj ((mem_pull _ _ _ _ _).mpr hm))
    have hA := branch_energy k IA JA (hidden_adm k hk I hI) (col_adm k J hJ) (z ∘ a k) hzA
    have heA : (fun i => M k z (e (Sum.inl i))) = T k (z ∘ a k) := funext (hT k hk z)
    have heR : (fun j => M k z (e (Sum.inr j))) = z ∘ r k := funext (hM k hk z)
    rw [energy_split _ _ e I (M k z), heA, heR]
    exact add_le_add (hA.trans (mul_le_mul_of_nonneg_left (energy_mono _ _ _) (sq_nonneg _)))
      (energy_mono _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · apply layer_upper _ _ R 0 _ (Real.sqrt_nonneg _)
    intro I J hI hJ z hz
    have hs := hidden_output 0 (by simpa using hH) I J hI hJ z hz
    have hi := input_zero (0 : Fin (H+1)) rfl z
    rw [Real.sq_sqrt (by positivity), full_energy _ J z hz]
    refine hs.trans ?_
    rw [hi.2, add_mul, one_mul]
    simpa only [add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_left hi.1 (sq_nonneg (A.layerSSNP 0))) (energy _ Finset.univ z)
  · intro k hk hkH
    apply layer_upper _ _ R k _ (le_trans zero_le_one (le_max_left _ _))
    intro I J hI hJ z hz
    refine (hidden_output k hkH I J hI hJ z hz).trans ?_
    rw [full_energy _ J z hz, input_hidden k hk z, mul_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _ _)
      exact (sq_le_sq₀ (layer_nonneg k) (le_trans zero_le_one (le_max_left _ _))).2 (le_max_right _ _)
    · have hmax : (1 : ℝ) ≤ (max 1 (A.layerSSNP k))^2 := by
        simpa using (sq_le_sq₀ zero_le_one (le_trans zero_le_one (le_max_left (1 : ℝ) (A.layerSSNP k)))).2 (le_max_left _ _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmax (energy_nonneg _ Finset.univ (z ∘ r k))
  · let k := Fin.last H
    let C : ℝ := 1 + (b * A.layerSSNP k)^2
    have hC : 1 ≤ C := by dsimp [C]; linarith [sq_nonneg (b * A.layerSSNP k)]
    apply layer_upper _ _ R k _ (Real.sqrt_nonneg _)
    intro I J hI hJ z hz
    have hI' : I = Finset.univ := by
      simpa [k, VectorReLUNet.admissible] using hI
    subst I
    let q := Fin.last d
    let i₀ := Fin.cast A.outputWidth.symm (0 : Fin 1)
    let u := z ∘ a k
    let t := z ∘ r k
    let v := T k u i₀
    let U := energy _ Finset.univ u
    let σ := A.layerSSNP k
    have hσ : 0 ≤ σ := layer_nonneg k
    have hU : 0 ≤ U := energy_nonneg _ _ _
    let JA := pull _ _ J (a k)
    have hu : ∀ j ∉ JA, u j = 0 := by
      intro j hj
      exact hz (a k j) (fun hm => hj ((mem_pull _ _ _ _ _).mpr hm))
    have hAU : A.admissible (k.val+1) Finset.univ := by
      simp [k, VectorReLUNet.admissible]
    have hv₂ : v^2 ≤ σ^2 * U := calc
      v^2 ≤ energy _ Finset.univ (T k u) :=
        Finset.single_le_sum (f := fun i => (T k u i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      _ ≤ σ^2 * energy _ JA u := branch_energy k _ JA hAU (col_adm k J hJ) u hu
      _ = σ^2 * U := by rw [full_energy _ JA u hu]
    have hv : |v| ≤ σ * Real.sqrt U := by
      apply le_of_sq_le_sq _ (mul_nonneg hσ (Real.sqrt_nonneg _))
      rw [sq_abs, mul_pow, Real.sq_sqrt hU]
      exact hv₂
    have hq : (t q + b*v)^2 ≤ C * ((t q)^2 + U) := by
      have ht : |t q + b*v| ≤ |t q| + (b*σ) * Real.sqrt U := calc
        _ ≤ |t q| + |b*v| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hb, mul_assoc]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hv hb) _
      have ht' := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hb hσ) (Real.sqrt_nonneg _)))).2 ht
      rw [sq_abs] at ht'
      refine ht'.trans ?_
      calc
        _ ≤ (1+(b*σ)^2) * (|t q|^2 + (Real.sqrt U)^2) := by
          nlinarith only [sq_nonneg ((b*σ) * |t q| - Real.sqrt U)]
        _ = C * ((t q)^2 + U) := by rw [sq_abs, Real.sq_sqrt hU]
    let y : Fin (d+1) → ℝ := fun j => t j + b*v*(if j = q then 1 else 0)
    have hR : energy _ Finset.univ (M k z) = ∑ j, (y j)^2 := by
      let e := finCongr R.outputWidth.symm
      change (∑ i, (M k z i)^2) = ∑ j, (y j)^2
      calc
        (∑ i, (M k z i)^2) = ∑ j, (M k z (e j))^2 :=
          (e.sum_comp (fun i => (M k z i)^2)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          have he : M k z (e j) = y j := hlast z j
          rw [he]
    have hy : (∑ j, (y j)^2) ≤ C * (U + energy _ Finset.univ t) := by
      let S := (Finset.univ : Finset (Fin (d+1))).erase q
      have hyq : y q = t q + b*v := by simp [y]
      have hye : (∑ j ∈ S, (y j)^2) = ∑ j ∈ S, (t j)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≠ q := (Finset.mem_erase.mp hj).1
        simp [y, hj']
      have hys := Finset.sum_erase_add Finset.univ (fun j => (y j)^2) (Finset.mem_univ q)
      have hts := Finset.sum_erase_add Finset.univ (fun j => (t j)^2) (Finset.mem_univ q)
      change (∑ j ∈ S, (y j)^2) + (y q)^2 = _ at hys
      change (∑ j ∈ S, (t j)^2) + (t q)^2 = _ at hts
      change (∑ j, (y j)^2) ≤ C * (U + ∑ j, (t j)^2)
      rw [← hys, hye, hyq, ← hts]
      have hS : (∑ j ∈ S, (t j)^2) ≤ C * (∑ j ∈ S, (t j)^2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (energy_nonneg _ S t)
      calc
        _ ≤ C * (∑ j ∈ S, (t j)^2) + C * ((t q)^2 + U) := add_le_add hS hq
        _ = _ := by ring
    have hi := input_hidden k (by simpa [k] using hH) z
    change energy _ Finset.univ (M k z) ≤ (Real.sqrt C)^2 * energy _ J z
    rw [Real.sq_sqrt (zero_le_one.trans hC), full_energy _ J z hz, hi, hR]
    exact hy
  /- @proof-region region.target-node.session.f27baf4c0d46897f end -/

end

end Statlib.Imported
