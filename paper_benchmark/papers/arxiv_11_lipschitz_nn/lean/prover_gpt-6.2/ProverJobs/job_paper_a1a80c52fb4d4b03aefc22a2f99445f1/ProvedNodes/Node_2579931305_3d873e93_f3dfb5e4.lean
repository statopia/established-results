import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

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
theorem carrier_selected_operator_bounds_3d873e93 : (∀ (R C S U T : Type*) [Fintype R] [Fintype C] [Fintype S] [Fintype U]
        [Fintype T] [DecidableEq R] [DecidableEq C] [DecidableEq S]
        [DecidableEq U] [DecidableEq T]
        (eR : R ≃ S ⊕ U) (eC : C ≃ S) (g : T ↪ S)
        (M : Matrix R C ℝ) (A : Matrix U T ℝ) (I : Finset R) (b : ℝ),
      (∀ s c : S, M (eR.symm (Sum.inl s)) (eC.symm c) = (if s = c then 1 else 0)) →
      (∀ (i : U) (c : S), M (eR.symm (Sum.inr i)) (eC.symm c) =
        ∑ t ∈ Finset.univ.filter (fun t : T => g t = c), A i t) →
      0 ≤ b →
      let E : Finset U := Finset.univ.filter (fun i : U => eR.symm (Sum.inr i) ∈ I)
      let fullT : Finset T := Finset.univ
      let fullC : Finset C := Finset.univ
      (if E = ∅ ∨ fullT = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (A.submatrix (fun i : {i : U // i ∈ E} => i.val)
            (fun t : {t : T // t ∈ fullT} => t.val)))‖) ≤ b →
      (if I = ∅ ∨ fullC = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (M.submatrix (fun r : {r : R // r ∈ I} => r.val)
            (fun c : {c : C // c ∈ fullC} => c.val)))‖) ≤ Real.sqrt (1 + b ^ (2 : ℕ))) ∧
    (∀ (R C S U V : Type*) [Fintype R] [Fintype C] [Fintype S] [Fintype U]
        [Fintype V] [DecidableEq R] [DecidableEq C] [DecidableEq S]
        [DecidableEq U] [DecidableEq V]
        (eR : R ≃ S ⊕ U) (eC : C ≃ S ⊕ V)
        (M : Matrix R C ℝ) (A : Matrix U V ℝ) (I : Finset R) (J : Finset C),
      (∀ s t : S, M (eR.symm (Sum.inl s)) (eC.symm (Sum.inl t)) =
        (if s = t then 1 else 0)) →
      (∀ (s : S) (j : V), M (eR.symm (Sum.inl s)) (eC.symm (Sum.inr j)) = 0) →
      (∀ (i : U) (t : S), M (eR.symm (Sum.inr i)) (eC.symm (Sum.inl t)) = 0) →
      (∀ (i : U) (j : V), M (eR.symm (Sum.inr i)) (eC.symm (Sum.inr j)) = A i j) →
      let E : Finset U := Finset.univ.filter (fun i : U => eR.symm (Sum.inr i) ∈ I)
      let F : Finset V := Finset.univ.filter (fun j : V => eC.symm (Sum.inr j) ∈ J)
      (if E = ∅ ∨ F = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (A.submatrix (fun i : {i : U // i ∈ E} => i.val)
            (fun j : {j : V // j ∈ F} => j.val)))‖) ≤ 1 →
      (if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (M.submatrix (fun r : {r : R // r ∈ I} => r.val)
            (fun c : {c : C // c ∈ J} => c.val)))‖) ≤ 1) ∧
    (∀ (R C S V : Type*) [Fintype R] [Fintype C] [Fintype S] [Fintype V]
        [DecidableEq R] [DecidableEq C] [DecidableEq S] [DecidableEq V]
        (eR : R ≃ S) (eC : C ≃ S ⊕ V) (s0 : S)
        (M : Matrix R C ℝ) (A : Matrix (Fin 1) V ℝ) (J : Finset C) (b : ℝ),
      (∀ s t : S, M (eR.symm s) (eC.symm (Sum.inl t)) = (if s = t then 1 else 0)) →
      (∀ (s : S) (j : V), M (eR.symm s) (eC.symm (Sum.inr j)) =
        (if s = s0 then A (0 : Fin 1) j else 0)) →
      0 ≤ b →
      let F : Finset V := Finset.univ.filter (fun j : V => eC.symm (Sum.inr j) ∈ J)
      let fullOne : Finset (Fin 1) := Finset.univ
      let fullR : Finset R := Finset.univ
      (if fullOne = ∅ ∨ F = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (A.submatrix (fun i : {i : Fin 1 // i ∈ fullOne} => i.val)
            (fun j : {j : V // j ∈ F} => j.val)))‖) ≤ b →
      (if fullR = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (M.submatrix (fun r : {r : R // r ∈ fullR} => r.val)
            (fun c : {c : C // c ∈ J} => c.val)))‖) ≤ Real.sqrt (1 + b ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.1df28b5c357d285c begin -/
  classical
  refine ⟨?entrance, ?interior, ?exit⟩
  case' entrance =>
    intro R C S U T _ _ _ _ _ _ _ _ _ _ eR eC g M A I b hId hA hb E F J h
    let k := Real.sqrt (1 + b ^ 2)
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  case' interior =>
    intro R C S U V _ _ _ _ _ _ _ _ _ _ eR eC M A I J hId hZero₁ hZero₂ hA E F h
    let b : ℝ := 1
    let k : ℝ := 1
    have hb : 0 ≤ b := by norm_num [b]
    have hk : 0 ≤ k := by norm_num [k]
  case' exit =>
    intro R C S V _ _ _ _ _ _ _ _ eR eC s0 M A J b hId hA hb F E I h
    let k := Real.sqrt (1 + b ^ 2)
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hk2 : k ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  all_goals
    let AA := A.submatrix (fun i : {i // i ∈ E} => i.val) (fun j : {j // j ∈ F} => j.val)
    let MM := M.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
    let LA := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin AA)
    let LM := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin MM)
    change (if E = ∅ ∨ F = ∅ then 0 else ‖LA‖) ≤ b at h
    change (if I = ∅ ∨ J = ∅ then 0 else ‖LM‖) ≤ k
    have hpow : ∀ z : {j // j ∈ F} → ℝ,
        (∑ i : {i // i ∈ E}, (∑ j : {j // j ∈ F}, AA i j * z j) ^ 2) ≤
          b ^ 2 * ∑ j : {j // j ∈ F}, z j ^ 2 := by
      intro z
      by_cases hE : E = ∅
      · have he : IsEmpty {i // i ∈ E} := ⟨fun i => by simpa [hE] using i.property⟩
        simp
        positivity
      by_cases hF : F = ∅
      · have hf : IsEmpty {j // j ∈ F} := ⟨fun j => by simpa [hF] using j.property⟩
        simp
      have hLA : ‖LA‖ ≤ b := by simpa [hE, hF] using h
      let zz : EuclideanSpace ℝ {j // j ∈ F} := WithLp.toLp 2 z
      have hzz : ‖LA zz‖ ≤ b * ‖zz‖ :=
        (LA.le_opNorm zz).trans (mul_le_mul_of_nonneg_right hLA (norm_nonneg zz))
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg zz))).mpr hzz
      have happ : (LA zz).ofLp = AA.mulVec z := Matrix.ofLp_toEuclideanLin_apply AA zz
      simpa [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, happ, Matrix.mulVec, zz] using hs
    by_cases hempty : I = ∅ ∨ J = ∅
    · simpa [hempty] using hk
    rw [if_neg hempty]
    apply ContinuousLinearMap.opNorm_le_bound _ hk
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg x))).mp
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have happ : (LM x).ofLp = MM.mulVec x.ofLp := Matrix.ofLp_toEuclideanLin_apply MM x
    simp only [happ, Matrix.mulVec, Real.norm_eq_abs, sq_abs]
    let X (c : C) : ℝ := if hc : c ∈ J then x.ofLp ⟨c, hc⟩ else 0
    have extend_sum (f : C → ℝ → ℝ) (hf : ∀ c, f c 0 = 0) :
        (∑ c, f c (X c)) = ∑ j : {j // j ∈ J}, f j (x.ofLp j) := by
      calc
        (∑ c, f c (X c)) = ∑ c ∈ J, f c (X c) := by
          have hJ : Finset.univ.filter (fun c => c ∈ J) = J := by ext c; simp
          rw [← hJ, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c ∈ J <;> simp [X, hc, hf]
        _ = ∑ j : {j // j ∈ J}, f j (X j) :=
          Finset.sum_subtype J (fun _ => Iff.rfl) _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp [X, j.property]
    let Y (r : R) : ℝ := ∑ c : C, M r c * X c
    have hy (i : {i // i ∈ I}) : Y i = ∑ j : {j // j ∈ J}, MM i j * x.ofLp j :=
      extend_sum (fun c v => M i c * v) (fun _ => mul_zero _)
    have hx : (∑ c : C, X c ^ 2) = ∑ j : {j // j ∈ J}, x.ofLp j ^ 2 :=
      extend_sum (fun _ v => v ^ 2) (by simp)
    have hOut : (∑ i : {i // i ∈ I}, (∑ j : {j // j ∈ J}, MM i j * x.ofLp j) ^ 2) =
        ∑ r : R, if r ∈ I then Y r ^ 2 else 0 := by
      simp only [← hy]
      calc
        (∑ i : {i // i ∈ I}, Y i ^ 2) = ∑ r ∈ I, Y r ^ 2 :=
          (Finset.sum_subtype I (fun _ => Iff.rfl) (fun r => Y r ^ 2)).symm
        _ = _ := by
          have hI : Finset.univ.filter (fun r => r ∈ I) = I := by ext r; simp
          rw [← hI, Finset.sum_filter]
          simp
    change (∑ i : {i // i ∈ I}, (∑ j : {j // j ∈ J}, MM i j * x.ofLp j) ^ 2) ≤ _
    rw [hOut, ← hx]
  rotate_left 2
  next =>
    let Z (t : {j // j ∈ F}) := X (eC.symm (g t.val))
    have hZ : (∑ t : {j // j ∈ F}, Z t ^ 2) ≤ ∑ c : C, X c ^ 2 := by
      let p (t : T) := eC.symm (g t)
      have hp : Function.Injective p := eC.symm.injective.comp g.injective
      calc
        (∑ t : {j // j ∈ F}, Z t ^ 2) = ∑ t ∈ F, X (p t) ^ 2 :=
          (Finset.sum_subtype F (fun _ => Iff.rfl) (fun t => X (p t) ^ 2)).symm
        _ = ∑ c ∈ F.image p, X c ^ 2 :=
          (Finset.sum_image (s := F) (f := fun c => X c ^ 2) (fun _ _ _ _ h => hp h)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun c _ _ => sq_nonneg (X c))
    have hY (r : R) : Y r = ∑ c : S, M r (eC.symm c) * X (eC.symm c) :=
      (Fintype.sum_equiv eC.symm _ _ (fun _ => rfl)).symm
    have hYL (s : S) : Y (eR.symm (Sum.inl s)) = X (eC.symm s) := by
      rw [hY]
      simp [hId]
    have hYR (i : {i // i ∈ E}) :
        Y (eR.symm (Sum.inr i.val)) = ∑ t : {j // j ∈ F}, AA i t * Z t := by
      rw [hY]
      simp only [hA]
      calc
        (∑ c : S, (∑ t with g t = c, A i.val t) * X (eC.symm c)) =
            ∑ c : S, ∑ t : T, if g t = c then A i.val t * X (eC.symm c) else 0 := by
          simp only [Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro t _
          by_cases htc : g t = c <;> simp [htc]
        _ = ∑ t : T, A i.val t * X (eC.symm (g t)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          simp [eq_comm]
        _ = _ := by
          exact
            (Finset.sum_subtype (Finset.univ : Finset T) (fun _ => Iff.rfl)
              (fun t => A i.val t * X (eC.symm (g t))))
    let q (r : R) := if r ∈ I then Y r ^ 2 else 0
    change (∑ r, q r) ≤ _
    rw [← Fintype.sum_equiv eR.symm (fun r => q (eR.symm r)) q (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : (∑ s : S, q (eR.symm (Sum.inl s))) ≤ ∑ c : C, X c ^ 2 := by
      rw [← Fintype.sum_equiv eC.symm (fun s => X (eC.symm s) ^ 2) (fun c => X c ^ 2) (fun _ => rfl)]
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : eR.symm (Sum.inl s) ∈ I <;> simp [q, hs, hYL, sq_nonneg]
    have hR : (∑ i : U, q (eR.symm (Sum.inr i))) =
        ∑ i : {i // i ∈ E}, (∑ t : {j // j ∈ F}, AA i t * Z t) ^ 2 := by
      calc
        (∑ i : U, q (eR.symm (Sum.inr i))) = ∑ i ∈ E, Y (eR.symm (Sum.inr i)) ^ 2 := by
          simp [E, q, Finset.sum_filter]
        _ = ∑ i : {i // i ∈ E}, Y (eR.symm (Sum.inr i.val)) ^ 2 :=
          Finset.sum_subtype E (fun _ => Iff.rfl) _
        _ = _ := by simp only [hYR]
    rw [hR, hk2, add_mul, one_mul]
    exact add_le_add hL ((hpow Z).trans (mul_le_mul_of_nonneg_left hZ (sq_nonneg b)))
  all_goals
    let P (s : S) := X (eC.symm (Sum.inl s))
    let Q (j : V) := X (eC.symm (Sum.inr j))
    let Z (j : {j // j ∈ F}) := Q j
    have splitC (f : C → ℝ) : (∑ c, f c) =
        (∑ s : S, f (eC.symm (Sum.inl s))) + ∑ j : V, f (eC.symm (Sum.inr j)) := by
      rw [← Fintype.sum_equiv eC.symm (fun t => f (eC.symm t)) f (fun _ => rfl),
        Fintype.sum_sum_type]
    have hQ (f : V → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
        (∑ j : V, f j (Q j)) = ∑ j : {j // j ∈ F}, f j (Z j) := by
      calc
        (∑ j : V, f j (Q j)) = ∑ j ∈ F, f j (Q j) := by
          change _ = ∑ j with eC.symm (Sum.inr j) ∈ J, f j (Q j)
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : eC.symm (Sum.inr j) ∈ J <;> simp [Q, X, hj, hf]
        _ = _ := Finset.sum_subtype F (fun _ => Iff.rfl) _
    have hinput : (∑ c : C, X c ^ 2) = (∑ s : S, P s ^ 2) + ∑ j : {j // j ∈ F}, Z j ^ 2 := by
      rw [splitC (fun c => X c ^ 2)]
      exact congrArg (fun v => (∑ s : S, P s ^ 2) + v) (hQ (fun _ v => v ^ 2) (by simp))
    have hY (r : R) : Y r = (∑ s : S, M r (eC.symm (Sum.inl s)) * P s) +
        ∑ j : {j // j ∈ F}, M r (eC.symm (Sum.inr j.val)) * Z j := by
      unfold Y
      rw [splitC (fun c => M r c * X c)]
      exact congrArg (fun v => (∑ s : S, M r (eC.symm (Sum.inl s)) * P s) + v)
        (hQ (fun j v => M r (eC.symm (Sum.inr j)) * v) (fun _ => mul_zero _))
    rw [hinput]
  next =>
    let i0 : {i // i ∈ E} := ⟨0, Finset.mem_univ _⟩
    let w : ℝ := ∑ j : {j // j ∈ F}, A 0 j.val * Z j
    let d : ℝ := ∑ j : {j // j ∈ F}, Z j ^ 2
    have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => sq_nonneg (Z j))
    have hw : w ^ 2 ≤ b ^ 2 * d := by
      have hsingle : (∑ i : {i // i ∈ E}, (∑ j : {j // j ∈ F}, AA i j * Z j) ^ 2) = w ^ 2 := by
        calc
          _ = (∑ j : {j // j ∈ F}, AA i0 j * Z j) ^ 2 := by
            apply Finset.sum_eq_single i0
            · intro i _ hi
              exact (hi (Subsingleton.elim i i0)).elim
            · simp
          _ = _ := rfl
      simpa only [hsingle] using hpow Z
    have hYL (s : S) : Y (eR.symm s) = P s + if s = s0 then w else 0 := by
      by_cases hs : s = s0 <;> simp [hY, hId, hA, hs, w]
    have hscalar : (P s0 + w) ^ 2 ≤ (1 + b ^ 2) * (P s0 ^ 2 + d) := by
      by_cases h0 : b = 0
      · have hw0 : w = 0 := by rw [h0] at hw; nlinarith
        simp [h0, hw0, hd]
      have hb2 : 0 < b ^ 2 := by positivity
      have hprod : 0 ≤ b ^ 2 * ((1 + b ^ 2) * (P s0 ^ 2 + d) - (P s0 + w) ^ 2) := by
        calc
          _ = (b ^ 2 * P s0 - w) ^ 2 + (1 + b ^ 2) * (b ^ 2 * d - w ^ 2) := by ring
          _ ≥ 0 := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hw))
      by_contra! hn
      have hh := mul_pos hb2 (sub_pos.mpr hn)
      linarith only [hprod, hh]
    simp only [I, Finset.mem_univ, if_true]
    rw [← Fintype.sum_equiv eR.symm (fun s => Y (eR.symm s) ^ 2) (fun r => Y r ^ 2) (fun _ => rfl), hk2]
    change (∑ s : S, Y (eR.symm s) ^ 2) ≤ (1 + b ^ 2) * ((∑ s : S, P s ^ 2) + d)
    calc
      _ ≤ ∑ s : S, ((1 + b ^ 2) * P s ^ 2 + if s = s0 then (1 + b ^ 2) * d else 0) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : s = s0
        · subst s
          simpa [hYL, mul_add] using hscalar
        · simp [hYL, hs]
          nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (P s))]
      _ = _ := by rw [Finset.sum_add_distrib, mul_add]; simp [Finset.mul_sum]
  next =>
    have hYL (s : S) : Y (eR.symm (Sum.inl s)) = P s := by
      simp [hY, hId, hZero₁]
    have hYR (i : {i // i ∈ E}) : Y (eR.symm (Sum.inr i.val)) =
        ∑ j : {j // j ∈ F}, AA i j * Z j := by
      simp [hY, hZero₂, hA, AA, Matrix.submatrix_apply]
    let q (r : R) := if r ∈ I then Y r ^ 2 else 0
    change (∑ r, q r) ≤ _
    rw [← Fintype.sum_equiv eR.symm (fun r => q (eR.symm r)) q (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : (∑ s : S, q (eR.symm (Sum.inl s))) ≤ ∑ s : S, P s ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : eR.symm (Sum.inl s) ∈ I <;> simp [q, hs, hYL, sq_nonneg]
    have hR : (∑ i : U, q (eR.symm (Sum.inr i))) =
        ∑ i : {i // i ∈ E}, (∑ j : {j // j ∈ F}, AA i j * Z j) ^ 2 := by
      calc
        (∑ i : U, q (eR.symm (Sum.inr i))) = ∑ i ∈ E, Y (eR.symm (Sum.inr i)) ^ 2 := by
          simp [E, q, Finset.sum_filter]
        _ = ∑ i : {i // i ∈ E}, Y (eR.symm (Sum.inr i.val)) ^ 2 :=
          Finset.sum_subtype E (fun _ => Iff.rfl) _
        _ = _ := by simp only [hYR]
    rw [hR]
    simpa [k, b] using add_le_add hL (hpow Z)
  /- @proof-region region.target-node.session.1df28b5c357d285c end -/

end

end Statlib.Imported
