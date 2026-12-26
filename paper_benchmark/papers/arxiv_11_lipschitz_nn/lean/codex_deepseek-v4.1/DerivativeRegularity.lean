import Restriction

set_option maxHeartbeats 4000000
open Set BigOperators
open scoped ContDiff

namespace LipschitzNN

lemma contDiffOn_partialDerivWithin_remaining {d : ℕ} {u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) :
    ∀ {m n : ℕ}, m + n ≤ u → ∀ (w : Fin m → Fin d),
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => partialDerivWithin w f y) (cube d) := by
  intro m n
  induction n generalizing m with
  | zero =>
      intro hm w
      have hm0 : m ≤ u := by omega
      have hcont : ContinuousOn (iteratedFDerivWithin ℝ m f (cube d)) (cube d) :=
        hf.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast hm0)
          (cube_uniqueDiffOn d)
      let cw : Fin m → E d := fun j => coord d (w j)
      let A : (E d [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E d) ℝ cw
      have hcomp : ContinuousOn (fun y => A (iteratedFDerivWithin ℝ m f (cube d) y)) (cube d) :=
        A.continuous.comp_continuousOn hcont
      simpa [A, cw, ContinuousOn, partialDerivWithin] using hcomp
  | succ n ih =>
      intro hm w
      have hm' : m < u := by omega
      have hdiff : DifferentiableOn ℝ (fun y => partialDerivWithin w f y) (cube d) := by
        intro x hx
        exact (partialDerivWithin_hasFDerivWithinAt hf hm' w hx).differentiableWithinAt
      refine contDiffOn_succ_of_fderiv_apply (n := (n : WithTop ℕ∞)) hdiff ?_ ?_
      · intro hnomega
        simp at hnomega
      · intro y
        have hsum : ContDiffOn ℝ (n : WithTop ℕ∞)
            (fun x => ∑ l : Fin d, y.ofLp l •
              partialDerivWithin (Fin.cons l w) f x) (cube d) := by
          apply ContDiffOn.sum
          intro l _
          apply ContDiffOn.const_smul
          exact ih (by omega) (Fin.cons l w)
        apply hsum.congr
        intro x hx
        have hlin : y = ∑ l : Fin d, y.ofLp l • coord d l := by
          ext j
          simp [coord_apply, Finset.sum_ite_eq]
        conv_lhs => rw [hlin]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [map_smul]
        rw [partialDerivWithin_fderivWithin_apply hf hm' w hx l]

lemma contDiffOn_partialDerivWithin_nat {d : ℕ} {u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m ≤ u)
    (w : Fin m → Fin d) :
    ContDiffOn ℝ ((u - m : ℕ) : WithTop ℕ∞)
      (fun y => partialDerivWithin w f y) (cube d) := by
  have h := contDiffOn_partialDerivWithin_remaining (f := f) hf (m := m) (n := u - m)
    (by omega) w
  simpa using h

/-- The derivative directions accumulated by differentiating `partialDerivWithin w f`
in the directions `v`, in the order in which iterated derivatives apply them. -/
noncomputable def prefixWord {d m : ℕ} (w : Fin m → Fin d) :
    (k : ℕ) → (Fin k → Fin d) → Fin (m + k) → Fin d
  | 0, _ => w
  | k + 1, v => Fin.cons (v 0) (prefixWord w k (Fin.tail v))

lemma iteratedFDerivWithin_partialDerivWithin_apply {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m k : ℕ} (hmk : m + k ≤ u)
    (w : Fin m → Fin d) (v : Fin k → Fin d) {x : E d} (hx : x ∈ cube d) :
    iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d) x
        (fun j => coord d (v j)) =
      partialDerivWithin (prefixWord w k v) f x := by
  induction k generalizing x with
  | zero =>
      simp [prefixWord, partialDerivWithin]
  | succ k ih =>
      let l : Fin d := v 0
      let vt : Fin k → Fin d := Fin.tail v
      have hmlt : m + k < u := by omega
      have hklt : k < u - m := by omega
      have hgk : ContDiffOn ℝ ((u - m : ℕ) : WithTop ℕ∞)
          (fun y => partialDerivWithin w f y) (cube d) :=
        contDiffOn_partialDerivWithin_nat hf (by omega) w
      have hdiff : DifferentiableWithinAt ℝ
          (iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d))
          (cube d) x := by
        have hderOn : DifferentiableOn ℝ
            (iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d))
            (cube d) :=
          hgk.differentiableOn_iteratedFDerivWithin (m := k) (by exact_mod_cast hklt)
            (cube_uniqueDiffOn d)
        exact hderOn x hx
      have hleft := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (E := E d) (F := ℝ)
        (s := cube d) (f := fun y => partialDerivWithin w f y) (x := x) (n := k)
        (fun j => coord d (v j))
      change (fderivWithin ℝ
        (iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d))
        (cube d) x (coord d l)) (fun j => coord d (vt j)) = _
      let uvec : Fin k → E d := fun j => coord d (vt j)
      have happly := fderivWithin_continuousMultilinear_apply_const_apply
        (𝕜 := ℝ) (s := cube d) (x := x) (hxs := (cube_uniqueDiffOn d) x hx)
        (c := iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d))
        (u := uvec) (m := coord d l) hdiff
      have hcongrOn : EqOn (fun y => iteratedFDerivWithin ℝ k
          (fun z => partialDerivWithin w f z) (cube d) y uvec)
          (fun y => partialDerivWithin (prefixWord w k vt) f y) (cube d) := by
        intro y hy
        exact ih (by omega) vt hy
      rw [← happly]
      rw [fderivWithin_congr hcongrOn (hcongrOn hx)]
      rw [partialDerivWithin_fderivWithin_apply hf hmlt (prefixWord w k vt) hx l]
      rfl

lemma holderOrder_sub_natCast {s : ℝ} (r : ℕ) :
    holderOrder (s - (r : ℝ)) = holderOrder s - r := by
  unfold holderOrder
  rw [Nat.ceil_sub_natCast]
  omega

lemma holderExp_sub_natCast {s : ℝ} {r : ℕ} (hr : r ≤ holderOrder s) :
    holderExp (s - (r : ℝ)) = holderExp s := by
  unfold holderExp
  rw [holderOrder_sub_natCast r]
  have hle : (holderOrder s - r : ℕ) ≤ holderOrder s := Nat.sub_le _ _
  have hcast : ((holderOrder s - r : ℕ) : ℝ) =
      (holderOrder s : ℝ) - (r : ℝ) := by
    exact Nat.cast_sub (R := ℝ) hr
  rw [hcast]
  ring

noncomputable def castWord {d m n : ℕ} (h : m = n) (w : Fin m → Fin d) :
    Fin n → Fin d :=
  fun i => w (Fin.cast h.symm i)

lemma partialDerivWithin_castWord {d m n : ℕ} {f : E d → ℝ}
    (h : m = n) (w : Fin m → Fin d) (x : E d) :
    partialDerivWithin (castWord h w) f x = partialDerivWithin w f x := by
  subst h
  rfl

lemma partialDerivWithin_inHolder {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) {r : ℕ} (hr : r ≤ holderOrder s)
    (w : Fin r → Fin d) :
    InHolder d (s - (r : ℝ)) B (fun y => partialDerivWithin w f y) := by
  classical
  refine ⟨hf.1, ?_, ?_, ?_⟩
  · have hord : holderOrder (s - (r : ℝ)) = holderOrder s - r :=
      holderOrder_sub_natCast r
    have hci : ContDiffOn ℝ (holderOrder (s - (r : ℝ)))
        (fun y => partialDerivWithin w f y) (cube d) := by
      have h := contDiffOn_partialDerivWithin_nat hf.2.1 (m := r) (by omega) w
      simpa [hord] using h
    simpa using hci
  · intro k hk v x hx
    have hordk : holderOrder (s - (r : ℝ)) = holderOrder s - r :=
      holderOrder_sub_natCast r
    have hk' : k ≤ holderOrder s - r := by simpa [hordk] using hk
    have hsum : r + k ≤ holderOrder s := by omega
    have heq := iteratedFDerivWithin_partialDerivWithin_apply hf.2.1 (m := r) (k := k)
      (by simpa using hsum) w v hx
    change |(iteratedFDerivWithin ℝ k (fun y => partialDerivWithin w f y) (cube d) x)
      (fun j => coord d (v j))| ≤ B
    rw [heq]
    exact hf.2.2.1 (r + k) hsum (prefixWord w k v) x hx
  · intro v x hx y hy hxy
    have hordk : holderOrder (s - (r : ℝ)) = holderOrder s - r :=
      holderOrder_sub_natCast r
    have hsumEq : r + holderOrder (s - (r : ℝ)) = holderOrder s := by omega
    have hsum : r + holderOrder (s - (r : ℝ)) ≤ holderOrder s := le_of_eq hsumEq
    have hxeq := iteratedFDerivWithin_partialDerivWithin_apply hf.2.1 (m := r)
      (k := holderOrder (s - (r : ℝ))) (by simpa using hsum) w v hx
    have hyeq := iteratedFDerivWithin_partialDerivWithin_apply hf.2.1 (m := r)
      (k := holderOrder (s - (r : ℝ))) (by simpa using hsum) w v hy
    have hbound := hf.2.2.2 (castWord hsumEq (prefixWord w (holderOrder (s - (r : ℝ))) v))
      x hx y hy hxy
    have hexp : holderExp (s - (r : ℝ)) = holderExp s := holderExp_sub_natCast hr
    change |(iteratedFDerivWithin ℝ (holderOrder (s - (r : ℝ)))
        (fun z => partialDerivWithin w f z) (cube d) x) (fun j => coord d (v j)) -
      (iteratedFDerivWithin ℝ (holderOrder (s - (r : ℝ)))
        (fun z => partialDerivWithin w f z) (cube d) y) (fun j => coord d (v j))| ≤
      B * ‖x - y‖ ^ holderExp (s - (r : ℝ))
    rw [hxeq, hyeq, hexp]
    have hxcast : partialDerivWithin
        (castWord hsumEq (prefixWord w (holderOrder (s - (r : ℝ))) v)) f x =
        partialDerivWithin (prefixWord w (holderOrder (s - (r : ℝ))) v) f x :=
      partialDerivWithin_castWord hsumEq _ x
    have hycast : partialDerivWithin
        (castWord hsumEq (prefixWord w (holderOrder (s - (r : ℝ))) v)) f y =
        partialDerivWithin (prefixWord w (holderOrder (s - (r : ℝ))) v) f y :=
      partialDerivWithin_castWord hsumEq _ y
    rw [hxcast, hycast] at hbound
    exact hbound

end LipschitzNN
