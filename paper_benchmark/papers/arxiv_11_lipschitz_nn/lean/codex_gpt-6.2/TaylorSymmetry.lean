import TaylorGrid

open Set

namespace LipschitzApproximation

private theorem invariant_of_adjacent {n : ℕ} {X Y : Type*} {F : (Fin (n + 1) → X) → Y}
    (h : ∀ i : Fin n, ∀ v, F (v ∘ Equiv.swap i.castSucc i.succ) = F v)
    (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → X) :
    F (v ∘ σ) = F v := by
  let S : Submonoid (Equiv.Perm (Fin (n + 1))) := {
    carrier := {p | ∀ w, F (w ∘ p) = F w}
    one_mem' := fun w => by simp
    mul_mem' := by
      intro a b ha hb w
      exact (hb (w ∘ a)).trans (ha w)
  }
  have hS : S = ⊤ := by
    apply top_unique
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hσ : σ ∈ S := by rw [hS]; trivial
  exact hσ v

private theorem castSucc_swap {n : ℕ} (a b j : Fin n) :
    Equiv.swap a.castSucc b.castSucc j.castSucc = (Equiv.swap a b j).castSucc := by
  simp only [Equiv.swap_apply_def, Fin.castSucc_inj]
  split_ifs <;> rfl

private theorem succ_swap {n : ℕ} (a b j : Fin n) :
    Equiv.swap a.succ b.succ j.succ = (Equiv.swap a b j).succ := by
  simp only [Equiv.swap_apply_def, Fin.succ_inj]
  split_ifs <;> rfl

theorem iteratedFDerivWithin_cube_permute {d : ℕ} (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point d → F},
      ContDiffOn ℝ (n : ℕ) f (cube d) → ∀ x ∈ cube d, ∀
        (σ : Equiv.Perm (Fin n)) (v : Fin n → Point d),
        iteratedFDerivWithin ℝ n f (cube d) x (v ∘ σ) =
          iteratedFDerivWithin ℝ n f (cube d) x v := by
  induction n with
  | zero =>
    intros
    simp only [iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    intro F _ _ f hf x hx σ v
    apply invariant_of_adjacent _ σ v
    intro i w
    let hs := uniqueDiffOn_cube d
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      cases i using Fin.cases with
      | zero =>
        cases m with
        | zero =>
          have hi : (interior (cube d)).Nonempty := by
            let c : Point d := WithLp.toLp 2 (fun _ => (1 : ℝ) / 2)
            refine ⟨c, mem_interior_iff_mem_nhds.mpr
              (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)⟩
            intro y hy j
            have hn : ‖y - c‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have hj : |y j - 1 / 2| < 1 / 2 := (coord_abs_le_norm (y - c) j).trans_lt hn
            rw [abs_lt] at hj
            exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
          have hc : x ∈ closure (interior (cube d)) := by
            rw [(convex_cube d).closure_interior_eq_closure_of_nonempty_interior hi]
            exact subset_closure hx
          have hsym := (hf x hx).isSymmSndFDerivWithinAt
            (by norm_num [minSmoothness]) hs hc hx
          have he := hsym.iteratedFDerivWithin_cons (v := w 1) (w := w 0) hs hx
          convert he using 2 <;> ext j <;> fin_cases j <;> simp
        | succ m =>
          let a : Fin (m + 2) := 0
          let b : Fin (m + 2) := 1
          have hlast : (w ∘ Equiv.swap a.castSucc b.castSucc) (Fin.last (m + 2)) =
              w (Fin.last (m + 2)) := by
            change w (Equiv.swap a.castSucc b.castSucc (Fin.last (m + 2))) = _
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
              (Fin.castSucc_ne_last b).symm]
          have hinit : Fin.init (w ∘ Equiv.swap a.castSucc b.castSucc) =
              Fin.init w ∘ Equiv.swap a b := by
            funext j
            exact congrArg w (castSucc_swap a b j)
          change iteratedFDerivWithin ℝ (m + 3) f (cube d) x
              (w ∘ Equiv.swap a.castSucc b.castSucc) = _
          rw [iteratedFDerivWithin_succ_apply_right hs hx
            (w ∘ Equiv.swap a.castSucc b.castSucc),
            iteratedFDerivWithin_succ_apply_right hs hx w, hlast, hinit]
          have hg : ContDiffOn ℝ (m + 2 : ℕ) (fderivWithin ℝ f (cube d)) (cube d) :=
            hf.fderivWithin hs (by norm_cast)
          exact congrArg (fun L : Point d →L[ℝ] F => L (w (Fin.last _)))
            (ih hg x hx (Equiv.swap a b) (Fin.init w))
      | succ i =>
        let a := i.castSucc
        let b := i.succ
        let e := Equiv.swap a b
        have htail : Fin.tail (w ∘ Equiv.swap a.succ b.succ) = Fin.tail w ∘ e := by
          funext j
          exact congrArg w (succ_swap a b j)
        have head : (w ∘ Equiv.swap a.succ b.succ) 0 = w 0 := by
          change w (Equiv.swap a.succ b.succ 0) = _
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
        change iteratedFDerivWithin ℝ (m + 2) f (cube d) x
            (w ∘ Equiv.swap a.succ b.succ) = _
        rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_apply_left, head, htail]
        let g := iteratedFDerivWithin ℝ (m + 1) f (cube d)
        let E := (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point d) F e).toContinuousLinearEquiv
        have hg : EqOn (E ∘ g) g (cube d) := by
          intro y hy
          ext p
          exact ih (hf.of_le (by norm_cast; omega)) y hy e p
        have hderiv := fderivWithin_congr' (𝕜 := ℝ) hg hx
        rw [E.comp_fderivWithin (hs x hx)] at hderiv
        exact congrArg (fun L : Point d →L[ℝ] Point d [×(m + 1)]→L[ℝ] F =>
          L (w 0) (Fin.tail w)) hderiv

end LipschitzApproximation
