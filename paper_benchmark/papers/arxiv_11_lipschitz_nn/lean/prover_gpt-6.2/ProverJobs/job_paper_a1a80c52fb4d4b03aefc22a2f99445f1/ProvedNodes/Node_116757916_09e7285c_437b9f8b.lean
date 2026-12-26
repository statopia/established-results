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
theorem holder_interval_midpoint_defect_09e7285c : ∀ (s : ℝ) (hs : (3 : ℝ) / 2 < s)
    (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1)
    (a m z : Set.Icc (0 : ℝ) 1)
    (ham : (a : ℝ) ≤ (m : ℝ)) (hmz : (m : ℝ) ≤ (z : ℝ))
    (hmid : 2 * (m : ℝ) = (a : ℝ) + (z : ℝ)),
    let C : Set.Icc (0 : ℝ) 1 → UnitCube 1 := fun t _ => t
    |f (C m) - (f (C a) + f (C z)) / 2| ≤ Real.rpow ((z : ℝ) - (a : ℝ)) (min s 2) := by
  /- @proof-region region.target-node.session.49e02d1dee083ad2 begin -/
  intro s hs f hf a m z ham hmz hmid
  let I := Set.Icc (0 : ℝ) 1
  let C : I → UnitCube 1 := fun t _ => t
  change |f (C m) - (f (C a) + f (C z)) / 2| ≤ Real.rpow ((z : ℝ) - (a : ℝ)) (min s 2)
  let E (F : UnitCube 1 → ℝ) (t : ℝ) : ℝ := if ht : t ∈ I then F (C ⟨t, ht⟩) else 0
  have hE (F : UnitCube 1 → ℝ) (t : I) : E F t = F (C t) := by
    simp [E, t.property]
  have hslice (F : UnitCube 1 → ℝ) (x : UnitCube 1) : coordSlice F 0 x = E F := by
    funext t
    by_cases ht : t ∈ I
    · have hu : Function.update x (0 : Fin 1) ⟨t, ht⟩ = C ⟨t, ht⟩ := by
        funext j
        rw [Fin.eq_zero j]
        simp [C]
      simpa [coordSlice, E, ht, show t ∈ Set.Icc (0 : ℝ) 1 from ht] using congrArg F hu
    · simp [coordSlice, E, ht, show t ∉ Set.Icc (0 : ℝ) 1 from ht]
  let G := E f
  let F₁ := coordPartial 0 f
  let D := E F₁
  have hpartial (F : UnitCube 1 → ℝ) (t : I) :
      coordPartial 0 F (C t) = derivWithin (E F) I t := by
    unfold coordPartial
    rw [hslice]
  have hD (t : I) : D t = derivWithin G I t := (hE F₁ t).trans (hpartial f t)
  have hindices (n : ℕ) : partialIndices (fun _ : Fin 1 => n) = List.replicate n 0 := by
    simp [partialIndices, List.finRange_succ, List.finRange_zero]
  have hsum (n : ℕ) : (∑ _j : Fin 1, n) = n := Fin.sum_univ_one _
  unfold HolderClass at hf
  obtain ⟨hb, hh⟩ := hf
  have hc : 1 < Nat.ceil s := (Nat.lt_ceil (n := 1)).2 (by norm_num; linarith)
  have hG : DifferentiableOn ℝ G I := by
    have he := (hb (fun _ => 1) (by rw [hsum]; omega)).1
    rw [hindices] at he
    change True ∧ ∀ x : UnitCube 1, DifferentiableWithinAt ℝ (coordSlice f 0 x) I (x 0 : ℝ) at he
    intro t ht
    simpa only [hslice] using he.2 (C ⟨t, ht⟩)
  have hmvt (K : ℝ → ℝ) (hK : DifferentiableOn ℝ K I) {x y : ℝ}
      (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
      ∃ v ∈ Set.Ioo x y, derivWithin K I v * (y - x) = K y - K x := by
    have hcK : ContinuousOn K (Set.Icc x y) :=
      hK.continuousOn.mono (Set.Icc_subset_Icc hx hy)
    have hn (v : ℝ) (hv : v ∈ Set.Ioo x y) : I ∈ nhds v :=
      Icc_mem_nhds (hx.trans_lt hv.1) (hv.2.trans_le hy)
    have hdK : DifferentiableOn ℝ K (Set.Ioo x y) := by
      intro v hv
      exact (hK v ⟨hx.trans hv.1.le, hv.2.le.trans hy⟩).differentiableAt (hn v hv) |>.differentiableWithinAt
    obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope K hxy hcK hdK
    exact ⟨v, hv, (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp (by rwa [derivWithin_of_mem_nhds (hn v hv)])⟩
  have hinc (p q : I) (hpq : (p : ℝ) < q) :
      |D p - D q| ≤ Real.rpow ((q : ℝ) - p) (min s 2 - 1) := by
    by_cases hs₂ : s ≤ 2
    · have hceil : Nat.ceil s ≤ 2 := Nat.ceil_le.2 (by exact_mod_cast hs₂)
      have hu : Nat.ceil s - 1 = 1 := by omega
      have hne : C p ≠ C q := by
        intro he
        exact hpq.ne (congrArg (fun x : UnitCube 1 => (x 0 : ℝ)) he)
      have hquot := hh (fun _ => 1) (by rw [hsum, hu]) (C p) (C q) hne
      have hdist : cubeDist (C p) (C q) = (q : ℝ) - p := by
        rw [cubeDist, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
        change |(p : ℝ) - q| = (q : ℝ) - p
        rw [abs_of_neg (sub_neg.mpr hpq)]
        ring
      rw [hdist, hu] at hquot
      simp only [Nat.cast_one, multiPartial, hindices] at hquot
      change |F₁ (C p) - F₁ (C q)| / Real.rpow ((q : ℝ) - p) (s - 1) ≤ 1 at hquot
      change |E F₁ p - E F₁ q| ≤ Real.rpow ((q : ℝ) - p) (min s 2 - 1)
      rw [min_eq_left hs₂, hE F₁ p, hE F₁ q]
      have hr := Real.rpow_pos_of_pos (sub_pos.mpr hpq) (s - 1)
      simpa only [one_mul] using (div_le_iff₀ hr).mp hquot
    · have hceil : 2 < Nat.ceil s := Nat.lt_ceil.2 (by exact_mod_cast (lt_of_not_ge hs₂))
      have hb₂ := hb (fun _ => 2) (by rw [hsum]; omega)
      obtain ⟨he, hb₂⟩ := hb₂
      rw [hindices] at he
      change iteratedPartialExists [0] f ∧
        ∀ x : UnitCube 1, DifferentiableWithinAt ℝ (coordSlice F₁ 0 x) I (x 0 : ℝ) at he
      have hd : DifferentiableOn ℝ D I := by
        intro v hv
        simpa only [hslice] using he.2 (C ⟨v, hv⟩)
      obtain ⟨v, hv, heq⟩ := hmvt D hd p.property.1 q.property.2 hpq
      have hvI : v ∈ I := ⟨p.property.1.trans hv.1.le, hv.2.le.trans q.property.2⟩
      have hvb := hb₂ (C ⟨v, hvI⟩)
      simp only [multiPartial, hindices] at hvb
      change |coordPartial 0 F₁ (C ⟨v, hvI⟩)| ≤ 1 at hvb
      rw [hpartial F₁] at hvb
      rw [min_eq_right (le_of_not_ge hs₂), show (2 : ℝ) - 1 = 1 by norm_num,
        show Real.rpow ((q : ℝ) - p) 1 = (q : ℝ) - p from Real.rpow_one _]
      calc
        |D p - D q| = |derivWithin D I v * ((q : ℝ) - p)| := by rw [heq, abs_sub_comm]
        _ ≤ (q : ℝ) - p := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hpq)]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hvb (sub_nonneg.mpr hpq.le)
  rcases lt_or_eq_of_le (ham.trans hmz) with haz | haz
  · have ham' : (a : ℝ) < m := by linarith
    have hmz' : (m : ℝ) < z := by linarith
    obtain ⟨p, hp, hep⟩ := hmvt G hG a.property.1 m.property.2 ham'
    obtain ⟨q, hq, heq⟩ := hmvt G hG m.property.1 z.property.2 hmz'
    let pI : I := ⟨p, a.property.1.trans hp.1.le, hp.2.le.trans m.property.2⟩
    let qI : I := ⟨q, m.property.1.trans hq.1.le, hq.2.le.trans z.property.2⟩
    have hab := hinc pI qI (hp.2.trans hq.1)
    change |D p - D q| ≤ Real.rpow (q - p) (min s 2 - 1) at hab
    have hpD := hD pI
    have hqD := hD qI
    change D p = derivWithin G I p at hpD
    change D q = derivWithin G I q at hqD
    rw [← hpD] at hep
    rw [← hqD] at heq
    let l : ℝ := (z : ℝ) - a
    have hl : 0 < l := sub_pos.mpr haz
    have hleft : (m : ℝ) - a = l / 2 := by dsimp [l]; linarith
    have hright : (z : ℝ) - m = l / 2 := by dsimp [l]; linarith
    rw [hleft] at hep
    rw [hright] at heq
    have hdef : G m - (G a + G z) / 2 = (l / 4) * (D p - D q) := by linarith
    have hθ : 0 ≤ min s 2 - 1 := by
      rcases le_total s 2 with hs₂ | hs₂
      · rw [min_eq_left hs₂]; linarith
      · rw [min_eq_right hs₂]; norm_num
    have hqp : 0 ≤ q - p := sub_nonneg.mpr (hp.2.trans hq.1).le
    have hql : q - p ≤ l := by dsimp [l]; linarith [hp.1, hq.2]
    rw [← hE f m, ← hE f a, ← hE f z]
    change |G m - (G a + G z) / 2| ≤ Real.rpow l (min s 2)
    rw [hdef, abs_mul, abs_of_pos (by positivity : 0 < l / 4)]
    calc
      l / 4 * |D p - D q| ≤ l / 4 * Real.rpow l (min s 2 - 1) :=
        mul_le_mul_of_nonneg_left (hab.trans (Real.rpow_le_rpow hqp hql hθ)) (by positivity)
      _ ≤ l * Real.rpow l (min s 2 - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hl.le _)
      _ = Real.rpow l (min s 2) := by
        have hpow : Real.rpow l (1 + (min s 2 - 1)) =
            Real.rpow l 1 * Real.rpow l (min s 2 - 1) := Real.rpow_add hl _ _
        rw [show 1 + (min s 2 - 1) = min s 2 by ring,
          show Real.rpow l 1 = l from Real.rpow_one l] at hpow
        exact hpow.symm
  · have ha : a = m := Subtype.ext (by linarith)
    have hz : z = m := Subtype.ext (by linarith)
    subst a
    subst z
    rw [show f (C m) - (f (C m) + f (C m)) / 2 = 0 by ring, abs_zero]
    exact Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _
  /- @proof-region region.target-node.session.49e02d1dee083ad2 end -/

end

end Statlib.Imported
