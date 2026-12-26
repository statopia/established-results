import IntermediateCoeffs

set_option maxHeartbeats 8000000
open Set BigOperators MeasureTheory
open scoped BigOperators

namespace LipschitzNN

lemma alphaRayPoint_apply_active {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (t : ℝ) (z : E (alphaM α)) {i : Fin d}
    (hi : i ∈ alphaActiveFinset α) :
    (alphaRayPoint α k t z).ofLp i =
      (((k ((alphaActiveEquiv α).symm ⟨i, hi⟩)).val : ℝ) + t) / (K : ℝ) := by
  classical
  have hnot : i ∉ alphaInactiveFinset α := by
    intro hin
    have h0 := (mem_alphaInactiveFinset_iff α i).mp hin
    have hpos := (mem_alphaActiveFinset_iff α i).mp hi
    omega
  simp [alphaRayPoint, sliceEmbed_ofLp, hnot, hi]

lemma alphaRayPoint_apply_inactive {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (t : ℝ) (z : E (alphaM α)) {i : Fin d}
    (hi : i ∈ alphaInactiveFinset α) :
    (alphaRayPoint α k t z).ofLp i =
      z.ofLp ((alphaInactiveEquiv α).symm ⟨i, hi⟩) := by
  classical
  simp [alphaRayPoint, sliceEmbed_ofLp, hi]

lemma one_lt_holderOrder_of_two_lt {s : ℝ} (hs : 2 < s) : 1 < holderOrder s := by
  have hceil : 2 < Nat.ceil s := Nat.lt_ceil.mpr hs
  unfold holderOrder
  omega

lemma alphaRay_hasDerivAt {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (α : MultiIndex d)
    (hα : multiOrder α = 1) (hu : 1 < u) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) {z : E (alphaM α)} (hz : z ∈ cube (alphaM α))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun t : ℝ => partialDerivWithin (castWord hα (repeatIndex α)) f
        (alphaRayPoint α k t z))
      ((K : ℝ)⁻¹ *
        partialDerivWithin
          (Fin.cons (alphaActiveEquiv α (alphaFirst α (by omega))).1
            (castWord hα (repeatIndex α)))
          f (alphaRayPoint α k t z)) t := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  let iact : Fin d := (alphaActiveEquiv α z0).1
  let w1 : Fin 1 → Fin d := castWord hα (repeatIndex α)
  let h : ℝ := (K : ℝ)⁻¹
  let y : E d := alphaRayPoint α k (1 / 2) z
  let H : Fin d → ℝ := fun _ => h
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hhle : h ≤ 1 := by
    dsimp [h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hK))
  have hycube : y ∈ cube d :=
    alphaRayPoint_mem_cube α hK k (by norm_num) (by norm_num) hz
  have hiact_mem : iact ∈ alphaActiveFinset α := (alphaActiveEquiv α z0).2
  have hycoord : y.ofLp iact =
      ((((k z0).val : ℝ) + 1 / 2) / (K : ℝ)) := by
    dsimp [y, iact]
    simpa [z0] using alphaRayPoint_apply_active (α := α) (K := K) (k := k)
      (t := 1 / 2) (z := z) (i := (alphaActiveEquiv α z0).1) hiact_mem
  have hkge : (0 : ℝ) ≤ ((k z0).val : ℝ) := Nat.cast_nonneg _
  have hkle : ((k z0).val : ℝ) + 1 ≤ (K : ℝ) := by
    have := Nat.succ_le_of_lt (k z0).isLt
    exact_mod_cast this
  have hlo : H iact / 2 ≤ y.ofLp iact := by
    dsimp [H, h]
    rw [hycoord]
    field_simp [hKpos.ne']
    nlinarith
  have hhi : y.ofLp iact ≤ 1 - H iact / 2 := by
    dsimp [H, h]
    rw [hycoord]
    field_simp [hKpos.ne']
    nlinarith
  have htabs : |t - 1 / 2| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hs_abs : |(t - 1 / 2) / (K : ℝ)| < (H iact) / 2 := by
    dsimp [H, h]
    calc
      |(t - 1 / 2) / (K : ℝ)| = |t - 1 / 2| / (K : ℝ) := by
        rw [abs_div, abs_of_pos hKpos]
      _ < (1 / 2) / (K : ℝ) := div_lt_div_of_pos_right htabs hKpos
      _ = (K : ℝ)⁻¹ / 2 := by field_simp
  let s : ℝ := (t - 1 / 2) / (K : ℝ)
  have hold : HasDerivAt
      (fun u : ℝ => partialDerivWithin w1 f (y + u • coord d iact))
      (partialDerivWithin
        (Fin.cons iact w1) f (y + s • coord d iact)) s := by
    simpa [s, H, hhpos, w1] using
      partialDerivWithin_ray_hasDerivAt hf hu w1 hycube hhpos hlo hhi hs_abs
  have hsderiv : HasDerivAt (fun t : ℝ => (t - 1 / 2) / (K : ℝ)) h t := by
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2)
    simpa [h] using h1.div_const (K : ℝ)
  have hcomp := hold.comp t hsderiv
  have hfun : (fun t : ℝ => partialDerivWithin w1 f (alphaRayPoint α k t z)) =
      fun t : ℝ => partialDerivWithin w1 f
        (y + ((t - 1 / 2) / (K : ℝ)) • coord d iact) := by
    funext t
    dsimp [y, iact]
    rw [alphaRayPoint_eq_center_add α hα k z t]
  have hpt : y + s • coord d iact = alphaRayPoint α k t z := by
    dsimp [y, s, iact]
    exact (alphaRayPoint_eq_center_add α hα k z t).symm
  rw [hfun]
  rw [hpt] at hcomp
  simpa [h, mul_comm] using hcomp

lemma aEta_r1_eq_integral {d : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (α : MultiIndex d) (hα : multiOrder α = 1)
    (hs : 2 < s) {K : ℕ} (hK : 0 < K) (η : Fin (alphaQ α) → Bool)
    (hη : alphaEtaValid α η) (k : Fin (alphaQ α) → Fin K)
    {z : E (alphaM α)} (hz : z ∈ cube (alphaM α)) :
    aEta α f K η k z =
      -((K : ℝ)⁻¹) *
        ∫ t in (0 : ℝ)..1,
          partialDerivWithin
            (Fin.cons (alphaActiveEquiv α (alphaFirst α (by omega))).1
              (castWord hα (repeatIndex α)))
            f (alphaRayPoint α k t z) := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  let iact : Fin d := (alphaActiveEquiv α z0).1
  let w : Fin 1 → Fin d := castWord hα (repeatIndex α)
  let w2 : Fin 2 → Fin d := Fin.cons iact w
  let F : ℝ → ℝ := fun t => partialDerivWithin w f (alphaRayPoint α k t z)
  let F' : ℝ → ℝ := fun t => partialDerivWithin w2 f (alphaRayPoint α k t z)
  have hu : 1 < holderOrder s := one_lt_holderOrder_of_two_lt hs
  have hord2 : 2 ≤ holderOrder s := by omega
  have hraycont : Continuous (fun t : ℝ => alphaRayPoint α k t z) := by
    have heq : (fun t : ℝ => alphaRayPoint α k t z) =
        fun t : ℝ => alphaRayPoint α k (1 / 2) z +
          (((t - 1 / 2) / (K : ℝ)) • coord d iact) := by
      funext t
      dsimp [iact]
      exact alphaRayPoint_eq_center_add α hα k z t
    rw [heq]
    have hKne : (K : ℝ) ≠ 0 := by positivity
    continuity
  have hmap : MapsTo (fun t : ℝ => alphaRayPoint α k t z) (Icc 0 1) (cube d) := by
    intro t ht
    exact alphaRayPoint_mem_cube α hK k ht.1 ht.2 hz
  have hFcont : ContinuousOn F (Icc 0 1) := by
    have hpartial : ContinuousOn (fun y : E d => partialDerivWithin w f y) (cube d) := by
      have hc := contDiffOn_partialDerivWithin_remaining hf.2.1 (m := 1) (n := 0)
        (by omega) w
      simpa using hc.continuousOn
    exact hpartial.comp hraycont.continuousOn hmap
  have hF'cont : ContinuousOn F' (Icc 0 1) := by
    have hpartial : ContinuousOn (fun y : E d => partialDerivWithin w2 f y) (cube d) := by
      have hc := contDiffOn_partialDerivWithin_remaining hf.2.1 (m := 2) (n := 0)
        (by simpa using hord2) w2
      simpa using hc.continuousOn
    exact hpartial.comp hraycont.continuousOn hmap
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((K : ℝ)⁻¹ * F' t) t := by
    intro t ht
    dsimp [F, F', w2, w]
    exact alphaRay_hasDerivAt hf.2.1 α hα hu hK k hz ht.1 ht.2
  have hint : IntervalIntegrable (fun t : ℝ => (K : ℝ)⁻¹ * F' t) volume (0 : ℝ) 1 := by
    exact (continuousOn_const.mul hF'cont).intervalIntegrable_of_Icc (by norm_num)
  have hFTC : ∫ t in (0 : ℝ)..1, (K : ℝ)⁻¹ * F' t = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hFcont hderiv hint
  have haEta : aEta α f K η k z = F 0 - F 1 := by
    rw [aEta_r1_eq_diff α hα hK η hη k z]
    have hfac : (multiFactorial α : ℝ) = 1 :=
      multiFactorial_eq_one_of_multiOrder_eq_one α hα
    rw [hfac]
    have hcast : ∀ x : E d, gridDeriv α f x = partialDerivWithin w f x := by
      intro x
      unfold gridDeriv
      exact (partialDerivWithin_castWord hα (repeatIndex α) x).symm
    dsimp [F]
    rw [hcast, hcast]
    rw [← alphaRayPoint_zero_eq (α := α) (K := K) k z,
      ← alphaRayPoint_one_eq (α := α) (K := K) k z]
    ring
  have hInt : (K : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, F' t = F 1 - F 0 := by
    rw [← intervalIntegral.integral_const_mul]
    exact hFTC
  rw [haEta]
  change F 0 - F 1 = -((K : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, F' t
  rw [neg_mul, hInt]
  ring

lemma deltaList_const_mul {d : ℕ} (H : Fin d → ℝ) (L : List (Fin d))
    (c : ℝ) (g : E d → ℝ) :
    deltaList H L (fun z => c * g z) = fun y => c * deltaList H L g y := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      funext y
      change centeredDelta d a (H a) (deltaList H L (fun z => c * g z)) y =
        c * centeredDelta d a (H a) (deltaList H L g) y
      rw [ih, centeredDelta_const_mul]

lemma zeroCoeff_const_mul {m J : ℕ} (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool)) (c : ℝ) (f : E m → ℝ)
    (x : E m) (hx : x ∈ cube m) :
    zeroCoeff σ ε (fun y => c * f y) x hx = c * zeroCoeff σ ε f x hx := by
  unfold zeroCoeff boundaryTerm
  rw [show (fun y => (fun z => c * f (setOnList (inactiveList σ) ε z)) y) =
      (fun z => c * f (setOnList (inactiveList σ) ε z)) by rfl]
  rw [deltaList_const_mul]

lemma continuousOn_deltaList_of_continuous {d : ℕ} {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {F : ℝ → E d → ℝ}
    (hF : ∀ z ∈ cube d, ContinuousOn (fun t : ℝ => F t z) (Icc (0 : ℝ) 1)) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ {y : E d}, y ∈ cube d →
      (∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      ContinuousOn (fun t : ℝ => deltaList H L (F t) y) (Icc (0 : ℝ) 1) := by
  intro L
  induction L with
  | nil =>
      intro _ y hy _
      simpa [deltaList] using hF y hy
  | cons a L ih =>
      intro hnodup y hycube hymar
      rw [List.nodup_cons] at hnodup
      have haL : a ∉ L := hnodup.1
      have hLnodup : L.Nodup := hnodup.2
      have hEq : (fun t : ℝ => deltaList H (a :: L) (F t) y) =
          fun t : ℝ => ∑ j : Fin 3,
            cdiffWeight j *
              deltaList H L (F t) (y + (cdiffStep j * H a) • coord d a) := by
        funext t
        change centeredDelta d a (H a) (deltaList H L (F t)) y = _
        rw [centeredDelta_eq_sum_three]
      rw [hEq]
      refine continuousOn_finset_sum Finset.univ ?_
      intro j _
      refine continuousOn_const.mul ?_
      have hstep : |cdiffStep j * H a| ≤ H a / 2 := by
        have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
          fin_cases j <;> norm_num [cdiffStep]
        rw [abs_mul, abs_of_nonneg (hHpos a).le]
        calc
          |cdiffStep j| * H a ≤ (1 / 2) * H a :=
            mul_le_mul_of_nonneg_right h1 (hHpos a).le
          _ = H a / 2 := by ring
      let z : E d := y + (cdiffStep j * H a) • coord d a
      have hzc : z ∈ cube d :=
        ray_mem_cube_abs hycube (hymar a (by simp)).1 (hymar a (by simp)).2 hstep
      have hzm : ∀ b ∈ L, H b / 2 ≤ z.ofLp b ∧ z.ofLp b ≤ 1 - H b / 2 := by
        intro b hb
        have hba : b ≠ a := by
          intro h
          subst h
          exact haL hb
        have hval : z.ofLp b = y.ofLp b := by
          simp [z, coord_apply, hba]
        rw [hval]
        exact hymar b (List.mem_cons_of_mem a hb)
      exact ih hLnodup hzc hzm

lemma deltaList_integral_eq {d : ℕ} {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {F : ℝ → E d → ℝ}
    (hF : ∀ z ∈ cube d, ContinuousOn (fun t : ℝ => F t z) (Icc (0 : ℝ) 1)) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ {y : E d}, y ∈ cube d →
      (∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      deltaList H L (fun z => ∫ t in (0 : ℝ)..1, F t z) y =
        ∫ t in (0 : ℝ)..1, deltaList H L (F t) y := by
  intro L
  induction L with
  | nil =>
      intro _ y _ _
      rfl
  | cons a L ih =>
      intro hnodup y hycube hymar
      rw [List.nodup_cons] at hnodup
      have haL : a ∉ L := hnodup.1
      have hLnodup : L.Nodup := hnodup.2
      have hstep_j : ∀ j : Fin 3, |cdiffStep j * H a| ≤ H a / 2 := by
        intro j
        have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
          fin_cases j <;> norm_num [cdiffStep]
        rw [abs_mul, abs_of_nonneg (hHpos a).le]
        calc
          |cdiffStep j| * H a ≤ (1 / 2) * H a :=
            mul_le_mul_of_nonneg_right h1 (hHpos a).le
          _ = H a / 2 := by ring
      let z : Fin 3 → E d := fun j => y + (cdiffStep j * H a) • coord d a
      have hzc : ∀ j, z j ∈ cube d := fun j =>
        ray_mem_cube_abs hycube (hymar a (by simp)).1 (hymar a (by simp)).2 (hstep_j j)
      have hzm : ∀ j, ∀ b ∈ L, H b / 2 ≤ (z j).ofLp b ∧ (z j).ofLp b ≤ 1 - H b / 2 := by
        intro j b hb
        have hba : b ≠ a := by
          intro h
          subst h
          exact haL hb
        have hval : (z j).ofLp b = y.ofLp b := by
          simp [z, coord_apply, hba]
        rw [hval]
        exact hymar b (List.mem_cons_of_mem a hb)
      have hcont_int : ∀ j : Fin 3, ContinuousOn
          (fun t : ℝ => deltaList H L (F t) (z j)) (Icc (0 : ℝ) 1) := fun j =>
        continuousOn_deltaList_of_continuous hHpos hF L hLnodup (hzc j) (hzm j)
      calc
        deltaList H (a :: L) (fun y => ∫ t in (0 : ℝ)..1, F t y) y
            = ∑ j : Fin 3, cdiffWeight j *
                ∫ t in (0 : ℝ)..1, deltaList H L (F t) (z j) := by
              rw [deltaList_cons, centeredDelta_eq_sum_three]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [ih hLnodup (hzc j) (hzm j)]
        _ = ∫ t in (0 : ℝ)..1,
              ∑ j : Fin 3, cdiffWeight j * deltaList H L (F t) (z j) := by
              rw [intervalIntegral.integral_finset_sum]
              · refine Finset.sum_congr rfl ?_
                intro j _
                rw [intervalIntegral.integral_const_mul]
              · intro j _
                exact (continuousOn_const.mul (hcont_int j)).intervalIntegrable_of_Icc
                  (by norm_num)
        _ = ∫ t in (0 : ℝ)..1, deltaList H (a :: L) (F t) y := by
              refine intervalIntegral.integral_congr ?_
              intro t _
              change (∑ j : Fin 3, cdiffWeight j * deltaList H L (F t) (z j)) =
                centeredDelta d a (H a) (deltaList H L (F t)) y
              rw [centeredDelta_eq_sum_three]

lemma zeroCoeff_integral {m J : ℕ} (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool)) (x : E m) (hx : x ∈ cube m)
    (F : ℝ → E m → ℝ)
    (hF : ∀ z ∈ cube m, ContinuousOn
      (fun t : ℝ => F t (setOnList (inactiveList σ) ε z)) (Icc (0 : ℝ) 1)) :
    zeroCoeff σ ε (fun y => ∫ t in (0 : ℝ)..1, F t y) x hx =
      ∫ t in (0 : ℝ)..1, zeroCoeff σ ε (F t) x hx := by
  classical
  let L := activeList σ
  let H : Fin m → ℝ := fun i => activeH σ i
  let y0 := activeMidPoint L σ x hx
  have hAct : ∀ i ∈ L, (σ i).isSome = true := fun i hi =>
    (List.mem_filter.mp hi).2
  have hycube : y0 ∈ cube m := activeMidPoint_mem_cube (L := L) σ x hx
  have hymar : ∀ a ∈ L, H a / 2 ≤ y0.ofLp a ∧ y0.ofLp a ≤ 1 - H a / 2 := by
    intro a ha
    simpa [H, y0] using activeMidPoint_margin (L := L) σ x hx hAct ha
  have hHpos : ∀ k : Fin m, 0 < H k := fun k => activeH_pos σ k
  have hmain := deltaList_integral_eq (H := H) hHpos hF L
    (activeList_nodup σ) hycube hymar
  unfold zeroCoeff boundaryTerm
  change deltaList H L (fun y => ∫ t in (0 : ℝ)..1,
      F t (setOnList (inactiveList σ) ε y)) y0 = _
  simpa [H, L, y0] using hmain

lemma continuousOn_zeroCoeff_of_continuous {m J : ℕ}
    (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool)) (x : E m) (hx : x ∈ cube m)
    (F : ℝ → E m → ℝ)
    (hF : ∀ z ∈ cube m, ContinuousOn
      (fun t : ℝ => F t (setOnList (inactiveList σ) ε z)) (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t : ℝ => zeroCoeff σ ε (F t) x hx) (Icc (0 : ℝ) 1) := by
  classical
  let L := activeList σ
  let H : Fin m → ℝ := fun i => activeH σ i
  let y0 := activeMidPoint L σ x hx
  have hAct : ∀ i ∈ L, (σ i).isSome = true := fun i hi =>
    (List.mem_filter.mp hi).2
  have hycube : y0 ∈ cube m := activeMidPoint_mem_cube (L := L) σ x hx
  have hymar : ∀ a ∈ L, H a / 2 ≤ y0.ofLp a ∧ y0.ofLp a ≤ 1 - H a / 2 := by
    intro a ha
    simpa [H, y0] using activeMidPoint_margin (L := L) σ x hx hAct ha
  have hHpos : ∀ k : Fin m, 0 < H k := fun k => activeH_pos σ k
  have hmain := continuousOn_deltaList_of_continuous (H := H) hHpos hF L
    (activeList_nodup σ) hycube hymar
  unfold zeroCoeff boundaryTerm
  change ContinuousOn (fun t : ℝ => deltaList H L
    (fun y => F t (setOnList (inactiveList σ) ε y)) y0) (Icc (0 : ℝ) 1)
  simpa [H, L, y0] using hmain

lemma setOnList_mem_cube {m : ℕ} (S : List (Fin m))
    (ε : {i : Fin m // i ∈ S} → Bool) {x : E m} (hx : x ∈ cube m) :
    setOnList S ε x ∈ cube m := by
  intro i
  rw [setOnList_apply]
  by_cases hi : i ∈ S
  · rw [dif_pos hi]
    cases ε ⟨i, hi⟩ <;> norm_num
  · rw [dif_neg hi]
    exact hx i

lemma deltaList_congr_on_cube {d : ℕ} {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {f g : E d → ℝ}
    (hfg : ∀ x ∈ cube d, f x = g x) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ {y : E d}, y ∈ cube d →
      (∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      deltaList H L f y = deltaList H L g y := by
  intro L
  induction L with
  | nil =>
      intro _ y hy _
      simpa [deltaList] using hfg y hy
  | cons a L ih =>
      intro hnodup y hycube hymar
      rw [List.nodup_cons] at hnodup
      have haL : a ∉ L := hnodup.1
      have hLnodup : L.Nodup := hnodup.2
      have hstep_j : ∀ j : Fin 3, |cdiffStep j * H a| ≤ H a / 2 := by
        intro j
        have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
          fin_cases j <;> norm_num [cdiffStep]
        rw [abs_mul, abs_of_nonneg (hHpos a).le]
        calc
          |cdiffStep j| * H a ≤ (1 / 2) * H a :=
            mul_le_mul_of_nonneg_right h1 (hHpos a).le
          _ = H a / 2 := by ring
      let z : Fin 3 → E d := fun j => y + (cdiffStep j * H a) • coord d a
      have hzc : ∀ j, z j ∈ cube d := fun j =>
        ray_mem_cube_abs hycube (hymar a (by simp)).1 (hymar a (by simp)).2 (hstep_j j)
      have hzm : ∀ j, ∀ b ∈ L, H b / 2 ≤ (z j).ofLp b ∧ (z j).ofLp b ≤ 1 - H b / 2 := by
        intro j b hb
        have hba : b ≠ a := by
          intro h
          subst h
          exact haL hb
        have hval : (z j).ofLp b = y.ofLp b := by
          simp [z, coord_apply, hba]
        rw [hval]
        exact hymar b (List.mem_cons_of_mem a hb)
      rw [deltaList_cons, deltaList_cons, centeredDelta_eq_sum_three,
        centeredDelta_eq_sum_three]
      refine Finset.sum_congr rfl ?_
      intro j _
      congr 1
      exact ih hLnodup (hzc j) (hzm j)

lemma zeroCoeff_congr_on_cube {m J : ℕ} (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool)) {f g : E m → ℝ}
    (hfg : ∀ x ∈ cube m, f x = g x) (x : E m) (hx : x ∈ cube m) :
    zeroCoeff σ ε f x hx = zeroCoeff σ ε g x hx := by
  classical
  let L := activeList σ
  let e := activeEquiv σ
  let H : Fin L.length → ℝ := fun j => activeH σ (e j).1
  let hf := fun z => f (sliceEmbed (activeFinset σ) e (boundaryFixed σ ε) z)
  let hg := fun z => g (sliceEmbed (activeFinset σ) e (boundaryFixed σ ε) z)
  let y := activeMidPoint L σ x hx
  let z0 := sliceProj (activeFinset σ) e y
  have hycube : y ∈ cube m := activeMidPoint_mem_cube (L := L) σ x hx
  have hAct : ∀ i ∈ L, (σ i).isSome = true := fun i hi => (List.mem_filter.mp hi).2
  have hz0cube : z0 ∈ cube (L.length) := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hmid := (activeMidPoint_mem_cube (L := L) σ x hx) (e j).1
    simp only [sliceProj, z0, WithLp.ofLp_toLp]
    simpa [y] using hmid
  have hz0marg : ∀ j : Fin L.length, H j / 2 ≤ z0.ofLp j ∧ z0.ofLp j ≤ 1 - H j / 2 := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hm := activeMidPoint_margin (L := L) σ x hx hAct hmem
    simpa [z0, y, sliceProj, H] using hm
  rw [deltaList_active_eq_mixed σ f x hx ε,
    deltaList_active_eq_mixed σ g x hx ε]
  unfold mixedDelta
  have hsub : ∀ z ∈ cube L.length, hf z = hg z := by
    intro z hz
    unfold hf hg
    exact hfg _ (sliceEmbed_mem_cube (activeFinset σ) e
      (fun i _ => boundaryFixed_mem_Icc σ ε i) hz)
  have hz0marg' : ∀ a ∈ List.finRange L.length,
      activeH σ (e a).1 / 2 ≤ z0.ofLp a ∧
        z0.ofLp a ≤ 1 - activeH σ (e a).1 / 2 := by
    intro a _
    simpa [H] using hz0marg a
  exact deltaList_congr_on_cube (H := fun j => activeH σ (e j).1)
    (fun j => activeH_pos σ _) hsub (List.finRange L.length)
    (List.nodup_finRange _) hz0cube hz0marg'

noncomputable def alphaRayFixed {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (t : ℝ) : Fin d → ℝ :=
  fun i => if h : i ∈ alphaActiveFinset α then
    ((((k ((alphaActiveEquiv α).symm ⟨i, h⟩)).val : ℝ) + t) / (K : ℝ)) else 0

lemma alphaRayPoint_eq_sliceEmbed {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (t : ℝ) (z : E (alphaM α)) :
    alphaRayPoint α k t z =
      sliceEmbed (alphaInactiveFinset α) (alphaInactiveEquiv α)
        (alphaRayFixed α k t) z := by
  rfl

lemma alphaRayFixed_mem_Icc {d : ℕ} (α : MultiIndex d) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (i : Fin d) :
    0 ≤ alphaRayFixed α k t i ∧ alphaRayFixed α k t i ≤ 1 := by
  classical
  by_cases hi : i ∈ alphaActiveFinset α
  · let j : Fin (alphaQ α) := (alphaActiveEquiv α).symm ⟨i, hi⟩
    have hk0 : (0 : ℝ) ≤ (k j).val := Nat.cast_nonneg _
    have hkle : ((k j).val : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (k j).isLt
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [alphaRayFixed, dif_pos hi]
    constructor
    · positivity
    · rw [div_le_one hKR]
      linarith
  · rw [alphaRayFixed, dif_neg hi]
    constructor <;> norm_num

lemma continuous_alphaRayPoint {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    Continuous (fun t : ℝ => alphaRayPoint α k t z) := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  let iact : Fin d := (alphaActiveEquiv α z0).1
  have heq : (fun t : ℝ => alphaRayPoint α k t z) =
      fun t : ℝ => alphaRayPoint α k (1 / 2) z +
        (((t - 1 / 2) / (K : ℝ)) • coord d iact) := by
    funext t
    dsimp [iact]
    exact alphaRayPoint_eq_center_add α hα k z t
  rw [heq]
  have hKne : (K : ℝ) ≠ 0 := by positivity
  continuity

lemma alphaRaySecondDeriv_inHolder {d : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (α : MultiIndex d) (hα : multiOrder α = 1)
    (hs : 2 < s) {K : ℕ} (hK : 0 < K) (k : Fin (alphaQ α) → Fin K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InHolder (alphaM α) (s - 2) 1
      (fun z => partialDerivWithin
        (Fin.cons (alphaActiveEquiv α (alphaFirst α (by omega))).1
          (castWord hα (repeatIndex α))) f (alphaRayPoint α k t z)) := by
  classical
  let w2 : Fin 2 → Fin d :=
    Fin.cons (alphaActiveEquiv α (alphaFirst α (by omega))).1
      (castWord hα (repeatIndex α))
  have hord2 : 2 ≤ holderOrder s := by
    have h := one_lt_holderOrder_of_two_lt hs
    omega
  have hder : InHolder d (s - 2) 1
      (fun y => partialDerivWithin w2 f y) := by
    simpa using partialDerivWithin_inHolder hf (r := 2) hord2 w2
  have hfixed : ∀ i, i ∉ alphaInactiveFinset α →
      0 ≤ alphaRayFixed α k t i ∧ alphaRayFixed α k t i ≤ 1 := by
    intro i _
    exact alphaRayFixed_mem_Icc α hK k ht0 ht1 i
  have hres := restriction_inHolder hder (alphaInactiveFinset α) (alphaInactiveEquiv α)
    (fixed := alphaRayFixed α k t) hfixed
  simpa [alphaRayPoint, alphaRayFixed, w2] using hres

lemma detailCoeff_bound_r1 {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hα : multiOrder α = 1)
    (η : Fin (alphaQ α) → Bool) (hη : alphaEtaValid α η)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J))
    (b : DetailCell σ) :
    let h : ℝ := (((2 : ℕ) ^ J : ℕ) : ℝ)⁻¹
    h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
      (2 : ℝ) ^ d *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  classical
  intro h
  let K := 2 ^ J
  let m := alphaM α
  let p := (activeList σ).length
  let q := alphaQ α
  let H : Fin p → ℝ := fun j => activeH σ (activeEquiv σ j).1
  let ζ := zeroZeta d s
  let a : ℝ := 1 / 2 + ζ
  let w2 : Fin 2 → Fin d :=
    Fin.cons (alphaActiveEquiv α (alphaFirst α (by omega))).1
      (castWord hα (repeatIndex α))
  let G : ℝ → E m → ℝ := fun t z =>
    partialDerivWithin w2 f (alphaRayPoint α k t z)
  let x : E m := detailPoint σ b
  have hx : x ∈ cube m := detailPoint_mem_cube σ b
  have hK : 0 < K := by dsimp [K]; positivity
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hq : q = 1 := by simpa [q] using alphaQ_eq_one_of_multiOrder_eq_one α hα
  have hqm : q + m = d := by simpa [q, m] using alphaQ_add_alphaM α
  have hp_le_m : p ≤ m := by
    dsimp [p, m]
    simpa using List.length_filter_le (fun i : Fin (alphaM α) => Option.isSome (σ i))
      (List.finRange (alphaM α))
  have hp_d : p ≤ d := by omega
  have hpq : p + 1 ≤ d := by omega
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : 2 < s := by nlinarith [hs]
  have hsm : 0 < s - 2 := by linarith
  have hord2 : 2 ≤ holderOrder s := by
    have h1 := one_lt_holderOrder_of_two_lt hs2
    omega
  have hpartial : ContinuousOn (fun y : E d => partialDerivWithin w2 f y) (cube d) := by
    have hc := contDiffOn_partialDerivWithin_remaining hf.2.1 (m := 2) (n := 0)
      (by simpa using hord2) w2
    simpa using hc.continuousOn
  have hGcont : ∀ z ∈ cube m, ContinuousOn
      (fun t : ℝ => G t (setOnList (inactiveList σ) ε z)) (Icc (0 : ℝ) 1) := by
    intro z hz
    have hy : setOnList (inactiveList σ) ε z ∈ cube m :=
      setOnList_mem_cube (inactiveList σ) ε hz
    have hray : Continuous (fun t : ℝ => alphaRayPoint α k t
        (setOnList (inactiveList σ) ε z)) :=
      continuous_alphaRayPoint α hα hK k _
    have hmap : MapsTo (fun t : ℝ => alphaRayPoint α k t
        (setOnList (inactiveList σ) ε z)) (Icc 0 1) (cube d) := by
      intro t ht
      exact alphaRayPoint_mem_cube α hK k ht.1 ht.2 hy
    exact hpartial.comp hray.continuousOn hmap
  have hcontZ : ContinuousOn
      (fun t : ℝ => zeroCoeff σ ε (G t) x hx) (Icc (0 : ℝ) 1) :=
    continuousOn_zeroCoeff_of_continuous σ ε x hx G hGcont
  have haEta : ∀ z ∈ cube m, aEta α f K η k z =
      -((K : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, G t z := by
    intro z hz
    exact aEta_r1_eq_integral hf α hα hs2 hK η hη k hz
  have hdetail : detailCoeff α f (2 ^ J) η σ ε k b =
      -((K : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1,
        zeroCoeff σ ε (G t) x hx := by
    unfold detailCoeff
    rw [zeroCoeff_congr_on_cube σ ε haEta x hx]
    rw [zeroCoeff_const_mul]
    rw [zeroCoeff_integral σ ε x hx G hGcont]
  by_cases hp0 : p = 0
  · have hp0' : (activeList σ).length = 0 := by simpa [p] using hp0
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        |zeroCoeff σ ε (G t) x hx| ≤ 1 := by
      intro t ht
      have hreg := alphaRaySecondDeriv_inHolder hf α hα hs2 hK k ht.1 ht.2
      have hz := zeroCoeff_inHolder_bound hreg hsm σ ε x hx
        (fun _ : Fin (activeList σ).length => (0 : ℝ))
        (fun _ => by norm_num) (fun _ => by norm_num) (by simp [hp0', hsm])
      simpa [hp0'] using hz
    have hint_abs : IntervalIntegrable
        (fun t : ℝ => |zeroCoeff σ ε (G t) x hx|) volume (0 : ℝ) 1 :=
      hcontZ.abs.intervalIntegrable_of_Icc (by norm_num)
    have hint_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hint_le : ∫ t in (0 : ℝ)..1, |zeroCoeff σ ε (G t) x hx| ≤
        ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) hint_abs hint_const hbound
    have hint_one : ∫ t in (0 : ℝ)..1, |zeroCoeff σ ε (G t) x hx| ≤ 1 := by
      simpa using hint_le
    have hint_bound : |∫ t in (0 : ℝ)..1,
        zeroCoeff σ ε (G t) x hx| ≤ 1 := by
      exact le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) hint_one
    have hdet_le : |detailCoeff α f (2 ^ J) η σ ε k b| ≤ h := by
      calc
        |detailCoeff α f (2 ^ J) η σ ε k b|
            = (K : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
                zeroCoeff σ ε (G t) x hx| := by
              rw [hdetail, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hKR)]
        _ ≤ (K : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hKR.le)
        _ = h := by simp [h, K]
    have hstep : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        h ^ (-(1 : ℝ) / 2) * h :=
      mul_le_mul_of_nonneg_left hdet_le (Real.rpow_nonneg hhpos.le _)
    have hpow : h ^ (-(1 : ℝ) / 2) * h = h ^ (1 / 2 : ℝ) := by
      calc
        h ^ (-(1 : ℝ) / 2) * h
            = h ^ (-(1 : ℝ) / 2) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = h ^ (-(1 : ℝ) / 2 + 1) := (Real.rpow_add hhpos _ _).symm
        _ = h ^ (1 / 2 : ℝ) := by congr 1; ring
    have hhle : h ≤ 1 := by
      dsimp [h]
      have : (1 : ℝ) ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow J 2 (by norm_num)
      exact inv_le_one_of_one_le₀ this
    have hhalf : h ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hhpos.le hhle (by norm_num)
    have hgoal : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ d *
          ∏ j : Fin (activeList σ).length,
            (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
      have hle_one : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤ 1 := by
        exact le_trans (le_trans hstep (le_of_eq hpow)) hhalf
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hprod_one :
          (∏ j : Fin (activeList σ).length,
            (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s)) = 1 := by
        haveI : IsEmpty (Fin (activeList σ).length) :=
          ⟨fun j => by have hj := j.isLt; omega⟩
        simp
      rw [hprod_one, mul_one]
      exact le_trans hle_one h2d
    simpa [p, H, a, ζ] using hgoal
  · let e : ℝ := 1 / (2 * (p : ℝ))
    let βv : ℝ := a - e
    let β : Fin p → ℝ := fun _ => βv
    have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
    have hζpos : 0 < ζ := zeroZeta_pos (by exact_mod_cast (by omega : 0 < d)) hs
    have hepos : 0 < e := by dsimp [e]; positivity
    have he_le_half : e ≤ 1 / 2 := by
      dsimp [e]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hβ0v : 0 ≤ βv := by
      dsimp [βv, a]
      linarith [hζpos, he_le_half]
    have hβ0 : ∀ j : Fin p, 0 ≤ β j := fun _ => hβ0v
    have hζq : ζ ≤ 1 / 4 := zeroZeta_le_quarter d s
    have hβ2 : ∀ j : Fin p, β j ≤ 2 := by
      intro j
      dsimp [β, βv, a]
      linarith
    have hsumβ : (∑ j : Fin p, β j) = (p : ℝ) * a - 1 / 2 := by
      have hsum_const : (∑ j : Fin p, β j) = (p : ℝ) * βv := by
        simp [β, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_const]
      dsimp [βv, e]
      field_simp [ne_of_gt hpR]
    have hβs : (∑ j : Fin p, β j) < s - 2 := by
      rw [hsumβ]
      have hmargin := intermediate_smoothness_margin (d := d) (s := s) hd hs
        (p := p) (q := 1) (by simpa [hq] using hpq) (by norm_num)
      dsimp [a, ζ] at hmargin ⊢
      nlinarith
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        |zeroCoeff σ ε (G t) x hx| ≤
          (2 : ℝ) ^ p * ∏ j : Fin p, H j ^ βv := by
      intro t ht
      have hreg := alphaRaySecondDeriv_inHolder hf α hα hs2 hK k ht.1 ht.2
      have hz := zeroCoeff_inHolder_bound hreg hsm σ ε x hx β hβ0 hβ2 hβs
      simpa [H, β, p] using hz
    let C : ℝ := (2 : ℝ) ^ p * ∏ j : Fin p, H j ^ βv
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _))
    have hint_abs : IntervalIntegrable
        (fun t : ℝ => |zeroCoeff σ ε (G t) x hx|) volume (0 : ℝ) 1 :=
      hcontZ.abs.intervalIntegrable_of_Icc (by norm_num)
    have hint_const : IntervalIntegrable (fun _ : ℝ => C) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hint_le : ∫ t in (0 : ℝ)..1, |zeroCoeff σ ε (G t) x hx| ≤
        ∫ _t in (0 : ℝ)..1, C :=
      intervalIntegral.integral_mono_on (by norm_num) hint_abs hint_const
        (by simpa [C] using hbound)
    have hint_C : ∫ t in (0 : ℝ)..1, |zeroCoeff σ ε (G t) x hx| ≤ C := by
      simpa [intervalIntegral.integral_const] using hint_le
    have hint_bound : |∫ t in (0 : ℝ)..1,
        zeroCoeff σ ε (G t) x hx| ≤ C := by
      exact le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) hint_C
    have hdet_le : |detailCoeff α f (2 ^ J) η σ ε k b| ≤ h * C := by
      calc
        |detailCoeff α f (2 ^ J) η σ ε k b|
            = (K : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
                zeroCoeff σ ε (G t) x hx| := by
              rw [hdetail, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hKR)]
        _ ≤ (K : ℝ)⁻¹ * C :=
              mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hKR.le)
        _ = h * C := by simp [h, K]
    have hstep : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        h ^ (-(1 : ℝ) / 2) * (h * C) :=
      mul_le_mul_of_nonneg_left hdet_le (Real.rpow_nonneg hhpos.le _)
    have hpow : h ^ (-(1 : ℝ) / 2) * h = h ^ (1 / 2 : ℝ) := by
      calc
        h ^ (-(1 : ℝ) / 2) * h
            = h ^ (-(1 : ℝ) / 2) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = h ^ (-(1 : ℝ) / 2 + 1) := (Real.rpow_add hhpos _ _).symm
        _ = h ^ (1 / 2 : ℝ) := by congr 1; ring
    have hprod_half : h ^ (1 / 2 : ℝ) = ∏ _j : Fin p, h ^ e := by
      have hprod : (∏ _j : Fin p, h ^ e) = (h ^ e) ^ p := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, ← Real.rpow_natCast (h ^ e) p, ← Real.rpow_mul hhpos.le]
      congr 1
      dsimp [e]
      field_simp [ne_of_gt hpR]
    have hhhle : ∀ j : Fin p, h ≤ H j := by
      intro j
      have hH := activeH_ge_inv_two_pow (m := m) σ (activeEquiv σ j).1
      simpa [h, m, H, K] using hH
    have hprodh : (∏ _j : Fin p, h ^ e) ≤ ∏ j : Fin p, H j ^ e := by
      refine Finset.prod_le_prod (fun j _ => Real.rpow_nonneg hhpos.le _) ?_
      intro j _
      exact Real.rpow_le_rpow hhpos.le (hhhle j) hepos.le
    have hprodβ0 : 0 ≤ ∏ j : Fin p, H j ^ βv :=
      Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
    have hcombine : (∏ j : Fin p, H j ^ e) * (∏ j : Fin p, H j ^ βv) =
        ∏ j : Fin p, H j ^ a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [← Real.rpow_add (activeH_pos σ (activeEquiv σ j).1)]
      congr 1
      dsimp [a, βv]
      ring
    have hscaled : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ p * ∏ j : Fin p, H j ^ a := by
      calc
        h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b|
            ≤ h ^ (-(1 : ℝ) / 2) * (h * C) := hstep
        _ = (h ^ (-(1 : ℝ) / 2) * h) * C := by ring
        _ = h ^ (1 / 2 : ℝ) * C := by rw [hpow]
        _ = (∏ _j : Fin p, h ^ e) *
              ((2 : ℝ) ^ p * ∏ j : Fin p, H j ^ βv) := by
              dsimp [C]
              rw [hprod_half]
        _ = (2 : ℝ) ^ p * ((∏ _j : Fin p, h ^ e) * ∏ j : Fin p, H j ^ βv) := by ring
        _ ≤ (2 : ℝ) ^ p * ((∏ j : Fin p, H j ^ e) * ∏ j : Fin p, H j ^ βv) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hprodh hprodβ0) (by positivity)
        _ = (2 : ℝ) ^ p * ∏ j : Fin p, H j ^ a := by rw [hcombine]
    have hpow2 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) hp_d
    have hprod_a_nonneg : 0 ≤ ∏ j : Fin p, H j ^ a :=
      Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
    have hfinal : h ^ (-(1 : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ d * ∏ j : Fin p, H j ^ a :=
      le_trans hscaled (mul_le_mul_of_nonneg_right hpow2 hprod_a_nonneg)
    simpa [p, H, a, ζ] using hfinal

end LipschitzNN
