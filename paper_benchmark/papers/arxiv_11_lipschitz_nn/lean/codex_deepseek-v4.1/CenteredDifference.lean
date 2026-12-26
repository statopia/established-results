import ScratchCheck

open Set BigOperators Filter MeasureTheory

namespace LipschitzNN

/-- The paper's weighted integral identity for a centered second difference. -/
lemma centeredDelta_scalar_second_eq_integral {g g' g'' : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u)
    (hcont : ContinuousOn g (Icc (-u) u))
    (hderiv : ∀ x ∈ Ioo (-u) u, HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Icc (-u) u))
    (hderiv' : ∀ x ∈ Ioo (-u) u, HasDerivAt g' (g'' x) x)
    (hcont'' : ContinuousOn g'' (Icc (-u) u)) :
    g 0 - (1 / 2) * g (-u) - (1 / 2) * g u =
      -(1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v := by
  have hcont_pos : ContinuousOn g (Icc 0 u) :=
    hcont.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont_neg : ContinuousOn g (Icc (-u) 0) :=
    hcont.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hcont'_pos : ContinuousOn g' (Icc 0 u) :=
    hcont'.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont'_neg : ContinuousOn g' (Icc (-u) 0) :=
    hcont'.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hcont''_pos : ContinuousOn g'' (Icc 0 u) :=
    hcont''.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hcont''_neg : ContinuousOn g'' (Icc (-u) 0) :=
    hcont''.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hint_neg : IntervalIntegrable
      (fun v : ℝ => (u + v) * g'' v) volume (-u) 0 := by
    have hfun : ContinuousOn (fun v : ℝ => (u + v) * g'' v) (Icc (-u) 0) :=
      (continuousOn_const.add continuousOn_id).mul hcont''_neg
    exact hfun.intervalIntegrable_of_Icc (by linarith)
  have hint_pos : IntervalIntegrable
      (fun v : ℝ => (u - v) * g'' v) volume 0 u := by
    have hfun : ContinuousOn (fun v : ℝ => (u - v) * g'' v) (Icc 0 u) :=
      (continuousOn_const.sub continuousOn_id).mul hcont''_pos
    exact hfun.intervalIntegrable_of_Icc hu.le
  let F : ℝ → ℝ := fun v => (u - v) * g' v + g v
  let G : ℝ → ℝ := fun v => (u + v) * g' v - g v
  have hF_deriv : ∀ v ∈ Ioo (0 : ℝ) u, HasDerivAt F ((u - v) * g'' v) v := by
    intro v hv
    have hvmem : v ∈ Ioo (-u) u := ⟨by linarith [hv.1], hv.2⟩
    have h1 : HasDerivAt (fun t : ℝ => u - t) (-1) v := by
      simpa using (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have h2 := h1.mul (hderiv' v hvmem)
    have h3 := hderiv v hvmem
    have htot := h2.add h3
    have hval : (-1) * g' v + (u - v) * g'' v + g' v = (u - v) * g'' v := by ring
    rw [hval] at htot
    exact htot
  have hG_deriv : ∀ v ∈ Ioo (-u) 0, HasDerivAt G ((u + v) * g'' v) v := by
    intro v hv
    have hvmem : v ∈ Ioo (-u) u := ⟨hv.1, by linarith [hv.2]⟩
    have h1 : HasDerivAt (fun t : ℝ => u + t) 1 v := by
      simpa using (hasDerivAt_const v u).add (hasDerivAt_id v)
    have h2 := h1.mul (hderiv' v hvmem)
    have h3 := hderiv v hvmem
    have htot := h2.sub h3
    have hval : 1 * g' v + (u + v) * g'' v - g' v = (u + v) * g'' v := by ring
    rw [hval] at htot
    exact htot
  have hFTC_pos : ∫ v in (0 : ℝ)..u, (u - v) * g'' v = g u - u * g' 0 - g 0 := by
    have hF_cont : ContinuousOn F (Icc 0 u) := by
      have h1 : ContinuousOn (fun v : ℝ => (u - v) * g' v) (Icc 0 u) :=
        (continuousOn_const.sub continuousOn_id).mul hcont'_pos
      exact h1.add hcont_pos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le
      hF_cont hF_deriv hint_pos
    rw [show F u - F 0 = g u - u * g' 0 - g 0 by simp [F]; ring] at hftc
    exact hftc
  have hG_cont : ContinuousOn G (Icc (-u) 0) := by
    have h1 : ContinuousOn (fun v : ℝ => (u + v) * g' v) (Icc (-u) 0) :=
      (continuousOn_const.add continuousOn_id).mul hcont'_neg
    exact h1.sub hcont_neg
  have hFTC_neg : ∫ v in (-u)..(0 : ℝ), (u + v) * g'' v =
      u * g' 0 - g 0 + g (-u) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      hG_cont hG_deriv hint_neg
    rw [show G 0 - G (-u) = u * g' 0 - g 0 + g (-u) by simp [G]] at hftc
    exact hftc
  have hcont_abs_neg : ContinuousOn (fun v : ℝ => (u - |v|) * g'' v) (Icc (-u) 0) := by
    have ha : Continuous (fun v : ℝ => u - |v|) := continuous_const.sub continuous_abs
    exact (ha.continuousOn).mul hcont''_neg
  have hcont_abs_pos : ContinuousOn (fun v : ℝ => (u - |v|) * g'' v) (Icc 0 u) := by
    have ha : Continuous (fun v : ℝ => u - |v|) := continuous_const.sub continuous_abs
    exact (ha.continuousOn).mul hcont''_pos
  have hint_abs_neg : IntervalIntegrable (fun v : ℝ => (u - |v|) * g'' v)
      volume (-u) 0 :=
    hcont_abs_neg.intervalIntegrable_of_Icc (by linarith)
  have hint_abs_pos : IntervalIntegrable (fun v : ℝ => (u - |v|) * g'' v)
      volume 0 u :=
    hcont_abs_pos.intervalIntegrable_of_Icc hu.le
  have hcongr_neg : ∫ v in (-u)..(0 : ℝ), (u - |v|) * g'' v =
      ∫ v in (-u)..(0 : ℝ), (u + v) * g'' v := by
    refine intervalIntegral.integral_congr ?_
    intro v hv
    have hvle : v ≤ 0 := by
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact hv.2
    dsimp only
    rw [abs_of_nonpos hvle]
    ring
  have hcongr_pos : ∫ v in (0 : ℝ)..u, (u - |v|) * g'' v =
      ∫ v in (0 : ℝ)..u, (u - v) * g'' v := by
    refine intervalIntegral.integral_congr ?_
    intro v hv
    have hv0 : 0 ≤ v := by
      rw [Set.uIcc_of_le hu.le] at hv
      exact hv.1
    dsimp only
    rw [abs_of_nonneg hv0]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_abs_neg hint_abs_pos
  calc
    g 0 - (1 / 2) * g (-u) - (1 / 2) * g u
        = -(1 / 2) * (g u + g (-u) - 2 * g 0) := by ring
    _ = -(1 / 2) * ((u * g' 0 - g 0 + g (-u)) +
          (g u - u * g' 0 - g 0)) := by ring
    _ = -(1 / 2) * ((∫ v in (-u)..(0 : ℝ), (u + v) * g'' v) +
          (∫ v in (0 : ℝ)..u, (u - v) * g'' v)) := by
          rw [hFTC_neg, hFTC_pos]
    _ = -(1 / 2) * ((∫ v in (-u)..(0 : ℝ), (u - |v|) * g'' v) +
          (∫ v in (0 : ℝ)..u, (u - |v|) * g'' v)) := by
          rw [hcongr_neg, hcongr_pos]
    _ = -(1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v := by
          rw [hsplit]

/-- Absolute version of the weighted scalar identity. -/
lemma centeredDelta_scalar_second_bound {g g' g'' : ℝ → ℝ} {u M : ℝ}
    (hu : 0 < u)
    (hcont : ContinuousOn g (Icc (-u) u))
    (hderiv : ∀ x ∈ Ioo (-u) u, HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Icc (-u) u))
    (hderiv' : ∀ x ∈ Ioo (-u) u, HasDerivAt g' (g'' x) x)
    (hcont'' : ContinuousOn g'' (Icc (-u) u))
    (hbound : ∀ x ∈ Icc (-u) u, |g'' x| ≤ M) :
    |g 0 - (1 / 2) * g (-u) - (1 / 2) * g u| ≤ M * u ^ 2 / 2 := by
  have hM0 : 0 ≤ M := by
    have h0 := hbound 0 ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans h0
  have hEq := centeredDelta_scalar_second_eq_integral hu hcont hderiv hcont' hderiv' hcont''
  have hweight_cont : Continuous (fun v : ℝ => u - |v|) :=
    continuous_const.sub continuous_abs
  have hcont_abs : ContinuousOn (fun v : ℝ => u - |v|) (Icc (-u) u) :=
    hweight_cont.continuousOn
  have hint_abs : IntervalIntegrable (fun v : ℝ => |(u - |v|) * g'' v|)
      volume (-u) u := by
    have hf : ContinuousOn (fun v : ℝ => |(u - |v|) * g'' v|) (Icc (-u) u) :=
      (hweight_cont.continuousOn.mul hcont'').abs
    exact hf.intervalIntegrable_of_Icc (by linarith)
  have hint_weight_abs : IntervalIntegrable (fun v : ℝ => (u - |v|) * M)
      volume (-u) u := by
    have hf : ContinuousOn (fun v : ℝ => (u - |v|) * M) (Icc (-u) u) :=
      hweight_cont.continuousOn.mul continuousOn_const
    exact hf.intervalIntegrable_of_Icc (by linarith)
  have hweight_nonneg : ∀ v ∈ Icc (-u) u, 0 ≤ u - |v| := by
    intro v hv
    have hvabs : |v| ≤ u := abs_le.mpr hv
    linarith
  have hint_bound : ∀ v ∈ Icc (-u) u, |(u - |v|) * g'' v| ≤ (u - |v|) * M := by
    intro v hv
    rw [abs_mul, abs_of_nonneg (hweight_nonneg v hv)]
    exact mul_le_mul_of_nonneg_left (hbound v hv) (hweight_nonneg v hv)
  have hint_le : ∫ v in (-u)..u, |(u - |v|) * g'' v| ≤
      ∫ v in (-u)..u, (u - |v|) * M :=
    intervalIntegral.integral_mono_on (by linarith) hint_abs hint_weight_abs hint_bound
  have hweight_integral : ∫ v in (-u)..u, (u - |v|) = u ^ 2 := by
    have hneg : ContinuousOn (fun v : ℝ => u + v) (Icc (-u) 0) :=
      ((continuous_const.add continuous_id).continuousOn).mono (by intro x hx; exact hx)
    have hpos : ContinuousOn (fun v : ℝ => u - v) (Icc 0 u) :=
      ((continuous_const.sub continuous_id).continuousOn).mono (by intro x hx; exact hx)
    have hi_neg : IntervalIntegrable (fun v : ℝ => u + v) volume (-u) 0 :=
      hneg.intervalIntegrable_of_Icc (by linarith)
    have hi_pos : IntervalIntegrable (fun v : ℝ => u - v) volume 0 u :=
      hpos.intervalIntegrable_of_Icc hu.le
    have hi_abs_neg : IntervalIntegrable (fun v : ℝ => u - |v|) volume (-u) 0 :=
      (hweight_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hi_abs_pos : IntervalIntegrable (fun v : ℝ => u - |v|) volume 0 u :=
      (hweight_cont.continuousOn).intervalIntegrable_of_Icc hu.le
    have hc_neg : ∫ v in (-u)..(0 : ℝ), (u - |v|) = ∫ v in (-u)..(0 : ℝ), (u + v) := by
      refine intervalIntegral.integral_congr ?_
      intro v hv
      have hvle : v ≤ 0 := by
        rw [Set.uIcc_of_le (by linarith)] at hv
        exact hv.2
      dsimp only
      rw [abs_of_nonpos hvle]
      ring
    have hc_pos : ∫ v in (0 : ℝ)..u, (u - |v|) = ∫ v in (0 : ℝ)..u, (u - v) := by
      refine intervalIntegral.integral_congr ?_
      intro v hv
      have hv0 : 0 ≤ v := by
        rw [Set.uIcc_of_le hu.le] at hv
        exact hv.1
      dsimp only
      rw [abs_of_nonneg hv0]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_abs_neg hi_abs_pos
    have hneg_eval : ∫ v in (-u)..(0 : ℝ), (u + v) = u ^ 2 / 2 := by
      have hi_id : IntervalIntegrable (fun v : ℝ => v) volume (-u) 0 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => u) (g := fun v : ℝ => v)
        intervalIntegrable_const hi_id]
      simp [intervalIntegral.integral_const, integral_id]
      ring
    have hpos_eval : ∫ v in (0 : ℝ)..u, (u - v) = u ^ 2 / 2 := by
      have hconst : IntervalIntegrable (fun _ : ℝ => u) volume 0 u := intervalIntegrable_const
      have hi_id : IntervalIntegrable (fun v : ℝ => v) volume 0 u :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => u) (g := fun v : ℝ => v)
        hconst hi_id]
      simp [intervalIntegral.integral_const, integral_id]
      ring
    calc
      ∫ v in (-u)..u, (u - |v|)
          = (∫ v in (-u)..(0 : ℝ), (u - |v|)) + (∫ v in (0 : ℝ)..u, (u - |v|)) := hsplit.symm
      _ = (∫ v in (-u)..(0 : ℝ), (u + v)) + (∫ v in (0 : ℝ)..u, (u - v)) := by
            rw [hc_neg, hc_pos]
      _ = u ^ 2 / 2 + u ^ 2 / 2 := by rw [hneg_eval, hpos_eval]
      _ = u ^ 2 := by ring
  have hint_const : ∫ v in (-u)..u, (u - |v|) * M = (u ^ 2) * M := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
  have hint_norm : |∫ v in (-u)..u, (u - |v|) * g'' v| ≤ (u ^ 2) * M := by
    calc
      |∫ v in (-u)..u, (u - |v|) * g'' v|
          ≤ ∫ v in (-u)..u, |(u - |v|) * g'' v| := by
              simpa [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm
                  (f := fun v : ℝ => (u - |v|) * g'' v) (a := -u) (b := u)
                  (μ := volume) (by linarith)
      _ ≤ ∫ v in (-u)..u, (u - |v|) * M := hint_le
      _ = u ^ 2 * M := hint_const
  rw [hEq]
  calc
    |- (1 / 2) * ∫ v in (-u)..u, (u - |v|) * g'' v|
        = (1 / 2) * |∫ v in (-u)..u, (u - |v|) * g'' v| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2) * (u ^ 2 * M) := by gcongr
    _ = M * u ^ 2 / 2 := by ring

noncomputable def cdiffWeight (j : Fin 3) : ℝ :=
  if j = 0 then -(1 / 2) else if j = 1 then 1 else -(1 / 2)

noncomputable def cdiffStep (j : Fin 3) : ℝ :=
  if j = 0 then -(1 / 2) else if j = 1 then 0 else (1 / 2)

@[simp] lemma cdiffWeight_zero : cdiffWeight 0 = -(1 / 2) := by simp [cdiffWeight]
@[simp] lemma cdiffWeight_one : cdiffWeight 1 = 1 := by simp [cdiffWeight]
@[simp] lemma cdiffWeight_two : cdiffWeight 2 = -(1 / 2) := by simp [cdiffWeight]
@[simp] lemma cdiffStep_zero : cdiffStep 0 = -(1 / 2) := by simp [cdiffStep]
@[simp] lemma cdiffStep_one : cdiffStep 1 = 0 := by simp [cdiffStep]
@[simp] lemma cdiffStep_two : cdiffStep 2 = (1 / 2) := by simp [cdiffStep]

lemma centeredDelta_eq_sum_three {d : ℕ} (l : Fin d) (h : ℝ) (g : E d → ℝ) (y : E d) :
    centeredDelta d l h g y =
      ∑ j : Fin 3, cdiffWeight j * g (y + (cdiffStep j * h) • coord d l) := by
  rw [Fin.sum_univ_three]
  simp only [cdiffWeight_zero, cdiffWeight_one, cdiffWeight_two,
    cdiffStep_zero, cdiffStep_one, cdiffStep_two, zero_mul, zero_smul]
  unfold centeredDelta
  have hminus : y + (-(1 / 2) * h) • coord d l = y - (h / 2) • coord d l := by
    rw [show -(1 / 2) * h = -(h / 2) by ring]
    module
  have hplus : y + ((1 / 2) * h) • coord d l = y + (h / 2) • coord d l := by
    rw [show (1 / 2) * h = h / 2 by ring]
  rw [hminus, hplus]
  ring_nf
  ac_rfl

lemma centeredDelta_comm {d : ℕ} {k l : Fin d} (hkl : k ≠ l) (hk hl : ℝ)
    (g : E d → ℝ) (y : E d) :
    centeredDelta d k hk (fun z => centeredDelta d l hl g z) y =
      centeredDelta d l hl (fun z => centeredDelta d k hk g z) y := by
  simp_rw [centeredDelta_eq_sum_three]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have hpt : y + (cdiffStep j * hk) • coord d k + (cdiffStep i * hl) • coord d l =
      y + (cdiffStep i * hl) • coord d l + (cdiffStep j * hk) • coord d k := by
    abel
  rw [hpt]
  ring

noncomputable def deltaList {d : ℕ} (h : Fin d → ℝ) :
    List (Fin d) → (E d → ℝ) → (E d → ℝ)
  | [], g => g
  | k :: ks, g => fun y => centeredDelta d k (h k) (deltaList h ks g) y

@[simp] lemma deltaList_nil {d : ℕ} (h : Fin d → ℝ) (g : E d → ℝ) :
    deltaList h [] g = g := rfl

@[simp] lemma deltaList_cons {d : ℕ} (h : Fin d → ℝ) (k : Fin d) (ks : List (Fin d))
    (g : E d → ℝ) (y : E d) :
    deltaList h (k :: ks) g y =
      centeredDelta d k (h k) (deltaList h ks g) y := rfl

lemma deltaList_append {d : ℕ} (h : Fin d → ℝ) (L₁ L₂ : List (Fin d)) (g : E d → ℝ) :
    deltaList h (L₁ ++ L₂) g = deltaList h L₁ (deltaList h L₂ g) := by
  induction L₁ with
  | nil => rfl
  | cons k ks ih =>
      funext y
      simp only [List.cons_append, deltaList_cons, ih]

lemma deltaList_swap {d : ℕ} (h : Fin d → ℝ) {k l : Fin d} (hkl : k ≠ l)
    (L₁ L₂ : List (Fin d)) (g : E d → ℝ) :
    deltaList h (L₁ ++ k :: l :: L₂) g = deltaList h (L₁ ++ l :: k :: L₂) g := by
  induction L₁ with
  | nil =>
      funext y
      change centeredDelta d k (h k) (fun z => centeredDelta d l (h l) (deltaList h L₂ g) z) y =
        centeredDelta d l (h l) (fun z => centeredDelta d k (h k) (deltaList h L₂ g) z) y
      exact centeredDelta_comm (d := _) hkl (h k) (h l) (deltaList h L₂ g) y
  | cons a as ih =>
      funext y
      change centeredDelta d a (h a) (deltaList h (as ++ k :: l :: L₂) g) y =
        centeredDelta d a (h a) (deltaList h (as ++ l :: k :: L₂) g) y
      rw [ih]

lemma deltaList_perm {d : ℕ} (h : Fin d → ℝ) {L₁ L₂ : List (Fin d)} (hp : L₁.Perm L₂)
    (g : E d → ℝ) : deltaList h L₁ g = deltaList h L₂ g := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
      funext y
      change centeredDelta d x (h x) (deltaList h _ g) y =
        centeredDelta d x (h x) (deltaList h _ g) y
      rw [ih]
  | swap x y l =>
      by_cases hxy : x = y
      · subst y
        rfl
      · funext z
        change centeredDelta d y (h y) (fun w => centeredDelta d x (h x) (deltaList h l g) w) z =
          centeredDelta d x (h x) (fun w => centeredDelta d y (h y) (deltaList h l g) w) z
        exact centeredDelta_comm (d := _) (fun hyx => hxy hyx.symm) (h y) (h x) (deltaList h l g) z
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂


@[simp] lemma partialDerivWithin_empty {d : ℕ} (f : E d → ℝ) (x : E d) :
    partialDerivWithin (Fin.elim0 : Fin 0 → Fin d) f x = f x := by
  simp [partialDerivWithin]

/-- The derivative direction word associated with a list of coordinates. -/
noncomputable def wordOfList {d : ℕ} (L : List (Fin d)) : Fin L.length → Fin d :=
  L.get

lemma wordOfList_cons {d : ℕ} (k : Fin d) (L : List (Fin d)) :
    wordOfList (k :: L) = Fin.cons k (wordOfList L) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [wordOfList]
  · intro j
    simp [wordOfList, Fin.cons, List.get_cons_succ]

lemma continuousOn_centeredDelta_translate {d : ℕ} {g : E d → ℝ} {H : Fin d → ℝ}
    {l : Fin d} (hH : ∀ k : Fin d, 0 ≤ H k) (hg : ContinuousOn g (cube d)) :
    ContinuousOn (fun y => centeredDelta d l (H l) g y)
      {y | y ∈ cube d ∧ H l / 2 ≤ y.ofLp l ∧ y.ofLp l ≤ 1 - H l / 2} := by
  have hEq : (fun y => centeredDelta d l (H l) g y) =
      fun y => ∑ j : Fin 3, cdiffWeight j * g (y + (cdiffStep j * H l) • coord d l) := by
    funext y
    rw [centeredDelta_eq_sum_three]
  rw [hEq]
  refine continuousOn_finset_sum Finset.univ ?_
  intro j _
  refine (continuousOn_const.mul ?_)
  refine hg.comp (continuous_id'.continuousOn.add continuous_const.continuousOn) ?_
  intro y hy
  have hstep : |cdiffStep j * H l| ≤ H l / 2 := by
    have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
      fin_cases j <;> norm_num [cdiffStep]
    rw [abs_mul, abs_of_nonneg (hH l)]
    calc
      |cdiffStep j| * H l ≤ (1 / 2) * H l :=
        mul_le_mul_of_nonneg_right h1 (hH l)
      _ = H l / 2 := by ring
  exact ray_mem_cube_abs hy.1 hy.2.1 hy.2.2 hstep

lemma continuousOn_deltaList {d : ℕ} {g : E d → ℝ} {H : Fin d → ℝ}
    (hH : ∀ k : Fin d, 0 ≤ H k) (hg : ContinuousOn g (cube d)) :
    ∀ (L : List (Fin d)), L.Nodup →
      ContinuousOn (fun x => deltaList H L g x)
        {x | x ∈ cube d ∧ ∀ a ∈ L, H a / 2 ≤ x.ofLp a ∧ x.ofLp a ≤ 1 - H a / 2} := by
  intro L
  induction L with
  | nil =>
      intro _
      have hsub : {x | x ∈ cube d ∧ ∀ a ∈ ([] : List (Fin d)),
          H a / 2 ≤ x.ofLp a ∧ x.ofLp a ≤ 1 - H a / 2} ⊆ cube d := by
        intro x hx; exact hx.1
      simpa [deltaList] using hg.mono hsub
  | cons a L ih =>
      intro hnodup
      rw [List.nodup_cons] at hnodup
      have haL : a ∉ L := hnodup.1
      have hLnodup : L.Nodup := hnodup.2
      have hEq : (fun x => deltaList H (a :: L) g x) =
          fun x => ∑ j : Fin 3,
            cdiffWeight j * deltaList H L g (x + (cdiffStep j * H a) • coord d a) := by
        funext x
        change centeredDelta d a (H a) (deltaList H L g) x = _
        rw [centeredDelta_eq_sum_three]
      rw [hEq]
      refine continuousOn_finset_sum Finset.univ ?_
      intro j _
      refine continuousOn_const.mul ?_
      refine (ih hLnodup).comp (continuous_id'.continuousOn.add continuous_const.continuousOn) ?_
      intro x hx
      have hshift_cube : x + (cdiffStep j * H a) • coord d a ∈ cube d := by
        have hstep : |cdiffStep j * H a| ≤ H a / 2 := by
          have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
            fin_cases j <;> norm_num [cdiffStep]
          rw [abs_mul, abs_of_nonneg (hH a)]
          calc
            |cdiffStep j| * H a ≤ (1 / 2) * H a :=
              mul_le_mul_of_nonneg_right h1 (hH a)
            _ = H a / 2 := by ring
        exact ray_mem_cube_abs hx.1 (hx.2 a (by simp)).1 (hx.2 a (by simp)).2 hstep
      refine ⟨hshift_cube, ?_⟩
      intro b hb
      have hba : b ≠ a := by
        intro h
        subst h
        exact haL hb
      have hval : (x + (cdiffStep j * H a) • coord d a).ofLp b = x.ofLp b := by
        rw [rayPlus_apply, if_neg hba, add_zero]
      rw [hval]
      exact hx.2 b (by simp [hb])


lemma deltaList_ray_hasDerivAt {d u : ℕ} {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) {m : ℕ} (hm : m < u)
    (w : Fin m → Fin d) (H : Fin d → ℝ)
    (hHpos : ∀ k : Fin d, 0 < H k) (hHle : ∀ k : Fin d, H k ≤ 1) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ (k : Fin d), k ∉ L → ∀ (y : E d),
      y ∈ cube d →
      (∀ a ∈ k :: L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      ∀ {t : ℝ}, |t| < H k / 2 →
      HasDerivAt
        (fun s => deltaList H L (fun z => partialDerivWithin w f z) (y + s • coord d k))
        (deltaList H L (fun z => partialDerivWithin (Fin.cons k w) f z)
          (y + t • coord d k)) t := by
  intro L
  induction L with
  | nil =>
      intro _ k _ y hycube hymar t ht
      simpa [deltaList] using
        (partialDerivWithin_ray_hasDerivAt hf hm w hycube (hHpos k)
          (hymar k (by simp)).1 (hymar k (by simp)).2 ht)
  | cons a L ih =>
      intro hLnodup k hkL y hycube hymar t ht
      have hLnodup' : L.Nodup := (List.nodup_cons.mp hLnodup).2
      have haL : a ∉ L := (List.nodup_cons.mp hLnodup).1
      have hknot : k ∉ a :: L := hkL
      have hka : k ≠ a := by
        intro h
        subst h
        exact hknot (by simp)
      have hstep : |cdiffStep (0 : Fin 3) * H a| ≤ H a / 2 := by
        have h1 : |cdiffStep (0 : Fin 3)| ≤ (1 / 2 : ℝ) := by
          norm_num [cdiffStep]
        rw [abs_mul, abs_of_nonneg (hHpos a).le]
        calc
          |cdiffStep (0 : Fin 3)| * H a ≤ (1 / 2) * H a :=
            mul_le_mul_of_nonneg_right h1 (hHpos a).le
          _ = H a / 2 := by ring
      let z : Fin 3 → E d := fun j => y + (cdiffStep j * H a) • coord d a
      have hstep_j : ∀ j : Fin 3, |cdiffStep j * H a| ≤ H a / 2 := by
        intro j
        have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
          fin_cases j <;> norm_num [cdiffStep]
        rw [abs_mul, abs_of_nonneg (hHpos a).le]
        calc
          |cdiffStep j| * H a ≤ (1 / 2) * H a :=
            mul_le_mul_of_nonneg_right h1 (hHpos a).le
          _ = H a / 2 := by ring
      have hzc : ∀ j : Fin 3, z j ∈ cube d := by
        intro j
        dsimp [z]
        exact ray_mem_cube_abs hycube (hymar a (by simp)).1 (hymar a (by simp)).2 (hstep_j j)
      have hzm : ∀ j : Fin 3, ∀ c ∈ k :: L,
          H c / 2 ≤ (z j).ofLp c ∧ (z j).ofLp c ≤ 1 - H c / 2 := by
        intro j c hc
        have hca : c ≠ a := by
          intro h
          subst h
          rcases List.mem_cons.mp hc with hck | hcL
          · exact hknot (by simp [hck])
          · exact haL hcL
        have hval : (z j).ofLp c = y.ofLp c := by
          dsimp [z]
          simp [coord_apply, hca]
        rw [hval]
        rcases List.mem_cons.mp hc with hck | hcL
        · rw [hck]
          exact hymar k (by simp)
        · exact hymar c (List.mem_cons_of_mem k (List.mem_cons_of_mem a hcL))
      have hterm : ∀ j : Fin 3,
          HasDerivAt
            (fun s : ℝ => deltaList H L (fun z' => partialDerivWithin w f z')
              (z j + s • coord d k))
            (deltaList H L (fun z' => partialDerivWithin (Fin.cons k w) f z')
              (z j + t • coord d k)) t := by
        intro j
        have hkL' : k ∉ L := by
          intro h
          exact hkL (List.mem_cons_of_mem a h)
        exact ih hLnodup' k hkL' (z j) (hzc j) (hzm j) ht
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ j : Fin 3,
            cdiffWeight j * deltaList H L (fun z' => partialDerivWithin w f z')
              (z j + s • coord d k))
          (∑ j : Fin 3,
            cdiffWeight j * deltaList H L (fun z' => partialDerivWithin (Fin.cons k w) f z')
              (z j + t • coord d k)) t := by
        let A : Fin 3 → ℝ → ℝ := fun j s =>
          cdiffWeight j * deltaList H L (fun z' => partialDerivWithin w f z')
            (z j + s • coord d k)
        let A' : Fin 3 → ℝ := fun j =>
          cdiffWeight j * deltaList H L (fun z' => partialDerivWithin (Fin.cons k w) f z')
            (z j + t • coord d k)
        have hsum' : HasDerivAt (fun s : ℝ => ∑ j : Fin 3, A j s) (∑ j : Fin 3, A' j) t := by
          exact HasDerivAt.sum (u := Finset.univ) (A := A) (A' := A') (by
            intro j _
            simpa [A, A'] using (hterm j).const_mul (cdiffWeight j))
        simpa [A, A'] using hsum'
      have hleft : (fun s : ℝ => deltaList H (a :: L) (fun z' => partialDerivWithin w f z')
            (y + s • coord d k)) =
          fun s : ℝ => ∑ j : Fin 3,
            cdiffWeight j * deltaList H L (fun z' => partialDerivWithin w f z')
              (z j + s • coord d k) := by
        funext s
        change centeredDelta d a (H a)
            (deltaList H L (fun z' => partialDerivWithin w f z')) (y + s • coord d k) = _
        rw [centeredDelta_eq_sum_three]
        refine Finset.sum_congr rfl ?_
        intro j _
        congr 1
        have hpt : y + s • coord d k + (cdiffStep j * H a) • coord d a =
            z j + s • coord d k := by
          dsimp [z]
          abel
        rw [hpt]
      have hright : deltaList H (a :: L)
            (fun z' => partialDerivWithin (Fin.cons k w) f z') (y + t • coord d k) =
          ∑ j : Fin 3,
            cdiffWeight j * deltaList H L (fun z' => partialDerivWithin (Fin.cons k w) f z')
              (z j + t • coord d k) := by
        change centeredDelta d a (H a)
            (deltaList H L (fun z' => partialDerivWithin (Fin.cons k w) f z'))
            (y + t • coord d k) = _
        rw [centeredDelta_eq_sum_three]
        refine Finset.sum_congr rfl ?_
        intro j _
        congr 1
        have hpt : y + t • coord d k + (cdiffStep j * H a) • coord d a =
            z j + t • coord d k := by
          dsimp [z]
          abel
        rw [hpt]
      rw [hleft, hright]
      exact hsum


lemma abs_cdiffStep_mul_le_half (j : Fin 3) {h : ℝ} (hh : 0 ≤ h) :
    |cdiffStep j * h| ≤ h / 2 := by
  have h1 : |cdiffStep j| ≤ (1 / 2 : ℝ) := by
    fin_cases j <;> norm_num [cdiffStep]
  rw [abs_mul, abs_of_nonneg hh]
  calc
    |cdiffStep j| * h ≤ (1 / 2) * h := mul_le_mul_of_nonneg_right h1 hh
    _ = h / 2 := by ring

lemma sum_abs_cdiffWeight : (∑ j : Fin 3, |cdiffWeight j|) = 2 := by
  rw [Fin.sum_univ_three]
  simp [cdiffWeight_zero, cdiffWeight_one, cdiffWeight_two]
  norm_num

lemma nat_le_holderOrder_of_lt {s : ℝ} {m : ℕ} (hm : (m : ℝ) < s) :
    m ≤ holderOrder s := by
  have hltceil : m < Nat.ceil s := Nat.lt_ceil.mpr hm
  dsimp [holderOrder]
  omega

lemma abs_deltaList_le_two_pow {d : ℕ} {H : Fin d → ℝ} {g : E d → ℝ} {M : ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {L : List (Fin d)} (hLnodup : L.Nodup) {y : E d}
    (hg : ∀ z ∈ cube d, |g z| ≤ M) (hycube : y ∈ cube d)
    (hymar : ∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) :
    |deltaList H L g y| ≤ (2 : ℝ) ^ L.length * M := by
  induction L generalizing y with
  | nil =>
      simpa [deltaList] using hg y hycube
  | cons a L ih =>
      have hL' := (List.nodup_cons.mp hLnodup).2
      have haL := (List.nodup_cons.mp hLnodup).1
      have hstep_shift : ∀ j : Fin 3,
          y + (cdiffStep j * H a) • coord d a ∈ cube d ∧
          (∀ b ∈ L, H b / 2 ≤
              (y + (cdiffStep j * H a) • coord d a).ofLp b ∧
            (y + (cdiffStep j * H a) • coord d a).ofLp b ≤ 1 - H b / 2) := by
        intro j
        have hstep := abs_cdiffStep_mul_le_half j (hHpos a).le
        refine ⟨ray_mem_cube_abs hycube (hymar a (by simp)).1 (hymar a (by simp)).2 hstep, ?_⟩
        intro b hb
        have hba : b ≠ a := by
          intro h
          subst h
          exact haL hb
        have hval : (y + (cdiffStep j * H a) • coord d a).ofLp b = y.ofLp b := by
          simp [coord_apply, hba]
        rw [hval]
        exact hymar b (List.mem_cons_of_mem a hb)
      have hbounded : ∀ j : Fin 3,
          |deltaList H L g (y + (cdiffStep j * H a) • coord d a)| ≤
            (2 : ℝ) ^ L.length * M := by
        intro j
        exact ih hL' (hstep_shift j).1 (by
          intro b hb
          exact (hstep_shift j).2 b hb)
      rw [deltaList_cons, centeredDelta_eq_sum_three]
      calc
        |∑ j : Fin 3, cdiffWeight j *
            deltaList H L g (y + (cdiffStep j * H a) • coord d a)|
            ≤ ∑ j : Fin 3, |cdiffWeight j *
                deltaList H L g (y + (cdiffStep j * H a) • coord d a)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 3, |cdiffWeight j| * ((2 : ℝ) ^ L.length * M) := by
              refine Finset.sum_le_sum ?_
              intro j _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hbounded j) (abs_nonneg _)
        _ = (∑ j : Fin 3, |cdiffWeight j|) * ((2 : ℝ) ^ L.length * M) := by
              rw [Finset.sum_mul]
        _ = 2 * ((2 : ℝ) ^ L.length * M) := by
              rw [sum_abs_cdiffWeight]
        _ = (2 : ℝ) ^ (L.length + 1) * M := by
              rw [pow_succ]
              ring

lemma abs_deltaList_le_two_pow_margin {d : ℕ} {H : Fin d → ℝ} {g : E d → ℝ} {M : ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {L : List (Fin d)} (hLnodup : L.Nodup)
    {ell : Fin d} (hell : ell ∉ L) {y : E d}
    (hg : ∀ z ∈ cube d,
      H ell / 2 ≤ z.ofLp ell → z.ofLp ell ≤ 1 - H ell / 2 → |g z| ≤ M)
    (hycube : y ∈ cube d)
    (hymarL : ∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2)
    (hymarEll : H ell / 2 ≤ y.ofLp ell ∧ y.ofLp ell ≤ 1 - H ell / 2) :
    |deltaList H L g y| ≤ (2 : ℝ) ^ L.length * M := by
  induction L generalizing y with
  | nil =>
      simpa [deltaList] using hg y hycube hymarEll.1 hymarEll.2
  | cons a L ih =>
      have hL' := (List.nodup_cons.mp hLnodup).2
      have haL := (List.nodup_cons.mp hLnodup).1
      have ha_ne_ell : a ≠ ell := by
        intro h
        apply hell
        simp [h]
      have hstep_shift : ∀ j : Fin 3,
          y + (cdiffStep j * H a) • coord d a ∈ cube d ∧
          (∀ b ∈ L, H b / 2 ≤
              (y + (cdiffStep j * H a) • coord d a).ofLp b ∧
            (y + (cdiffStep j * H a) • coord d a).ofLp b ≤ 1 - H b / 2) ∧
          (H ell / 2 ≤ (y + (cdiffStep j * H a) • coord d a).ofLp ell ∧
            (y + (cdiffStep j * H a) • coord d a).ofLp ell ≤ 1 - H ell / 2) := by
        intro j
        have hstep := abs_cdiffStep_mul_le_half j (hHpos a).le
        have hshift_cube := ray_mem_cube_abs hycube (hymarL a (by simp)).1
          (hymarL a (by simp)).2 hstep
        refine ⟨hshift_cube, ?_, ?_⟩
        · intro b hb
          have hba : b ≠ a := by
            intro h
            subst h
            exact haL hb
          have hval : (y + (cdiffStep j * H a) • coord d a).ofLp b = y.ofLp b := by
            simp [coord_apply, hba]
          rw [hval]
          exact hymarL b (List.mem_cons_of_mem a hb)
        · have hval : (y + (cdiffStep j * H a) • coord d a).ofLp ell = y.ofLp ell := by
            simp [coord_apply, Ne.symm ha_ne_ell]
          rw [hval]
          exact hymarEll
      have hbounded : ∀ j : Fin 3,
          |deltaList H L g (y + (cdiffStep j * H a) • coord d a)| ≤
            (2 : ℝ) ^ L.length * M := by
        intro j
        have hell' : ell ∉ L := by
          intro h
          exact hell (List.mem_cons_of_mem a h)
        exact ih hL' hell' (hstep_shift j).1
          (by intro b hb; exact (hstep_shift j).2.1 b hb)
          (hstep_shift j).2.2
      rw [deltaList_cons, centeredDelta_eq_sum_three]
      calc
        |∑ j : Fin 3, cdiffWeight j *
            deltaList H L g (y + (cdiffStep j * H a) • coord d a)|
            ≤ ∑ j : Fin 3, |cdiffWeight j *
                deltaList H L g (y + (cdiffStep j * H a) • coord d a)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 3, |cdiffWeight j| * ((2 : ℝ) ^ L.length * M) := by
              refine Finset.sum_le_sum ?_
              intro j _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hbounded j) (abs_nonneg _)
        _ = (∑ j : Fin 3, |cdiffWeight j|) * ((2 : ℝ) ^ L.length * M) := by
              rw [Finset.sum_mul]
        _ = 2 * ((2 : ℝ) ^ L.length * M) := by
              rw [sum_abs_cdiffWeight]
        _ = (2 : ℝ) ^ (L.length + 1) * M := by
              rw [pow_succ]
              ring


lemma continuousOn_deltaList_ray {d : ℕ} {g : E d → ℝ} {H : Fin d → ℝ}
    (hHnonneg : ∀ k : Fin d, 0 ≤ H k) (hg : ContinuousOn g (cube d))
    (L : List (Fin d)) (hLnodup : L.Nodup) (k : Fin d) (hkL : k ∉ L)
    (y : E d) (hycube : y ∈ cube d)
    (hymar : ∀ a ∈ k :: L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2)
    {u : ℝ} (hu : u ≤ H k / 2) :
    ContinuousOn (fun t : ℝ => deltaList H L g (y + t • coord d k)) (Icc (-u) u) := by
  have hφ : ContinuousOn (fun t : ℝ => y + t • coord d k) (Icc (-u) u) := by fun_prop
  refine (continuousOn_deltaList hHnonneg hg L hLnodup).comp hφ ?_
  intro t ht
  have htabs : |t| ≤ H k / 2 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hu]
  refine ⟨ray_mem_cube_abs hycube (hymar k (by simp)).1 (hymar k (by simp)).2 htabs, ?_⟩
  intro a ha
  have hak : a ≠ k := by
    intro h
    subst h
    exact hkL ha
  have hval : (y + t • coord d k).ofLp a = y.ofLp a := by
    simp [coord_apply, hak]
  rw [hval]
  exact hymar a (List.mem_cons_of_mem k ha)

lemma centeredDelta_le_ray_second_bound {d : ℕ} {G G' G'' : E d → ℝ}
    {k : Fin d} {H : Fin d → ℝ} {y : E d} {M : ℝ} (hk : 0 < H k)
    (hcont : ContinuousOn (fun t : ℝ => G (y + t • coord d k))
      (Icc (-(H k / 2)) (H k / 2)))
    (hcont' : ContinuousOn (fun t : ℝ => G' (y + t • coord d k))
      (Icc (-(H k / 2)) (H k / 2)))
    (hcont'' : ContinuousOn (fun t : ℝ => G'' (y + t • coord d k))
      (Icc (-(H k / 2)) (H k / 2)))
    (hderiv : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
      HasDerivAt (fun s : ℝ => G (y + s • coord d k)) (G' (y + t • coord d k)) t)
    (hderiv' : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
      HasDerivAt (fun s : ℝ => G' (y + s • coord d k)) (G'' (y + t • coord d k)) t)
    (hbound : ∀ t ∈ Icc (-(H k / 2)) (H k / 2), |G'' (y + t • coord d k)| ≤ M) :
    |centeredDelta d k (H k) G y| ≤ M * (H k) ^ 2 / 8 := by
  let u : ℝ := H k / 2
  let F : ℝ → ℝ := fun t => G (y + t • coord d k)
  let F' : ℝ → ℝ := fun t => G' (y + t • coord d k)
  let F'' : ℝ → ℝ := fun t => G'' (y + t • coord d k)
  have hu : 0 < u := by dsimp [u]; positivity
  have hscalar := centeredDelta_scalar_second_le hu
    (by simpa [F, u] using hcont)
    (by simpa [F, F', u] using hderiv)
    (by simpa [F', u] using hcont')
    (by simpa [F, F', F'', u] using hderiv')
    (by simpa [F'', u] using hcont'')
    (by simpa [F'', u] using hbound)
  have hdelta : centeredDelta d k (H k) G y =
      F 0 - (1 / 2) * F (-u) - (1 / 2) * F u := by
    unfold centeredDelta
    dsimp [F, u]
    have hm : y + (-(H k / 2)) • coord d k = y - (H k / 2) • coord d k := by
      module
    rw [hm]
    simp
  rw [hdelta]
  have hto : M * u ^ 2 / 2 = M * (H k) ^ 2 / 8 := by
    dsimp [u]
    ring
  rw [← hto]
  exact hscalar

lemma deltaList_deriv_bound {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {L : List (Fin d)} (hLnodup : L.Nodup)
    (W : List (Fin d)) (hWs : (W.length : ℝ) < s) {y : E d} (hycube : y ∈ cube d)
    (hymar : ∀ a ∈ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) :
    |deltaList H L (fun z => partialDerivWithin (wordOfList W) f z) y| ≤
      (2 : ℝ) ^ L.length * B := by
  have hmle : W.length ≤ holderOrder s := nat_le_holderOrder_of_lt hWs
  refine abs_deltaList_le_two_pow hHpos hLnodup ?_ hycube hymar
  intro z hz
  exact hf.2.2.1 W.length hmle (wordOfList W) z hz

lemma deltaList_deriv_interior_bound {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) (hHle : ∀ k : Fin d, H k ≤ 1)
    {L₀ : List (Fin d)} (hL₀nodup : L₀.Nodup) {ell : Fin d} (hell : ell ∉ L₀)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (W : List (Fin d)) (hWs : (W.length : ℝ) + q < s) {y : E d}
    (hycube : y ∈ cube d)
    (hymar₀ : ∀ a ∈ L₀, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2)
    (hymarEll : H ell / 2 ≤ y.ofLp ell ∧ y.ofLp ell ≤ 1 - H ell / 2) :
    |deltaList H (L₀ ++ [ell]) (fun z => partialDerivWithin (wordOfList W) f z) y| ≤
      (2 : ℝ) ^ L₀.length * (B * H ell ^ q) := by
  let g : E d → ℝ := fun z => partialDerivWithin (wordOfList W) f z
  have hEq : deltaList H (L₀ ++ [ell]) g y =
      deltaList H L₀ (fun z => centeredDelta d ell (H ell) g z) y := by
    rw [deltaList_append]
    rfl
  rw [hEq]
  refine abs_deltaList_le_two_pow_margin hHpos hL₀nodup hell ?_ hycube hymar₀ hymarEll
  intro z hz hz0 hz1
  have hdelta_bound : |centeredDelta d ell (H ell) g z| ≤ B * H ell ^ q := by
    by_cases hqle : q ≤ 1
    · exact centeredDelta_ge_one hf hs (wordOfList W) (hHpos ell) (hHle ell)
        hz hz0 hz1 hq0 hqle hWs
    · have hqgt : 1 < q := lt_of_not_ge hqle
      exact centeredDelta_gt_one hf hs (wordOfList W) (hHpos ell) (hHle ell)
        hz hz0 hz1 hqgt hq2 hWs
  exact hdelta_bound


lemma deltaList_extreme_bound {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) (hHle : ∀ k : Fin d, H k ≤ 1) :
    ∀ (J₂ : List (Fin d)), J₂.Nodup → ∀ (L : List (Fin d)), L.Nodup →
      (∀ k ∈ J₂, k ∉ L) → ∀ (W : List (Fin d)),
      ((W.length + 2 * J₂.length : ℕ) : ℝ) < s → ∀ {y : E d},
      y ∈ cube d →
      (∀ a ∈ J₂ ++ L, H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      |deltaList H (J₂ ++ L) (fun z => partialDerivWithin (wordOfList W) f z) y| ≤
        (J₂.map (fun k => H k ^ 2 / 8)).prod * (2 : ℝ) ^ L.length * B := by
  intro J₂
  induction J₂ with
  | nil =>
      intro _ L hL _ W hWs y hy hyL
      have hWs' : (W.length : ℝ) < s := by simpa using hWs
      have h := deltaList_deriv_bound hf hs hHpos hL W hWs' hy hyL
      simpa using h
  | cons k J₂' ih =>
      intro hJnodup L hL hdis W hWs y hy hyJ
      have hJ' : J₂'.Nodup := (List.nodup_cons.mp hJnodup).2
      have hkJ2 : k ∉ J₂' := (List.nodup_cons.mp hJnodup).1
      have hkL : k ∉ L := hdis k (by simp)
      have hkdiff : k ∉ J₂' ++ L := by
        intro h
        rcases List.mem_append.mp h with h' | h'
        · exact hkJ2 h'
        · exact hkL h'
      have hdiffnodup : (J₂' ++ L).Nodup := by
        rw [List.nodup_append]
        refine ⟨hJ', hL, ?_⟩
        intro a ha b hb
        intro hab
        subst hab
        exact hdis a (by simp [ha]) hb
      have hW2s : ((W.length + 2 : ℕ) : ℝ) < s := by
        have hnat : W.length + 2 ≤ W.length + 2 * (k :: J₂').length := by
          simp [List.length_cons]
        have hle : ((W.length + 2 : ℕ) : ℝ) ≤
            ((W.length + 2 * (k :: J₂').length : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hW2le : W.length + 2 ≤ holderOrder s := nat_le_holderOrder_of_lt hW2s
      have hymar_k : H k / 2 ≤ y.ofLp k ∧ y.ofLp k ≤ 1 - H k / 2 :=
        hyJ k (by simp)
      have hymar_diff : ∀ a ∈ k :: (J₂' ++ L),
          H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2 := by
        intro a ha
        exact hyJ a (by simpa [List.append_assoc] using ha)
      let D : List (Fin d) → E d → ℝ := fun V z => partialDerivWithin (wordOfList V) f z
      let G : E d → ℝ := fun z => deltaList H (J₂' ++ L) (D W) z
      let G' : E d → ℝ := fun z => deltaList H (J₂' ++ L) (D (k :: W)) z
      let G'' : E d → ℝ := fun z => deltaList H (J₂' ++ L) (D (k :: k :: W)) z
      have hcontW : ContinuousOn (fun z => D W z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by omega) (wordOfList W)
      have hcontW' : ContinuousOn (fun z => D (k :: W) z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by simp [List.length_cons]; omega)
          (wordOfList (k :: W))
      have hcontW'' : ContinuousOn (fun z => D (k :: k :: W) z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by simp [List.length_cons]; omega)
          (wordOfList (k :: k :: W))
      have hcontG : ContinuousOn (fun t : ℝ => G (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW (J₂' ++ L) hdiffnodup
          k hkdiff y hy
          hymar_diff (le_refl _)
      have hcontG' : ContinuousOn (fun t : ℝ => G' (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW' (J₂' ++ L) hdiffnodup
          k hkdiff y hy
          hymar_diff (le_refl _)
      have hcontG'' : ContinuousOn (fun t : ℝ => G'' (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW'' (J₂' ++ L) hdiffnodup
          k hkdiff y hy
          hymar_diff (le_refl _)
      have hderivG : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
          HasDerivAt (fun s : ℝ => G (y + s • coord d k))
            (G' (y + t • coord d k)) t := by
        intro t ht
        have htabs : |t| < H k / 2 := by
          rw [abs_lt]
          exact ⟨ht.1, ht.2⟩
        have hray := deltaList_ray_hasDerivAt hf.2.1 (by omega : W.length < holderOrder s)
          (wordOfList W) H hHpos hHle (J₂' ++ L) hdiffnodup k hkdiff y hy hymar_diff htabs
        simpa [G, G', D, wordOfList_cons] using hray
      have hderivG' : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
          HasDerivAt (fun s : ℝ => G' (y + s • coord d k))
            (G'' (y + t • coord d k)) t := by
        intro t ht
        have htabs : |t| < H k / 2 := by
          rw [abs_lt]
          exact ⟨ht.1, ht.2⟩
        have hray := deltaList_ray_hasDerivAt hf.2.1
          (by simp [List.length_cons]; omega : (k :: W).length < holderOrder s)
          (wordOfList (k :: W)) H hHpos hHle (J₂' ++ L) hdiffnodup k hkdiff y hy
          hymar_diff htabs
        simpa [G', G'', D, wordOfList_cons] using hray
      have hdis' : ∀ a ∈ J₂', a ∉ L := by
        intro a ha
        exact hdis a (by simp [ha])
      have hWs' : (((k :: k :: W).length + 2 * J₂'.length : ℕ) : ℝ) < s := by
        have hEq : (k :: k :: W).length + 2 * J₂'.length =
            W.length + 2 * (k :: J₂').length := by
          simp [List.length_cons]
          omega
        rw [hEq]
        exact hWs
      have hboundG'' : ∀ t ∈ Icc (-(H k / 2)) (H k / 2),
          |G'' (y + t • coord d k)| ≤
            (J₂'.map (fun k => H k ^ 2 / 8)).prod * (2 : ℝ) ^ L.length * B := by
        intro t ht
        have htabs : |t| ≤ H k / 2 := by
          rw [abs_le]
          exact ⟨ht.1, ht.2⟩
        have hyt_cube : y + t • coord d k ∈ cube d :=
          ray_mem_cube_abs hy hymar_k.1 hymar_k.2 htabs
        have hyt_mar : ∀ a ∈ J₂' ++ L,
            H a / 2 ≤ (y + t • coord d k).ofLp a ∧
            (y + t • coord d k).ofLp a ≤ 1 - H a / 2 := by
          intro a ha
          have hak : a ≠ k := by
            intro h
            subst a
            rcases List.mem_append.mp ha with h' | h'
            · exact hkJ2 h'
            · exact hkL h'
          have hval : (y + t • coord d k).ofLp a = y.ofLp a := by
            simp [coord_apply, hak]
          rw [hval]
          exact hyJ a (by rw [List.cons_append]; exact List.mem_cons_of_mem k ha)
        have hIH := ih hJ' L hL hdis' (k :: k :: W) hWs' hyt_cube hyt_mar
        simpa [G'', D] using hIH
      have hsecond := centeredDelta_le_ray_second_bound (hHpos k) hcontG hcontG' hcontG''
        hderivG hderivG' hboundG''
      change |centeredDelta d k (H k) G y| ≤
        ((k :: J₂').map (fun k => H k ^ 2 / 8)).prod * (2 : ℝ) ^ L.length * B
      have hsecond' : |centeredDelta d k (H k) G y| ≤
          ((H k ^ 2 / 8) * (J₂'.map (fun k => H k ^ 2 / 8)).prod) *
            (2 : ℝ) ^ L.length * B := by
        calc
          |centeredDelta d k (H k) G y|
              ≤ ((J₂'.map (fun k => H k ^ 2 / 8)).prod * (2 : ℝ) ^ L.length * B) *
                  (H k) ^ 2 / 8 := hsecond
          _ = ((H k ^ 2 / 8) * (J₂'.map (fun k => H k ^ 2 / 8)).prod) *
                (2 : ℝ) ^ L.length * B := by ring
      simpa [List.map_cons, List.prod_cons] using hsecond'


lemma deltaList_extreme_bound_interior {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) (hHle : ∀ k : Fin d, H k ≤ 1)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    ∀ (J₂ : List (Fin d)), J₂.Nodup → ∀ (L₀ : List (Fin d)), L₀.Nodup →
      ∀ (ell : Fin d), ell ∉ L₀ → (∀ k ∈ J₂, k ∉ L₀ ++ [ell]) →
      ∀ (W : List (Fin d)),
      ((W.length + 2 * J₂.length : ℕ) : ℝ) + q < s → ∀ {y : E d},
      y ∈ cube d →
      (∀ a ∈ J₂ ++ (L₀ ++ [ell]),
        H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2) →
      |deltaList H (J₂ ++ (L₀ ++ [ell]))
          (fun z => partialDerivWithin (wordOfList W) f z) y| ≤
        (J₂.map (fun k => H k ^ 2 / 8)).prod *
          ((2 : ℝ) ^ L₀.length * (B * H ell ^ q)) := by
  intro J₂
  induction J₂ with
  | nil =>
      intro _ L₀ hL₀ ell hell _ W hWs y hy hyL
      have hWs' : (W.length : ℝ) + q < s := by simpa using hWs
      have hymar₀ : ∀ a ∈ L₀,
          H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2 := by
        intro a ha
        exact hyL a (by simp [ha])
      have hymarEll : H ell / 2 ≤ y.ofLp ell ∧ y.ofLp ell ≤ 1 - H ell / 2 :=
        hyL ell (by simp)
      have h := deltaList_deriv_interior_bound hf hs hHpos hHle hL₀ hell hq0 hq2
        W hWs' hy hymar₀ hymarEll
      simpa using h
  | cons k J₂' ih =>
      intro hJnodup L₀ hL₀ ell hell hdis W hWs y hy hyJ
      let M : List (Fin d) := L₀ ++ [ell]
      have hJ' : J₂'.Nodup := (List.nodup_cons.mp hJnodup).2
      have hkJ2 : k ∉ J₂' := (List.nodup_cons.mp hJnodup).1
      have hkM : k ∉ M := hdis k (by simp)
      have hkL : k ∉ L₀ ++ [ell] := hkM
      have hkdiff : k ∉ J₂' ++ M := by
        intro h
        rcases List.mem_append.mp h with h' | h'
        · exact hkJ2 h'
        · exact hkM h'
      have hMnodup : M.Nodup := by
        dsimp [M]
        rw [List.nodup_append]
        refine ⟨hL₀, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab
        subst hab
        exact hell ha
      have hdiffnodup : (J₂' ++ M).Nodup := by
        rw [List.nodup_append]
        refine ⟨hJ', hMnodup, ?_⟩
        intro a ha b hb
        intro hab
        subst hab
        exact hdis a (by simp [ha]) hb
      have hW2qs : ((W.length + 2 : ℕ) : ℝ) + q < s := by
        have hnat : W.length + 2 ≤ W.length + 2 * (k :: J₂').length := by
          simp [List.length_cons]
        have hle : ((W.length + 2 : ℕ) : ℝ) ≤
            ((W.length + 2 * (k :: J₂').length : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hW2s : ((W.length + 2 : ℕ) : ℝ) < s := by linarith
      have hW2le : W.length + 2 ≤ holderOrder s := nat_le_holderOrder_of_lt hW2s
      have hymar_k : H k / 2 ≤ y.ofLp k ∧ y.ofLp k ≤ 1 - H k / 2 :=
        hyJ k (by simp)
      have hymar_diff : ∀ a ∈ k :: (J₂' ++ M),
          H a / 2 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 - H a / 2 := by
        intro a ha
        apply hyJ a
        change a ∈ (k :: J₂') ++ M
        rw [List.cons_append]
        exact ha
      let D : List (Fin d) → E d → ℝ := fun V z => partialDerivWithin (wordOfList V) f z
      let G : E d → ℝ := fun z => deltaList H (J₂' ++ M) (D W) z
      let G' : E d → ℝ := fun z => deltaList H (J₂' ++ M) (D (k :: W)) z
      let G'' : E d → ℝ := fun z => deltaList H (J₂' ++ M) (D (k :: k :: W)) z
      have hcontW : ContinuousOn (fun z => D W z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by omega) (wordOfList W)
      have hcontW' : ContinuousOn (fun z => D (k :: W) z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by simp [List.length_cons]; omega)
          (wordOfList (k :: W))
      have hcontW'' : ContinuousOn (fun z => D (k :: k :: W) z) (cube d) :=
        cont_partialDerivWithin hf.2.1 (by simp [List.length_cons]; omega)
          (wordOfList (k :: k :: W))
      have hcontG : ContinuousOn (fun t : ℝ => G (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW (J₂' ++ M) hdiffnodup
          k hkdiff y hy hymar_diff (le_refl _)
      have hcontG' : ContinuousOn (fun t : ℝ => G' (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW' (J₂' ++ M) hdiffnodup
          k hkdiff y hy hymar_diff (le_refl _)
      have hcontG'' : ContinuousOn (fun t : ℝ => G'' (y + t • coord d k))
          (Icc (-(H k / 2)) (H k / 2)) :=
        continuousOn_deltaList_ray (fun i => (hHpos i).le) hcontW'' (J₂' ++ M) hdiffnodup
          k hkdiff y hy hymar_diff (le_refl _)
      have hderivG : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
          HasDerivAt (fun s : ℝ => G (y + s • coord d k))
            (G' (y + t • coord d k)) t := by
        intro t ht
        have htabs : |t| < H k / 2 := by
          rw [abs_lt]
          exact ⟨ht.1, ht.2⟩
        have hray := deltaList_ray_hasDerivAt hf.2.1 (by omega : W.length < holderOrder s)
          (wordOfList W) H hHpos hHle (J₂' ++ M) hdiffnodup k hkdiff y hy hymar_diff htabs
        simpa [G, G', D, wordOfList_cons] using hray
      have hderivG' : ∀ t ∈ Ioo (-(H k / 2)) (H k / 2),
          HasDerivAt (fun s : ℝ => G' (y + s • coord d k))
            (G'' (y + t • coord d k)) t := by
        intro t ht
        have htabs : |t| < H k / 2 := by
          rw [abs_lt]
          exact ⟨ht.1, ht.2⟩
        have hray := deltaList_ray_hasDerivAt hf.2.1
          (by simp [List.length_cons]; omega : (k :: W).length < holderOrder s)
          (wordOfList (k :: W)) H hHpos hHle (J₂' ++ M) hdiffnodup k hkdiff y hy
          hymar_diff htabs
        simpa [G', G'', D, wordOfList_cons] using hray
      have hdis' : ∀ a ∈ J₂', a ∉ L₀ ++ [ell] := by
        intro a ha
        exact hdis a (by simp [ha])
      have hWs' : (((k :: k :: W).length + 2 * J₂'.length : ℕ) : ℝ) + q < s := by
        have hEq : (k :: k :: W).length + 2 * J₂'.length =
            W.length + 2 * (k :: J₂').length := by
          simp [List.length_cons]
          omega
        rw [hEq]
        exact hWs
      have hboundG'' : ∀ t ∈ Icc (-(H k / 2)) (H k / 2),
          |G'' (y + t • coord d k)| ≤
            (J₂'.map (fun k => H k ^ 2 / 8)).prod *
              ((2 : ℝ) ^ L₀.length * (B * H ell ^ q)) := by
        intro t ht
        have htabs : |t| ≤ H k / 2 := by
          rw [abs_le]
          exact ⟨ht.1, ht.2⟩
        have hyt_cube : y + t • coord d k ∈ cube d :=
          ray_mem_cube_abs hy hymar_k.1 hymar_k.2 htabs
        have hyt_mar : ∀ a ∈ J₂' ++ (L₀ ++ [ell]),
            H a / 2 ≤ (y + t • coord d k).ofLp a ∧
            (y + t • coord d k).ofLp a ≤ 1 - H a / 2 := by
          intro a ha
          have hak : a ≠ k := by
            intro h
            subst a
            rcases List.mem_append.mp ha with h' | h'
            · exact hkJ2 h'
            · exact hkM h'
          have hval : (y + t • coord d k).ofLp a = y.ofLp a := by
            simp [coord_apply, hak]
          rw [hval]
          apply hyJ a
          change a ∈ (k :: J₂') ++ M
          rw [List.cons_append]
          exact List.mem_cons_of_mem k ha
        have hIH := ih hJ' L₀ hL₀ ell hell hdis' (k :: k :: W) hWs' hyt_cube hyt_mar
        simpa [G'', D, M] using hIH
      have hsecond := centeredDelta_le_ray_second_bound (hHpos k) hcontG hcontG' hcontG''
        hderivG hderivG' hboundG''
      change |centeredDelta d k (H k) G y| ≤
        ((k :: J₂').map (fun k => H k ^ 2 / 8)).prod *
          ((2 : ℝ) ^ L₀.length * (B * H ell ^ q))
      have hsecond' : |centeredDelta d k (H k) G y| ≤
          ((H k ^ 2 / 8) * (J₂'.map (fun k => H k ^ 2 / 8)).prod) *
            ((2 : ℝ) ^ L₀.length * (B * H ell ^ q)) := by
        calc
          |centeredDelta d k (H k) G y|
              ≤ ((J₂'.map (fun k => H k ^ 2 / 8)).prod *
                  ((2 : ℝ) ^ L₀.length * (B * H ell ^ q))) * (H k) ^ 2 / 8 := hsecond
          _ = ((H k ^ 2 / 8) * (J₂'.map (fun k => H k ^ 2 / 8)).prod) *
                ((2 : ℝ) ^ L₀.length * (B * H ell ^ q)) := by ring
      simpa [List.map_cons, List.prod_cons] using hsecond'


def exponentPolytope (d : ℕ) (ρ : ℝ) : Set (Fin d → ℝ) :=
  {γ | (∀ k : Fin d, 0 ≤ γ k ∧ γ k ≤ 2) ∧ (∑ k : Fin d, γ k) ≤ ρ}

lemma exponentPolytope_convex (d : ℕ) (ρ : ℝ) :
    Convex ℝ (exponentPolytope d ρ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro k
    have hxk := hx.1 k
    have hyk := hy.1 k
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hxk.1, hyk.1, ha, hb]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hxk.2, hyk.2, ha, hb]
  · have hsum : (∑ k : Fin d, (a • x + b • y) k) =
        a * (∑ k : Fin d, x k) + b * (∑ k : Fin d, y k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.mul_sum]
    rw [hsum]
    have hx' := mul_le_mul_of_nonneg_left hx.2 ha
    have hy' := mul_le_mul_of_nonneg_left hy.2 hb
    have hle : a * (∑ k : Fin d, x k) + b * (∑ k : Fin d, y k) ≤
        a * ρ + b * ρ := add_le_add hx' hy'
    have hρ : a * ρ + b * ρ = ρ := by
      rw [← add_mul, hab, one_mul]
    linarith

lemma exponentPolytope_compact (d : ℕ) (ρ : ℝ) :
    IsCompact (exponentPolytope d ρ) := by
  have hbox : IsCompact {γ : Fin d → ℝ | ∀ k : Fin d, γ k ∈ Icc (0 : ℝ) 2} :=
    isCompact_pi_infinite (fun _ : Fin d => isCompact_Icc)
  have hclosed : IsClosed {γ : Fin d → ℝ | (∑ k : Fin d, γ k) ≤ ρ} := by
    exact isClosed_le (continuous_finset_sum Finset.univ (fun k _ => continuous_apply k))
      continuous_const
  have hEq : exponentPolytope d ρ =
      {γ : Fin d → ℝ | ∀ k : Fin d, γ k ∈ Icc (0 : ℝ) 2} ∩
        {γ : Fin d → ℝ | (∑ k : Fin d, γ k) ≤ ρ} := by
    ext γ
    simp [exponentPolytope, Icc]
  rw [hEq]
  exact hbox.inter_right hclosed

lemma extreme_point_at_most_one_interior {d : ℕ} {ρ : ℝ} {γ : Fin d → ℝ}
    (hγ : γ ∈ (exponentPolytope d ρ).extremePoints ℝ) :
    ∀ i j : Fin d, i ≠ j →
      ¬ (γ i ≠ 0 ∧ γ i ≠ 2 ∧ γ j ≠ 0 ∧ γ j ≠ 2) := by
  intro i j hij hinterior
  rcases hinterior with ⟨hi0, hi2, hj0, hj2⟩
  have hbox := hγ.1.1
  have hi_pos : 0 < γ i := lt_of_le_of_ne (hbox i).1 (Ne.symm hi0)
  have hi_lt : γ i < 2 := lt_of_le_of_ne (hbox i).2 hi2
  have hj_pos : 0 < γ j := lt_of_le_of_ne (hbox j).1 (Ne.symm hj0)
  have hj_lt : γ j < 2 := lt_of_le_of_ne (hbox j).2 hj2
  let δi : ℝ := min (γ i) (2 - γ i)
  let δj : ℝ := min (γ j) (2 - γ j)
  have hδi_pos : 0 < δi := lt_min hi_pos (by linarith)
  have hδj_pos : 0 < δj := lt_min hj_pos (by linarith)
  let ε : ℝ := min δi δj / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_i : ε < δi := by
    dsimp [ε]
    have hminpos : 0 < min δi δj := lt_min hδi_pos hδj_pos
    have hle : min δi δj ≤ δi := min_le_left _ _
    linarith
  have hε_lt_j : ε < δj := by
    dsimp [ε]
    have hminpos : 0 < min δi δj := lt_min hδi_pos hδj_pos
    have hle : min δi δj ≤ δj := min_le_right _ _
    linarith
  have hε_lt_gi : ε < γ i := lt_of_lt_of_le hε_lt_i (min_le_left _ _)
  have hε_lt_gim : ε < 2 - γ i := lt_of_lt_of_le hε_lt_i (min_le_right _ _)
  have hε_lt_gj : ε < γ j := lt_of_lt_of_le hε_lt_j (min_le_left _ _)
  have hε_lt_gjm : ε < 2 - γ j := lt_of_lt_of_le hε_lt_j (min_le_right _ _)
  let eij : Fin d → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
  have hsum_eij : (∑ k : Fin d, eij k) = 0 := by
    dsimp [eij]
    rw [Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  have hsum_smul : (∑ k : Fin d, ε * eij k) = 0 := by
    rw [← Finset.mul_sum, hsum_eij, mul_zero]
  let x₁ : Fin d → ℝ := γ + ε • eij
  let x₂ : Fin d → ℝ := γ - ε • eij
  have hsum_x₁ : (∑ k : Fin d, x₁ k) = (∑ k : Fin d, γ k) := by
    dsimp [x₁]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [hsum_smul, add_zero]
  have hsum_x₂ : (∑ k : Fin d, x₂ k) = (∑ k : Fin d, γ k) := by
    dsimp [x₂]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
    rw [hsum_smul, sub_zero]
  have heij_i : eij i = 1 := by
    dsimp [eij]
    simp [Pi.single_apply, hij]
  have heij_j : eij j = -1 := by
    dsimp [eij]
    simp [Pi.single_apply, Ne.symm hij]
  have hx₁_box : ∀ k : Fin d, 0 ≤ x₁ k ∧ x₁ k ≤ 2 := by
    intro k
    by_cases hki : k = i
    · subst k
      dsimp [x₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heij_i, mul_one]
      constructor <;> linarith [hbox i]
    · by_cases hkj : k = j
      · subst k
        dsimp [x₁]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heij_j]
        constructor <;> linarith [hbox j]
      · have h0 : eij k = 0 := by
          dsimp [eij]
          simp [Pi.single_apply, hki, hkj]
        dsimp [x₁]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero]
        exact hbox k
  have hx₂_box : ∀ k : Fin d, 0 ≤ x₂ k ∧ x₂ k ≤ 2 := by
    intro k
    by_cases hki : k = i
    · subst k
      dsimp [x₂]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heij_i, mul_one]
      constructor <;> linarith [hbox i]
    · by_cases hkj : k = j
      · subst k
        dsimp [x₂]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heij_j]
        constructor <;> linarith [hbox j]
      · have h0 : eij k = 0 := by
          dsimp [eij]
          simp [Pi.single_apply, hki, hkj]
        dsimp [x₂]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
        exact hbox k
  have hx₁P : x₁ ∈ exponentPolytope d ρ :=
    ⟨hx₁_box, by rw [hsum_x₁]; exact hγ.1.2⟩
  have hx₂P : x₂ ∈ exponentPolytope d ρ :=
    ⟨hx₂_box, by rw [hsum_x₂]; exact hγ.1.2⟩
  have hmid : γ ∈ openSegment ℝ x₁ x₂ := by
    rw [openSegment_eq_image]
    refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    ext k
    dsimp [x₁, x₂]
    ring
  have hx₁eq : x₁ = γ := hγ.2 hx₁P hx₂P hmid
  have hi_eq := congrFun hx₁eq i
  dsimp [x₁] at hi_eq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heij_i, mul_one] at hi_eq
  linarith

lemma filter_append_filter_not_perm {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
      by_cases hp : p a = true
      · have hnot : ¬ ((fun x => !p x) a = true) := by simp [hp]
        rw [List.filter_cons_of_pos (p := p) (a := a) hp,
          List.filter_cons_of_neg (p := fun x => !p x) (a := a) hnot]
        exact List.Perm.cons a ih
      · have hp' : p a = false := by
          cases h : p a <;> simp_all
        have hnot : (fun x => !p x) a = true := by simp [hp']
        rw [List.filter_cons_of_neg (p := p) (a := a) (by simpa using hp),
          List.filter_cons_of_pos (p := fun x => !p x) (a := a) hnot]
        exact List.perm_middle.trans (List.Perm.cons a ih)

lemma filter_eq_singleton_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {p : α → Bool} {a : α} (ha : a ∈ l) (hpa : p a = true)
    (honly : ∀ b ∈ l, p b = true → b = a) : l.filter p = [a] := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hbnot : b ∉ bs := hnd'.1
      have hbs : bs.Nodup := hnd'.2
      by_cases hpb : p b = true
      · have hba : b = a := honly b (by simp) hpb
        subst b
        rw [List.filter_cons_of_pos hpb]
        have hnil : List.filter p bs = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hpx
          have hxa : x = a := honly x (by simp [hx]) hpx
          subst x
          exact hbnot hx
        rw [hnil]
      · rw [List.filter_cons_of_neg (by simpa using hpb)]
        have ha_bs : a ∈ bs := by
          rcases List.mem_cons.mp ha with hab | hab
          · subst a
            exact False.elim (hpb hpa)
          · exact hab
        exact ih hbs ha_bs (by
          intro x hx hpx
          exact honly x (by simp [hx]) hpx)

lemma convex_rpow_prod_superlevel {d : ℕ} {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {A : ℝ} (hA : 0 ≤ A) :
    Convex ℝ {γ : Fin d → ℝ | A ≤ ∏ k : Fin d, H k ^ γ k} := by
  intro x hx y hy a b ha hb hab
  by_cases hA0 : A = 0
  · subst A
    exact Finset.prod_nonneg (fun k _ =>
      Real.rpow_nonneg (hHpos k).le ((a • x + b • y) k))
  -- the combined point
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  let Px : ℝ := ∏ k : Fin d, H k ^ x k
  let Py : ℝ := ∏ k : Fin d, H k ^ y k
  have hPxpos : 0 < Px := Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hHpos k) (x k))
  have hPypos : 0 < Py := Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hHpos k) (y k))
  have hcomb : (a • x + b • y) = fun k => a * x k + b * y k := by
    ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomb]
  have hprod : (∏ k : Fin d, H k ^ (a * x k + b * y k)) = Px ^ a * Py ^ b := by
    calc
      (∏ k : Fin d, H k ^ (a * x k + b * y k))
          = ∏ k : Fin d, (H k ^ (a * x k) * H k ^ (b * y k)) := by
              refine Finset.prod_congr rfl ?_
              intro k _
              rw [Real.rpow_add (hHpos k)]
      _ = (∏ k : Fin d, H k ^ (a * x k)) * (∏ k : Fin d, H k ^ (b * y k)) := by
              rw [Finset.prod_mul_distrib]
      _ = (∏ k : Fin d, (H k ^ x k) ^ a) * (∏ k : Fin d, (H k ^ y k) ^ b) := by
              congr 1
              · refine Finset.prod_congr rfl ?_
                intro k _
                rw [show a * x k = x k * a by ring, Real.rpow_mul (hHpos k).le]
              · refine Finset.prod_congr rfl ?_
                intro k _
                rw [show b * y k = y k * b by ring, Real.rpow_mul (hHpos k).le]
      _ = Px ^ a * Py ^ b := by
              rw [Real.finset_prod_rpow Finset.univ (fun k => H k ^ x k)
                    (fun k _ => Real.rpow_nonneg (hHpos k).le (x k)) a,
                  Real.finset_prod_rpow Finset.univ (fun k => H k ^ y k)
                    (fun k _ => Real.rpow_nonneg (hHpos k).le (y k)) b]
  change A ≤ ∏ k : Fin d, H k ^ (a * x k + b * y k)
  rw [hprod]
  have hAeq : A = A ^ a * A ^ b := by
    rw [← Real.rpow_add hApos, hab, Real.rpow_one]
  rw [hAeq]
  have hAx : A ^ a ≤ Px ^ a := Real.rpow_le_rpow hA hx ha
  have hAy : A ^ b ≤ Py ^ b := Real.rpow_le_rpow hA hy hb
  exact mul_le_mul hAx hAy (Real.rpow_nonneg hA b)
    (le_trans (Real.rpow_nonneg hA a) hAx)

lemma convex_scaled_rpow_prod_superlevel {d : ℕ} {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Convex ℝ {γ : Fin d → ℝ | A ≤ C * ∏ k : Fin d, H k ^ γ k} := by
  by_cases hC0 : C = 0
  · subst C
    by_cases hA0 : A = 0
    · subst A
      have hEq : {γ : Fin d → ℝ | 0 ≤ 0 * ∏ k : Fin d, H k ^ γ k} = Set.univ := by
        ext γ; simp
      rw [hEq]
      exact convex_univ
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hEq : {γ : Fin d → ℝ | A ≤ 0 * ∏ k : Fin d, H k ^ γ k} = ∅ := by
        ext γ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, zero_mul, iff_false]
        exact not_le.mpr hApos
      rw [hEq]
      exact convex_empty
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hEq : {γ : Fin d → ℝ | A ≤ C * ∏ k : Fin d, H k ^ γ k} =
        {γ : Fin d → ℝ | A / C ≤ ∏ k : Fin d, H k ^ γ k} := by
      ext γ
      simp only [Set.mem_setOf_eq]
      rw [div_le_iff₀ hCpos]
      constructor
      · intro h; simpa [mul_comm] using h
      · intro h; simpa [mul_comm] using h
    rw [hEq]
    exact convex_rpow_prod_superlevel hHpos (div_nonneg hA hCpos.le)


noncomputable def mixedDelta {d : ℕ} (H : Fin d → ℝ) (f : E d → ℝ)
    (x : E d) : ℝ :=
  deltaList H (List.finRange d) f x

private lemma list_prod_map_le_map {α : Type*} {f g : α → ℝ} {l : List α}
    (hf : ∀ a ∈ l, 0 ≤ f a) (hfg : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hfa : 0 ≤ f a := hf a (by simp)
      have hfga : f a ≤ g a := hfg a (by simp)
      have hgainn : 0 ≤ g a := le_trans hfa hfga
      have ih' := ih (fun x hx => hf x (by simp [hx]))
        (fun x hx => hfg x (by simp [hx]))
      have hfn : 0 ≤ (as.map f).prod :=
        List.prod_nonneg (by
          intro x hx
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          exact hf b (by simp [hb]))
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul hfga ih' hfn hgainn

private lemma abs_mixedDelta_extreme_bound {d : ℕ} {s B ρ : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s) {H : Fin d → ℝ}
    (hHpos : ∀ k : Fin d, 0 < H k) (hHle : ∀ k : Fin d, H k ≤ 1)
    {x₀ : E d} (hx₀ : x₀ ∈ cube d)
    (hx₀marg : ∀ k : Fin d, H k / 2 ≤ x₀.ofLp k ∧
      x₀.ofLp k ≤ 1 - H k / 2)
    {γ : Fin d → ℝ} (hγ : γ ∈ (exponentPolytope d ρ).extremePoints ℝ)
    (hρs : ρ < s) :
    |mixedDelta H f x₀| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, H k ^ γ k := by
  let all : List (Fin d) := List.finRange d
  let p₂ : Fin d → Bool := fun k => decide (γ k = 2)
  let p₀ : Fin d → Bool := fun k => decide (γ k = 0)
  let J₂ : List (Fin d) := all.filter p₂
  let rem : List (Fin d) := all.filter (fun k => !p₂ k)
  let J₀ : List (Fin d) := rem.filter p₀
  let JI : List (Fin d) := rem.filter (fun k => !p₀ k)
  have hndall : all.Nodup := List.nodup_finRange d
  have hndrem : rem.Nodup := List.Nodup.filter (fun k => !p₂ k) hndall
  have hJ₂nod : J₂.Nodup := List.Nodup.filter p₂ hndall
  have hJ₀nod : J₀.Nodup := List.Nodup.filter p₀ hndrem
  have hJInod : JI.Nodup := List.Nodup.filter (fun k => !p₀ k) hndrem
  have hpermfull : (J₂ ++ (J₀ ++ JI)).Perm all := by
    have h1 := filter_append_filter_not_perm p₂ all
    have h2 := filter_append_filter_not_perm p₀ rem
    exact (List.Perm.append_left J₂ h2).trans h1
  have hγJ₂ : ∀ k ∈ J₂, γ k = 2 := by
    intro k hk
    have h := (List.mem_filter.mp hk).2
    simpa [p₂] using h
  have hγJ₀ : ∀ k ∈ J₀, γ k = 0 := by
    intro k hk
    have h := (List.mem_filter.mp hk).2
    simpa [p₀] using h
  have hJIprops : ∀ k ∈ JI, γ k ≠ 0 ∧ γ k ≠ 2 := by
    intro k hk
    have hkrem := (List.mem_filter.mp hk).1
    have hnot0 : ¬ p₀ k = true := by
      have h := (List.mem_filter.mp hk).2
      simpa using h
    have hnot2 : ¬ p₂ k = true := by
      have h := (List.mem_filter.mp hkrem).2
      simpa using h
    constructor
    · intro h0
      apply hnot0
      simp [p₀, h0]
    · intro h2
      apply hnot2
      simp [p₂, h2]
  have hJIcases : JI = [] ∨ ∃ ell : Fin d, JI = [ell] := by
    cases hJI : JI with
    | nil => exact Or.inl rfl
    | cons ell rest =>
        right
        cases rest with
        | nil => exact ⟨ell, by simp [hJI]⟩
        | cons b bs =>
            exfalso
            have hJInd : JI.Nodup := hJInod
            rw [hJI] at hJInd
            have hell_not : ell ∉ b :: bs := (List.nodup_cons.mp hJInd).1
            have hne : ell ≠ b := by
              intro h
              subst h
              exact hell_not (by simp)
            have hell_mem : ell ∈ JI := by rw [hJI]; simp
            have hb_mem : b ∈ JI := by rw [hJI]; simp
            rcases hJIprops ell hell_mem with ⟨hell0, hell2⟩
            rcases hJIprops b hb_mem with ⟨hb0, hb2⟩
            exact extreme_point_at_most_one_interior hγ ell b hne
              ⟨hell0, hell2, hb0, hb2⟩
  have hJ₂sum : (J₂.map γ).sum = 2 * (J₂.length : ℝ) := by
    have hmap : J₂.map γ = J₂.map (fun _ : Fin d => (2 : ℝ)) :=
      List.map_congr_left (fun k hk => hγJ₂ k hk)
    rw [hmap, List.map_const', List.sum_replicate]
    simp [nsmul_eq_mul, mul_comm]
  have h2J₂_le_sum : 2 * (J₂.length : ℝ) ≤ ∑ k : Fin d, γ k := by
    have hnn : 0 ≤ ((J₀ ++ JI).map γ).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact (hγ.1.1 k).1
    have hsumperm : ((J₂ ++ (J₀ ++ JI)).map γ).sum = (all.map γ).sum :=
      (hpermfull.map γ).sum_eq
    calc
      2 * (J₂.length : ℝ) = (J₂.map γ).sum := hJ₂sum.symm
      _ ≤ (J₂.map γ).sum + ((J₀ ++ JI).map γ).sum := by linarith
      _ = ((J₂ ++ (J₀ ++ JI)).map γ).sum := by
            simp [List.map_append, List.sum_append]
      _ = (all.map γ).sum := hsumperm
      _ = ∑ k : Fin d, γ k := (Fin.sum_univ_def γ).symm
  have h2J₂s : ((0 + 2 * J₂.length : ℕ) : ℝ) < s := by
    have hcast : ((0 + 2 * J₂.length : ℕ) : ℝ) = 2 * (J₂.length : ℝ) := by
      norm_num
    rw [hcast]
    linarith [h2J₂_le_sum, hγ.1.2, hρs]
  have hJ2prod_le : (J₂.map (fun k => H k ^ 2 / 8)).prod ≤
      (J₂.map (fun k => H k ^ 2)).prod := by
    refine list_prod_map_le_map ?_ ?_
    · intro k _
      have hsq : 0 ≤ H k ^ 2 := sq_nonneg (H k)
      positivity
    · intro k _
      have hsq : 0 ≤ H k ^ 2 := sq_nonneg (H k)
      linarith
  have hJ₀len_le : J₀.length ≤ d := by
    have hle : J₀.length ≤ all.length :=
      le_trans (List.length_filter_le p₀ rem) (List.length_filter_le _ all)
    have halllen : all.length = d := by simp [all]
    omega
  have hpow_le : (2 : ℝ) ^ J₀.length ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hJ₀len_le
  have hBnn : 0 ≤ B := hf.1
  rcases hJIcases with hJIempty | ⟨ell, hJIell⟩
  · have hperm0 : (J₂ ++ J₀).Perm all := by
      have h := hpermfull
      rw [hJIempty] at h
      simpa using h
    have hmix : mixedDelta H f x₀ = deltaList H (J₂ ++ J₀) f x₀ := by
      unfold mixedDelta
      exact congrFun (deltaList_perm H hperm0 f).symm x₀
    have hbound := deltaList_extreme_bound hf hs hHpos hHle J₂ hJ₂nod J₀ hJ₀nod
      (by
        intro k hkJ2 hkJ0
        have h2 := hγJ₂ k hkJ2
        have h0 := hγJ₀ k hkJ0
        rw [h2] at h0
        norm_num at h0) ([] : List (Fin d)) (by simpa using h2J₂s) hx₀
      (fun a _ => hx₀marg a)
    have hfun : (fun z : E d => partialDerivWithin (wordOfList ([] : List (Fin d))) f z) = f := by
      have hw : wordOfList ([] : List (Fin d)) = (Fin.elim0 : Fin 0 → Fin d) := by
        funext i
        exact Fin.elim0 i
      funext z
      rw [hw]
      simp [partialDerivWithin_empty]
    rw [hfun] at hbound
    have hbound' := hbound
    rw [hmix]
    let Q : ℝ := ∏ k : Fin d, H k ^ γ k
    have hQnn : 0 ≤ Q := Finset.prod_nonneg (fun k _ =>
      Real.rpow_nonneg (hHpos k).le (γ k))
    have hQeq : Q = (J₂.map (fun k => H k ^ 2)).prod := by
      dsimp [Q]
      rw [Fin.prod_univ_def]
      change (all.map (fun k => H k ^ γ k)).prod = _
      have hp := (hperm0.map (fun k => H k ^ γ k)).symm
      rw [hp.prod_eq]
      rw [List.map_append, List.prod_append]
      have hmap2 : (J₂.map (fun k => H k ^ γ k)) =
          J₂.map (fun k => H k ^ 2) :=
        List.map_congr_left (fun k hk => by
          rw [hγJ₂ k hk]
          exact Real.rpow_natCast (H k) 2)
      have hmap0 : (J₀.map (fun k => H k ^ γ k)) =
          J₀.map (fun _ : Fin d => (1 : ℝ)) :=
        List.map_congr_left (fun k hk => by rw [hγJ₀ k hk, Real.rpow_zero])
      rw [hmap2, hmap0]
      simp
    have hPleQ : (J₂.map (fun k => H k ^ 2 / 8)).prod ≤ Q := by
      rw [hQeq]
      exact hJ2prod_le
    calc
      |deltaList H (J₂ ++ J₀) f x₀|
          ≤ (J₂.map (fun k => H k ^ 2 / 8)).prod *
              (2 : ℝ) ^ J₀.length * B := hbound'
      _ ≤ Q * (2 : ℝ) ^ J₀.length * B := by
            gcongr
      _ ≤ Q * (2 : ℝ) ^ d * B := by
            gcongr
      _ = (2 : ℝ) ^ d * B * Q := by ring
  · have hpermI : (J₂ ++ (J₀ ++ [ell])).Perm all := by
      have h := hpermfull
      rw [hJIell] at h
      simpa using h
    have hmix : mixedDelta H f x₀ = deltaList H (J₂ ++ (J₀ ++ [ell])) f x₀ := by
      unfold mixedDelta
      exact congrFun (deltaList_perm H hpermI f).symm x₀
    have hell_props : γ ell ≠ 0 ∧ γ ell ≠ 2 := by
      apply hJIprops ell
      rw [hJIell]
      simp
    have hell_pos : 0 < γ ell := lt_of_le_of_ne (hγ.1.1 ell).1 (Ne.symm hell_props.1)
    have hell_lt : γ ell < 2 := lt_of_le_of_ne (hγ.1.1 ell).2 hell_props.2
    have hJ₀sum : (J₀.map γ).sum = 0 := by
      have hmap : J₀.map γ = J₀.map (fun _ : Fin d => (0 : ℝ)) :=
        List.map_congr_left (fun k hk => hγJ₀ k hk)
      rw [hmap, List.map_const', List.sum_replicate]
      simp
    have hsumIeq : 2 * (J₂.length : ℝ) + γ ell = ∑ k : Fin d, γ k := by
      have hsumperm : ((J₂ ++ (J₀ ++ [ell])).map γ).sum = (all.map γ).sum :=
        (hpermI.map γ).sum_eq
      calc
        2 * (J₂.length : ℝ) + γ ell
            = (J₂.map γ).sum + γ ell := by rw [hJ₂sum]
        _ = (J₂.map γ).sum + ((J₀ ++ [ell]).map γ).sum := by
              rw [List.map_append, List.sum_append, hJ₀sum]
              simp
        _ = ((J₂ ++ (J₀ ++ [ell])).map γ).sum := by
              simp [List.map_append, List.sum_append]
        _ = (all.map γ).sum := hsumperm
        _ = ∑ k : Fin d, γ k := (Fin.sum_univ_def γ).symm
    have h2J₂qs : ((0 + 2 * J₂.length : ℕ) : ℝ) + γ ell < s := by
      have hcast : ((0 + 2 * J₂.length : ℕ) : ℝ) = 2 * (J₂.length : ℝ) := by
        norm_num
      rw [hcast]
      linarith [hsumIeq, hγ.1.2, hρs]
    have hell_notJ0 : ell ∉ J₀ := by
      intro h
      exact hell_props.1 (hγJ₀ ell h)
    have hdis : ∀ k ∈ J₂, k ∉ J₀ ++ [ell] := by
      intro k hkJ2 hk
      have h2 := hγJ₂ k hkJ2
      rcases List.mem_append.mp hk with hk0 | hkell
      · have h0 := hγJ₀ k hk0
        rw [h2] at h0
        norm_num at h0
      · simp only [List.mem_singleton] at hkell
        subst k
        exact hell_props.2 h2
    have hbound := deltaList_extreme_bound_interior hf hs hHpos hHle
      hell_pos hell_lt J₂ hJ₂nod J₀ hJ₀nod ell hell_notJ0 hdis
      ([] : List (Fin d)) (by simpa using h2J₂qs) hx₀
      (fun a _ => hx₀marg a)
    have hfun : (fun z : E d => partialDerivWithin
        (wordOfList ([] : List (Fin d))) f z) = f := by
      have hw : wordOfList ([] : List (Fin d)) = (Fin.elim0 : Fin 0 → Fin d) := by
        funext i
        exact Fin.elim0 i
      funext z
      rw [hw]
      simp [partialDerivWithin_empty]
    rw [hfun] at hbound
    have hbound' := hbound
    rw [hmix]
    let Q : ℝ := ∏ k : Fin d, H k ^ γ k
    have hQnn : 0 ≤ Q := Finset.prod_nonneg (fun k _ =>
      Real.rpow_nonneg (hHpos k).le (γ k))
    have hQeq : Q = (J₂.map (fun k => H k ^ 2)).prod * H ell ^ γ ell := by
      dsimp [Q]
      rw [Fin.prod_univ_def]
      change (all.map (fun k => H k ^ γ k)).prod = _
      have hp := (hpermI.map (fun k => H k ^ γ k)).symm
      rw [hp.prod_eq]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have hmap2 : (J₂.map (fun k => H k ^ γ k)) =
          J₂.map (fun k => H k ^ 2) :=
        List.map_congr_left (fun k hk => by
          rw [hγJ₂ k hk]
          exact Real.rpow_natCast (H k) 2)
      have hmap0 : (J₀.map (fun k => H k ^ γ k)) =
          J₀.map (fun _ : Fin d => (1 : ℝ)) :=
        List.map_congr_left (fun k hk => by rw [hγJ₀ k hk, Real.rpow_zero])
      rw [hmap2, hmap0]
      simp
    have hPHq_le_Q : (J₂.map (fun k => H k ^ 2 / 8)).prod * H ell ^ γ ell ≤ Q := by
      rw [hQeq]
      exact mul_le_mul_of_nonneg_right hJ2prod_le
        (Real.rpow_nonneg (hHpos ell).le (γ ell))
    calc
      |deltaList H (J₂ ++ (J₀ ++ [ell])) f x₀|
          ≤ (J₂.map (fun k => H k ^ 2 / 8)).prod *
              ((2 : ℝ) ^ J₀.length * (B * H ell ^ γ ell)) := hbound'
      _ = ((J₂.map (fun k => H k ^ 2 / 8)).prod * H ell ^ γ ell) *
              (2 : ℝ) ^ J₀.length * B := by ring
      _ ≤ Q * (2 : ℝ) ^ J₀.length * B := by
            gcongr
      _ ≤ Q * (2 : ℝ) ^ d * B := by
            gcongr
      _ = (2 : ℝ) ^ d * B * Q := by ring

theorem mixed_centered_difference_bound
    {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) (hs : 0 < s)
    {H : Fin d → ℝ} (hH0 : ∀ k, 0 < H k) (hH1 : ∀ k, H k ≤ 1)
    {x₀ : E d} (hx₀ : x₀ ∈ cube d)
    (hx₀marg : ∀ k, H k / 2 ≤ x₀.ofLp k ∧ x₀.ofLp k ≤ 1 - H k / 2)
    {β : Fin d → ℝ} (hβ0 : ∀ k, 0 ≤ β k) (hβ2 : ∀ k, β k ≤ 2)
    (hβs : (∑ k, β k) < s) :
    |mixedDelta H f x₀| ≤ (2 : ℝ) ^ d * B *
      ∏ k : Fin d, H k ^ β k := by
  let ρ : ℝ := (s + ∑ k, β k) / 2
  have hβltρ : (∑ k, β k) < ρ := by dsimp [ρ]; linarith
  have hρlt_s : ρ < s := by dsimp [ρ]; linarith
  let A : ℝ := |mixedDelta H f x₀|
  let C : ℝ := (2 : ℝ) ^ d * B
  have hAnn : 0 ≤ A := abs_nonneg _
  have hCnn : 0 ≤ C := mul_nonneg (pow_nonneg (by norm_num) d) hf.1
  let K : Set (Fin d → ℝ) :=
    {γ | A ≤ C * ∏ k : Fin d, H k ^ γ k}
  have hKconv : Convex ℝ K := by
    simpa [K, A, C] using convex_scaled_rpow_prod_superlevel hH0 hAnn hCnn
  have hcont : Continuous (fun γ : Fin d → ℝ => C * ∏ k : Fin d, H k ^ γ k) := by
    refine continuous_const.mul ?_
    refine continuous_finset_prod Finset.univ ?_
    intro k _
    exact (Real.continuous_const_rpow (hH0 k).ne').comp (continuous_apply k)
  have hKclosed : IsClosed K := by
    have hset : K = {γ : Fin d → ℝ | A ≤ C * ∏ k : Fin d, H k ^ γ k} := rfl
    rw [hset]
    exact isClosed_le continuous_const hcont
  have hExt : (exponentPolytope d ρ).extremePoints ℝ ⊆ K := by
    intro γ hγ
    exact abs_mixedDelta_extreme_bound hf hs hH0 hH1 hx₀ hx₀marg hγ hρlt_s
  have hHull : convexHull ℝ ((exponentPolytope d ρ).extremePoints ℝ) ⊆ K :=
    convexHull_min hExt hKconv
  have hClosure : closure (convexHull ℝ ((exponentPolytope d ρ).extremePoints ℝ)) ⊆ K :=
    closure_minimal hHull hKclosed
  have hPsubK : exponentPolytope d ρ ⊆ K := by
    rw [← closure_convexHull_extremePoints (exponentPolytope_compact d ρ)
      (exponentPolytope_convex d ρ)]
    exact hClosure
  have hβP : β ∈ exponentPolytope d ρ :=
    ⟨fun k => ⟨hβ0 k, hβ2 k⟩, le_of_lt hβltρ⟩
  exact hPsubK hβP


end LipschitzNN
