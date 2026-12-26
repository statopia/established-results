import AppendixC2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Algebraic decomposition for Lemma C.5 -/

lemma hasDerivAt_Phi_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => Phi (-s)) (-(phi t)) t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h := (Phi_hasDerivAt (-t)).comp t hneg
  simpa [phi_even] using h

lemma hasDerivAt_hFun_formula (t : ℝ) :
    HasDerivAt hFun (2 * t * wFun t + 4 * phi t) t := by
  have h := hFun_hasDerivAt t
  convert h using 1
  unfold rFun wFun
  ring

def f1 (δ ε t : ℝ) : ℝ := (δ / ε) * wFun t / (Phi (-t) * hFun t)

def f2 (ε t : ℝ) : ℝ := (2 / ε) * wFun t * gFun t / (Phi (-t) * hFun t)

lemma hasDerivAt_f1 {δ ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s => f1 δ ε s)
      (4 * δ * Q1Fun t (phi t) (wFun t) /
        (ε * (wFun t - 1) ^ 2 * hFun t ^ 2)) t := by
  have hpt : HasDerivAt (fun s : ℝ => Phi (-s)) (-(phi t)) t := hasDerivAt_Phi_neg t
  have hht : HasDerivAt hFun (2 * t * wFun t + 4 * phi t) t := hasDerivAt_hFun_formula t
  have hden : HasDerivAt (fun s : ℝ => Phi (-s) * hFun s)
      ((-(phi t)) * hFun t + Phi (-t) * (2 * t * wFun t + 4 * phi t)) t := hpt.mul hht
  have hnum : HasDerivAt (fun s : ℝ => (δ / ε) * wFun s) ((δ / ε) * (2 * phi t)) t :=
    (wFun_hasDerivAt t).const_mul (δ / ε)
  have hpne : Phi (-t) ≠ 0 := (Phi_pos (-t)).ne'
  have hhne : hFun t ≠ 0 := (hFun_pos ht).ne'
  have hdenne : Phi (-t) * hFun t ≠ 0 := mul_ne_zero hpne hhne
  have hdiv := hnum.div hden hdenne
  simp only [f1]
  convert hdiv using 1
  unfold Q1Fun wFun hFun gFun
  field_simp [hε0.ne', hpne, hhne]
  ring

lemma hasDerivAt_f2 {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s => f2 ε s)
      (-4 * phi t * Q2Fun t (phi t) (wFun t) /
        (ε * (wFun t - 1) ^ 2 * hFun t ^ 2)) t := by
  have hpt : HasDerivAt (fun s : ℝ => Phi (-s)) (-(phi t)) t := hasDerivAt_Phi_neg t
  have hht : HasDerivAt hFun (2 * t * wFun t + 4 * phi t) t := hasDerivAt_hFun_formula t
  have hden : HasDerivAt (fun s : ℝ => Phi (-s) * hFun s)
      ((-(phi t)) * hFun t + Phi (-t) * (2 * t * wFun t + 4 * phi t)) t := hpt.mul hht
  have hw := wFun_hasDerivAt t
  have hg := gFun_hasDerivAt t
  have hnum0 : HasDerivAt (fun s : ℝ => wFun s * gFun s)
      (2 * phi t * gFun t + wFun t * (2 * rFun t)) t := hw.mul hg
  have hnum : HasDerivAt (fun s : ℝ => (2 / ε) * wFun s * gFun s)
      ((2 / ε) * (2 * phi t * gFun t + wFun t * (2 * rFun t))) t := by
    have h := hnum0.const_mul (2 / ε)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hpne : Phi (-t) ≠ 0 := (Phi_pos (-t)).ne'
  have hhne : hFun t ≠ 0 := (hFun_pos ht).ne'
  have hdenne : Phi (-t) * hFun t ≠ 0 := mul_ne_zero hpne hhne
  have hdiv := hnum.div hden hdenne
  simp only [f2]
  convert hdiv using 1
  unfold Q2Fun wFun hFun gFun rFun
  field_simp [hε0.ne', hpne, hhne]
  ring

lemma f1_deriv_pos {δ ε t : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (ht : 0 < t) :
    0 < 4 * δ * Q1Fun t (phi t) (wFun t) /
      (ε * (wFun t - 1) ^ 2 * hFun t ^ 2) := by
  have hq : 0 < Q1Fun t (phi t) (wFun t) := Q1_pos ht
  have hw1 : wFun t - 1 < 0 := by
    have := wFun_lt_one t
    linarith
  have hw1ne : wFun t - 1 ≠ 0 := ne_of_lt hw1
  have hhne : hFun t ≠ 0 := (hFun_pos ht).ne'
  have hden : 0 < ε * (wFun t - 1) ^ 2 * hFun t ^ 2 := by
    have hsq : 0 < (wFun t - 1) ^ 2 := sq_pos_of_ne_zero (ne_of_lt hw1)
    have hhsq : 0 < hFun t ^ 2 := sq_pos_of_pos (hFun_pos ht)
    positivity
  exact div_pos (by positivity) hden

lemma f2_deriv_neg {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    -4 * phi t * Q2Fun t (phi t) (wFun t) /
      (ε * (wFun t - 1) ^ 2 * hFun t ^ 2) < 0 := by
  have hq : 0 < Q2Fun t (phi t) (wFun t) := Q2_pos ht
  have hphi : 0 < phi t := phi_pos t
  have hw1 : wFun t - 1 < 0 := by
    have := wFun_lt_one t
    linarith
  have hsq : 0 < (wFun t - 1) ^ 2 := sq_pos_of_ne_zero (ne_of_lt hw1)
  have hhsq : 0 < hFun t ^ 2 := sq_pos_of_pos (hFun_pos ht)
  have hden : 0 < ε * (wFun t - 1) ^ 2 * hFun t ^ 2 := by positivity
  have hnum : -4 * phi t * Q2Fun t (phi t) (wFun t) < 0 := by
    have : 0 < 4 * phi t * Q2Fun t (phi t) (wFun t) := by positivity
    linarith
  exact div_neg_of_neg_of_pos hnum hden

lemma Ueq_div_Phi_eq {δ ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    Ueq δ ε t / Phi (-t) = f1 δ ε t - f2 ε t + 2 := by
  have hp : Phi (-t) ≠ 0 := (Phi_pos (-t)).ne'
  have hh : hFun t ≠ 0 := (hFun_pos ht).ne'
  unfold Ueq f1 f2
  rw [Feps_eq_two_g_add]
  unfold wFun
  field_simp [hε0.ne', hp, hh]
  ring

def GFun (δ ε t : ℝ) : ℝ := f1 δ ε t - f2 ε t + 2

lemma Ueq_div_Phi_eq_GFun {δ ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    Ueq δ ε t / Phi (-t) = GFun δ ε t := by
  rw [GFun, ← Ueq_div_Phi_eq hε0 ht]

lemma GFun_hasDerivAt {δ ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s => GFun δ ε s)
      (4 * δ * Q1Fun t (phi t) (wFun t) /
          (ε * (wFun t - 1) ^ 2 * hFun t ^ 2) -
        (-4 * phi t * Q2Fun t (phi t) (wFun t) /
          (ε * (wFun t - 1) ^ 2 * hFun t ^ 2))) t := by
  have h1 := hasDerivAt_f1 (δ := δ) hε0 ht
  have h2 := hasDerivAt_f2 (ε := ε) hε0 ht
  have h := (h1.sub h2).add_const 2
  simpa [GFun, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

lemma GFun_deriv_pos {δ ε t : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (ht : 0 < t) :
    0 < 4 * δ * Q1Fun t (phi t) (wFun t) /
          (ε * (wFun t - 1) ^ 2 * hFun t ^ 2) -
        (-4 * phi t * Q2Fun t (phi t) (wFun t) /
          (ε * (wFun t - 1) ^ 2 * hFun t ^ 2)) := by
  have h1 := f1_deriv_pos (δ := δ) hδ0 hε0 ht
  have h2 := f2_deriv_neg (ε := ε) hε0 ht
  linarith

lemma GFun_strictMonoOn {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    StrictMonoOn (fun t => GFun δ ε t) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro t ht
    exact (GFun_hasDerivAt hε0 ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have htpos : 0 < t := ht
    have hder := (GFun_hasDerivAt (δ := δ) hε0 htpos).deriv
    rw [hder]
    exact GFun_deriv_pos hδ0 hε0 htpos

/-! ### The boundary curve `q*` and Lemma C.5 -/

def qStar (δ ε u : ℝ) : ℝ :=
  if u = 0 then 0 else
    2 * (1 - ε) * Phi (-(tStar δ ε u)) /
      (2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u)

lemma qStar_eq_div {δ ε u : ℝ} (hε0 : 0 < ε) (hu : u ≠ 0) :
    qStar δ ε u = 2 * (1 - ε) /
      (2 * (1 - ε) + ε * (u / Phi (-(tStar δ ε u)))) := by
  have hp : Phi (-(tStar δ ε u)) ≠ 0 := (Phi_pos _).ne'
  unfold qStar
  rw [if_neg hu]
  field_simp [hε0.ne', hp]
  try ring

lemma qStar_strictMonoOn {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (fun u => qStar δ ε u) (Set.Ioo 0 (uStar δ ε)) := by
  intro u1 hu1 u2 hu2 h12
  have ht1pos := tStar_pos hδ0 hε0 hε1 hu1.1 hu1.2
  have ht2pos := tStar_pos hδ0 hε0 hε1 hu2.1 hu2.2
  have ht2lt1 : tStar δ ε u2 < tStar δ ε u1 :=
    tStar_strictAnti hδ0 hε0 hε1 hu1.1 hu1.2 hu2.1 hu2.2 h12
  have hG := GFun_strictMonoOn hδ0 hε0 (Set.mem_Ioi.mpr ht2pos) (Set.mem_Ioi.mpr ht1pos) ht2lt1
  have hGeq1 : u1 / Phi (-(tStar δ ε u1)) = GFun δ ε (tStar δ ε u1) := by
    rw [← Ueq_div_Phi_eq_GFun hε0 ht1pos]
    rw [Ueq_tStar hδ0 hε0 hε1 hu1.1 hu1.2]
  have hGeq2 : u2 / Phi (-(tStar δ ε u2)) = GFun δ ε (tStar δ ε u2) := by
    rw [← Ueq_div_Phi_eq_GFun hε0 ht2pos]
    rw [Ueq_tStar hδ0 hε0 hε1 hu2.1 hu2.2]
  have hratio : u2 / Phi (-(tStar δ ε u2)) < u1 / Phi (-(tStar δ ε u1)) := by
    rw [hGeq2, hGeq1]
    exact hG
  have hphi1 : 0 < Phi (-(tStar δ ε u1)) := Phi_pos _
  have hphi2 : 0 < Phi (-(tStar δ ε u2)) := Phi_pos _
  have hA : 0 < 2 * (1 - ε) := by linarith
  have hB1 : 0 < ε * (u1 / Phi (-(tStar δ ε u1))) := by
    have : 0 < u1 / Phi (-(tStar δ ε u1)) := div_pos hu1.1 hphi1
    positivity
  have hB2 : 0 < ε * (u2 / Phi (-(tStar δ ε u2))) := by
    have : 0 < u2 / Phi (-(tStar δ ε u2)) := div_pos hu2.1 hphi2
    positivity
  have hD1 : 0 < 2 * (1 - ε) + ε * (u1 / Phi (-(tStar δ ε u1))) := by linarith
  have hD2 : 0 < 2 * (1 - ε) + ε * (u2 / Phi (-(tStar δ ε u2))) := by linarith
  have hD21 : 2 * (1 - ε) + ε * (u2 / Phi (-(tStar δ ε u2))) <
      2 * (1 - ε) + ε * (u1 / Phi (-(tStar δ ε u1))) := by
    have hmul : ε * (u2 / Phi (-(tStar δ ε u2))) <
        ε * (u1 / Phi (-(tStar δ ε u1))) := mul_lt_mul_of_pos_left hratio hε0
    linarith
  change qStar δ ε u1 < qStar δ ε u2
  rw [qStar_eq_div hε0 hu1.1.ne', qStar_eq_div hε0 hu2.1.ne']
  exact div_lt_div_of_pos_left hA hD2 hD21

end
end LassoFDR
