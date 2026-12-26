import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem grid_pointwise_finite_difference_derivative_fb1634e0 : ∀ (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (g : DataSpace d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (H : ℝ) (hH : 0 ≤ H)
    (hsecond : ∀ z : DataSpace d,
      (∀ i : Fin d, z i ∈ Set.Icc (0 : ℝ) 1) →
        ∀ i j : Fin d,
          |pderiv (fun y : DataSpace d => pderiv g y j) z i| ≤ H)
    (a : Fin d)
    (t : DataSpace d) (ht : ∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1)
    (r : Fin d → ℕ) (hr : ∀ i : Fin d, r i ≤ m) (hra : r a < m),
    let x : DataSpace d := fun i => (r i : ℝ) / (m : ℝ);
    let xplus : DataSpace d := x + (1 / (m : ℝ)) • (Pi.single a (1 : ℝ) : DataSpace d);
    |(m : ℝ) * (g xplus - g x) - pderiv g t a| ≤
      H / (m : ℝ) + H * ∑ i : Fin d, |(r i : ℝ) / (m : ℝ) - t i| := by
  /- @proof-region region.target-node.session.7565490638482f3c begin -/
  intro d m hd hm g hg H hH hsecond a t ht r hr hra
  dsimp only
  let e : Fin d → DataSpace d := fun i => (Pi.single i (1 : ℝ) : DataSpace d)
  let D : DataSpace d → ℝ := fun z => pderiv g z a
  have hfderiv_apply :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : DataSpace d × DataSpace d => (fderiv ℝ g p.1) p.2) := by
    exact hg.contDiff_fderiv_apply (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hpair (j : Fin d) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : DataSpace d => (z, e j)) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : DataSpace d => (z, (0 : DataSpace d))) :=
      (ContinuousLinearMap.inl ℝ (DataSpace d) (DataSpace d)).contDiff
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : DataSpace d => ((0 : DataSpace d), e j)) := contDiff_const
    simpa using h1.add h2
  have hDcont (j : Fin d) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : DataSpace d => pderiv g z j) := by
    have h := hfderiv_apply.comp (hpair j)
    simpa [Function.comp, pderiv, e] using h
  have hDdiff : Differentiable ℝ D :=
    (hDcont a).differentiable (by simp)
  have hgdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hcoord_bound :
      ∀ (z : DataSpace d) (i : Fin d) (δ : ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin d,
          (z + s • (δ • e i)) j ∈ Set.Icc (0 : ℝ) 1) →
        |D (z + δ • e i) - D z| ≤ H * |δ| := by
    intro z i δ hcube
    let q : ℝ → DataSpace d := AffineMap.lineMap z (z + δ • e i)
    let φ : ℝ → ℝ := fun s => D (q s)
    have hqderiv : ∀ s : ℝ, HasDerivAt q (δ • e i) s := by
      intro s
      simpa [q] using
        (AffineMap.hasDerivAt_lineMap (a := z) (b := z + δ • e i) (x := s))
    have hφderiv : ∀ s : ℝ,
        HasDerivAt φ ((fderiv ℝ D (q s)) (δ • e i)) s := by
      intro s
      exact (hDdiff (q s)).hasFDerivAt.comp_hasDerivAt s (hqderiv s)
    have hφcont : Continuous φ :=
      continuous_iff_continuousAt.2 fun s => (hφderiv s).continuousAt
    have hderiv_bound :
        ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          |(fderiv ℝ D (q s)) (δ • e i)| ≤ H * |δ| := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hqcube : ∀ j : Fin d, (q s) j ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        have := hcube s hsIcc j
        simpa [q, AffineMap.lineMap_apply, add_comm] using this
      have hsec := hsecond (q s) hqcube i a
      have hlin :
          (fderiv ℝ D (q s)) (δ • e i) =
            δ * pderiv (fun y : DataSpace d => pderiv g y a) (q s) i := by
        simp [D, e, pderiv, map_smul]
      rw [hlin, abs_mul]
      calc
        |δ| * |pderiv (fun y : DataSpace d => pderiv g y a) (q s) i|
            ≤ |δ| * H := by gcongr
        _ = H * |δ| := by ring
    obtain ⟨c, hc, hcslope⟩ :=
      exists_hasDerivAt_eq_slope φ
        (fun s => (fderiv ℝ D (q s)) (δ • e i))
        zero_lt_one hφcont.continuousOn (by
          intro s hs
          exact hφderiv s)
    have hcval :
        (fderiv ℝ D (q c)) (δ • e i) = φ 1 - φ 0 := by
      simpa using hcslope
    have hcb := hderiv_bound c hc
    have hmain : |φ 1 - φ 0| ≤ H * |δ| := by
      calc
        |φ 1 - φ 0| = |(fderiv ℝ D (q c)) (δ • e i)| := by rw [hcval]
        _ ≤ H * |δ| := hcb
    simpa [φ, q, AffineMap.lineMap_apply, add_comm] using hmain
  let x : DataSpace d := fun i => (r i : ℝ) / (m : ℝ)
  let xp : DataSpace d := x + (1 / (m : ℝ)) • e a
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hx_cube : ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    constructor
    · exact div_nonneg (Nat.cast_nonneg (r i)) hmpos.le
    · rw [div_le_iff₀ hmpos]
      simpa using (show (r i : ℝ) ≤ (m : ℝ) by exact_mod_cast hr i)
  have hr_a_succ : ((r a : ℝ) + 1) ≤ (m : ℝ) := by
    have hnat : r a + 1 ≤ m := by omega
    exact_mod_cast hnat
  have hx_a_plus : x a + 1 / (m : ℝ) ≤ 1 := by
    have heq : x a + 1 / (m : ℝ) = ((r a : ℝ) + 1) / (m : ℝ) := by
      dsimp [x]
      ring
    rw [heq, div_le_iff₀ hmpos]
    simpa using hr_a_succ
  have hxp_cube : ∀ i : Fin d, xp i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    by_cases hia : i = a
    · subst i
      have heq : xp a = x a + 1 / (m : ℝ) := by
        simp [xp, e]
      rw [heq]
      constructor
      · have hx0 := (hx_cube a).1
        have hinv : 0 ≤ 1 / (m : ℝ) := (one_div_pos.mpr hmpos).le
        linarith
      · exact hx_a_plus
    · have heq : xp i = x i := by
        simp [xp, e, hia]
      rw [heq]
      exact hx_cube i
  let G : ℝ → ℝ := fun s => g (AffineMap.lineMap x xp s)
  have hGderiv : ∀ s : ℝ,
      HasDerivAt G ((fderiv ℝ g (AffineMap.lineMap x xp s)) (xp - x)) s := by
    intro s
    have hline : HasDerivAt (AffineMap.lineMap x xp) (xp - x) s := by
      simpa using
        (AffineMap.hasDerivAt_lineMap (a := x) (b := xp) (x := s))
    exact (hgdiff (AffineMap.lineMap x xp s)).hasFDerivAt.comp_hasDerivAt s hline
  have hGcont : Continuous G :=
    continuous_iff_continuousAt.2 fun s => (hGderiv s).continuousAt
  obtain ⟨c, hc, hcslope⟩ :=
    exists_hasDerivAt_eq_slope G
      (fun s => (fderiv ℝ g (AffineMap.lineMap x xp s)) (xp - x))
      zero_lt_one hGcont.continuousOn (by
        intro s hs
        exact hGderiv s)
  have hcval :
      (fderiv ℝ g (AffineMap.lineMap x xp c)) (xp - x) = g xp - g x := by
    simpa [G, AffineMap.lineMap_apply, xp, add_comm] using hcslope
  let z : DataSpace d := AffineMap.lineMap x xp c
  have hdiff_xp : xp - x = (1 / (m : ℝ)) • e a := by
    simp [xp]
  have hfin : g xp - g x = (1 / (m : ℝ)) * D z := by
    calc
      g xp - g x = (fderiv ℝ g z) (xp - x) := by rw [← hcval]
      _ = (fderiv ℝ g z) ((1 / (m : ℝ)) • e a) := by rw [hdiff_xp]
      _ = (1 / (m : ℝ)) * pderiv g z a := by
        simp [pderiv, e, map_smul]
      _ = (1 / (m : ℝ)) * D z := rfl
  have hmz : (m : ℝ) * (g xp - g x) = D z := by
    rw [hfin]
    field_simp [hm0]
  let δ : ℝ := c * (1 / (m : ℝ))
  have hz_eq : z = x + δ • e a := by
    simp [z, δ, xp, AffineMap.lineMap_apply, smul_smul, add_comm]
  have hδ_nonneg : 0 ≤ δ :=
    mul_nonneg (le_of_lt hc.1) (one_div_pos.mpr hmpos).le
  have hδ_le : δ ≤ 1 / (m : ℝ) := by
    have hc_le : c ≤ 1 := le_of_lt hc.2
    have hinv : 0 ≤ 1 / (m : ℝ) := (one_div_pos.mpr hmpos).le
    calc
      δ = c * (1 / (m : ℝ)) := rfl
      _ ≤ 1 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_right hc_le hinv
      _ = 1 / (m : ℝ) := one_mul _
  have hz_seg_cube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin d,
      (x + s • (δ • e a)) j ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs j
    by_cases hja : j = a
    · subst j
      have hcoord : (x + s • (δ • e a)) a = x a + s * δ := by
        simp [e]
      rw [hcoord]
      constructor
      · have hx0 := (hx_cube a).1
        have hsδ : 0 ≤ s * δ := mul_nonneg hs.1 hδ_nonneg
        linarith
      · have hsδ : s * δ ≤ 1 / (m : ℝ) := by
          calc
            s * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hs.2 hδ_nonneg
            _ = δ := one_mul δ
            _ ≤ 1 / (m : ℝ) := hδ_le
        linarith [hx_a_plus]
    · have hcoord : (x + s • (δ • e a)) j = x j := by
        simp [e, hja]
      rw [hcoord]
      exact hx_cube j
  have hδ_bound := hcoord_bound x a δ hz_seg_cube
  have hδ_abs : |δ| = δ := abs_of_nonneg hδ_nonneg
  have hzD_bound : |D z - D x| ≤ H * (1 / (m : ℝ)) := by
    calc
      |D z - D x| = |D (x + δ • e a) - D x| := by rw [hz_eq]
      _ ≤ H * |δ| := hδ_bound
      _ = H * δ := by rw [hδ_abs]
      _ ≤ H * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hδ_le hH
  have hfin_bound :
      |(m : ℝ) * (g xp - g x) - D x| ≤ H / (m : ℝ) := by
    rw [hmz]
    simpa [one_div] using hzD_bound
  let zs : ℕ → DataSpace d := fun k i => if (i : ℕ) < k then t i else x i
  have hzs_cube : ∀ k : ℕ, ∀ i : Fin d, zs k i ∈ Set.Icc (0 : ℝ) 1 := by
    intro k i
    by_cases hik : (i : ℕ) < k
    · simp [zs, hik]
      exact ht i
    · simp [zs, hik]
      exact hx_cube i
  have hzs_zero : zs 0 = x := by
    funext i
    simp [zs]
  have hzs_d : zs d = t := by
    funext i
    have hi : (i : ℕ) < d := i.isLt
    simp [zs, hi]
  have hzs_step : ∀ k (hk : k < d),
      zs (k + 1) = zs k + (t ⟨k, hk⟩ - x ⟨k, hk⟩) • e ⟨k, hk⟩ := by
    intro k hk
    funext i
    let idx : Fin d := ⟨k, hk⟩
    by_cases hik : i = idx
    · subst i
      simp [zs, e, idx]
    · have hcoord : (zs k + (t idx - x idx) • e idx) i = zs k i := by
        simp [e, hik]
      rw [hcoord]
      by_cases hlt : (i : ℕ) < k
      · have hlt1 : (i : ℕ) < k + 1 := by omega
        simp [zs, hlt, hlt1]
      · have hne : (i : ℕ) ≠ k := by
          intro hval
          apply hik
          exact Fin.ext hval
        have hnlt1 : ¬ (i : ℕ) < k + 1 := by omega
        simp [zs, hlt, hnlt1]
  have hstep : ∀ k (hk : k < d),
      |D (zs (k + 1)) - D (zs k)| ≤
        H * |t ⟨k, hk⟩ - x ⟨k, hk⟩| := by
    intro k hk
    let idx : Fin d := ⟨k, hk⟩
    have hseg_cube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin d,
        (zs k + s • ((t idx - x idx) • e idx)) j ∈ Set.Icc (0 : ℝ) 1 := by
      intro s hs j
      by_cases hj : j = idx
      · subst j
        have hcoord :
            (zs k + s • ((t idx - x idx) • e idx)) idx =
              (1 - s) * x idx + s * t idx := by
          simp [zs, e, idx]
          ring
        rw [hcoord]
        constructor
        · have h1 : 0 ≤ (1 - s) * x idx :=
            mul_nonneg (by linarith [hs.2]) (hx_cube idx).1
          have h2 : 0 ≤ s * t idx :=
            mul_nonneg hs.1 (ht idx).1
          linarith
        · have h1 : (1 - s) * x idx ≤ (1 - s) * 1 :=
            mul_le_mul_of_nonneg_left (hx_cube idx).2 (by linarith [hs.2])
          have h2 : s * t idx ≤ s * 1 :=
            mul_le_mul_of_nonneg_left (ht idx).2 hs.1
          linarith
      · have hcoord :
            (zs k + s • ((t idx - x idx) • e idx)) j = zs k j := by
          simp [e, hj]
        rw [hcoord]
        exact hzs_cube k j
    have hb := hcoord_bound (zs k) idx (t idx - x idx) hseg_cube
    have hzstep := hzs_step k hk
    rw [← hzstep] at hb
    exact hb
  let F : ℕ → ℝ := fun k => D (zs k)
  let stepRHS : ℕ → ℝ := fun k =>
    if hk : k < d then H * |x ⟨k, hk⟩ - t ⟨k, hk⟩| else 0
  have hterm : ∀ k ∈ Finset.range d, |F (k + 1) - F k| ≤ stepRHS k := by
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    dsimp [stepRHS]
    rw [dif_pos hkd]
    have hs := hstep k hkd
    calc
      |F (k + 1) - F k| ≤ H * |t ⟨k, hkd⟩ - x ⟨k, hkd⟩| := hs
      _ = H * |x ⟨k, hkd⟩ - t ⟨k, hkd⟩| := by rw [abs_sub_comm]
  have htel : ∑ k ∈ Finset.range d, (F (k + 1) - F k) = F d - F 0 :=
    Finset.sum_range_sub F d
  have hrange_bound :
      |F d - F 0| ≤ ∑ k ∈ Finset.range d, stepRHS k := by
    calc
      |F d - F 0| =
          |∑ k ∈ Finset.range d, (F (k + 1) - F k)| := by
        rw [htel]
      _ ≤ ∑ k ∈ Finset.range d, |F (k + 1) - F k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range d, stepRHS k :=
        Finset.sum_le_sum hterm
  let Gnat : ℕ → ℝ := fun k =>
    if hk : k < d then |x ⟨k, hk⟩ - t ⟨k, hk⟩| else 0
  have hrange_sum :
      ∑ k ∈ Finset.range d, stepRHS k =
        H * ∑ i : Fin d, |x i - t i| := by
    have h1 : ∑ k ∈ Finset.range d, stepRHS k =
        H * ∑ k ∈ Finset.range d, Gnat k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      simp [stepRHS, Gnat, hkd]
    rw [h1, ← Fin.sum_univ_eq_sum_range Gnat d]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Gnat, i.isLt]
  have htrans : |D t - D x| ≤ H * ∑ i : Fin d, |x i - t i| := by
    have h := hrange_bound
    rw [hrange_sum] at h
    simpa [F, hzs_d, hzs_zero] using h
  have htri :
      |(m : ℝ) * (g xp - g x) - D t| ≤
        |(m : ℝ) * (g xp - g x) - D x| + |D t - D x| := by
    calc
      |(m : ℝ) * (g xp - g x) - D t| =
          |((m : ℝ) * (g xp - g x) - D x) - (D t - D x)| := by
        congr 1
        ring
      _ ≤ |(m : ℝ) * (g xp - g x) - D x| + |D t - D x| := by
        rw [abs_sub_comm (D t) (D x)]
        have h := abs_add_le
          ((m : ℝ) * (g xp - g x) - D x) (-(D t - D x))
        simpa [sub_eq_add_neg] using h
  have hgoal_local :
      |(m : ℝ) * (g xp - g x) - D t| ≤
        H / (m : ℝ) + H * ∑ i : Fin d, |x i - t i| := by
    calc
      |(m : ℝ) * (g xp - g x) - D t|
          ≤ |(m : ℝ) * (g xp - g x) - D x| + |D t - D x| := htri
      _ ≤ H / (m : ℝ) + H * ∑ i : Fin d, |x i - t i| :=
        add_le_add hfin_bound htrans
  simpa [D, x, xp, e] using hgoal_local
  /- @proof-region region.target-node.session.7565490638482f3c end -/

end Statlib.Imported

