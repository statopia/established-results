import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Vocabulary
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.ProvedNodes
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Base

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported

theorem Theorem_1 (b : ℝ) (hb : 0 < b) (p : ℝ → ℝ)
    (hp_meas : AEMeasurable p (volume.restrict (Set.Ioi (0 : ℝ))))
    (hp_nonneg : ∀ᵐ omega ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ p omega)
    (hp_density : (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun omega : ℝ => ENNReal.ofReal (p omega)) = polyaGammaMeasure b 0)
    (psi : ℝ) :
    let tilted : ℝ → ℝ := fun omega : ℝ => Real.exp (-omega * psi ^ 2 / 2) * p omega
    let normalizer : ℝ := ∫ omega in Set.Ioi (0 : ℝ), tilted omega
    (∀ a : ℝ,
      let kappa : ℝ := a - b / 2
      Real.rpow (Real.exp psi) a / Real.rpow (1 + Real.exp psi) b =
        Real.rpow 2 (-b) * Real.exp (kappa * psi) * normalizer) ∧
    (0 < normalizer ∧
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun omega : ℝ => ENNReal.ofReal (tilted omega / normalizer)) =
        polyaGammaMeasure b psi)
:= by
  /- @proof-region region.root.d4b8f355238c begin -/
  let q : ℝ := psi ^ 2 / 2
  let d (n : ℕ) : ℝ := 2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2
  let A (c t : ℝ) (N : ℕ) : ℝ :=
    ∏ n ∈ Finset.range N, Real.rpow (1 + t / (d n + c ^ 2 / 2)) (-b)
  let L (c t : ℝ) : ℝ := ∫ x : ℝ, Real.exp (-t * x) ∂polyaGammaMeasure b c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hbase (c t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      0 < 1 + t / (d n + c ^ 2 / 2) := by positivity
  have hlimit (c t : ℝ) (ht : 0 ≤ t) :
      Filter.Tendsto (A c t) Filter.atTop (nhds (L c t)) :=
    (pg_gamma_series_laplace_528fe385 b hb c).2.2 t ht
  have hpower (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (s : Finset ℕ) :
      (∏ n ∈ s, f n) ^ (-b) = ∏ n ∈ s, (f n) ^ (-b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      rw [Finset.prod_insert hn, Finset.prod_insert hn,
        Real.mul_rpow (hf n).le (Finset.prod_pos (fun i _ => hf i)).le, ih]
  have hLq : L 0 q = Real.rpow (Real.cosh (psi / 2)) (-b) := by
    let f (n : ℕ) : ℝ := 1 + (psi / 2) ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2)
    have hf (n : ℕ) : 0 < f n := by dsimp [f]; positivity
    have hfactor (n : ℕ) : f n = 1 + q / (d n + (0 : ℝ) ^ 2 / 2) := by
      have hπ : Real.pi ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
      dsimp [f, q, d]
      field_simp
      <;> ring
    have hcosh := normalized_cosh_product_f5622d7c (psi / 2)
    change Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, f n)
      Filter.atTop (nhds (Real.cosh (psi / 2))) at hcosh
    have hp := (Real.continuousAt_rpow_const (Real.cosh (psi / 2)) (-b)
      (Or.inl (Real.cosh_pos _).ne')).tendsto.comp hcosh
    have heq : (fun N : ℕ => (∏ n ∈ Finset.range N, f n) ^ (-b)) = A 0 q := by
      funext N
      rw [hpower f hf]
      simp only [A, hfactor]
      rfl
    change Filter.Tendsto (fun N : ℕ => (∏ n ∈ Finset.range N, f n) ^ (-b))
      Filter.atTop (nhds (Real.rpow (Real.cosh (psi / 2)) (-b))) at hp
    rw [heq] at hp
    exact tendsto_nhds_unique (hlimit 0 q hq) hp
  have hLqpos : 0 < L 0 q := hLq ▸ Real.rpow_pos_of_pos (Real.cosh_pos _) _
  have hshift (t : ℝ) (ht : 0 ≤ t) : L psi t = L 0 (t + q) / L 0 q := by
    have hprefix : (fun N : ℕ => A 0 (t + q) N / A 0 q N) = A psi t := by
      funext N
      dsimp only [A]
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro n _
      change (1 + (t + q) / (d n + (0 : ℝ) ^ 2 / 2)) ^ (-b) /
        (1 + q / (d n + (0 : ℝ) ^ 2 / 2)) ^ (-b) = (1 + t / (d n + q)) ^ (-b)
      rw [← Real.div_rpow (hbase 0 (t + q) (add_nonneg ht hq) n).le (hbase 0 q hq n).le]
      congr 1
      have hdn := hd n
      have hdq : 0 < d n + q := add_pos_of_pos_of_nonneg hdn hq
      have hpq : 0 < 1 + q / d n := by positivity
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
      change (1 + (t + q) / d n) / (1 + q / d n) = 1 + t / (d n + q)
      field_simp
      <;> ring
    have h := (hlimit 0 (t + q) (add_nonneg ht hq)).div (hlimit 0 q hq) hLqpos.ne'
    change Filter.Tendsto (fun N : ℕ => A 0 (t + q) N / A 0 q N)
      Filter.atTop (nhds (L 0 (t + q) / L 0 q)) at h
    rw [hprefix] at h
    exact tendsto_nhds_unique (hlimit psi t ht) h
  let m : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w (x : ℝ) : ℝ := Real.exp (-q * x)
  let F (x : ℝ) : ℝ := w x * p x
  let Z : ℝ := ∫ x, F x ∂m
  have hw : Measurable w := by
    dsimp only [w]
    fun_prop
  have hF_meas : AEMeasurable F m := hw.aemeasurable.mul hp_meas
  have hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x := by
    filter_upwards [hp_nonneg] with x hx
    exact mul_nonneg (Real.exp_pos _).le hx
  have hweighted (f : ℝ → ℝ) (hf : AEMeasurable f m) (hn : ∀ᵐ x ∂m, 0 ≤ f x)
      (g : ℝ → ℝ) :
      (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (f x))) = ∫ x, f x * g x ∂m := by
    have he : (fun x => ENNReal.ofReal (f x)) =ᶠ[ae m]
        (fun x => ENNReal.ofReal (hf.mk f x)) := by
      filter_upwards [hf.ae_eq_mk] with x hx
      rw [hx]
    rw [withDensity_congr_ae he,
      integral_withDensity_eq_integral_toReal_smul hf.measurable_mk.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk, hn] with x hx hnx
    rw [← hx, ENNReal.toReal_ofReal hnx]
    rfl
  have hZ : Z = L 0 q := by
    change (∫ x, F x ∂m) = ∫ x, w x ∂polyaGammaMeasure b 0
    rw [← hp_density, hweighted p hp_meas hp_nonneg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_comm (w x) (p x)
  have hZpos : 0 < Z := hZ ▸ hLqpos
  have horiginal (x : ℝ) : Real.exp (-x * psi ^ 2 / 2) * p x = F x := by
    dsimp [F, w, q]
    congr 2
    ring
  have hscalar (a : ℝ) : (Real.exp psi) ^ a / (1 + Real.exp psi) ^ b =
      (2 : ℝ) ^ (-b) * Real.exp ((a - b / 2) * psi) * Z := by
    have hfactor : 1 + Real.exp psi = 2 * Real.exp (psi / 2) * Real.cosh (psi / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (psi / 2) * Real.exp (-(psi / 2)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h2 : Real.exp (psi / 2) * Real.exp (psi / 2) = Real.exp psi := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith only [h1, h2]
    have he : Real.exp ((a - b / 2) * psi) * Real.exp ((psi / 2) * b) =
        Real.exp (psi * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hZ, hLq]
    change (Real.exp psi) ^ a / (1 + Real.exp psi) ^ b =
      (2 : ℝ) ^ (-b) * Real.exp ((a - b / 2) * psi) * (Real.cosh (psi / 2)) ^ (-b)
    rw [hfactor, Real.mul_rpow (by positivity : 0 ≤ 2 * Real.exp (psi / 2))
      (Real.cosh_pos _).le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (Real.cosh_pos _).le]
    have htwo : 0 < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
    have hcosh : 0 < (Real.cosh (psi / 2)) ^ b := Real.rpow_pos_of_pos (Real.cosh_pos _) _
    field_simp [htwo.ne', hcosh.ne', (Real.exp_pos ((psi / 2) * b)).ne']
    ring_nf at he ⊢
    exact he.symm
  let ν : Measure ℝ := m.withDensity (fun x => ENNReal.ofReal (F x / Z))
  haveI : IsProbabilityMeasure (polyaGammaMeasure b 0) :=
    (pg_gamma_series_laplace_528fe385 b hb 0).1
  have hpint : Integrable p m := by
    have he : (fun x => ENNReal.ofReal (p x)) =ᶠ[ae m]
        (fun x => ENNReal.ofReal (hp_meas.mk p x)) := by
      filter_upwards [hp_meas.ae_eq_mk] with x hx
      rw [hx]
    have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (polyaGammaMeasure b 0) := integrable_const 1
    rw [← hp_density, withDensity_congr_ae he] at hi
    have hi' := (integrable_withDensity_iff hp_meas.measurable_mk.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
    apply hi'.congr
    filter_upwards [hp_meas.ae_eq_mk, hp_nonneg] with x heq hn
    rw [← heq, ENNReal.toReal_ofReal hn, one_mul]
  have hFint : Integrable F m := by
    apply hpint.mono' hF_meas.aestronglyMeasurable
    have hsupport : ∀ᵐ x ∂m, x ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hsupport, hp_nonneg, hF_nonneg] with x hx hpx hFx
    have hwle : w x ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (le_of_lt hx))
    rw [Real.norm_eq_abs, abs_of_nonneg hFx]
    change w x * p x ≤ p x
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hwle hpx
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (hFint.div_const Z).hasFiniteIntegral
  have hνsupport : ν (Set.Iio 0) = 0 := by
    have h : m (Set.Iio 0) = 0 := by
      change volume.restrict (Set.Ioi (0 : ℝ)) (Set.Iio 0) = 0
      rw [Measure.restrict_apply measurableSet_Iio]
      have he : Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ := by
        apply Set.disjoint_iff_inter_eq_empty.mp
        rw [Set.disjoint_left]
        intro x hx h'x
        exact (not_lt_of_ge (le_of_lt (show (0 : ℝ) < x from h'x)))
          (show x < (0 : ℝ) from hx)
      simp [he]
    exact withDensity_absolutelyContinuous m _ h
  have hνtransform (t : ℝ) : (∫ x : ℝ, Real.exp (-t * x) ∂ν) = L 0 (t + q) / Z := by
    have hmeas : AEMeasurable (fun x => F x / Z) m := hF_meas.div_const Z
    have hnonneg : ∀ᵐ x ∂m, 0 ≤ F x / Z := by
      filter_upwards [hF_nonneg] with x hx
      exact div_nonneg hx hZpos.le
    change (∫ x : ℝ, Real.exp (-t * x) ∂m.withDensity (fun x => ENNReal.ofReal (F x / Z))) =
      (∫ x : ℝ, Real.exp (-(t + q) * x) ∂polyaGammaMeasure b 0) / Z
    rw [hweighted _ hmeas hnonneg, ← hp_density, hweighted p hp_meas hp_nonneg, ← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      have he : -(t + q) * x = -q * x + -t * x := by ring
      dsimp [F, w]
      rw [he, Real.exp_add]
      ring
  have hpsi := pg_gamma_series_laplace_528fe385 b hb psi
  haveI : IsProbabilityMeasure (polyaGammaMeasure b psi) := hpsi.1
  have hν : ν = polyaGammaMeasure b psi := by
    apply nonnegative_laplace_determines_measure_1a338fd8 ν (polyaGammaMeasure b psi) hνsupport hpsi.2.1
    intro n
    rw [hνtransform, hZ]
    exact (hshift (n : ℝ) (by positivity)).symm
  have hfun : (fun x : ℝ => Real.exp (-x * psi ^ 2 / 2) * p x) = F := funext horiginal
  dsimp only
  rw [hfun]
  refine ⟨hscalar, hZpos, ?_⟩
  simp only [horiginal]
  exact hν
  /- @proof-region region.root.d4b8f355238c end -/

end Statlib.Imported
