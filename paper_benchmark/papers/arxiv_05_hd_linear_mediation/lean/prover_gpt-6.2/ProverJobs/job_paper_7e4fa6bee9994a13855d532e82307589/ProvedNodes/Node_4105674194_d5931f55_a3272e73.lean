import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem polar_law_of_radial_gaussian_density_d5931f55 : ∀ (p : ℕ) (hp : 0 < p) (c : ℝ) (hc : 0 < c)
    (hmass : ((volume : Measure (EuclideanSpace ℝ (Fin p))).withDensity
      (fun x : EuclideanSpace ℝ (Fin p) => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 2))))
      Set.univ = 1),
    let V : Measure (EuclideanSpace ℝ (Fin p)) := volume
    let nu := V.withDensity
      (fun x : EuclideanSpace ℝ (Fin p) => ENNReal.ofReal (c * Real.exp (-(‖x‖ ^ 2) / 2)))
    let s := V.toSphere
    let sigma := Measure.map
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 => u.val)
      ((s Set.univ)⁻¹ • s)
    let d := fun x : EuclideanSpace ℝ (Fin p) =>
      if ‖x‖ = 0 then EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ)
      else ‖x‖⁻¹ • x
    Measure.map (fun x : EuclideanSpace ℝ (Fin p) => (‖x‖ ^ 2, d x)) nu =
      (gammaMeasure ((p : ℝ) / 2) (1 / 2)).prod sigma := by
  /- @proof-region region.target-node.session.6713dc40937d2e8b begin -/
  intro p hp c hc hmass V nu s sigma d
  let E := EuclideanSpace ℝ (Fin p)
  let S := Metric.sphere (0 : E) 1
  let P := Set.Ioi (0 : ℝ)
  let U := ({(0 : E)} : Set E)ᶜ
  let e := homeomorphUnitSphereProd E
  let w : ℝ → ENNReal := fun r => ENNReal.ofReal (c * Real.exp (-(r ^ 2) / 2))
  have hw : Measurable w := by fun_prop
  have hd : Measurable d := by
    change Measurable (fun x : E => if ‖x‖ = 0 then _ else ‖x‖⁻¹ • x)
    apply Measurable.ite
    · exact measurableSet_eq_fun (continuous_norm.measurable) measurable_const
    · exact measurable_const
    · fun_prop
  have hf : Measurable (fun x : E => (‖x‖ ^ 2, d x)) :=
    (continuous_norm.pow 2).measurable.prodMk hd
  have hU : MeasurableSet U := (measurableSet_singleton (0 : E)).compl
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  haveI : Nontrivial E := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin p)))
  have hpolar := V.measurePreserving_homeomorphUnitSphereProd
  have hn : Module.finrank ℝ E = p := by simp [E]
  have hpolar' : MeasurePreserving e (Measure.comap Subtype.val V)
      (s.prod (Measure.volumeIoiPow (p - 1))) := by
    change MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin p)))
      (Measure.comap Subtype.val V) (V.toSphere.prod (Measure.volumeIoiPow (p - 1)))
    have hn' : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := hn
    simpa only [hn'] using hpolar
  have hs0 : s Set.univ ≠ 0 := by
    intro h
    have hs : s = 0 := by simpa only [Measure.measure_univ_eq_zero] using h
    exact V.toSphere_ne_zero hs
  have hsT : s Set.univ ≠ ⊤ := by
    change V.toSphere Set.univ ≠ ⊤
    exact (measure_lt_top V.toSphere Set.univ).ne
  have hd_e (x : U) : d (x : E) = ((e x).1 : E) := by
    rw [show (↑(e x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) from
      homeomorphUnitSphereProd_apply_fst_coe E x]
    have hx : (x : E) ≠ 0 := x.property
    change (if ‖(x : E)‖ = 0 then _ else ‖(x : E)‖⁻¹ • (x : E)) = _
    rw [if_neg (mt norm_eq_zero.mp hx)]
  have hVU : V.restrict U = V := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ x ∂V, x ∉ ({(0 : E)} : Set E)
    rw [ae_iff]
    simpa only [not_not] using (show V ({(0 : E)} : Set E) = 0 by
      have h := V.addHaar_sphere (0 : E) 0
      simpa using h)
  have hmapU : Measure.map (Subtype.val : U → E) (Measure.comap Subtype.val V) = V := by
    rw [(MeasurableEmbedding.subtype_coe hU).map_comap, Subtype.range_val, hVU]
  let R := Measure.volumeIoiPow (p - 1)
  let q : P → ℝ := fun r => (r : ℝ) ^ 2
  let g : S × P → ℝ × E := fun z => (q z.2, z.1.val)
  have hq : Measurable q := by fun_prop
  have hg : Measurable g := by fun_prop
  have hge (x : U) : g (e x) = (‖(x : E)‖ ^ 2, d (x : E)) := by
    change ((↑(e x).2 : ℝ) ^ 2, (↑(e x).1 : E)) = _
    rw [homeomorphUnitSphereProd_apply_snd_coe E x, hd_e x]
  have hprod : s.prod (R.withDensity (fun r : P => w r.val)) =
      (s.prod R).withDensity (fun z : S × P => w z.2.val) := by
    have h := prod_withDensity (μ := s) (ν := R)
      (f := fun _ => (1 : ENNReal)) measurable_const (hw.comp measurable_subtype_coe)
    simpa using h
  let T := R.withDensity (fun r : P => w r.val)
  have htransport : Measure.map (fun x : E => (‖x‖ ^ 2, d x)) nu =
      Measure.map g (s.prod T) := by
    apply Measure.ext_of_lintegral
    intro a ha
    have hleft : Measurable (fun x : E => w ‖x‖) := hw.comp continuous_norm.measurable
    have hright : Measurable (fun z : S × P => w z.2.val) :=
      hw.comp (measurable_subtype_coe.comp measurable_snd)
    rw [lintegral_map ha hf, hprod, lintegral_map ha hg]
    change (∫⁻ x : E, a (‖x‖ ^ 2, d x) ∂(V.withDensity (fun x : E => w ‖x‖))) = _
    have hal : Measurable (fun x : E => a (‖x‖ ^ 2, d x)) := ha.comp hf
    have har : Measurable (fun z : S × P => a (g z)) := ha.comp hg
    rw [lintegral_withDensity_eq_lintegral_mul V hleft hal,
      lintegral_withDensity_eq_lintegral_mul (s.prod R) hright har]
    calc
      _ = ∫⁻ x : U, w ‖(x : E)‖ * a (‖(x : E)‖ ^ 2, d (x : E))
          ∂Measure.comap Subtype.val V := by
        conv_lhs => rw [← hmapU, (MeasurableEmbedding.subtype_coe hU).lintegral_map]
        rfl
      _ = ∫⁻ x : U, w (↑(e x).2 : ℝ) * a (g (e x)) ∂Measure.comap Subtype.val V := by
        congr 1
        funext x
        rw [homeomorphUnitSphereProd_apply_snd_coe E x, hge]
      _ = _ := hpolar'.lintegral_comp (hright.mul har)
  let a : ℝ := (p : ℝ) / 2
  let b : ℝ := 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by norm_num [b]
  let G := gammaMeasure a b
  haveI : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure ha hb
  have hradial : ∃ k : ENNReal, Measure.map q T = k • G := by
    let B : ℝ := b ^ a / Real.Gamma a
    have hB : 0 < B := by
      dsimp [B]
      exact div_pos (by positivity) (Real.Gamma_pos_of_pos ha)
    let K : ℝ := c / (2 * B)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨ENNReal.ofReal K, ?_⟩
    apply Measure.ext_of_lintegral
    intro f hf'
    have hP : MeasurableSet P := measurableSet_Ioi
    have hpow : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (p - 1))) := by fun_prop
    have hwd : Measurable (fun r : P => w r.val) := hw.comp measurable_subtype_coe
    have hfr : Measurable (fun r : P => f (q r)) := hf'.comp hq
    have hL : (∫⁻ y, f y ∂Measure.map q T) =
        ∫⁻ r : ℝ in P, ENNReal.ofReal (r ^ (p - 1)) * (w r * f (r ^ 2)) := by
      rw [lintegral_map hf' hq]
      change (∫⁻ r : P, f (q r) ∂(R.withDensity (fun r : P => w r.val))) = _
      rw [lintegral_withDensity_eq_lintegral_mul R hwd hfr]
      change (∫⁻ r : P, w r.val * f (q r) ∂(Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
        (fun r : P => ENNReal.ofReal ((r : ℝ) ^ (p - 1)))) = _
      have hpow' : Measurable (fun r : P => ENNReal.ofReal ((r : ℝ) ^ (p - 1))) :=
        hpow.comp measurable_subtype_coe
      have hfw : Measurable (fun r : P => w r.val * f (q r)) := hwd.mul hfr
      rw [lintegral_withDensity_eq_lintegral_mul _ hpow' hfw]
      exact lintegral_subtype_comap hP (fun r : ℝ => ENNReal.ofReal (r ^ (p - 1)) * (w r * f (r ^ 2)))
    let sq : ℝ → ℝ := fun r => r ^ 2
    have hsq : sq '' P = P := by
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr' : 0 < r := hr
        change 0 < r ^ 2
        positivity
      · intro hy
        have hy' : 0 < y := hy
        exact ⟨√y, Real.sqrt_pos.mpr hy', Real.sq_sqrt hy'.le⟩
    have hderiv (r : ℝ) (hr : r ∈ P) : HasDerivWithinAt sq (2 * r) P r := by
      apply HasDerivAt.hasDerivWithinAt
      simpa [sq, id] using (hasDerivAt_id r).pow 2
    have hmono : MonotoneOn sq P := by
      intro x hx y hy hxy
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      dsimp [sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y + x by positivity)]
    let F : ℝ → ENNReal := fun y => ENNReal.ofReal K * (gammaPDF a b y * f y)
    have hsubst := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hP hderiv hmono F
    rw [hsq] at hsubst
    have hkg : 2 * K * B = c := by
      dsimp [K]
      field_simp
    have hkernel (r : ℝ) (hr : 0 < r) :
        ENNReal.ofReal (r ^ (p - 1)) * (w r * f (r ^ 2)) =
          ENNReal.ofReal (2 * r) * F (sq r) := by
      have hexp : 1 + (2 : ℝ) * (a - 1) = ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show 1 ≤ p from hp)]
        simp [a]
        ring
      have hpower : r * (r ^ (2 : ℕ)) ^ (a - 1) = r ^ (p - 1) := by
        calc
          _ = r ^ (1 : ℝ) * r ^ ((2 : ℝ) * (a - 1)) := by
            rw [Real.rpow_one, Real.rpow_mul hr.le, Real.rpow_two]
          _ = _ := by rw [← Real.rpow_add hr, hexp, Real.rpow_natCast]
      change ENNReal.ofReal (r ^ (p - 1)) * (w r * f (r ^ 2)) =
        ENNReal.ofReal (2 * r) * (ENNReal.ofReal K * (gammaPDF a b (r ^ 2) * f (r ^ 2)))
      rw [gammaPDF_eq, if_pos (sq_nonneg r)]
      change ENNReal.ofReal (r ^ (p - 1)) * (ENNReal.ofReal (c * Real.exp (-(r ^ 2) / 2)) * f (r ^ 2)) =
        ENNReal.ofReal (2 * r) * (ENNReal.ofReal K *
          (ENNReal.ofReal (B * (r ^ 2) ^ (a - 1) * Real.exp (-(b * r ^ 2))) * f (r ^ 2)))
      simp only [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ r ^ (p - 1) by positivity),
        ← ENNReal.ofReal_mul (show 0 ≤ 2 * r by positivity),
        ← ENNReal.ofReal_mul (show 0 ≤ 2 * r * K by positivity)]
      have he : -(b * r ^ 2) = -(r ^ 2) / 2 := by dsimp [b]; ring
      rw [he]
      have hreal : (r ^ (p - 1)) * (c * Real.exp (-(r ^ 2) / 2)) =
          2 * r * K * B * (r ^ 2) ^ (a - 1) * Real.exp (-(r ^ 2) / 2) := by
        rw [← hpower, ← hkg]
        ring
      simpa only [← mul_assoc] using
        congrArg (fun t : ℝ => ENNReal.ofReal t * f (r ^ 2)) hreal
    have hRhs : (∫⁻ y, f y ∂(ENNReal.ofReal K • G)) = ∫⁻ y in P, F y := by
      have hpdf : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
      rw [lintegral_smul_measure]
      change ENNReal.ofReal K * (∫⁻ y, f y ∂((volume : Measure ℝ).withDensity (gammaPDF a b))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hpdf hf']
      have hprod' : Measurable (fun y => gammaPDF a b y * f y) := hpdf.mul hf'
      change ENNReal.ofReal K * (∫⁻ y : ℝ, gammaPDF a b y * f y) = ∫⁻ y in P, F y
      rw [← lintegral_const_mul (ENNReal.ofReal K) hprod', ← lintegral_indicator hP]
      apply lintegral_congr_ae
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with y hy
      by_cases hy' : y ∈ P
      · simp [F, hy']
      · have hylt : y < 0 := by
          change ¬ 0 < y at hy'
          exact lt_of_le_of_ne (le_of_not_gt hy') hy
        simp [F, hy', gammaPDF_of_neg hylt]
    rw [hL, hRhs, hsubst]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hP] with r hr
    exact hkernel r hr
  obtain ⟨k, hk⟩ := hradial
  let j : S → E := Subtype.val
  have hj : Measurable j := measurable_subtype_coe
  have hsep : Measure.map g (s.prod T) = (Measure.map q T).prod (Measure.map j s) := by
    rw [Measure.map_prod_map T s hq hj, ← Measure.prod_swap (μ := s) (ν := T),
      Measure.map_map (hq.prodMap hj) measurable_swap]
    rfl
  have hsep' : Measure.map (fun x : E => (‖x‖ ^ 2, d x)) nu =
      k • G.prod (Measure.map j s) := by
    rw [htransport, hsep, hk, Measure.prod_smul_left]
  have hnorm : k * s Set.univ = 1 := by
    have h := congrArg (fun m : Measure (ℝ × E) => m Set.univ) hsep'
    have h₁ : Measure.map (fun x : E => (‖x‖ ^ 2, d x)) nu Set.univ = 1 := by
      rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
      exact hmass
    have h₂ : G.prod (Measure.map j s) Set.univ = s Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod,
        Measure.map_apply hj MeasurableSet.univ, Set.preimage_univ]
      simp only [measure_univ, one_mul] <;> rfl
    change Measure.map (fun x : E => (‖x‖ ^ 2, d x)) nu Set.univ =
      (k • G.prod (Measure.map j s)) Set.univ at h
    simpa [h₁, h₂] using h.symm
  have hkinv : k = (s Set.univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hnorm
  change _ = G.prod (Measure.map j ((s Set.univ)⁻¹ • s))
  rw [hsep', hkinv, Measure.map_smul, Measure.prod_smul_right]
  /- @proof-region region.target-node.session.6713dc40937d2e8b end -/

end

end Statlib.Imported

