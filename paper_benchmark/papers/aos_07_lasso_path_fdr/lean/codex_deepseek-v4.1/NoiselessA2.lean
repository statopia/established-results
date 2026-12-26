import AppendixB6
import NoiselessFixed

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

private lemma abs_sub_lt_of_le_lt_lt {a b c d ω t : ℝ}
    (h1 : |a - b| ≤ ω) (h2 : |b - c| < t) (h3 : |c - d| < t) :
    |a - d| < ω + 2 * t := by
  have hstep1 : |a - d| = |(a - b) + (b - c) + (c - d)| := by
    congr 1
    ring
  have hstep2 : |(a - b) + (b - c) + (c - d)| ≤
      |a - b| + |b - c| + |c - d| := by
    calc
      |(a - b) + (b - c) + (c - d)|
          ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
      _ ≤ (|a - b| + |b - c|) + |c - d| := by
          gcongr
          exact abs_add_le _ _
      _ = |a - b| + |b - c| + |c - d| := by ring
  have hlt : |a - b| + |b - c| + |c - d| < ω + 2 * t := by
    linarith
  exact lt_of_le_of_lt (by simpa [hstep1] using hstep2) hlt

lemma tendstoProbOne_knotEvent_noiseless
    {n p : ℕ → ℕ} {δ ε : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε) (fam : LassoFamily n p 0 ν)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ σ lam, 0 ≤ σ → 0 < lam →
      IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcontσ : ∀ lam, 0 < lam → ContinuousOn (fun σ => F σ lam) (Set.Ici 0))
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    {m : ℕ} (hm : 0 < m) {a nu0 omegaVar tol : ℝ}
    (homega : 0 < omegaVar) (htol : 0 < tol)
    (hNearU : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω => ∀ lam ∈ Set.Icc lamMin lamMax,
        ((Finset.univ.filter (fun j : Fin (p k) =>
          (1 - a) * lam ≤ |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (fam.betaHat k ω lam))) j| ∧
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (fam.betaHat k ω lam))) j| < lam)).card : ℝ) ≤
              omegaVar * (p k : ℝ) / 4))
    (hSmallU : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω => ∀ lam ∈ Set.Icc lamMin lamMax,
        ((Finset.univ.filter (fun j : Fin (p k) =>
          0 < |fam.betaHat k ω lam j| ∧
            |fam.betaHat k ω lam j| < nu0)).card : ℝ) ≤
              omegaVar * (p k : ℝ) / 4))
    {i : ℕ} (hi : i ≤ m) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m a nu0 omegaVar tol i) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) 0 ν) := fun k => by
    unfold modelMeasure
    infer_instance
  set li := gridLam lamMin lamMax m i
  have hli_mem : li ∈ Set.Icc lamMin lamMax :=
    gridLam_mem_interval lamMin lamMax hm hlamLt.le hi
  have hli_pos : 0 < li := lt_of_lt_of_le hlamMin hli_mem.1
  have hVT := tendstoProbOne_VT_tol_noiseless
    (n := n) (p := p) (δ := δ) (ε := ε) (lam := li) (tol := tol) (ν := ν)
    hδ hε0 hε1 hli_pos hnp hp hν fam F hstate hFcontσ htol
  have hKKT := lasso_generic_strict_kkt hδ hε0 hε1 (le_rfl : (0 : ℝ) ≤ 0)
    hli_pos hnp hν fam
  have hNear : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (NearEvent fam li a omegaVar) := by
    refine TendstoProbOne.mono (fun k ω hω => ?_) hNearU
    exact hω li hli_mem
  have hSmall : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (SmallEvent fam li nu0 omegaVar) := by
    refine TendstoProbOne.mono (fun k ω hω => ?_) hSmallU
    exact hω li hli_mem
  have hVT' : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (VTEvent fam F ε li tol) := by
    simpa [VTEvent] using hVT
  have hKKT' : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (KKTEvent fam li) := by
    simpa [KKTEvent] using hKKT
  have hVT_m : ∀ k, MeasurableSet (VTEvent (n := n) (p := p) fam F ε li tol k) :=
    fun k => measurableSet_VT_tol_fixed (fam.betaHat k) li tol
      (fdInf ν ε (F 0 li).1)
      (tdInf ν ε (F 0 li).1 (F 0 li).2)
      (fam.measurable_betaHat k li)
  have hKKT_m : ∀ k, MeasurableSet (KKTEvent (n := n) (p := p) fam li k) := fun k => by
    simpa [KKTEvent] using measurableSet_strict_kkt_fixed (fam.betaHat k) li
      (fam.measurable_betaHat k li)
  have hNear_m : ∀ k, MeasurableSet (NearEvent (n := n) (p := p) fam li a omegaVar k) := fun k => by
    simpa [NearEvent] using measurableSet_nearSat_fixed (fam.betaHat k) a li omegaVar
      (fam.measurable_betaHat k li)
  have hSmall_m : ∀ k, MeasurableSet (SmallEvent (n := n) (p := p) fam li nu0 omegaVar k) := fun k => by
    simpa [SmallEvent] using measurableSet_smallCoeff_fixed (fam.betaHat k) li nu0 omegaVar
      (fam.measurable_betaHat k li)
  have hKKT_Near := TendstoProbOne.inter hKKT_m hNear_m hKKT' hNear
  have hKKT_Near_m : ∀ k, MeasurableSet
      (KKTEvent (n := n) (p := p) fam li k ∩ NearEvent (n := n) (p := p) fam li a omegaVar k) :=
    fun k => (hKKT_m k).inter (hNear_m k)
  have hInner := TendstoProbOne.inter hKKT_Near_m hSmall_m hKKT_Near hSmall
  have hInner_m : ∀ k, MeasurableSet
      ((KKTEvent (n := n) (p := p) fam li k ∩
        NearEvent (n := n) (p := p) fam li a omegaVar k) ∩
        SmallEvent (n := n) (p := p) fam li nu0 omegaVar k) :=
    fun k => ((hKKT_m k).inter (hNear_m k)).inter (hSmall_m k)
  have hAll := TendstoProbOne.inter hVT_m hInner_m hVT' hInner
  simpa [KnotEvent] using hAll

lemma lemma_A2_noiseless
    {n p : ℕ → ℕ} {δ ε : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p 0 ν)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ σ lam, 0 ≤ σ → 0 < lam →
      IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcontσ : ∀ lam, 0 < lam → ContinuousOn (fun σ => F σ lam) (Set.Ici 0))
    (hFcont : ∀ lam, 0 < lam → ContinuousAt (fun l => F 0 l) lam)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∀ η > 0, ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) E ∧
      (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
        |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F 0 lam).1| < η ∧
        |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F 0 lam).1 (F 0 lam).2| < η) := by
  intro η hη
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) 0 ν) := fun k => by
    unfold modelMeasure
    infer_instance
  let omegaVar : ℝ := η / 2
  let tol : ℝ := η / 4
  have homega : 0 < omegaVar := by dsimp [omegaVar]; linarith
  have htol : 0 < tol := by dsimp [tol]; linarith
  obtain ⟨a, ha0, ha1, hNearU⟩ :=
    amp_eq_3_21_count_uniform hδ hε0 hε1 (le_rfl : (0 : ℝ) ≤ 0)
      hnp hν fam hlamMin hlamLt omegaVar homega
  obtain ⟨nu0, hnu0, hSmallU⟩ :=
    amp_small_coefficient_count_uniform hδ hε0 hε1 (le_rfl : (0 : ℝ) ≤ 0)
      hnp hν fam hlamMin hlamLt omegaVar homega
  obtain ⟨cB2, hcB2, EB2, hEB2meas, hEB2prob, hB2spec⟩ :=
    lemma_B2 hδ hε0 hε1 (le_rfl : (0 : ℝ) ≤ 0) hnp hp hν fam hlamMin hlamLt
  obtain ⟨contDelta, hcontDelta, hcurve⟩ :=
    exists_uniform_curve_delta (ν := ν) (ε := ε) (δ := δ) (σ := 0)
      (lamMin := lamMin) (lamMax := lamMax) (tol := tol)
      hν F (fun lam hlam => hstate 0 lam le_rfl hlam) hFcont hlamMin htol
  let L : ℝ := lamMax - lamMin
  have hL : 0 < L := by dsimp [L]; linarith
  let cInner : ℝ := omegaVar / 4
  have hcInner : 0 < cInner := by dsimp [cInner]; positivity
  let σ0 : ℝ := 1 + (Real.sqrt δ)⁻¹
  have hσ0_nonneg : 0 ≤ σ0 := by
    dsimp [σ0]
    have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
    linarith
  let D : ℝ := σ0 + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let rc : ℝ := Real.sqrt (((δ + 1) * (σ0 + 1) ^ 2) / cInner) + 1
  have hrc : 0 < rc := by dsimp [rc]; positivity
  obtain ⟨m, hmpos, hcond1, hcond2, hcond3⟩ :=
    exists_grid_m (L := L) (lamMin := lamMin) (c := cB2) (nu := nu0)
      (omega := omegaVar) (a := a) (δ := δ) (D := D) (rc := rc)
      (contDelta := contDelta) hL hlamMin hcB2 hnu0 homega ha0 hδ hD hrc hcontDelta
  let Δ : ℝ := L / (m : ℝ)
  have hΔpos : 0 < Δ := div_pos hL (by exact_mod_cast hmpos)
  let r : ℝ := a * lamMin * Real.sqrt δ /
    (4 * D * cB2 * Real.sqrt Δ)
  have hrc_lt : rc < r := by
    simpa [r, Δ] using hcond2
  -- The operator-norm event.
  have hOpDesign : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => |opNorm2 (matOfDesign X) - σ0| < 1) := by
    have h := (opNorm2_design_tendstoInProb hδ hnp).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) (ε := (1 : ℝ)) (by norm_num)
    simpa [σ0] using h
  -- Lift from designMeasure to modelMeasure.
  have hOpModel : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω => |opNorm2 (Xof ω) - σ0| < 1) := by
    have hlift := TendstoProbOne.lift_fst_prod
      (Ω := fun k => Fin (n k) × Fin (p k) → ℝ)
      (α := fun k => Fin (n k) × Fin (p k) → ℝ)
      (β := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
      (μ := fun k => designMeasure (n k) (p k))
      (ν := fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) 0))
      hOpDesign
    have hEq : (fun k => (designMeasure (n k) (p k)).prod
          ((priorMeasure (p k) ν).prod (noiseMeasure (n k) 0))) =
        (fun k => modelMeasure (n k) (p k) 0 ν) := by
      funext k
      rfl
    have hEvent : (fun k (ω : Sample (n k) (p k)) =>
        ω.1 ∈ {X : Fin (n k) × Fin (p k) → ℝ |
          |opNorm2 (matOfDesign X) - σ0| < 1}) =
        (fun k (ω : Sample (n k) (p k)) =>
          |opNorm2 (Xof ω) - σ0| < 1) := by
      funext k ω
      rfl
    rw [hEq] at hlift
    simpa [hEvent] using hlift
  have hOpMeas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) | |opNorm2 (Xof ω) - σ0| < 1} := by
    intro k
    exact measurableSet_abs_sub_lt measurable_opNorm2_Xof σ0 1
  -- The finite set of knot events.
  have hKnots : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k => ⋂ i ∈ Finset.range m,
        KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
          a nu0 omegaVar tol i k) := by
    refine TendstoProbOne.inter_finset (μ := fun k => modelMeasure (n k) (p k) 0 ν)
      (s := Finset.range m)
      (A := fun i k => KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
        a nu0 omegaVar tol i k) ?_ ?_
    · intro i hi k
      exact measurableSet_knotEvent fam F ε lamMin lamMax m a nu0 omegaVar tol i k
    · intro i hi
      exact tendstoProbOne_knotEvent_noiseless hδ hε0 hε1 hnp hp hν fam F hstate hFcontσ
        hlamMin hlamLt hmpos homega htol hNearU hSmallU (Finset.mem_range.mp hi).le
  have hKnotsMeas : ∀ k, MeasurableSet
      (⋂ i ∈ Finset.range m,
        KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
          a nu0 omegaVar tol i k) := by
    intro k
    exact MeasurableSet.biInter ((Finset.range m).finite_toSet).countable
      (fun i hi => measurableSet_knotEvent fam F ε lamMin lamMax m a nu0 omegaVar tol i k)
  have hM := TendstoProbOne.inter hOpMeas hKnotsMeas hOpModel hKnots
  -- Eventual conditions on `n, p`.
  have hp_nat : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
  have hpR : ∀ᶠ k in atTop, 0 < (p k : ℝ) := by
    filter_upwards [hp_nat] with k hk
    exact_mod_cast hk
  have hnReal_atTop : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_of_ratio hδ hnp hp
  have hn_nat : ∀ᶠ k in atTop, 0 < n k := by
    have hR : ∀ᶠ k in atTop, 0 < (n k : ℝ) :=
      hnReal_atTop.eventually (Ioi_mem_atTop 0)
    filter_upwards [hR] with k hk
    exact_mod_cast hk
  have hnp_lt : ∀ᶠ k in atTop, (n k : ℝ) < (δ + 1) * (p k : ℝ) := by
    have hrat : ∀ᶠ k in atTop, (n k : ℝ) / (p k : ℝ) < δ + 1 :=
      hnp.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hpR, hrat] with k hp0 hratk
    have := (div_lt_iff₀ hp0).mp hratk
    simpa [mul_comm] using this
  have hsqrtn : ∀ᶠ k in atTop,
      Real.sqrt (δ * (p k : ℝ)) < 4 * Real.sqrt (n k : ℝ) := by
    have hrat : ∀ᶠ k in atTop, δ / 16 < (n k : ℝ) / (p k : ℝ) :=
      hnp.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hpR, hrat] with k hp0 hratk
    have hn0 : 0 < (n k : ℝ) := by
      have hpos : 0 < δ / 16 * (p k : ℝ) := by positivity
      have hlt := (lt_div_iff₀ hp0).mp hratk
      linarith
    have hδp : 0 < δ * (p k : ℝ) := mul_pos hδ hp0
    have hsq : δ * (p k : ℝ) < 16 * (n k : ℝ) := by
      have hlt := (lt_div_iff₀ hp0).mp hratk
      nlinarith
    have hs := Real.sqrt_lt_sqrt hδp.le hsq
    have h16 : Real.sqrt (16 * (n k : ℝ)) = 4 * Real.sqrt (n k : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
      have : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      rw [this]
    simpa [h16] using hs
  let G : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    EB2 k ∩ ({ω | |opNorm2 (Xof ω) - σ0| < 1} ∩
      (⋂ i ∈ Finset.range m,
        KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
          a nu0 omegaVar tol i k))
  have hGmeas : ∀ k, MeasurableSet (G k) := fun k =>
    (hEB2meas k).inter ((hOpMeas k).inter (hKnotsMeas k))
  have hGprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) G :=
    TendstoProbOne.inter hEB2meas (fun k => (hOpMeas k).inter (hKnotsMeas k)) hEB2prob hM
  let Cset : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {_ω | 0 < p k} ∩ {_ω | 0 < (p k : ℝ)} ∩ {_ω | 0 < n k} ∩
      {_ω | (n k : ℝ) < (δ + 1) * (p k : ℝ)} ∩
      {_ω | Real.sqrt (δ * (p k : ℝ)) < 4 * Real.sqrt (n k : ℝ)}
  have hCmeas : ∀ k, MeasurableSet (Cset k) := by
    intro k
    exact ((((measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_lt measurable_const measurable_const)).inter
      (measurableSet_lt measurable_const measurable_const)).inter
      (measurableSet_lt measurable_const measurable_const)).inter
      (measurableSet_lt measurable_const measurable_const)
  let EA2 : ∀ k, Set (Sample (n k) (p k)) := fun k => G k ∩ Cset k
  have hEA2meas : ∀ k, MeasurableSet (EA2 k) := fun k =>
    (hGmeas k).inter (hCmeas k)
  have hCev : ∀ᶠ k in atTop, Cset k = Set.univ := by
    filter_upwards [hp_nat, hpR, hn_nat, hnp_lt, hsqrtn] with k hpk hpRk hnk hnpLt hsqrtnk
    ext ω
    simp only [Cset, Set.mem_inter_iff, Set.mem_univ, Set.mem_setOf_eq]
    constructor
    · intro _; trivial
    · intro _; exact ⟨⟨⟨⟨hpk, hpRk⟩, hnk⟩, hnpLt⟩, hsqrtnk⟩
  have hEA2prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) EA2 := by
    refine TendstoProbOne.congr_eventually ?_ hGprob
    filter_upwards [hCev] with k hk
    ext ω
    simp [EA2, hk]
  refine ⟨EA2, hEA2meas, hEA2prob, ?_⟩
  intro k ω hω
  rcases hω with ⟨hωG, hCmem⟩
  rcases hωG with ⟨hB2ω, hOpω, hKnotsω⟩
  simp only [Cset, Set.mem_inter_iff, Set.mem_setOf_eq] at hCmem
  rcases hCmem with ⟨⟨⟨⟨hpk, hpRk⟩, hnk⟩, hnpLt⟩, hsqrtnk⟩
  have hpkR : (0 : ℝ) < (p k : ℝ) := hpRk
  have hnkR : (0 : ℕ) < n k := hnk
  have hop : opNorm2 (Xof ω) ≤ D := by
    have hOpAbs : |opNorm2 (Xof ω) - σ0| < 1 := hOpω
    have hlt := (abs_lt.mp hOpAbs).2
    dsimp [D]
    linarith
  have hKnotAt : ∀ i, i < m →
      KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
        a nu0 omegaVar tol i k ω := by
    intro i hi
    have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
    have hKnotAll : ∀ i, i ∈ Finset.range m →
        KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
          a nu0 omegaVar tol i k ω := by
      simpa only [Set.mem_iInter] using hKnotsω
    exact hKnotAll i hmem
  intro lam hlam_mem
  obtain ⟨i, hi_lt, hlam_i_le, hlam_le_succ⟩ :=
    exists_grid_cell lamMin lamMax hmpos hlamLt hlam_mem
  let li : ℝ := gridLam lamMin lamMax m i
  have hli_mem : li ∈ Set.Icc lamMin lamMax :=
    gridLam_mem_interval lamMin lamMax hmpos hlamLt.le hi_lt.le
  have hli_pos : 0 < li := lt_of_lt_of_le hlamMin hli_mem.1
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlamMin hlam_mem.1
  have hsucc_le : i + 1 ≤ m := Nat.succ_le_of_lt hi_lt
  have hsucc_mem : gridLam lamMin lamMax m (i + 1) ∈ Set.Icc lamMin lamMax :=
    gridLam_mem_interval lamMin lamMax hmpos hlamLt.le hsucc_le
  have hDelta_step : gridLam lamMin lamMax m (i + 1) - li = Δ := by
    dsimp [li, Δ, L]
    exact gridLam_sub lamMin lamMax hmpos i
  have hli_lt_succ : li < gridLam lamMin lamMax m (i + 1) := by
    linarith [hDelta_step, hΔpos]
  have hKi := hKnotAt i hi_lt
  rcases hKi with ⟨hVT_i, ⟨⟨hKKT_i, hNear_i⟩, hSmall_i⟩⟩
  have hB2_pair := hB2spec k ω hB2ω li (gridLam lamMin lamMax m (i + 1)) lam
    hli_mem hsucc_mem hli_lt_succ hlam_i_le hlam_le_succ
  have hB2Δ : ‖fam.betaHat k ω lam - fam.betaHat k ω li‖ ≤
      cB2 * Real.sqrt (Δ * (p k : ℝ)) := by
    simpa [hDelta_step] using hB2_pair
  have hInner : ∀ u : Vec (n k), ‖u‖ = 1 →
      ((Finset.univ.filter (fun j : Fin (p k) =>
        r / Real.sqrt (n k : ℝ) < |(matVec (Xof ω).transpose u) j|)).card : ℝ) ≤
          omegaVar * (p k : ℝ) / 4 := by
    intro u hu
    have hcount := large_inner_count_of_opNorm (X := Xof ω) (u := u)
      (δ := δ) (r := r) (c := cInner) (σ0 := σ0)
      hδ hcInner hσ0_nonneg hnk hnpLt hop ?_ hu
    · dsimp [cInner] at hcount
      convert hcount using 1
      ring
    · simpa [rc] using hrc_lt
  have hforward := support_sdiff_le_near_add_largeInner
    (n := n k) (p := p k) (X := Xof ω) (y := yOf ω)
    (b := fam.betaHat k ω lam) (bi := fam.betaHat k ω li)
    (lam := lam) (lam_i := li) (lamMin := lamMin) (δ := δ) (a := a)
    (omega := omegaVar) (r := r) (cB2 := cB2) (D := D) (Δ := Δ)
    hli_pos hlam_pos hlam_i_le homega
    (fam.isMin_betaHat k ω lam hlam_pos)
    (fam.isMin_betaHat k ω li hli_pos)
    hKKT_i hNear_i hInner hB2Δ hop hsqrtnk ha0 hcB2 hD hΔpos hδ
    hlamMin hli_mem.1 hpkR hnk (rfl : r = _)
  have hmcond : cB2 ^ 2 * Δ / nu0 ^ 2 ≤ omegaVar / 4 := by
    simpa [Δ, L] using hcond1
  have hreverse := support_sdiff_le_small_add_large
    (p := p k) (v := fam.betaHat k ω li) (w := fam.betaHat k ω lam)
    (nu := nu0) (c := cB2) (Δ := Δ) (omega := omegaVar)
    hnu0 hcB2 hΔpos.le hpkR hB2Δ hmcond hSmall_i
  have hVdiff_raw := abs_Vof_sub_le_support_diff (fam.betaHat k) ω lam li
  have hTdiff_raw := abs_Tof_sub_le_support_diff (fam.betaHat k) ω lam li
  have hVdiff : |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
      (Vof (fam.betaHat k) ω li : ℝ) / (p k : ℝ)| ≤ omegaVar := by
    rw [← sub_div, abs_div, abs_of_pos hpkR, div_le_iff₀ hpkR]
    have hsum : ((support (fam.betaHat k ω lam) \
          support (fam.betaHat k ω li)).card : ℝ) +
        ((support (fam.betaHat k ω li) \
          support (fam.betaHat k ω lam)).card : ℝ) ≤
        omegaVar * (p k : ℝ) := by
      linarith
    exact hVdiff_raw.trans hsum
  have hTdiff : |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
      (Tof (fam.betaHat k) ω li : ℝ) / (p k : ℝ)| ≤ omegaVar := by
    rw [← sub_div, abs_div, abs_of_pos hpkR, div_le_iff₀ hpkR]
    have hsum : ((support (fam.betaHat k ω lam) \
          support (fam.betaHat k ω li)).card : ℝ) +
        ((support (fam.betaHat k ω li) \
          support (fam.betaHat k ω lam)).card : ℝ) ≤
        omegaVar * (p k : ℝ) := by
      linarith
    exact hTdiff_raw.trans hsum
  have hΔ_lt : Δ < contDelta := by
    simpa [Δ, L] using hcond3
  have hdist_le : |lam - li| ≤ Δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlam_i_le)]
    have hge : lam - li ≤ gridLam lamMin lamMax m (i + 1) - li := by linarith
    simpa [hDelta_step] using hge
  have hdist_lt : |lam - li| < contDelta := lt_of_le_of_lt hdist_le hΔ_lt
  have hcurve_lam := hcurve lam hlam_mem li hli_mem hdist_lt
  have hVT_V : |(Vof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
      fdInf ν ε (F 0 li).1| < tol := by
    simpa [li] using hVT_i.1
  have hVT_T : |(Tof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
      tdInf ν ε (F 0 li).1 (F 0 li).2| < tol := by
    simpa [li] using hVT_i.2
  have hfd_rev : |fdInf ν ε (F 0 li).1 - fdInf ν ε (F 0 lam).1| < tol := by
    simpa [li, abs_sub_comm] using hcurve_lam.1
  have htd_rev : |tdInf ν ε (F 0 li).1 (F 0 li).2 -
      tdInf ν ε (F 0 lam).1 (F 0 lam).2| < tol := by
    simpa [li, abs_sub_comm] using hcurve_lam.2
  have hVlt := abs_sub_lt_of_le_lt_lt hVdiff hVT_V hfd_rev
  have hTlt := abs_sub_lt_of_le_lt_lt hTdiff hVT_T htd_rev
  have hbudget : omegaVar + 2 * tol = η := by
    dsimp [omegaVar, tol]
    ring
  constructor
  · linarith [hVlt, hbudget]
  · linarith [hTlt, hbudget]

end
end LassoFDR
